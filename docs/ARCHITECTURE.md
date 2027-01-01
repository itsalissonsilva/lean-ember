# Architecture

Lean Ember checks a [lean4export](https://github.com/leanprover/lean4export) NDJSON file
declaration by declaration, in file order, each against the environment of the
declarations before it. The first failure rejects the file.

## Decisions

| Decision | Choice | Why |
| --- | --- | --- |
| Algorithmic foundation | Port of [Lean4Lean](https://github.com/digama0/lean4lean) (the reference kernel in readable Lean) | Correctness first: it is the closest readable statement of what the official kernel accepts, and every function name maps 1:1, so the port can be audited side by side. The NbE of faster checkers is a separate engine that can only accept ([NBE.md](NBE.md)). |
| Term representation | Hash-consed nodes of 16 bytes, 32-bit ids | Structural equality is id equality, but for what the reader adds without the table (`ExprStore.in_table`); caches are integer-keyed; terms are compact. Binder names and binder info are dropped (they do not affect the kernel). |
| Binding | Locally nameless (de Bruijn bound variables, free variables for opened binders) | Same as the reference kernel, so the port stays faithful. |
| Caches | Flat open-addressing `UInt32`/`UInt64` maps (`hashmap.mojo`) | Mojo's general `Dict` was the main constant-factor cost; replacing it halved the run time. |
| Big numbers | Own `BigNat` (base 2^32, Karatsuba, a number-theoretic transform from 80,000 bits, Knuth algorithm D), differentially tested against Python | Mojo has no standard bignum; GMP via FFI is a possible later swap. |
| Universe levels | C++ kernel normalization as a fast path, plus a complete decision procedure | Lean 4.36 exports need `imax 1 u = u`-style equalities that the old normalization misses. The complete check splits on whether parameters under `imax` are zero. |
| Untrusted export data | Recursors, quotient types, `isRec`/`isReflexive`, constructor metadata are derived by the checker and only compared with the export | Nothing the export claims about generated declarations is believed. |
| Unsupported input | Exit 2 (decline) with a reason | Never an unchecked acceptance. |

## Modules (`src/mojolean/`)

| Module | Contents |
| --- | --- |
| `store.mojo` | `NameTable`, `LevelStore` (normalization, complete `leq`), `LevelLists`, `ExprStore` (hash-consing, instantiate, abstract, lift/lower) |
| `hashmap.mojo` | `U32Map`, `U64Map` |
| `pages.mojo` | Large lists and tables in huge pages, and memory shared with worker processes |
| `bignat.mojo` | Arbitrary-precision naturals |
| `transform.mojo` | Products of very large numbers |
| `env.mojo` | `ConstInfo`, `Env` |
| `kernel.mojo` | `Kernel`: all stores, the environment, local context, per-declaration caches, binder construction, universe instantiation |
| `tc.mojo` | Type inference, `whnf_core`/`whnf`, lazy delta reduction, definitional equality (proof irrelevance, eta, struct eta, unit-like, Nat/String literal rules), recursor and quotient reduction |
| `values.mojo` | Interned values and memos of the fast engine |
| `copies.mojo` | Expressions that differ only in the numbers of their loose variables |
| `environments.mojo` | The values of variables in the fast engine: a stack, and the environments of closures |
| `fast.mojo` | The fast engine: the rules of `tc.mojo` on values. It accepts a declaration or leaves it to `tc.mojo` (`--engine`) |
| `stats.mojo` | `Work`: the work counters, compiled in only with `-D STATS` |
| `inductive.mojo` | Inductive declarations (positivity, universe checks, large elimination, K-targets, recursor derivation), nested-inductive elimination and restoration, the quotient package |
| `json.mojo` | Per-record JSON parser |
| `primitives.mojo` | Shape checks of the `Bool`, `Char.ofNat` and `String.ofList` primitives |
| `loader.mojo` | Export decoding, declaration checks (axiom, definition, theorem, opaque, quotient, inductive), the queue of declarations to check, in process or in worker processes |
| `procs.mojo` | Worker processes (`--jobs N`): `fork`, memory shared with the workers, reaping ([PARALLEL.md](PARALLEL.md)) |
| `pp.mojo` | Expression printer for rejection messages |
| `../main.mojo` | Command line, exit codes |

## Data flow

```
NDJSON line ──json──▶ record ──loader──▶ names / levels / expressions (interned)
                                     └──▶ declaration ──tc / inductive──▶ Env
```

Unsafe and partial definitions are added to the environment before their bodies are
checked (they may be mutually recursive) and their bodies are checked at the end of the
file.

The CLI reads NDJSON into a reusable 1 MiB buffer. It carries an incomplete record into
the next read and grows the buffer when a single record needs more space. The loader and
term stores retain their state across reads, including export indices and line numbers.

### Applications and reduction

When checking `f a b`, the checker needs the type of `a` before it can check `b`.
It keeps the remaining Pi body together with the arguments already checked, then
substitutes those arguments into the next domain. If the next Pi is hidden behind a
reduction, it applies the pending substitution before reducing the type. A fixed Mojo
array holds up to eight arguments and each substitution borrows a span of that array.
Longer applications go through ordinary inference at each group boundary, which also
caches the type of the prefix.

When a lambda body ends in a call such as `wrap (fun y => x) (fun y => x)`,
both arguments share a term that refers to the enclosing binder `x`.
If the function is closed and its result types do not depend on the supplied
lambdas, the checker carries the outer variables into the nested lambda. It
infers the shared argument's type once in that scope and checks it against
each domain. If a result type depends on the argument, the checker substitutes
the actual term. This avoids rebuilding the remaining body at every level of
a nested call without caching open terms across scopes.

Unfolding a definition whose body starts with a lambda consumes the supplied
arguments directly. For example, when `f x := g (h x)` and `g` ignores its argument,
the checker unfolds `f` and `g` before attempting to compare the arguments of two
calls to `f`. If `f` is a match, such as `cond`, it first looks for the branch each call
takes, within a step limit (`attempt`); likewise to compare a match with one of its own
branches. This changes which reduction it tries first. It still checks the type of each
argument and compares the resulting terms.

A `casesOn` whose major premise is a constructor becomes its branch in one step. The loader
recognizes such definitions by their value (`find_cases_on`), never by name, and only for
types outside `Prop`; anything else is unfolded as before.

An `attempt` tries a shortcut for a limited amount of work, which includes the size of the
terms it creates. If it fails, the comparison goes on without it. Besides branches, attempts
look for the same native Nat operation on both sides before evaluating it, and compare the
arguments and structures of two applied projections before reducing them.

### Cache lifetime

A safe declaration can reuse the checked type of a closed expression from an earlier
declaration because the loader adds fresh names and leaves earlier definitions intact.
The cache has 65,536 slots and stores both 32-bit IDs in one word. A lookup compares
the full expression ID, so a collision can only evict a result. Both IDs must predate
the current declaration and both terms must be independent of local variables and
universe parameters. Inference without checking uses its own cache. Sharing stays
disabled while checking inductives, where temporary names can disappear.

For each declaration whose temporary nodes can be discarded, the expression store
records the hash slots it fills. If the table grows, the store reinserts permanent
nodes first, then rebuilds the log as it places temporary nodes. Clearing the logged
slots therefore leaves every permanent node reachable along its probe chain.

Almost every expression of an export is new, so reading it looks for a free slot. An
expression goes in the cache line of the table that its newest operand's id gives, which
was often used just before. If the line is full, its hash gives the next ones (`_probe` in
`store.mojo`).

### Example: one definition, accepted and rejected

The Arena test `good/tutorial/004_dependentType` contains one definition:

```lean
def dependentType : Prop := ∀ (p : Prop), p
```

The value is the statement "every proposition is true". It is false, but well formed: the
definition only names the statement, it does not prove it, and the checker only has to see
that the statement is a `Prop`. (Proving it would be `theorem t : ∀ (p : Prop), p := …`,
which has no valid proof.)

The example uses three universes. A universe is a type whose members are types: `Sort n` is
the universe at level `n`, and each one is a member of the next, `Sort n : Sort (n+1)`:

| Universe | Usual name | Contains, for example |
| --- | --- | --- |
| `Sort 0` | `Prop` | propositions: `2 + 2 = 4`, `False`, `∀ (p : Prop), p` |
| `Sort 1` | `Type` | data types: `Nat`, `List Nat`, and `Prop` itself |
| `Sort 2` | `Type 1` | `Type`, `Nat → Type` |

No universe contains itself: `Type : Type` would make the logic inconsistent (Girard's
paradox). `Prop` is impredicative: a `∀` whose body is a proposition is a proposition, even
when it quantifies over all of `Prop`. Above `Prop` this does not hold: `∀ (α : Type), α`
is in `Type 1`. In the export, levels are built from zero with `succ`: in
`002_badDef` below, `{"il":1,"succ":0}` is level 1 and `{"ie":1,"sort":1}` is `Sort 1`.

An export has one JSON record per line. Names, universe levels and expressions are not
nested: each one is a numbered entry in its own table, and later records refer to it by
number. `in`, `il` and `ie` give the entry's index in the name, level and expression table.
Name #0 (the anonymous name) and level #0 (zero) exist without being declared. Which table a
reference points into depends on the field: in `{"ie":1,"sort":1}` the `sort` field is level
#1, and in a `forallE` record `type` and `body` are expressions while `name` is a name. The
record kinds `loader.mojo` reads are:

- names: `str` and `num`, each a component on top of the prefix `pre`, so `Nat.add` is
  `str` "add" on the name `Nat`;
- levels: `succ`, `max`, `imax`, `param`;
- expressions: `bvar`, `sort`, `const`, `app`, `lam`, `forallE`, `letE`, `proj`, `natVal`,
  `strVal`, `mdata`.

Records without an index are the leading `meta` record and declarations (`axiom`, `def`,
`thm`, `opaque`, `quot`, `inductive`), which are what the checker checks. Each value is
written once and then cited by number, so the export stays small despite heavy repetition.

The export marks the definition's reducibility hints `opaque`; the checker reads them but
does not use them here. After `scripts/fetch-tests.sh`, the export is in
`tests/arena/good/tutorial/004_dependentType.ndjson`. Here it is line by line, each record
followed by what it means:

```
{"meta":{…,"format":{"version":"3.1.0"},…}}
    format version, checked
{"in":1,"str":{"pre":0,"str":"dependentType"}}
    name #1 = dependentType (#0 is the anonymous name)
{"ie":0,"sort":0}
    expr #0 = Sort 0 = Prop (level #0 is zero)
{"in":2,"str":{"pre":0,"str":"p"}}
    name #2 = p
{"bvar":0,"ie":1}
    expr #1 = bound variable 0
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":0},"ie":2}
    expr #2 = ∀ (p : #0), #1
{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}
    declaration: name #1, type expr #0, value expr #2
```

`usual_records` in `loader.mojo` decodes applications and binders written as leanexport writes
them, and `fast_record` the other name, level and expression records. Each one goes to
the `Kernel` stores. The loader's maps translate export indices (`in`, `il`,
`ie`) into internal ids. The stores are hash-consed, so `Sort 0` has a single id wherever it
appears. Only the applications and binders that the reader adds skip the table, since an export has
each once; the base engine and the inductive types look them up when they need them
(`ExprStore.in_table`). The `forallE` node keeps only the binder's type and body. It drops the binder name
(`p`) and binder info, since they do not affect the kernel.

The `def` record goes through `process_line` to `read_decl`. `check_header_names` checks
that `dependentType` is not already declared and that the universe parameters have no
duplicates; the definition is then added to the `Env`, for later declarations to use, and
queued. The queue is checked in file order (`drain`, or worker processes with `--jobs N`;
[PARALLEL.md](PARALLEL.md)), each declaration against the constants before it:

1. `check_header_type`: `infer(Prop)` is `Sort 1`, so `ensure_sort` accepts the declared
   type as a type.
2. `check_value` infers the type of the value. `infer_pi` in `tc.mojo` handles the binder:
   - the domain `Prop` has type `Sort 1`, so it lives at level 1;
   - `p` becomes a free variable of type `Prop` (`Kernel.mk_local`), and
     `instantiate_rev` replaces bound variable 0 with it;
   - the body `p` has type `Prop`, so it lives at level 0;
   - the level of the whole `∀` is `imax 1 0`. `imax u v` is 0 when `v` is 0 and
     `max u v` otherwise, so `imax_simp` computes 0 and the result is `Sort 0`. That is
     impredicativity: a `∀` whose body is a proposition is itself a proposition.
3. `is_def_eq(Sort 0, Sort 0)` compares the inferred type with the declared one. Both are
   the same hash-consed id, so `quick_is_def_eq` answers at once.
4. Nothing else is queued, so `main.mojo` prints `accepted 1 declarations …` and exits
   with 0.

`bad/tutorial/002_badDef` declares `def badDef : Prop := Type`, which Lean's elaborator
would refuse, but the export format can still express it. Its `il` 1 is `succ 0`, so
`sort 1` is `Type`. The value has type `Sort 2`, which is not definitionally equal to
`Sort 0`, so `check_value` rejects:

```
rejected: badDef (line 6): REJECT: declaration type mismatch: value has type Sort 2 but is declared as Sort 0
```

The exit status is 1. Here the line number is the export line of the failing declaration.
Unsafe and partial definitions are an exception: their bodies are checked at the end of the
file, so a failure in one reports the last line.

## Soundness-relevant behaviour

- Declarations are checked in file order; a name may not be declared twice.
- The quotient constants must be four `quot` records in the order `Quot`, `Quot.mk`,
  `Quot.lift`, `Quot.ind` (other declarations may come between them), each with exactly the
  type the checker derives. `Eq` is checked at `Quot`, and `Quot.lift` and `Quot.ind` reduce
  only once all four are present.
- Theorem types must be propositions; safe declarations may not use unsafe or partial ones.
- The checker requires the standard `Nat` inductive type with `Nat.zero` and `Nat.succ`.
  Each of the 14 native `Nat` operations is enabled only after its definition and its
  transitive dependencies match the reference prelude of one supported Lean release (4.34.1,
  4.36.0, 4.37.0 or 4.38.0-rc1) and the definition passes ordinary type checking. The
  comparison uses interned expression structure and accepts any type-checked theorem proof of
  the same proposition. Recursors are derived from the matched inductive declarations. An
  operation that differs from every reference (an unsupported Lean release, or a modified
  definition) is not rejected: it stays an ordinary definition, checked and unfolded like any
  other, and is never reduced natively. An axiom, opaque or theorem with one of these names is
  still rejected.
- Unfolding `div`, `mod`, `gcd` or a bitwise operation on literals may not finish, so a release
  whose definitions or their dependencies differ needs its own reference. Compared with 4.36.0,
  these differ: `div`, `mod`, `gcd`, `shiftRight`, `land`, `lor` and `xor` in 4.34.1; `gcd`,
  `land`, `lor` and `xor` in 4.37.0; all 14 in 4.38.0-rc1, where `PProd` and the exported
  inductive fields change. To regenerate the references from trusted toolchains, run
  `scripts/fetch-large.sh init init-4.34.1 init-4.37.0 init-4.38.0-rc1`, then pass the four
  exports of `~/mojo-lean-data`, in that order, to `scripts/gen_nat_reference.py` and write its
  output to `src/mojolean/nat_reference.mojo`. Add a release by passing its `Init` export too.
- `Bool`, `Char.ofNat` and `String.ofList` are checked as in Lean4Lean (`primitives.mojo`):
  `Bool` must be the inductive type with `Bool.false` and `Bool.true`; `Char.ofNat` must be a
  safe definition of type `Nat → Char`, and `String.ofList` one of type `List Char → String`,
  with `List.nil.{0} Char` and `List.cons.{0} Char` well typed. These names are reserved for
  those forms. A string literal in a safe declaration is accepted only once both definitions
  exist, so it always stands for the well-typed term `String.ofList [Char.ofNat c, ...]`. The
  C++ kernel checks none of this (only `Eq`, when the quotient module is initialised). Unsafe
  and partial bodies are checked at the end of the file, against the whole environment, so they
  may use a literal before the definitions appear (Lean4Lean checks them in place); they carry
  no logical content.
- When reducing `Nat.pow`, the checker rejects exponents above `2^32 - 1`, following
  [Lean’s `reduce_pow`](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/kernel/type_checker.cpp#L599-L614).
  A proof that compares a power with itself can pass without evaluating it. If a computation
  exceeds Lean Ember’s result size or fuel limit, the checker declines it.
