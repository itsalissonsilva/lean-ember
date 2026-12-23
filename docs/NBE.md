# Normalization by evaluation: design proposal

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

Status: paused after phase 2. Phases 1a to 1c are on the
[`nbe` branch](https://github.com/itsalissonsilva/lean-ember/tree/nbe) as a differential
check (`--nbe-check`). Phase 2, on this branch (`nbe-2`), missed the check-time threshold
(peak RSS was within its limit), so it is not merged. See [Progress](#progress).

## Progress

- **1a. Evaluation and readback** (`values.mojo`, `nbe.mojo`). Values, interned
  environments, an evaluator with beta and zeta (constants and projections stay neutral;
  until 1c it also unfolded let-bound free variables), and readback with de Bruijn levels. `--nbe-check` compares,
  for the type and value of every definition, theorem and opaque declaration, the readback
  of the evaluation with the normal form computed by substitution with the checker's own
  `instantiate`; they must be the same expression id. It agrees on all 115,868 expressions
  of `init` and 200,183 of `std` (one over budget). CI runs it on `init-prelude`, and
  `tests/unit/test_nbe.mojo` covers free variables, which exports never contain at the top
  level. Two departures from the layout below: applications are binary (`V_APP` of a
  function and one argument) rather than a head with a slice of an argument pool, and
  readback locals are identified by depth only.
- **1b. Weak head reduction on values** (`nbe_whnf.mojo`). `nbe_whnf_core` and `nbe_whnf`
  follow `whnf_core` and `whnf` rule for rule: iota through the derived recursor rules,
  quotients, projections of constructor applications, delta by evaluating the unfolded body,
  and the native Nat operations. K-like and structure-eta iota and the literal expansions
  read the value back and call the expression-level functions, until value types exist
  (1c). With `--nbe-check`, every result the expression-level `whnf` computes outside the
  check's own fallbacks is compared with the readback of `nbe_whnf`: all 1,487,124 agree on
  `init` and 2,202,811 on `std` (16 and 17 checks over budget, none declined; after 1c,
  1,487,030 and 2,202,677: some results are now first computed inside the type check,
  where the whnf check is skipped and its result cached). The shared
  expression-level functions (fallbacks, literal expansions, Nat arithmetic, unfolding, the
  derived recursor rules) are not tested independently by this comparison.
- **1c. Types of values** (`nbe_type.mojo`). `nbe_type` types a neutral application by
  instantiating the head's Pi closures with the argument values, as `infer_app` does by
  substitution; sorts, constants, literals and free variables take the expression-level
  type, and lambdas, Pis and projections read back and call `infer` until phase 3.
  Evaluation now keeps let-bound free variables as atoms, as the type checker does, and
  `nbe_whnf_core` unfolds them. With `--nbe-check`, every type `infer` computes is
  compared with the readback of `nbe_type` by normal form (unfolding let-bound variables
  only as a counted fallback: 3 types on each export, where `infer_let` returns a type
  mentioning the variables it introduced); a remaining difference is settled by
  `is_def_eq`, since evaluation reduces a term before typing it and the types of
  beta-equivalent terms can differ by unfolding (`Id α` and `α`). On `init`, 12,351,553
  types agree syntactically and 119 more by definitional equality; on `std`, 21,181,209
  and 151. The differential flag in `is_def_eq` itself comes with phase 2.
- **2. Definitional equality on values** (this branch, not merged).
  `nbe_defeq.mojo` follows `is_def_eq_core` rule for rule on values; structure eta, string
  literals and unit-like types read back, as do binder domains for new free variables and
  `nbe_type` for lambdas, Pis and projections, so readback stays on the hot path.
  `--nbe-check` compares its answer with the expression-level one on every `is_def_eq`
  call it reaches, nested ones included (unlike the design under [Soundness](#soundness)):
  all 2,147,956 agree on `init`. `--nbe` uses it instead (24 calls on `init` fell back to
  the expression path at the depth limit) and accepts `init` and `std`. Profiling then
  avoided list allocations per application in evaluation and weak head reduction (a shared
  argument stack, spines collected only when a rule needs them), memoized `whnf_core` with
  cheap projections, cached recursor rule values per rule and head constant, memoized
  evaluation only for terms with no loose bound variables, stopped interning environments,
  and emptied the value store between outermost calls past 2^18 (262,144) values (one
  `BVDecide` declaration in `std` built about 6 million values). Dropping hash-consing of
  applications and closures as well made it slower (77 s and 790 MB on `init`), since the
  memos keyed by value id stopped hitting. Final figures (user-mode cycles from `perf
  stat`, one run each; wall time varied too much on the test machine):

  | Export | Cycles, default | Cycles, `--nbe` | Peak RSS, default | Peak RSS, `--nbe` |
  | --- | --- | --- | --- | --- |
  | `init` | 128 G | 136 G (+6%) | 391 MB | 470 MB (+20%) |
  | `std` | 234 G | 258 G (+10%) | 720 MB | 789 MB (+10%) |

  The cycles include reading the export, which is the same in both runs, so the slowdown
  in check time alone is larger than these percentages; user-mode cycles also leave out
  page faults, which favors the larger `--nbe` run. The gate asks for 5% less check time,
  so phase 2 stops here. Stack samples from gdb (35 of 71 and 42 of 80) put `is_def_eq` at
  about half of both runs: conversion on values is not cheaper than on expressions.
  Inference and the declaration checks still substitute; phase 3 would move inference to
  values. It is not started: it replaces inference, the gain is uncertain, and
  declaration-level parallelism is the better next step toward faster checking. Phase 4
  (values kept across declarations) would add state shared between declarations, which
  works against that parallelism.

## Why

The checker follows Lean4Lean: terms are syntax, and reduction rewrites syntax. Every beta
step `(fun x => b) a` walks `b`, builds a copy with `a` in place of `x` (`instantiate`), and
interns every new node. Unfolding a polymorphic constant copies its body with the universe
arguments substituted (`instantiate_lparams`). A profile of `std` (150 gdb samples, before
#33, so each figure is approximate) put the time here:

| Part | CPU time |
| --- | --- |
| `instantiate_rev`, mostly from beta in `whnf_core` | ~29% |
| `intern` (creating or reusing an expression node) | ~20% self |
| `instantiate_lparams` (`infer_constant`, recursors, unfolding) | ~13% |
| `malloc`, partly `app_args` | ~6% |

Tuning these paths has given a few percent per change (#20, #23, #33). Removing substitution
alone is bounded by this profile: about 2.5–3× at best. The fastest Arena checkers go further
because evaluation into values also makes results shareable: memo entries keyed by
(expression, environment) hit across call sites, and values survive between declarations.
On the [Arena](https://arena.lean-lang.org/), Lean.jl, a single-threaded checker built on
normalization by evaluation, is 23–51× faster than the official checker on the large corpora
and checks Mathlib in 48.8 s using 11.3 GB. Lean Ember is 2.2–2.6× faster than the official
checker in the same Arena runs, and its Arena entry declines Mathlib. Part of Lean.jl's
lead comes from techniques that don't need values, such as skipping proof and unread
arguments; those are separate roadmap items.

## The idea

A term is evaluated in an environment that holds the values of its bound variables:

- A lambda or Pi evaluates to a **closure**: its body expression (unchanged), the
  environment, and the universe substitution. Applying a closure extends its environment
  with the argument and evaluates the body. Nothing is copied or substituted.
- A bound variable evaluates to the value in its environment slot.
- A constant evaluates to a neutral constant value. It is unfolded on demand by evaluating
  its definition under the constant's universe arguments, memoized per (constant, levels).
- An application whose head cannot reduce is **neutral**: a head (constant, local or
  projection) and its argument values.
- A **local** stands for a variable introduced when going under a binder. See
  [Locals](#locals).

Weak head reduction (delta, iota, projections, quotients, Nat literals), definitional
equality (quick checks, lazy delta with hints, eta, structure eta, proof irrelevance,
unit-like types, string literals) and type inference keep their rules. Several of these
rules need the type of a term (proof irrelevance on every conversion call that passes the
quick checks, K-like and structure-eta iota, eta, unit-like types), so values need types
from the first phase that handles them. See [Types of values](#types-of-values).

## Data layout

A `ValueStore` next to `ExprStore`, in the same style as the rest of the checker: 32-bit
handles, one column per field, flat integer-keyed caches. Each value records its kind and
a few integer fields that depend on the kind (for a closure: the body expression, the
environment and the substitution; for a neutral application: the head and a slice of a
shared argument pool). Each value also has memo slots for its `whnf_core` result, its full
`whnf` result and its type. The `cheap_proj` variant of `whnf_core` stays uncached.

- **Environments** are interned cons cells (value, rest), so equal environments get equal
  handles and memo keys stay integers.
- **Substitutions** (universe parameters to levels) are interned through `LevelLists`, and
  level instantiation under a substitution has its own memo.
- **The evaluation memo** is keyed by (expression, environment, substitution). An expression
  with no loose bound variables can drop the environment from its key, and one with no
  universe parameters can drop the substitution, so most keys collapse.
- **Arguments** are evaluated eagerly at first; delayed evaluation is an open question to
  measure (an argument with a constant head is already cheap to evaluate).
- **Values are hash-consed**, so equal handles mean definitionally equal values. The
  converse does not hold: a forced and a delayed form, or levels that are equivalent but
  not identical, give different handles. `t == s` is a sufficient check only, never a reason
  to answer false. Sorts and constants still compare levels with `levels.is_equiv`.

The split of values into closures, neutral applications and memo columns follows the design
Lean.jl describes. Implementation is written from this document and Lean4Lean, not from
Lean.jl source (Lean.jl is GPL-3.0; this repository is Apache-2.0).

## Locals

A local is identified by its binder depth and its domain, so comparing two closures at the
same depth with the same domain reuses the same local, and memo entries opened under a
binder are shared between sibling comparisons. A local value records its type (a value).

While inference is still on expressions, a local also needs a free variable with an
`lc_type` entry. Until the inference phase, opening a closure creates both: `mk_local` with
the domain read back into an expression (see [Readback](#readback)), and the local value
that wraps that free variable's index. A let-bound free variable (`lc_value != NONE`)
stays an atom, and `nbe_whnf_core` unfolds it, as `whnf_core` does. "Open" means
"mentions a local with no value", which is what `has_fvar` means for the `eager_reduce` and
`Bool.true` shortcuts once let-bound variables are unfolded.

Two binders compare their domains, then apply both closures to the same local and compare
the results. When neither body reads its variable, the local is skipped, as
`is_def_eq_binding` does today.

## Types of values

`is_def_eq_core` calls `is_def_eq_proof_irrel`, which runs `infer`, before lazy delta. So
conversion on values needs the type of a value on its hot path. The plan moves a minimal
`value_type` forward instead of running conversion on values against inference on
expressions:

- the type of a local, a constant, a sort or a literal is direct;
- the type of a neutral application is the head's type applied to the arguments (Pi
  closures instantiated with the argument values);
- the type of a projection follows `infer_proj`.

That is enough for proof irrelevance, K-like iota, structure eta, eta and unit-like types.
Full checking inference moves to values in the last phase.

## Readback

A value can be read back into an expression (`quote`). Readback is used only at the
boundaries: domains of new free variables while inference is on expressions, rules that
still build expressions (`str_lit_to_ctor`), and error messages, which use `pp` on
expressions. It is not on the conversion hot path.

## How it fits the checker

The declaration and inductive checks keep their expression-based structure: the export gives
expressions, and the checker derives expressions (recursor types and rules). The boundary is
inside `tc.mojo`:

- `is_def_eq(t, s)` keeps its signature. The expression-level `eqv` union-find and the
  quick check run first. Only then are both sides evaluated in the current local context and
  compared as values.
- The failure cache and `eqv` hold expression ids. Values get their own tables; caches are
  never shared between the two implementations.
- `infer` and `whnf` keep returning expressions until the last phase.

## Soundness

- **Same rules, new representation.** Every reduction and conversion rule stays as in
  Lean4Lean and the C++ kernel. The docstring of each function names the rule it ports, so
  the code can still be reviewed side by side with Lean4Lean even though the structure
  differs.
- **Differential checking during the transition** (planned; phase 2 checks every
  `is_def_eq` call instead). A build flag runs both implementations at the top-level
  `is_def_eq` boundary only (nested calls stay on one path, so the cost does not multiply
  with depth), each with its own caches, and aborts when they disagree. A
  decline from either path, for running out of fuel, is reported as a decline, not a
  disagreement. The Arena suite, the extra tests, `init`, `std` and the OpenAI ERH export
  run under it before the old path is removed.
- **Mutation tests.** `tests/mutation/mutants.py` patches literal `tc.mojo` text. Each
  mutant of a rule that moves to values gets an equivalent mutant in the new code; the old
  ones go with the old path. While both paths exist, mutants run with one path active, so
  neither masks the other. New rejection paths get their own extra tests, as in #35.
- **Rollback.** The value store is a cache over expression ids, under the same invariant as
  the expression caches (`store.mojo`, before `truncate`). It is cleared in `Kernel.reset`,
  which runs before every truncation. Clearing per declaration gives up part of what makes
  Lean.jl fast (it keeps values across declarations and clears only past a size limit).
  Keeping values across declarations is a later, measured step: a value can survive only
  if every expression id it holds is below the truncation mark.
- **Resource limits.** Evaluation and reduction share a fuel counter and a recursion depth
  counter; both decline (exit 2). A stack overflow in Mojo is a crash, not a decline, so the
  depth limit must trip first.

## Phases

Each phase is one PR that keeps the checker correct, with local CI, extra tests, ratchet and
a benchmark against main, following the protocol in [RESULTS.md](RESULTS.md) (same
machine, best of three alternating runs).

0. **Measure.** In a `-D STATS` build (see [DEVELOPMENT.md](DEVELOPMENT.md)), `--stats`
   prints which branch of `is_def_eq_core` answers each call:
   identical handles, the quick check, the `Bool.true` shortcut, the quick check after
   `whnf_core`, proof irrelevance, lazy delta true or false, constants, free variables,
   projections, a retry after full `whnf_core`, application congruence, eta, structure eta,
   string literals, unit-like types, or not equal. On `init`, 80% of calls compare identical
   handles and 6% more are settled by the quick check; lazy delta and application
   congruence settle 10%. This decides where values pay off first and gives the baseline
   for the go/no-go thresholds.
1. **Values, evaluation and weak head reduction**, split into 1a (values, evaluation,
   readback and a differential self-check), 1b (weak head reduction) and 1c (value types):
   `ValueStore`, environments, the
   evaluator (sort, constant, literal, bound variable, free variable, lambda, Pi,
   application, let, projection), readback, `whnf_core` and delta with the existing hints,
   iota through the derived recursor rules (including `nat_lit_to_ctor`), quotients, native
   Nat operations, and the minimal `value_type`, each checked against the expression-level
   functions with `--nbe-check`. Infrastructure: this phase is judged on correctness and on
   the counters, not on speed.
2. **Full `is_def_eq` on values**, behind the differential flag: lazy delta, proof
   irrelevance, eta, structure eta, unit-like types, Nat offsets (`Nat.zero` against literal
   `0`, via `nat_lit_ext`), string literals. The old path stays for differential runs.
   **Go/no-go**: at least 5% less check time on both `init` and `std`, peak RSS at most 25%
   higher, no new Arena timeouts. If it misses, the plan stops here and the code is not
   merged. Result: it missed the check-time threshold and is not merged (see
   [Progress](#progress)).
3. **Inference on values**, so `instantiate`, `instantiate_lparams` and most interning
   leave the hot path. Remove the old path once the differential runs agree.
4. **Keep values across declarations**, under the truncation rule above, if the memory
   numbers allow it.

## Alternatives

The roadmap already lists cheaper changes that overlap with part of Lean.jl's lead: skipping
proof arguments and arguments the comparison never reads, and keeping caches across
declarations. They need no new representation and can land before or alongside phase 0.

## Impact on the architecture

The "Algorithmic foundation" and "Binding" rows of the decisions table in
[ARCHITECTURE.md](ARCHITECTURE.md) change once phase 3 lands: conversion and inference work
on values with environments, and locally nameless syntax remains only for the export, the
declaration checks and readback. ARCHITECTURE.md already names Gruszka, another NbE checker,
as a source of planned techniques.

## Risks

- **Size.** It replaces the core of `tc.mojo` (1,239 lines) over several PRs.
- **Memory.** Values, environments and memo tables add to the expression store. Lean.jl uses
  11.3 GB on Mathlib, more than the official checker's 9.9 GB. Each phase reports peak RSS
  alongside time.
- **Lean4Lean parity.** The code stops mirroring Lean4Lean function by function, which has
  been a project principle. The rule-level docstrings and the differential build are the
  substitute.

## Open questions

Both stay open while the plan is paused.

- Eager or delayed arguments: measure both on `init` (phase 1 used eager arguments only).
- Whether to keep the derived recursor rules as expressions evaluated on use, or to store
  them as closures. Phase 2 caches the value of each rule per head constant.

## References

- A. Abel, *Normalization by Evaluation: Dependent Types and Impredicativity*, habilitation
  thesis, 2013.
- Gruszka and Lean.jl, NbE-based checkers on the [Lean Kernel Arena](https://arena.lean-lang.org/).
