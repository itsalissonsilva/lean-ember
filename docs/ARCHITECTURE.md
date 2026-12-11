# Architecture

mojolean checks a [lean4export](https://github.com/leanprover/lean4export) NDJSON file
declaration by declaration, in file order, each against the environment of the
declarations before it. The first failure rejects the file.

## Decisions

| Decision | Choice | Why |
| --- | --- | --- |
| Algorithmic foundation | Port of [Lean4Lean](https://github.com/digama0/lean4lean) (the reference kernel in readable Lean) | Correctness first: it is the closest readable statement of what the official kernel accepts, and every function name maps 1:1, so the port can be audited side by side. nano-lean and Gruszka (NbE) are faster but larger and harder to verify; their techniques are planned as later, measured optimizations. |
| Term representation | Hash-consed structure-of-arrays store, 32-bit ids | Structural equality is id equality; caches are integer-keyed; terms are compact. Binder names and binder info are dropped (they do not affect the kernel). |
| Binding | Locally nameless (de Bruijn bound variables, free variables for opened binders) | Same as the reference kernel, so the port stays faithful. |
| Caches | Flat open-addressing `UInt32`/`UInt64` maps (`hashmap.mojo`) | Mojo's general `Dict` was the main constant-factor cost; replacing it halved the run time. |
| Big numbers | Own `BigNat` (base 2^32, Knuth algorithm D), differentially tested against Python | Mojo has no standard bignum; GMP via FFI is a possible later swap. |
| Universe levels | C++ kernel normalization as a fast path, plus a complete decision procedure | Lean 4.36 exports need `imax 1 u = u`-style equalities that the old normalization misses. The complete check splits on whether parameters under `imax` are zero. |
| Untrusted export data | Recursors, quotient types, `isRec`/`isReflexive`, constructor metadata are derived by the checker and only compared with the export | Nothing the export claims about generated declarations is believed. |
| Unsupported input | Exit 2 (decline) with a reason | Never an unchecked acceptance. |

## Modules (`src/mojolean/`)

| Module | Contents |
| --- | --- |
| `store.mojo` | `NameTable`, `LevelStore` (normalization, complete `leq`), `LevelLists`, `ExprStore` (hash-consing, instantiate, abstract, lift/lower) |
| `hashmap.mojo` | `U32Map`, `U64Map` |
| `bignat.mojo` | Arbitrary-precision naturals |
| `env.mojo` | `ConstInfo`, `Env` |
| `kernel.mojo` | `Kernel`: all stores, the environment, local context, per-declaration caches, binder construction, universe instantiation |
| `tc.mojo` | Type inference, `whnf_core`/`whnf`, lazy delta reduction, definitional equality (proof irrelevance, eta, struct eta, unit-like, Nat/String literal rules), recursor and quotient reduction |
| `inductive.mojo` | Inductive declarations (positivity, universe checks, large elimination, K-targets, recursor derivation), nested-inductive elimination and restoration, the quotient package |
| `json.mojo` | Per-record JSON parser |
| `loader.mojo` | Export decoding, declaration checks (axiom, definition, theorem, opaque, quotient, inductive) |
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

## Soundness-relevant behaviour

- Declarations are checked in file order; a name may not be declared twice.
- Theorem types must be propositions; safe declarations may not use unsafe or partial ones.
- The checker requires the standard `Nat` inductive type with `Nat.zero` and `Nat.succ`.
  Each of the 14 native `Nat` operations is enabled only after its definition and its
  transitive dependencies match the reference prelude and the definition passes ordinary
  type checking. The comparison uses interned expression structure and accepts any
  type-checked theorem proof of the same proposition. Recursors are derived from the
  matched inductive declarations.
- The native Nat reference comes from the pinned Lean 4.36.0 `Init` export. To regenerate
  it from a trusted toolchain, run `scripts/fetch-large.sh init`, then run
  `python3 scripts/gen_nat_reference.py ~/mojo-lean-data/init.ndjson > src/mojolean/nat_reference.mojo`.
- Resource limits (huge `Nat.pow` exponents, fuel exhaustion) decline instead of rejecting.
