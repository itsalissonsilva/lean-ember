# Lean Ember roadmap

Ordered by what blocks an Arena submission first, then by measured performance impact.

## P0. Correctness and compatibility (blocks submission)

- [x] Expressions, universe levels (complete level comparison), Nat and String literals
- [x] Definitions, theorems, axioms, opaques, unsafe and partial (mutual) definitions
- [x] Mutual, indexed, reflexive, and nested inductive types, with derived recursors compared against the export
- [x] Quotients
- [x] Definitional equality with proof irrelevance, eta, structure eta, unit-like types, lazy delta, and Nat offsets
- [x] Every small Arena test (`tutorial/`, `bugs/`, `other/`, `corner-cases/`, `perf/`, `init-prelude`) correct or timed out, with zero wrong verdicts
- [x] Verify `Nat` and the declarations used by native Nat arithmetic, including their dependencies.
- [x] Primitive checks for `Bool`, `Char.ofNat` and `String.ofList` as in Lean4Lean. `Eq` is checked when the quotient module is initialised.
- [ ] Large Arena tests. Accepted `init`, `std`, and `cslib` (see [the benchmark results](RESULTS.md)). Remaining exports are `cedar`, `mathlib`, `navier-stokes-euler`, `reachability`, and `con-leche`.
- [x] Stream NDJSON exports through a reusable input buffer.
- [ ] Differential testing against the official kernel and nano-lean/Gruszka on every Arena export, per declaration
- [ ] Arena submission. The [draft checker definition](../arena/lean-ember.yaml) targets the streaming build and passed a build and smoke test in the Arena's Nix shell. Upstream Mojo registration and a public release are pending.

## P1. CPU performance (measured, in order of expected payoff)

Performance changes are measured against the previous build on the same exports. See the [benchmark results](RESULTS.md).

- [x] Flat integer hash maps instead of `Dict` for every cache (≈2× overall)
- [x] Zero-copy JSON and a direct decoder for name/level/expression records
- [x] Unchecked indexing in the expression table and hash map probes, with every index still checked by a CI build
- [ ] Reuse scratch buffers in `instantiate`/`abstract`/`app_args` instead of allocating per call
- [x] Skip the per-call `instantiate` memo for bound-variable leaves that need no lift (≈4% on `init`, ≈2% on `std`). A cache of `instantiate` results across calls was measured and dropped: repeated (body, argument) pairs are about 5% of the instantiation work on `init`, mostly small terms.
- [ ] Work-avoidance rules measured by Pestka/Gruszka (see the Arena `perf/` tests): unread-argument skipping, proof arguments not compared once preceding arguments agree, `casesOn` reducing only its major premise, Nat-operation ordering in lazy delta
- [ ] Keep caches for closed terms across declarations (per-declaration reset today)
- [ ] Normalization by evaluation for definitional equality (the technique behind the fastest Arena checkers). Paused: values, weak head reduction and types are in as a differential check (`--nbe-check`); conversion on values agreed with the checker on every call checked on `init` and accepted `init` and `std`, but was slower, so it is not merged. See the [design, progress and measurements](NBE.md).
- [ ] Check independent declarations in parallel against the environment preceding them. Report the first failure in file order.
- [ ] SIMD newline/structural scanning in the reader

## P2. GPU experiments (isolated, only after the CPU checker is complete)

- [ ] Remote workflow (Modal / RunPod / Colab with an NVIDIA GPU), with Mojo compatibility verified on the image before use
- [ ] Profile declarations in Mathlib and CFSG-style certificates to find workloads with parallel structure.
- [ ] Compare GPU kernels for bulk hash-consing of the expression store and batched closed Nat/`decide` evaluation with CPU versions. Include data transfers in end-to-end timing.
- [ ] Keep only what shows a measured end-to-end gain
