# Roadmap

Ordered by what blocks an Arena submission first, then by measured performance impact.

## 1. Correctness and compatibility (blocks submission)

- [x] Expressions, universe levels (complete level comparison), Nat and String literals
- [x] Definitions, theorems, axioms, opaques, unsafe and partial (mutual) definitions
- [x] Inductive types: mutual, indexed, reflexive, nested; derived recursors compared with the export
- [x] Quotients
- [x] Definitional equality: proof irrelevance, eta, structure eta, unit-like types, lazy delta, Nat offsets
- [x] Every small Arena test (`tutorial/`, `bugs/`, `other/`, `corner-cases/`, `perf/`, `init-prelude`) correct or timed out; no wrong verdicts
- [x] Verify `Nat` and the declarations used by native Nat arithmetic, including their dependencies.
- [x] Primitive checks for `Bool`, `Char.ofNat` and `String.ofList` as in Lean4Lean; `Eq` is checked when the quotient module is initialised.
- [ ] Large Arena tests. Accepted `init`, `std`, and `cslib` (see [the benchmark results](RESULTS.md)). Remaining exports are `cedar`, `mathlib`, `navier-stokes-euler`, `reachability`, and `con-leche`.
- [x] Stream NDJSON exports through a reusable input buffer.
- [ ] Differential testing against the official kernel and nano-lean/Gruszka on every Arena export, per declaration
- [ ] Arena submission. The [draft checker definition](../arena/lean-ember.yaml) targets the streaming build and passed a build and smoke test in the Arena's Nix shell. Upstream Mojo registration and a public release are pending.

## 2. CPU performance (measured, in order of expected payoff)

Each item is measured against the previous build on the same exports; see RESULTS.md.

- [x] Flat integer hash maps instead of `Dict` for every cache (≈2× overall)
- [x] Zero-copy JSON and a direct decoder for name/level/expression records
- [x] Unchecked indexing in the expression table and hash map probes, with every index still checked by a CI build
- [ ] Reuse scratch buffers in `instantiate`/`abstract`/`app_args` instead of allocating per call
- [ ] Cache `instantiate` results for repeated (body, argument) pairs; skip caches for small terms
- [ ] Work-avoidance rules measured by Pestka/Gruszka (see the Arena `perf/` tests): unread-argument skipping, proof arguments not compared once preceding arguments agree, `casesOn` reducing only its major premise, Nat-operation ordering in lazy delta
- [ ] Keep caches for closed terms across declarations (per-declaration reset today)
- [ ] Normalization by evaluation for definitional equality (the technique behind the fastest Arena checkers), behind the same interface, compared on identical declarations
- [ ] Declaration-level parallelism (independent declarations checked on several cores against the environment before them; verdict = first failure in file order)
- [ ] SIMD newline/structural scanning in the reader

## 3. GPU experiments (isolated, only after the CPU checker is complete)

- [ ] Remote workflow (Modal / RunPod / Colab with an NVIDIA GPU), with Mojo compatibility verified on the image before use
- [ ] Measure first: per-declaration time profile on Mathlib/CFSG-style certificates, to find workloads with real parallel structure
- [ ] Candidate kernels, each with a CPU twin and end-to-end timing including transfers: bulk hash-consing of the expression store; batched closed Nat/`decide` evaluation
- [ ] Keep only what shows a measured end-to-end gain
