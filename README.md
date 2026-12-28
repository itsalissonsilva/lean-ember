<p align="center">
  <img src=".github/lean-ember-banner.png" width="860" alt="Lean Ember, with a flame shaped like a lambda">
</p>

<p align="center">
  <a href="#quick-start">Quick start</a> ·
  <a href="#benchmarks">Benchmarks</a> ·
  <a href="docs/ROADMAP.md">Roadmap</a> ·
  <a href="docs/ARCHITECTURE.md">Architecture</a>
</p>

Lean Ember is a Lean 4 kernel checker written in Mojo. Using Mojo's low-level
memory APIs, it keeps terms in compact arrays and runs the same paths with bounds checks
enabled in CI. It verifies exported environments one declaration at a time, reusing its input
buffer and deriving recursors and quotient declarations directly inside the checker.

## Quick start

Use Linux on x86-64 (x86-64-v3) or ARM64, or macOS on Apple silicon. On Windows, use WSL 2.
Install [uv](https://docs.astral.sh/uv/), Python 3, and a C compiler for linking. The setup
script installs the Mojo version pinned in [the lockfile](uv.lock).

```sh
git clone https://github.com/itsalissonsilva/lean-ember.git
cd lean-ember
scripts/setup.sh
scripts/build.sh
build/mojolean FILE.ndjson
```

The checker returns `0` for accept, `1` for reject, `2` for unsupported input, or `3` for
usage and internal errors. The last output line identifies the verdict and, when a declaration
fails, the reason. For deeply nested terms, run `ulimit -s unlimited` before invoking the checker.

## Benchmarks

On the Lean 4.38.0-rc1 Arena exports, the checker used [25.9% fewer instructions
on Init and 25.0% fewer on Std](docs/RESULTS.md#lean-4380-rc1-cpu-optimizations)
than v0.1.0. Both builds accepted every declaration in both exports.

Lean Ember, built with Mojo 1.3.0, and Lean 4.36.0’s official checker accepted the full
`Init`, `Std`, and CSLib exports in paired runs on hosted Ubuntu 22.04.

| Export | Lean Ember wall time | Official checker wall time |
| --- | ---: | ---: |
| `Init` | 41.84 s | 66.55 s |
| `Std` | 66.77 s | 98.10 s |
| CSLib | 419.73 s | 634.69 s |

The previous Mojo 1.2.0 benchmark, from build `e556fd4`, used different CPU models for all three exports.
See the [benchmark report](docs/RESULTS.md) for CPU models, peak memory, and Arena time limits.

## Development

See [Contributing](CONTRIBUTING.md) for setup and how to prepare a pull request.

The [development guide](docs/DEVELOPMENT.md) covers the Arena suite, CI, mutation tests,
and how to reproduce the benchmarks. The [roadmap](docs/ROADMAP.md) tracks the work on
correctness, CPU performance, and GPU experiments.

### Roadmap

Correctness and compatibility come first, followed by CPU performance and GPU experiments.

#### P0. Correctness and compatibility

- [x] Expressions, universe levels (complete level comparison), Nat and String literals
- [x] Definitions, theorems, axioms, opaques, unsafe and partial (mutual) definitions
- [x] Mutual, indexed, reflexive, and nested inductive types, with derived recursors compared against the export
- [x] Quotients
- [x] Definitional equality with proof irrelevance, eta, structure eta, unit-like types, lazy delta, and Nat offsets
- [x] Correct verdicts on all 492 small Lean 4.38.0-rc1 Arena tests, including `nat-pow-huge`.
- [x] Verify `Nat` and the declarations used by native Nat arithmetic, including their dependencies.
- [x] Primitive checks for `Bool`, `Char.ofNat` and `String.ofList` as in Lean4Lean. `Eq` is checked when the quotient module is initialised.
- [ ] Large Arena tests. Accepted `init`, `std`, `cslib`, and `mathlib` (see [the benchmark results](docs/RESULTS.md)). Remaining exports are `cedar`, `navier-stokes-euler`, `reachability`, and `con-leche`.
- [x] Stream NDJSON exports through a reusable input buffer.
- [ ] Differential testing against the official kernel and nano-lean/Gruszka on every Arena export, per declaration. `tests/diff_official.py` compares samples with the official kernel.
- [x] The [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena/pull/504) merged the registration for [Lean Ember v0.1.0](https://github.com/itsalissonsilva/lean-ember/releases/tag/v0.1.0) with Mathlib enabled.

#### P1. CPU performance (measured, in order of expected payoff)

Performance changes are measured against the previous build on the same exports. See the [benchmark results](docs/RESULTS.md).

- [x] Flat integer hash maps instead of `Dict` for every cache (≈2× overall)
- [x] Zero-copy JSON and a direct decoder for name/level/expression records
- [x] Unchecked indexing in the expression table and hash map probes, with every index still checked by a CI build
- [ ] Reuse scratch buffers in `instantiate`/`abstract`/`app_args` instead of allocating per call
- [x] Skip the per-call `instantiate` memo for bound-variable leaves that need no lift (≈4% on `init`, ≈2% on `std`). A cache of `instantiate` results across calls was measured and dropped: repeated (body, argument) pairs are about 5% of the instantiation work on `init`, mostly small terms.
- [ ] Measure the remaining Pestka and Gruszka rules on the Arena `perf/` tests, including proof arguments.
- [x] Take the branch of a `casesOn` directly, without building its recursor (≈15% on `init`).
- [x] Remember which types are unit-like within a declaration (nested structures took exponential time).
- [x] Before evaluating a native Nat operation, try for a few steps to unfold the other side to the same call.
- [x] Compare the branches that conditionals take before their other arguments.
- [x] Compare the structures and arguments of two applications of the same projection before reducing it.
- [x] Check dependent applications in groups and borrow argument spans during substitution.
- [x] Reuse the checked types of closed expressions across safe declarations when both IDs survive rollback.
- [x] Unfold functions that discard an argument before comparing calls to them. Track this through wrappers that pass their argument to another constant function.
- [x] Normalization by evaluation for definitional equality (the technique behind the fastest Arena checkers), as a separate engine that can only accept ([#76](https://github.com/itsalissonsilva/lean-ember/issues/76)). It is on by default; `--engine base` turns it off. See [the results](docs/RESULTS.md#lean-4380-rc1-fast-engine) and [the design](docs/NBE.md).
- [x] In the fast engine, compare the arguments of two applications of one constant before reducing them (−29% instructions on the first 138,000 declarations of Mathlib).
- [x] Keep each expression in 16 bytes, with the variables that it reads, so that evaluating it waits less for memory (−14% cycles on the same declarations).
- [x] Check independent declarations in parallel against the environment preceding them. Report the first failure in file order. `--jobs N` checks them in N worker processes (Linux): with the base engine, `std` takes 11.3 s with 4 jobs, 38.8 s with one. See [PARALLEL.md](docs/PARALLEL.md).
- [x] Find line ends with SIMD, and match the usual layout of applications and binders whole, in the reader. This cut the instructions of a run on `init` and `std` by 16–17%, and matching them in a fixed window, eight digits at a time, by another 9–10%.

#### P2. GPU experiments (isolated, only after the CPU checker is complete)

Paused: see [what was found](docs/GPU.md).

- [ ] Remote workflow (Modal / RunPod / Colab with an NVIDIA GPU), with Mojo compatibility verified on the image before use
- [ ] Profile declarations in Mathlib and CFSG-style certificates to find workloads with parallel structure.
- [x] Compare bulk hash-consing of the expression store on a GPU and on the CPU. It is faster, but could save only about 7% of the time.
- [ ] Compare a GPU kernel for batched closed Nat/`decide` evaluation with a CPU version. Include data transfers in end-to-end timing.
- [ ] Keep only what shows a measured end-to-end gain

## License

Lean Ember is licensed under [Apache-2.0](LICENSE). The type checker and inductive-declaration
code are ports of [Lean4Lean](https://github.com/digama0/lean4lean). See [NOTICE](NOTICE)
for attribution.
