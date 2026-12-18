<p align="center">
  <img src=".github/lean-ember-banner.png" width="860" alt="Lean Ember, with a flame shaped like a lambda">
</p>

<p align="center">
  <a href="#quick-start">Quick start</a> ·
  <a href="#benchmarks">Benchmarks</a> ·
  <a href="docs/ROADMAP.md">Roadmap</a> ·
  <a href="docs/ARCHITECTURE.md">Architecture</a>
</p>

An independent implementation of the Lean 4 kernel gives us a second way to verify the same
proofs. Lean Ember is written in [Mojo](https://mojolang.org/) to see how much time and memory it
takes to recheck a full Lean library on a single CPU core.

The checker streams [lean4export](https://github.com/leanprover/lean4export) NDJSON files, the input
format used by the [Lean Kernel Arena](https://arena.lean-lang.org/). It reuses its input buffer and
derives recursors and quotient declarations as it checks the export.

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

Lean Ember and Lean 4.36.0’s official checker accepted the full `Init`, `Std`, and CSLib
exports in paired runs on hosted Ubuntu 22.04. These measurements used Mojo 1.2.0.

| Export | Lean Ember wall time | Official checker wall time |
| --- | ---: | ---: |
| `Init` | 33.69 s | 56.27 s |
| `Std` | 75.46 s | 113.57 s |
| CSLib | 463.24 s | 649.89 s |

See the [benchmark report](docs/RESULTS.md) for peak memory, Arena limits, and earlier runs.

## Development

The [development guide](docs/DEVELOPMENT.md) covers the Arena suite, CI, mutation tests,
and how to reproduce the benchmarks. The [roadmap](docs/ROADMAP.md) tracks the work on
correctness, CPU performance, and GPU experiments.

## License

Lean Ember is licensed under [Apache-2.0](LICENSE). The type checker and inductive-declaration
code are ports of [Lean4Lean](https://github.com/digama0/lean4lean). See [NOTICE](NOTICE)
for attribution.
