# mojolean

A Lean 4 kernel checker written in [Mojo](https://mojolang.org/). It reads
[lean4export](https://github.com/leanprover/lean4export) NDJSON files, the input format of
the [Lean Kernel Arena](https://arena.lean-lang.org/), and checks every declaration
independently of Lean.

## Roadmap

Ordered by what blocks an Arena submission first, then by measured performance impact.

### P0. Correctness and compatibility (blocks submission)

- [x] Expressions, universe levels (complete level comparison), Nat and String literals
- [x] Definitions, theorems, axioms, opaques, unsafe and partial (mutual) definitions
- [x] Inductive types: mutual, indexed, reflexive, nested; derived recursors compared with the export
- [x] Quotients
- [x] Definitional equality: proof irrelevance, eta, structure eta, unit-like types, lazy delta, Nat offsets
- [x] Every small Arena test (`tutorial/`, `bugs/`, `other/`, `corner-cases/`, `perf/`, `init-prelude`) correct or timed out; no wrong verdicts
- [x] Verify `Nat` and the declarations used by native Nat arithmetic, including their dependencies.
- [x] Primitive checks for `Bool`, `Char.ofNat` and `String.ofList` as in Lean4Lean; `Eq` is checked when the quotient module is initialised.
- [ ] Large Arena tests. Accepted `init`, `std`, and `cslib` (see [the benchmark results](docs/RESULTS.md)). Remaining exports are `cedar`, `mathlib`, `navier-stokes-euler`, `reachability`, and `con-leche`.
- [x] Stream NDJSON exports through a reusable input buffer.
- [ ] Differential testing against the official kernel and nano-lean/Gruszka on every Arena export, per declaration
- [ ] Arena submission. The [draft checker definition](arena/mojolean.yaml) targets the streaming build and passed a build and smoke test in the Arena's Nix shell. Upstream Mojo registration and a public release are pending.

### P1. CPU performance (measured, in order of expected payoff)

Each item is measured against the previous build on the same exports; see [the benchmark results](docs/RESULTS.md).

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

### P2. GPU experiments (isolated, only after the CPU checker is complete)

- [ ] Remote workflow (Modal / RunPod / Colab with an NVIDIA GPU), with Mojo compatibility verified on the image before use
- [ ] Measure first: per-declaration time profile on Mathlib/CFSG-style certificates, to find workloads with real parallel structure
- [ ] Candidate kernels, each with a CPU twin and end-to-end timing including transfers: bulk hash-consing of the expression store; batched closed Nat/`decide` evaluation
- [ ] Keep only what shows a measured end-to-end gain

## Requirements

- Linux x86-64 (x86-64-v3) or ARM64, or macOS on Apple silicon; on Windows use WSL 2
  (Mojo does not run natively on Windows).
- [uv](https://docs.astral.sh/uv/) (installs the pinned Mojo compiler), Python 3, a C compiler (linker).
- For the large Arena tests and the official comparison checker:
  [elan](https://github.com/leanprover/elan) (installed by `scripts/fetch-large.sh` if missing).

## Build

```sh
scripts/setup.sh      # installs Mojo 1.2.0 (pinned in pyproject.toml / uv.lock) into ~/.cache/mojo-lean-venv
scripts/build.sh      # -> build/mojolean
```

## Run

```sh
build/mojolean FILE.ndjson
```

Exit status follows the Arena: `0` accepted, `1` rejected, `2` declined (input uses
something unsupported; never an unchecked acceptance), `3` internal error. The last line
names the declaration and the reason. Run with `ulimit -s unlimited` for deeply nested
terms.

## Test

```sh
scripts/fetch-tests.sh    # downloads the Arena test tarball into tests/arena/ (8.4 MB)
scripts/test.sh           # bignum differential tests + every Arena test, scored like the Arena
```

`tests/run_arena.py` prints a table per test group (correct / wrong / declined / error) and
lists every non-correct test. Its exit status is non-zero if any bad test is accepted.

`tests/extra/` holds a few more tests in the same layout, for kernel rules that no Arena bad
test exercises (found by the mutation selftest below). Each bad test has a good twin that
differs only in the point under test (with the exceptions noted in the generator), and every
test gives the same verdict with the official `leanchecker --from-export`, except the bad tests
of the `Bool`, `Char.ofNat` and `String.ofList` primitives. Those follow Lean4Lean, which checks
the primitives' shapes. The official C++ kernel checks none of them and accepts these tests,
including two that prove `∀ p : Prop, p` from a string literal without using any axiom
(`OFFICIAL_ACCEPTS` in the generator). `python3 tests/extra/gen.py
tests/arena/good/init-prelude.ndjson` regenerates them; `python3 tests/extra/gen.py
--check-official LEANCHECKER` checks the official verdicts.

### Continuous integration

`scripts/ci.sh` runs what the CI workflow (`.github/workflows/ci.yml`) runs: the unit tests, the
build, the bignum test, the hash map test, the Nat primitive checks, and the small Arena suite
pinned in `tests/arena-baseline.json`. The last three run again on a `-D ASSERT=all` build,
which also bounds-checks the `unsafe_get`/`unsafe_set` accesses of the hot paths. The pin is a hash of the tests' content, not of the
tarball, so a repacked tarball with the same tests still matches. `tests/check_ratchet.py` then gates the run
against that baseline. The run fails on any wrong verdict, on any test the baseline records as
correct that is no longer correct (timeouts included), and on any change to the set of tests.
When a test becomes correct, or the Arena publishes different tests (set `suite_sha256` to the
hash the failing run prints), record it with

```sh
python3 tests/check_ratchet.py build/arena-results.json --suite build/arena-pinned/suite --update
```

adding `--allow-removed` when a new suite drops tests. `--update` refuses to write a baseline
with wrong verdicts or regressions.

### Mutation selftest

```sh
source scripts/env.sh
python3 tests/mutation/selftest.py            # 3 mutants at a time, up to ~2 GB of memory each
python3 tests/mutation/selftest.py --list     # the mutants, without running them
```

The selftest weakens one kernel rule at a time and checks whether a bad Arena test notices. It
removes each `reject(...)` call in turn, and also applies the hand-written mutants in
`tests/mutation/mutants.py`: proof irrelevance, eta, level comparison, Nat literal reduction and
so on. Each mutant is built and run on every bad test (the Arena's and `tests/extra`'s), on the
quick good tests listed in `tests/mutation/quick-good.txt` and on the good tests in
`tests/extra`. It is reported as one of:

- *killed*: some bad test is accepted;
- *breaks-good*: some good test is rejected or crashes;
- *masked*: every bad test is still refused, but at least one now with a different message, so
  something else still rejects it and no test pins the rule on its own;
- *crashes*: the only change is a crash or a timeout (a timeout never counts as caught);
- *survived*: no bad test reaches the rule.

`tests/mutation/expected.json` lists every mutant that is not caught. A new uncaught mutant fails
the run; it is a gap in the test suite, and a bad test worth writing. So does a listed mutant
that is now caught.

## Benchmark

```sh
scripts/fetch-large.sh init std     # builds the large exports with Lean 4.36.0 (as the Arena does)
scripts/bench.sh ~/mojo-lean-data/init.ndjson
```

For the full CSLib export, run `scripts/fetch-large.sh cslib` and then
`scripts/bench.sh ~/mojo-lean-data/cslib.ndjson`. The fetch script uses the
[Arena's pinned CSLib revision](https://github.com/leanprover/lean-kernel-arena/blob/0702640f/tests/cslib.yaml)
and downloads the Mathlib build cache. Allow several gigabytes for the cache and export.

`bench.sh` times mojolean and, when the toolchain is installed, the official
`leanchecker --from-export` on the same file (wall time, peak RSS, verdict). mojolean also
prints its own split between reading the export and checking declarations.

## Layout

```
src/main.mojo            command line
src/mojolean/            the checker (see docs/ARCHITECTURE.md)
tests/run_arena.py       Arena-style scoring
tests/unit/              bignum differential test, hash map and expression rollback tests
scripts/                 setup, build, test, benchmark, data fetching
docs/                    architecture, results, roadmap
```

## Contributing

- Keep the port readable side by side with Lean4Lean: function names in `tc.mojo` and
  `inductive.mojo` follow Lean4Lean's.
- Every change must keep `scripts/test.sh` at zero wrong verdicts; performance changes
  must report before/after numbers on the same exports (docs/RESULTS.md).
- Unsupported features must decline (exit 2), never accept.
- Mojo 1.2 specifics: pass store fields by value (`exprs.ga(e)`, not `exprs.a[Int(e)]`)
  when calling a method that mutates the store; `String` length is `byte_length()`.

## License

Apache-2.0. The type checker and inductive-declaration code are ports of
[Lean4Lean](https://github.com/digama0/lean4lean) (Apache-2.0); see [NOTICE](NOTICE).
