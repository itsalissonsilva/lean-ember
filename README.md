# mojolean

A Lean 4 kernel checker written in [Mojo](https://mojolang.org/). It reads
[lean4export](https://github.com/leanprover/lean4export) NDJSON files, the input format of
the [Lean Kernel Arena](https://arena.lean-lang.org/), and checks every declaration
independently of Lean.

**Status (2026-12-06):** complete CPU checker for the full kernel type theory —
universe polymorphism, definitional equality with proof irrelevance and eta, mutual and
nested inductive types with derived recursors, quotients, Nat and String literals. On the
Arena test suite it gives no wrong verdicts and accepts all of Lean's `Init` library. It is
currently several times slower than the official kernel; see [docs/RESULTS.md](docs/RESULTS.md).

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

## Benchmark

```sh
scripts/fetch-large.sh init std     # builds the large exports with Lean 4.36.0 (as the Arena does)
scripts/bench.sh ~/mojo-lean-data/init.ndjson
```

`bench.sh` times mojolean and, when the toolchain is installed, the official
`leanchecker --from-export` on the same file (wall time, peak RSS, verdict). mojolean also
prints its own split between reading the export and checking declarations.

## Layout

```
src/main.mojo            command line
src/mojolean/            the checker (see docs/ARCHITECTURE.md)
tests/run_arena.py       Arena-style scoring
tests/unit/              bignum differential test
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
