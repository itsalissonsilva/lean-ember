# Development

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

## Tests

```sh
scripts/fetch-tests.sh    # downloads the small Arena suite into tests/arena/
scripts/test.sh          # runs the bignum differential tests and the Arena suite
```

To run a single export, pass its path to the checker. To see the expected
verdict alongside the result, filter the test runner by the full case name.

```sh
scripts/build.sh
build/mojolean tests/extra/good/binder-domains.ndjson
python3 tests/run_arena.py --tests tests/extra --filter good/binder-domains.ndjson --jobs 1 -v
```

Run `build/mojolean --help` for the command-line options and exit codes.

The [Arena runner](../tests/run_arena.py) reports correct, wrong, declined, and error
counts for each test group, then lists every test without a correct verdict. It exits
with a nonzero status when the checker accepts a bad test.

[The extra tests](../tests/extra/) cover rules that the Arena’s bad tests leave
unexercised. Each bad input has a good twin that differs at the point under test,
with exceptions documented in the generator; bad inputs with the same twin share its file.
The generator also records where the official `leanchecker --from-export` gives another
verdict, and why, in `OFFICIAL_ACCEPTS` and `OFFICIAL_REJECTS`.

```sh
python3 tests/extra/gen.py tests/arena/good/init-prelude.ndjson
python3 tests/extra/gen.py --check-official LEANCHECKER
```

[`diff_official.py`](../tests/diff_official.py) compares verdicts with `leanchecker` on
random declarations of an export and on mutants of them. Each one is checked in a file of
its own, so a disagreement comes with a small reproduction. `leanchecker` must be of the
Lean version of the export.

```sh
python3 tests/diff_official.py ~/mojo-lean-data/init.ndjson --official LEANCHECKER --keep /tmp/diff
```

## Build with a profile

`scripts/build-pgo.sh` makes the same checker as `scripts/build.sh`, optimized with a profile of its own
runs. It needs LLVM 23, and `mojo` on the `PATH` (`source scripts/env.sh`).

| First 138,459 declarations of Mathlib, at `b2159f4` | Instructions |
| --- | ---: |
| `mojo build` | 55.7 G |
| with a profile of the small tests in `tests/extra` | 52.9 G |
| with a profile of `nat-literals`, a real export in `tests/unit/data` (the default) | 49.7 G |
| with a profile of `init` | 49.1 G |

A second profile, taken after inlining, gained nothing. Compare revisions built in the same way.

## Work counters

The work counters are compiled in only with `-D STATS`, so the default build pays nothing
for them. With `scripts/build.sh -D STATS`, `build/mojolean FILE.ndjson --stats` prints
two extra lines after the verdict: totals for `infer`, `whnf`, `whnf_core`, `is_def_eq`,
interning and the declarations the fast engine accepted and left; then which branch of
`is_def_eq_core` answered each call. The counts are per call: `retry_whnf_core` hands off
to a nested call, which is counted again, so the branches add up to the `defeq` total.

## Fast engine

`--engine` selects what checks definitions, theorems, opaques and axioms
([plan](https://github.com/itsalissonsilva/lean-ember/issues/76)). `Char.ofNat`,
`String.ofList` and the values of unsafe and partial definitions always go to `tc.mojo`.

| Value | Meaning |
| --- | --- |
| `base` | `tc.mojo` (slower on large exports, less memory on `init` and `std`) |
| `fast` (default) | the fast engine (`fast.mojo`), then `tc.mojo` for each declaration it does not accept |
| `both` | both; a declaration that only the fast engine accepts ends the run with exit 3 |

`tests/unit/test_engine.py` requires the same output from all three, and `both` must catch
a build whose fast engine accepts everything (`-D FAST_BUG`). With `-D FAST_WHY`, the checker
prints each declaration the fast engine leaves, and why. CI also runs the suite and the extra
tests with `base` and `both` on its checked build, with short sessions (`-D MAX_VALUES`),
small evaluation caches (`-D EVAL_BITS`, `-D CLOSED_BITS`, `-D TYPE_BITS`) and few steps to
compare arguments (`-D ARGS_STEPS`).

## Worker processes

`build/mojolean --jobs N FILE.ndjson` checks declarations in N worker processes on Linux
([PARALLEL.md](PARALLEL.md)). On Linux, `scripts/test.sh` runs
`tests/unit/test_streaming.py` with `--jobs 4` on the released build. CI's checked build
checks every declaration at the end (`-D TASK_BATCH`), rolls back some inductives
(`-D SOFT_STEPS=16`), starts workers on as few as 64 declarations (`-D PAR_BATCH=64`), and
delays recording a failure (`-D FAILURE_DELAY_US`) so other workers run past it. It runs the
streaming tests, the suite and the extra tests with `--jobs 4` and compares every verdict
and diagnostic with the run without workers (`tests/compare_results.py`).
`tests/run_arena.py --checker-option=--jobs --checker-option=4` passes the option to each
run.

## Continuous integration

`scripts/test.sh --ci` runs the same checks as the [CI workflow](../.github/workflows/ci.yml),
which runs each part (`--part`) on its own machine:

| Part | Runs |
| --- | --- |
| `release` | the unit tests, and the Nat primitive, pinned Arena and extra tests on the release build |
| `checked` | the hash map, streaming, Nat primitive, pinned Arena and extra tests on the checked build, which also checks bounds for `unsafe_get` and `unsafe_set` (`-D ASSERT=all`) |
| `pgo` | the streaming, stack, Nat primitive, pinned Arena and extra tests on the [build with a profile](#build-with-a-profile); only with `--part pgo`, as it needs LLVM |
| `workers` | the checked build with `--jobs 4` |
| `base`, `both` | the checked build with that `--engine` |
| `compare` | after the others: the last three must give the verdicts and diagnostics of `checked` |

The Arena baseline pins the contents of the suite, so repacking the tarball without
changing the tests preserves the pin. CI fails on a wrong verdict, a regression
from a previously correct case, or a changed test set. When a case becomes correct
or the Arena changes the suite, update the baseline with the following command.
For an intentional suite change, set `suite_sha256` to the hash reported by CI first.

```sh
python3 tests/check_ratchet.py build/arena-results.json --suite build/arena-pinned/suite --update
```

Pass `--allow-removed` when the new suite drops cases. Baseline updates require zero
wrong verdicts and zero regressions.

## Mutation tests

```sh
source scripts/env.sh
python3 tests/mutation/selftest.py            # 3 mutants at a time, up to about 2 GB each
python3 tests/mutation/selftest.py --list
```

The selftest removes individual `reject(...)` calls and applies the changes in
[the mutant list](../tests/mutation/mutants.py), including changes to proof irrelevance,
eta, universe-level comparison, and Nat literal reduction. Each build runs against
the bad tests and the quick good cases from the Arena and the extra tests.

| Result | Meaning |
| --- | --- |
| `killed` | A bad test is accepted. |
| `breaks-good` | A good test is rejected or crashes. |
| `masked` | The bad tests are still rejected, but a different rule rejects at least one of them. |
| `crashes` | The observed change is a crash or timeout. |
| `survived` | Every bad test gives the same verdict and message as the control. |

[The expected results](../tests/mutation/expected.json) record mutants the suite has yet
to catch. The run fails when a new mutant goes uncaught or a listed mutant is caught,
so the baseline tracks changes in coverage.

The [mutation workflow](../.github/workflows/mutation.yml) runs the selftest on pull requests
that change the checker or these tests, split across machines with `--shard`. It takes longer
than CI, and merging does not wait for it.

## Reproduce the benchmarks

```sh
scripts/fetch-large.sh init std
scripts/bench.sh ~/mojo-lean-data/init.ndjson
```

Use `scripts/fetch-large.sh cslib` to build and export the
[Arena’s pinned CSLib revision](https://github.com/leanprover/lean-kernel-arena/blob/0702640f/tests/cslib.yaml),
then run `scripts/bench.sh ~/mojo-lean-data/cslib.ndjson`. The export uses Lean 4.36.0
and requires several gigabytes for the Mathlib build cache and the NDJSON file.
The fetch script installs [elan](https://github.com/leanprover/elan) if needed.

`scripts/bench.sh` records wall time, peak RSS, and the verdict for `mojolean` and
for the official checker when its toolchain is installed. Lean Ember also reports
how much time it spent reading and checking declarations.

To reproduce the Lean 4.38.0-rc1 comparison on Linux, build each revision with
the pinned Mojo compiler and run it on the same exports. The versioned names keep
the Lean 4.36.0 files in place. The command below counts user-space instructions
on machines that expose a hardware performance counter.

```sh
scripts/fetch-large.sh init-4.38.0-rc1 std-4.38.0-rc1
scripts/build.sh
ulimit -s unlimited
for module in init std; do
  file="${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}/$module-4.38.0-rc1.ndjson"
  sha256sum "$file"
  /usr/bin/time -f 'peak RSS %M KiB' perf stat -e instructions:u -- ./build/mojolean "$file"
done
```

For the [Lean 4.38.0-rc1 Mathlib test](https://arena.lean-lang.org/test/mathlib/),
use a fresh work directory on a Linux filesystem with room for the Lean
toolchain, Lake cache, build and 6.3 GiB export. The following commands run
from the project root after `scripts/build.sh`. They check the exact revision
and export digest before running the checker.

```sh
(
  set -eu
  checker="$PWD/build/mojolean"
  work=$(mktemp -d "$HOME/mathlib-438.XXXXXX")
  echo "Mathlib work directory $work"
  git clone --depth 1 --branch v4.38.0-rc1 https://github.com/leanprover-community/mathlib4.git "$work/mathlib"
  cd "$work/mathlib"
  test "$(git rev-parse HEAD)" = 59eeb892afd065d2c2235b764388c2ea2f47e00b
  lake exe cache get
  lake build Mathlib
  lake env "$(elan which leanexport)" Mathlib > "$work/mathlib.ndjson"
  cd "$work"
  echo "69b9d2463f562f5aef126a74b64629fe55922370edccbbf00540c9c25a46c290  mathlib.ndjson" | sha256sum -c -
  ulimit -s unlimited
  /usr/bin/time -f 'wall %e s, peak RSS %M KiB' perf stat -e instructions:u -- "$checker" mathlib.ndjson
)
```

The Arena counts `instructions` and limits wall time to 4,120 seconds. The
local command counts user-space instructions and runs to completion, so it
also works on a slower machine where the full counter is unavailable.

## Repository layout

- [`src/main.mojo`](../src/main.mojo) implements the command line.
- [`src/mojolean/`](../src/mojolean/) contains the checker.
- [`tests/`](../tests/) contains the Arena runner, unit tests, and mutation tests.
- [`scripts/`](../scripts/) contains the build, test, benchmark, and data-fetching commands.

## Contributing

See the [contribution guide](../CONTRIBUTING.md) for setup, tests, and what to include in a pull request.
