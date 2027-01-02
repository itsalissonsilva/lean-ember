#!/usr/bin/env bash
# Build and test locally, or reproduce the CI checks against the pinned Arena suite.
#   scripts/test.sh [Arena runner options]
#   scripts/test.sh --ci [--part PART] [--jobs N] [--timeout SECONDS]
# The CI workflow runs each PART (release, checked, base, both, workers, pgo) on its own machine, then
# `compare` on their results. Without --part, all but pgo, which needs LLVM, run here.
#   scripts/test.sh --ci --part mutants [--shard I/N] [--jobs N]
# The mutation workflow runs the mutation selftest, one shard per machine.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"

unit_tests() {
  echo "== Python unit tests"
  python3 tests/unit/test_check_ratchet.py
  python3 tests/unit/test_mutation_selftest.py

  echo "== build"
  bash scripts/build.sh
  test -x build/mojolean
  python3 tests/unit/test_streaming.py build/mojolean
  python3 tests/unit/test_stack.py build/mojolean
  # the released build with worker processes, as shipped (their batches start at 2,048);
  # workers need Linux
  if [ "$(uname)" = Linux ]; then
    python3 tests/unit/test_streaming.py build/mojolean --jobs 4
  fi

  echo "== engines"
  mojo build -O1 -D FAST_BUG -I src src/main.mojo -o build/mojolean-bug
  python3 tests/unit/test_engine.py build/mojolean build/mojolean-bug

  echo "== bignat"
  mojo build -D ASSERT=all -I src tests/unit/bignat_cli.mojo -o build/bignat_cli
  python3 tests/unit/test_bignat.py build/bignat_cli 3000

  echo "== hash maps"
  mojo run -I src tests/unit/test_scratchmap.mojo

  echo "== huge pages"
  mojo run -D ASSERT=all -I src tests/unit/test_pages.mojo

  echo "== lines of applications"
  mojo run -D ASSERT=all -I src tests/unit/test_app_lines.mojo

  echo "== expression rollback"
  mojo run -I src tests/unit/test_truncate.mojo
  mojo run -D ASSERT=all -D LARGE_TABLE=65536 -I src tests/unit/test_full_table.mojo
  mojo run -D ASSERT=all -I src tests/unit/test_applications.mojo
  mojo run -D ASSERT=all -I src tests/unit/test_environments.mojo
  mojo run -D ASSERT=all -I src tests/unit/test_copies.mojo

  echo "== dependent applications and closed types"
  mojo run -D ASSERT=all -I src tests/unit/test_app.mojo

  echo "== universe comparison"
  mojo run -I src tests/unit/test_level_comparison.mojo
}

nat_tests() {
  for engine in fast base; do
    python3 tests/unit/test_nat_primitives.py "$1" "$2" --engine $engine
    python3 tests/unit/test_nat_releases.py "$1" --engine $engine
  done
}

# generated_tests PRELUDE: tests/extra/ must be what its generator writes.
generated_tests() {
  rm -rf build/extra-generated
  python3 tests/extra/gen.py "$1" build/extra-generated > /dev/null
  for kind in good bad; do diff -r "build/extra-generated/$kind" "tests/extra/$kind"; done
}

# extra_tests CHECKER JSON: run tests/extra/ and fail unless every test is correct (a rejected
# good test fails too, not only an accepted bad one).
extra_tests() {
  rm -f "$2"
  python3 tests/run_arena.py --checker "$1" --tests tests/extra --jobs "$JOBS" --timeout "$TIMEOUT" \
    --json "$2" || true
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); bad = [t["test"] for t in r if t["outcome"] != "correct"]; sys.exit("no extra tests ran" if not r else f"extra tests not correct: {bad}" if bad else 0)' "$2"
}

run_ci() {
  TIMEOUT=900
  PART=all
  SHARD=0/1
  MUTANT_JOBS=3  # each takes up to 2 GB
  while [ $# -gt 0 ]; do
    case "$1" in
      --jobs|--timeout|--part|--shard)
        if [ $# -lt 2 ]; then
          echo "expected a value for $1" >&2
          exit 2
        fi
        case "$1" in --jobs) JOBS=$2; MUTANT_JOBS=$2 ;; --timeout) TIMEOUT=$2 ;; --part) PART=$2 ;; --shard) SHARD=$2 ;; esac
        shift 2
        ;;
      *) echo "unknown argument $1" >&2; exit 2 ;;
    esac
  done

  case "$PART" in
    all) pinned_suite; release_part; build_checked; checked_part; engine_part base; engine_part both; workers_part; compare_part ;;
    release) pinned_suite; release_part ;;
    pgo) pinned_suite; pgo_part ;;
    checked) pinned_suite; build_checked; checked_part ;;
    workers) pinned_suite; build_checked; workers_part ;;
    base|both) pinned_suite; build_checked; engine_part "$PART" ;;
    compare) compare_part ;;
    mutants) pinned_suite; python3 -u tests/mutation/selftest.py --tests "$PIN/suite" --jobs "$MUTANT_JOBS" --shard "$SHARD" ;;
    *) echo "unknown part $PART" >&2; exit 2 ;;
  esac
}

pinned_suite() {
  echo "== pinned Arena suite"
  URL=$(python3 -c '
import json, sys
d = json.load(open("tests/arena-baseline.json"))
if not d.get("tarball_url") or not d.get("suite_sha256"):
    sys.exit("tests/arena-baseline.json lacks tarball_url or suite_sha256")
print(d["tarball_url"])')
  PIN=build/arena-pinned
  TARBALL=$PIN/lean-arena-tests.tar.gz
  mkdir -p "$PIN"
  # The pin is on the extracted tests' content (tests/check_ratchet.py --verify-suite), so a
  # tarball repacked upstream with the same tests still matches. A download is extracted and
  # verified before it replaces $TARBALL, so CI never caches a tarball that failed the check.
  extract() {  # extract() TARBALL: a fresh $PIN/suite from it
    rm -rf "$PIN/suite"
    mkdir -p "$PIN/suite"
    tar -xzf "$1" -C "$PIN/suite" --no-same-owner
  }
  if [ -f "$TARBALL" ] && extract "$TARBALL" 2> /dev/null && python3 tests/check_ratchet.py --verify-suite "$PIN/suite" > /dev/null; then
    echo "cached tarball matches the pin"
  else
    [ -f "$TARBALL" ] && echo "cached tarball does not match the pin"
    rm -f "$TARBALL" "$TARBALL.part"
    echo "downloading $URL"
    curl -fsSL -o "$TARBALL.part" "$URL"
    if ! extract "$TARBALL.part"; then
      echo "The tarball at $URL could not be extracted." >&2
      rm -f "$TARBALL.part"
      exit 1
    fi
    if ! python3 tests/check_ratchet.py --verify-suite "$PIN/suite"; then
      rm -f "$TARBALL.part"
      exit 1
    fi
    mv "$TARBALL.part" "$TARBALL"
  fi

}

release_part() {
  unit_tests

  echo "== Nat primitive checks"
  nat_tests build/mojolean "$PIN/suite/good/init-prelude.ndjson"

  echo "== Arena suite ($JOBS jobs, ${TIMEOUT}s per test)"
  rm -f build/arena-results.json
  # run_arena.py exits 1 on a wrongly accepted bad test; the ratchet reports it in full.
  python3 tests/run_arena.py --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" \
    --json build/arena-results.json || true

  echo "== ratchet"
  python3 tests/check_ratchet.py build/arena-results.json --suite "$PIN/suite"

  echo "== extra tests"
  generated_tests "$PIN/suite/good/init-prelude.ndjson"
  extra_tests build/mojolean build/arena-extra.json

  echo "== the same exports with repeated expressions"
  python3 tests/unit/test_repeated.py build/mojolean "$PIN/suite" tests/extra
}

pgo_part() {
  echo "== build with a profile: Arena suite, ratchet and extra tests"
  bash scripts/build-pgo.sh
  python3 tests/unit/test_streaming.py build/mojolean
  python3 tests/unit/test_streaming.py build/mojolean --jobs 4
  python3 tests/unit/test_stack.py build/mojolean
  nat_tests build/mojolean "$PIN/suite/good/init-prelude.ndjson"
  rm -f build/arena-results-pgo.json
  python3 tests/run_arena.py --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" \
    --json build/arena-results-pgo.json || true
  python3 tests/check_ratchet.py build/arena-results-pgo.json --suite "$PIN/suite"
  extra_tests build/mojolean build/arena-extra-pgo.json
}

build_checked() {
  # The hot paths index with unsafe_get/unsafe_set, which the default build does not check.
  # -D ASSERT=all checks them too, so the tests also run on a build where an index out of
  # range aborts. The same build compiles the work counters in (-D STATS) and checks that
  # --stats prints them, and it checks every declaration after the whole export is read
  # (-D TASK_BATCH), so declarations are checked against the environment before them, not the
  # environment as read so far. Its low step bound for inductives read while declarations wait
  # (-D SOFT_STEPS) makes some of them roll back and check the waiting declarations first.
  # Its expression tables count as large from the start (-D LARGE_TABLE), so they fill to 15/16.
  # The fast engine soon gives up comparing arguments and unfolds instead (-D ARGS_STEPS).
  # Warnings are errors here: a `match` that misses a kind of expression only gives a warning.
  echo "== build with every index checked and every declaration checked at the end"
  mojo build --Werror -D ASSERT=all -D STATS -D TASK_BATCH=1073741824 -D PAR_BATCH=64 -D SOFT_STEPS=16 \
    -D FAILURE_DELAY_US=200000 -D LARGE_TABLE=65536 -D MAX_VALUES=1000 -D EVAL_BITS=6 \
    -D CLOSED_BITS=5 -D TYPE_BITS=5 -D ARGS_STEPS=64 \
    -I src src/main.mojo -o build/mojolean-checked
}

checked_part() {
  echo "== checked build: hash maps, Nat primitive checks, Arena suite, ratchet and extra tests"
  stats=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --stats --engine base)
  grep -q "^stats: infer [1-9]" <<<"$stats"
  grep -q " rollbacks [1-9]" <<<"$stats"
  grep -q "^stats: defeq settled by same [1-9]" <<<"$stats"
  stats=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --stats)
  grep -q " fast [1-9]" <<<"$stats"  # the fast engine is the default
  mojo run -D ASSERT=all -I src tests/unit/test_scratchmap.mojo
  python3 tests/unit/test_streaming.py build/mojolean-checked
  python3 tests/unit/test_engine_steps.py build/mojolean-checked "$PIN/suite/good/bugs/nat-shift-huge.ndjson"
  python3 tests/unit/test_fast_left.py build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson"
  python3 tests/unit/test_proof_args.py build/mojolean-checked --engine both
  python3 tests/unit/test_projection_chains.py build/mojolean-checked --engine both --stats
  nat_tests build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson"
  rm -f build/arena-results-checked.json
  python3 tests/run_arena.py --checker build/mojolean-checked --tests "$PIN/suite" --jobs "$JOBS" \
    --timeout "$TIMEOUT" --json build/arena-results-checked.json || true
  python3 tests/check_ratchet.py build/arena-results-checked.json --suite "$PIN/suite"
  extra_tests build/mojolean-checked build/arena-extra-checked.json
}

# engine_part ENGINE: the fast engine must not change a verdict or a diagnostic of the base engine.
# In the checked build its sessions are short and its caches small (-D MAX_VALUES, -D EVAL_BITS,
# -D CLOSED_BITS, -D TYPE_BITS).
engine_part() {
  echo "== --engine $1: Arena suite and extra tests"
  results_with "$1" --engine "$1"
}

# results_with NAME OPTION VALUE: the results of the checked build with an option, for compare_part.
results_with() {
  rm -f "build/arena-results-$1.json" "build/arena-extra-$1.json"
  python3 tests/run_arena.py --checker build/mojolean-checked "--checker-option=$2" "--checker-option=$3" \
    --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" --json "build/arena-results-$1.json" || true
  python3 tests/run_arena.py --checker build/mojolean-checked "--checker-option=$2" "--checker-option=$3" \
    --tests tests/extra --jobs "$JOBS" --timeout "$TIMEOUT" --json "build/arena-extra-$1.json" || true
}

workers_part() {
  # The same build with worker processes (--jobs 4) must give every verdict and diagnostic the
  # build gave without them. Workers start on as few as 64 queued declarations (-D PAR_BATCH),
  # so larger tests start them many times while the export is still being read, and some
  # inductives roll back (-D SOFT_STEPS) and wait for them. A worker waits 0.2 s before it
  # records a failure (-D FAILURE_DELAY_US), so the others take the declarations after it.
  [ "$(uname)" = Linux ] || return 0  # workers need Linux
  echo "== worker processes: streaming input, Arena suite and extra tests with --jobs 4"
  python3 tests/unit/test_streaming.py build/mojolean-checked --jobs 4
  results_with jobs --jobs 4
}

compare_part() {
  others=(base both)
  [ "$(uname)" != Linux ] || others+=(jobs)  # see workers_part
  for other in "${others[@]}"; do
    echo "== the results with $other are those of the checked build"
    python3 tests/compare_results.py build/arena-results-checked.json "build/arena-results-$other.json"
    python3 tests/compare_results.py build/arena-extra-checked.json "build/arena-extra-$other.json"
  done
}

JOBS=$(nproc 2>/dev/null || echo 4)
TIMEOUT=120
if [ "${1:-}" = --ci ]; then
  shift
  run_ci "$@"
else
  [ -d tests/arena/good ] || bash scripts/fetch-tests.sh
  unit_tests
  nat_tests build/mojolean tests/arena/good/init-prelude.ndjson
  mkdir -p results
  python3 tests/run_arena.py --json results/arena-small.json "$@"
  generated_tests tests/arena/good/init-prelude.ndjson
  extra_tests build/mojolean results/arena-extra.json
fi
