#!/usr/bin/env bash
# Build and test locally, or reproduce the CI checks against the pinned Arena suite.
#   scripts/test.sh [Arena runner options]
#   scripts/test.sh --ci [--jobs N] [--timeout SECONDS]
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
  # the released build with worker processes, as shipped (their batches start at 2,048);
  # workers need Linux
  if [ "$(uname)" = Linux ]; then
    python3 tests/unit/test_streaming.py build/mojolean --jobs 4
  fi

  echo "== engines"
  mojo build -O1 -D FAST_BUG -I src src/main.mojo -o build/mojolean-bug
  python3 tests/unit/test_engine.py build/mojolean build/mojolean-bug

  echo "== bignat"
  mojo build -I src tests/unit/bignat_cli.mojo -o build/bignat_cli
  python3 tests/unit/test_bignat.py build/bignat_cli 3000

  echo "== hash maps"
  mojo run -I src tests/unit/test_scratchmap.mojo

  echo "== expression rollback"
  mojo run -I src tests/unit/test_truncate.mojo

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
  while [ $# -gt 0 ]; do
    case "$1" in
      --jobs|--timeout)
        if [ $# -lt 2 ]; then
          echo "expected a value for $1" >&2
          exit 2
        fi
        if [ "$1" = --jobs ]; then JOBS=$2; else TIMEOUT=$2; fi
        shift 2
        ;;
      *) echo "unknown argument $1" >&2; exit 2 ;;
    esac
  done

  unit_tests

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
  extra_tests build/mojolean build/arena-extra.json

  # The hot paths index with unsafe_get/unsafe_set, which the default build does not check.
  # -D ASSERT=all checks them too, so the tests also run on a build where an index out of
  # range aborts. The same build compiles the work counters in (-D STATS) and checks that
  # --stats prints them, and it checks every declaration after the whole export is read
  # (-D TASK_BATCH), so declarations are checked against the environment before them, not the
  # environment as read so far. Its low step bound for inductives read while declarations wait
  # (-D SOFT_STEPS) makes some of them roll back and check the waiting declarations first.
  # Its expression tables count as large from the start (-D LARGE_TABLE), so they fill to 15/16.
  echo "== hash maps, Nat primitive checks, Arena suite, ratchet and extra tests, every index checked and every declaration checked at the end"
  mojo build -D ASSERT=all -D STATS -D TASK_BATCH=1073741824 -D PAR_BATCH=64 -D SOFT_STEPS=16 \
    -D FAILURE_DELAY_US=200000 -D LARGE_TABLE=65536 -D MAX_VALUES=1000 -D EVAL_BITS=6 \
    -I src src/main.mojo -o build/mojolean-checked
  stats=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --stats --engine base)
  grep -q "^stats: infer [1-9]" <<<"$stats"
  grep -q " rollbacks [1-9]" <<<"$stats"
  grep -q "^stats: defeq settled by same [1-9]" <<<"$stats"
  stats=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --stats)
  grep -q " fast [1-9]" <<<"$stats"  # the fast engine is the default
  mojo run -D ASSERT=all -I src tests/unit/test_scratchmap.mojo
  python3 tests/unit/test_streaming.py build/mojolean-checked
  nat_tests build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson"
  rm -f build/arena-results-checked.json
  python3 tests/run_arena.py --checker build/mojolean-checked --tests "$PIN/suite" --jobs "$JOBS" \
    --timeout "$TIMEOUT" --json build/arena-results-checked.json || true
  python3 tests/check_ratchet.py build/arena-results-checked.json --suite "$PIN/suite"
  extra_tests build/mojolean-checked build/arena-extra-checked.json

  # The fast engine must not change a verdict or a diagnostic of the base engine. In this build
  # its sessions are short and its cache is small (-D MAX_VALUES, -D EVAL_BITS).
  echo "== base engine and both: step count, Arena suite and extra tests"
  python3 tests/unit/test_engine_steps.py build/mojolean-checked "$PIN/suite/good/bugs/nat-shift-huge.ndjson"
  for engine in base both; do
    rm -f build/arena-results-$engine.json build/arena-extra-$engine.json
    python3 tests/run_arena.py --checker build/mojolean-checked --checker-option=--engine --checker-option=$engine \
      --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" --json build/arena-results-$engine.json || true
    python3 tests/compare_results.py build/arena-results-checked.json build/arena-results-$engine.json
    python3 tests/run_arena.py --checker build/mojolean-checked --checker-option=--engine --checker-option=$engine \
      --tests tests/extra --jobs "$JOBS" --timeout "$TIMEOUT" --json build/arena-extra-$engine.json || true
    python3 tests/compare_results.py build/arena-extra-checked.json build/arena-extra-$engine.json
  done

  # The same build with worker processes (--jobs 4) must give every verdict and diagnostic the
  # build gave without them. Workers start on as few as 64 queued declarations (-D PAR_BATCH),
  # so larger tests start them many times while the export is still being read, and some
  # inductives roll back (-D SOFT_STEPS) and wait for them. A worker waits 0.2 s before it
  # records a failure (-D FAILURE_DELAY_US), so the others take the declarations after it.
  [ "$(uname)" = Linux ] || return 0  # workers need Linux
  echo "== worker processes: streaming input, Arena suite and extra tests with --jobs 4"
  python3 tests/unit/test_streaming.py build/mojolean-checked --jobs 4
  rm -f build/arena-results-jobs.json build/arena-extra-jobs.json
  python3 tests/run_arena.py --checker build/mojolean-checked --checker-option=--jobs --checker-option=4 \
    --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" --json build/arena-results-jobs.json || true
  python3 tests/compare_results.py build/arena-results-checked.json build/arena-results-jobs.json
  python3 tests/run_arena.py --checker build/mojolean-checked --checker-option=--jobs --checker-option=4 \
    --tests tests/extra --jobs "$JOBS" --timeout "$TIMEOUT" --json build/arena-extra-jobs.json || true
  python3 tests/compare_results.py build/arena-extra-checked.json build/arena-extra-jobs.json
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
  extra_tests build/mojolean results/arena-extra.json
fi
