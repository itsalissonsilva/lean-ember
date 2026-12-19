#!/usr/bin/env bash
# Everything the CI workflow checks, runnable locally:
#   scripts/ci.sh [--jobs N] [--timeout SECONDS]
#
#  1. Python unit tests: the ratchet gate itself and the mutation selftest tooling;
#  2. build;
#  3. bignat differential test;
#  4. the small Arena suite from the tarball at the URL in tests/arena-baseline.json (cached in
#     build/arena-pinned/), extracted fresh and checked against the pinned content hash; then
#     the Nat primitive checks on its init-prelude;
#  5. the ratchet: no wrong verdict, and no test that the baseline records as correct may
#     stop being correct (tests/check_ratchet.py);
#  6. the extra tests (tests/extra/), every one of which must be correct;
#  6b. the normalization-by-evaluation self-check (--nbe-check) on init-prelude (normal forms,
#     weak head normal forms and types), with nothing over budget or declined, and its unit
#     test on free variables (tests/unit/test_nbe.mojo, normal forms and whnf): evaluation
#     and readback must agree with substitution and with the type checker's whnf and infer
#     (docs/NBE.md);
#  7. the hash map test, the Nat primitive checks, the Arena suite, the ratchet and the extra
#     tests again on a build with every assertion enabled (-D ASSERT=all), which also
#     bounds-checks the unsafe_get/unsafe_set accesses of the hot paths; the same build
#     compiles the work counters in (-D STATS), and --stats must print non-zero counts; the
#     NbE self-check runs on it too.
# Any step that fails, or cannot run, fails the script.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"

JOBS=$(nproc 2>/dev/null || echo 4)
TIMEOUT=900
while [ $# -gt 0 ]; do
  case "$1" in
    --jobs) JOBS=$2; shift 2 ;;
    --timeout) TIMEOUT=$2; shift 2 ;;
    *) echo "unknown argument $1" >&2; exit 2 ;;
  esac
done

echo "== Python unit tests"
python3 tests/unit/test_check_ratchet.py
python3 tests/unit/test_mutation_selftest.py

echo "== build"
bash scripts/build.sh
test -x build/mojolean
python3 tests/unit/test_streaming.py build/mojolean

echo "== bignat"
mojo build -I src tests/unit/bignat_cli.mojo -o build/bignat_cli
python3 tests/unit/test_bignat.py build/bignat_cli 3000

echo "== hash maps"
mojo run -I src tests/unit/test_scratchmap.mojo

echo "== expression rollback"
mojo run -I src tests/unit/test_truncate.mojo

echo "== universe comparison"
mojo run -I src tests/unit/test_level_comparison.mojo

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
python3 tests/unit/test_nat_primitives.py build/mojolean "$PIN/suite/good/init-prelude.ndjson"
python3 tests/unit/test_nat_releases.py build/mojolean

echo "== Arena suite ($JOBS jobs, ${TIMEOUT}s per test)"
rm -f build/arena-results.json
# run_arena.py exits 1 on a wrongly accepted bad test; the ratchet reports it in full.
python3 tests/run_arena.py --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" \
  --json build/arena-results.json || true

echo "== ratchet"
python3 tests/check_ratchet.py build/arena-results.json --suite "$PIN/suite"

# extra_tests CHECKER JSON: run tests/extra/ and fail unless every test is correct (a rejected
# good test fails too, not only an accepted bad one).
extra_tests() {
  rm -f "$2"
  python3 tests/run_arena.py --checker "$1" --tests tests/extra --jobs "$JOBS" --timeout "$TIMEOUT" \
    --json "$2" || true
  python3 -c 'import json, sys; r = json.load(open(sys.argv[1])); bad = [t["test"] for t in r if t["outcome"] != "correct"]; sys.exit("no extra tests ran" if not r else f"extra tests not correct: {bad}" if bad else 0)' "$2"
}

echo "== extra tests"
extra_tests build/mojolean build/arena-extra.json

echo "== normalization by evaluation self-check"
nbe=$(build/mojolean "$PIN/suite/good/init-prelude.ndjson" --nbe-check)
tail -1 <<<"$nbe"
grep -q "^nbe check: [1-9][0-9]* normal forms, [1-9][0-9]* whnf results and [1-9][0-9]* types agree; [0-9]* more types by defeq; [0-9]* only modulo lets; 0 over budget; 0 declined" <<<"$nbe"
mojo run -I src tests/unit/test_nbe.mojo

# The hot paths index with unsafe_get/unsafe_set, which the default build does not check.
# -D ASSERT=all checks them too, so the tests also run on a build where an index out of
# range aborts. The same build compiles the work counters in (-D STATS) and checks that
# --stats prints them.
echo "== hash maps, Nat primitive checks, Arena suite, ratchet and extra tests, every index checked (-D ASSERT=all)"
mojo build -D ASSERT=all -D STATS -I src src/main.mojo -o build/mojolean-checked
stats=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --stats)
grep -q "^stats: infer [1-9]" <<<"$stats"
grep -q "^stats: defeq settled by same [1-9]" <<<"$stats"
nbe=$(build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson" --nbe-check)
grep -q "^nbe check: [1-9][0-9]* normal forms, [1-9][0-9]* whnf results and [1-9][0-9]* types agree; [0-9]* more types by defeq; [0-9]* only modulo lets; 0 over budget; 0 declined" <<<"$nbe"
mojo run -D ASSERT=all -I src tests/unit/test_scratchmap.mojo
python3 tests/unit/test_nat_primitives.py build/mojolean-checked "$PIN/suite/good/init-prelude.ndjson"
python3 tests/unit/test_nat_releases.py build/mojolean-checked
rm -f build/arena-results-checked.json
python3 tests/run_arena.py --checker build/mojolean-checked --tests "$PIN/suite" --jobs "$JOBS" \
  --timeout "$TIMEOUT" --json build/arena-results-checked.json || true
python3 tests/check_ratchet.py build/arena-results-checked.json --suite "$PIN/suite"
extra_tests build/mojolean-checked build/arena-extra-checked.json
