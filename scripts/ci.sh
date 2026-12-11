#!/usr/bin/env bash
# Everything the CI workflow checks, runnable locally:
#   scripts/ci.sh [--jobs N] [--timeout SECONDS]
#
#  1. Python unit tests: the ratchet gate itself and the mutation selftest tooling;
#  2. build;
#  3. bignat differential test;
#  4. the small Arena suite, from the tarball pinned (URL + sha256) in tests/arena-baseline.json,
#     extracted fresh into build/arena-pinned/, and the Nat primitive checks on its init-prelude;
#  5. the ratchet: no wrong verdict, and no test that the baseline records as correct may
#     stop being correct (tests/check_ratchet.py).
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

echo "== bignat"
mojo build -I src tests/unit/bignat_cli.mojo -o build/bignat_cli
python3 tests/unit/test_bignat.py build/bignat_cli 3000

echo "== pinned Arena suite"
PIN_FIELDS=$(python3 -c '
import json, sys
d = json.load(open("tests/arena-baseline.json"))
if not d.get("tarball_url") or not d.get("tarball_sha256"):
    sys.exit("tests/arena-baseline.json lacks tarball_url or tarball_sha256")
print(d["tarball_url"], d["tarball_sha256"])')
read -r URL SHA <<< "$PIN_FIELDS"
PIN=build/arena-pinned
TARBALL=$PIN/lean-arena-tests.tar.gz
mkdir -p "$PIN"
if [ ! -f "$TARBALL" ] || ! echo "$SHA  $TARBALL" | sha256sum --check --status; then
  curl -fsSL -o "$TARBALL.part" "$URL"
  mv "$TARBALL.part" "$TARBALL"
fi
if ! echo "$SHA  $TARBALL" | sha256sum --check --status; then
  echo "The Arena tarball at $URL no longer matches the pinned sha256 $SHA." >&2
  echo "The suite has changed upstream. To move to the new suite: put its sha256 in" >&2
  echo "tests/arena-baseline.json, rerun, and record the new results with" >&2
  echo "  python3 tests/check_ratchet.py build/arena-results.json --suite $PIN/suite --update --allow-removed" >&2
  rm -f "$TARBALL"  # never leave (or let CI cache) a tarball that is not the pinned one
  exit 1
fi
rm -rf "$PIN/suite"
mkdir -p "$PIN/suite"
tar -xzf "$TARBALL" -C "$PIN/suite"

echo "== Nat primitive checks"
python3 tests/unit/test_nat_primitives.py build/mojolean "$PIN/suite/good/init-prelude.ndjson"

echo "== Arena suite ($JOBS jobs, ${TIMEOUT}s per test)"
rm -f build/arena-results.json
# run_arena.py exits 1 on a wrongly accepted bad test; the ratchet reports it in full.
python3 tests/run_arena.py --tests "$PIN/suite" --jobs "$JOBS" --timeout "$TIMEOUT" \
  --json build/arena-results.json || true

echo "== ratchet"
python3 tests/check_ratchet.py build/arena-results.json --suite "$PIN/suite"
