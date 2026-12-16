#!/usr/bin/env bash
# Build, run the unit tests, then score the checker on the downloaded Arena test suite.
#   scripts/test.sh [--filter SUBSTRING] [--timeout SECONDS]
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"
[ -d tests/arena/good ] || bash scripts/fetch-tests.sh
bash scripts/build.sh
python3 tests/unit/test_streaming.py build/mojolean
mojo build -I src tests/unit/bignat_cli.mojo -o build/bignat_cli
python3 tests/unit/test_bignat.py build/bignat_cli 3000
mojo run -I src tests/unit/test_scratchmap.mojo
mojo run -I src tests/unit/test_truncate.mojo
python3 tests/unit/test_nat_primitives.py build/mojolean tests/arena/good/init-prelude.ndjson
python3 tests/unit/test_nat_releases.py build/mojolean
mkdir -p results
python3 tests/run_arena.py --json results/arena-small.json "$@"
python3 tests/run_arena.py --tests tests/extra --json results/arena-extra.json
# Every extra test must be correct: a rejected good test fails too, not only an accepted bad one.
python3 -c 'import json, sys; r = json.load(open("results/arena-extra.json")); bad = [t["test"] for t in r if t["outcome"] != "correct"]; sys.exit(f"extra tests not correct: {bad}" if bad or not r else 0)'
