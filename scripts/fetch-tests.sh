#!/usr/bin/env bash
# Download the Lean Kernel Arena test suite (tests under 10 MB) into tests/arena/.
# Large exports (init, mathlib, ...) are fetched separately by fetch-large.sh.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
dest="$MOJO_LEAN_ROOT/tests/arena"
mkdir -p "$dest"
cd "$dest"
if [ ! -f lean-arena-tests.tar.gz ]; then
  curl -fsSL -o lean-arena-tests.tar.gz https://arena.lean-lang.org/lean-arena-tests.tar.gz
fi
tar -xzf lean-arena-tests.tar.gz
find . -maxdepth 2 -type d | sort | head -20
echo "good: $(find . -path '*good*' -name '*.ndjson' | wc -l)  bad: $(find . -path '*bad*' -name '*.ndjson' | wc -l)"
