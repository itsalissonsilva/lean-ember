#!/usr/bin/env bash
# Time mojolean (and, if available, the official leanchecker) on one or more exports.
#   scripts/bench.sh FILE.ndjson [FILE.ndjson ...]
# Reports wall time, peak RSS and the verdict; uses GNU time if installed.
set -uo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"
export PATH="$HOME/.elan/bin:$PATH"
OFFICIAL=""
if command -v elan >/dev/null 2>&1 && [ -d "${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}/work/init" ]; then
  OFFICIAL=$(cd "${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}/work/init" && elan which leanchecker 2>/dev/null || true)
fi
measure() {
  local label=$1; shift
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -f "$label wall=%es rss=%MKB exit=%x" bash -c 'ulimit -s unlimited; "$@" > /dev/null' _ "$@"
  else
    local t0=$(date +%s.%N); bash -c 'ulimit -s unlimited; "$@" > /dev/null' _ "$@"; local rc=$?
    echo "$label wall=$(echo "$(date +%s.%N) - $t0" | bc)s exit=$rc"
  fi
}
for f in "$@"; do
  echo "== $f ($(du -h "$f" | cut -f1))"
  measure "mojolean" ./build/mojolean "$f"
  if [ -n "$OFFICIAL" ]; then
    measure "official" "$OFFICIAL" --from-export "$f"
  fi
done
