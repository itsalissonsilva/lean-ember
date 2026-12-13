#!/usr/bin/env bash
# Time mojolean (and, if available, the official leanchecker) on one or more exports.
#   scripts/bench.sh FILE.ndjson [FILE.ndjson ...]
# Reports wall time, peak RSS and the verdict; uses GNU time if installed, otherwise Python.
set -uo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"
export PATH="$HOME/.elan/bin:$PATH"
DATA="${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}"

official_checker() (
  name="${1##*/}"
  dir="$DATA/work/${name%.ndjson}"
  if [ ! -f "$dir/lean-toolchain" ]; then
    dir="$DATA/work/init"
  fi
  cd "$dir" 2>/dev/null && elan which leanchecker 2>/dev/null
)
measure() {
  local label=$1; shift
  if /usr/bin/time -f '' true 2> /dev/null; then  # GNU time (BSD time has no -f)
    /usr/bin/time -f "$label wall=%es rss=%MKB exit=%x" bash -c 'ulimit -s unlimited; "$@" > /dev/null' _ "$@"
  else
    # No GNU time: Python 3 (already required) measures wall time and the peak RSS.
    python3 - "$label" "$@" <<'PY'
import resource, subprocess, sys, time
label, cmd = sys.argv[1], sys.argv[2:]
t0 = time.perf_counter()
rc = subprocess.run(["bash", "-c", 'ulimit -s unlimited; "$@" > /dev/null', "_", *cmd]).returncode
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
if sys.platform == "darwin":
    rss //= 1024  # bytes on macOS, KB on Linux
print(f"{label} wall={time.perf_counter() - t0:.2f}s rss={rss}KB exit={rc}")
PY
  fi
}
for f in "$@"; do
  echo "== $f ($(du -h "$f" | cut -f1))"
  measure "mojolean" ./build/mojolean "$f"
  if command -v elan >/dev/null 2>&1 && OFFICIAL="$(official_checker "$f")"; then
    measure "official" "$OFFICIAL" --from-export "$f"
  fi
done
