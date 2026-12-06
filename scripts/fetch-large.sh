#!/usr/bin/env bash
# Build the large Arena exports (init, std) locally, as the Arena does: a one-module
# Lake project per test, exported with the `leanexport` binary that ships with the
# Lean toolchain (Lean >= 4.35). Also makes the official `leanchecker` available for
# side-by-side benchmarks.
#
#   scripts/fetch-large.sh [init] [std]
#
# Data goes to $MOJO_LEAN_DATA (default ~/mojo-lean-data), outside the repository and on
# the native Linux filesystem, because the exports are hundreds of MB.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
TOOLCHAIN="leanprover/lean4:v4.36.0"   # the Lean version of the current Arena round
DATA="${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}"
mkdir -p "$DATA"
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi
export PATH="$HOME/.elan/bin:$PATH"
tests=("$@")
[ ${#tests[@]} -eq 0 ] && tests=(init std)
for t in "${tests[@]}"; do
  case "$t" in
    init) mod="Init" ;;
    std) mod="Std" ;;
    *) echo "unknown test $t"; exit 2 ;;
  esac
  dir="$DATA/work/$t"
  mkdir -p "$dir"
  echo "$TOOLCHAIN" > "$dir/lean-toolchain"
  printf 'name = "test"\n\n[[lean_lib]]\nname = "Test"\n' > "$dir/lakefile.toml"
  echo "import $mod" > "$dir/Test.lean"
  (cd "$dir" && lake build Test >/dev/null && lake env "$(elan which leanexport)" Test > "$DATA/$t.ndjson")
  echo "$t: $(wc -c < "$DATA/$t.ndjson") bytes, $(wc -l < "$DATA/$t.ndjson") lines -> $DATA/$t.ndjson"
done
echo "official checker: $(cd "$DATA/work/${tests[0]}" && elan which leanchecker)"
