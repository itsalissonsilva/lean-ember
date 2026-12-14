#!/usr/bin/env bash
# Build large Arena exports locally with the `leanexport` binary bundled with Lean.
# Init and Std use a one-module Lake project. CSLib uses the Arena's pinned checkout.
#
#   scripts/fetch-large.sh [init] [std] [cslib]
#
# Data goes to $MOJO_LEAN_DATA (default ~/mojo-lean-data), outside the repository and on
# the native Linux filesystem, because the exports are hundreds of MB.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
TOOLCHAIN="leanprover/lean4:v4.36.0"   # the Lean version of the current Arena round
# https://github.com/leanprover/lean-kernel-arena/blob/0702640f/tests/cslib.yaml
CSLIB_REV="e60b7760d6300ca790bc6a9adf6ded47f5773953"
DATA="${MOJO_LEAN_DATA:-$HOME/mojo-lean-data}"
mkdir -p "$DATA"
DATA="$(cd "$DATA" && pwd)"
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none --no-modify-path
fi
export PATH="$HOME/.elan/bin:$PATH"

export_module() (
  cd "$1"
  module="$2"
  output="$3"
  lake build "$module" >&2
  exporter="$(elan which leanexport)"
  tmp="$(mktemp "${output}.XXXXXX")"
  trap 'rm -f -- "$tmp"' EXIT
  echo "Exporting $module to $output" >&2
  lake env "$exporter" "$module" > "$tmp"
  mv -f -- "$tmp" "$output"
)

tests=("$@")
[ ${#tests[@]} -eq 0 ] && tests=(init std)
for t in "${tests[@]}"; do
  dir="$DATA/work/$t"
  case "$t" in
    init|std)
      mod="Init"
      [ "$t" = std ] && mod="Std"
      mkdir -p "$dir"
      echo "$TOOLCHAIN" > "$dir/lean-toolchain"
      printf 'name = "test"\n\n[[lean_lib]]\nname = "Test"\n' > "$dir/lakefile.toml"
      echo "import $mod" > "$dir/Test.lean"
      mod="Test"
      ;;
    cslib)
      mod="Cslib"
      mkdir -p "$dir"
      if [ ! -d "$dir/.git" ]; then
        git -C "$dir" init -q
      fi
      if [ "$(git -C "$dir" rev-parse --verify HEAD 2>/dev/null)" != "$CSLIB_REV" ]; then
        git -C "$dir" fetch --depth 1 https://github.com/leanprover/cslib "$CSLIB_REV"
        git -C "$dir" checkout --detach "$CSLIB_REV"
      fi
      if ! git -C "$dir" diff --quiet HEAD --; then
        echo "CSLib checkout has tracked changes: $dir" >&2
        exit 2
      fi
      (cd "$dir" && lake exe cache get)
      ;;
    *) echo "unknown test $t"; exit 2 ;;
  esac
  export_module "$dir" "$mod" "$DATA/$t.ndjson"
  echo "$t: $(wc -c < "$DATA/$t.ndjson") bytes, $(wc -l < "$DATA/$t.ndjson") lines -> $DATA/$t.ndjson"
done
echo "official checker: $(cd "$DATA/work/${tests[0]}" && elan which leanchecker)"
