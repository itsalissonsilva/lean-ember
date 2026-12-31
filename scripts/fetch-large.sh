#!/usr/bin/env bash
# Build large Arena exports locally with the `leanexport` binary bundled with Lean.
# Init and Std use a one-module Lake project. CSLib uses the Arena's pinned checkout.
#
#   scripts/fetch-large.sh [init] [std] [cslib] [init-4.34.1]
#   scripts/fetch-large.sh init-4.37.0 init-4.38.0-rc1 std-4.38.0-rc1
#
# init-4.34.1 is the Lean 4.34.1 Init export behind the second native Nat reference. Lean 4.34.1
# bundles no `leanexport`, so it uses lean4export v4.34.0 built on that toolchain.
#
# Data goes to $MOJO_LEAN_DATA (default ~/mojo-lean-data), outside the repository and on
# the native Linux filesystem, because the exports are hundreds of MB.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
TOOLCHAIN="leanprover/lean4:v4.36.0"
LEAN4EXPORT_REV="076e8e57707e813375e8f9da8bf989799ace9680"  # lean4export v4.34.0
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
  exporter="${EXPORTER:-$(elan which leanexport)}"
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
  unset EXPORTER
  case "$t" in
    init|std|init-4.37.0|init-4.38.0-rc1|std-4.38.0-rc1)
      mod="Init"
      [[ "$t" == std* ]] && mod="Std"
      version="$TOOLCHAIN"
      [[ "$t" == *-4.* ]] && version="leanprover/lean4:v${t#*-}"
      mkdir -p "$dir"
      echo "$version" > "$dir/lean-toolchain"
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
    init-4.34.1)
      mod="Test"
      mkdir -p "$dir"
      echo "leanprover/lean4:v4.34.1" > "$dir/lean-toolchain"
      printf 'name = "test"\n\n[[lean_lib]]\nname = "Test"\n' > "$dir/lakefile.toml"
      echo "import Init" > "$dir/Test.lean"
      exdir="$DATA/work/lean4export-4.34.1"
      mkdir -p "$exdir"
      [ -d "$exdir/.git" ] || git -C "$exdir" init -q
      if [ "$(git -C "$exdir" rev-parse --verify HEAD 2>/dev/null)" != "$LEAN4EXPORT_REV" ]; then
        git -C "$exdir" fetch --depth 1 https://github.com/leanprover/lean4export "$LEAN4EXPORT_REV"
        git -C "$exdir" checkout --detach "$LEAN4EXPORT_REV"
      fi
      echo "leanprover/lean4:v4.34.1" > "$exdir/lean-toolchain"
      (cd "$exdir" && lake build lean4export >&2)
      export EXPORTER="$exdir/.lake/build/bin/lean4export"
      ;;
    *) echo "unknown test $t"; exit 2 ;;
  esac
  export_module "$dir" "$mod" "$DATA/$t.ndjson"
  echo "$t: $(wc -c < "$DATA/$t.ndjson") bytes, $(wc -l < "$DATA/$t.ndjson") lines -> $DATA/$t.ndjson"
done
echo "official checker: $(cd "$DATA/work/${tests[0]}" && elan which leanchecker)"
