#!/usr/bin/env bash
# Build the checker into build/mojolean (optimized). Usage: scripts/build.sh [extra mojo flags]
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"
mkdir -p build
mojo build -I src "$@" src/main.mojo -o build/mojolean
echo "built build/mojolean with $(mojo --version)"
