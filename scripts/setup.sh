#!/usr/bin/env bash
# Create the pinned toolchain environment (Mojo version is fixed in pyproject.toml / uv.lock).
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$MOJO_LEAN_ROOT"
uv sync --frozen
mojo --version
