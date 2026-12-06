#!/usr/bin/env bash
# Source this file to put the pinned Mojo toolchain on PATH.
#   source scripts/env.sh
# The virtual environment lives outside the repository so that a checkout on a
# Windows drive (WSL /mnt/c) does not slow down the toolchain.
export UV_PROJECT_ENVIRONMENT="${UV_PROJECT_ENVIRONMENT:-$HOME/.cache/mojo-lean-venv}"
export UV_LINK_MODE=copy
export PATH="$UV_PROJECT_ENVIRONMENT/bin:$HOME/.local/bin:$PATH"
MOJO_LEAN_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export MOJO_LEAN_ROOT
