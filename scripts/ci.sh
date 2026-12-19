#!/usr/bin/env bash
# Compatibility entry point. The test harness lives in test.sh.
set -euo pipefail
exec bash "$(dirname "${BASH_SOURCE[0]}")/test.sh" --ci "$@"
