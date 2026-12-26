#!/bin/bash
# run.sh FILE.mojo [args]: run on the laptop's Intel GPU with the patched Mojo nightly
exec flock /tmp/mojo-bench.lock systemd-run --user --scope -q -p MemoryMax=4000M -p MemorySwapMax=0 \
  timeout 110 ~/.cache/uhd630/mojo-uhd630 run -I "$(dirname "$0")" --target-accelerator=opencl:cfl "$@"
