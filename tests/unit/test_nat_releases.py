#!/usr/bin/env python3
"""Check that the native Nat reducer covers every Lean release with a built-in reference.

`data/nat-literals-lean-4.34.1.ndjson` is a Lean 4.34.1 export of

    theorem natLiterals434 :
        ((2^80 + 5) / 3) % 1000 + (2^80 + 5) % 1000003 + (2^70 &&& (2^69 + 12345))
          + (2^90 >>> 20) + Nat.gcd (2^70 * 3) (6^30) = 1180591620720633083914 := by
      rfl

Its div, mod, land, shiftRight and gcd differ from the Lean 4.36.0 ones. Without the 4.34.1
reference they are unfolded on these literals and do not finish: the recursion exhausts the
stack or memory. The address-space cap keeps a failing run from taking the machine's memory;
the native run needs far less.
"""

import resource
import subprocess
import sys
from pathlib import Path

LIMIT = 8 << 30


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT))


def main(*command):
    export = Path(__file__).parent / "data" / "nat-literals-lean-4.34.1.ndjson"
    result = subprocess.run([*command, export], capture_output=True, text=True, timeout=20,
                            preexec_fn=limit_memory)
    if result.returncode != 0 or not result.stdout.startswith("accepted"):
        raise AssertionError(f"{export.name}: exit {result.returncode}\n{result.stdout}{result.stderr[-2000:]}")
    print("Nat releases: Lean 4.34.1 literals reduced natively")


if __name__ == "__main__":
    main(*sys.argv[1:])
