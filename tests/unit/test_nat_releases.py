#!/usr/bin/env python3
"""Check that the native Nat reducer covers every Lean release with a built-in reference.

`data/nat-literals-lean-4.34.1.ndjson` is a Lean 4.34.1 export of

    theorem natLiterals434 :
        ((2^80 + 5) / 3) % 1000 + (2^80 + 5) % 1000003 + (2^70 &&& (2^69 + 12345))
          + (2^90 >>> 20) + Nat.gcd (2^70 * 3) (6^30) = 1180591620720633083914 := by
      rfl

and `data/nat-literals-lean-4.37.0.ndjson` a Lean 4.37.0 export of

    theorem natLiterals437 :
        (((1 <<< 65536) + 12345) &&& ((1 <<< 65536) + (1 <<< 100))) % 1000003
          + (((1 <<< 65536) + 12345) ||| ((1 <<< 65536) + (1 <<< 100))) % 1000003
          + (((1 <<< 65536) + 12345) ^^^ ((1 <<< 65536) + (1 <<< 100))) % 1000003 = 1581110 := by
      rfl

Without the reference of its release, each export has operations that are unfolded on these
literals and do not finish: the recursion exhausts the stack or memory. The address-space cap
keeps a failing run from taking the machine's memory; the native run needs far less.
"""

import resource
import subprocess
import sys
from pathlib import Path

LIMIT = 8 << 30


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (LIMIT, LIMIT))


def main(*command):
    for release in ("4.34.1", "4.37.0"):
        export = Path(__file__).parent / "data" / f"nat-literals-lean-{release}.ndjson"
        result = subprocess.run([*command, export], capture_output=True, text=True, timeout=20,
                                preexec_fn=limit_memory)
        if result.returncode != 0 or not result.stdout.startswith("accepted"):
            raise AssertionError(f"{export.name}: exit {result.returncode}\n{result.stdout}{result.stderr[-2000:]}")
        print(f"Nat releases: Lean {release} literals reduced natively")


if __name__ == "__main__":
    main(*sys.argv[1:])
