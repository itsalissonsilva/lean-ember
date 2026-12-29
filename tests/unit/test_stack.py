#!/usr/bin/env python3
"""A valid deep term is accepted when the shell gives the usual stack of 8 MiB (Linux).

    python3 tests/unit/test_stack.py CHECKER
"""
import json
import resource
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

DEPTH = 40_000  # with 8 MiB, the checker runs out of stack at a fraction of it


def export():
    """`def v : A := f (f (… a))`."""
    names = [{"in": i + 1, "str": {"pre": 0, "str": s}} for i, s in enumerate("Afav")]
    axiom = lambda name, type_: {"axiom": {"isUnsafe": False, "levelParams": [], "name": name, "type": type_}}
    rows = names + [
        {"il": 1, "succ": 0}, {"ie": 0, "sort": 1}, axiom(1, 0), {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "forallE": {"binderInfo": "default", "name": 3, "type": 1, "body": 1}}, axiom(2, 2), axiom(3, 1),
        {"ie": 3, "const": {"name": 2, "us": []}}, {"ie": 4, "const": {"name": 3, "us": []}},
    ]
    rows += [{"ie": i, "app": {"fn": 3, "arg": i - 1}} for i in range(5, 5 + DEPTH)]
    rows.append({"def": {"all": [4], "hints": "opaque", "levelParams": [], "name": 4, "safety": "safe", "type": 1,
                         "value": 4 + DEPTH}})
    return "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows)


def usual_stack():
    resource.setrlimit(resource.RLIMIT_STACK, (8 << 20, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def main():
    if sys.platform != "linux":
        return print("Deep term: skipped, the stack is raised only on Linux")
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    if hard != resource.RLIM_INFINITY and hard < 64 << 20:
        return print("Deep term: skipped, the system allows too little stack")
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "deep.ndjson"
        path.write_text(export())
        for options in ([], ["--engine", "base"], ["--jobs", "2"]):
            p = subprocess.run([sys.argv[1], *options, path], capture_output=True, text=True, preexec_fn=usual_stack)
            if p.returncode != 0:
                sys.exit(f"Deep term {options}: exit {p.returncode}: {(p.stdout + p.stderr)[-300:]}")
    print("Deep term: accepted with a stack of 8 MiB")


if __name__ == "__main__":
    main()
