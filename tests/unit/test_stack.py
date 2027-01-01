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


def export(kind):
    """`def v : A := e`, where `e` is `f (f (… a))`, `g a a …`, or a `let` or function with that body."""
    names = [{"in": i + 1, "str": {"pre": 0, "str": s}} for i, s in enumerate("Afav")]
    axiom = lambda name, type_: {"axiom": {"isUnsafe": False, "levelParams": [], "name": name, "type": type_}}
    rows = names + [
        {"il": 1, "succ": 0}, {"ie": 0, "sort": 1}, axiom(1, 0), {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "forallE": {"binderInfo": "default", "name": 3, "type": 1, "body": 1}}, axiom(2, 2), axiom(3, 1),
        {"ie": 3, "const": {"name": 2, "us": []}}, {"ie": 4, "const": {"name": 3, "us": []}},
    ]
    last, type_ = 4, 1
    def add(**expr):
        nonlocal last
        last += 1
        rows.append({**expr, "ie": last})
        return last
    def chain(key, body):
        for _ in range(DEPTH):
            body = add(**{key: {"binderInfo": "default", "name": 3, "type": 1, "body": body}})
        return body
    if kind == "argument":
        value = 4
        for _ in range(DEPTH):
            value = add(app={"fn": 3, "arg": value})
    elif kind == "let":
        value = 4
        for _ in range(DEPTH):
            value = add(letE={"name": 3, "nondep": False, "type": 1, "value": 4, "body": value})
    else:
        type_, value = chain("forallE", 1), chain("lam", 4)
        if kind == "spine":
            rows.append({"in": 5, "str": {"pre": 0, "str": "g"}})
            rows.append(axiom(5, type_))
            type_, value = 1, add(const={"name": 5, "us": []})
            for _ in range(DEPTH):
                value = add(app={"fn": value, "arg": 4})
    rows.append({"def": {"all": [4], "hints": "opaque", "levelParams": [], "name": 4, "safety": "safe", "type": type_,
                         "value": value}})
    return "".join(json.dumps(row, separators=(",", ":"), sort_keys=True) + "\n" for row in rows)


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
        for kind in ("argument", "spine", "function", "let"):
            path.write_text(export(kind))
            for options in ([], ["--engine", "base"], ["--jobs", "2"]):
                p = subprocess.run([sys.argv[1], *options, path], capture_output=True, text=True, preexec_fn=usual_stack)
                if p.returncode != 0:
                    sys.exit(f"Deep {kind} {options}: exit {p.returncode}: {(p.stdout + p.stderr)[-300:]}")
    print("Deep terms: accepted with a stack of 8 MiB")


if __name__ == "__main__":
    main()
