#!/usr/bin/env python3
"""Exports that repeat their expressions: the verdict is that of the original.

    python3 tests/unit/test_repeated.py CHECKER DIRECTORY|FILE...

An export has each expression once, so the reader does not look for copies. Here every expression has
two, and the references to it take either one at random.
"""
import json
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LARGEST = 3 << 20  # bytes
OPTIONS = [["--engine", "base"], []] + ([["--jobs", "4"]] if sys.platform == "linux" else [])
# The members that hold expressions, in expressions and in declarations.
MEMBERS = {
    "app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"), "letE": ("type", "value", "body"),
    "proj": ("struct",), "mdata": ("expr",),
}


def members(pairs):
    found = dict(pairs)
    if len(found) != len(pairs):
        raise ValueError("a member occurs twice")
    return found


def repeat(data, rng):
    """The export with two copies of each expression, or None if it is not a usual one."""
    def either(i):
        return 2 * i + rng.randrange(2)

    def declared(v):
        if isinstance(v, list):
            return [declared(x) for x in v]
        if isinstance(v, dict):
            return {m: either(x) if m in ("type", "value", "rhs") and type(x) is int else declared(x) for m, x in v.items()}
        return v

    lines = []
    for line in data.splitlines():
        try:
            row = json.loads(line, object_pairs_hook=members)
            if "ie" in row:
                for copy in range(2):
                    new = {}
                    for m, v in row.items():
                        if m == "ie":
                            v = 2 * v + copy
                        elif m in MEMBERS:
                            v = {n: either(x) if n in MEMBERS[m] else x for n, x in v.items()}
                        new[m] = v
                    lines.append(new)
            else:
                lines.append(row if "in" in row or "il" in row or "meta" in row else declared(row))
        except (ValueError, TypeError, AttributeError, RecursionError):
            return None
    return "".join(json.dumps(x, separators=(",", ":")) + "\n" for x in lines).encode()


def status(checker, path, options):
    return subprocess.run([checker, *options, path], capture_output=True, timeout=300).returncode


def check(checker, path, folder):
    data = repeat(path.read_bytes(), random.Random(path.name))
    if data is None:
        return None
    copy = Path(folder) / f"{abs(hash(path))}.ndjson"
    copy.write_bytes(data)
    wrong = []
    expected = status(checker, path, [])
    for options in OPTIONS:
        found = status(checker, copy, options)
        if found != expected:
            wrong.append(f"{path} {' '.join(options)}: {found}, not {expected}")
    copy.unlink()
    return wrong


def main():
    checker, *places = sys.argv[1:]
    files = []
    for place in map(Path, places):
        files += sorted(place.rglob("*.ndjson")) if place.is_dir() else [place]
    # Those in `perf` take 1 GB each, and test no other rule.
    files = [f for f in files if f.stat().st_size <= LARGEST and f.parent.name != "perf"]
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        results = [r for r in pool.map(lambda f: check(checker, f, folder), files) if r is not None]
    wrong = [w for r in results for w in r]
    if wrong or not results:
        sys.exit("\n".join(wrong) or "no export was repeated")
    print(f"{len(results)} exports with repeated expressions: same verdicts")


if __name__ == "__main__":
    main()
