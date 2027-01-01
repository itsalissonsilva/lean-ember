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

sys.path.insert(0, str(Path(__file__).parents[1] / "extra"))
import gen  # noqa: E402

LARGEST = 4 << 20  # bytes
OPTIONS = [["--engine", "base"], ["--engine", "both"], []] + ([["--jobs", "4"]] if sys.platform == "linux" else [])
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
    # with sorted members, as Lean writes them: the reader looks for copies in other layouts
    return "".join(json.dumps(x, separators=(",", ":"), sort_keys=True) + "\n" for x in lines).encode()


def large_value(prelude):
    """`2 ^ a = 2 ^ b`, where `a` and `b` are the same sum of 3000 numbers, and too large an exponent to
    evaluate. The operands are compared with a bound on the work, which must not count the size of a
    definition used for the first time."""
    x, nat, define, claim, _ = gen._cases_env(prelude, ("Nat", "add"), ("Nat", "pow"))
    add, power = (x.const(x.name("Nat", n)) for n in ("add", "pow"))
    terms = [x.nat(10**6 + n) for n in range(3000)]
    while len(terms) > 1:
        terms = [x.app(add, *terms[i : i + 2]) if i + 1 < len(terms) else terms[i] for i in range(0, len(terms), 2)]
    a, b = define("a", [], nat, terms[0]), define("b", [], nat, terms[0])
    claim("good", x.app(power, x.nat(2), a), x.app(power, x.nat(2), b))
    return x.data()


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
        for prelude in [f for f in files if f.name == "init-prelude.ndjson"]:
            files.append(Path(folder) / "large-value.ndjson")
            files[-1].write_bytes(large_value(prelude))
        results = [r for r in pool.map(lambda f: check(checker, f, folder), files) if r is not None]
    wrong = [w for r in results for w in r]
    if wrong or not results:
        sys.exit("\n".join(wrong) or "no export was repeated")
    print(f"{len(results)} exports with repeated expressions: same verdicts")


if __name__ == "__main__":
    main()
