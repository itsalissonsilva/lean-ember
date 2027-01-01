#!/usr/bin/env python3
"""Check `--engine` on tests/extra and the cases below: every engine gives the checker's
verdict and message, and `both` catches the bug planted by `-D FAST_BUG`, where the fast
engine accepts everything.

    python3 tests/unit/test_engine.py CHECKER BUGGY_CHECKER
"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

TESTS = Path(__file__).resolve().parents[1] / "extra"
DISAGREE = "only the fast engine accepts this declaration: "

# One bad declaration of each kind that no bad test in tests/extra has: `\_ : Prop, Prop` as a
# type, and `Prop : Prop`.
HEAD = """{"in":1,"str":{"pre":0,"str":"a"}}
{"ie":0,"sort":0}
{"ie":1,"lam":{"binderInfo":"default","name":1,"type":0,"body":0}}
"""
CASES = {
    "axiom": '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":1}}',
    "opaque": '{"opaque":{"isUnsafe":false,"levelParams":[],"name":1,"type":0,"value":0}}',
    "partial": '{"def":{"hints":"opaque","levelParams":[],"name":1,"safety":"partial","type":1,"value":0}}',
    # a name too long for a worker to pass its message back
    "long": '{"in":2,"str":{"pre":0,"str":"' + "b" * 70000 + '"}}\n'
            '{"ie":2,"const":{"name":2,"us":[]}}\n'
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}',
}
# A second declaration, since workers start only when more than one is waiting.
TAIL = """{"in":3,"str":{"pre":0,"str":"z"}}
{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":0}}
"""
JOBS = [(), ("--jobs", "4")] if sys.platform == "linux" else [()]


def run(checker, test, *options):
    p = subprocess.run([checker, *options, str(test)], capture_output=True, text=True, timeout=300)
    # how many expressions there are depends on those that the base engine needed (`ExprStore.in_table`)
    return p.returncode, re.sub(r"\d+ (ms|expressions)", r"\1", p.stdout + p.stderr)


def check(checker, buggy, test):
    """The failures on `test`, and whether the planted bug changed what `fast` answers."""
    base = run(checker, test, "--engine", "base")
    failures, planted = [], False
    for jobs in JOBS:
        for engine in ((), ("--engine", "base"), ("--engine", "both")):
            got = run(checker, test, *engine, *jobs)
            if got != base:
                failures.append(f"{test.name} {engine} {jobs}: {got}, expected {base}")
        fast = run(buggy, test, "--engine", "fast", *jobs)
        both = run(buggy, test, "--engine", "both", *jobs)
        if fast == base:
            caught = both == base
        else:
            planted = True
            caught = both[0] == 3 and DISAGREE in both[1]
        if not caught:
            failures.append(f"{test.name} {jobs}: both gives {both[0], both[1][:300]} with the planted bug")
    return failures, planted


def main():
    checker, buggy = sys.argv[1:]
    with TemporaryDirectory() as tmp, ThreadPoolExecutor() as pool:
        cases = [Path(tmp) / f"{name}.ndjson" for name in CASES]
        for case, line in zip(cases, CASES.values()):
            case.write_text(HEAD + line + "\n" + TAIL)
        tests = cases + sorted(TESTS.glob("*/*.ndjson"))
        results = list(pool.map(lambda t: check(checker, buggy, t), tests))
    failures = [f for fs, _ in results for f in fs]
    planted = sum(p for _, p in results)
    for case, (_, p) in zip(cases, results):
        if not p:
            failures.append(f"{case.name}: not affected by the planted bug, so it checks nothing")
    print("\n".join(failures) or f"engines: {len(tests)} tests agree; both catches the planted bug in {planted}")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
