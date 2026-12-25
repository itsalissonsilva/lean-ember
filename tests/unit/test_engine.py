#!/usr/bin/env python3
"""Check `--engine` on tests/extra: every engine gives the checker's verdict and message, and
`both` catches the bug planted by `-D FAST_BUG`, where the fast engine accepts everything.

    python3 tests/unit/test_engine.py CHECKER BUGGY_CHECKER
"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

TESTS = Path(__file__).resolve().parents[1] / "extra"
DISAGREE = "only the fast engine accepts this declaration: "
JOBS = [(), ("--jobs", "4")] if sys.platform == "linux" else [()]


def run(checker, test, *options):
    p = subprocess.run([checker, *options, str(test)], capture_output=True, text=True, timeout=300)
    return p.returncode, re.sub(r"\d+ ms", "ms", p.stdout + p.stderr)


def check(checker, buggy, test):
    """The failures on `test`, and whether the planted bug made `fast` accept a bad test."""
    base = run(checker, test)
    failures, planted = [], False
    for jobs in JOBS:
        for engine in ("base", "fast", "both"):
            got = run(checker, test, "--engine", engine, *jobs)
            if got != base:
                failures.append(f"{test.name} --engine {engine} {jobs}: {got}, expected {base}")
        if base[0] == 0:
            continue
        fast = run(buggy, test, "--engine", "fast", *jobs)
        both = run(buggy, test, "--engine", "both", *jobs)
        if both != base and not (both[0] == 3 and DISAGREE in both[1]):
            failures.append(f"{test.name} {jobs}: both gives {both} with the planted bug")
        if fast[0] == 0:
            planted = True
            if both[0] != 3:
                failures.append(f"{test.name} {jobs}: both misses the planted bug: {both}")
    return failures, planted


def main():
    checker, buggy = sys.argv[1:]
    tests = sorted(TESTS.glob("*/*.ndjson"))
    with ThreadPoolExecutor() as pool:
        results = list(pool.map(lambda t: check(checker, buggy, t), tests))
    failures = [f for fs, _ in results for f in fs]
    planted = sum(p for _, p in results)
    if planted == 0:
        failures.append("the planted bug makes no bad test pass, so this test checks nothing")
    print("\n".join(failures) or f"engines: {len(tests)} tests agree; both catches the planted bug in {planted}")
    return bool(failures)


if __name__ == "__main__":
    sys.exit(main())
