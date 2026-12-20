#!/usr/bin/env python3
"""Check that two run_arena.py result files agree: the same tests, exit codes and, for every
test that was not accepted, the same diagnostic (an accepted test's last line has timings).

    python3 tests/compare_results.py BASE.json OTHER.json
"""
import json
import sys


def main(base_path: str, other_path: str) -> int:
    base = {r["test"]: r for r in json.load(open(base_path))}
    other = {r["test"]: r for r in json.load(open(other_path))}
    if not base:
        sys.exit(f"{base_path}: no results")
    problems = []
    for name in sorted(base.keys() | other.keys()):
        a, b = base.get(name), other.get(name)
        if a is None or b is None:
            problems.append(f"{name}: only in {base_path if b is None else other_path}")
        elif a["exit"] != b["exit"]:
            problems.append(f"{name}: exit {a['exit']} against {b['exit']}: {b['msg'][:150]}")
        elif a["exit"] != 0 and a["msg"] != b["msg"]:
            problems.append(f"{name}: {a['msg'][:150]!r} against {b['msg'][:150]!r}")
    for p in problems:
        print(" ", p)
    print(f"{len(base)} tests compared; {len(problems)} differ")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
