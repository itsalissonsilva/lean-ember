#!/usr/bin/env python3
"""Run the checker on the Lean Kernel Arena test suite and score it like the Arena.

    python3 tests/run_arena.py [--checker build/mojolean] [--checker-option OPTION]...
                               [--tests tests/arena] [--jobs N] [--timeout SECONDS]
                               [--filter SUBSTRING] [--json results.json] [-v]

A good/ test must be accepted (exit 0) and a bad/ test rejected (exit 1); exit 2 is a
decline, which the Arena ignores for scoring. Anything else is an error. The most
important number is the count of wrongly accepted bad tests, which must be zero.
"""
import argparse
import concurrent.futures as cf
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def run_one(checker: str, options: list, path: Path, timeout: float):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            ["bash", "-c", 'ulimit -s unlimited 2>/dev/null; exec "$0" "$@"', checker, *options, str(path)],
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        code = p.returncode
        out = (p.stdout + p.stderr).strip().splitlines()
        msg = out[-1] if out else ""
    except subprocess.TimeoutExpired:
        code, msg = "timeout", "timeout"
    return code, msg, time.perf_counter() - t0


def classify(expected: str, code) -> str:
    if code == 2:
        return "declined"
    if code in ("timeout",) or code not in (0, 1):
        return "error"
    if expected == "good":
        return "correct" if code == 0 else "wrong"
    return "correct" if code == 1 else "WRONG-ACCEPT"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", default=str(ROOT / "build" / "mojolean"))
    ap.add_argument("--checker-option", action="append", default=[], help="pass an option to the checker (repeatable)")
    ap.add_argument("--tests", default=str(ROOT / "tests" / "arena"))
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--timeout", type=float, default=120.0)
    ap.add_argument("--filter", default="")
    ap.add_argument("--json", default="")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    tests = []
    for expected in ("good", "bad"):
        for f in sorted(Path(args.tests, expected).rglob("*.ndjson")):
            name = f"{expected}/{f.relative_to(Path(args.tests, expected))}"
            if args.filter in name:
                tests.append((expected, name, f))

    results = []
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futs = {pool.submit(run_one, args.checker, args.checker_option, f, args.timeout): (e, n, f) for e, n, f in tests}
        for fut in cf.as_completed(futs):
            e, n, f = futs[fut]
            code, msg, secs = fut.result()
            results.append({"test": n, "expected": e, "exit": code, "outcome": classify(e, code), "msg": msg, "secs": round(secs, 3)})

    results.sort(key=lambda r: r["test"])
    # summary by group
    groups = {}
    for r in results:
        g = r["test"].split("/")[1] if r["test"].count("/") >= 2 else r["test"].split("/")[1].replace(".ndjson", "")
        key = (r["expected"], g)
        groups.setdefault(key, {}).setdefault(r["outcome"], 0)
        groups[key][r["outcome"]] += 1
    print(f"{'set':<6} {'group':<14} {'correct':>7} {'wrong':>6} {'declined':>8} {'error':>6}")
    tot = {}
    for (e, g), c in sorted(groups.items()):
        wrong = c.get("wrong", 0) + c.get("WRONG-ACCEPT", 0)
        print(f"{e:<6} {g:<14} {c.get('correct', 0):>7} {wrong:>6} {c.get('declined', 0):>8} {c.get('error', 0):>6}")
        for kk, vv in c.items():
            tot[kk] = tot.get(kk, 0) + vv
    print(f"total: {len(results)} tests; " + ", ".join(f"{k}={v}" for k, v in sorted(tot.items())))
    bad = [r for r in results if r["outcome"] != "correct"]
    if args.verbose or len(bad) <= 60:
        for r in bad:
            print(f"  {r['outcome']:<13} {r['test']:<55} exit={r['exit']} {r['msg'][:150]}")
    if args.json:
        Path(args.json).write_text(json.dumps(results, indent=1))
    return 1 if tot.get("WRONG-ACCEPT", 0) else 0


if __name__ == "__main__":
    sys.exit(main())
