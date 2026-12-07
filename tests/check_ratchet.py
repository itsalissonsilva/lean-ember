#!/usr/bin/env python3
"""Gate an Arena run (the JSON written by tests/run_arena.py --json) against a committed baseline.

    python3 tests/check_ratchet.py RESULTS.json [--baseline tests/arena-baseline.json] [--update]

The run fails when:
  * any test has a wrong verdict (a good test rejected, or a bad test accepted);
  * a test that the baseline records as correct is no longer correct (timeouts and
    crashes included), so the correct count can never go down;
  * the set of tests differs from the baseline (a missing, renamed or empty suite is a
    failure, never a pass);
  * the results file is missing, empty or malformed.

Tests that became correct are reported; rerun with --update to record them. --update
refuses to write a baseline from a run with wrong verdicts or regressions. It drops tests
only with --allow-removed, and only when the pinned tarball_sha256 differs from tests_sha256,
the suite the 'tests' map was recorded from (that is, after moving the pin to a new suite).

With --suite DIR, the results must also name exactly the .ndjson files under DIR.
"""
import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BASELINE = ROOT / "tests" / "arena-baseline.json"
WRONG = ("wrong", "WRONG-ACCEPT")
OUTCOMES = ("correct", "declined", "error") + WRONG  # what tests/run_arena.py writes
BASELINE_OUTCOMES = ("correct", "declined", "error")  # a baseline never records a wrong verdict


def load_results(path: Path) -> dict:
    data = json.loads(path.read_text())
    if not isinstance(data, list) or not data:
        raise ValueError(f"{path}: expected a non-empty JSON list of test results")
    out = {}
    for r in data:
        if not isinstance(r, dict) or not isinstance(r.get("test"), str) or not isinstance(r.get("outcome"), str):
            raise ValueError(f"{path}: malformed entry {r!r}")
        if r["outcome"] not in OUTCOMES:
            raise ValueError(f"{path}: unknown outcome {r['outcome']!r} for {r['test']}")
        if r["test"] in out:
            raise ValueError(f"{path}: duplicate entry for {r['test']}")
        expected = r["test"].split("/")[0]
        if expected not in ("good", "bad") or r.get("expected") != expected:
            raise ValueError(f"{path}: {r['test']}: 'expected' is {r.get('expected')!r}, the path says {expected!r}")
        code = r.get("exit")
        if r["outcome"] == "correct" and (type(code) is not int or code != (0 if expected == "good" else 1)):
            raise ValueError(f"{path}: {r['test']} is marked correct with exit {r.get('exit')!r}")
        out[r["test"]] = r
    return out


def load_baseline(path: Path) -> dict:
    data = json.loads(path.read_text())
    tests = data.get("tests") if isinstance(data, dict) else None
    if not isinstance(tests, dict) or not tests:
        raise ValueError(f"{path}: expected an object with a non-empty 'tests' map")
    for name, outcome in tests.items():
        if outcome not in BASELINE_OUTCOMES:
            raise ValueError(f"{path}: {name}: outcome {outcome!r} is not one of {', '.join(BASELINE_OUTCOMES)}")
    for key in ("tarball_url", "tarball_sha256", "tests_sha256"):
        if not isinstance(data.get(key), str) or not data[key]:
            raise ValueError(f"{path}: missing {key}")
    return data


def check(results: dict, baseline: dict) -> tuple[list, list]:
    """Return (failures, improvements) as lists of human-readable lines."""
    failures, improvements = [], []
    base = baseline["tests"]
    for name, r in sorted(results.items()):
        if r["outcome"] in WRONG:
            failures.append(f"wrong verdict: {name} ({r['outcome']}, exit={r.get('exit')}) {(r.get('msg') or '')[:150]}")
        elif name in base and base[name] == "correct" and r["outcome"] != "correct":
            failures.append(f"regression: {name} was correct, now {r['outcome']} (exit={r.get('exit')}) {(r.get('msg') or '')[:150]}")
        elif name in base and base[name] != "correct" and r["outcome"] == "correct":
            improvements.append(f"now correct: {name} (baseline: {base[name]})")
    for name in sorted(set(base) - set(results)):
        failures.append(f"missing from results: {name}")
    for name in sorted(set(results) - set(base)):
        failures.append(f"not in baseline: {name} ({results[name]['outcome']}); the suite changed, rerun with --update")
    return failures, improvements


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("results")
    ap.add_argument("--baseline", default=str(DEFAULT_BASELINE))
    ap.add_argument("--update", action="store_true", help="write the baseline from these results")
    ap.add_argument("--allow-removed", action="store_true",
                    help="with --update, after moving the pin to a new suite: drop tests it no longer has")
    ap.add_argument("--suite", help="extracted suite directory; the results must cover exactly its tests")
    args = ap.parse_args(argv)

    try:
        results = load_results(Path(args.results))
    except (OSError, ValueError) as e:
        print(f"ratchet: FAIL: cannot read results: {e}")
        return 1

    if args.suite:
        on_disk = {str(p.relative_to(args.suite)) for p in Path(args.suite).rglob("*.ndjson")}
        on_disk = {n for n in on_disk if n.split("/")[0] in ("good", "bad")}
        if not on_disk or on_disk != set(results):
            for n in sorted(on_disk - set(results)):
                print(f"  in the suite but not in the results: {n}")
            for n in sorted(set(results) - on_disk):
                print(f"  in the results but not in the suite: {n}")
            print(f"ratchet: FAIL: the results do not cover exactly the tests in {args.suite}")
            return 1

    baseline_path = Path(args.baseline)
    if args.update:
        if not args.suite:
            print("ratchet: --update needs --suite DIR (the extracted suite the results came from)")
            return 1
        try:
            old = load_baseline(baseline_path)
        except (OSError, ValueError) as e:
            print(f"ratchet: FAIL: cannot read the existing baseline: {e}")
            return 1
        wrong = [n for n, r in results.items() if r["outcome"] in WRONG]
        regressed = [n for n, o in old["tests"].items()
                     if o == "correct" and n in results and results[n]["outcome"] != "correct"]
        removed = sorted(set(old["tests"]) - set(results))
        removed_correct = [n for n in removed if old["tests"][n] == "correct"]
        for n in removed:
            print(f"  removed from the suite: {n} (baseline: {old['tests'][n]})")
        new_suite = old["tarball_sha256"] != old["tests_sha256"]
        if removed_correct and args.allow_removed and not new_suite:
            print("ratchet: --allow-removed only applies after tarball_sha256 is moved to a new suite")
            args.allow_removed = False
        if wrong or regressed or (removed_correct and not args.allow_removed):
            for n in sorted(wrong):
                print(f"  wrong verdict: {n}")
            for n in sorted(regressed):
                print(f"  regression: {n}")
            if removed_correct and not args.allow_removed:
                print(f"ratchet: {len(removed_correct)} correct tests are missing from the results; "
                      "if the suite really changed, rerun with --allow-removed")
            print("ratchet: refusing to update the baseline")
            return 1
        new = dict(old)
        new["tests_sha256"] = old["tarball_sha256"]
        new["tests"] = {n: results[n]["outcome"] for n in sorted(results)}
        baseline_path.write_text(json.dumps(new, indent=1, sort_keys=True) + "\n")
        print(f"ratchet: wrote {baseline_path} ({_summary(new['tests'])})")
        return 0

    try:
        baseline = load_baseline(baseline_path)
    except (OSError, ValueError) as e:
        print(f"ratchet: FAIL: cannot read baseline: {e}")
        return 1
    failures, improvements = check(results, baseline)
    for line in failures:
        print(f"  {line}")
    for line in improvements:
        print(f"  {line}")
    now = {n: r["outcome"] for n, r in results.items()}
    print(f"ratchet: baseline {_summary(baseline['tests'])}; this run {_summary(now)}")
    if failures:
        print(f"ratchet: FAIL ({len(failures)} problems)")
        return 1
    if improvements:
        print("ratchet: OK; record the new correct tests with: python3 tests/check_ratchet.py RESULTS.json --update")
    else:
        print("ratchet: OK")
    return 0


def _summary(outcomes: dict) -> str:
    correct = sum(1 for o in outcomes.values() if o == "correct")
    return f"{correct}/{len(outcomes)} correct"


if __name__ == "__main__":
    sys.exit(main())
