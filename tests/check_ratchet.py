#!/usr/bin/env python3
"""Gate an Arena run (the JSON written by tests/run_arena.py --json) against a committed baseline.

    python3 tests/check_ratchet.py RESULTS.json [--suite DIR] [--baseline tests/arena-baseline.json] [--update]
    python3 tests/check_ratchet.py --verify-suite DIR

The run fails when:
  * any test has a wrong verdict (a good test rejected, or a bad test accepted);
  * a test that the baseline records as correct is no longer correct (timeouts and
    crashes included), so the correct count can never go down;
  * the set of tests differs from the baseline (a missing, renamed or empty suite is a
    failure, never a pass);
  * the results file is missing, empty or malformed.

Tests that became correct are reported; rerun with --update to record them. --update
refuses to write a baseline from a run with wrong verdicts or regressions. It drops a
test that was correct only with --allow-removed, and only when the pinned suite_sha256
differs from tests_sha256, the suite the 'tests' map was recorded from (that is, after
moving the pin to a new suite).

The pin is on the suite's content, not on the tarball's bytes: suite_sha256 hashes the path
and sha256 of every .ndjson file under good/ and bad/, so a repacked tarball with the same
tests still matches. With --suite DIR, the extracted suite must match the pin, and the
results must name exactly its .ndjson files. --verify-suite DIR checks only the pin.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BASELINE = ROOT / "tests" / "arena-baseline.json"
WRONG = ("wrong", "WRONG-ACCEPT")
OUTCOMES = ("correct", "declined", "error") + WRONG  # what tests/run_arena.py writes
BASELINE_OUTCOMES = ("correct", "declined", "error")  # a baseline never records a wrong verdict


def suite_files(suite: Path) -> list:
    """The suite's tests: every .ndjson file under good/ and bad/, as sorted relative paths."""
    names = (p.relative_to(suite).as_posix() for p in suite.rglob("*.ndjson"))
    return sorted(n for n in names if n.split("/")[0] in ("good", "bad"))


def suite_sha256(suite: Path) -> str:
    """Content hash of a suite: sha256 over 'path NUL sha256(file) LF' for each test, in order."""
    h = hashlib.sha256()
    for name in suite_files(suite):
        h.update(f"{name}\0{hashlib.sha256((suite / name).read_bytes()).hexdigest()}\n".encode())
    return h.hexdigest()


def verify_suite(suite: Path, baseline: dict, baseline_path: Path) -> bool:
    try:
        if not suite_files(suite):
            print(f"ratchet: FAIL: no tests under {suite}/good or {suite}/bad")
            return False
        sha = suite_sha256(suite)
    except (OSError, UnicodeError) as e:
        print(f"ratchet: FAIL: cannot read the suite in {suite}: {e}")
        return False
    if sha != baseline["suite_sha256"]:
        print(f"ratchet: FAIL: the suite in {suite} has content sha256 {sha},")
        print(f"  but {baseline_path} pins {baseline['suite_sha256']}.")
        print("  The Arena published different tests. To move to them, set suite_sha256 to the new")
        print("  value, rerun, and record the results with --update (--allow-removed if tests were dropped).")
        return False
    return True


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
    for key in ("tarball_url", "suite_sha256", "tests_sha256"):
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
    ap.add_argument("results", nargs="?")
    ap.add_argument("--baseline", default=str(DEFAULT_BASELINE))
    ap.add_argument("--update", action="store_true", help="write the baseline from these results")
    ap.add_argument("--allow-removed", action="store_true",
                    help="with --update, after moving the pin to a new suite: drop tests it no longer has")
    ap.add_argument("--suite", help="extracted suite directory; it must match the pin, and the results "
                                    "must cover exactly its tests")
    ap.add_argument("--verify-suite", metavar="DIR", help="only check that DIR matches the pinned suite")
    args = ap.parse_args(argv)

    baseline_path = Path(args.baseline)
    if args.verify_suite:
        if args.results or args.suite or args.update:
            print("ratchet: --verify-suite takes no results, --suite or --update")
            return 1
        try:
            baseline = load_baseline(baseline_path)
        except (OSError, ValueError) as e:
            print(f"ratchet: FAIL: cannot read baseline: {e}")
            return 1
        if not verify_suite(Path(args.verify_suite), baseline, baseline_path):
            return 1
        print(f"ratchet: suite matches the pin ({len(suite_files(Path(args.verify_suite)))} tests)")
        return 0
    if not args.results:
        print("ratchet: give a results file, or --verify-suite DIR")
        return 1

    try:
        results = load_results(Path(args.results))
    except (OSError, ValueError) as e:
        print(f"ratchet: FAIL: cannot read results: {e}")
        return 1

    if args.suite:
        try:
            pinned = load_baseline(baseline_path)
        except (OSError, ValueError) as e:
            print(f"ratchet: FAIL: cannot read baseline: {e}")
            return 1
        if not verify_suite(Path(args.suite), pinned, baseline_path):
            return 1
        on_disk = set(suite_files(Path(args.suite)))
        if not on_disk or on_disk != set(results):
            for n in sorted(on_disk - set(results)):
                print(f"  in the suite but not in the results: {n}")
            for n in sorted(set(results) - on_disk):
                print(f"  in the results but not in the suite: {n}")
            print(f"ratchet: FAIL: the results do not cover exactly the tests in {args.suite}")
            return 1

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
        new_suite = old["suite_sha256"] != old["tests_sha256"]
        if removed_correct and args.allow_removed and not new_suite:
            print("ratchet: --allow-removed only applies after suite_sha256 is moved to a new suite")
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
        new["tests_sha256"] = old["suite_sha256"]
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
    if baseline["suite_sha256"] != baseline["tests_sha256"]:
        failures.append("the pin was moved to a new suite but the baseline was not recorded from it; "
                        "rerun with --suite DIR --update")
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
