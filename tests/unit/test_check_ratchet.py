#!/usr/bin/env python3
"""Tests for tests/check_ratchet.py: every way a run should be refused is refused.

    python3 tests/unit/test_check_ratchet.py
"""
import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_ratchet  # noqa: E402


def result(test, outcome, exit_code=None):
    if exit_code is None:
        exit_code = {"correct": 0 if test.startswith("good/") else 1, "timeout": "timeout"}.get(outcome, 2)
    return {"test": test, "expected": test.split("/")[0], "exit": exit_code, "outcome": outcome, "msg": "", "secs": 0.1}


BASE = {
    "good/a.ndjson": "correct",
    "good/b.ndjson": "correct",
    "bad/c.ndjson": "correct",
    "bad/d.ndjson": "declined",
}


class RatchetTest(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.tmp = Path(self.dir.name)
        self.baseline = self.tmp / "baseline.json"
        self.baseline.write_text(json.dumps({"tarball_url": "u", "suite_sha256": "x", "tests_sha256": "x", "tests": BASE}))

    def tearDown(self):
        self.dir.cleanup()

    def run_gate(self, results, *extra, raw=None):
        path = self.tmp / "results.json"
        path.write_text(raw if raw is not None else json.dumps(results))
        out = io.StringIO()
        if "--update" in extra and "--suite" not in extra and isinstance(results, list):
            extra = (*extra, "--suite", str(self.make_suite([r["test"] for r in results if isinstance(r, dict)])))
        self.before_run = self.baseline.read_text() if self.baseline.exists() else None
        with contextlib.redirect_stdout(out):
            code = check_ratchet.main([str(path), "--baseline", str(self.baseline), *extra])
        return code, out.getvalue()

    def same_as_baseline(self, **changes):
        outcomes = dict(BASE, **changes)
        return [result(t, o) for t, o in outcomes.items()]

    def test_unchanged_run_passes(self):
        code, out = self.run_gate(self.same_as_baseline())
        self.assertEqual(code, 0, out)
        self.assertIn("ratchet: OK", out)

    def test_wrong_accept_fails(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/c.ndjson": "WRONG-ACCEPT"}))
        self.assertEqual(code, 1, out)
        self.assertIn("wrong verdict: bad/c.ndjson", out)

    def test_wrong_accept_fails_even_if_baseline_was_not_correct(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/d.ndjson": "WRONG-ACCEPT"}))
        self.assertEqual(code, 1, out)

    def test_good_test_rejected_fails(self):
        code, out = self.run_gate(self.same_as_baseline(**{"good/a.ndjson": "wrong"}))
        self.assertEqual(code, 1, out)

    def test_timeout_on_previously_correct_test_fails(self):
        code, out = self.run_gate(self.same_as_baseline(**{"good/b.ndjson": "error"}))
        self.assertEqual(code, 1, out)
        self.assertIn("regression: good/b.ndjson", out)

    def test_decline_on_previously_correct_test_fails(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/c.ndjson": "declined"}))
        self.assertEqual(code, 1, out)

    def test_missing_test_fails(self):
        results = [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
        code, out = self.run_gate(results)
        self.assertEqual(code, 1, out)
        self.assertIn("missing from results: good/a.ndjson", out)

    def test_unknown_test_fails(self):
        code, out = self.run_gate(self.same_as_baseline() + [result("good/new.ndjson", "correct")])
        self.assertEqual(code, 1, out)
        self.assertIn("not in baseline: good/new.ndjson", out)

    def test_empty_results_fail(self):
        code, out = self.run_gate([])
        self.assertEqual(code, 1, out)

    def test_malformed_results_fail(self):
        for raw in ("", "{", '{"test": 1}', "[1, 2]", '[{"test": "good/a.ndjson"}]'):
            with self.subTest(raw=raw):
                code, out = self.run_gate(None, raw=raw)
                self.assertEqual(code, 1, out)

    def test_duplicate_results_fail(self):
        code, out = self.run_gate(self.same_as_baseline() + [result("good/a.ndjson", "correct")])
        self.assertEqual(code, 1, out)

    def test_missing_results_file_fails(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check_ratchet.main([str(self.tmp / "nope.json"), "--baseline", str(self.baseline)])
        self.assertEqual(code, 1)

    def test_missing_or_empty_baseline_fails(self):
        for content in (None, "", "{}", '{"tests": {}}'):
            with self.subTest(content=content):
                if content is None:
                    self.baseline.unlink(missing_ok=True)
                else:
                    self.baseline.write_text(content)
                code, out = self.run_gate(self.same_as_baseline())
                self.assertEqual(code, 1, out)

    def test_improvement_passes_and_is_reported(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/d.ndjson": "correct"}))
        self.assertEqual(code, 0, out)
        self.assertIn("now correct: bad/d.ndjson", out)

    def test_update_records_improvement_and_keeps_other_keys(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/d.ndjson": "correct"}), "--update")
        self.assertEqual(code, 0, out)
        data = json.loads(self.baseline.read_text())
        self.assertEqual(data["tarball_url"], "u")
        self.assertEqual(data["tests_sha256"], data["suite_sha256"])
        self.assertEqual(data["tests"]["bad/d.ndjson"], "correct")

    def test_update_refuses_wrong_verdicts(self):
        code, out = self.run_gate(self.same_as_baseline(**{"bad/c.ndjson": "WRONG-ACCEPT"}), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), self.before_run)

    def test_update_refuses_regressions(self):
        code, out = self.run_gate(self.same_as_baseline(**{"good/a.ndjson": "error"}), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), self.before_run)

    def test_update_refuses_to_drop_correct_tests(self):
        results = [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
        code, out = self.run_gate(results, "--update")
        self.assertEqual(code, 1, out)
        self.assertIn("removed from the suite: good/a.ndjson", out)
        self.assertEqual(self.baseline.read_text(), self.before_run)

    def test_update_refuses_renamed_regression(self):
        results = [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
        results.append(result("good/a2.ndjson", "error"))
        code, out = self.run_gate(results, "--update")
        self.assertEqual(code, 1, out)

    def set_pin(self, sha):
        data = json.loads(self.baseline.read_text())
        data["suite_sha256"] = sha
        self.baseline.write_text(json.dumps(data))

    def test_update_allow_removed_after_pin_change_drops_tests_and_says_so(self):
        self.set_pin("y")
        results = [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
        code, out = self.run_gate(results, "--update", "--allow-removed")
        self.assertEqual(code, 0, out)
        self.assertIn("removed from the suite: good/a.ndjson", out)
        data = json.loads(self.baseline.read_text())
        self.assertNotIn("good/a.ndjson", data["tests"])
        self.assertNotEqual(data["tests_sha256"], "x")
        self.assertEqual(data["tests_sha256"], data["suite_sha256"])

    def test_update_allow_removed_on_the_same_suite_is_refused(self):
        for results in ([r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"],
                        [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
                        + [result("good/a2.ndjson", "error")]):
            code, out = self.run_gate(results, "--update", "--allow-removed")
            self.assertEqual(code, 1, out)
            self.assertEqual(self.baseline.read_text(), self.before_run)

    def make_suite(self, names, pin=True):
        """Write a suite; with pin, point the baseline's suite_sha256 at it. If the baseline's tests
        were recorded from its pinned suite, tests_sha256 follows, so the suite stays 'the same'."""
        suite = self.tmp / f"suite{len(list(self.tmp.glob('suite*')))}"
        suite.mkdir()
        for n in names:
            (suite / n).parent.mkdir(parents=True, exist_ok=True)
            (suite / n).write_text(n)
        if pin and self.baseline.exists():
            try:
                data = json.loads(self.baseline.read_text())
            except ValueError:
                data = None  # a test of a malformed baseline: leave it as it is
            if isinstance(data, dict):
                sha = check_ratchet.suite_sha256(suite)
                if data.get("suite_sha256") == data.get("tests_sha256"):
                    data["tests_sha256"] = sha
                data["suite_sha256"] = sha
                self.baseline.write_text(json.dumps(data))
        return suite

    def verify(self, suite):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check_ratchet.main(["--verify-suite", str(suite), "--baseline", str(self.baseline)])
        return code, out.getvalue()

    def test_suite_not_matching_the_pin_fails(self):
        suite = self.make_suite(BASE)
        (suite / "good/a.ndjson").write_text("changed")
        code, out = self.run_gate(self.same_as_baseline(), "--suite", str(suite))
        self.assertEqual(code, 1, out)
        self.assertIn("pins", out)
        code, out = self.verify(suite)
        self.assertEqual(code, 1, out)

    def test_verify_suite_passes_on_the_pinned_suite(self):
        code, out = self.verify(self.make_suite(BASE))
        self.assertEqual(code, 0, out)
        self.assertIn("4 tests", out)

    def test_verify_suite_refuses_extra_arguments(self):
        suite = self.make_suite(BASE)
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check_ratchet.main([str(self.tmp / "r.json"), "--verify-suite", str(suite),
                                       "--baseline", str(self.baseline)])
        self.assertEqual(code, 1, out.getvalue())

    def test_update_on_a_suite_that_does_not_match_the_pin_is_refused(self):
        self.make_suite(BASE)  # pin the baseline to the real suite
        before = self.baseline.read_text()
        other = self.make_suite([n for n in BASE if n != "good/a.ndjson"], pin=False)
        results = [r for r in self.same_as_baseline() if r["test"] != "good/a.ndjson"]
        for extra in ((), ("--allow-removed",)):
            with self.subTest(extra=extra):
                code, out = self.run_gate(results, "--update", "--suite", str(other), *extra)
                self.assertEqual(code, 1, out)
                self.assertIn("pins", out)
                self.assertEqual(self.baseline.read_text(), before)

    def test_pin_moved_without_update_fails(self):
        self.set_pin("y")
        code, out = self.run_gate(self.same_as_baseline())
        self.assertEqual(code, 1, out)
        self.assertIn("pin was moved", out)

    def test_unreadable_suite_fails_cleanly(self):
        suite = self.make_suite(BASE, pin=False)
        (suite / "good/dir.ndjson").mkdir()
        code, out = self.verify(suite)
        self.assertEqual(code, 1, out)
        self.assertIn("cannot read the suite", out)

    def test_suite_hash_depends_on_tests_only(self):
        a = self.make_suite(BASE, pin=False)
        b = self.make_suite(reversed(list(BASE)), pin=False)  # other creation order
        (b / "README").write_text("not a test")
        (b / "other").mkdir()
        (b / "other/x.ndjson").write_text("outside good/ and bad/")
        self.assertEqual(check_ratchet.suite_sha256(a), check_ratchet.suite_sha256(b))
        (b / "good/a.ndjson").write_text("changed")
        self.assertNotEqual(check_ratchet.suite_sha256(a), check_ratchet.suite_sha256(b))
        (b / "good/a.ndjson").write_text("good/a.ndjson")
        (b / "good/a.ndjson").rename(b / "good/z.ndjson")
        self.assertNotEqual(check_ratchet.suite_sha256(a), check_ratchet.suite_sha256(b))

    def test_suite_matching_results_passes(self):
        suite = self.make_suite(BASE)
        code, out = self.run_gate(self.same_as_baseline(), "--suite", str(suite))
        self.assertEqual(code, 0, out)

    def test_suite_with_untested_file_fails(self):
        suite = self.make_suite(list(BASE) + ["bad/extra.ndjson"])
        code, out = self.run_gate(self.same_as_baseline(), "--suite", str(suite))
        self.assertEqual(code, 1, out)
        self.assertIn("in the suite but not in the results: bad/extra.ndjson", out)

    def test_empty_suite_fails(self):
        (self.tmp / "empty").mkdir()
        code, out = self.run_gate(self.same_as_baseline(), "--suite", str(self.tmp / "empty"))
        self.assertEqual(code, 1, out)

    def test_baseline_without_tests_sha_fails(self):
        data = json.loads(self.baseline.read_text())
        del data["tests_sha256"]
        self.baseline.write_text(json.dumps(data))
        code, out = self.run_gate(self.same_as_baseline())
        self.assertEqual(code, 1, out)

    def test_update_without_existing_baseline_is_refused(self):
        self.baseline.unlink()
        code, out = self.run_gate(self.same_as_baseline(), "--update")
        self.assertEqual(code, 1, out)
        self.assertFalse(self.baseline.exists())

    def test_baseline_with_unknown_outcome_fails(self):
        for bad in ("Correct", True, None, "wrong", "WRONG-ACCEPT"):
            with self.subTest(bad=bad):
                self.baseline.write_text(json.dumps({"tarball_url": "u", "suite_sha256": "x", "tests_sha256": "x",
                                                     "tests": dict(BASE, **{"good/b.ndjson": bad})}))
                code, out = self.run_gate(self.same_as_baseline(**{"good/b.ndjson": "error"}))
                self.assertEqual(code, 1, out)

    def test_baseline_without_pin_fails(self):
        self.baseline.write_text(json.dumps({"tests": BASE}))
        code, out = self.run_gate(self.same_as_baseline())
        self.assertEqual(code, 1, out)

    def test_results_with_unknown_outcome_fail(self):
        for bad in ("Correct", None, 1, "timeout"):
            with self.subTest(bad=bad):
                results = self.same_as_baseline()
                results[0]["outcome"] = bad
                code, out = self.run_gate(results)
                self.assertEqual(code, 1, out)

    def test_correct_with_inconsistent_exit_or_expected_fails(self):
        for field, value in (("exit", 1), ("exit", None), ("exit", 0.0), ("exit", False), ("expected", "bad")):
            with self.subTest(field=field, value=value):
                results = self.same_as_baseline()
                results[0][field] = value  # good/a.ndjson
                code, out = self.run_gate(results)
                self.assertEqual(code, 1, out)

    def test_regression_with_null_message_is_reported(self):
        results = self.same_as_baseline(**{"good/b.ndjson": "error"})
        for r in results:
            r["msg"] = None
        code, out = self.run_gate(results)
        self.assertEqual(code, 1, out)
        self.assertIn("regression: good/b.ndjson", out)

    def test_update_without_suite_is_refused(self):
        before = self.baseline.read_text()
        path = self.tmp / "results.json"
        path.write_text(json.dumps(self.same_as_baseline(**{"bad/d.ndjson": "correct"})))
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = check_ratchet.main([str(path), "--baseline", str(self.baseline), "--update"])
        self.assertEqual(code, 1, out.getvalue())
        self.assertEqual(self.baseline.read_text(), before)

    def test_update_refuses_malformed_existing_baseline(self):
        self.baseline.write_text("{")
        code, out = self.run_gate(self.same_as_baseline(), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), "{")


if __name__ == "__main__":
    unittest.main()
