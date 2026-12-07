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
        self.baseline.write_text(json.dumps({"tarball_sha256": "x", "tests": BASE}))

    def tearDown(self):
        self.dir.cleanup()

    def run_gate(self, results, *extra, raw=None):
        path = self.tmp / "results.json"
        path.write_text(raw if raw is not None else json.dumps(results))
        out = io.StringIO()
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
        self.assertEqual(data["tarball_sha256"], "x")
        self.assertEqual(data["tests"]["bad/d.ndjson"], "correct")

    def test_update_refuses_wrong_verdicts(self):
        before = self.baseline.read_text()
        code, out = self.run_gate(self.same_as_baseline(**{"bad/c.ndjson": "WRONG-ACCEPT"}), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), before)

    def test_update_refuses_regressions(self):
        before = self.baseline.read_text()
        code, out = self.run_gate(self.same_as_baseline(**{"good/a.ndjson": "error"}), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), before)

    def test_update_refuses_malformed_existing_baseline(self):
        self.baseline.write_text("{")
        code, out = self.run_gate(self.same_as_baseline(), "--update")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.baseline.read_text(), "{")


if __name__ == "__main__":
    unittest.main()
