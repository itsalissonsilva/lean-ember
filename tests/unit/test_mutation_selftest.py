#!/usr/bin/env python3
"""Tests for tests/mutation/selftest.py: mutants are found, applied exactly, and judged strictly.

    python3 tests/unit/test_mutation_selftest.py
"""
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "mutation"))
import selftest  # noqa: E402

SRC = '''def reject(msg: String) raises:
    raise Error("REJECT: " + msg)


def f(x: Int) raises -> Int:
    if x < 0:
        reject("negative (" + String(x) + ")")
    if x > 9:
        reject(
            "too big: "
            + String(x)
        )
    if x == 5:
        raise Error("REJECT: five")
    if x == 6:
        reject("negative (" + String(x) + ")")
    return x
'''


class DiscoverTest(unittest.TestCase):
    def test_finds_every_rejection_but_the_helper(self):
        muts = selftest.discover_rejects({"a.mojo": SRC})
        self.assertEqual([m["line"] for m in muts], [7, 9, 14, 16])
        self.assertEqual(muts[0]["id"], "drop-reject:a:f:negative")
        self.assertEqual(muts[3]["id"], "drop-reject:a:f:negative#2")
        self.assertEqual(muts[2]["id"], "drop-reject:a:f:five")

    def test_multiline_call_is_removed_whole(self):
        muts = selftest.discover_rejects({"a.mojo": SRC})
        out = selftest.apply_mutant({"a.mojo": SRC}, muts[1])["a.mojo"]
        self.assertIn("    if x > 9:\n        pass\n    if x == 5:", out)

    def test_parens_inside_strings_do_not_end_the_call(self):
        muts = selftest.discover_rejects({"a.mojo": SRC})
        out = selftest.apply_mutant({"a.mojo": SRC}, muts[0])["a.mojo"]
        self.assertIn("    if x < 0:\n        pass\n    if x > 9:", out)

    def test_trailing_comment_is_allowed(self):
        src = 'def g() raises:\n    reject("x")  # why\n'
        self.assertEqual(len(selftest.discover_rejects({"a.mojo": src})), 1)

    def test_rejection_not_starting_a_line_is_refused_not_missed(self):
        for line in ('if c: reject("x")', 'else: reject("x")', 'raise Error(String("REJECT: ") + m)',
                     "raise Error('REJECT: x')", 'x = 1; reject("x")', 'var m = "REJECT: x"'):
            with self.subTest(line=line):
                src = f"def g() raises:\n    {line}\n"
                with self.assertRaises(selftest.MutantError):
                    selftest.discover_rejects({"a.mojo": src})

    def test_rejection_mentioned_in_docstring_or_comment_is_ignored(self):
        src = '"""Errors are raised as `Error("REJECT: ...")`.\n\nreject(x) is the helper."""\n# reject("y")\n'
        self.assertEqual(selftest.discover_rejects({"a.mojo": src}), [])

    def test_inspecting_a_diagnostic_does_not_reject(self):
        src = 'if msg.startswith("REJECT:"):\n    reject("bad input")\n'
        muts = selftest.discover_rejects({"a.mojo": src})
        self.assertEqual([m["line"] for m in muts], [2])
        with self.assertRaises(selftest.MutantError):
            selftest.discover_rejects({"a.mojo": src + 'var err = "REJECT: hidden"\n'})

    def test_code_after_rejection_on_same_line_is_refused(self):
        src = 'def g() raises:\n    reject("x"); return\n'
        with self.assertRaises(selftest.MutantError):
            selftest.discover_rejects({"a.mojo": src})

    def test_current_kernel_has_rejections_and_all_mutants_apply(self):
        files = selftest.read_sources(ROOT / "src")
        muts = selftest.all_mutants(files)
        self.assertGreater(sum(m["id"].startswith("drop-reject:") for m in muts), 50)
        self.assertEqual(len({m["id"] for m in muts}), len(muts))


class SuiteDiscoveryTest(unittest.TestCase):
    def test_names_are_prefixed_and_sorted_and_only_ndjson(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            for n in ("bad/b.ndjson", "bad/sub/a.ndjson", "good/g.ndjson", "good/notes.txt", "other/x.ndjson"):
                (root / n).parent.mkdir(parents=True, exist_ok=True)
                (root / n).write_text("")
            found = selftest.discover(root, "extra/")
            self.assertEqual([n for n, _ in found["bad"]], ["extra/bad/b.ndjson", "extra/bad/sub/a.ndjson"])
            self.assertEqual([n for n, _ in found["good"]], ["extra/good/g.ndjson"])
            self.assertEqual(selftest.discover(root)["good"][0][0], "good/g.ndjson")

    def test_missing_directory_finds_nothing(self):
        found = selftest.discover(Path("/nonexistent/mojolean-tests"), "extra/")
        self.assertEqual(found, {"bad": [], "good": []})

    def test_committed_extra_tests_have_twins(self):
        found = selftest.discover(ROOT / "tests" / "extra")
        bad = {n.split("/", 1)[1] for n, _ in found["bad"]}
        good = {n.split("/", 1)[1] for n, _ in found["good"]}
        self.assertTrue(bad)
        self.assertEqual(bad, good)


class SummaryLineTest(unittest.TestCase):
    def test_crash_keeps_the_error_not_the_stack_frame(self):
        out = "At: tc.mojo:186:31: Assert Error: index -1 is out of bounds\n#0 0x55d9 foo\n#14 0x55d9 _start (/x/mojolean+0x13a5)\n"
        self.assertIn("index -1", selftest.summary_line(out))

    def test_verdict_line(self):
        self.assertEqual(selftest.summary_line("reading\nrejected: f (line 3): REJECT: bad\n"), "rejected: f (line 3): REJECT: bad")


class ApplyTest(unittest.TestCase):
    def test_hand_mutant_must_match_exactly_once(self):
        files = {"a.mojo": "x = 1\nx = 1\n"}
        for old in ("x = 1", "y = 2"):
            with self.subTest(old=old):
                with self.assertRaises(selftest.MutantError):
                    selftest.apply_mutant(files, dict(id="m", file="a.mojo", old=old, new="z"))

    def test_mutant_must_change_the_source(self):
        with self.assertRaises(selftest.MutantError):
            selftest.apply_mutant({"a.mojo": "x = 1\n"}, dict(id="m", file="a.mojo", old="x = 1", new="x = 1"))

    def test_unknown_file_is_refused(self):
        with self.assertRaises(selftest.MutantError):
            selftest.apply_mutant({"a.mojo": "x"}, dict(id="m", file="b.mojo", old="x", new="y"))


class ClassifyTest(unittest.TestCase):
    CONTROL = {"bad/a": [1, "REJECT: a"], "bad/b": [1, "REJECT: b"]}

    def test_accepted_bad_test_kills(self):
        self.assertEqual(selftest.classify(self.CONTROL, {"bad/a": [0, ""]}, {})[0], "killed")

    def test_killed_wins_over_broken_good(self):
        self.assertEqual(selftest.classify(self.CONTROL, {"bad/a": [0, ""]}, {"good/x": [1, ""]})[0], "killed")

    def test_rejected_good_test_breaks_good(self):
        self.assertEqual(selftest.classify(self.CONTROL, dict(self.CONTROL), {"good/x": [1, "REJECT"]})[0], "breaks-good")

    def test_crashing_good_test_breaks_good(self):
        self.assertEqual(selftest.classify(self.CONTROL, dict(self.CONTROL), {"good/x": [-11, ""]})[0], "breaks-good")

    def test_clean_rejection_with_other_message_is_masked(self):
        bad = dict(self.CONTROL, **{"bad/a": [1, "REJECT: other"]})
        status, changed = selftest.classify(self.CONTROL, bad, {"good/x": [0, ""]})
        self.assertEqual(status, "masked")
        self.assertEqual(list(changed), ["bad/a"])

    def test_only_crashes_or_timeouts_is_crashes(self):
        for out in ([-11, "segfault"], [3, "error"], ["timeout", "timeout"], [2, "DECLINE: x"]):
            with self.subTest(out=out):
                bad = dict(self.CONTROL, **{"bad/a": out})
                self.assertEqual(selftest.classify(self.CONTROL, bad, {})[0], "crashes")

    def test_good_timeout_is_never_caught(self):
        status, changed = selftest.classify(self.CONTROL, dict(self.CONTROL), {"good/x": ["timeout", "timeout"]})
        self.assertEqual(status, "crashes")
        self.assertIn("good/x", changed)

    def test_good_timeout_with_clean_bad_change_is_masked(self):
        bad = dict(self.CONTROL, **{"bad/a": [1, "REJECT: other"]})
        self.assertEqual(selftest.classify(self.CONTROL, bad, {"good/x": ["timeout", "timeout"]})[0], "masked")

    def test_identical_outcomes_survive(self):
        self.assertEqual(selftest.classify(self.CONTROL, dict(self.CONTROL), {"good/x": [0, ""]})[0], "survived")


def r(mid, status, killers=()):
    return dict(id=mid, status=status, why="w", killers=list(killers))


class CompareTest(unittest.TestCase):
    def test_all_killed_and_nothing_expected_passes(self):
        self.assertEqual(selftest.compare([r("a", "killed", ["t"])], {}), [])

    def test_unexpected_survivor_fails(self):
        self.assertEqual(len(selftest.compare([r("a", "survived")], {})), 1)

    def test_breaks_good_needs_no_listing_and_listed_one_fails(self):
        self.assertEqual(selftest.compare([r("a", "breaks-good", ["good/x"])], {}), [])
        self.assertEqual(len(selftest.compare([r("a", "breaks-good", ["good/x"])], {"a": {"status": "masked"}})), 1)

    def test_unbuildable_fails_even_if_listed(self):
        self.assertEqual(len(selftest.compare([r("a", "unbuildable")], {"a": {"status": "unbuildable"}})), 1)

    def test_unexpected_unbuildable_fails(self):
        self.assertEqual(len(selftest.compare([r("a", "unbuildable")], {})), 1)

    def test_expected_survivor_passes(self):
        self.assertEqual(selftest.compare([r("a", "survived")], {"a": {"status": "survived", "why": "x"}}), [])

    def test_expected_survivor_now_killed_fails(self):
        probs = selftest.compare([r("a", "killed", ["t"])], {"a": {"status": "survived", "why": "x"}})
        self.assertEqual(len(probs), 1)
        self.assertIn("remove it", probs[0])

    def test_status_mismatch_fails(self):
        self.assertEqual(len(selftest.compare([r("a", "unbuildable")], {"a": {"status": "survived"}})), 1)


if __name__ == "__main__":
    unittest.main()
