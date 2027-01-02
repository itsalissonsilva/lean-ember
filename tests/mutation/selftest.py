#!/usr/bin/env python3
"""Mutation selftest: weaken one kernel rule at a time and check that a bad Arena test notices.

    python3 tests/mutation/selftest.py [--tests tests/arena] [--extra-tests tests/extra]
                                       [--jobs N] [--timeout SECONDS]
                                       [--filter SUBSTRING] [--shard I/N] [--all-killers] [--list]
                                       [--json build/mutation-report.json]

Mutants:
  * drop-reject:...  every `reject(...)` call and `raise Error("REJECT: ...")` in
    src/mojolean is replaced, one at a time, by `pass`. Each must start its own line; the
    run fails if the source has a rejection in any other form, so none is missed silently;
  * the hand-written mutants in tests/mutation/mutants.py, which weaken rules that are
    not a single rejection (definitional equality, reduction, universe levels). Those named
    `fast-` run with `--engine fast`, the others with `--engine base`, and the unmutated
    control with `--engine both`.

Each mutant is built from a copy of src/ and run on every bad/ test, then on the quick good
tests listed in tests/mutation/quick-good.txt and the good tests in tests/extra. The tests in
tests/extra, written for rules no Arena bad test reaches (see tests/extra/gen.py), join the
suite as extra/bad/... and extra/good/.... A mutant with a `unit` runs only that script of
tests/unit, and is killed if it fails. Each mutant is classed as:
  * killed:      some bad test is accepted (exit 0): the suite depends on the rule;
  * breaks-good: some quick good test is rejected or crashes: the mutant is caught, but by
                 the good tests; no bad test pins the rule (it is not a pure weakening);
  * masked:      every bad test is still refused, and at least one is rejected cleanly with
                 a different message: the rule is exercised, but something else still
                 rejects the test (often another check, sometimes the same rule elsewhere),
                 so no test pins this rule on its own;
  * crashes:     the only differences from the control are crashes or timeouts (a timeout
                 on a good test never counts as caught: it may only be slow);
  * survived:    every bad test gives exactly the control's verdict and message: no bad test
                 reaches the rule at all.

The unmutated checker is built and run first as a control; it must reject every bad test
and accept every good test, or the run fails. The result must match
tests/mutation/expected.json, which lists every mutant that is not caught (killed or
breaks-good) with its status. A listed mutant that is now caught, or whose status changed,
also fails the run, so the list only gets better.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from mutants import MUTANTS  # noqa: E402

PKG = "mojolean"
REJECT_START = re.compile(r'^(?P<indent>[ \t]*)(?:reject\(|raise Error\("REJECT:)', re.M)
DEF_LINE = re.compile(r"^[ \t]*def (\w+)", re.M)


class MutantError(Exception):
    pass


def call_end(src: str, start: int) -> int:
    """Index just past the parenthesised call that starts at or after `start`."""
    i = src.index("(", start)
    depth = 0
    quote = None
    while i < len(src):
        c = src[i]
        if quote:
            if c == "\\":
                i += 2
                continue
            if c == quote:
                quote = None
        elif c in "\"'":
            quote = c
        elif c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise MutantError(f"unbalanced call at offset {start}")


def first_string(text: str) -> str:
    """The first string literal in `text`, up to the first value if it is a t-string."""
    m = re.search(r'(t?)"((?:[^"\\]|\\.)*)"', text)
    if not m:
        return ""
    return m.group(2).partition("{")[0] if m.group(1) else m.group(2)


def slug(text: str) -> str:
    text = text.removeprefix("REJECT: ")
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return s[:60] or "dynamic"


def strip_docs(src: str) -> str:
    """`src` with triple-quoted strings and whole-line comments blanked out (offsets kept)."""
    blank = lambda m: re.sub(r"[^\n]", " ", m.group(0))  # noqa: E731
    src = re.sub(r'"""[\s\S]*?"""', blank, src)
    return re.sub(r"^[ \t]*#.*$", blank, src, flags=re.M)


def discover_rejects(files: dict) -> list:
    """Find every rejection call in `files` ({name: source}); return one mutant per call."""
    out = []
    seen = {}
    for fname in sorted(files):
        src = strip_docs(files[fname])
        defs = [(m.start(), m.group(1)) for m in DEF_LINE.finditer(src)]
        for m in REJECT_START.finditer(src):
            func = ""
            for pos, name in defs:
                if pos <= m.start():
                    func = name
            if func == "reject":
                continue  # the helper itself
            end = call_end(src, m.start())
            rest = src[end:src.find("\n", end) if "\n" in src[end:] else len(src)]
            if rest.strip() and not rest.strip().startswith("#"):
                raise MutantError(f"{fname}: code after a rejection on the same line: {src[m.start():end]}{rest}")
            call = src[m.start("indent") + len(m.group("indent")):end]
            base = f"drop-reject:{fname.removesuffix('.mojo')}:{func}:{slug(first_string(call))}"
            seen[base] = seen.get(base, 0) + 1
            mid = base if seen[base] == 1 else f"{base}#{seen[base]}"
            line = src.count("\n", 0, m.start()) + 1
            out.append(dict(id=mid, file=fname, line=line, why=f"{fname} {func}: removes {' '.join(call.split())[:120]}",
                            span=(m.start("indent") + len(m.group("indent")), end), new="pass"))
        # every rejection in the file must have been found: count the raw occurrences
        n_found = sum(1 for m in out if m["file"] == fname)
        n_raw = len(re.findall(r"(?<![\w.])reject\(", src)) - len(re.findall(r"def reject\(", src))
        # any "REJECT..." string literal (the helper's own excepted) must be a discovered site
        n_raw += len(re.findall(r"""["']REJECT""", src)) - (1 if re.search(r"def reject\(", src) else 0)
        if n_raw != n_found:
            raise MutantError(f"{fname}: {n_raw} rejections in the source but {n_found} found as mutants; "
                              "every rejection must start its own line (see selftest.py)")
    return out


def apply_mutant(files: dict, mutant: dict) -> dict:
    """Return a copy of `files` with `mutant` applied; raise if it does not apply exactly once."""
    fname = mutant["file"]
    if fname not in files:
        raise MutantError(f"{mutant['id']}: no file {fname}")
    src = files[fname]
    if "span" in mutant:
        a, b = mutant["span"]
        new_src = src[:a] + mutant["new"] + src[b:]
    else:
        n = src.count(mutant["old"])
        if n != 1:
            raise MutantError(f"{mutant['id']}: the text to replace occurs {n} times in {fname} (expected once)")
        new_src = src.replace(mutant["old"], mutant["new"])
    if new_src == src:
        raise MutantError(f"{mutant['id']}: does not change {fname}")
    out = dict(files)
    out[fname] = new_src
    return out


def all_mutants(files: dict) -> list:
    hand = []
    for m in MUTANTS:
        missing = {"id", "file", "old", "new", "why"} - set(m)
        if missing:
            raise MutantError(f"hand mutant {m.get('id', m)} lacks {sorted(missing)}")
        hand.append(dict(m))
    muts = discover_rejects(files) + hand
    ids = [m["id"] for m in muts]
    dups = {i for i in ids if ids.count(i) > 1}
    if dups:
        raise MutantError(f"duplicate mutant ids: {sorted(dups)}")
    for m in muts:
        apply_mutant(files, m)  # every mutant must apply to the current source
    return muts


def read_sources(src_dir: Path) -> dict:
    return {p.name: p.read_text() for p in sorted((src_dir / PKG).glob("*.mojo"))}


def discover(root: Path, prefix: str = "") -> dict:
    """The .ndjson tests under root/bad and root/good, as sorted (name, path) lists keyed by kind;
    names are prefix + 'bad/...' or prefix + 'good/...'."""
    return {kind: sorted((f"{prefix}{kind}/{p.relative_to(root / kind).as_posix()}", p)
                         for p in (root / kind).rglob("*.ndjson")) for kind in ("bad", "good")}


def build(work: Path, files: dict, mojo: str) -> tuple:
    if work.exists():
        shutil.rmtree(work)
    shutil.copytree(ROOT / "src", work / "src")
    for name, text in files.items():
        (work / "src" / PKG / name).write_text(text)
    exe = work / "mojolean"
    p = subprocess.run([mojo, "build", "-I", str(work / "src"), str(work / "src" / "main.mojo"), "-o", str(exe)],
                       capture_output=True, text=True)
    if p.returncode != 0 or not exe.exists():
        return None, (p.stdout + p.stderr).strip()[-2000:]
    return exe, ""


CAUGHT = ("killed", "breaks-good")


def run_test(exe: Path, test: Path, timeout: float, *options: str):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(["bash", "-c", 'ulimit -c 0; ulimit -s unlimited 2>/dev/null; exec "$0" "$@"',
                            str(exe), *options, str(test)], capture_output=True, text=True, errors="replace",
                           timeout=timeout)
        return p.returncode, summary_line(p.stdout + p.stderr), time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        return "timeout", "timeout", time.perf_counter() - t0


def summary_line(output: str) -> str:
    """The verdict line, or for a crash the first line that names the error (not a stack frame)."""
    lines = output.strip().splitlines()
    for line in lines:
        if re.search(r"REJECT:|DECLINE:|Error|error:|At:", line) and not re.match(r"\s*#\d+ 0x", line):
            return line.strip()
    return lines[-1].strip() if lines else ""


def classify(control: dict, bad: dict, good: dict) -> tuple:
    """Status of a mutant from its outcomes ({test: [exit, msg]}) on bad and quick good tests."""
    if any(code == 0 for code, _ in bad.values()):
        return "killed", {}
    if any(code not in (0, "timeout") for code, _ in good.values()):
        return "breaks-good", {}
    changed = {n: o for n, o in bad.items() if control[n] != o}
    changed.update({n: o for n, o in good.items() if o[0] == "timeout"})
    if any(code == 1 for code, _ in changed.values()):
        return "masked", changed
    if changed:
        return "crashes", changed
    return "survived", {}


def evaluate(mutant: dict, files: dict, bad: list, good: list, args, mojo: str, control: dict = None) -> dict:
    """Build `mutant` and run it on the bad tests, then (unless killed) on the good tests.

    For the control (control=None) every test runs; otherwise each phase stops at the first
    test that catches the mutant, unless --all-killers is given.
    """
    t0 = time.perf_counter()
    work = Path(args.workdir) / re.sub(r"[^A-Za-z0-9_.-]+", "_", mutant["id"])
    exe, log = build(work, apply_mutant(files, mutant) if control is not None else files, mojo)
    res = dict(id=mutant["id"], why=mutant["why"], killers=[], changed={}, bad={}, good={}, secs_by_test={})
    if exe is None:
        res.update(status="unbuildable", build_log=log)
    elif control is None:
        # the control runs the whole suite, in parallel and with a generous timeout
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {pool.submit(run_test, exe, path, args.control_timeout, "--engine", "both"): (kind, name)
                    for kind, tests in (("bad", bad), ("good", good)) for name, path in tests}
            for fut in cf.as_completed(futs):
                kind, name = futs[fut]
                code, msg, secs = fut.result()
                res[kind][name] = [code, msg]
                res["secs_by_test"][name] = round(secs, 3)
        res["status"] = "control"
    elif "unit" in mutant:
        script = ROOT / "tests" / "unit" / mutant["unit"]
        p = subprocess.run([sys.executable, str(script), str(exe), "--engine", "fast"], capture_output=True, text=True)
        res["status"] = "killed" if p.returncode == 1 else "survived"
        res["killers"] = [mutant["unit"]] * (p.returncode == 1)
    else:
        stop = not args.all_killers
        options = ("--engine", "fast" if mutant["id"].startswith("fast-") else "base")
        for kind, tests in (("bad", bad), ("good", good)):
            if kind == "good" and res["killers"] and stop:
                break
            for name, path in tests:
                code, msg, secs = run_test(exe, path, args.timeout, *options)
                res[kind][name] = [code, msg]
                res["secs_by_test"][name] = round(secs, 3)
                if (code == 0) if kind == "bad" else (code not in (0, "timeout")):
                    res["killers"].append(name)
                    if stop:
                        break
        res["status"], changed = classify(control["bad"], res["bad"], res["good"])
        res["changed"] = {n: o[1] for n, o in changed.items()}
    res["secs"] = round(time.perf_counter() - t0, 1)
    if not args.keep:
        shutil.rmtree(work, ignore_errors=True)
    return res


def compare(results: list, expected: dict) -> list:
    """Problems with `results` against `expected` ({id: {status, why}})."""
    problems = []
    by_id = {r["id"]: r for r in results}
    for mid, r in sorted(by_id.items()):
        exp = expected.get(mid)
        if r["status"] == "unbuildable":
            problems.append(f"{mid}: does not build, so it tests nothing; fix the mutant")
        elif r["status"] in CAUGHT:
            if exp:
                problems.append(f"{mid}: now {r['status']} (by {r['killers'][0]}); remove it from expected.json")
        elif exp is None:
            problems.append(f"{mid}: {r['status']} — {r['why']}")
        elif exp.get("status") != r["status"]:
            problems.append(f"{mid}: {r['status']}, but expected.json says {exp.get('status')}")
    return problems


def shard(text: str) -> slice:
    """The mutants of part I of N, for `I/N` with I from 0."""
    i, n = map(int, text.split("/"))
    if not 0 <= i < n:
        raise ValueError(text)
    return slice(i, None, n)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--tests", default=str(ROOT / "tests" / "arena"))
    ap.add_argument("--extra-tests", default=str(ROOT / "tests" / "extra"),
                    help="more good/ and bad/ tests, named extra/... (default tests/extra); '' for none")
    ap.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 3),
                    help="mutants at a time (default 3; each can use up to ~2 GB of memory)")
    ap.add_argument("--timeout", type=float, default=60.0, help="seconds per test")
    ap.add_argument("--control-timeout", type=float, default=900.0, help="seconds per test for the control")
    ap.add_argument("--quick-good", default=str(HERE / "quick-good.txt"),
                    help="the good tests every mutant runs, one per line")
    ap.add_argument("--filter", default="", help="only mutants whose id contains this")
    ap.add_argument("--shard", type=shard, default="0/1", help="only part I of N of them, as I/N with I from 0")
    ap.add_argument("--all-killers", action="store_true", help="run every test on caught mutants too")
    ap.add_argument("--list", action="store_true", help="list the mutants and exit")
    ap.add_argument("--keep", action="store_true", help="keep the mutant builds")
    ap.add_argument("--workdir", default=str(ROOT / "build" / "mutants"))
    ap.add_argument("--expected", default=str(HERE / "expected.json"))
    ap.add_argument("--json", default=str(ROOT / "build" / "mutation-report.json"))
    args = ap.parse_args(argv)

    files = read_sources(ROOT / "src")
    try:
        muts = all_mutants(files)
    except MutantError as e:
        print(f"selftest: FAIL: {e}")
        return 1
    if args.list:
        for m in muts:
            print(f"{m['id']:<90} {m['why']}")
        print(f"{len(muts)} mutants")
        return 0
    selected = [m for m in muts if args.filter in m["id"]][args.shard]
    if not selected:
        print(f"selftest: FAIL: no mutant matches {args.filter!r} in this shard")
        return 1
    try:
        expected = json.loads(Path(args.expected).read_text())
    except (OSError, ValueError) as e:
        print(f"selftest: FAIL: cannot read {args.expected}: {e}")
        return 1
    stale = sorted(set(expected) - {m["id"] for m in muts})
    suite = discover(Path(args.tests))
    if not suite["bad"] or not suite["good"]:
        print(f"selftest: FAIL: no bad or no good tests under {args.tests} (run scripts/fetch-tests.sh)")
        return 1
    extra = {"bad": [], "good": []}
    if args.extra_tests:
        extra = discover(Path(args.extra_tests), "extra/")
        if not extra["bad"] or not extra["good"]:
            print(f"selftest: FAIL: no bad or no good tests under {args.extra_tests} (--extra-tests '' for none)")
            return 1
    for kind in ("bad", "good"):
        suite[kind] += extra[kind]
    try:
        quick_names = [l.strip() for l in Path(args.quick_good).read_text().splitlines()
                       if l.strip() and not l.startswith("#")]
    except OSError as e:
        print(f"selftest: FAIL: cannot read {args.quick_good}: {e}")
        return 1
    good_paths = dict(suite["good"])
    missing = [n for n in quick_names if n not in good_paths]
    if not quick_names:
        print(f"selftest: FAIL: {args.quick_good} lists no tests")
        return 1
    if missing:
        print(f"selftest: FAIL: {args.quick_good} names tests not in the suite: {missing[:5]}")
        return 1
    quick_good = [(n, good_paths[n]) for n in quick_names] + extra["good"]
    mojo = shutil.which("mojo")
    if not mojo:
        print("selftest: FAIL: mojo is not on PATH (source scripts/env.sh)")
        return 1

    print(f"control: building the unmutated checker and running {len(suite['bad'])} bad"
          f" and {len(suite['good'])} good tests")
    control = evaluate(dict(id="control", why="unmutated"), files, suite["bad"], suite["good"], args, mojo)
    if control["status"] == "unbuildable":
        print(f"selftest: FAIL: the unmutated checker does not build:\n{control['build_log']}")
        return 1
    wrong = {n: c for n, (c, _) in control["bad"].items() if c != 1}
    wrong.update({n: c for n, (c, _) in control["good"].items() if c != 0})
    if wrong:
        for n, c in sorted(wrong.items()):
            print(f"  control: {n} exit={c}")
        print("selftest: FAIL: the unmutated checker must reject every bad test and accept every good test")
        return 1
    print(f"control: OK; mutants also run the {len(quick_good)} good tests in {args.quick_good}")

    # a caught mutant stops at the test that catches it, so the fast tests go first
    bad, good = (sorted(tests, key=lambda t: control["secs_by_test"][t[0]]) for tests in (suite["bad"], quick_good))
    print(f"running {len(selected)} mutants, {args.jobs} at a time")
    results = []
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futs = [pool.submit(evaluate, m, files, bad, good, args, mojo, control) for m in selected]
        for fut in cf.as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"  [{len(results)}/{len(selected)}] {r['status']:<11} {r['id']} ({r['secs']}s)", flush=True)
    results.sort(key=lambda r: r["id"])
    Path(args.json).parent.mkdir(parents=True, exist_ok=True)
    Path(args.json).write_text(json.dumps(results, indent=1) + "\n")

    counts = {}
    for r in results:
        counts[r["status"]] = counts.get(r["status"], 0) + 1
    print(f"\n{len(results)} mutants: " + ", ".join(f"{k}={v}" for k, v in sorted(counts.items())))
    for r in results:
        if r["status"] not in CAUGHT:
            print(f"  {r['status']:<11} {r['id']}\n              {r['why']}")
            for name, msg in list(r["changed"].items())[:3]:
                print(f"              {name}: {msg[:140]}")
    problems = compare(results, expected)
    if stale:
        problems += [f"{s}: listed in expected.json but no such mutant exists" for s in stale]
    print(f"report: {args.json}")
    if problems:
        print("selftest: FAIL: the result differs from tests/mutation/expected.json:")
        for p in problems:
            print(f"  {p}")
        return 1
    print("selftest: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
