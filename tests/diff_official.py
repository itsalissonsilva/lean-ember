#!/usr/bin/env python3
"""Compare the checker with the official kernel, one declaration at a time.

    python3 tests/diff_official.py EXPORT --official LEANCHECKER [--checker build/mojolean]
                                   [--count N] [--mutants N] [--kind KIND] [--seed N]
                                   [--jobs N] [--timeout SECONDS] [--full] [--keep DIR] [-v]

Takes N random safe declarations of an export. Each one is written to an export of its own, with
the declarations it depends on (theorems and opaque definitions as axioms, unless --full), and so
are some mutants: copies with one small random change in its terms, such as another Nat literal,
variable, universe level or argument, or a redex that reduces to the same term. Both checkers run
on every file, and must agree.

The exit status is 1 if there is a disagreement, if either checker times out or fails to run, or
if one of them does not accept an unchanged declaration; --keep saves those files. A decline of
ours or a "deep recursion" of the official checker on a mutant is only counted. LEANCHECKER must
be of the Lean version of the export.

These failures are expected:
- We check the primitives of primitives.mojo and nat_primitives.mojo, and compare universe levels
  completely; the official kernel does not.
- leanchecker may not find String.ofList when only a string literal needs it. --full can help.
- A declaration that has to unfold a theorem is only accepted with --full.
"""
import argparse
import collections
import concurrent.futures as cf
import json
import mmap
import random
import re
import subprocess
import sys
import tempfile
import threading
from array import array
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tests" / "extra"))
from gen import Export, Prelude  # noqa: E402

CHILDREN = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
            "letE": ("type", "value", "body"), "proj": ("struct",)}


class Rows:
    """The records of one table of an export, parsed when they are used."""

    def __init__(self, data):
        self.data, self.offsets = data, array("Q")

    def __getitem__(self, i):
        start = self.offsets[i]
        return json.loads(self.data[start:self.data.find(b"\n", start)])


class Names:
    def __init__(self, rows):
        self.rows, self.memo = rows, {0: ()}

    def __getitem__(self, i):
        if i not in self.memo:
            r = self.rows[i - 1]
            node = r.get("str") or r.get("num")
            self.memo[i] = self[node["pre"]] + (node.get("str", node.get("i")),)
        return self.memo[i]


class Levels:
    def __init__(self, rows):
        self.rows = rows

    def __getitem__(self, i):
        return self.rows[i - 1]


class Source(Prelude):
    """An export of any size: keeps the offsets of its records and parses only declarations."""

    def __init__(self, path, full=False):
        self.full = full
        self.file = open(path, "rb")
        data = mmap.mmap(self.file.fileno(), 0, access=mmap.ACCESS_READ)
        tables = {b"in": Rows(data), b"il": Rows(data), b"ie": Rows(data)}
        index = re.compile(rb'"(in|il|ie)":(\d+)[,}]')
        self.decls = []
        self.meta = json.loads(data[:data.find(b"\n")])
        start = data.find(b"\n") + 1
        while start < len(data):
            end = data.find(b"\n", start)
            end = len(data) if end < 0 else end
            m = index.search(data, start, end)
            if m:
                rows = tables[m[1]]
                if int(m[2]) != len(rows.offsets) + (m[1] != b"ie"):
                    sys.exit(f"the {m[1].decode()} indices of the export are not consecutive")
                rows.offsets.append(start)
            elif end > start:
                self.decls.append(json.loads(data[start:end]))
            start = end + 1
        self.names, self.levels, self.exprs = Names(tables[b"in"]), Levels(tables[b"il"]), tables[b"ie"]
        self.by_name = {self.names[n]: r for r in self.decls for n in self._declared(r)}
        self.quot = {self.names[r["quot"]["name"]] for r in self.decls if "quot" in r}
        self.root = None

    def as_axiom(self, r):
        return not self.full and r is not self.root and ("thm" in r or "opaque" in r)

    def _decl_exprs(self, r):
        exprs = super()._decl_exprs(r)
        return exprs[:1] if self.as_axiom(r) else exprs

    @staticmethod
    def is_safe(r):
        if "inductive" in r:
            return not any(t["isUnsafe"] for t in r["inductive"]["types"])
        (body,) = r.values()
        return body.get("safety", "safe") == "safe" and not body.get("isUnsafe", False)

    def _consts(self, e, seen, out):
        super()._consts(e, seen, out)
        if ("String",) in out:  # the checker expands a string literal with these
            out |= {("Char", "ofNat"), ("String", "ofList")} & self.by_name.keys()
        if out & self.quot:  # they are declared together
            out |= self.quot

    def slice(self, root):
        """An Export of `root` and what it depends on, and the record of `root` in it."""
        self.root = root
        x = Export(self.meta)
        rows = self.closure([self.names[self._declared(root)[0]]])
        if "quot" not in root:  # put it last, to be mutated; it uses nothing after it but `Quot`
            i = next(i for i, r in enumerate(rows) if r is root)
            rows = rows[:i] + [r for r in rows[i:] if "quot" in r] + [root]
        for r in rows:
            if self.as_axiom(r):
                (body,) = r.values()
                r = {"axiom": {"isUnsafe": False, **{k: body[k] for k in ("levelParams", "name", "type")}}}
            x.rows.append(self.remap_decl(r, x))
        return x, x.rows[-1]


class Mutator:
    """Makes copies of an Export with one change in its last declaration."""

    def __init__(self, x, decl, rng):
        self.x, self.rng = x, rng
        self.n_rows = len(x.rows)
        self.node = {r["ie"]: r for r in x.rows if "ie" in r}
        self.loose = {}
        # where the terms of the declaration are: (container, key)
        if "inductive" in decl:
            d = decl["inductive"]
            self.slots = [(t, "type") for t in d["types"] + d["ctors"] + d["recs"]]
            self.slots += [(rule, "rhs") for r in d["recs"] for rule in r["rules"]]
        else:
            (body,) = decl.values()
            self.slots = [(body, k) for k in ("type", "value") if k in body]
        self.pool = collections.defaultdict(list)  # kind -> the terms of the declaration
        for slot, key in self.slots:
            for e in self.reachable(slot[key]):
                self.pool[self.kind(e)].append(e)

    def kind(self, e):
        return next(k for k in self.node[e] if k != "ie")

    def children(self, e):
        kind = self.kind(e)
        body = self.node[e][kind]
        return [(f, body[f], f == "body") for f in CHILDREN.get(kind, ())]

    def reachable(self, root):
        """Every term in `root`, with the way to one of its occurrences: (parent, field, binders)."""
        way, todo = {root: (None, None, 0)}, [root]
        while todo:
            e = todo.pop(self.rng.randrange(len(todo)))
            for field, child, binds in self.children(e):
                if child not in way:
                    way[child] = (e, field, way[e][2] + binds)
                    todo.append(child)
        return way

    def loose_range(self, e):
        todo = [e]
        while todo:
            t = todo[-1]
            if t in self.loose:
                todo.pop()
                continue
            children = self.children(t)
            missing = [c for _, c, _ in children if c not in self.loose]
            if missing:
                todo += missing
                continue
            own = self.node[t]["bvar"] + 1 if self.kind(t) == "bvar" else 0
            self.loose[t] = max([own] + [self.loose[c] - binds for _, c, binds in children])
        return self.loose[e]

    def add(self, kind, body):
        """The term with this record, new or not."""
        if kind == "const":
            e = self.x.const(body["name"], *body["us"])
        elif kind in ("lam", "forallE"):
            make = self.x.lam if kind == "lam" else self.x.pi
            e = make(body["name"], body["type"], body["body"], body["binderInfo"])
        elif kind == "app":
            e = self.x.app(body["fn"], body["arg"])
        elif kind in ("letE", "proj"):
            fields = ("name", "type", "value", "body", "nondep") if kind == "letE" else ("typeName", "idx", "struct")
            e = self.x._expr((kind, *(body[f] for f in fields)), {kind: body})
        else:
            e = {"bvar": self.x.bvar, "sort": self.x.sort, "natVal": self.x.nat}[kind](body)
        self.node.setdefault(e, {"ie": e, kind: body})
        return e

    def add_new(self):
        """Know the terms that were made without `add`."""
        for r in self.x.rows[self.n_rows:]:
            if "ie" in r:
                self.node.setdefault(r["ie"], r)

    def change(self, e, depth):
        """A term in place of `e`, under `depth` binders."""
        rng, kind = self.rng, self.kind(e)
        body = self.node[e][kind]
        if rng.random() < 0.3 and self.loose_range(e) == 0:  # the same term in a `let` or a beta redex
            x, prop, type_ = self.x.name("x"), self.x.sort(0), self.x.sort(self.x.lnum(1))
            self.add_new()
            if rng.random() < 0.5:
                return self.add("letE", {"name": x, "type": type_, "value": prop, "body": e, "nondep": False})
            fn = self.add("lam", {"name": x, "type": type_, "body": e, "binderInfo": "default"})
            return self.add("app", {"fn": fn, "arg": prop})
        if rng.random() < 0.3:  # another term of the declaration
            other = rng.choice(self.pool[kind if rng.random() < 0.7 else rng.choice(list(self.pool))])
            return other if self.loose_range(other) <= depth else e
        if kind == "bvar":
            return self.add(kind, rng.randrange(depth)) if depth else e
        if kind == "sort":
            return self.add(kind, rng.choice([0, self.x.lsucc(body)]))
        if kind == "natVal":
            return self.add(kind, max(0, int(body) + rng.choice([-1, 1])))
        if kind == "const" and body["us"]:
            us = list(body["us"])
            i = rng.randrange(len(us))
            us[i] = rng.choice([0, self.x.lsucc(us[i]), rng.choice(us)])
            return self.add(kind, {**body, "us": us})
        if kind == "app":
            fn, arg = self.node[body["fn"]], body["arg"]
            if "app" in fn and rng.random() < 0.6:  # swap two arguments
                f = self.add("app", {"fn": fn["app"]["fn"], "arg": arg})
                return self.add("app", {"fn": f, "arg": fn["app"]["arg"]})
            return rng.choice([body["fn"], arg])
        if kind in ("lam", "forallE") and rng.random() < 0.3:
            return self.add("forallE" if kind == "lam" else "lam", body)
        if kind == "proj":
            return self.add(kind, {**body, "idx": max(0, body["idx"] + rng.choice([-1, 1]))})
        return e

    def mutant(self):
        """The rows of a mutant, or None if the change it tried was none."""
        slot, key = self.rng.choice(self.slots)
        way = self.reachable(slot[key])
        e = self.rng.choice(list(way))
        new = self.change(e, way[e][2])
        if new == e:
            return None
        while way[e][0] is not None:
            parent, field, _ = way[e]
            kind = self.kind(parent)
            new = self.add(kind, {**self.node[parent][kind], field: new})
            e = parent
        old, slot[key] = slot[key], new
        rows = self.x.rows[:self.n_rows - 1] + self.x.rows[self.n_rows:] + [self.x.rows[self.n_rows - 1]]
        text = "".join(json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in rows)
        slot[key] = old
        return text


def verdict(command, path, timeout, rejection):
    """The verdict of a checker, and the last line it printed if it is none. An exit status of 1 is
    a rejection only if the output has the text `rejection`."""
    try:
        p = subprocess.run(["bash", "-c", 'ulimit -s unlimited 2>/dev/null; exec "$0" "$@"', *command, str(path)],
                           capture_output=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    out = p.stdout + p.stderr
    if "deep recursion" in out:
        return "deep recursion", ""
    if p.returncode == 1 and rejection not in out:
        return "error 1", (out.strip().splitlines() or [""])[-1]
    if p.returncode in (0, 1, 2):
        return ("accept", "reject", "decline")[p.returncode], ""
    return f"error {p.returncode}", (out.strip().splitlines() or [""])[-1]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("export")
    ap.add_argument("--official", required=True)
    ap.add_argument("--checker", default=str(ROOT / "build" / "mojolean"))
    ap.add_argument("--checker-option", action="append", default=[], help="pass an option to the checker (repeatable)")
    ap.add_argument("--count", type=int, default=50, help="declarations (default 50)")
    ap.add_argument("--mutants", type=int, default=5, help="mutants of each one (default 5)")
    ap.add_argument("--kind", choices=Prelude.DECL_KINDS, help="only declarations of this kind")
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=20.0)
    ap.add_argument("--full", action="store_true", help="keep the proofs of the theorems it depends on (takes more memory)")
    ap.add_argument("--keep", type=Path, help="directory for the files with a disagreement")
    ap.add_argument("-v", action="store_true", help="print every verdict")
    args = ap.parse_args()

    src = Source(args.export, args.full)
    rng = random.Random(args.seed)
    decls = [r for r in src.decls if src.is_safe(r) and (args.kind is None or args.kind in r)]
    roots = rng.sample(decls, min(args.count, len(decls)))
    counts = collections.Counter()
    failures = 0

    def compare(name, text):
        with tempfile.NamedTemporaryFile("w", suffix=".ndjson", encoding="utf-8") as f:
            f.write(text)
            f.flush()
            ours = verdict([args.checker, *args.checker_option], f.name, args.timeout, "REJECT")
            official = verdict([args.official, "--from-export"], f.name, args.timeout, "rejects the solution")
        return name, text, ours, official

    def texts():
        for i, root in enumerate(roots):
            name = ".".join(map(str, src.names[src._declared(root)[0]]))
            x, decl = src.slice(root)
            yield f"{i}-original", name, "".join(
                json.dumps(r, ensure_ascii=False, separators=(",", ":")) + "\n" for r in x.rows)
            if "quot" in root:
                continue
            mutator = Mutator(x, decl, random.Random(f"{args.seed} {name}"))
            for m in range(args.mutants):
                text = next(filter(None, (mutator.mutant() for _ in range(20))), None)
                if text:
                    yield f"{i}-mutant{m}", name, text

    def report(future):
        nonlocal failures
        (file, name), text, (ours, our_error), (official, official_error) = future.result()
        original = file.endswith("original")
        counts["original" if original else "mutant", ours, official] += 1
        if original:
            bad = (ours, official) != ("accept", "accept")
        else:
            bad = (ours not in (official, "decline") and official != "deep recursion"
                   or official not in ("accept", "reject", "deep recursion") or ours not in ("accept", "reject", "decline"))
        if bad:
            failures += 1
            if args.keep:
                args.keep.mkdir(parents=True, exist_ok=True)
                (args.keep / f"{file}.ndjson").write_text(text, encoding="utf-8")
        if bad or args.v:
            print(f"{'FAIL ' if bad else ''}{file} {name}: ours {ours}, official {official}", flush=True)
            for error in filter(None, (our_error, official_error)):
                print(f"  {error}", flush=True)

    with cf.ThreadPoolExecutor(args.jobs) as pool:
        running = set()
        for file, name, text in texts():
            running.add(pool.submit(compare, (file, name), text))
            if len(running) >= 2 * args.jobs:
                done, running = cf.wait(running, return_when=cf.FIRST_COMPLETED)
                for future in done:
                    report(future)
        for future in cf.as_completed(running):
            report(future)

    print(f"{'':9} {'ours':15} {'official':15} files")
    for (kind, ours, official), n in sorted(counts.items()):
        print(f"{kind:9} {ours:15} {official:15} {n}")
    print(f"{failures} failures")
    return failures > 0


if __name__ == "__main__":
    sys.setrecursionlimit(1_000_000)
    threading.stack_size(512 << 20)  # gen.py remaps terms recursively
    status = []

    def run():
        try:
            status.append(main())
        except SystemExit as e:  # a thread ignores it
            status.append(e.code)

    thread = threading.Thread(target=run)
    thread.start()
    thread.join()
    sys.exit(status[0] if status else 1)
