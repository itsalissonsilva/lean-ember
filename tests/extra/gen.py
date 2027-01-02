#!/usr/bin/env python3
"""Generate the extra Arena-style tests in tests/extra/{good,bad}/.

    python3 tests/extra/gen.py PATH/TO/good/init-prelude.ndjson [OUTPUT_DIRECTORY]

Each bad test targets a kernel rule that no Arena bad test exercised (see
tests/mutation/expected.json), and has a good twin that differs only in the point under test
(prop-structure-eta needs a different major premise in its twin, and proj-no-projections a type
in another universe; see there), so a rejection of
the bad test can only come from that rule. Bad tests with the same twin share its file; the
variable-* and variables-* tests have none. Tests that need Nat, Eq or And
take the dependency closure of those declarations from the Arena's init-prelude export.

The tests of the Bool, Char.ofNat and String.ofList primitives follow Lean4Lean, which checks
their shapes; their good twin is one unbroken environment, and the two that prove
`∀ p : Prop, p` from a string literal break it in more than one place (see there).

Every test here must be rejected (bad) or accepted (good) by the official kernel too,
except the bad tests in OFFICIAL_ACCEPTS (the C++ kernel checks neither those primitives nor the
definitions of the Nat operations, and leanchecker skips unsafe and partial declarations, invalid
UTF-8 and some flags) and the good ones in OFFICIAL_REJECTS. To check that against leanchecker:
    python3 tests/extra/gen.py --check-official PATH/TO/leanchecker
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
META = {"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"},
                 "format": {"version": "3.1.0"},
                 "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9", "version": "4.36.0"}}}

# For tests of code that only runs with the Lean 4.38 rules.
META_438 = {"meta": {"exporter": {"name": "lean4export", "version": "3.2.0"},
                     "format": {"version": "3.2.0"},
                     "lean": {"githash": "4b0b4e960f459d46bcc702df65fcda065cba602f", "version": "4.38.0-rc1"}}}


class Export:
    """Writes an export with dense, hash-consed name, level and expression tables."""

    def __init__(self, meta=META):
        self.rows = [meta]
        self.names = {(): 0}
        self.levels = {("zero",): 0}
        self.exprs = {}

    def name(self, *parts):
        """Name id for a dotted name given as components, e.g. name("Nat", "mod")."""
        key = ()
        for p in parts:
            parent = self.names[key]
            key = key + (p,)
            if key not in self.names:
                self.names[key] = len(self.names)
                rec = {"in": self.names[key]}
                if isinstance(p, int):
                    rec["num"] = {"pre": parent, "i": p}
                else:
                    rec["str"] = {"pre": parent, "str": p}
                self.rows.append(rec)
        return self.names[key]

    def _level(self, key, body):
        if key not in self.levels:
            self.levels[key] = len(self.levels)
            self.rows.append({"il": self.levels[key], **body})
        return self.levels[key]

    def lsucc(self, l):
        return self._level(("succ", l), {"succ": l})

    def lnum(self, n):
        l = 0
        for _ in range(n):
            l = self.lsucc(l)
        return l

    def lparam(self, name):
        return self._level(("param", name), {"param": name})

    def _expr(self, key, body):
        if key not in self.exprs:
            self.exprs[key] = len(self.exprs)
            self.rows.append({"ie": self.exprs[key], **body})
        return self.exprs[key]

    def _proj(self, name, field, struct):
        return self._expr(("proj", name, field, struct), {"proj": {"typeName": name, "idx": field, "struct": struct}})

    def sort(self, l):
        return self._expr(("sort", l), {"sort": l})

    def bvar(self, i):
        return self._expr(("bvar", i), {"bvar": i})

    def const(self, name, *us):
        return self._expr(("const", name, us), {"const": {"name": name, "us": list(us)}})

    def app(self, f, *args):
        for a in args:
            f = self._expr(("app", f, a), {"app": {"fn": f, "arg": a}})
        return f

    def pi(self, binder, dom, body, info="default"):
        return self._expr(("forallE", binder, dom, body, info),
                          {"forallE": {"binderInfo": info, "body": body, "name": binder, "type": dom}})

    def lam(self, binder, dom, body, info="default"):
        return self._expr(("lam", binder, dom, body, info),
                          {"lam": {"binderInfo": info, "body": body, "name": binder, "type": dom}})

    def let(self, binder, type_, value, body):
        return self._expr(("letE", binder, type_, value, body),
                          {"letE": {"name": binder, "type": type_, "value": value, "body": body, "nondep": False}})

    def nat(self, n):
        return self._expr(("natVal", n), {"natVal": str(n)})

    def axiom(self, name, type_, lps=()):
        self.rows.append({"axiom": {"isUnsafe": False, "levelParams": list(lps), "name": name, "type": type_}})

    def defn(self, name, type_, value, lps=()):
        self.rows.append({"def": {"all": [name], "hints": "opaque", "levelParams": list(lps), "name": name,
                                  "safety": "safe", "type": type_, "value": value}})

    def thm(self, name, type_, value, lps=()):
        self.rows.append({"thm": {"all": [name], "levelParams": list(lps), "name": name, "type": type_,
                                  "value": value}})

    def data(self):
        out = b""
        for r in self.rows:
            if not isinstance(r, bytes):  # else a record written as it is
                r = json.dumps(r, ensure_ascii=False, separators=(",", ":")).encode()
            out += r + b"\n"
        return out

    # -- importing declarations from another export ------------------------------------

    def import_closure(self, path, roots, patch=None):
        """Copy the declarations named in roots, and everything they depend on, from an export.
        patch(record) may change each remapped declaration record before it is written."""
        src = Prelude(path)
        for rec in src.closure(roots):
            rec = src.remap_decl(rec, self)
            if patch:
                patch(rec)
            self.rows.append(rec)


class Prelude:
    """An export read into tables, to extract a dependency closure from it."""

    DECL_KINDS = ("axiom", "def", "thm", "opaque", "quot", "inductive")

    def __init__(self, path):
        self.names = {0: ()}
        self.levels = {0: None}
        self.exprs = {}
        self.decls = []
        with open(path, encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                if "in" in r:
                    node = r.get("str") or r.get("num")
                    self.names[r["in"]] = self.names[node["pre"]] + (node.get("str", node.get("i")),)
                elif "il" in r:
                    self.levels[r["il"]] = r
                elif "ie" in r:
                    self.exprs[r["ie"]] = r
                elif any(k in r for k in self.DECL_KINDS):
                    self.decls.append(r)
        self.by_name = {}
        for r in self.decls:
            for n in self._declared(r):
                self.by_name[self.names[n]] = r

    @staticmethod
    def _declared(r):
        if "inductive" in r:
            d = r["inductive"]
            return [t["name"] for t in d["types"]] + [c["name"] for c in d["ctors"]] + [x["name"] for x in d["recs"]]
        (kind, body), = r.items()
        return [body["name"]]

    def _decl_exprs(self, r):
        if "inductive" in r:
            d = r["inductive"]
            out = [t["type"] for t in d["types"]] + [c["type"] for c in d["ctors"]]
            for x in d["recs"]:
                out.append(x["type"])
                out += [rule["rhs"] for rule in x["rules"]]
            return out
        (kind, body), = r.items()
        return [body[k] for k in ("type", "value") if k in body]

    def _consts(self, e, seen, out):
        stack = [e]
        while stack:
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            r = self.exprs[i]
            if "const" in r:
                out.add(self.names[r["const"]["name"]])
            elif "proj" in r:
                out.add(self.names[r["proj"]["typeName"]])
            elif "natVal" in r:
                out.add(("Nat",))
            elif "strVal" in r:
                out.add(("String",))
            for k in ("app", "lam", "forallE", "letE", "proj", "mdata"):
                if k in r:
                    b = r[k]
                    for f in ("fn", "arg", "type", "body", "value", "struct", "expr"):
                        if f in b:
                            stack.append(b[f])

    def closure(self, roots):
        """The declarations of roots and their dependencies, in export order."""
        want, todo, seen_e = set(), [tuple(r) for r in roots], set()
        while todo:
            n = todo.pop()
            r = self.by_name[n]
            if id(r) in want:
                continue
            want.add(id(r))
            used = set()
            for e in self._decl_exprs(r):
                self._consts(e, seen_e, used)
            if "inductive" in r:
                used |= {self.names[n] for n in self._declared(r)}
            if "quot" in r:
                used.add(("Eq",))
            missing = [u for u in used if u not in self.by_name]
            if missing:
                raise ValueError(f"{'.'.join(map(str, n))} depends on undeclared {missing}")
            todo += list(used)
            seen_e = set()  # constants are what matters; recount per declaration
        return [r for r in self.decls if id(r) in want]

    def remap_decl(self, r, out):
        """r with every name, level and expression index re-made in the Export `out`."""
        def name(n):
            return out.name(*self.names[n])

        def level(l):
            if l == 0:
                return 0
            rec = self.levels[l]
            if "succ" in rec:
                return out.lsucc(level(rec["succ"]))
            if "param" in rec:
                return out.lparam(name(rec["param"]))
            kind = "max" if "max" in rec else "imax"
            a, b = (level(x) for x in rec[kind])
            return out._level((kind, a, b), {kind: [a, b]})

        memo = {}

        def expr(e):
            if e in memo:
                return memo[e]
            r = self.exprs[e]
            if "bvar" in r:
                v = out.bvar(r["bvar"])
            elif "sort" in r:
                v = out.sort(level(r["sort"]))
            elif "const" in r:
                v = out.const(name(r["const"]["name"]), *(level(u) for u in r["const"]["us"]))
            elif "app" in r:
                v = out.app(expr(r["app"]["fn"]), expr(r["app"]["arg"]))
            elif "lam" in r or "forallE" in r:
                k = "lam" if "lam" in r else "forallE"
                b = r[k]
                v = (out.lam if k == "lam" else out.pi)(name(b["name"]), expr(b["type"]), expr(b["body"]),
                                                         b["binderInfo"])
            elif "letE" in r:
                b = r["letE"]
                args = (name(b["name"]), expr(b["type"]), expr(b["value"]), expr(b["body"]), b["nondep"])
                v = out._expr(("letE",) + args, {"letE": {"name": args[0], "type": args[1], "value": args[2],
                                                          "body": args[3], "nondep": args[4]}})
            elif "proj" in r:
                b = r["proj"]
                args = (name(b["typeName"]), b["idx"], expr(b["struct"]))
                v = out._expr(("proj",) + args, {"proj": {"typeName": args[0], "idx": args[1], "struct": args[2]}})
            elif "natVal" in r:
                v = out.nat(int(r["natVal"]))
            elif "strVal" in r:
                v = out._expr(("strVal", r["strVal"]), {"strVal": r["strVal"]})
            elif "mdata" in r:
                v = expr(r["mdata"]["expr"])
            else:
                raise ValueError(f"unknown expression record {r}")
            memo[e] = v
            return v

        def fix(d, names=(), name_lists=(), exprs=()):
            d = dict(d)
            for k in names:
                if k in d:
                    d[k] = name(d[k])
            for k in name_lists:
                if k in d:
                    d[k] = [name(x) for x in d[k]]
            for k in exprs:
                if k in d:
                    d[k] = expr(d[k])
            return d

        if "inductive" in r:
            d = r["inductive"]
            types = [fix(t, ("name",), ("levelParams", "ctors", "all"), ("type",)) for t in d["types"]]
            ctors = [fix(c, ("name", "induct"), ("levelParams",), ("type",)) for c in d["ctors"]]
            recs = []
            for x in d["recs"]:
                x2 = fix(x, ("name",), ("levelParams", "all"), ("type",))
                x2["rules"] = [fix(rule, ("ctor",), (), ("rhs",)) for rule in x["rules"]]
                recs.append(x2)
            return {"inductive": {"ctors": ctors, "recs": recs, "types": types}}
        (kind, body), = r.items()
        return {kind: fix(body, ("name",), ("levelParams", "all"), ("type", "value"))}


# -- the tests ---------------------------------------------------------------------------

def binder_domains(bad):
    """Pi types are compared with their binder domains: `fun (x : B) => c` is not an `A → C`.
    The codomain is the same on both sides, so only the domain can tell them apart."""
    x = Export()
    A, B, C, c = x.name("A"), x.name("B"), x.name("C"), x.name("c")
    n, xn = x.name("bad" if bad else "good"), x.name("x")
    ty = x.sort(x.lnum(1))
    for t in (A, B, C):
        x.axiom(t, ty)
    x.axiom(c, x.const(C))
    x.defn(n, x.pi(xn, x.const(A), x.const(C)), x.lam(xn, x.const(B if bad else A), x.const(c)))
    return x


def const_levels(bad):
    """Constants are compared with their universe levels: `C.{0}` is not `C.{1}`."""
    x = Export()
    C, c, u, n = x.name("C"), x.name("c"), x.name("u"), x.name("bad" if bad else "good")
    x.axiom(C, x.sort(x.lnum(1)), [u])
    x.axiom(c, x.const(C, 0))
    x.defn(n, x.const(C, x.lnum(1) if bad else 0), x.const(c))
    return x


def level_params_order(bad):
    """Universe arguments follow the order of the parameters: `B.{0, 1} : Type 1` for `B.{v, u} : Type u`, though
    `A.{0, 1} : Type 0` for `A.{u, v} : Type u`."""
    x = Export()
    a, b, u, v, n = x.name("A"), x.name("B"), x.name("u"), x.name("v"), x.name("bad" if bad else "good")
    type_u = x.sort(x.lsucc(x.lparam(u)))
    x.axiom(a, type_u, [u, v])
    x.axiom(b, type_u, [v, u])
    x.defn(x.name("a"), x.sort(x.lnum(1)), x.const(a, 0, x.lnum(1)))
    x.defn(n, x.sort(x.lnum(1 if bad else 2)), x.const(b, 0, x.lnum(1)))
    return x


def level_param_argument(bad):
    """A universe parameter as an argument is that of the declaration: for `A.{u, v} : Type u`,
    `A.{u, v} : Type u` but not `A.{w, v} : Type u`."""
    x = Export()
    a, u, v, w = x.name("A"), x.name("u"), x.name("v"), x.name("w")
    type_u = x.sort(x.lsucc(x.lparam(u)))
    x.axiom(a, type_u, [u, v])
    first = x.lparam(w if bad else u)
    x.defn(x.name("bad" if bad else "good"), type_u, x.const(a, first, x.lparam(v)), [u, v, w])
    return x


def applied_levels(bad, prelude=None):
    """So are the constants of applications with equal arguments: `ULift.{0, 1} A` is not
    `ULift.{1, 1} A`, nor, without the prelude, `F.{0} A` `F.{1} A`, where `F.{u} x` is `C.{u} x`."""
    x = Export()
    A, c, v = x.name("A"), x.name("c"), x.name("x")
    one, two = x.lnum(1), x.sort(x.lnum(2))
    if prelude:
        x.import_closure(prelude, [("ULift",)])
        F, rest = x.name("ULift"), (one,)
    else:
        C, F, u, rest = x.name("C"), x.name("F"), x.name("u"), ()
        x.axiom(C, x.pi(v, two, two), [u])
        x.defn(F, x.pi(v, two, two), x.lam(v, two, x.app(x.const(C, x.lparam(u)), x.bvar(0))), [u])
    x.axiom(A, two)
    x.axiom(c, x.app(x.const(F, 0, *rest), x.const(A)))
    x.defn(x.name("bad" if bad else "good"), x.app(x.const(F, one if bad else 0, *rest), x.const(A)), x.const(c))
    return x


def nat_mod(bad, prelude):
    """Nat.mod on literals computes the remainder: `7 % 2` is 1, so `7 % 2 = 3` has no `rfl` proof."""
    x = Export()
    x.import_closure(prelude, [("Nat", "mod"), ("Eq",)])
    one = x.lnum(1)
    nat = x.const(x.name("Nat"))
    lhs = x.app(x.const(x.name("Nat", "mod")), x.nat(7), x.nat(2))
    rhs = x.nat(3 if bad else 1)
    stmt = x.app(x.const(x.name("Eq"), one), nat, lhs, rhs)
    proof = x.app(x.const(x.name("Eq", "refl"), one), nat, rhs)
    x.thm(x.name("bad" if bad else "good"), stmt, proof)
    return x


def nat_sub_modified(bad, prelude, helper):
    """`Nat.sub 3 1 = 2` by `rfl`, with `Nat.sub := fun x y => x` or, with `helper`, an opaque
    `Nat.pred`, which does not unfold. The official kernel accepts both: it reduces any `Nat.sub`
    natively."""
    x = Export()
    nat, b = x.const(x.name("Nat")), x.name("x")
    sub, pred = x.name("Nat", "sub"), x.name("Nat", "pred")

    def patch(rec):
        body = rec.get("def", {})
        if helper and body.get("name") == pred:
            del rec["def"], body["hints"], body["safety"]
            rec["opaque"] = {**body, "isUnsafe": False}
        elif not helper and body.get("name") == sub:
            body["value"] = x.lam(b, nat, x.lam(b, nat, x.bvar(1)))

    x.import_closure(prelude, [("Nat", "sub"), ("Eq",)], patch if bad else None)
    one, two = x.lnum(1), x.nat(2)
    lhs = x.app(x.const(sub), x.nat(3), x.nat(1))
    x.thm(x.name("bad" if bad else "good"), x.app(x.const(x.name("Eq"), one), nat, lhs, two),
          x.app(x.const(x.name("Eq", "refl"), one), nat, two))
    return x


def ctor_param_lambda(bad, prelude):
    """Change the second parameter of And.intro from forall to fun. The outer
    forall is still present, so checking only the first binder misses the error."""
    x = Export()
    x.import_closure(prelude, [("And",)])
    if bad:
        ctor = x.rows[-1]["inductive"]["ctors"][0]
        exprs = {r["ie"]: r for r in x.rows if "ie" in r}
        second = exprs[exprs[ctor["type"]]["forallE"]["body"]]
        second["lam"] = second.pop("forallE")
    return x


def prop_structure_eta(bad, prelude):
    """A recursor on a structure in Prop does not reduce on an opaque major premise: with
    `h : And p q` an axiom, `And.rec (motive := fun _ => Type) (fun _ _ => A) h` is stuck, not `A`.
    The good twin applies it to `And.intro hp hq`, where iota reduction gives `A`."""
    x = Export()
    x.import_closure(prelude, [("And",)])
    prop, type_ = x.sort(0), x.sort(x.lnum(1))
    p, q, A, a = x.name("p"), x.name("q"), x.name("A"), x.name("a")
    hp, hq, h = x.name("hp"), x.name("hq"), x.name("h")
    for n in (p, q):
        x.axiom(n, prop)
    x.axiom(A, type_)
    x.axiom(a, x.const(A))
    P, Q = x.const(p), x.const(q)
    and_pq = x.app(x.const(x.name("And")), P, Q)
    if bad:
        x.axiom(h, and_pq)
        major = x.const(h)
    else:
        x.axiom(hp, P)
        x.axiom(hq, Q)
        major = x.app(x.const(x.name("And", "intro")), P, Q, x.const(hp), x.const(hq))
    t, l, r = x.name("t"), x.name("left"), x.name("right")
    motive = x.lam(t, and_pq, type_)
    minor = x.lam(l, P, x.lam(r, Q, x.const(A)))
    stuck = x.app(x.const(x.name("And", "rec"), x.lnum(2)), P, Q, motive, minor, major)
    x.defn(x.name("bad" if bad else "good"), stuck, x.const(a))
    return x


def rec_rule_proof(bad, prelude):
    """The recursor rules in the export are compared with the derived ones, and a proof is not
    equal to a rule just because it is a proof. The bad test replaces the first rule of
    Bool.rec (the derived `fun motive false true => false`) with `hp : p`, an axiom proving a
    proposition. Both tests declare `p` and `hp`; only the bad one uses `hp` as the rule."""
    x = Export()
    p, hp = x.name("p"), x.name("hp")
    x.axiom(p, x.sort(0))
    x.axiom(hp, x.const(p))
    proof = x.const(hp)
    bool_rec = x.name("Bool", "rec")

    def patch(rec):
        if bad and "inductive" in rec:
            for r in rec["inductive"]["recs"]:
                if r["name"] == bool_rec:
                    r["rules"][0]["rhs"] = proof

    x.import_closure(prelude, [("Bool",)], patch)
    return x


def rec_only_defeq(bad, prelude, part):
    """The exported recursor must be the derived one, not just equal to it by definition. The bad
    test wraps the type of Bool.rec, or its first rule, in an unused `let`."""
    x = Export()
    prop, type_ = x.sort(0), x.sort(x.lnum(1))

    def patch(rec):
        if bad and "inductive" in rec:
            (r,) = rec["inductive"]["recs"]
            owner, key = (r, "type") if part == "type" else (r["rules"][0], "rhs")
            let = {"name": x.name("x"), "type": type_, "value": prop, "body": owner[key], "nondep": False}
            owner[key] = x._expr(("letE", *let.values()), {"letE": let})

    x.import_closure(prelude, [("Bool",)], patch)
    return x


def rec_sort(bad, prelude):
    """The universe levels in the sorts of an exported recursor are compared. The motive of
    Bool.rec is `Bool → Sort u`; the bad test has `Bool → Sort 0`."""
    x = Export()

    def patch(rec):
        if bad and "inductive" in rec:
            (r,) = rec["inductive"]["recs"]
            nodes = {row["ie"]: row for row in x.rows if "ie" in row}
            t = nodes[r["type"]]["forallE"]
            motive = nodes[t["type"]]["forallE"]
            r["type"] = x.pi(t["name"], x.pi(motive["name"], motive["type"], x.sort(0)), t["body"], t["binderInfo"])

    x.import_closure(prelude, [("Bool",)], patch)
    return x


def rec_levels(bad, prelude, missing=False):
    """The universe levels of an exported recursor are compared up to equivalence, because Lean
    simplifies some of them. With `axiom C.{w} : Type w`, the test declares

        inductive Box.{a, b, c} (α : Type c) : Type (max (max a b) c) | mk : C.{max a b} → α → Box α
        inductive N.{a, b} : Type s                                   | mk : Box.{max a b, b, s} N → N

    where s = max 1 (max a b). N.rec has a minor premise for Box.mk, where C has the level
    `max (max a b) b`, and Lean exports `max a b`. The bad test has `a` there. With `missing`, the
    bad test has `Box N`, without levels, in place of `Box.{max a b, b, s} N`."""
    x = Export()
    C, Box, mk, N, nmk = x.name("C"), x.name("Box"), x.name("Box", "mk"), x.name("N"), x.name("N", "mk")
    na, nb, nc, nu, v = (x.name(n) for n in ("a", "b", "c", "u", "x"))
    a, b, c, u, one = x.lparam(na), x.lparam(nb), x.lparam(nc), x.lparam(nu), x.lnum(1)

    def lmax(l1, l2):
        return x._level(("max", l1, l2), {"max": [l1, l2]})

    ab = lmax(a, b)
    s = lmax(one, ab)

    def pis(doms, body, make=x.pi):
        for d in reversed(doms):
            body = make(v, d, body)
        return body

    def inductive(name, lps, type_, params, nested, ctor, ctor_type, fields, recs):
        shared = {"isUnsafe": False, "levelParams": lps}
        x.rows.append({"inductive": {
            "ctors": [{**shared, "cidx": 0, "induct": name, "name": ctor, "numFields": fields, "numParams": params,
                       "type": ctor_type}],
            "recs": [{"all": [name], "isUnsafe": False, "k": False, "levelParams": [nu] + lps, "name": rec,
                      "numIndices": 0, "numMinors": 1 + nested, "numMotives": 1 + nested, "numParams": params,
                      "rules": [{"ctor": rule_ctor, "nfields": n, "rhs": rhs}], "type": t}
                     for rec, t, rule_ctor, n, rhs in recs],
            "types": [{**shared, "all": [name], "ctors": [ctor], "isRec": nested > 0, "isReflexive": False,
                       "name": name, "numIndices": 0, "numNested": nested, "numParams": params, "type": type_}]}})

    def var(*indices):
        return [x.bvar(i) for i in indices]

    w = x.name("w")
    x.axiom(C, x.sort(x.lsucc(x.lparam(w))), [w])
    sort_u, lps = x.sort(u), [na, nb, nc]
    box, mk_, c_f = x.const(Box, a, b, c), x.const(mk, a, b, c), x.const(C, ab)
    alpha = x.sort(x.lsucc(c))
    minor = pis([c_f, x.bvar(2)], x.app(x.bvar(2), x.app(mk_, *var(3, 1, 0))))
    head = [alpha, x.pi(v, x.app(box, x.bvar(0)), sort_u), minor]
    inductive(Box, lps, x.pi(v, alpha, x.sort(x.lsucc(lmax(ab, c)))), 1, 0, mk,
              pis([alpha, c_f, x.bvar(1)], x.app(box, x.bvar(2))), 2,
              [(x.name("Box", "rec"), pis(head + [x.app(box, x.bvar(2))], x.app(*var(2, 0))), mk, 2,
                pis(head + [c_f, x.bvar(3)], x.app(*var(2, 1, 0)), x.lam))])

    n, nmk_ = x.const(N, a, b), x.const(nmk, a, b)
    box_n, box_mk = x.app(x.const(Box, *() if bad and missing else (ab, b, s)), n), x.app(x.const(mk, ab, b, s), n)
    c_l = x.const(C, a if bad and not missing else ab)
    rec, rec_1 = x.name("N", "rec"), x.name("N", "rec_1")
    head = [x.pi(v, n, sort_u), x.pi(v, box_n, sort_u),
            pis([box_n, x.app(*var(1, 0))], x.app(x.bvar(3), x.app(nmk_, x.bvar(1)))),
            pis([c_l, n, x.app(*var(4, 0))], x.app(x.bvar(4), x.app(box_mk, *var(2, 1))))]
    inductive(N, [na, nb], x.sort(x.lsucc(s)), 0, 1, nmk, x.pi(v, box_n, n), 1,
              [(rec, pis(head + [n], x.app(*var(4, 0))), nmk, 1,
                pis(head + [box_n], x.app(*var(2, 0), x.app(x.const(rec_1, u, a, b), *var(4, 3, 2, 1, 0))), x.lam)),
               (rec_1, pis(head + [box_n], x.app(*var(3, 0))), mk, 2,
                pis(head + [c_l, n], x.app(*var(2, 1, 0), x.app(x.const(rec, u, a, b), *var(5, 4, 3, 2, 0))), x.lam))])
    return x


def quot_axioms(bad, prelude):
    """`Quot.lift f h (Quot.mk r a)` reduces to `f a` only for the quotient declarations, for
    which the shape of `Eq` is checked. The bad test declares the same four constants as axioms."""
    x = Export()
    quot = [("Quot",), ("Quot", "mk"), ("Quot", "lift"), ("Quot", "ind")]
    if bad:
        x.import_closure(prelude, [("Eq",)])
        src = Prelude(prelude)
        for r in src.closure(quot):
            if "quot" in r:
                q = src.remap_decl(r, x)["quot"]
                x.axiom(q["name"], q["type"], q["levelParams"])
    else:
        x.import_closure(prelude, quot)
    T, t, r, f, h, v, one = *(x.name(n) for n in ("T", "t", "r", "f", "h", "x")), x.lnum(1)
    eq, refl = x.const(x.name("Eq"), one), x.const(x.name("Eq", "refl"), one)
    ty = x.const(T)
    x.axiom(T, x.sort(one))
    x.axiom(t, ty)
    x.axiom(r, x.pi(v, ty, x.pi(v, ty, x.sort(0))))
    x.axiom(f, x.pi(v, ty, ty))
    x.axiom(h, x.pi(v, ty, x.pi(v, ty, x.pi(v, x.app(x.const(r), x.bvar(1), x.bvar(0)), x.app(
        eq, ty, x.app(x.const(f), x.bvar(2)), x.app(x.const(f), x.bvar(1)))))))
    lift = x.app(x.const(x.name("Quot", "lift"), one, one), ty, x.const(r), ty, x.const(f), x.const(h), x.bvar(0))
    mk = x.app(x.const(x.name("Quot", "mk"), one), ty, x.const(r), x.const(t))
    f_t = x.app(x.const(f), x.const(t))
    # leanchecker adds the four constants when it meets `Quot`, so the theorem has to name it
    proof = x.app(x.lam(v, x.app(x.const(x.name("Quot"), one), ty, x.const(r)), x.app(refl, ty, lift)), mk)
    x.thm(x.name("bad" if bad else "good"), x.app(eq, ty, f_t, f_t), proof)
    return x


# -- the Bool, Char.ofNat and String.ofList primitives -------------------------------------
# The C++ kernel (leanchecker) checks none of these, and accepts the bad tests below (see
# OFFICIAL_ACCEPTS); Lean4Lean, which this checker ports, rejects them (Primitive.lean). Each
# builds the smallest environment that passes Lean4Lean's checks -- Nat from the prelude,
# `Char := Nat`, `String := Nat`, List as three axioms -- and breaks one thing.

def _str(x, s):
    return x._expr(("strVal", s), {"strVal": s})


def _rename(x, prelude, root, renames):
    """root's closure from the prelude, with name components renamed: {(old_pre, old): (new_pre,
    new)}, where a pre is a name tuple (() for the root)."""
    pres = {pre: x.name(*pre) if pre else 0 for pair in renames.items() for pre, _ in pair}
    x.import_closure(prelude, [root])
    for r in x.rows:
        if "str" in r:
            for (old_pre, old), (new_pre, new) in renames.items():
                if r["str"] == {"pre": pres[old_pre], "str": old}:
                    r["str"] = {"pre": pres[new_pre], "str": new}


def _string_env(x, prelude, broken=None):
    """Nat, `Char := Nat`, `Char.ofNat := fun n => n`, List.{u} with List.nil and List.cons as
    axioms, `String := Nat` and `String.ofList := fun _ => 0`; broken names the part to break."""
    x.import_closure(prelude, [("Nat",)])
    nat, type_ = x.const(x.name("Nat")), x.sort(x.lnum(1))
    n, l, a, h, t = (x.name(s) for s in ("n", "l", "a", "h", "t"))
    char = x.name("Char")
    x.defn(char, type_, nat)
    ofnat_type = x.pi(n, nat, nat if broken == "char-of-nat-type" else x.const(char))
    ofnat_value = x.lam(n, nat, x.bvar(0))
    of_nat = x.name("Char", "ofNat")
    if broken == "char-of-nat-axiom":
        x.axiom(of_nat, ofnat_type)
    else:
        x.defn(of_nat, ofnat_type, ofnat_value, [x.name("u")] if broken == "char-of-nat-levels" else [])
        if broken == "char-of-nat-unsafe":
            x.rows[-1]["def"]["safety"] = "unsafe"
    u = x.name("u")
    tu = x.sort(x.lsucc(x.lparam(u)))
    lst = x.name("List")
    x.axiom(lst, x.pi(a, tu, tu), [u])
    list_a = lambda i: x.app(x.const(lst, x.lparam(u)), x.bvar(i))  # noqa: E731
    x.axiom(x.name("List", "nil"), x.pi(a, tu, nat if broken == "list-nil-type" else list_a(0)), [u])
    cons_end = nat if broken == "list-cons-type" else list_a(2)
    x.axiom(x.name("List", "cons"), x.pi(a, tu, x.pi(h, x.bvar(0), x.pi(t, list_a(1), cons_end))), [u])
    string = x.name("String")
    if broken in ("string-literal-needs-primitives", "string-of-list-type"):
        _rename(x, prelude, ("False",), {((), "False"): ((), "String")})
    else:
        x.defn(string, type_, nat)
    list_char = x.app(x.const(lst, 0), x.const(char))
    if broken != "string-literal-needs-primitives":
        codomain = nat if broken == "string-of-list-type" else x.const(string)
        x.defn(x.name("String", "ofList"), x.pi(l, list_char, codomain), x.lam(l, list_char, x.nat(0)))
    if broken in ("string-literal-needs-primitives", "string-of-list-type"):
        # String is an empty Prop: `∀ p : Prop, p := fun p => String.rec (fun _ => p) "a"`
        prop, p = x.sort(0), x.name("p")
        motive = x.lam(h, x.const(string), x.bvar(1))
        rec = x.app(x.const(x.name("String", "rec"), 0), motive, _str(x, "a"))
        x.thm(x.name("bad"), x.pi(p, prop, x.bvar(0)), x.lam(p, prop, rec))
    elif broken is None:
        x.defn(x.name("good"), x.const(string), _str(x, "a"))
    return x


PRIMITIVE_DOCS = {
    "string-literal-needs-primitives": "A string literal needs Char.ofNat and String.ofList: the bad test "
        "declares neither, names an empty Prop `String`, and proves `∀ p : Prop, p` from \"a\".",
    "string-of-list-type": "String.ofList must have type `List Char → String`: the bad test declares it "
        "into Nat, names an empty Prop `String`, and proves `∀ p : Prop, p` from \"a\".",
    "char-of-nat-axiom": "Char.ofNat may only be declared as a definition, not as an axiom.",
    "char-of-nat-unsafe": "Char.ofNat must be a safe definition.",
    "char-of-nat-levels": "Char.ofNat must have no universe parameters.",
    "char-of-nat-type": "Char.ofNat must have type `Nat → Char` exactly (here `Nat → Nat`, with `Char := Nat`).",
    "list-nil-type": "String.ofList needs `List.nil.{0} Char : List Char`.",
    "list-cons-type": "String.ofList needs `List.cons.{0} Char : Char → List Char → List Char`.",
}


def primitive_test(broken):
    def make(bad, prelude):
        return _string_env(Export(), prelude, broken if bad else None)
    make.__doc__ = PRIMITIVE_DOCS[broken] + " The good twin is the unbroken environment with `\"a\" : String`."
    return make


def bool_shape(bad, prelude):
    """Bool must be the inductive type with constructors `false` and `true`: an empty Prop
    named `Bool` is rejected. The good twin is the prelude's Bool."""
    x = Export()
    if bad:
        _rename(x, prelude, ("False",), {((), "False"): ((), "Bool")})
    else:
        x.import_closure(prelude, [("Bool",)])
    return x


def primitive_inductive_name(bad, prelude):
    """An inductive type may not take a primitive's name: an empty Prop named `Char.ofNat` (good
    twin: `Char.other`)."""
    x = Export()
    _rename(x, prelude, ("False",), {((), "False"): (("Char",), "ofNat" if bad else "other")})
    return x


def primitive_ctor_name(bad, prelude):
    """A constructor may not take a primitive's name: True renamed to `String`, with its
    constructor `String.ofList` (good twin: `String.intro`)."""
    x = Export()
    renames = {((), "True"): ((), "String")}
    if bad:
        renames[(("True",), "intro")] = (("True",), "ofList")
    _rename(x, prelude, ("True",), renames)
    return x


def quot_not_quotient(bad):
    """Quot.mk and Quot.ind are quotient constants only once Quot is one: their types name Quot,
    so with `def Quot α r := α → α` they would prove `∀ p : Prop, p`. The good twin declares
    the same constants as axioms, which the kernel accepts whatever they say. It names them `Q`
    because leanchecker drops any constant named `Quot.mk`, `Quot.lift` or `Quot.ind` before
    replaying an export."""
    x = Export()
    u = x.name("u")
    lu = x.lparam(u)
    q = "Quot" if bad else "Q"
    Quot, mk, ind = x.name(q), x.name(q, "mk"), x.name(q, "ind")
    nA, nR, nB, na, nq, np = (x.name(s) for s in ("α", "r", "β", "a", "q", "p"))
    prop, sortu = x.sort(0), x.sort(lu)
    rel = x.pi(na, x.bvar(0), x.pi(na, x.bvar(1), prop))  # α → α → Prop, under α
    x.defn(Quot, x.pi(nA, sortu, x.pi(nR, rel, sortu)),
           x.lam(nA, sortu, x.lam(nR, rel, x.pi(na, x.bvar(1), x.bvar(2)))), lps=(u,))

    def quot(a, r, level=lu):
        return x.app(x.const(Quot, level), a, r)

    def declare(name, kind, type_):
        if bad:
            x.rows.append({"quot": {"kind": kind, "levelParams": [u], "name": name, "type": type_}})
        else:
            x.axiom(name, type_, [u])

    # Quot.mk : (α : Sort u) → (r : α → α → Prop) → α → Quot α r
    declare(mk, "ctor", x.pi(nA, sortu, x.pi(nR, rel, x.pi(na, x.bvar(1), quot(x.bvar(2), x.bvar(1))))))
    # Quot.ind : (α) → (r) → (β : Quot α r → Prop) → (∀ a, β (Quot.mk α r a)) → ∀ q, β q
    motive = x.pi(nq, quot(x.bvar(1), x.bvar(0)), prop)
    minor = x.pi(na, x.bvar(2), x.app(x.bvar(1), x.app(x.const(mk, lu), x.bvar(3), x.bvar(2), x.bvar(0))))
    concl = x.pi(nq, quot(x.bvar(3), x.bvar(2)), x.app(x.bvar(2), x.bvar(0)))
    declare(ind, "ind", x.pi(nA, sortu, x.pi(nR, rel, x.pi(nB, motive, x.pi(na, minor, concl)))))
    # F := ∀ p : Prop, p. Quot F r unfolds to F → F, inhabited by the identity.
    F = x.pi(np, prop, x.bvar(0))
    r = x.lam(na, F, x.lam(na, F, F))
    ident = x.lam(na, F, x.bvar(0))
    proof = x.app(x.const(ind, 0), F, r, x.lam(nq, quot(F, r, 0), F), ident, ident)
    x.thm(x.name("bad" if bad else "good"), F, proof)
    return x


def _cases_env(prelude, *roots):
    """An export with Nat, Eq and `roots`, and helpers for definitions that apply a recursor:
    `define(name, binders, result, value)` and `claim(name, lhs, rhs)`, a theorem by `rfl`."""
    x = Export()
    x.import_closure(prelude, [("Nat",), ("Eq",), *roots])
    nat = x.const(x.name("Nat"))
    one = x.lnum(1)
    b = x.name("x")

    def define(name, binders, result, value):
        for dom in reversed(binders):
            result, value = x.pi(b, dom, result), x.lam(b, dom, value)
        x.defn(x.name(name), result, value)
        return x.const(x.name(name))

    def claim(name, lhs, rhs):
        x.thm(x.name(name), x.app(x.const(x.name("Eq"), one), nat, lhs, rhs),
              x.app(x.const(x.name("Eq", "refl"), one), nat, rhs))

    def fun(n, body, dom=nat):
        for _ in range(n):
            body = x.lam(b, dom, body)
        return body

    return x, nat, define, claim, fun


def cases_on_hypothesis(bad, prelude):
    """`f t z s := Nat.rec z (fun n ih => s ih) t` has the shape of `casesOn`, but passes on the
    induction hypothesis: `f 3 7 id` is 7. Taken for `casesOn` it would be `id 2`."""
    x, nat, define, claim, fun = _cases_env(prelude)
    v = x.bvar
    rec = x.app(x.const(x.name("Nat", "rec"), x.lnum(1)), fun(1, nat))
    f = define("f", [nat, nat, x.pi(x.name("x"), nat, nat)], nat,
               x.app(rec, v(1), fun(2, x.app(v(2), v(0))), v(2)))
    claim("bad" if bad else "good", x.app(f, x.nat(3), x.nat(7), fun(1, v(0))), x.nat(2 if bad else 7))
    return x


def cases_on_arguments(bad, prelude):
    """`f p m := Prod.rec (fun a b => m b a) p` has the shape of `casesOn`, but swaps the fields:
    `f (1, 2) (fun a b => a)` is 2, not 1. Both tests also use two definitions that only choose a
    branch, one with the order of `casesOn` and one with the major premise last."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Prod",))
    v = x.bvar
    fn = x.pi(x.name("x"), nat, nat)
    fn2 = x.pi(x.name("x"), nat, fn)
    rec = x.app(x.const(x.name("Nat", "rec"), x.lnum(1)), fun(1, fn))
    first = define("majorFirst", [nat, fn, fn2], fn, x.app(rec, v(1), fun(1, x.lam(x.name("x"), fn, x.app(v(2), v(1)))), v(2)))
    last = define("majorLast", [fn, fn2, nat], fn, x.app(rec, v(2), fun(1, x.lam(x.name("x"), fn, x.app(v(3), v(1)))), v(0)))
    zero, succ = fun(1, v(0)), fun(2, v(1))
    claim("firstSucc", x.app(first, x.nat(3), zero, succ, x.nat(5)), x.nat(2))
    claim("firstZero", x.app(first, x.nat(0), zero, succ, x.nat(5)), x.nat(5))
    claim("lastSucc", x.app(last, zero, succ, x.nat(3), x.nat(5)), x.nat(2))
    pair = x.app(x.const(x.name("Prod"), 0, 0), nat, nat)
    f = define("f", [pair, fn2], nat,
               x.app(x.const(x.name("Prod", "rec"), x.lnum(1), 0, 0), nat, nat, x.lam(x.name("x"), pair, nat),
                     fun(2, x.app(v(2), v(0), v(1))), v(1)))
    p = x.app(x.const(x.name("Prod", "mk"), 0, 0), nat, nat, x.nat(1), x.nat(2))
    claim("bad" if bad else "good", x.app(f, p, fun(2, v(1))), x.nat(1 if bad else 2))
    return x


def cases_on_missing_lambda(bad, prelude):
    """`f t z s := Nat.rec z (fun n => s n) t` still passes the induction hypothesis to `s n`:
    `f 1 z (fun _ ih => ih)` is `z`. Taken for `casesOn` it would be `fun ih => ih` for every `z`,
    and `f 1 1 s = f 1 0 s` would prove `1 = 0`."""
    x, nat, define, claim, fun = _cases_env(prelude)
    b, v = x.name("x"), x.bvar
    rec = x.app(x.const(x.name("Nat", "rec"), x.lnum(1)), fun(1, nat))
    f = define("f", [nat, nat, x.pi(b, nat, x.pi(b, nat, nat))], nat,
               x.app(rec, v(1), fun(1, x.app(v(1), v(0))), v(2)))
    s = fun(2, v(0))
    claim("bad" if bad else "good", x.app(f, x.nat(1), x.nat(1), s), x.app(f, x.nat(1), x.nat(0), s) if bad else x.nat(1))
    return x


def cases_on_extra_lambda(bad, prelude):
    """`f t z s := Nat.rec z (fun n ih y => s n) t` drops its next argument: for `s := fun _ m => m`,
    `f 1 z s (fun _ => 0) 1` is 1. Taken for `casesOn` it would be `(fun _ => 0) 1`."""
    x, nat, define, claim, fun = _cases_env(prelude)
    b, v = x.name("x"), x.bvar
    fn = x.pi(b, nat, nat)
    fn2 = x.pi(b, fn, fn)
    rec = x.app(x.const(x.name("Nat", "rec"), x.lnum(1)), fun(1, fn2))
    minor = fun(1, x.lam(b, fn2, x.lam(b, fn, x.app(v(3), v(2)))))
    f = define("f", [nat, fn2, x.pi(b, nat, fn)], fn2, x.app(rec, v(1), minor, v(2)))
    zero = fun(1, x.nat(0))
    lhs = x.app(f, x.nat(1), fun(1, zero, fn), fun(2, v(0)), zero, x.nat(1))
    claim("bad" if bad else "good", lhs, x.nat(0 if bad else 1))
    return x


def unit_like_cache(bad):
    """Whether a type is unit-like is only remembered within a declaration: `Empty A` is, for a
    local `A` whose expression id a later theorem reuses, so its `Other A` gets the id of an
    `Empty A`. `Other A` has no fields either in the good test, and one of type `A` in the bad one."""
    x = Export(META_438)
    b, v, type_ = x.name("x"), x.bvar, x.sort(x.lnum(1))
    motive_level = x.name("u")

    def structure(name, field):
        ind, mk, rec = x.name(name), x.name(name, "mk"), x.name(name, "rec")
        I, c, n = x.const(ind), x.const(mk), int(field)
        args = [v(0)] if field else []
        bind = lambda binder, dom, body: binder(b, dom, body) if field else body
        ctor = x.pi(b, type_, bind(x.pi, v(0), x.app(I, v(n))))
        motive = x.pi(b, x.app(I, v(0)), x.sort(x.lparam(motive_level)))
        minor = bind(x.pi, v(1), x.app(v(n), x.app(c, v(1 + n), *args)))
        rec_type = x.pi(b, type_, x.pi(b, motive, x.pi(b, minor, x.pi(b, x.app(I, v(2)), x.app(v(2), v(0))))))
        rule = x.lam(b, type_, x.lam(b, motive, x.lam(b, minor, bind(x.lam, v(2), x.app(v(n), *args)))))
        shared = {"isUnsafe": False, "numParams": 1}
        x.rows.append({"inductive": {
            "ctors": [{**shared, "cidx": 0, "induct": ind, "levelParams": [], "name": mk, "numFields": n, "type": ctor}],
            "recs": [{**shared, "all": [ind], "k": False, "levelParams": [motive_level], "name": rec, "numIndices": 0,
                      "numMinors": 1, "numMotives": 1, "rules": [{"ctor": mk, "nfields": n, "rhs": rule}],
                      "type": rec_type}],
            "types": [{**shared, "all": [ind], "ctors": [mk], "hasEta": True, "hasLargeElim": True,
                       "hasProjections": True, "isImpredicative": False, "isK": False, "isRec": False,
                       "isReflexive": False, "levelParams": [], "name": ind, "numIndices": 0, "numNested": 0,
                       "type": x.pi(b, type_, type_)}]}})
        return I

    def theorem(name, I, before=0, same=False):
        """∀ (A : Type) (a b : I A) (P : I A → Prop), P a → P b, proved by `fun A a b P h => h`, with
        `before` more types in front, which change the id of `I A`. It ends in `P a` if `same`."""
        stmt, proof = x.app(v(1), v(3 if same else 2)), v(0)
        for dom in (x.app(v(0), v(2)), x.pi(b, x.app(I, v(2)), x.sort(0)), x.app(I, v(1)), x.app(I, v(0)),
                    *[type_] * (1 + before)):
            stmt, proof = x.pi(b, dom, stmt), x.lam(b, dom, proof)
        x.thm(x.name(name), stmt, proof)

    empty, other = structure("Empty", False), structure("Other", bad)
    for before in range(8):
        theorem(f"empty{before}", empty, before)
    theorem("same", other, same=True)  # the first use of `Other` takes more ids
    theorem("bad" if bad else "good", other, before=5)
    return x


def same_type_arguments(bad):
    """`r (f x) : R (f x) (f x)` is no proof of `R (f x) (f y)`, though `f x` and `f y` have the same
    type: the values of arguments are told apart, not only their types."""
    x = Export()
    b, v, prop, A = x.name("x"), x.bvar, x.sort(0), x.const(x.name("A"))
    f, R, C, r, use = (x.const(x.name(n)) for n in ("f", "R", "C", "r", "use"))
    x.axiom(x.name("A"), x.sort(x.lnum(1)))
    x.axiom(x.name("f"), x.pi(b, A, A))
    x.axiom(x.name("R"), x.pi(b, A, x.pi(b, A, prop)))
    x.axiom(x.name("C"), prop)
    x.axiom(x.name("r"), x.pi(b, A, x.app(R, v(0), v(0))))
    x.axiom(x.name("use"), x.pi(b, A, x.pi(b, A, x.pi(b, x.app(R, v(1), v(0)), C))))
    left, right = x.app(f, v(1)), x.app(f, v(0 if bad else 1))
    x.thm(x.name("bad" if bad else "good"), x.pi(b, A, x.pi(b, A, C)),
          x.lam(b, A, x.lam(b, A, x.app(use, left, right, x.app(r, left)))))
    return x


def nested_domain(bad):
    """`fun (x : A) (y : B) => x` has not type `A → A → A`: the domain of each of several nested lambdas
    is compared with the expected one, not only the first."""
    x = Export()
    b, A, B = x.name("x"), x.const(x.name("A")), x.const(x.name("B"))
    x.axiom(x.name("A"), x.sort(x.lnum(1)))
    x.axiom(x.name("B"), x.sort(x.lnum(1)))
    x.defn(x.name("f"), x.pi(b, A, x.pi(b, A, A)), x.lam(b, A, x.lam(b, B if bad else A, x.bvar(1))))
    return x


def nested_sort(bad, outer):
    """`A → (B : Type) → A` is in `Type 1`, not in `Type`, and so is `(B : Type) → A → A`: the sort of
    several nested Pis takes in each of their domains."""
    x = Export()
    b, A = x.name("x"), x.const(x.name("A"))
    x.axiom(x.name("A"), x.sort(x.lnum(1)))
    a, B = (x.sort(x.lnum(1)), A) if outer else (A, x.sort(x.lnum(1)))
    x.defn(x.name("T"), x.sort(x.lnum(1 if bad else 2)), x.pi(b, a, x.pi(b, B, A)))
    return x


def missing_level(bad, field):
    """`unsafe def T : Type := S`, where `S.{u}` needs a universe argument, is checked at the end of the
    file, so `g` unfolds it first: to project `x : T`, or to compare two of them if `S` has no field."""
    x = Export(META_438)
    b, v, u, w = x.name("x"), x.bvar, x.name("v"), x.name("u")
    ind, mk, rec, lu, n = x.name("S"), x.name("S", "mk"), x.name("S", "rec"), x.lparam(u), int(field)
    I, args = x.const(ind, lu), [v(0)] if field else []
    bind = lambda binder, body: binder(b, x.sort(lu), body) if field else body
    motive = x.pi(b, I, x.sort(x.lparam(w)))
    minor = bind(x.pi, x.app(v(n), x.app(x.const(mk, lu), *args)))
    shared = {"isUnsafe": False, "numParams": 0}
    x.rows.append({"inductive": {
        "ctors": [{**shared, "cidx": 0, "induct": ind, "levelParams": [u], "name": mk, "numFields": n,
                   "type": bind(x.pi, I)}],
        "recs": [{**shared, "all": [ind], "k": False, "levelParams": [w, u], "name": rec, "numIndices": 0,
                  "numMinors": 1, "numMotives": 1,
                  "rules": [{"ctor": mk, "nfields": n,
                             "rhs": x.lam(b, motive, x.lam(b, minor, bind(x.lam, x.app(v(n), *args))))}],
                  "type": x.pi(b, motive, x.pi(b, minor, x.pi(b, I, x.app(v(2), v(0)))))}],
        "types": [{**shared, "all": [ind], "ctors": [mk], "hasEta": True, "hasLargeElim": True,
                   "hasProjections": True, "isImpredicative": False, "isK": False, "isRec": False,
                   "isReflexive": False, "levelParams": [u], "name": ind, "numIndices": 0, "numNested": 0,
                   "type": x.sort(x.lsucc(lu))}]}})
    x.defn(x.name("T"), x.sort(x.lnum(1)), x.const(ind) if bad else x.const(ind, 0))
    x.rows[-1]["def"]["safety"] = "unsafe"
    T, prop = x.const(x.name("T")), x.sort(0)
    if field:
        struct = {"typeName": ind, "idx": 0, "struct": v(0)}
        stmt, proof = x.pi(b, T, prop), x.lam(b, T, x._expr(("proj", *struct.values()), {"proj": struct}))
    else:
        stmt, proof = x.app(v(1), v(2)), v(0)
        for dom in (x.app(v(0), v(2)), x.pi(b, T, prop), T, T):
            stmt, proof = x.pi(b, dom, stmt), x.lam(b, dom, proof)
    x.rows.append({"opaque": {"all": [], "isUnsafe": True, "levelParams": [], "name": x.name("g"),
                              "type": stmt, "value": proof}})
    return x


def nat_op_stuck(bad, prelude):
    """`c - (n + 1)` is `Nat.pred (c - n)` in one unfolding. With `c` an axiom neither evaluates, and
    for `n = 10^9` unfolding `c - n` all the way does not end. The bad test swaps `pred` for
    `succ`, with `n = 3`: every checker unfolds it all."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Nat", "sub"), ("Nat", "pred"))
    x.axiom(x.name("c"), nat)
    sub = lambda n: x.app(x.const(x.name("Nat", "sub")), x.const(x.name("c")), x.nat(n))
    step = x.const(x.name("Nat", "succ" if bad else "pred"))
    n = 3 if bad else 10**9
    claim("bad" if bad else "good", sub(n + 1), x.app(step, sub(n)))
    return x


def _set_height(x, height):
    """Set the definitional height of the last definition, which decides what to unfold first."""
    next(r["def"] for r in reversed(x.rows) if "def" in r)["hints"] = {"regular": height}


def taken_branch(bad, prelude):
    """`pick true 1 2` and `pick true 1 3` take the same branch, 1; `pick true 0 2` takes another."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Bool",))
    v, bool_ = x.bvar, x.const(x.name("Bool"))
    rec = x.app(x.const(x.name("Bool", "rec"), x.lnum(1)), x.lam(x.name("x"), bool_, nat))
    pick = define("pick", [bool_, nat, nat], nat, x.app(rec, v(0), v(1), v(2)))
    _set_height(x, 1)  # else its calls are only unfolded
    true = x.const(x.name("Bool", "true"))
    claim("bad" if bad else "good", x.app(pick, true, x.nat(0 if bad else 1), x.nat(2)), x.app(pick, true, x.nat(1), x.nat(3)))
    return x


def untaken_branch(bad, prelude):
    """`choose false (fun _ => alias) slow = alias`: the branch with the other side is not taken. It
    holds by unfolding `alias` to `slow`, a loop of 10^9 steps that must not be evaluated. In the
    bad test `slow` is a loop of 3 steps, and `alias` another number."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Bool",))
    v, b, one, bool_ = x.bvar, x.name("x"), x.lnum(1), x.const(x.name("Bool"))
    to_nat = x.pi(b, nat, nat)
    rec = x.app(x.const(x.name("Nat", "rec"), one), fun(1, nat))
    loop = define("loop", [nat], nat, x.app(rec, x.nat(3), fun(2, v(0)), v(0)))
    _set_height(x, 1)
    ident = define("ident", [nat], nat, v(0))
    _set_height(x, 1)
    ident2 = define("ident2", [nat], nat, x.app(ident, v(0)))
    _set_height(x, 2)
    slow = define("slow", [], nat, x.app(loop, x.nat(3 if bad else 10**9)))
    _set_height(x, 2)
    alias = define("alias", [], nat, x.app(ident2, x.nat(4) if bad else slow))
    _set_height(x, 3)
    rec = x.app(x.const(x.name("Bool", "rec"), one), x.lam(b, bool_, nat))
    choose = define("choose", [bool_, to_nat, nat], nat, x.app(rec, v(0), x.app(v(1), x.nat(0)), v(2)))
    _set_height(x, 1)
    claim("bad" if bad else "good", x.app(choose, x.const(x.name("Bool", "false")), fun(1, alias), slow), alias)
    return x


def nat_op_nested_match(bad, prelude):
    """`3 ^ n % a = dividend % b`, where `dividend` is `3 ^ n` and `a` and `b` are ten nested matches
    around `g 5` and `g (ident 5)`, for an axiom `g`. For `n = 6000000` the operands must be
    compared before evaluating the power, whatever is tried on the matches. The bad test has `g 6`
    in place of `g 5`, and `n = 3`."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Bool",), ("Nat", "pow"), ("Nat", "mod"))
    v, bool_, true = x.bvar, x.const(x.name("Bool")), x.const(x.name("Bool", "true"))
    x.axiom(x.name("g"), x.pi(x.name("x"), nat, nat))
    g = x.const(x.name("g"))
    rec = x.app(x.const(x.name("Bool", "rec"), x.lnum(1)), x.lam(x.name("x"), bool_, nat))
    pick = define("pick", [bool_, nat, nat], nat, x.app(rec, v(0), v(1), v(2)))
    _set_height(x, 3)
    ident = define("ident", [nat], nat, v(0))
    _set_height(x, 1)
    a, b = x.app(g, x.nat(6 if bad else 5)), x.app(g, x.app(ident, x.nat(5)))
    for _ in range(10):
        a, b = x.app(pick, true, a, x.nat(1)), x.app(pick, true, b, x.nat(1))
    power = x.app(x.const(x.name("Nat", "pow")), x.nat(3), x.nat(3 if bad else 6000000))
    mod = x.const(x.name("Nat", "mod"))
    dividend = define("dividend", [], nat, power)
    _set_height(x, 1)
    right = define("right", [], nat, x.app(mod, dividend, b))
    _set_height(x, 2)
    claim("bad" if bad else "good", x.app(mod, power, a), right)
    return x


def _pairs(x, nat):
    """The type `(Nat → Nat) × Nat`, and helpers for its pairs and for `s.1 arg`."""
    prod = x.name("Prod")
    fn = x.pi(x.name("x"), nat, nat)

    def pair(f, n):
        return x.app(x.const(x.name("Prod", "mk"), 0, 0), fn, nat, f, n)

    def first(struct, arg):
        proj = x._expr(("proj", prod, struct), {"proj": {"typeName": prod, "idx": 0, "struct": struct}})
        return x.app(proj, arg)

    return x.app(x.const(prod, 0, 0), fn, nat), pair, first


def applied_projection(bad, prelude):
    """`p.1 0 = r.1 0` for an axiom `p : (Nat → Nat) × Nat`, where `r` is a definition equal to `p`
    in the good test, and to another axiom `q` in the bad one."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Prod",))
    pairs, _, first = _pairs(x, nat)
    for axiom in ("p", "q"):
        x.axiom(x.name(axiom), pairs)
    r = define("r", [], pairs, x.const(x.name("q" if bad else "p")))
    claim("bad" if bad else "good", first(x.const(x.name("p")), x.nat(0)), first(r, x.nat(0)))
    return x


def applied_projection_retry(bad, prelude):
    """`s.1 (pick true (pick' true slow 1) 5) = s.1 (pick true slow 6)`, where `s` is `(g, 0)` for an
    axiom `g`. Comparing the arguments of the projections as they are fails. That must not prevent
    comparing the branches taken later: reducing `slow` evaluates `3 ^ 16000000`. In the
    bad test the exponent is 3 and the other side takes 6."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Bool",), ("Prod",), ("Nat", "pow"), ("Nat", "mod"))
    pairs, pair, first = _pairs(x, nat)
    v, bool_, one = x.bvar, x.const(x.name("Bool")), x.lnum(1)
    true, false = x.const(x.name("Bool", "true")), x.const(x.name("Bool", "false"))
    x.axiom(x.name("g"), x.pi(x.name("x"), nat, nat))
    rec = x.app(x.const(x.name("Bool", "rec"), one), x.lam(x.name("x"), bool_, nat))
    picks = []
    for name in ("pick", "pick'"):
        picks.append(define(name, [bool_, nat, nat], nat, x.app(rec, v(0), v(1), v(2))))
        _set_height(x, 1)
    rec = x.app(x.const(x.name("Nat", "rec"), one), fun(1, nat))
    power = x.app(x.const(x.name("Nat", "pow")), x.nat(3), x.nat(3 if bad else 16000000))
    major = x.app(x.const(x.name("Nat", "mod")), power, x.nat(1000007))
    slow = define("slow", [], nat, x.app(rec, x.nat(3), fun(2, x.nat(4)), major))
    _set_height(x, 1)
    s = define("s", [], pairs, pair(x.const(x.name("g")), x.nat(0)))
    _set_height(x, 1)
    left = x.app(picks[0], true, x.app(picks[1], true, slow, x.nat(1)), x.nat(5))
    right = x.app(picks[0], false if bad else true, slow, x.nat(6))
    claim("bad" if bad else "good", first(s, left), first(s, right))
    return x


def applied_projection_nat_ops(bad, prelude):
    """A proof with 10 claims `i + (100 - i) = c` and 40 claims `s.1 (i + 1) = s.1 c`, where `c` is
    100 behind 200 definitions and `s.1` ignores its argument. Its statement is
    `3 ^ n % 1000007 = right`, which must be settled without evaluating the power for `n = 6000000`.
    In the bad test `n` is 3 and `right` has another modulus."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Prod",), ("Nat", "add"), ("Nat", "pow"), ("Nat", "mod"))
    pairs, pair, first = _pairs(x, nat)
    add, power, mod = (x.const(x.name("Nat", op)) for op in ("add", "pow", "mod"))
    eq, refl = x.app(x.const(x.name("Eq"), x.lnum(1)), nat), x.app(x.const(x.name("Eq", "refl"), x.lnum(1)), nat)
    c = x.nat(100)
    for i in range(200):
        c = define(f"c{i}", [], nat, c)
        _set_height(x, i + 1)
    claims = [(x.app(add, x.nat(i), x.nat(100 - i)), c) for i in range(10)]
    for i in range(40):
        s = define(f"s{i}", [], pairs, pair(fun(1, x.nat(9)), x.nat(i)))
        _set_height(x, 1)
        claims.append((first(s, x.app(add, x.nat(i), x.nat(1))), first(s, c)))
    left = x.app(power, x.nat(3), x.nat(3 if bad else 6000000))
    dividend = define("dividend", [], nat, left)
    _set_height(x, 1)
    right = define("right", [], nat, x.app(mod, dividend, x.nat(5 if bad else 1000007)))
    _set_height(x, 2)
    left = x.app(mod, left, x.nat(1000007))
    proof = x.app(refl, right)
    for lhs, rhs in reversed(claims):
        let = {"name": x.name("h"), "type": x.app(eq, lhs, rhs), "value": x.app(refl, rhs), "body": proof, "nondep": False}
        proof = x._expr(("letE", *let.values()), {"letE": let})
    x.thm(x.name("bad" if bad else "good"), x.app(eq, left, right), proof)
    return x


def one_field(bad, prelude):
    """`(make 1 2).1 = 1`, where `make x y := let z := x; (z, y)`. The bad test has 2 there."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Prod",))
    prod, v = x.name("Prod"), x.bvar
    pairs, mk = x.app(x.const(prod, 0, 0), nat, nat), x.app(x.const(x.name("Prod", "mk"), 0, 0), nat, nat)
    make = define("make", [nat, nat], pairs, x.let(x.name("z"), nat, v(1), x.app(mk, v(0), v(1))))
    left = x._proj(prod, 0, x.app(make, x.nat(1), x.nat(2)))
    claim("bad" if bad else "good", left, x.nat(2 if bad else 1))
    return x


def one_field_levels(prelude):
    """`a : (make.{1} 0).1`, where `make.{u} n := (Sort u, n)` and `a : Sort u`, in a declaration with a
    parameter `u` of its own."""
    x, nat, _, _, _ = _cases_env(prelude, ("Prod",))
    prod, u = x.name("Prod"), x.name("u")
    sort, above = x.sort(x.lparam(u)), x.lsucc(x.lparam(u))
    args = x.sort(above), nat
    x.defn(x.name("make"), x.pi(x.name("n"), nat, x.app(x.const(prod, above, 0), *args)),
           x.lam(x.name("n"), nat, x.app(x.const(x.name("Prod", "mk"), above, 0), *args, sort, x.bvar(0))), (u,))
    x.axiom(x.name("a"), sort, (u,))
    made = x._proj(prod, 0, x.app(x.const(x.name("make"), x.lnum(1)), x.nat(0)))
    x.defn(x.name("bad"), made, x.const(x.name("a"), x.lparam(u)), (u,))
    return x


def one_field_function(bad, prelude):
    """`first (fun x => x, 2) (fun _ => 3, 4) 1 = 1`, where `first p q := p.1`. The bad test has 3."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Prod",))
    pairs, pair, _ = _pairs(x, nat)
    first = define("first", [pairs, pairs], x.pi(x.name("x"), nat, nat), x._proj(x.name("Prod"), 0, x.bvar(1)))
    left = x.app(first, pair(fun(1, x.bvar(0)), x.nat(2)), pair(fun(1, x.nat(3)), x.nat(4)), x.nat(1))
    claim("bad" if bad else "good", left, x.nat(3 if bad else 1))
    return x


def _axioms(n_types="ABC"):
    """An export with types A, B, ... and an element a, b, ... of each."""
    x = Export()
    for t in n_types:
        x.axiom(x.name(t), x.sort(x.lnum(1)))
    for t in n_types:
        x.axiom(x.name(t.lower()), x.const(x.name(t)))
    return x


def pi_domains(bad):
    """Two Pi types are equal only if their domains are: `f : A → C` is not a `B → C`."""
    x = _axioms()
    A, B, C = (x.const(x.name(t)) for t in "ABC")
    x.axiom(x.name("f"), x.pi(x.name("x"), A, C))
    x.defn(x.name("bad" if bad else "good"), x.pi(x.name("x"), B if bad else A, C), x.const(x.name("f")))
    return x


def sort_level_params(bad):
    """A sort may only mention the declaration's own universe parameters."""
    x = Export()
    u = x.name("u")
    x.axiom(x.name("bad" if bad else "good"), x.sort(x.lparam(u)), () if bad else (u,))
    return x


def const_level_params(bad):
    """The same for the universe arguments of a constant."""
    x = Export()
    u, K = x.name("u"), x.name("K")
    x.axiom(K, x.sort(x.lnum(1)), (u,))
    x.axiom(x.name("bad" if bad else "good"), x.const(K, x.lparam(u)), () if bad else (u,))
    return x


def applied_lambda_body(bad):
    """The body of an applied lambda is checked: `(fun _ : A => f b) a`, where `f : A → C`."""
    x = _axioms()
    A, C = x.const(x.name("A")), x.const(x.name("C"))
    a, f = x.const(x.name("a")), x.name("f")
    x.axiom(f, x.pi(x.name("x"), A, C))
    body = x.app(x.const(f), x.const(x.name("b")) if bad else a)
    x.defn(x.name("bad" if bad else "good"), C, x.app(x.lam(x.name("x"), A, body), a))
    return x


def let_value(bad):
    """The value of a `let` must have its type: `let y : A := b; c`, where `b : B`."""
    x = _axioms()
    y, A, v = x.name("y"), x.const(x.name("A")), x.const(x.name("b" if bad else "a"))
    let = x.let(y, A, v, x.const(x.name("c")))
    x.defn(x.name("bad" if bad else "good"), x.const(x.name("C")), let)
    return x


def nat_succ_args(bad, prelude):
    """`Nat.succ n = Nat.succ m` does not hold by `rfl`."""
    x = Export()
    x.import_closure(prelude, [("Nat",), ("Eq",)])
    nat, one = x.const(x.name("Nat")), x.lnum(1)
    n, m, succ = x.name("n"), x.name("m"), x.const(x.name("Nat", "succ"))
    lhs, rhs = x.app(succ, x.bvar(1)), x.app(succ, x.bvar(0 if bad else 1))
    eq = x.app(x.const(x.name("Eq"), one), nat, lhs, rhs)
    refl = x.app(x.const(x.name("Eq", "refl"), one), nat, lhs)
    x.thm(x.name("bad" if bad else "good"), x.pi(n, nat, x.pi(m, nat, eq)), x.lam(n, nat, x.lam(m, nat, refl)))
    return x


def proj_other_structure(bad, prelude):
    """A projection of PProd does not apply to a Prod, though both have the same fields."""
    x = _axioms("AB")
    x.import_closure(prelude, [("Prod",), ("PProd",)])
    A, B, p = x.const(x.name("A")), x.const(x.name("B")), x.name("p")
    x.axiom(p, x.app(x.const(x.name("Prod"), 0, 0), A, B))
    s = x.name("PProd" if bad else "Prod")
    first = x._expr(("proj", s, 0, p), {"proj": {"typeName": s, "idx": 0, "struct": x.const(p)}})
    x.defn(x.name("bad" if bad else "good"), A, first)
    return x


def session_nat_results(bad, prelude):
    """A computed literal is forgotten with its declaration: `2 + 3 = 1 + 4` before `3 + 3 = 1 + 4`.
    The export has no literal 5 or 6."""
    x, nat, define, claim, fun = _cases_env(prelude, ("Nat", "add"))
    add = lambda n, m: x.app(x.const(x.name("Nat", "add")), x.nat(n), x.nat(m))
    claim("first", add(2, 3), add(1, 4))
    claim("bad" if bad else "good", add(3 if bad else 2, 3), add(1, 4))
    return x


def session_level_params(bad):
    """A type checked in a declaration with the parameter `u` is checked again in one that has `v`
    instead. Part of it, `P.{u} x`, also has a loose variable."""
    x = Export()
    u, b, P = x.name("u"), x.name("x"), x.name("P")
    x.axiom(P, x.pi(b, x.sort(0), x.sort(x.lparam(u))), (u,))
    type_ = x.pi(b, x.sort(0), x.app(x.const(P, x.lparam(u)), x.bvar(0)))
    x.axiom(x.name("first"), type_, (u,))
    x.axiom(x.name("bad" if bad else "good"), type_, (x.name("v") if bad else u,))
    return x


def session_unsafe(bad):
    """A type checked for an unsafe declaration is checked again for a safe one: it may use an
    unsafe constant."""
    x = Export()
    A, lps = x.name("A"), (x.name("u"),)
    type_ = x.const(A, x.lparam(*lps))
    for name, t, unsafe in ((A, x.sort(x.lnum(1)), bad), (x.name("first"), type_, True)):
        x.axiom(name, t, lps)
        x.rows[-1]["axiom"]["isUnsafe"] = unsafe
    x.axiom(x.name("bad" if bad else "good"), type_, lps)
    return x


def session_partial(bad):
    """As `session_unsafe`, for partial definitions and without universe parameters."""
    x = Export()
    A, b = x.name("A"), x.name("x")
    a = x.const(A)
    type_, id_ = x.pi(b, a, a), x.lam(b, a, x.bvar(0))
    for name, t, value, safety in (
        (A, x.sort(x.lnum(1)), x.sort(0), "partial" if bad else "safe"),
        (x.name("first"), type_, id_, "partial"),
        (x.name("bad" if bad else "good"), type_, id_, "safe"),
    ):
        x.defn(name, t, value)
        x.rows[-1]["def"]["safety"] = safety
    return x


def loose_value(bad, safety):
    """`f : Type := #0` is only checked at the end of the file, since it is not safe, so `g : f := a`
    unfolds it first. The value of `f` is a type in the good version."""
    x = Export()
    n, type_ = x.name, x.sort(x.lnum(1))
    lps = (n("u"),) if safety == "partial" else ()
    x.axiom(n("A"), type_)
    A = x.const(n("A"))
    x.axiom(n("a"), A)
    x.defn(n("f"), type_, x.bvar(0) if bad else A, lps)
    x.rows[-1]["def"]["safety"] = safety
    f = x.const(n("f"), *(x.lnum(0) for _ in lps))
    x.rows.append({"opaque": {"all": [], "isUnsafe": True, "levelParams": [], "name": n("g"), "type": f,
                              "value": x.const(n("a"))}})
    return x


def read_variable(bad, unread, inner):
    """`Q x y…` is `P x`, with `unread` variables between them, so `Q b a…` is not `P a`, though
    `Q a a…` is, which is checked first. In `Q`, `x` is under `inner` more binders."""
    x = Export()
    n, type_ = x.name, x.sort(x.lnum(1))
    x.axiom(n("A"), type_)
    A = x.const(n("A"))
    x.axiom(n("a"), A)
    x.axiom(n("b"), A)
    x.axiom(n("P"), x.pi(n("x"), A, x.sort(0)))
    a, b, P = (x.const(n(c)) for c in "abP")
    x.axiom(n("pa"), x.app(P, a))
    body = x.bvar(unread + inner)
    for _ in range(inner):
        body = x.lam(n("z"), A, body)
    body, t = x.app(P, x.app(body, *[a] * inner)), x.sort(0)
    for _ in range(unread + 1):
        body, t = x.lam(n("x"), A, body), x.pi(n("x"), A, t)
    x.defn(n("Q"), t, body)
    Q = x.const(n("Q"))
    x.thm(n("first"), x.app(Q, a, *[a] * unread), x.const(n("pa")))
    args = [b] + [a] * unread if bad else [a] + [b] * unread
    x.thm(n("bad" if bad else "good"), x.app(Q, *args), x.const(n("pa")))
    return x


def far_variable(bad, inner):
    """`Q x` is `P (H fun z… => let y : A := x; y)`, with `H : (A → … → A) → A` and `inner` binders.
    `Q b` is not `Q a`. Nothing applies the function, so if both forget `x` they are the same value, and no
    missing variable is noticed."""
    x = Export()
    n, z = x.name, x.name("z")
    x.axiom(n("A"), x.sort(x.lnum(1)))
    A = x.const(n("A"))
    x.axiom(n("a"), A)
    x.axiom(n("b"), A)
    x.axiom(n("P"), x.pi(z, A, x.sort(0)))
    fun, body = A, x.let(z, A, x.bvar(inner), x.bvar(0))
    for _ in range(inner):
        fun, body = x.pi(z, A, fun), x.lam(z, A, body)
    x.axiom(n("H"), x.pi(z, fun, A))
    x.defn(n("Q"), x.pi(z, A, x.sort(0)), x.lam(z, A, x.app(x.const(n("P")), x.app(x.const(n("H")), body))))
    Q, a, b = (x.const(n(c)) for c in "Qab")
    x.axiom(n("qa"), x.app(Q, a))
    x.thm(n("bad" if bad else "good"), x.app(Q, b if bad else a), x.const(n("qa")))
    return x


def closure_variables(bad, left, right):
    """`∀ …, P (H fun z => l) → P (H fun z => r)` by the identity, with `H : (A → A) → A`. `l` is
    bound variable `left`; `r` is `right` in the bad test. 0 is `z`, which comparing the lambdas
    creates."""
    x = Export()
    n, z = x.name, x.name("z")
    x.axiom(n("A"), x.sort(x.lnum(1)))
    A = x.const(n("A"))
    x.axiom(n("P"), x.pi(z, A, x.sort(0)))
    x.axiom(n("H"), x.pi(z, x.pi(z, A, A), A))
    prop = lambda i: x.app(x.const(n("P")), x.app(x.const(n("H")), x.lam(z, A, x.bvar(i))))
    shifted = lambda i: i + 1 if i else 0  # under the hypothesis
    r = right if bad else left
    stmt, proof = x.pi(z, prop(left), prop(shifted(r))), x.lam(z, prop(left), x.bvar(0))
    for _ in range(max(left, right)):
        stmt, proof = x.pi(z, A, stmt), x.lam(z, A, proof)
    x.thm(n("bad" if bad else "good"), stmt, proof)
    return x


def unread_in_other_closure(bad):
    """`F A A` with `F : ∀ T U : Type, H (U → U) (T → T)` is not an `H (Prop → Prop) (A → A)`. For the
    fast engine, `U` is `Prop` in `T → T`, which does not read it."""
    x = Export()
    n, type_ = x.name, x.sort(x.lnum(1))
    x.axiom(n("A"), type_)
    x.axiom(n("H"), x.pi(n("x"), type_, x.pi(n("x"), type_, type_)))
    A, H, prop = x.const(n("A")), x.const(n("H")), x.sort(0)
    same = lambda i: x.pi(n("x"), x.bvar(i), x.bvar(i + 1))
    x.axiom(n("F"), x.pi(n("T"), type_, x.pi(n("U"), type_, x.app(H, same(0), same(1)))))
    fun, t = x.pi(n("x"), A, A), prop if bad else A
    x.defn(n("bad" if bad else "good"), x.app(H, x.pi(n("x"), t, t), fun), x.app(x.const(n("F")), A, A))
    return x


def variables_in_lambda():
    """`(fun x y : A => h y (m x)) a a`, where `m : ∀ x, P x` and `h : ∀ x, P x → A`: `x` is not `y`."""
    x = Export()
    b, v, type_ = x.name("x"), x.bvar, x.sort(x.lnum(1))
    A, P, a, m, h = (x.const(x.name(c)) for c in "APamh")
    for name, t in (("A", type_), ("a", A), ("P", x.pi(b, A, type_)), ("m", x.pi(b, A, x.app(P, v(0)))),
                    ("h", x.pi(b, A, x.pi(b, x.app(P, v(0)), A)))):
        x.axiom(x.name(name), t)
    x.defn(x.name("bad"), A, x.app(x.lam(b, A, x.lam(b, A, x.app(h, v(0), x.app(m, v(1))))), a, a))
    return x


def variables_in_eta():
    """`f : A → A → A` is not `fun x y => f y x`."""
    x = Export()
    b, v, type_ = x.name("x"), x.bvar, x.sort(x.lnum(1))
    A, Q, q, f = (x.const(x.name(c)) for c in "AQqf")
    fun = x.pi(b, A, x.pi(b, A, A))
    for name, t in (("A", type_), ("Q", x.pi(b, fun, type_)), ("q", x.pi(b, fun, x.app(Q, v(0)))), ("f", fun)):
        x.axiom(x.name(name), t)
    x.defn(x.name("bad"), x.app(Q, x.lam(b, A, x.lam(b, A, x.app(f, v(0), v(1))))), x.app(q, f))
    return x


def variable_among_others(read):
    """`r ((fun x => t) a) : E ((fun x => t) a) ((fun x => t) b)`, where `r : ∀ x, E x x`, and `t` reads
    `x` and the variables `read` among `c₀ … c₈`, bound before `a` and `b`."""
    x = Export()
    b, v, type_ = x.name("x"), x.bvar, x.sort(x.lnum(1))
    A, E, r, g = (x.const(x.name(c)) for c in "AErg")
    for name, t in (("A", type_), ("E", x.pi(b, A, x.pi(b, A, type_))), ("r", x.pi(b, A, x.app(E, v(0), v(0)))),
                    ("g", x.pi(b, A, x.pi(b, A, A)))):
        x.axiom(x.name(name), t)
    t = v(0)
    for c in read:
        t = x.app(g, t, v(11 - c))
    first, second = (x.app(x.lam(b, A, t), v(i)) for i in (1, 0))
    type_, value = x.app(E, first, second), x.app(r, first)
    for _ in range(11):
        type_, value = x.pi(b, A, type_), x.lam(b, A, value)
    x.defn(x.name("bad"), type_, value)
    return x


def variables_of_copies():
    """`∀ a b : A, Q (fun _ => a) → Q (fun _ => b)` is false. Both functions are copies of an earlier
    one, which reads the variable next to its own."""
    x = Export()
    b, v, type_ = x.name("x"), x.bvar, x.sort(x.lnum(1))
    A, Q = x.const(x.name("A")), x.const(x.name("Q"))
    x.axiom(x.name("A"), type_)
    x.axiom(x.name("Q"), x.pi(b, x.pi(b, A, A), type_))
    x.lam(b, A, v(1))
    q = x.app(Q, x.lam(b, A, v(2)))
    x.defn(x.name("bad"), x.pi(b, A, x.pi(b, A, x.pi(b, q, q))), x.lam(b, A, x.lam(b, A, x.lam(b, q, v(0)))))
    return x


def dependent_argument(bad):
    """The type of an argument may depend on an earlier one: `g a (f b)`, where `f : ∀ x, P x` and
    `g : ∀ x, P x → C`."""
    x = Export()
    n, v, type_ = x.name, x.bvar(0), x.sort(x.lnum(1))
    A, C, P = (x.const(n(c)) for c in "ACP")
    for name, t in (("A", type_), ("C", type_), ("P", x.pi(n("x"), A, type_)), ("a", A), ("b", A),
                    ("f", x.pi(n("x"), A, x.app(P, v))),
                    ("g", x.pi(n("x"), A, x.pi(n("h"), x.app(P, v), C)))):
        x.axiom(n(name), t)
    a, y = x.const(n("a")), x.const(n("b" if bad else "a"))
    x.defn(n("bad" if bad else "good"), C, x.app(x.const(n("g")), a, x.app(x.const(n("f")), y)))
    return x


def _domain_with_type_error(bad, use):
    """An export with `use(x, T, A, a)`, where `T` is `(fun _ : A => A) b`: it evaluates to the type
    A but is ill typed, since `b : B`. The good test applies it to `a : A`."""
    x = _axioms("AB")
    A, a, b = (x.const(x.name(n)) for n in "Aab")
    T = x.app(x.lam(x.name("x"), A, A), b if bad else a)
    x.defn(x.name("bad" if bad else "good"), *use(x, T, A, a))
    return x


def lambda_domain(bad):
    """The domain of an applied lambda is checked: `(fun x : T => x) a`."""
    return _domain_with_type_error(
        bad, lambda x, T, A, a: (A, x.app(x.lam(x.name("x"), T, x.bvar(0)), a)))


def lambda_domain_expected(bad):
    """The same for a lambda with a known type: `fun x : T => x` as an `A → A`."""
    return _domain_with_type_error(
        bad, lambda x, T, A, a: (x.pi(x.name("x"), A, A), x.lam(x.name("x"), T, x.bvar(0))))


def let_domain(bad):
    """The same for the type of a `let`: `let x : T := a; x`."""
    def use(x, T, A, a):
        body = {"name": x.name("x"), "type": T, "value": a, "body": x.bvar(0), "nondep": False}
        return A, x._expr(("letE", *body.values()), {"letE": body})
    return _domain_with_type_error(bad, use)


def pi_domain(bad):
    """The same for a Pi: `∀ x : T, A`."""
    return _domain_with_type_error(
        bad, lambda x, T, A, a: (x.sort(x.lnum(1)), x.pi(x.name("x"), T, A)))


def proj_no_projections(bad):
    """With the rules of Lean 4.38, `I | mk (a : A)` has projections if `I : Type`, not if
    `I : Prop`."""
    x = Export(META_438)
    b, u, v = x.name("x"), x.name("u"), x.bvar
    x.axiom(x.name("A"), x.sort(x.lnum(1)))
    A, I, mk = x.const(x.name("A")), x.const(x.name("I")), x.const(x.name("I", "mk"))
    shared = {"isUnsafe": False, "numParams": 0}
    motive = x.pi(b, I, x.sort(0 if bad else x.lparam(u)))
    minor = x.pi(b, A, x.app(v(1), x.app(mk, v(0))))
    rule = x.lam(b, motive, x.lam(b, minor, x.lam(b, A, x.app(v(1), v(0)))))
    x.rows.append({"inductive": {
        "ctors": [{**shared, "cidx": 0, "induct": x.name("I"), "levelParams": [], "name": x.name("I", "mk"),
                   "numFields": 1, "type": x.pi(b, A, I)}],
        "recs": [{**shared, "all": [x.name("I")], "k": False, "levelParams": [] if bad else [u],
                  "name": x.name("I", "rec"), "numIndices": 0, "numMinors": 1, "numMotives": 1,
                  "rules": [] if bad else [{"ctor": x.name("I", "mk"), "nfields": 1, "rhs": rule}],
                  "type": x.pi(b, motive, x.pi(b, minor, x.pi(b, I, x.app(v(2), v(0)))))}],
        "types": [{**shared, "all": [x.name("I")], "ctors": [x.name("I", "mk")], "hasEta": not bad,
                   "hasLargeElim": not bad, "hasProjections": not bad, "isImpredicative": bad, "isK": False,
                   "isRec": False, "isReflexive": False, "levelParams": [], "name": x.name("I"), "numIndices": 0,
                   "numNested": 0, "type": x.sort(0 if bad else x.lnum(1))}]}})
    x.axiom(x.name("i"), I)
    struct = {"typeName": x.name("I"), "idx": 0, "struct": x.const(x.name("i"))}
    x.defn(x.name("bad" if bad else "good"), A, x._expr(("proj", *struct.values()), {"proj": struct}))
    return x


# -- malformed records -------------------------------------------------------------------
# Each bad test has one malformed record. The good test has well-formed records of the same kinds.
# A record with a member the fast decoder (`fast_record`) does not know, here "z", takes the
# general one; leanchecker's parser rejects those, so they are in another file.

def _name_record(value, extra=b"", index=2):
    return b'{"in":%d,%b"str":{"pre":0,"str":"%b"}}' % (index, extra, value)


def _parent_record(pre, extra=b"", index=2):
    return b'{"in":%d,%b"str":{"pre":%b,"str":"y"}}' % (index, extra, pre)


GOOD_RECORDS = [  # after name 1, level 1 and expression 0
    _name_record(rb"\n", index=2), _name_record(rb"\u00e9", index=3), _name_record(rb"\ud83d\ude00", index=4),
    _name_record(b"\xc3\xa9", index=5), _name_record(b"\xe0\xa0\x80", index=6), _parent_record(b"1", index=7),
    b'{"ie":1,"bvar":0}', b'{"ie":2,"bvar":1048574}', b'{"il":2,"succ":1}',
]
GOOD_GENERAL_RECORDS = [
    _parent_record(b"0", b'"z":0,', index=2), b'{"il":2,"z":0,"max":[0,1]}',
    b'{"ie":1, "bvar":1048574}',
]
BAD_RECORDS = {
    "json-escape": _name_record(rb"\q"),
    "json-control-character": _name_record(b"\t"),
    "json-hex-digit": _name_record(rb"\u00g9"),
    "json-low-surrogate-first": _name_record(rb"\udc00\udc00"),
    "json-high-surrogate-alone": _name_record(rb"\ud83d\u0041"),
    "json-utf8-lead": _name_record(b"\xc0\xa9"),
    "json-utf8-continuation": _name_record(b"\xc3x"),
    "json-escape-at-end": b'{"in":2,"str":{"pre":0,"str":"\\',
    "json-utf8-at-end": b'{"in":2,"str":{"pre":0,"str":"\xc3',
    "json-utf8-overlong": _name_record(b"\xe0\x80\x80"),
    "integer-uint64": _parent_record(b"18446744073709551616"),
    "integer-uint64-general": _parent_record(b"18446744073709551616", b'"z":0,'),
    "integer-int64": _parent_record(b'9223372036854775808,"pre":0'),
    "integer-int64-general": _parent_record(b"9223372036854775808", b'"z":0,'),
    "integer-negative": _parent_record(b"-1"),
    "integer-negative-general": _parent_record(b"-1", b'"z":0,'),
    "bvar-range": b'{"ie":1,"bvar":1048575}',
    "bvar-range-general": b'{"ie":1, "bvar":1048575}',
    "duplicate-index": b'{"in":1,"str":{"pre":0,"str":"y"}}',
    "undefined-index": _parent_record(b"7"),
    "two-indices-ie": b'{"in":2,"ie":1,"bvar":0}',
    "two-indices-in": b'{"ie":1,"in":2,"str":{"pre":0,"str":"y"}}',
    "two-indices-il": b'{"ie":1,"il":2,"succ":1}',
    "two-indices-general": _name_record(b"y", b'"z":0,"ie":1,'),
    "repeated-member": _parent_record(b'0,"pre":0'),
    "repeated-member-general": _parent_record(b'0,"pre":0', b'"z":0,'),
    # The last body is the one that a reader without the check takes
    "two-bodies": b'{"thm":{"all":[0],"levelParams":[],"name":0,"type":0,"value":0},'
                  b'"axiom":{"isUnsafe":false,"levelParams":[],"name":0,"type":0}}',
    "level-operands": b'{"il":2,"z":0,"max":[0,1,0]}',
    "metadata-twice": json.dumps(META).encode(),
}


def records(*rows):
    x = Export()
    x.name("x")
    x.lnum(1)
    x.sort(0)
    x.rows += rows
    x.axiom(x.name("x"), x.sort(0))
    return x


def quot_kind(bad, prelude):
    """A quotient declaration has one of four kinds."""
    x = Export()
    x.import_closure(prelude, [("Quot",)])
    if bad:
        for r in x.rows:
            if "quot" in r and r["quot"]["kind"] == "type":
                r["quot"]["kind"] = "other"
    return x


def inductive_flag(bad, prelude, flag, value, meta=META):
    """The export of Bool with one flag of the type changed, or left out if `value` is None."""
    x = Export(meta)

    def patch(rec):
        for t in rec.get("inductive", {"types": []})["types"]:
            t.update(hasEta=False, hasLargeElim=True, hasProjections=False, isImpredicative=False, isK=False)
            if bad:
                t[flag] = value
                if value is None:
                    del t[flag]

    x.import_closure(prelude, [("Bool",)], patch)
    return x


def structure(x, name, fields, sort, levels=(), large=True, **flags):
    """Declare `inductive name.{levels} : Sort sort` with a constructor `mk` with the given fields
    (`levels` must not have a `u`: Lean names the recursor's own level so). `flags` replace those
    of the type.
    With `large`, its recursor eliminates into every universe, otherwise into Prop."""
    b, v, n = x.name("x"), x.bvar, len(fields)
    ind, mk, rec, w = x.name(name), x.name(name, "mk"), x.name(name, "rec"), x.name("u")
    us = [x.lparam(u) for u in levels]
    I = x.const(ind, *us)

    def over_fields(binder, body):
        for dom in reversed(fields):
            body = binder(b, dom, body)
        return body

    vars_ = [v(k) for k in reversed(range(n))]
    motive = x.pi(b, I, x.sort(x.lparam(w) if large else 0))
    minor = over_fields(x.pi, x.app(v(n), x.app(x.const(mk, *us), *vars_)))
    rule = x.lam(b, motive, x.lam(b, minor, over_fields(x.lam, x.app(v(n), *vars_))))
    shared = {"isUnsafe": False, "numParams": 0}
    new = x.rows[0] is META_438
    eta = large and new
    x.rows.append({"inductive": {
        "ctors": [{**shared, "cidx": 0, "induct": ind, "levelParams": [*levels], "name": mk, "numFields": n,
                   "type": over_fields(x.pi, I)}],
        "recs": [{**shared, "all": [ind], "k": flags.get("isK", False), "levelParams": [w, *levels] if large else [*levels],
                  "name": rec, "numIndices": 0, "numMinors": 1, "numMotives": 1,
                  # since Lean 4.38, only recursors into every universe have rules
                  "rules": [{"ctor": mk, "nfields": n, "rhs": rule}] if large or not new else [],
                  "type": x.pi(b, motive, x.pi(b, minor, x.pi(b, I, x.app(v(2), v(0)))))}],
        "types": [{**shared, "all": [ind], "ctors": [mk], "hasEta": eta, "hasLargeElim": large,
                   "hasProjections": eta, "isImpredicative": False, "isK": False, "isRec": False,
                   "isReflexive": False, "levelParams": [*levels], "name": ind, "numIndices": 0, "numNested": 0,
                   "type": x.sort(sort), **flags}]}})
    return I, x.const(mk, *us)


def uniform_occurrence(bad, prelude, part):
    """Inside `Option.{u} α`, the type occurs only with its own level and parameter. The bad tests
    replace the field `α` of `some`."""
    x = Export(META_438)
    b, u = x.name("x"), x.name("u")
    lu = x.lparam(u)
    type_u, option = x.sort(x.lsucc(lu)), x.const(x.name("Option"), lu)
    B, P = x.name("B"), x.name("P")
    for name, type_ in ((B, type_u), (P, x.pi(b, x.pi(b, type_u, type_u), type_u))):
        x.axiom(name, type_)
        x.rows[-1]["axiom"]["levelParams"] = [u]
    field = {"missing": x.app(x.const(P, lu), option), "parameter": x.app(option, x.const(B, lu)),
             "level": x.app(x.const(x.name("Option"), x.lsucc(lu)), x.bvar(0))}[part]

    def patch(rec):
        for t in rec["inductive"]["types"]:
            t.update(hasEta=False, hasLargeElim=True, hasProjections=False, isImpredicative=False, isK=False)
        if bad:
            rec["inductive"]["ctors"][1]["type"] = x.pi(b, type_u, x.pi(b, field, x.app(option, x.bvar(1))))

    x.import_closure(prelude, [("Option",)], patch)
    return x


def structure_flags(bad, good, wrong, sort=1):
    """The flags Lean 4.38 exports for an inductive type are checked. `S : Sort sort` has one field,
    `A : Sort sort`, and is declared with the flags `good` or `wrong`."""
    x = Export(META_438)
    x.axiom(x.name("A"), x.sort(x.lnum(sort)))
    flags = wrong if bad else good
    structure(x, "S", [x.const(x.name("A"))], x.lnum(sort), large=flags.get("hasLargeElim", True), **flags)
    return x


def impredicative_large(bad):
    """A type in Prop declared impredicative cannot eliminate into every universe, even without fields."""
    x = Export(META_438)
    structure(x, "S", [], 0, isK=True, hasEta=False, hasProjections=False, isImpredicative=bad)
    return x


def stuck_type(relevant):
    """An export with `T : W → Sort`, for a structure `W : Prop` with a proof `a : A`, that unfolds to a type
    `R` on `W.mk a` but is stuck on the axiom `h : W`. By proof irrelevance `T h` and `T (W.mk a)` are equal,
    and so are `T (W.mk a)` and `R`, but not `T h` and `R`: the checker, like Lean up to 4.36, does not find that. So
    two terms of different types get compared. `R` is a proposition `Q` with a proof `q`, or with `relevant`
    a structure `U` without fields. Returns the export, `R`, its element, `T (W.mk a)` and `T h`."""
    x = Export()
    b, prop, one = x.name("x"), x.sort(0), x.lnum(1)
    names = {n: x.name(n) for n in ("A", "a", "h", "Q", "q", "T")}

    def axiom(n, type_):
        x.axiom(names[n], type_)
        return x.const(names[n])

    A = axiom("A", prop)
    a = axiom("a", A)
    W, mk = structure(x, "W", [A], 0)
    h = axiom("h", W)
    if relevant:
        R, r = structure(x, "U", [], one)
    else:
        R = axiom("Q", prop)
        r = axiom("q", R)
    sort = x.sort(one if relevant else 0)
    rec = x.const(x.name("W", "rec"), x.lnum(2 if relevant else 1))
    x.defn(names["T"], x.pi(b, W, sort), x.lam(b, W, x.app(rec, x.lam(b, W, sort), x.lam(b, A, R), x.bvar(0))))
    x.rows[-1]["def"]["hints"] = {"regular": 1}
    T = x.const(names["T"])
    return x, R, r, x.app(T, x.app(mk, a)), x.app(T, h)


def compared_types(bad, relevant):
    """Terms of different types are not equal by proof irrelevance, by structure eta or because their type has one
    element. The bad test proves `c s` with a proof of `c r`, where `s : T h` and `r : R` (see stuck_type). A
    definition hides the type of `c`: proofs are not compared if it shows that they are proofs."""
    x, R, r, T_mk, T_h = stuck_type(relevant)
    b, prop = x.name("x"), x.sort(0)
    x.defn(x.name("C"), x.sort(x.lnum(1)), x.pi(b, T_mk, prop))
    x.axiom(x.name("c"), x.const(x.name("C")))
    x.axiom(x.name("s"), T_h if bad else T_mk)
    c = x.const(x.name("c"))
    x.axiom(x.name("w"), x.app(c, r))
    x.thm(x.name("bad" if bad else "good"), x.app(c, x.const(x.name("s"))), x.const(x.name("w")))
    return x


def proof_arguments(bad):
    """Arguments of a constant that are proofs by its type are not compared. In the bad test they are values of
    `Pick.{0, 1} P N`, which unfolds to `N : Type`; in the good test, proofs of `Pick.{1, 0} N P`."""
    x = Export()
    b, one, u, v = x.name("x"), x.lnum(1), x.name("u"), x.name("v")
    su, sv = x.sort(x.lparam(u)), x.sort(x.lparam(v))

    def axiom(n, type_):
        x.axiom(x.name(n), type_)
        return x.const(x.name(n))

    P, N = axiom("P", x.sort(0)), axiom("N", x.sort(one))
    x.defn(x.name("Pick"), x.pi(b, su, x.pi(b, sv, sv)), x.lam(b, su, x.lam(b, sv, x.bvar(0))), [u, v])
    pick = lambda first, second, *types: x.app(x.const(x.name("Pick"), first, second), *types)
    T = pick(0, one, P, N) if bad else pick(one, 0, N, P)
    left, right = axiom("left", T), axiom("right", T)
    c = axiom("c", x.pi(b, T, x.sort(0)))
    x.thm(x.name("bad" if bad else "good"), x.app(c, left), axiom("h", x.app(c, right)))
    return x


def inferred_then_checked(bad):
    """A term whose type was inferred without checking it must still be checked. In the bad test `g y`, with
    `g : U → N` and `y : T h` (see stuck_type), is only inferred when the type of `m` is compared, and is then an
    argument of `F`."""
    x, R, _, T_mk, T_h = stuck_type(True)
    b = x.name("x")

    def axiom(n, type_):
        x.axiom(x.name(n), type_)
        return x.const(x.name(n))

    N = axiom("N", x.sort(x.lnum(1)))
    g, y = axiom("g", x.pi(b, R, N)), axiom("y", T_h)
    unfolded = x.lam(b, T_mk, x.app(g, x.bvar(0)))
    x.defn(x.name("G"), x.pi(b, T_mk, N), unfolded)
    x.rows[-1]["def"]["hints"] = {"regular": 1}
    folded = x.app(x.const(x.name("G")), y)
    C = axiom("C", x.pi(b, N, x.sort(0)))
    F = axiom("F", x.pi(b, x.app(C, x.app(unfolded, y)), x.pi(b, N, N)))
    m = axiom("m", x.app(C, folded))
    x.defn(x.name("bad" if bad else "good"), N, x.app(F, m, x.app(g, y) if bad else folded))
    return x


def mutual_flags(bad, flag):
    """Mutual inductive types, here two empty ones, must agree on some flags."""
    x = Export(META_438)
    b, v, u, type_ = x.name("x"), x.bvar, x.name("u"), x.sort(x.lnum(1))
    names = [x.name("A"), x.name("B")]
    recs, types = [], []
    for i, n in enumerate(names):
        rec_type = x.pi(b, x.const(n), x.app(v(2 - i), v(0)))
        for m in reversed(names):
            rec_type = x.pi(b, x.pi(b, x.const(m), x.sort(x.lparam(u))), rec_type)
        shared = {"all": names, "isUnsafe": False, "numIndices": 0, "numParams": 0}
        recs.append({**shared, "k": False, "levelParams": [u], "name": x.name("AB"[i], "rec"), "numMinors": 0,
                     "numMotives": 2, "rules": [], "type": rec_type})
        types.append({**shared, "ctors": [], "hasEta": False, "hasLargeElim": True, "hasProjections": False,
                      "isImpredicative": False, "isK": False, "isRec": False, "isReflexive": False, "levelParams": [], "name": n,
                      "numNested": 0, "type": type_})
    if bad:
        types[1][flag] = True
    x.rows.append({"inductive": {"ctors": [], "recs": recs, "types": types}})
    return x


def proj_flag(bad):
    """A type declared without projections has none."""
    x = Export(META_438)
    A, S, a = x.const(x.name("A")), x.name("S"), x.name("a")
    x.axiom(x.name("A"), x.sort(x.lnum(1)))
    x.axiom(a, A)
    _, mk = structure(x, "S", [A], x.lnum(1), hasProjections=not bad, hasEta=False)
    struct = {"typeName": S, "idx": 0, "struct": x.app(mk, x.const(a))}
    x.defn(x.name("bad" if bad else "good"), A, x._expr(("proj", *struct.values()), {"proj": struct}))
    return x


def byte_array(bad, digits=b"0aff", field_is_array=True, declared=True, text=True):
    """A byte array literal is hexadecimal and needs `structure ByteArray (data : Array UInt8)`."""
    x = Export(META_438)
    one, byte, array = x.lnum(1), x.name("UInt8"), x.name("Array")
    x.axiom(byte, x.sort(one))
    x.axiom(array, x.pi(x.name("x"), x.sort(x.lsucc(x.lparam(x.name("v")))), x.sort(one)))
    x.rows[-1]["axiom"]["levelParams"] = [x.name("v")]
    bytes_ = x.const(byte)
    if declared or not bad:
        structure(x, "ByteArray", [x.app(x.const(array, 0), bytes_) if field_is_array or not bad else bytes_], one)
    x.rows.append(b'{"ie":%d,"byteArrayVal":"%s"}' % (len(x.exprs), digits if bad else b"0aff"))
    if bad and not text:
        x.rows[-1] = x.rows[-1].replace(b'"0aff"', b"[]")
    return x


def occurrence_levels(bad):
    """A constructor must use the type it declares, `S.{v}`, with its universe parameters."""
    x = Export(META_438)
    one, v = x.lnum(1), x.name("v")
    x.axiom(x.name("A"), x.sort(one))
    structure(x, "S", [x.const(x.name("S")) if bad else x.const(x.name("A"))], one, (v,))
    return x


def proj_of_proof(bad, idx):
    """With the rules before Lean 4.38, a proof of `S : Prop`, with fields `a : A` and `h : P a`, can
    only be projected to proofs: neither to `a` nor to `h`, which depends on it, if `A : Type`."""
    x = Export()
    b, prop, one = x.name("x"), x.sort(0), x.lnum(1)
    A, P, c, p = (x.name(n) for n in "APcp")
    x.axiom(A, x.sort(one) if bad else prop)
    x.axiom(P, x.pi(b, x.const(A), prop))
    x.axiom(c, x.const(A))
    x.axiom(p, x.app(x.const(P), x.const(c)))
    _, mk = structure(x, "S", [x.const(A), x.app(x.const(P), x.bvar(0))], 0, large=not bad)
    struct = {"typeName": x.name("S"), "idx": idx, "struct": x.app(mk, x.const(c), x.const(p))}
    x.defn(x.name("bad" if bad else "good"), x.app(x.const(P), x.const(c)) if idx else x.const(A),
           x._expr(("proj", *struct.values()), {"proj": struct}))
    return x


def proj_two_constructors(bad, prelude):
    """Only a type with one constructor has projections: `And a b` has, `Or a b` does not."""
    x = Export()
    name = "Or" if bad else "And"
    x.import_closure(prelude, [(name,)])
    b, v, prop = x.name("x"), x.bvar, x.sort(0)
    struct = {"typeName": x.name(name), "idx": 0, "struct": v(0)}
    stmt, value = v(2), x._expr(("proj", *struct.values()), {"proj": struct})
    for dom in (x.app(x.const(x.name(name)), v(1), v(0)), prop, prop):
        stmt, value = x.pi(b, dom, stmt), x.lam(b, dom, value)
    x.defn(x.name("bad" if bad else "good"), stmt, value)
    return x


_PROP_FLAGS = {"hasLargeElim": False, "hasEta": False, "hasProjections": False, "isImpredicative": False}

def _select(x, prelude):
    """`select : ∀ α : Type, α → Bool → α → α` returns its second argument if the third is true."""
    def patch(rec):
        for t in rec["inductive"]["types"]:
            t.update(hasEta=False, hasLargeElim=True, hasProjections=False, isImpredicative=False, isK=False)

    x.import_closure(prelude, [("Bool",)], patch)
    b, v, type_, Bool = x.name("x"), x.bvar, x.sort(x.lnum(1)), x.const(x.name("Bool"))
    value = x.app(x.const(x.name("Bool", "rec"), x.lnum(1)), x.lam(b, Bool, v(4)), v(0), v(2), v(1))
    x.defn(x.name("select"), x.pi(b, type_, x.pi(b, v(0), x.pi(b, Bool, x.pi(b, v(2), v(3))))),
           x.lam(b, type_, x.lam(b, v(0), x.lam(b, Bool, x.lam(b, v(2), value)))))
    x.rows[-1]["def"]["hints"] = {"regular": 1}
    select, true = x.const(x.name("select")), x.const(x.name("Bool", "true"))
    return lambda type_, chosen, other: x.app(select, type_, chosen, true, other)


def untaken_levels(bad, prelude):
    """`P (select A c true K.{l}) → P (select A c true K.{l'})`, with levels that take very long to compare.
    The branch taken settles it. An engine that compares the arguments first has to give up on the levels."""
    if bad:
        return None
    x = Export()
    select = _select(x, prelude)
    b, v, n = x.name("x"), x.bvar, x.name
    A, c = x.const(n("A")), x.const(n("c"))
    x.axiom(n("A"), x.sort(x.lnum(1)))
    x.axiom(n("c"), A)
    x.axiom(n("K"), A, (n("v"),))
    params = [n(f"u{i}") for i in range(16)]
    u = [x.lparam(p) for p in params]
    pair = lambda kind, l, r: x._level((kind, l, r), {kind: [l, r]})

    def level(l):
        for i in range(20):
            l = pair("imax", l, pair("imax", l, u[i % 16]))
        return x.const(n("K"), l)

    left = level(pair("imax", u[0], pair("imax", u[1], u[2])))
    right = level(pair("imax", pair("max", u[0], u[1]), u[2]))
    P, hyp = x.pi(b, A, x.sort(0)), x.app(v(0), select(A, c, left))
    x.thm(n("good"), x.pi(b, P, x.pi(b, hyp, x.app(v(1), select(A, c, right)))), x.lam(b, P, x.lam(b, hyp, v(0))),
          params)
    return x


def untaken_level_arguments(bad, prelude):
    """The same with `H D.{0} D.{1} …` and `H E.{0} E.{1} …`, where `D.{v}` and `E.{v}` are `K.{l}`: `l` has
    few nodes, but is a large tree, which each `D.{i}` instantiates."""
    if bad:
        return None
    x = Export()
    select = _select(x, prelude)
    b, v, n = x.name("x"), x.bvar, x.name
    A, c = x.const(n("A")), x.const(n("c"))
    x.axiom(n("A"), x.sort(x.lnum(1)))
    x.axiom(n("c"), A)
    x.axiom(n("K"), A, (n("v"),))
    l = u = x.lparam(n("v"))
    for _ in range(19):
        l = x._level(("imax", l, x.lsucc(l)), {"imax": [l, x.lsucc(l)]})
    for name in "DE":
        x.defn(n(name), A, x.const(n("K"), x._level(("imax", l, u), {"imax": [l, u]})), (n("v"),))
        x.rows[-1]["def"]["hints"] = {"regular": 1}
    H, count = A, 400
    for _ in range(count):
        H = x.pi(b, A, H)
    x.axiom(n("H"), H)
    D, E = (x.app(x.const(n("H")), *(x.const(n(name), x.lnum(i)) for i in range(count))) for name in "DE")
    P, hyp = x.pi(b, A, x.sort(0)), x.app(v(0), select(A, c, D))
    x.thm(n("good"), x.pi(b, P, x.pi(b, hyp, x.app(v(1), select(A, c, E)))), x.lam(b, P, x.lam(b, hyp, v(0))))
    return x


def untaken_endless_type(bad, prelude):
    """The same with two variables of type `T`, where `unsafe def T : Type := A → T` is checked at the end of the
    file: whether all values of `T` are equal is asked of `A → A → …`."""
    if bad:
        return None
    x = Export(META_438)
    select = _select(x, prelude)
    b, v, n, type_ = x.name("x"), x.bvar, x.name, x.sort(x.lnum(1))
    x.axiom(n("A"), type_)
    T = x.const(n("T"))
    x.defn(n("T"), type_, x.pi(b, x.const(n("A")), T))
    x.rows[-1]["def"]["safety"] = "unsafe"
    hyp = x.app(v(3), select(T, v(2), v(1)))
    stmt, proof = x.pi(b, hyp, x.app(v(4), select(T, v(3), v(1)))), x.lam(b, hyp, v(0))
    for dom in (T, T, T, x.pi(b, T, x.sort(0))):
        stmt, proof = x.pi(b, dom, stmt), x.lam(b, dom, proof)
    x.rows.append({"opaque": {"all": [], "isUnsafe": True, "levelParams": [], "name": n("g"), "type": stmt,
                              "value": proof}})
    return x


TESTS = {
    "binder-domains": lambda bad, prelude: binder_domains(bad),
    "const-levels": lambda bad, prelude: const_levels(bad),
    "level-params-order": lambda bad, prelude: level_params_order(bad),
    "level-param-argument": lambda bad, prelude: level_param_argument(bad),
    "applied-levels-definition": lambda bad, prelude: applied_levels(bad),
    "applied-levels-inductive": applied_levels,
    "ctor-param-lambda": ctor_param_lambda,
    "nat-mod-literal": nat_mod,
    "nat-sub-modified": lambda bad, prelude: nat_sub_modified(bad, prelude, False),
    "nat-sub-opaque-helper": lambda bad, prelude: nat_sub_modified(bad, prelude, True),
    "prop-structure-eta": prop_structure_eta,
    "rec-levels": rec_levels,
    "missing-level-nested": lambda bad, prelude: rec_levels(bad, prelude, missing=True),
    "quot-axioms": quot_axioms,
    "rec-rule-defeq": lambda bad, prelude: rec_only_defeq(bad, prelude, "rule"),
    "rec-rule-proof": rec_rule_proof,
    "rec-sort": rec_sort,
    "rec-type-defeq": lambda bad, prelude: rec_only_defeq(bad, prelude, "type"),
    **{name: primitive_test(name) for name in PRIMITIVE_DOCS},
    "bool-shape": bool_shape,
    "primitive-inductive-name": primitive_inductive_name,
    "primitive-ctor-name": primitive_ctor_name,
    "quot-not-quotient": lambda bad, prelude: quot_not_quotient(bad),
    "cases-on-hypothesis": cases_on_hypothesis,
    "cases-on-arguments": cases_on_arguments,
    "cases-on-missing-lambda": cases_on_missing_lambda,
    "cases-on-extra-lambda": cases_on_extra_lambda,
    "nat-op-nested-match": nat_op_nested_match,
    "applied-projection": applied_projection,
    "applied-projection-nat-ops": applied_projection_nat_ops,
    "applied-projection-retry": applied_projection_retry,
    "field-of-built": one_field,
    "field-of-built-levels": lambda bad, prelude: one_field_levels(prelude) if bad else None,
    "field-of-function": one_field_function,
    "nat-op-stuck": nat_op_stuck,
    "taken-branch": taken_branch,
    "untaken-branch": untaken_branch,
    "unit-like-cache": lambda bad, prelude: unit_like_cache(bad),
    "same-type-arguments": lambda bad, prelude: same_type_arguments(bad),
    "nested-domain": lambda bad, prelude: nested_domain(bad),
    "nested-sort": lambda bad, prelude: nested_sort(bad, False),
    "nested-sort-outer": lambda bad, prelude: nested_sort(bad, True),
    "missing-level-projection": lambda bad, prelude: missing_level(bad, True),
    "missing-level-unit-like": lambda bad, prelude: missing_level(bad, False),
    "pi-domains": lambda bad, prelude: pi_domains(bad),
    "sort-level-params": lambda bad, prelude: sort_level_params(bad),
    "const-level-params": lambda bad, prelude: const_level_params(bad),
    "applied-lambda-body": lambda bad, prelude: applied_lambda_body(bad),
    "let-value": lambda bad, prelude: let_value(bad),
    "nat-succ-args": nat_succ_args,
    "proj-other-structure": proj_other_structure,
    "session-nat-results": session_nat_results,
    "session-level-params": lambda bad, prelude: session_level_params(bad),
    "session-unsafe": lambda bad, prelude: session_unsafe(bad),
    "session-partial": lambda bad, prelude: session_partial(bad),
    "variables-in-lambda": lambda bad, prelude: variables_in_lambda() if bad else None,
    "variables-in-eta": lambda bad, prelude: variables_in_eta() if bad else None,
    "variable-and-far-one": lambda bad, prelude: variable_among_others([0]) if bad else None,
    "variable-among-many": lambda bad, prelude: variable_among_others(range(9)) if bad else None,
    "variables-of-copies": lambda bad, prelude: variables_of_copies() if bad else None,
    "dependent-argument": lambda bad, prelude: dependent_argument(bad),
    "read-variable": lambda bad, prelude: read_variable(bad, 1, 0),
    "read-variable-under-binders": lambda bad, prelude: read_variable(bad, 5, 33),
    "far-variable": lambda bad, prelude: far_variable(bad, 33),
    "closure-variable": lambda bad, prelude: closure_variables(bad, 6, 5),
    "closure-new-variable": lambda bad, prelude: closure_variables(bad, 0, 1),
    "unread-in-other-closure": lambda bad, prelude: unread_in_other_closure(bad),
    "loose-unsafe-value": lambda bad, prelude: loose_value(bad, "unsafe"),
    "loose-partial-value": lambda bad, prelude: loose_value(bad, "partial"),
    "lambda-domain": lambda bad, prelude: lambda_domain(bad),
    "lambda-domain-expected": lambda bad, prelude: lambda_domain_expected(bad),
    "let-domain": lambda bad, prelude: let_domain(bad),
    "pi-domain": lambda bad, prelude: pi_domain(bad),
    "proj-no-projections": lambda bad, prelude: proj_no_projections(bad),
    "records": lambda bad, prelude: None if bad else records(*GOOD_RECORDS),
    "records-general": lambda bad, prelude: None if bad else records(*GOOD_GENERAL_RECORDS),
    **{name: (lambda bad, prelude, row=row: records(row) if bad else None) for name, row in BAD_RECORDS.items()},
    "untaken-levels": untaken_levels,
    "untaken-level-arguments": untaken_level_arguments,
    "untaken-endless-type": untaken_endless_type,
    "quot-kind": quot_kind,
    "proof-of-other-proposition": lambda bad, prelude: compared_types(bad, False),
    "unit-like-of-other-type": lambda bad, prelude: compared_types(bad, True),
    "proof-arguments": lambda bad, prelude: proof_arguments(bad),
    "inferred-then-checked": lambda bad, prelude: inferred_then_checked(bad),
    "is-rec-flag": lambda bad, prelude: inductive_flag(bad, prelude, "isRec", True),
    "is-reflexive-flag": lambda bad, prelude: inductive_flag(bad, prelude, "isReflexive", True),
    "missing-flag": lambda bad, prelude: inductive_flag(bad, prelude, "hasEta", None, META_438),
    "byte-array-digits": lambda bad, prelude: byte_array(bad, b"0aFf"),
    "byte-array-odd": lambda bad, prelude: byte_array(bad, b"0af"),
    "byte-array-type": lambda bad, prelude: byte_array(bad, field_is_array=False),
    "byte-array-missing": lambda bad, prelude: byte_array(bad, declared=False),
    "byte-array-not-text": lambda bad, prelude: byte_array(bad, text=False),
    "flag-eta": lambda bad, prelude: structure_flags(bad, {}, {"hasEta": True, "hasProjections": False}),
    "flag-projections": lambda bad, prelude: inductive_flag(bad, prelude, "hasProjections", True, META_438),
    "flag-impredicative-type": lambda bad, prelude: structure_flags(
        bad, {"hasLargeElim": False}, {"hasLargeElim": False, "isImpredicative": True}),
    "flag-impredicative-large": lambda bad, prelude: impredicative_large(bad),
    "flag-large-elim": lambda bad, prelude: structure_flags(
        bad, _PROP_FLAGS, {**_PROP_FLAGS, "hasLargeElim": True}, 0),
    "flag-k": lambda bad, prelude: structure_flags(bad, _PROP_FLAGS, {**_PROP_FLAGS, "isK": True}, 0),
    "flag-mutual-impredicative": lambda bad, prelude: mutual_flags(bad, "isImpredicative"),
    "flag-mutual-k": lambda bad, prelude: mutual_flags(bad, "isK"),
    "flag-no-projections": lambda bad, prelude: proj_flag(bad),
    "occurrence-parameter": lambda bad, prelude: uniform_occurrence(bad, prelude, "parameter"),
    "occurrence-parameter-missing": lambda bad, prelude: uniform_occurrence(bad, prelude, "missing"),
    "occurrence-other-level": lambda bad, prelude: uniform_occurrence(bad, prelude, "level"),
    "occurrence-levels": lambda bad, prelude: occurrence_levels(bad),
    "proj-data-of-proof": lambda bad, prelude: proj_of_proof(bad, 0),
    "proj-dependent-of-proof": lambda bad, prelude: proj_of_proof(bad, 1),
    "proj-two-constructors": proj_two_constructors,
}

# Bad tests that leanchecker accepts (see above).
OFFICIAL_ACCEPTS = {*PRIMITIVE_DOCS, "bool-shape", "primitive-inductive-name", "primitive-ctor-name",
                    "nat-sub-modified", "nat-sub-opaque-helper",
                    "missing-level-projection", "missing-level-unit-like",
                    "loose-unsafe-value", "loose-partial-value",
                    "json-low-surrogate-first", "json-high-surrogate-alone", "json-utf8-lead",
                    "json-utf8-continuation", "json-utf8-overlong",
                    "is-rec-flag", "is-reflexive-flag", "missing-flag", "flag-eta", "flag-projections",
                    "flag-no-projections", "flag-mutual-impredicative", "flag-mutual-k",
                    "flag-impredicative-large", "flag-large-elim"}

# Good tests that leanchecker 4.36 rejects: its parser takes no unknown member, and byte
# array literals and Prop recursors without rules are newer.
OFFICIAL_REJECTS = {"records-general", "byte-array-digits", "flag-impredicative-type",
                    "flag-large-elim"}


# leanchecker takes minutes: it instantiates each level as a tree
OFFICIAL_SLOW = {"untaken-level-arguments"}


def check_official(leanchecker):
    """Run leanchecker on every test; exit non-zero if a verdict is not the documented one."""
    wrong = []
    for name in TESTS:
        for bad in (False, True):
            path = HERE / ("bad" if bad else "good") / f"{name}.ndjson"
            if not path.exists() or name in OFFICIAL_SLOW:  # see main
                continue
            code = subprocess.run([leanchecker, "--from-export", str(path)], capture_output=True).returncode
            if code not in (0, 1):
                sys.exit(f"leanchecker exited with {code} on {path.relative_to(HERE)}")
            accepts = code == 0
            if accepts != (name in OFFICIAL_ACCEPTS if bad else name not in OFFICIAL_REJECTS):
                wrong.append(str(path.relative_to(HERE)))
            print(f"{'accept' if accepts else 'reject'}  {path.relative_to(HERE)}")
    if wrong:
        sys.exit(f"official verdicts differ from the documented ones: {wrong}")


def main():
    if len(sys.argv) == 3 and sys.argv[1] == "--check-official":
        return check_official(sys.argv[2])
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    prelude = Path(sys.argv[1])
    out = Path(sys.argv[2]) if len(sys.argv) == 3 else HERE
    good = {}  # contents: test, so that bad tests with the same good one share its file
    for name, make in TESTS.items():
        for bad in (False, True):
            path = out / ("bad" if bad else "good") / f"{name}.ndjson"
            export = make(bad, prelude)
            data = export.data() if export else None
            path.unlink(missing_ok=True)
            if data is None or (not bad and good.setdefault(data, name) != name):
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            print(f"wrote {path.relative_to(out)}")


if __name__ == "__main__":
    main()
