#!/usr/bin/env python3
"""Two arguments that are proofs by the type of the constant they are given to are not compared. The others
must be, also those that only look like proofs.

    python3 tests/unit/test_proof_args.py CHECKER [OPTION...]
"""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parents[1] / "extra"))
import gen  # noqa: E402


class Setting(gen.Export):
    """`P : Prop` with proofs `p`, `q`; `N : Type` with values `m`, `n`; and `F : N → Prop` with proofs
    `fm`, `gm : F m` and `fn : F n`."""

    def __init__(self):
        super().__init__()
        self.b = self.name("x")
        self.P, self.N = self.axiom_("P", self.sort(0)), self.axiom_("N", self.sort(self.lnum(1)))
        self.p, self.q = (self.axiom_(c, self.P) for c in "pq")
        self.m, self.n = (self.axiom_(c, self.N) for c in "mn")
        self.F = self.axiom_("F", self.fun(self.N, self.sort(0)))
        self.fm, self.gm = (self.axiom_(c, self.app(self.F, self.m)) for c in ("fm", "gm"))
        self.fn = self.axiom_("fn", self.app(self.F, self.n))

    def axiom_(self, name, type_):
        self.axiom(self.name(name), type_)
        return self.const(self.name(name))

    def fun(self, *types):
        *domains, result = types
        for d in reversed(domains):
            result = self.pi(self.b, d, result)
        return result

    def pick(self, first, second, *types):
        """`Pick.{first, second} A B`, which unfolds to `B : Sort second`."""
        u, v = self.name("u"), self.name("v")
        name, su, sv = self.name("Pick"), self.sort(self.lparam(u)), self.sort(self.lparam(v))
        if not any(r.get("def", {}).get("name") == name for r in self.rows):
            self.defn(name, self.fun(su, sv, sv), self.lam(self.b, su, self.lam(self.b, sv, self.bvar(0))), [u, v])
        return self.app(self.const(name, self.lnum(first), self.lnum(second)), *types)

    def equal(self, type_, left, right):
        """A theorem that holds only if `left` and `right`, of this type, are definitionally equal."""
        Q = self.axiom_("Q", self.fun(type_, self.sort(0)))
        self.thm(self.name("t"), self.app(Q, right), self.axiom_("h", self.app(Q, left)))

    def applied(self, domains, left, right, define=False):
        """`c left = c right`, for an axiom `c`, or a definition that unfolds to one."""
        type_ = self.fun(*domains, self.N)
        c = self.axiom_("c", type_)
        if define:
            name = self.name("d")
            self.defn(name, type_, c)
            self.rows[-1]["def"]["hints"] = {"regular": 1}
            c = self.const(name)
        self.equal(self.N, self.app(c, *left), self.app(c, *right))

    def imax(self, first, second):
        """`I.{first, second}`, where `I.{u, v} : Sort (imax u v)`."""
        u, v = self.name("u"), self.name("v")
        levels = [self.lparam(u), self.lparam(v)]
        self.axiom(self.name("I"), self.sort(self._level(("imax", *levels), {"imax": levels})), [u, v])
        return self.const(self.name("I"), self.lnum(first), self.lnum(second))


def eta(x, *args):
    """`s = S.mk args`, for an axiom `s : S`, a structure with a value `n : N` and a proof of `F n`."""
    S, mk = gen.structure(x, "S", [x.N, x.app(x.F, x.bvar(0))], x.lnum(1))
    s = x.axiom_("s", S)
    first = x._proj(x.name("S"), 0, s)
    proof = x.app(x.axiom_("all", x.fun(x.N, x.app(x.F, x.bvar(0)))), first)
    x.equal(S, s, x.app(mk, *(args or (first, proof))))


def two(x, kind):
    """Two different axioms of this type."""
    return [x.axiom_(c, kind) for c in ("a1", "a2")]


def one(x, kind):
    """`c a1 = c a2`, for two axioms of this type."""
    x.applied([kind], *([a] for a in two(x, kind)))


def any_sort(x, type_, left, right):
    """`k.{1} type_ left = k.{1} type_ right`, where `k.{u} : ∀ α : Sort u, α → N`."""
    u = x.name("u")
    x.axiom(x.name("k"), x.fun(x.sort(x.lparam(u)), x.bvar(0), x.N), [u])
    k = x.const(x.name("k"), x.lnum(1))
    x.equal(x.N, x.app(k, type_, left), x.app(k, type_, right))


# name: whether the two sides are equal, and the domains of `c` with the arguments of each side
CASES = {
    "proof": (True, lambda x: x.applied([x.P], [x.p], [x.q])),
    "proof of a family": (True, lambda x: x.applied([x.N, x.app(x.F, x.bvar(0))], [x.m, x.fm], [x.m, x.gm])),
    "proofs of two propositions": (
        False, lambda x: x.applied([x.N, x.app(x.F, x.bvar(0))], [x.m, x.fm], [x.n, x.fn])),
    "value after a proof": (False, lambda x: x.applied([x.P, x.N], [x.p, x.m], [x.p, x.n])),
    "value before a proof": (False, lambda x: x.applied([x.N, x.P], [x.m, x.p], [x.n, x.p])),
    "proposition": (False, lambda x: x.applied([x.sort(0)], [x.P], [x.app(x.F, x.m)])),
    "any proposition": (True, lambda x: x.applied([x.sort(0), x.bvar(0)], [x.P, x.p], [x.P, x.q])),
    "any type": (False, lambda x: x.applied([x.sort(x.lnum(1)), x.bvar(0)], [x.N, x.m], [x.N, x.n])),
    "function to proofs": (True, lambda x: one(x, x.fun(x.N, x.P))),
    "function to values": (False, lambda x: one(x, x.fun(x.P, x.N))),
    "function to any proposition": (True, lambda x: x.applied(
        [x.sort(x.lnum(1)), x.sort(0), x.fun(x.N, x.bvar(1))], *([x.N, x.P, a] for a in two(x, x.fun(x.N, x.P))))),
    "function to any type": (False, lambda x: x.applied(
        [x.sort(x.lnum(1)), x.sort(0), x.fun(x.P, x.bvar(2))], *([x.N, x.P, a] for a in two(x, x.fun(x.P, x.N))))),
    "proof by its level": (True, lambda x: x.applied([x.pick(1, 0, x.N, x.P)], [x.p], [x.q])),
    "value by its level": (False, lambda x: x.applied([x.pick(0, 1, x.P, x.N)], [x.m], [x.n])),
    "proof by an imax": (True, lambda x: one(x, x.imax(1, 0))),
    "value by an imax": (False, lambda x: one(x, x.imax(0, 1))),
    "value in any sort": (False, lambda x: any_sort(x, x.N, x.m, x.n)),
    "definition with another proof": (True, lambda x: x.applied([x.N, x.P], [x.m, x.p], [x.m, x.q], True)),
    "definition with another value": (False, lambda x: x.applied([x.N, x.P], [x.m, x.p], [x.n, x.p], True)),
    "value first and a proof as argument 65": (
        False, lambda x: x.applied([x.N] * 64 + [x.P], [x.m] * 64 + [x.p], [x.n] + [x.m] * 63 + [x.p])),
    "proof as argument 64": (True, lambda x: x.applied([x.N] * 63 + [x.P], [x.m] * 63 + [x.p], [x.m] * 63 + [x.q])),
    "value as argument 65": (
        False, lambda x: x.applied([x.P] * 64 + [x.N], [x.p] * 64 + [x.m], [x.p] * 64 + [x.n])),
    "structure eta": (True, eta),
    "structure eta with another value": (False, lambda x: eta(x, x.m, x.fm)),
}


def main(checker, *options):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for name, (equal, make) in CASES.items():
            x = Setting()
            make(x)
            path.write_bytes(x.data())
            r = subprocess.run([checker, *options, path], capture_output=True, text=True, timeout=60)
            if r.returncode != (0 if equal else 1):
                sys.exit(f"{name}: exit {r.returncode}\n{r.stdout}{r.stderr}")
    print(f"Arguments that are proofs: {len(CASES)} cases passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
