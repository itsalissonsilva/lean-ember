#!/usr/bin/env python3
"""`op (inst i) m n`, for an instance `inst i` made from `i`, is what the field of `inst i` says, whatever
chain of projections it goes through.

    python3 tests/unit/test_projection_chains.py CHECKER [OPTION...]
"""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from test_proof_args import Setting, gen


class Chain(Setting):
    """Structures `H` and `T`, with an operation on `N`, and `M`, with two; their projection functions `op`,
    `top`, `mul` and `add`; and `i`, `j : M`."""

    def __init__(self):
        super().__init__()
        self.op2 = self.fun(self.N, self.N, self.N)
        self.H, self.h_mk, self.op = self.class_("H", "op")
        self.T, self.t_mk, self.top = self.class_("T", "top")
        self.M, self.m_mk, self.mul, self.add = self.class_("M", "mul", "add")
        self.i, self.j = (self.axiom_(c, self.M) for c in "ij")
        self.count = 0

    def class_(self, name, *fields):
        S, mk = gen.structure(self, name, [self.op2] * len(fields), self.lnum(1))
        functions = [self.define(f, self.fun(S, self.op2), self.lam(self.b, S, self._proj(self.name(name), k, self.bvar(0))))
                     for k, f in enumerate(fields)]
        return S, mk, *functions

    def define(self, name, type_, value):
        self.defn(self.name(name), type_, value)
        self.rows[-1]["def"]["hints"] = "abbrev"
        return self.const(self.name(name))

    def inst(self, field, name="inst"):
        """`name : M → H := fun i => H.mk field`."""
        return self.define(name, self.fun(self.M, self.H), self.lam(self.b, self.M, self.app(self.h_mk, field)))

    def binders(self, n, body):
        for _ in range(n):
            body = self.lam(self.b, self.N, body)
        return body

    def same(self, left, right, type_=None):
        """A theorem as `Setting.equal`, of which there may be several."""
        self.count += 1
        type_ = self.N if type_ is None else type_
        Q = self.axiom_(f"Q{self.count}", self.fun(type_, self.sort(0)))
        self.thm(self.name(f"t{self.count}"), self.app(Q, right), self.axiom_(f"h{self.count}", self.app(Q, left)))

    def field(self, body, right, args=None):
        """`op (inst i) m n = right`, where the field of `inst i` is `body`, in which `i` is variable 0."""
        self.same(self.app(self.op, self.app(self.inst(body), self.i), *(args or (self.m, self.n))), right)


def under_eta(x, *args, head=None):
    """`fun a b => mul i args`, with `b` as 0, `a` as 1 and `i` as 2."""
    return x.binders(2, x.app(x.app(x.mul, x.bvar(2)) if head is None else head, *map(x.bvar, args)))


def reads_its_variable(x, right):
    """The field is `fun a b => g a a b`: `g a` reads `a`, so it is not what the field is."""
    g = x.axiom_("g", x.fun(x.N, x.op2))
    x.field(under_eta(x, 1, 0, head=x.app(g, x.bvar(1))), x.app(g, *right(x)))


def both_read(x, other):
    """The same as `op (inst' i) m n`, where the field of `inst' i` is `fun a b => g other a b`."""
    g = x.axiom_("g", x.fun(x.N, x.op2))
    left, right = (x.app(x.inst(under_eta(x, 1, 0, head=x.app(g, x.bvar(v))), name), x.i)
                   for v, name in ((1, "inst"), (other, "inst'")))
    x.same(x.app(x.op, left, x.m, x.n), x.app(x.op, right, x.m, x.n))


def more_arguments(x, *body):
    """The same field with no argument, one and two, in this order and the other."""
    f = x.app(x.op, x.app(x.inst(under_eta(x, *body)), x.i))
    g = x.app(x.mul, x.i)
    given = [[], [x.m], [x.m, x.n]]
    for args in given + given[::-1]:
        type_ = x.fun(*[x.N] * (3 - len(args)))
        x.same(x.app(f, *args) if args else f, x.app(g, *args) if args else g, type_)


def both_fields(x, first, second):
    """`I i : M := M.mk (add i) (mul i)`, and what its two fields are."""
    take = lambda f: x.app(f, x.bvar(0))
    I = x.define("I", x.fun(x.M, x.M), x.lam(x.b, x.M, x.app(x.m_mk, take(x.add), take(x.mul))))
    for f, g in ((x.mul, first), (x.add, second)):
        x.same(x.app(f, x.app(I, x.i), x.m, x.n), x.app(g, x.i, x.m, x.n))


def three(x, right):
    """A chain through `T`, `H` and `M`."""
    inst = x.inst(under_eta(x, 1, 0))
    body = x.binders(2, x.app(x.op, x.bvar(2), x.bvar(1), x.bvar(0)))
    up = x.define("up", x.fun(x.H, x.T), x.lam(x.b, x.H, x.app(x.t_mk, body)))
    x.same(x.app(x.top, x.app(up, x.app(inst, x.i)), x.m, x.n), x.app(right, x.i, x.m, x.n))


def two_instances(x, other):
    inst = x.inst(under_eta(x, 1, 0))
    for i, j in ((x.i, x.i), (x.j, other)):
        x.same(x.app(x.op, x.app(inst, i), x.m, x.n), x.app(x.mul, j, x.m, x.n))


def far_variables(x, right):
    """The field takes `a`, `b` and returns `F0 a .. a b`, whose function has 40 arguments."""
    F0 = x.axiom_("F0", x.fun(*[x.N] * 43))
    x.field(x.binders(2, x.app(F0, *[x.bvar(1)] * 41, x.bvar(0))), x.app(F0, *right(x)))


def endless(x):
    """`unsafe def e : H := H.mk (op e)`: its chain has no end, and `op e m n` is `op e m n`, but not
    found to be `op e n m`."""
    e = x.name("e")
    x.defn(e, x.H, x.app(x.h_mk, x.app(x.op, x.const(e))))
    x.rows[-1]["def"]["safety"] = "unsafe"
    return x.app(x.op, x.const(e))


I, MN = lambda x: x.app(x.mul, x.i), lambda x: (x.m, x.n)

# name: whether the sides are equal, and how to make them
CASES = {
    "the projection": (True, lambda x: x.field(x.app(x.mul, x.bvar(0)), x.app(I(x), *MN(x)))),
    "another field": (False, lambda x: x.field(x.app(x.add, x.bvar(0)), x.app(I(x), *MN(x)))),
    "two variables": (True, lambda x: x.field(under_eta(x, 1, 0), x.app(I(x), *MN(x)))),
    "one variable": (True, lambda x: x.field(x.binders(1, x.app(x.mul, x.bvar(1), x.bvar(0))), x.app(I(x), *MN(x)))),
    "variables in another order": (True, lambda x: x.field(under_eta(x, 0, 1), x.app(I(x), x.n, x.m))),
    "another order, as if the same": (False, lambda x: x.field(under_eta(x, 0, 1), x.app(I(x), *MN(x)))),
    "one variable twice": (False, lambda x: x.field(under_eta(x, 0, 0), x.app(I(x), *MN(x)))),
    "the other twice": (False, lambda x: x.field(under_eta(x, 1, 1), x.app(I(x), *MN(x)))),
    "a value, not a variable": (
        False, lambda x: x.field(x.binders(2, x.app(x.mul, x.bvar(2), x.bvar(1), x.m)), x.app(I(x), *MN(x)))),
    "function that reads a variable": (True, lambda x: reads_its_variable(x, lambda x: (x.m, x.m, x.n))),
    "function that reads another": (False, lambda x: reads_its_variable(x, lambda x: (x.n, x.m, x.n))),
    "two functions that read the same one": (True, lambda x: both_read(x, 1)),
    "two functions that read different ones": (False, lambda x: both_read(x, 0)),
    "a variable alone": (True, lambda x: x.field(x.binders(2, x.bvar(1)), x.m)),
    "the other alone": (False, lambda x: x.field(x.binders(2, x.bvar(1)), x.n)),
    "fewer arguments": (True, lambda x: more_arguments(x, 1, 0)),
    "fewer arguments, another order": (False, lambda x: more_arguments(x, 0, 1)),
    "both fields": (True, lambda x: both_fields(x, x.add, x.mul)),
    "first field as the second": (False, lambda x: both_fields(x, x.mul, x.mul)),
    "second field as the first": (False, lambda x: both_fields(x, x.add, x.add)),
    "three structures": (True, lambda x: three(x, x.mul)),
    "three structures, another field": (False, lambda x: three(x, x.add)),
    "two instances": (True, lambda x: two_instances(x, x.j)),
    "two instances, as if the same": (False, lambda x: two_instances(x, x.i)),
    "many arguments": (True, lambda x: far_variables(x, lambda x: [x.m] * 41 + [x.n])),
    "many arguments, another one": (False, lambda x: far_variables(x, lambda x: [x.n] + [x.m] * 40 + [x.n])),
}


def main(checker, *options):
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "test.ndjson"
        for name, (equal, make) in CASES.items():
            x = Chain()
            make(x)
            path.write_bytes(x.data())
            r = subprocess.run([checker, *options, path], capture_output=True, text=True, timeout=60)
            if r.returncode != (0 if equal else 1):
                sys.exit(f"{name}: exit {r.returncode}\n{r.stdout}{r.stderr}")
    print(f"Chains of projections: {len(CASES)} cases passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
