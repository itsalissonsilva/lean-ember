"""Unit test of normalization by evaluation on terms the exports never contain.

Declaration types and values are closed, so `--nbe-check` never evaluates a free variable.
This test builds terms over let-bound and plain free variables and runs the differential
self-check on them: evaluation and readback must give the same normal form as substitution.
Run: mojo run -I src tests/unit/test_nbe.mojo
"""

from mojolean.kernel import Kernel
from mojolean.nbe import nbe_selfcheck, nbe_eval, nbe_quote
from mojolean.values import ENV_EMPTY


def main() raises:
    var k = Kernel()
    var prop = k.exprs.sort(k.levels.zero(), False)
    var type0 = k.exprs.sort(k.levels.succ(k.levels.zero()), False)
    var id_prop = k.exprs.lam(prop, k.exprs.bvar(0))  # fun (p : Prop) => p
    # a free variable without a value, and one let-bound to the identity
    var x = k.mk_local(prop)
    var f = k.mk_local(k.exprs.pi(prop, prop), id_prop)
    var terms = List[UInt32]()
    terms.append(k.exprs.app(f, x))  # let-bound head: f x ~> x
    terms.append(k.exprs.lam(prop, k.exprs.app(f, k.exprs.bvar(0))))  # under a binder
    terms.append(k.exprs.app(k.exprs.lam(type0, k.exprs.bvar(0)), f))  # let-bound argument
    # let g := f in g (g x), with the let in head position of an application
    var let_g = k.exprs.let_(k.exprs.pi(prop, prop), f, k.exprs.app(k.exprs.bvar(0), k.exprs.app(k.exprs.bvar(0), x)))
    terms.append(let_g)
    terms.append(k.exprs.app(k.exprs.lam(prop, k.exprs.app(f, k.exprs.bvar(0))), x))
    for i in range(len(terms)):
        nbe_selfcheck(k, terms[i])
    if k.nbe_checked != len(terms) or k.nbe_skipped != 0:
        raise Error("expected every term checked, got " + String(k.nbe_checked) + " checked, " + String(k.nbe_skipped) + " skipped")
    # the readback of `f x` is exactly the free variable `x`
    k.vals.clear()
    k.vals.fuel = 1000
    if nbe_quote(k, nbe_eval(k, terms[0], ENV_EMPTY), 0) != x:
        raise Error("f x should normalize to x")
    print("nbe unit test:", len(terms), "terms agree")
