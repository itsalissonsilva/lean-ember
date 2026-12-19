"""Unit test of normalization by evaluation on terms the exports never contain.

Declaration types and values are closed, so the normal-form check of `--nbe-check` never
evaluates a free variable. This test builds terms over let-bound and plain free variables and
checks them both ways: the normal form by evaluation against substitution, and `nbe_whnf`
against the type checker's `whnf`.
Run: mojo run -I src tests/unit/test_nbe.mojo
"""

from mojolean.kernel import Kernel
from mojolean.nbe import nbe_selfcheck, nbe_eval, nbe_quote
from mojolean.nbe_whnf import nbe_whnf
from mojolean.tc import whnf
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
    # evaluation keeps the let-bound `f`, as the type checker does; whnf unfolds it
    k.vals.clear()
    k.vals.fuel = 1000
    var fx = nbe_eval(k, terms[0], ENV_EMPTY)
    if nbe_quote(k, fx, 0) != terms[0]:
        raise Error("evaluation should keep the let-bound head of f x")
    if nbe_quote(k, nbe_whnf(k, fx), 0) != x:
        raise Error("whnf of f x should be x")
    # the type checker's whnf, compared with nbe_whnf under --nbe-check
    k.nbe_check = True
    for i in range(len(terms)):
        _ = whnf(k, terms[i])
    if k.nbe_whnf_checked == 0:
        raise Error("no whnf result was compared")
    print("nbe unit test:", len(terms), "terms agree")
