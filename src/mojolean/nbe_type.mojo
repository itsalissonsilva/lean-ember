"""Normalization by evaluation, phase 1c (docs/NBE.md): types of values.

`nbe_type` gives the type of a value, as a value, with `infer`'s infer-only semantics. The
type of a neutral application is the type of its head, instantiated argument by argument:
each step reduces the type to a Pi closure (`nbe_whnf`) and evaluates its body in the
closure's environment extended with the argument, as `infer_app` does by substitution.
Sorts, constants, literals and free variables take the expression-level type. Lambdas, Pis
and projections read the value back and call `infer`, until inference moves to values
(phase 3).

With --nbe-check, every type the expression-level `infer` computes is compared with the
readback of `nbe_type` (see `nbe_check_type`): by normal form, or else by the type checker's
definitional equality. tc.mojo imports this module and this module
imports tc.mojo.
"""

from mojolean.store import E_PI
from mojolean.values import V_ATOM, V_LVL, V_APP, V_CLO, ENV_EMPTY
from mojolean.kernel import Kernel, SOFT_LIMIT
from mojolean.hashmap import EMPTY32
from mojolean.nbe import nbe_eval, nbe_quote, compare_nf, NF_DIFFER, NF_SAME_MODULO_LETS, NBE_FUEL, SELFCHECK_FUEL
from mojolean.nbe_whnf import nbe_whnf, _spine, _enter
from mojolean.tc import infer, is_def_eq
from mojolean.pp import pp


def nbe_type(mut k: Kernel, v: UInt32) raises -> UInt32:
    """The type of the value `v`."""
    var hit = k.vals.type_v.get(v)
    if hit != EMPTY32:
        return hit
    _enter(k)
    var kind = k.vals.k(v)
    var r: UInt32
    if kind == V_APP:
        var args = List[UInt32]()
        var h = _spine(k, v, args)
        r = nbe_type(k, h)
        for i in range(len(args)):
            r = nbe_whnf(k, r)
            if k.vals.k(r) != V_CLO or k.exprs.kind[Int(k.vals.ga(r))] != E_PI:
                raise Error("NBE: the type of a function is not a Pi")
            var pi = k.vals.ga(r)
            r = nbe_eval(k, k.exprs.gb(pi), k.vals.push(k.vals.gb(r), args[i]))
    elif kind == V_ATOM:
        r = nbe_eval(k, infer(k, k.vals.ga(v), True), ENV_EMPTY)
    elif kind == V_LVL:
        raise Error("NBE: the type of a readback local was requested")
    else:
        var e = nbe_quote(k, v, 0)
        r = nbe_eval(k, infer(k, e, True), ENV_EMPTY)
    k.vals.depth -= 1
    k.vals.type_v.put(v, r)
    return r


def nbe_check_type(mut k: Kernel, e: UInt32, t: UInt32) raises:
    """--nbe-check: `t` is the type `infer` computed for `e`. The readback of `nbe_type` of
    `e`'s value must have the same normal form, or else be definitionally equal to `t`. Not
    reentrant, like the whnf check."""
    if k.vals.busy:
        return
    k.vals.busy = True
    k.vals.fuel = SELFCHECK_FUEL
    k.vals.depth = 0
    var q: UInt32
    var cmp: Int
    var defeq = False
    try:
        q = nbe_quote(k, nbe_type(k, nbe_eval(k, e, ENV_EMPTY)), 0)
        cmp = compare_nf(k, q, t)
        # Evaluation reduces the term before typing it, and the types of beta-equivalent
        # terms need not have the same normal form (`Id α` and `α`), so a syntactic
        # difference is settled by the type checker's definitional equality.
        if cmp == NF_DIFFER:
            defeq = is_def_eq(k, q, t)
    except err:
        k.vals.busy = False
        var msg = String(err)
        if msg == SOFT_LIMIT:
            raise err^
        if msg == NBE_FUEL:
            k.nbe_skipped += 1
            return
        if msg.startswith("DECLINE:"):
            k.nbe_declined += 1
            return
        # Anything else is an internal error: a rejection here must not become a verdict.
        raise Error("NBE: type check of " + pp(k, e, 200) + " raised " + msg)
    k.vals.busy = False
    if cmp == NF_DIFFER and not defeq:
        raise Error("NBE: the type of " + pp(k, e, 200) + " reads back as " + pp(k, q, 200) + " but infer gives " + pp(k, t, 200))
    if cmp == NF_DIFFER:
        k.nbe_type_defeq += 1
    else:
        k.nbe_type_checked += 1
        if cmp == NF_SAME_MODULO_LETS:
            k.nbe_modulo_lets += 1
