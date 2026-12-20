"""Normalization by evaluation, phase 2 (docs/NBE.md): definitional equality on values.

`nbe_defeq` follows `is_def_eq_core` in tc.mojo rule for rule and in the same order, on values:
the quick check (identical values, binders, sorts, literals), the `Bool.true` shortcut, cheap
weak head reduction, proof irrelevance (with `nbe_type`), lazy delta reduction with the
definitions' hints and the Nat offset and native Nat rules, constants, free variables and
projections, full weak head reduction, application congruence and eta. Two binders are
compared by applying both closures to one new local. Structure eta, string literal expansion
and unit-like types read the values back and call the expression-level functions.

`nbe_is_def_eq` is the entry point on expressions. With --nbe-check, tc.is_def_eq compares its
answer with the expression-level one on every outermost call; with --nbe, tc.is_def_eq uses
it instead, falling back to the expression-level check when a value computation runs out of
budget. tc.mojo imports this module and this module imports tc.mojo.
"""

from mojolean.store import NONE, E_LAM, E_PI, E_SORT, E_NAT, E_STR, E_CONST, E_FVAR
from mojolean.env import C_CTOR, H_REGULAR
from mojolean.values import V_ATOM, V_APP, V_PROJ, V_CLO, ENV_EMPTY
from mojolean.kernel import Kernel
from mojolean.bignat import BigNat, nat_sub
from mojolean.nbe import nbe_eval, nbe_apply, nbe_quote, NBE_FUEL, SELFCHECK_FUEL
from mojolean.nbe_whnf import (
    nbe_whnf,
    nbe_whnf_core,
    _spine,
    _head,
    _const_head,
    _reduce_nat,
    _unfold,
    _enter,
)
from mojolean.nbe_type import nbe_type
from mojolean.tc import (
    decline,
    const_index,
    delta_index,
    hint_lt,
    levels_equiv_list,
    str_lit_to_ctor,
    try_eta_struct_core,
    try_string_lit_expansion,
    is_def_eq_unit_like,
    LFALSE,
    LTRUE,
    LUNDEF,
    RS_CONTINUE,
    RS_UNKNOWN,
    RS_TRUE,
    RS_FALSE,
    LAZY_DELTA_FUEL,
)
from mojolean.pp import pp


comptime VALUES_LIMIT = 1 << 18


@always_inline
def _lb(b: Bool) -> Int:
    return LTRUE if b else LFALSE


def _expr_kind(k: Kernel, v: UInt32) -> UInt8:
    """The expression kind of an atom's expression, or 255 for other values."""
    if k.vals.k(v) != V_ATOM:
        return 255
    return k.exprs.kind[Int(k.vals.ga(v))]


def _binder_kind(k: Kernel, v: UInt32) -> UInt8:
    """E_LAM or E_PI for a closure, 255 otherwise."""
    if k.vals.k(v) != V_CLO:
        return 255
    return k.exprs.kind[Int(k.vals.ga(v))]


def _new_local(mut k: Kernel, dom: UInt32) raises -> UInt32:
    """A new free variable of type `dom`, as a value."""
    return k.vals.atom(k.mk_local(nbe_quote(k, dom, 0)), True)


def _binders(mut k: Kernel, t0: UInt32, s0: UInt32, bkind: UInt8) raises -> Bool:
    """`is_def_eq_binding` on closures."""
    var t = t0
    var s = s0
    while _binder_kind(k, t) == bkind and _binder_kind(k, s) == bkind:
        var te = k.vals.ga(t)
        var se = k.vals.ga(s)
        var tdom = nbe_eval(k, k.exprs.ga(te), k.vals.gb(t))
        var sdom = nbe_eval(k, k.exprs.ga(se), k.vals.gb(s))
        if tdom != sdom and not nbe_defeq(k, tdom, sdom):
            return False
        var tb = k.exprs.gb(te)
        var sb = k.exprs.gb(se)
        var x: UInt32
        if k.exprs.has_loose(tb) or k.exprs.has_loose(sb):
            x = _new_local(k, sdom)
        else:
            x = k.vals.atom(k.e_prop)
        t = nbe_eval(k, tb, k.vals.push(k.vals.gb(t), x))
        s = nbe_eval(k, sb, k.vals.push(k.vals.gb(s), x))
    return nbe_defeq(k, t, s)


def _quick(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    """`quick_is_def_eq` on values."""
    if t == s:
        return LTRUE
    var tb = _binder_kind(k, t)
    var sb = _binder_kind(k, s)
    if tb == E_LAM and sb == E_LAM:
        return _lb(_binders(k, t, s, E_LAM))
    if tb == E_PI and sb == E_PI:
        return _lb(_binders(k, t, s, E_PI))
    var tk = _expr_kind(k, t)
    var sk = _expr_kind(k, s)
    if tk == E_SORT and sk == E_SORT:
        return _lb(k.levels.is_equiv(k.exprs.ga(k.vals.ga(t)), k.exprs.ga(k.vals.ga(s))))
    if (tk == E_NAT and sk == E_NAT) or (tk == E_STR and sk == E_STR):
        return LFALSE  # distinct atoms of literals are distinct literals
    return LUNDEF


def _is_prop(mut k: Kernel, ty: UInt32) raises -> Bool:
    """`is_prop`: the type `ty` is a proposition."""
    var st = nbe_whnf(k, nbe_type(k, ty))
    if _expr_kind(k, st) != E_SORT:
        raise Error("NBE: the type of a type is not a sort")
    return k.levels.is_always_zero(k.exprs.ga(k.vals.ga(st)))


def _proof_irrel(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    var tty = nbe_type(k, t)
    if not _is_prop(k, tty):
        return LUNDEF
    return _lb(nbe_defeq(k, tty, nbe_type(k, s)))


def _delta_index(mut k: Kernel, v: UInt32) -> Int:
    var c = _const_head(k, _head(k, v))
    return -1 if c == NONE else delta_index(k, c)


def _delta(mut k: Kernel, v: UInt32) raises -> UInt32:
    var u = _unfold(k, v)
    if u == NONE:
        raise Error("NBE: lazy delta could not unfold a definition")
    return nbe_whnf_core(k, u, True)


def _unfold_proj_app(mut k: Kernel, v: UInt32) raises -> UInt32:
    """`try_unfold_proj_app` on values."""
    if k.vals.k(_head(k, v)) != V_PROJ:
        return NONE
    var r = nbe_whnf_core(k, v)
    return r if r != v else NONE


def _cont(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    var r = _quick(k, tn, sn)
    if r == LUNDEF:
        return (RS_CONTINUE, tn, sn)
    return (RS_TRUE if r == LTRUE else RS_FALSE, tn, sn)


def _failure_key(t: UInt32, s: UInt32) -> UInt64:
    if t <= s:
        return (UInt64(t) << 32) | UInt64(s)
    return (UInt64(s) << 32) | UInt64(t)


def _args_defeq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """`is_def_eq_args` on values: same number of arguments, pairwise equal from the last."""
    var ta = List[UInt32]()
    var sa = List[UInt32]()
    _ = _spine(k, t, ta)
    _ = _spine(k, s, sa)
    var i = len(ta) - 1
    var j = len(sa) - 1
    while i >= 0 and j >= 0:
        if not nbe_defeq(k, ta[i], sa[j]):
            return False
        i -= 1
        j -= 1
    return i < 0 and j < 0


def _levels(mut k: Kernel, v: UInt32) -> List[UInt32]:
    return k.const_levels(_const_head(k, _head(k, v)))


def _lazy_delta_step(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    """`lazy_delta_reduction_step` on values."""
    var dt = _delta_index(k, tn)
    var ds = _delta_index(k, sn)
    if dt < 0 and ds < 0:
        return (RS_UNKNOWN, tn, sn)
    if dt >= 0 and ds < 0:
        var sn2 = _unfold_proj_app(k, sn)
        if sn2 != NONE:
            return _cont(k, tn, sn2)
        return _cont(k, _delta(k, tn), sn)
    if dt < 0 and ds >= 0:
        var tn2 = _unfold_proj_app(k, tn)
        if tn2 != NONE:
            return _cont(k, tn2, sn)
        return _cont(k, tn, _delta(k, sn))
    var htk = k.env.consts[dt].hint_kind
    var ht = k.env.consts[dt].hint_height
    var hsk = k.env.consts[ds].hint_kind
    var hs = k.env.consts[ds].hint_height
    if hint_lt(htk, ht, hsk, hs):
        return _cont(k, tn, _delta(k, sn))
    if hint_lt(hsk, hs, htk, ht):
        return _cont(k, _delta(k, tn), sn)
    if (
        k.vals.k(tn) == V_APP
        and k.vals.k(sn) == V_APP
        and dt == ds
        and htk == H_REGULAR
        and not k.vals.failure.contains(_failure_key(tn, sn))
    ):
        if levels_equiv_list(k, _levels(k, tn), _levels(k, sn)):
            if _args_defeq(k, tn, sn):
                return (RS_TRUE, tn, sn)
        k.vals.failure.put(_failure_key(tn, sn), 1)
    return _cont(k, _delta(k, tn), _delta(k, sn))


def _is_nat_zero(k: Kernel, v: UInt32) -> Bool:
    if k.vals.k(v) != V_ATOM:
        return False
    var e = k.vals.ga(v)
    if e == k.e_nat_zero:
        return True
    return k.exprs.kind[Int(e)] == E_NAT and k.nats[Int(k.exprs.ga(e))].is_zero()


def _nat_pred(mut k: Kernel, v: UInt32) -> UInt32:
    """`nat_succ_of` on values: the predecessor of a non-zero literal or of `Nat.succ n`."""
    if k.vals.k(v) == V_ATOM:
        var e = k.vals.ga(v)
        if k.exprs.kind[Int(e)] != E_NAT:
            return NONE
        var n = k.nat_val(e)
        if n.is_zero():
            return NONE
        return k.vals.atom(k.mk_nat(nat_sub(n, BigNat.from_u64(1))))
    if k.vals.k(v) == V_APP:
        var f = k.vals.ga(v)
        if k.vals.k(f) == V_ATOM and k.vals.ga(f) == k.e_nat_succ:
            return k.vals.gb(v)
    return NONE


def _offset(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    """`is_def_eq_offset` on values."""
    if not k.nat_validated:
        return LUNDEF
    if _is_nat_zero(k, t) and _is_nat_zero(k, s):
        return LTRUE
    var tp = _nat_pred(k, t)
    if tp == NONE:
        return LUNDEF
    var sp = _nat_pred(k, s)
    if sp == NONE:
        return LUNDEF
    return _lb(nbe_core(k, tp, sp))


def _lazy_delta(mut k: Kernel, tn0: UInt32, sn0: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    """`lazy_delta_reduction` on values."""
    var tn = tn0
    var sn = sn0
    var fuel = LAZY_DELTA_FUEL
    while True:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        var r = _offset(k, tn, sn)
        if r != LUNDEF:
            return (RS_TRUE if r == LTRUE else RS_FALSE, tn, sn)
        if (not k.vals.is_open(tn) and not k.vals.is_open(sn)) or k.eager_reduce:
            var tn2 = _reduce_nat(k, tn)
            if tn2 != NONE:
                return (RS_TRUE if nbe_core(k, tn2, sn) else RS_FALSE, tn2, sn)
            var sn2 = _reduce_nat(k, sn)
            if sn2 != NONE:
                return (RS_TRUE if nbe_core(k, tn, sn2) else RS_FALSE, tn, sn2)
        var step = _lazy_delta_step(k, tn, sn)
        if step[0] != RS_CONTINUE:
            return step
        tn = step[1]
        sn = step[2]


def _proj_core(mut k: Kernel, idx: Int, v: UInt32) raises -> UInt32:
    """`reduce_proj_core` on values: the field of a constructor application, without
    reducing it first."""
    var c = v
    if _expr_kind(k, c) == E_STR:
        c = nbe_whnf(k, nbe_eval(k, str_lit_to_ctor(k, k.vals.ga(c)), ENV_EMPTY))
    var args = List[UInt32]()
    var h = _const_head(k, _spine(k, c, args))
    if h == NONE:
        return NONE
    var ci = const_index(k, h)
    if ci < 0 or k.env.consts[ci].kind != C_CTOR:
        return NONE
    var n = k.env.consts[ci].num_params + idx
    return args[n] if n < len(args) else NONE


def _lazy_delta_proj(mut k: Kernel, t0: UInt32, s0: UInt32, idx: Int) raises -> Bool:
    """`lazy_delta_proj_reduction` on values."""
    var tn = t0
    var sn = s0
    var fuel = LAZY_DELTA_FUEL
    while True:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        var step = _lazy_delta_step(k, tn, sn)
        if step[0] == RS_CONTINUE:
            tn = step[1]
            sn = step[2]
            continue
        if step[0] == RS_TRUE:
            return True
        tn = step[1]
        sn = step[2]
        var tf = _proj_core(k, idx, tn)
        if tf != NONE:
            var sf = _proj_core(k, idx, sn)
            if sf != NONE:
                return nbe_core(k, tf, sf)
        return nbe_core(k, tn, sn)


def _app_congr(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """`is_def_eq_app` on values."""
    if k.vals.k(t) != V_APP or k.vals.k(s) != V_APP:
        return False
    var ta = List[UInt32]()
    var sa = List[UInt32]()
    var th = _spine(k, t, ta)
    var sh = _spine(k, s, sa)
    if len(ta) != len(sa):
        return False
    if not nbe_defeq(k, th, sh):
        return False
    for i in range(len(ta)):
        if not nbe_defeq(k, ta[i], sa[i]):
            return False
    return True


def _eta(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """`try_eta_expansion_core` on values: `t` is a lambda and `s` is not, so `s` is compared
    as `fun x => s x`."""
    if _binder_kind(k, t) != E_LAM or _binder_kind(k, s) == E_LAM:
        return False
    var sty = nbe_whnf(k, nbe_type(k, s))
    if _binder_kind(k, sty) != E_PI:
        return False
    var te = k.vals.ga(t)
    var tdom = nbe_eval(k, k.exprs.ga(te), k.vals.gb(t))
    var sdom = nbe_eval(k, k.exprs.ga(k.vals.ga(sty)), k.vals.gb(sty))
    if tdom != sdom and not nbe_defeq(k, tdom, sdom):
        return False
    var x = _new_local(k, sdom)
    return nbe_defeq(k, nbe_eval(k, k.exprs.gb(te), k.vals.push(k.vals.gb(t), x)), nbe_apply(k, s, x))


def nbe_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """`is_def_eq_core` on values."""
    _enter(k)
    var r = _core(k, t, s)
    k.vals.depth -= 1
    return r


def _core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    var q = _quick(k, t, s)
    if q != LUNDEF:
        return q == LTRUE
    var btrue = k.vals.atom(k.e_bool_true)
    if (not k.vals.is_open(t) or k.eager_reduce) and s == btrue:
        if nbe_whnf(k, t) == btrue:
            return True
    var tn = nbe_whnf_core(k, t, True)
    var sn = nbe_whnf_core(k, s, True)
    if tn != t or sn != s:
        var q2 = _quick(k, tn, sn)
        if q2 != LUNDEF:
            return q2 == LTRUE
    var pi = _proof_irrel(k, tn, sn)
    if pi != LUNDEF:
        return pi == LTRUE
    var ld = _lazy_delta(k, tn, sn)
    if ld[0] == RS_TRUE:
        return True
    if ld[0] == RS_FALSE:
        return False
    tn = ld[1]
    sn = ld[2]
    var tk = _expr_kind(k, tn)
    var sk = _expr_kind(k, sn)
    if tk == E_CONST and sk == E_CONST:
        var te = k.vals.ga(tn)
        var se = k.vals.ga(sn)
        if k.exprs.ga(te) == k.exprs.ga(se):
            if levels_equiv_list(k, k.const_levels(te), k.const_levels(se)):
                return True
    elif tk == E_FVAR and sk == E_FVAR:
        if tn == sn:
            return True
    elif k.vals.k(tn) == V_PROJ and k.vals.k(sn) == V_PROJ:
        var ti = k.exprs.gb(k.vals.ga(tn))
        if ti == k.exprs.gb(k.vals.ga(sn)):
            if _lazy_delta_proj(k, k.vals.gb(tn), k.vals.gb(sn), Int(ti)):
                return True
    var tnn = nbe_whnf_core(k, tn)
    var snn = nbe_whnf_core(k, sn)
    if tnn != tn or snn != sn:
        return nbe_core(k, tnn, snn)
    if _app_congr(k, tn, sn):
        return True
    if _eta(k, tn, sn) or _eta(k, sn, tn):
        return True
    # Structure eta, string literals and unit-like types need types and constructors of
    # expressions: read back and use the expression-level rules.
    var te2 = nbe_quote(k, tn, 0)
    var se2 = nbe_quote(k, sn, 0)
    if try_eta_struct_core(k, te2, se2) or try_eta_struct_core(k, se2, te2):
        return True
    var sl = try_string_lit_expansion(k, te2, se2)
    if sl != LUNDEF:
        return sl == LTRUE
    if is_def_eq_unit_like(k, te2, se2):
        return True
    return False


def nbe_defeq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """`is_def_eq` on values."""
    if t == s:
        return True
    var key = _failure_key(t, s)
    if k.vals.equal.contains(key):
        return True
    var r = nbe_core(k, t, s)
    if r:
        k.vals.equal.put(key, 1)
    return r


def nbe_is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    """Definitional equality of two expressions, decided on their values."""
    return nbe_defeq(k, nbe_eval(k, t, ENV_EMPTY), nbe_eval(k, s, ENV_EMPTY))


def nbe_check_defeq(mut k: Kernel, t: UInt32, s: UInt32, expected: Bool) raises:
    """--nbe-check: `expected` is the expression-level answer for `t` and `s`; the answer on
    values must be the same."""
    if k.vals.busy or k.exprs.lbr[Int(t)] > 0 or k.exprs.lbr[Int(s)] > 0:
        return
    k.vals.busy = True
    k.vals.fuel = SELFCHECK_FUEL
    k.vals.depth = 0
    k.vals.stack.clear()
    var got: Bool
    try:
        got = nbe_is_def_eq(k, t, s)
    except err:
        k.vals.busy = False
        var msg = String(err)
        if msg == NBE_FUEL:
            k.nbe_skipped += 1
            return
        if msg.startswith("DECLINE:"):
            k.nbe_declined += 1
            return
        raise Error("NBE: definitional equality check of " + pp(k, t, 200) + " and " + pp(k, s, 200) + " raised " + msg)
    k.vals.busy = False
    if got != expected:
        raise Error(
            "NBE: definitional equality of " + pp(k, t, 200) + " and " + pp(k, s, 200)
            + " is " + String(got) + " on values but " + String(expected) + " in the type checker"
        )
    k.nbe_defeq_checked += 1


def nbe_try_defeq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    """--nbe: decide `t` and `s` on values. LUNDEF when a value computation goes too deep, so
    the caller falls back to the expression-level check."""
    if k.vals.busy or k.exprs.lbr[Int(t)] > 0 or k.exprs.lbr[Int(s)] > 0:
        return LUNDEF
    # No value is live between outermost calls, so the store can be emptied here; this bounds
    # its size within a large declaration, at the cost of its caches.
    if k.vals.size() > VALUES_LIMIT:
        k.vals.clear()
    k.vals.busy = True
    k.vals.fuel = Int.MAX
    k.vals.depth = 0
    k.vals.stack.clear()
    var r: Bool
    try:
        r = nbe_is_def_eq(k, t, s)
    except err:
        k.vals.busy = False
        if String(err) == NBE_FUEL:
            k.nbe_fallbacks += 1
            return LUNDEF
        raise err^
    k.vals.busy = False
    return _lb(r)
