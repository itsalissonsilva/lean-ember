"""Normalization by evaluation, phase 1b (docs/NBE.md): weak head reduction on values.

`nbe_whnf_core` and `nbe_whnf` follow `whnf_core` and `whnf` in tc.mojo rule for rule and in
the same order, on values: beta is already done by evaluation, so these add iota (recursor
and quotient rules), projections of constructor applications, delta (unfolding a definition
by evaluating its body), the native Nat operations and, as in `whnf_core`, the definitions of
let-bound free variables. Rules that need the type of a term (K-like and structure-eta iota)
and the literal expansions read the value back, apply the expression-level function from
tc.mojo, and evaluate its result, until they move to values.

With --nbe-check, every result the expression-level `whnf` computes outside the check's own
fallbacks is compared with the readback of `nbe_whnf` (see `nbe_check_whnf`). The shared
expression-level functions (the fallbacks, literal expansions, Nat arithmetic, unfolding and
the derived recursor rules) give the same answer on both sides, so the check tests closures
against substitution, argument bookkeeping and rule order, not those functions.

tc.mojo imports `nbe_check_whnf` from this module and this module imports tc.mojo.
"""

from mojolean.store import NONE, E_FVAR, E_CONST, E_NAT, E_STR
from mojolean.env import C_CTOR, C_REC, C_QUOT
from mojolean.values import V_ATOM, V_APP, V_PROJ, ENV_EMPTY
from mojolean.kernel import Kernel
from mojolean.hashmap import EMPTY32
from mojolean.nbe import (
    nbe_eval,
    nbe_apply,
    nbe_quote,
    compare_nf,
    NF_DIFFER,
    NF_SAME_MODULO_LETS,
    NBE_FUEL,
    SELFCHECK_FUEL,
    MAX_DEPTH,
)
from mojolean.tc import (
    decline,
    const_index,
    is_non_rec_structure,
    to_ctor_when_k,
    to_ctor_when_struct,
    nat_lit_to_ctor,
    str_lit_to_ctor,
    nat_lit_ext,
    reduce_bin_nat,
    is_nat_bin_op,
    unfold_definition_core,
    WHNF_FUEL,
)
from mojolean.pp import pp
from mojolean.bignat import BigNat, nat_add


@always_inline
def _enter(mut k: Kernel) raises:
    """Charge one step and one level of recursion; running out raises NBE_FUEL, so a deep
    reduction is skipped before it can overflow the stack."""
    k.vals.fuel -= 1
    k.vals.depth += 1
    if k.vals.fuel < 0 or k.vals.depth > MAX_DEPTH:
        raise Error(NBE_FUEL)


@always_inline
def _head(k: Kernel, v: UInt32) -> UInt32:
    """The head of the application value `v`, without collecting its arguments."""
    var h = v
    while k.vals.k(h) == V_APP:
        h = k.vals.ga(h)
    return h


def _spine(k: Kernel, v: UInt32, mut args: List[UInt32]) -> UInt32:
    """The head of the application value `v`; its arguments go into `args`, first first."""
    var h = v
    while k.vals.k(h) == V_APP:
        args.append(k.vals.gb(h))
        h = k.vals.ga(h)
    args.reverse()
    return h


def _apply_range(mut k: Kernel, f: UInt32, args: List[UInt32], start: Int, end: Int) raises -> UInt32:
    var r = f
    for i in range(start, end):
        r = nbe_apply(k, r, args[i])
    return r


def _const_head(k: Kernel, h: UInt32) -> UInt32:
    """The constant expression of the head `h`, or NONE."""
    if k.vals.k(h) != V_ATOM:
        return NONE
    var e = k.vals.ga(h)
    return e if k.exprs.kind[Int(e)] == E_CONST else NONE


def _let_value(k: Kernel, v: UInt32) -> UInt32:
    """The definition of the let-bound free variable `v`, or NONE."""
    if k.vals.k(v) != V_ATOM:
        return NONE
    var e = k.vals.ga(v)
    if k.exprs.kind[Int(e)] != E_FVAR:
        return NONE
    return k.lc_value[Int(k.exprs.ga(e))]


def _is_ctor_app(k: Kernel, v: UInt32) -> Bool:
    var h = v
    while k.vals.k(h) == V_APP:
        h = k.vals.ga(h)
    var c = _const_head(k, h)
    if c == NONE:
        return False
    var i = const_index(k, c)
    return i >= 0 and k.env.consts[i].kind == C_CTOR


def _quot_reduce(mut k: Kernel, head: UInt32, args: List[UInt32]) raises -> UInt32:
    """`quot_reduce_rec` on values."""
    var fname = k.exprs.ga(head)
    var mk_pos: Int
    if fname == k.n_Quot_lift:
        mk_pos = 5
    elif fname == k.n_Quot_ind:
        mk_pos = 4
    else:
        return NONE
    var arg_pos = 3
    if mk_pos >= len(args):
        return NONE
    var mk = nbe_whnf(k, args[mk_pos])
    var mk_args = List[UInt32]()
    var mk_head = _spine(k, mk, mk_args)
    var c = _const_head(k, mk_head)
    if c == NONE or k.exprs.ga(c) != k.n_Quot_mk or len(mk_args) != 3:
        return NONE
    var r = nbe_apply(k, args[arg_pos], mk_args[2])
    return _apply_range(k, r, args, mk_pos + 1, len(args))


def _inductive_reduce(mut k: Kernel, head: UInt32, args: List[UInt32]) raises -> UInt32:
    """`inductive_reduce_rec` on values."""
    var ri = const_index(k, head)
    if ri < 0 or k.env.consts[ri].kind != C_REC:
        return NONE
    var nparams = k.env.consts[ri].num_params
    var nmotives = k.env.consts[ri].num_motives
    var nminors = k.env.consts[ri].num_minors
    var nindices = k.env.consts[ri].num_indices
    var major_idx = nparams + nmotives + nminors + nindices
    if major_idx >= len(args):
        return NONE
    var induct = k.env.consts[ri].induct
    var major = args[major_idx]
    if k.env.consts[ri].k:
        var me1 = nbe_quote(k, major, 0)
        var c1 = to_ctor_when_k(k, ri, me1)
        if c1 != me1:
            major = nbe_eval(k, c1, ENV_EMPTY)
    var m = nbe_whnf(k, major)
    var me = k.vals.ga(m) if k.vals.k(m) == V_ATOM else NONE
    if me != NONE and k.exprs.kind[Int(me)] == E_NAT:
        if not k.nat_validated:
            return NONE
        major = nbe_eval(k, nat_lit_to_ctor(k, me), ENV_EMPTY)
    elif me != NONE and k.exprs.kind[Int(me)] == E_STR:
        major = nbe_whnf(k, nbe_eval(k, str_lit_to_ctor(k, me), ENV_EMPTY))
    elif is_non_rec_structure(k, induct) and not _is_ctor_app(k, m):
        var me2 = nbe_quote(k, m, 0)
        var c2 = to_ctor_when_struct(k, induct, me2)
        major = m if c2 == me2 else nbe_eval(k, c2, ENV_EMPTY)
    else:
        major = m
    var major_args = List[UInt32]()
    var mc = _const_head(k, _spine(k, major, major_args))
    if mc == NONE:
        return NONE
    var cname = k.exprs.ga(mc)
    var rule = -1
    for i in range(len(k.env.consts[ri].rule_ctor)):
        if k.env.consts[ri].rule_ctor[i] == cname:
            rule = i
            break
    if rule < 0:
        return NONE
    var nfields = k.env.consts[ri].rule_nfields[rule]
    if nfields > len(major_args):
        return NONE
    # The value of the rule's right-hand side depends only on the rule and on the universe
    # levels, which the interned head constant carries.
    var rhs0 = k.env.consts[ri].rule_rhs[rule]
    var key = (UInt64(rhs0) << 32) | UInt64(head)
    var r = k.vals.rule_v.get(key)
    if r == EMPTY32:
        var ls = k.const_levels(head)
        var lparams = k.env.consts[ri].lparams.copy()
        if len(ls) != len(lparams):
            return NONE
        r = nbe_eval(k, k.instantiate_lparams(rhs0, lparams, ls), ENV_EMPTY)
        k.vals.rule_v.put(key, r)
    r = _apply_range(k, r, args, 0, nparams + nmotives + nminors)
    r = _apply_range(k, r, major_args, len(major_args) - nfields, len(major_args))
    return _apply_range(k, r, args, major_idx + 1, len(args))


def _proj_reduce(mut k: Kernel, shape: UInt32, s: UInt32, cheap: Bool = False) raises -> UInt32:
    """`reduce_proj` on values: the field of a constructor application."""
    var c = nbe_whnf_core(k, s, True) if cheap else nbe_whnf(k, s)
    if k.vals.k(c) == V_ATOM and k.exprs.kind[Int(k.vals.ga(c))] == E_STR:
        c = nbe_whnf(k, nbe_eval(k, str_lit_to_ctor(k, k.vals.ga(c)), ENV_EMPTY))
    var cargs = List[UInt32]()
    var ch = _const_head(k, _spine(k, c, cargs))
    if ch == NONE:
        return NONE
    var ci = const_index(k, ch)
    if ci < 0 or k.env.consts[ci].kind != C_CTOR:
        return NONE
    var n = k.env.consts[ci].num_params + Int(k.exprs.gb(shape))
    return cargs[n] if n < len(cargs) else NONE


def nbe_whnf_core(mut k: Kernel, v: UInt32, cheap: Bool = False) raises -> UInt32:
    """`whnf_core` on values: let-bound free variables, iota, quotients and projections.
    `cheap` is `cheap_proj`: a projection's structure is reduced by `whnf_core` instead of
    `whnf`. Both forms are deterministic, so each has its own memo."""
    var kind = k.vals.k(v)
    if kind == V_ATOM:
        var def_ = _let_value(k, v)
        return v if def_ == NONE else nbe_whnf_core(k, nbe_eval(k, def_, ENV_EMPTY), cheap)
    if kind != V_APP and kind != V_PROJ:
        return v
    var hit = k.vals.whnf_core_cheap_v.get(v) if cheap else k.vals.whnf_core_v.get(v)
    if hit != EMPTY32:
        return hit
    _enter(k)
    var r = v
    if kind == V_PROJ:
        var m = _proj_reduce(k, k.vals.ga(v), k.vals.gb(v), cheap)
        if m != NONE:
            r = nbe_whnf_core(k, m, cheap)
    else:
        # Collect the arguments only when a rule needs them.
        var h = _head(k, v)
        var h2 = nbe_whnf_core(k, h, cheap)
        if h2 != h:
            var args = List[UInt32]()
            _ = _spine(k, v, args)
            r = nbe_whnf_core(k, _apply_range(k, h2, args, 0, len(args)), cheap)
        else:
            var c = _const_head(k, h)
            var ci = -1 if c == NONE else const_index(k, c)
            if ci >= 0 and (k.env.consts[ci].kind == C_REC or k.env.consts[ci].kind == C_QUOT):
                var args = List[UInt32]()
                _ = _spine(k, v, args)
                var red = NONE
                if k.env.quot_init:
                    red = _quot_reduce(k, c, args)
                if red == NONE:
                    red = _inductive_reduce(k, c, args)
                if red != NONE:
                    r = nbe_whnf_core(k, red, cheap)
    k.vals.depth -= 1
    if cheap:
        k.vals.whnf_core_cheap_v.put(v, r)
    else:
        k.vals.whnf_core_v.put(v, r)
    return r


def _reduce_nat(mut k: Kernel, v: UInt32) raises -> UInt32:
    """`reduce_nat` on values: `Nat.succ` and the native binary operations on literals."""
    if not k.nat_validated or k.vals.k(v) != V_APP:
        return NONE
    var c = _const_head(k, _head(k, v))
    if c == NONE:
        return NONE
    if c != k.e_nat_succ and not is_nat_bin_op(k, k.exprs.ga(c)):
        return NONE
    var args = List[UInt32]()
    _ = _spine(k, v, args)
    if len(args) == 1 and c == k.e_nat_succ:
        var l = _nat_lit(k, args[0])
        if l == NONE:
            return NONE
        return k.vals.atom(k.mk_nat(nat_add(k.nat_val(l), BigNat.from_u64(1))))
    if len(args) == 2:
        var n = k.exprs.ga(c)
        if is_nat_bin_op(k, n) and k.exprs.gb(c) == 0 and k.native_nat_ops.get(n) != EMPTY32:
            var la = _nat_lit(k, args[0])
            if la == NONE:
                return NONE
            var lb = _nat_lit(k, args[1])
            if lb == NONE:
                return NONE
            var r = reduce_bin_nat(k, n, la, lb)
            return NONE if r == NONE else nbe_eval(k, r, ENV_EMPTY)
    return NONE


def _nat_lit(mut k: Kernel, v: UInt32) raises -> UInt32:
    """The Nat literal expression `v` reduces to, or NONE."""
    var w = nbe_whnf(k, v)
    if k.vals.k(w) != V_ATOM:
        return NONE
    return nat_lit_ext(k, k.vals.ga(w))


def nbe_whnf(mut k: Kernel, v: UInt32) raises -> UInt32:
    """`whnf` on values: `nbe_whnf_core`, the native Nat operations and delta."""
    var kind = k.vals.k(v)
    if kind != V_APP and kind != V_PROJ and kind != V_ATOM:
        return v
    if kind == V_ATOM and _const_head(k, v) == NONE and _let_value(k, v) == NONE:
        return v
    var hit = k.vals.whnf_v.get(v)
    if hit != EMPTY32:
        return hit
    _enter(k)
    var t = v
    var fuel = WHNF_FUEL
    while True:
        if fuel == 0:
            decline("whnf fuel exhausted")
        fuel -= 1
        t = nbe_whnf_core(k, t)
        var rn = _reduce_nat(k, t)
        if rn != NONE:
            t = rn
            break
        var u = _unfold(k, t)
        if u == NONE:
            break
        t = u
    k.vals.depth -= 1
    k.vals.whnf_v.put(v, t)
    return t


def _unfold(mut k: Kernel, v: UInt32) raises -> UInt32:
    """`unfold_definition` on values: evaluate the head constant's body, then apply it."""
    var c = _const_head(k, _head(k, v))
    if c == NONE:
        return NONE
    var body = unfold_definition_core(k, c)
    if body == NONE:
        return NONE
    var args = List[UInt32]()
    _ = _spine(k, v, args)
    return _apply_range(k, nbe_eval(k, body, ENV_EMPTY), args, 0, len(args))


def nbe_check_whnf(mut k: Kernel, e: UInt32, t: UInt32) raises:
    """--nbe-check: `t` is the expression-level `whnf` of `e`. Its normal form by
    substitution must equal the readback of `nbe_whnf` of `e`'s value. Not reentrant: the
    rules that fall back to tc.mojo call `whnf` again, which then skips the check."""
    if k.vals.busy or k.exprs.lbr[Int(e)] > 0:
        return
    k.vals.busy = True
    k.vals.fuel = SELFCHECK_FUEL
    k.vals.depth = 0
    k.vals.stack.clear()
    var q: UInt32
    var cmp: Int
    try:
        q = nbe_quote(k, nbe_whnf(k, nbe_eval(k, e, ENV_EMPTY)), 0)
        cmp = compare_nf(k, q, t)
    except err:
        k.vals.busy = False
        var msg = String(err)
        if msg == NBE_FUEL:
            k.nbe_skipped += 1
            return
        if msg.startswith("DECLINE:"):
            k.nbe_declined += 1
            return
        # Anything else is an internal error: a rejection here must not become a verdict.
        raise Error("NBE: whnf check of " + pp(k, e, 200) + " raised " + msg)
    k.vals.busy = False
    if cmp == NF_DIFFER:
        raise Error("NBE: whnf of " + pp(k, e, 200) + " reads back as " + pp(k, q, 200) + " but the type checker gives " + pp(k, t, 200))
    k.nbe_whnf_checked += 1
    if cmp == NF_SAME_MODULO_LETS:
        k.nbe_modulo_lets += 1
