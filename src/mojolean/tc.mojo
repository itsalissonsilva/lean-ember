"""The type checker: type inference, weak-head normalization and definitional equality.

This is a port of the reference algorithm as implemented by Lean4Lean
(Lean4Lean/TypeChecker.lean, Inductive/Reduce.lean, Quot.lean; Apache-2.0), itself a
port of the C++ kernel. Function names follow Lean4Lean so the two can be read side
by side.
"""

from mojolean.store import (
    NONE,
    E_BVAR,
    E_FVAR,
    E_SORT,
    E_CONST,
    E_APP,
    E_LAM,
    E_PI,
    E_LET,
    E_NAT,
    E_STR,
    E_PROJ,
    L_SUCC,
    L_MAX,
    L_IMAX,
)
from mojolean.env import (
    C_DEFN,
    C_INDUCT,
    C_CTOR,
    C_REC,
    H_OPAQUE,
    H_ABBREV,
    H_REGULAR,
    SAFE,
    UNSAFE,
    PARTIAL,
)
from mojolean.kernel import (
    Kernel,
    D_SAME,
    D_QUICK,
    D_BOOL_TRUE,
    D_QUICK_WHNF_CORE,
    D_PROOF_IRREL,
    D_LAZY_DELTA_TRUE,
    D_LAZY_DELTA_FALSE,
    D_CONST,
    D_FVAR,
    D_PROJ,
    D_RETRY_WHNF_CORE,
    D_APP,
    D_ETA,
    D_ETA_STRUCT,
    D_STRING_LIT,
    D_UNIT_LIKE,
    D_NOT_EQUAL,
)
from mojolean.pp import pp
from mojolean.hashmap import EMPTY32
from mojolean.bignat import (
    BigNat,
    nat_add,
    nat_sub,
    nat_mul,
    nat_div,
    nat_mod,
    nat_gcd,
    nat_pow,
    nat_land,
    nat_lor,
    nat_xor,
    nat_shl,
    nat_shr,
    nat_cmp,
)

comptime LFALSE: Int = 0
comptime LTRUE: Int = 1
comptime LUNDEF: Int = 2

comptime RS_CONTINUE: Int = 0
comptime RS_UNKNOWN: Int = 1
comptime RS_TRUE: Int = 2
comptime RS_FALSE: Int = 3

comptime WHNF_FUEL: Int = 1 << 30
comptime LAZY_DELTA_FUEL: Int = 1 << 30
# steps of one `attempt`, and of the failed ones of a kind in a declaration
comptime ATTEMPT_STEPS: Int = 256
comptime WASTED_STEPS: Int = 4096
# kinds of `attempt`, each with its own count of failed steps
comptime A_NAT_OP: Int = 0
comptime A_BRANCH: Int = 1
comptime A_PROJ: Int = 2


def reject(msg: String) raises:
    raise Error("REJECT: " + msg)


def decline(msg: String) raises:
    raise Error("DECLINE: " + msg)


def _lb(b: Bool) -> Int:
    return LTRUE if b else LFALSE


# ---------------------------------------------------------------------------
# small helpers
# ---------------------------------------------------------------------------


def const_index(k: Kernel, e: UInt32) -> Int:
    """Environment index of the constant at the head position `e` (must be a const), or -1."""
    if k.exprs.k(e) != E_CONST:
        return -1
    return k.env.find(k.exprs.ga(e))


def cheap_beta_reduce(mut k: Kernel, e: UInt32) -> UInt32:
    if k.exprs.k(e) != E_APP:
        return e
    var head = k.exprs.app_fn(e)
    if k.exprs.k(head) != E_LAM:
        return e
    var args = k.exprs.app_args(e)
    var i = 0
    var f = head
    while i < len(args) and k.exprs.k(f) == E_LAM:
        f = k.exprs.gb(f)
        i += 1
    if not k.exprs.has_loose(f):
        return k.exprs.mk_app_range(f, args, i, len(args))
    if k.exprs.k(f) == E_BVAR:
        var n = Int(k.exprs.ga(f))
        return k.exprs.mk_app_range(args[i - n - 1], args, i, len(args))
    return e


def sort_level(k: Kernel, e: UInt32) -> UInt32:
    return k.exprs.ga(e)


def is_non_rec_structure(k: Kernel, name: UInt32) -> Bool:
    var i = k.env.find(name)
    if i < 0:
        return False
    ref ci = k.env.consts[i]
    if k.lean_438_rules:
        return ci.kind == C_INDUCT and ci.has_eta
    return ci.kind == C_INDUCT and not ci.is_rec and len(ci.ctors) == 1 and ci.num_indices == 0


# ---------------------------------------------------------------------------
# ensure helpers
# ---------------------------------------------------------------------------


def ensure_sort(mut k: Kernel, e: UInt32, s: UInt32) raises -> UInt32:
    if k.exprs.k(e) == E_SORT:
        return e
    var r = whnf(k, e)
    if k.exprs.k(r) == E_SORT:
        return r
    reject("type expected")
    return r


def ensure_pi(mut k: Kernel, e: UInt32, s: UInt32) raises -> UInt32:
    if k.exprs.k(e) == E_PI:
        return e
    var r = whnf(k, e)
    if k.exprs.k(r) == E_PI:
        return r
    reject("function expected")
    return r


def ensure_type(mut k: Kernel, e: UInt32) raises -> UInt32:
    return ensure_sort(k, infer(k, e, True), e)


def get_sort_level(mut k: Kernel, e: UInt32) raises -> UInt32:
    var s = ensure_sort(k, infer(k, e, True), e)
    return sort_level(k, s)


def is_prop(mut k: Kernel, e: UInt32) raises -> Bool:
    return k.levels.is_always_zero(get_sort_level(k, e))


# ---------------------------------------------------------------------------
# type inference
# ---------------------------------------------------------------------------


def infer_constant(mut k: Kernel, e: UInt32, infer_only: Bool) raises -> UInt32:
    var name = k.exprs.ga(e)
    var idx = k.env.find(name)
    if idx < 0:
        reject("unknown constant '" + k.name_str(name) + "'")
    var ll = k.exprs.gb(e)
    var nl = k.lls.size(ll)
    if len(k.env.consts[idx].lparams) != nl:
        reject("incorrect number of universe levels for '" + k.name_str(name) + "'")
    if not infer_only:
        if k.env.consts[idx].safety == UNSAFE and k.safety != UNSAFE:
            reject("invalid declaration, it uses unsafe declaration '" + k.name_str(name) + "'")
        if k.env.consts[idx].kind == C_DEFN and k.env.consts[idx].safety == PARTIAL and k.safety == SAFE:
            reject("invalid declaration, safe declaration must not contain partial declaration '" + k.name_str(name) + "'")
        for i in range(nl):
            if not k.level_params_ok(k.lls.at(ll, i)):
                reject("invalid reference to undefined universe level parameter")
    var t = k.env.consts[idx].type
    if nl == 0 or not k.exprs.has_lparam(t):
        return t
    return k.instantiate_lparams(t, k.env.consts[idx].lparams.copy(), k.const_levels(e))


def infer_lambda(mut k: Kernel, e: UInt32, infer_only: Bool) raises -> UInt32:
    var fvars = List[UInt32]()
    return infer_lambda_in(k, e, fvars, infer_only)


def infer_lambda_in(mut k: Kernel, e: UInt32, mut fvars: List[UInt32], infer_only: Bool) raises -> UInt32:
    """Open a lambda in the caller's substitution and close only its own binders."""
    var start = len(fvars)
    var cur = e
    while k.exprs.k(cur) == E_LAM:
        var d = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        if not infer_only:
            _ = ensure_sort(k, infer(k, d, infer_only), d)
        fvars.append(k.mk_local(d))
        cur = k.exprs.gb(cur)
    var r = NONE
    if not infer_only and k.exprs.k(cur) == E_APP and k.exprs.has_loose(cur):
        r = check_open_app(k, cur, fvars)
    if r == NONE:
        r = infer(k, k.exprs.instantiate_rev(cur, fvars), infer_only)
    r = cheap_beta_reduce(k, r)
    if start == 0:
        return k.mk_pi_fvars(fvars, r)
    var own = List[UInt32](capacity=len(fvars) - start)
    for i in range(start, len(fvars)):
        own.append(fvars[i])
    fvars.shrink(start)
    return k.mk_pi_fvars(own, r)


def check_open_app(mut k: Kernel, e: UInt32, mut fvars: List[UInt32]) raises -> UInt32:
    """Keep an open lambda as a closure when a function only needs its type.

    A closed prefix can use ordinary inference. Check the entire suffix for
    dependencies before descending, so fallback never rechecks a nested lambda.
    Sharing here is local to this binder context. Open ids cannot key infer_c.
    """
    var arg = k.exprs.gb(e)
    if k.exprs.k(arg) != E_LAM or not k.exprs.has_loose(arg):
        return NONE
    var f = k.exprs.ga(e)
    var n = 1
    while k.exprs.k(f) == E_APP and k.exprs.gb(f) == arg:
        n += 1
        f = k.exprs.ga(f)
    if k.exprs.has_loose(f):
        return NONE
    var t = infer(k, f, False)
    var result = t
    for _ in range(n):
        if k.exprs.k(result) != E_PI or k.exprs.has_loose(k.exprs.gb(result)):
            return NONE
        result = k.exprs.gb(result)
    var actual = infer_lambda_in(k, arg, fvars, False)
    for _ in range(n):
        check_arg_type(k, arg, k.exprs.ga(t), actual)
        t = k.exprs.gb(t)
    return result


def infer_pi(mut k: Kernel, e: UInt32, infer_only: Bool) raises -> UInt32:
    var fvars = List[UInt32]()
    var us = List[UInt32]()
    var cur = e
    while k.exprs.k(cur) == E_PI:
        var d = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        var t1 = ensure_sort(k, infer(k, d, infer_only), d)
        us.append(sort_level(k, t1))
        fvars.append(k.mk_local(d))
        cur = k.exprs.gb(cur)
    var body = k.exprs.instantiate_rev(cur, fvars)
    var s = ensure_sort(k, infer(k, body, infer_only), body)
    var lvl = sort_level(k, s)
    var i = len(us) - 1
    while i >= 0:
        lvl = k.levels.imax_simp(us[i], lvl)
        i -= 1
    return k.mk_sort(lvl)


def infer_app(mut k: Kernel, e: UInt32) raises -> UInt32:
    comptime width = 8
    var args = Array[UInt32, width](fill=0)
    var start = width
    var f = e
    while start > 0 and k.exprs.k(f) == E_APP:
        start -= 1
        args[start] = k.exprs.gb(f)
        f = k.exprs.ga(f)
    if k.exprs.k(f) == E_APP:
        var full = k.exprs.app_args(e)
        return infer_spine(k, e, k.exprs.app_fn(f), Span(full))
    return infer_spine(k, e, f, Span(args)[start:])


def infer_spine(mut k: Kernel, e: UInt32, f: UInt32, args: Span[UInt32, _]) raises -> UInt32:
    var ftype = infer(k, f, True)
    var j = 0
    for i in range(len(args)):
        if k.exprs.k(ftype) == E_PI:
            ftype = k.exprs.gb(ftype)
        else:
            var inst = k.exprs.instantiate_rev_span(ftype, args[j:i])
            charge_instantiation(k, ftype)
            ftype = ensure_pi(k, inst, e)
            ftype = k.exprs.gb(ftype)
            j = i
    var type = k.exprs.instantiate_rev_span(ftype, args[j:])
    charge_instantiation(k, ftype)
    return type


def check_arg(mut k: Kernel, a: UInt32, dtype: UInt32) raises:
    var atype = infer(k, a, False)
    check_arg_type(k, a, dtype, atype)


def check_arg_type(mut k: Kernel, a: UInt32, dtype: UInt32, atype: UInt32) raises:
    if dtype == atype:
        k.count_defeq()
        k.settled(D_SAME)
        return
    var ok: Bool
    if k.is_app_of_arity(a, k.n_eagerReduce, 2):
        var saved = k.eager_reduce
        k.eager_reduce = True
        ok = is_def_eq(k, dtype, atype)
        k.eager_reduce = saved
    else:
        ok = is_def_eq(k, dtype, atype)
    if not ok:
        reject(
            "application type mismatch: argument "
            + pp(k, a, 300)
            + " has type "
            + pp(k, atype, 400)
            + " but is expected to have type "
            + pp(k, dtype, 400)
        )


def check_app(mut k: Kernel, e: UInt32) raises -> UInt32:
    """Check arguments in order, substituting only the domain needed at each step.

    A Pi body and the arguments so far represent the remaining type. Materialize it
    when a reduction is needed to expose the next Pi, or when returning the result.
    Bound each group so shared prefixes of long spines still get cached by infer.
    """
    comptime width = 8
    var args = Array[UInt32, width](fill=0)
    var start = width
    var f = e
    var t: UInt32
    while True:
        start -= 1
        args[start] = k.exprs.gb(f)
        f = k.exprs.ga(f)
        if start == 0 or k.exprs.k(f) != E_APP:
            t = infer(k, f, False)
            break
        t = k.checked_type(f)
        if t != EMPTY32:
            break
    var base = start
    for i in range(start, width):
        if k.exprs.k(t) != E_PI:
            t = k.exprs.instantiate_rev_span(t, Span(args)[base:i])
            t = ensure_pi(k, t, e)
            base = i
        var domain = k.exprs.instantiate_rev_span(k.exprs.ga(t), Span(args)[base:i])
        check_arg(k, args[i], domain)
        t = k.exprs.gb(t)
    return k.exprs.instantiate_rev_span(t, Span(args)[base:width])


def infer_let(mut k: Kernel, e: UInt32, infer_only: Bool) raises -> UInt32:
    var fvars = List[UInt32]()
    var cur = e
    while k.exprs.k(cur) == E_LET:
        var t = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        var v = k.exprs.instantiate_rev(k.exprs.gb(cur), fvars)
        if not infer_only:
            _ = ensure_sort(k, infer(k, t, infer_only), t)
            var vt = infer(k, v, infer_only)
            if not is_def_eq(k, vt, t):
                reject("let value type mismatch")
        fvars.append(k.mk_local(t, v))
        cur = k.exprs.gc(cur)
    var r = infer(k, k.exprs.instantiate_rev(cur, fvars), infer_only)
    r = cheap_beta_reduce(k, r)
    return k.mk_pi_fvars(fvars, r)


def infer_proj(mut k: Kernel, e: UInt32, stype: UInt32) raises -> UInt32:
    var sname = k.exprs.ga(e)
    var idx = Int(k.exprs.gb(e))
    var struct_e = k.exprs.gc(e)
    var type = whnf(k, stype)
    var I = k.exprs.app_fn(type)
    var args = k.exprs.app_args(type)
    if k.exprs.k(I) != E_CONST or k.exprs.ga(I) != sname:
        reject("invalid projection: structure type mismatch")
    var ind_idx = k.env.find(sname)
    if ind_idx < 0:
        reject("invalid projection: not a structure")
    ref ind = k.env.consts[ind_idx]
    if ind.kind != C_INDUCT or len(ind.ctors) != 1:
        reject("invalid projection: not a structure")
    if k.lean_438_rules and not ind.has_projections:
        reject("invalid projection: inductive type does not have projections")
    var nparams = ind.num_params
    if len(args) != nparams + ind.num_indices:
        reject("invalid projection: wrong number of arguments")
    var ci = k.env.find(ind.ctors[0])
    if ci < 0:
        reject("invalid projection: unknown constructor")
    var ilevels = k.const_levels(I)
    var clparams = k.env.consts[ci].lparams.copy()
    var r = k.instantiate_lparams(k.env.consts[ci].type, clparams, ilevels)
    for i in range(nparams):
        r = whnf(k, r)
        if k.exprs.k(r) != E_PI:
            reject("invalid projection")
        var body = k.exprs.gb(r)
        r = k.exprs.instantiate1(body, args[i])
        charge_instantiation(k, body)
    # As in Lean4Lean's inferProj, inspect skipped field domains only when
    # the remaining constructor type has loose bound variables.
    var maybe_prop = not k.lean_438_rules and not k.levels.is_not_zero(get_sort_level(k, type))
    for i in range(idx):
        r = whnf(k, r)
        if k.exprs.k(r) != E_PI:
            reject("invalid projection: index out of range")
        var dom = k.exprs.ga(r)
        var body = k.exprs.gb(r)
        if k.exprs.has_loose(body):
            if maybe_prop and not is_prop(k, dom):
                reject("invalid projection: dependent data field of a proposition")
            r = k.exprs.instantiate1(body, k.exprs.proj(sname, UInt32(i), struct_e))
            charge_instantiation(k, body)
        else:
            r = body
    r = whnf(k, r)
    if k.exprs.k(r) != E_PI:
        reject("invalid projection: index out of range")
    var dom = k.exprs.ga(r)
    if maybe_prop and not is_prop(k, dom):
        reject("invalid projection: data field of a proposition")
    return dom


def infer(mut k: Kernel, e: UInt32, infer_only: Bool) raises -> UInt32:
    k.count_infer()
    if k.exprs.has_loose(e):
        reject("type checker does not support loose bound variables")
    if infer_only:
        var hit = k.infer_i.get(e)
        if hit != EMPTY32:
            return hit
        # Checking establishes a type that reduction can reuse. The reverse
        # direction would skip argument, safety and universe checks.
        hit = k.checked_type(e)
        if hit != EMPTY32:
            return hit
    else:
        var hit = k.checked_type(e)
        if hit != EMPTY32:
            return hit
    var kind = k.exprs.k(e)
    var r: UInt32
    if kind == E_FVAR:
        r = k.fvar_type(e)
    elif kind == E_SORT:
        var l = k.exprs.ga(e)
        if not infer_only and not k.level_params_ok(l):
            reject("invalid reference to undefined universe level parameter")
        r = k.mk_sort(k.levels.succ(l))
    elif kind == E_CONST:
        r = infer_constant(k, e, infer_only)
    elif kind == E_APP:
        if infer_only:
            r = infer_app(k, e)
        else:
            r = check_app(k, e)
    elif kind == E_LAM:
        r = infer_lambda(k, e, infer_only)
    elif kind == E_PI:
        r = infer_pi(k, e, infer_only)
    elif kind == E_LET:
        r = infer_let(k, e, infer_only)
    elif kind == E_NAT:
        if not infer_only and not k.nat_validated:
            reject("Nat literal used without a validated Nat declaration")
        r = k.e_nat
    elif kind == E_STR:
        # As Lean4Lean: both are checked primitives (primitives.mojo), so the literal stands for
        # `String.ofList [Char.ofNat c, ...]`, a well-typed term of type `String`.
        if not infer_only and not (k.env.contains(k.n_Char_ofNat) and k.env.contains(k.n_String_ofList)):
            reject("String literal used without Char.ofNat and String.ofList in the environment")
        r = k.mk_const(k.n_String, List[UInt32]())
    elif kind == E_PROJ:
        var st = infer(k, k.exprs.gc(e), infer_only)
        r = infer_proj(k, e, st)
    else:
        reject("unexpected expression")
        r = e
    if infer_only:
        k.infer_i.put(e, r)
    else:
        k.infer_c.put(e, r)
        k.remember_type(e, r)
    return r


# ---------------------------------------------------------------------------
# literals
# ---------------------------------------------------------------------------


def nat_lit_ext(mut k: Kernel, e: UInt32) -> UInt32:
    """`e` as a Nat literal expression if it is one (or `Nat.zero`), else NONE."""
    if e == k.e_nat_zero:
        return k.mk_nat(BigNat.zero())
    if k.exprs.k(e) == E_NAT:
        return e
    return NONE


def nat_lit_pred(mut k: Kernel, v: BigNat) raises -> UInt32:
    """The literal `v - 1`, for `v > 0`. In an `attempt` its size counts as steps."""
    if k.attempting:
        k.charge(v.bit_length() // 64)
    return k.mk_nat(nat_sub(v, BigNat.from_u64(1)))


def nat_lit_to_ctor(mut k: Kernel, e: UInt32) raises -> UInt32:
    var v = k.nat_val(e)
    if v.is_zero():
        return k.e_nat_zero
    return k.exprs.app(k.e_nat_succ, nat_lit_pred(k, v))


def string_ctor_name(k: Kernel) -> UInt32:
    """The head a string literal expands to: `String.ofList`, as in the C++ kernel and Lean4Lean.
    Only its checked definition can be in the environment (primitives.mojo)."""
    if k.env.contains(k.n_String_ofList):
        return k.n_String_ofList
    return NONE


def str_lit_to_ctor(mut k: Kernel, e: UInt32) raises -> UInt32:
    var mk = string_ctor_name(k)
    if mk == NONE:
        decline("String literal without String.ofList in the environment")
    var s = k.str_at(k.exprs.ga(e))
    # the expansion makes four nodes per character; one step per 8 bytes bounds it like
    # `_nat_op_cost` bounds Nat work
    if k.bounded():
        k.charge(min(s.byte_length() // 8 + 1, k.step_limit + 1))
    var no_levels = List[UInt32]()
    var lz = List[UInt32]()
    lz.append(0)
    var char_e = k.mk_const(k.n_Char, no_levels)
    var nil = k.exprs.app(k.mk_const(k.n_List_nil, lz), char_e)
    var cons = k.exprs.app(k.mk_const(k.n_List_cons, lz), char_e)
    var of_nat = k.mk_const(k.n_Char_ofNat, no_levels)
    var cps = List[UInt32]()
    for cp in s.codepoints():
        cps.append(UInt32(Int(cp)))
    var r = nil
    var i = len(cps) - 1
    while i >= 0:
        var ch = k.exprs.app(of_nat, k.mk_nat(BigNat.from_u64(UInt64(cps[i]))))
        r = k.exprs.app(k.exprs.app(cons, ch), r)
        i -= 1
    return k.exprs.app(k.mk_const(mk, no_levels), r)


# ---------------------------------------------------------------------------
# recursor and quotient reduction
# ---------------------------------------------------------------------------


def is_constructor_app(k: Kernel, e: UInt32) -> Bool:
    var f = k.exprs.app_fn(e)
    var i = const_index(k, f)
    return i >= 0 and k.env.consts[i].kind == C_CTOR


def to_ctor_when_k(mut k: Kernel, rec_idx: Int, e: UInt32) raises -> UInt32:
    var app_type = whnf(k, infer(k, e, True))
    var I = k.exprs.app_fn(app_type)
    if k.exprs.k(I) != E_CONST or k.exprs.ga(I) != k.env.consts[rec_idx].induct:
        return e
    var ind_idx = k.env.find(k.exprs.ga(I))
    if ind_idx < 0:
        return e
    ref ind = k.env.consts[ind_idx]
    if len(ind.ctors) == 0:
        return e
    var ctor = ind.ctors[0]
    var args = k.exprs.app_args(app_type)
    var nparams = k.env.consts[rec_idx].num_params
    if nparams > len(args):
        return e
    var c = k.mk_const(ctor, k.const_levels(I))
    var new_app = k.exprs.mk_app_range(c, args, 0, nparams)
    if not is_def_eq(k, app_type, infer(k, new_app, True)):
        return e
    return new_app


def expand_eta_struct(mut k: Kernel, etype: UInt32, e: UInt32) -> UInt32:
    var I = k.exprs.app_fn(etype)
    var args = k.exprs.app_args(etype)
    var ind_idx = const_index(k, I)
    if ind_idx < 0:
        return e
    ref ind = k.env.consts[ind_idx]
    if len(ind.ctors) == 0:
        return e
    var ctor = ind.ctors[0]
    var ci = k.env.find(ctor)
    if ci < 0:
        return e
    ref ctor_info = k.env.consts[ci]
    var nparams = ctor_info.num_params
    var nfields = ctor_info.num_fields
    var r = k.exprs.mk_app_range(k.mk_const(ctor, k.const_levels(I)), args, 0, min(nparams, len(args)))
    var iname = k.exprs.ga(I)
    for i in range(nfields):
        r = k.exprs.app(r, k.exprs.proj(iname, UInt32(i), e))
    return r


def to_ctor_when_struct(mut k: Kernel, induct: UInt32, e: UInt32) raises -> UInt32:
    if not is_non_rec_structure(k, induct) or is_constructor_app(k, e):
        return e
    var etype = whnf(k, infer(k, e, True))
    if not k.is_const_of(k.exprs.app_fn(etype), induct):
        return e
    if k.lean_438_rules:
        return expand_eta_struct(k, etype, e)
    var s = whnf(k, infer(k, etype, True))
    if k.exprs.k(s) != E_SORT or not k.levels.is_not_zero(sort_level(k, s)):
        return e
    return expand_eta_struct(k, etype, e)


def inductive_reduce_rec(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    var ri = const_index(k, f)
    if ri < 0 or k.env.consts[ri].kind != C_REC:
        return NONE
    if k.lean_438_rules:
        if len(k.env.consts[ri].rule_ctor) == 0:
            return NONE
        var induct = k.env.find(k.env.consts[ri].induct)
        if induct < 0 or not k.env.consts[induct].has_large_elim:
            return NONE
    var rec_args = k.exprs.app_args(e)
    var nparams = k.env.consts[ri].num_params
    var nmotives = k.env.consts[ri].num_motives
    var nminors = k.env.consts[ri].num_minors
    var nindices = k.env.consts[ri].num_indices
    var major_idx = nparams + nmotives + nminors + nindices
    if major_idx >= len(rec_args):
        return NONE
    var major = rec_args[major_idx]
    if k.env.consts[ri].k:
        major = to_ctor_when_k(k, ri, major)
    var m = major
    if not k.lean_438_rules or not is_prop(k, infer(k, major, True)):
        m = whnf(k, major)
    var mk = k.exprs.k(m)
    if mk == E_NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, m)
    elif mk == E_STR:
        major = whnf(k, str_lit_to_ctor(k, m))
    else:
        major = to_ctor_when_struct(k, k.env.consts[ri].induct, m)
    var mf = k.exprs.app_fn(major)
    if k.exprs.k(mf) != E_CONST:
        return NONE
    var cname = k.exprs.ga(mf)
    var rule = -1
    for i in range(len(k.env.consts[ri].rule_ctor)):
        if k.env.consts[ri].rule_ctor[i] == cname:
            rule = i
            break
    if rule < 0:
        return NONE
    var major_args = k.exprs.app_args(major)
    var nfields = k.env.consts[ri].rule_nfields[rule]
    if nfields > len(major_args):
        return NONE
    var ls = k.const_levels(f)
    var lparams = k.env.consts[ri].lparams.copy()
    if len(ls) != len(lparams):
        return NONE
    var rhs = k.instantiate_lparams(k.env.consts[ri].rule_rhs[rule], lparams, ls)
    rhs = k.exprs.mk_app_range(rhs, rec_args, 0, nparams + nmotives + nminors)
    rhs = k.exprs.mk_app_range(rhs, major_args, len(major_args) - nfields, len(major_args))
    if major_idx + 1 < len(rec_args):
        rhs = k.exprs.mk_app_range(rhs, rec_args, major_idx + 1, len(rec_args))
    return rhs


def quot_reduce_rec(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    if k.exprs.k(f) != E_CONST:
        return NONE
    var fname = k.exprs.ga(f)
    var mk_pos: Int
    var arg_pos: Int
    if fname == k.n_Quot_lift:
        mk_pos = 5
        arg_pos = 3
    elif fname == k.n_Quot_ind:
        mk_pos = 4
        arg_pos = 3
    else:
        return NONE
    var args = k.exprs.app_args(e)
    if mk_pos >= len(args):
        return NONE
    var mk = whnf(k, args[mk_pos])
    if not k.is_app_of_arity(mk, k.n_Quot_mk, 3):
        return NONE
    var r = k.exprs.app(args[arg_pos], k.exprs.gb(mk))
    var elim_arity = mk_pos + 1
    if elim_arity < len(args):
        r = k.exprs.mk_app_range(r, args, elim_arity, len(args))
    return r


def reduce_recursor(mut k: Kernel, e: UInt32) raises -> UInt32:
    if k.env.quot_init:
        var r = quot_reduce_rec(k, e)
        if r != NONE:
            return r
    return inductive_reduce_rec(k, e)


# ---------------------------------------------------------------------------
# weak-head normalization
# ---------------------------------------------------------------------------


def reduce_proj_core(mut k: Kernel, sname: UInt32, idx: Int, struct_e: UInt32) raises -> UInt32:
    var c = struct_e
    if k.exprs.k(c) == E_STR:
        c = whnf(k, str_lit_to_ctor(k, c))
    var mk = k.exprs.app_fn(c)
    var ci = const_index(k, mk)
    if ci < 0 or k.env.consts[ci].kind != C_CTOR:
        return NONE
    if k.env.consts[ci].induct != sname:
        return NONE
    var n = k.env.consts[ci].num_params + idx
    var skip = k.exprs.app_nargs(c) - 1 - n
    if skip >= 0:
        for _ in range(skip):
            c = k.exprs.ga(c)
        return k.exprs.gb(c)
    return NONE


def reduce_proj(mut k: Kernel, sname: UInt32, idx: Int, struct_e: UInt32, cheap_proj: Bool) raises -> UInt32:
    var c: UInt32
    if cheap_proj:
        c = whnf_core(k, struct_e, cheap_proj)
    else:
        c = whnf(k, struct_e)
    return reduce_proj_core(k, sname, idx, c)


def charge_instantiation(mut k: Kernel, body: UInt32) raises:
    """In an `attempt`, count the terms that an instantiation of `body` has just visited, which
    may all exist already, or those created since the last step if they are more."""
    if k.attempting and k.exprs.has_loose(body):
        var size = k.exprs.size()
        k.charge(max(k.exprs.inst_map.count, size - k.counted_size) // 16)
        k.counted_size = size


def apply_lambda(mut k: Kernel, f: UInt32, args: Span[UInt32, _]) raises -> UInt32:
    """Consume the leading lambdas and reapply any remaining arguments."""
    var m = 0
    var body = f
    while m < len(args) and k.exprs.k(body) == E_LAM:
        body = k.exprs.gb(body)
        m += 1
    var inst = k.exprs.instantiate_rev_span(body, args[:m])
    charge_instantiation(k, body)
    for i in range(m, len(args)):
        inst = k.exprs.app(inst, args[i])
    return inst


def apply_spine(mut k: Kernel, f: UInt32, e: UInt32) raises -> UInt32:
    """Apply the reduced head to the arguments of e, borrowing short spines."""
    comptime width = 8
    var args = Array[UInt32, width](fill=0)
    var start = width
    var cur = e
    while start > 0 and k.exprs.k(cur) == E_APP:
        start -= 1
        args[start] = k.exprs.gb(cur)
        cur = k.exprs.ga(cur)
    if k.exprs.k(cur) == E_APP:
        var full = k.exprs.app_args(e)
        return apply_lambda(k, f, Span(full))
    return apply_lambda(k, f, Span(args)[start:])


def whnf_core(mut k: Kernel, e: UInt32, cheap_proj: Bool = False) raises -> UInt32:
    k.count_whnf_core()
    k.tick()
    var kind = k.exprs.k(e)
    if kind == E_FVAR:
        var v = k.fvar_value(e)
        if v == NONE:
            return e
        return whnf_core(k, v, cheap_proj)
    if kind != E_APP and kind != E_LET and kind != E_PROJ:
        return e
    var hit = k.whnf_core_c.get(e)
    if hit != EMPTY32:
        return hit
    var r: UInt32
    if kind == E_APP:
        var f0 = k.exprs.app_fn(e)
        var f = f0 if k.exprs.k(f0) == E_CONST else whnf_core(k, f0, cheap_proj)
        if k.exprs.k(f) == E_LAM:
            r = whnf_core(k, apply_spine(k, f, e), cheap_proj)
        elif f == f0:
            var red = reduce_recursor(k, e)
            if red != NONE:
                r = whnf_core(k, red, cheap_proj)
            else:
                r = e
        else:
            r = whnf_core(k, apply_spine(k, f, e), cheap_proj)
    elif kind == E_LET:
        var body = k.exprs.instantiate1(k.exprs.gc(e), k.exprs.gb(e))
        charge_instantiation(k, k.exprs.gc(e))
        r = whnf_core(k, body, cheap_proj)
    else:
        var m = reduce_proj(k, k.exprs.ga(e), Int(k.exprs.gb(e)), k.exprs.gc(e), cheap_proj)
        if m != NONE:
            r = whnf_core(k, m, cheap_proj)
        else:
            r = e
    if not cheap_proj:
        k.whnf_core_c.put(e, r)
    return r


def delta_index(k: Kernel, e: UInt32) -> Int:
    """Environment index if the head of `e` is an unfoldable constant with the right
    number of universe arguments, else -1."""
    var f = k.exprs.app_fn(e)
    var i = const_index(k, f)
    if i < 0 or not k.env.consts[i].has_delta():
        return -1
    if k.lls.size(k.exprs.gb(f)) != len(k.env.consts[i].lparams):
        return -1
    return i


def unfold_definition_core(mut k: Kernel, e: UInt32) -> UInt32:
    if k.exprs.k(e) != E_CONST:
        return NONE
    var i = delta_index(k, e)
    if i < 0:
        return NONE
    var nl = k.lls.size(k.exprs.gb(e))
    if nl == 0:
        return k.env.consts[i].value
    var hit = k.unfold_c.get(e)
    if hit != EMPTY32:
        return hit
    var lparams = k.env.consts[i].lparams.copy()
    var r = k.instantiate_lparams(k.env.consts[i].value, lparams, k.const_levels(e))
    k.unfold_c.put(e, r)
    return r


def reduce_cases_on(mut k: Kernel, e: UInt32) raises -> UInt32:
    """The branch a `casesOn` application takes when its major premise is a constructor or a Nat
    literal, else NONE. The same term as unfolding `casesOn` and reducing its recursor, without
    building the recursor's minor premises and induction hypotheses."""
    var i = delta_index(k, e)
    if i < 0 or k.env.consts[i].cases_rec < 0:
        return NONE
    var arity = k.env.consts[i].cases_arity
    var n = k.exprs.app_nargs(e)
    if n < arity:
        return NONE
    var args = k.exprs.app_args(e)
    var major = whnf(k, args[k.env.consts[i].cases_major])
    if k.exprs.k(major) == E_NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, major)
    var c = k.exprs.app_fn(major)
    if k.exprs.k(c) != E_CONST:
        return NONE
    ref rec = k.env.consts[k.env.consts[i].cases_rec]
    for j in range(len(rec.rule_ctor)):
        if rec.rule_ctor[j] != k.exprs.ga(c):
            continue
        var nf = rec.rule_nfields[j]
        var fields = k.exprs.app_args(major)
        if len(fields) < nf:
            return NONE
        var minor = args[k.env.consts[i].cases_minors[j]]
        var rest = List[UInt32](capacity=nf + n - arity)
        for q in range(len(fields) - nf, len(fields)):
            rest.append(fields[q])
        for q in range(arity, n):
            rest.append(args[q])
        return apply_lambda(k, minor, Span(rest))
    return NONE


def unfold_definition(mut k: Kernel, e: UInt32) raises -> UInt32:
    if k.exprs.k(e) == E_APP:
        var branch = reduce_cases_on(k, e)
        if branch != NONE:
            return branch
        var f0 = k.exprs.app_fn(e)
        var f = unfold_definition_core(k, f0)
        if f == NONE:
            return NONE
        # Both callers continue with whnf_core. Consume a leading lambda now
        # to avoid interning the intermediate application and unpacking it again.
        return apply_spine(k, f, e)
    return unfold_definition_core(k, e)


def _bool_expr(k: Kernel, b: Bool) -> UInt32:
    return k.e_bool_true if b else k.e_bool_false


def _mul_capped(a: Int, b: Int, cap: Int) -> Int:
    if a != 0 and b > cap // a:
        return cap
    return min(a * b, cap)


def _nat_op_cost(k: Kernel, op: UInt32, x: BigNat, y: BigNat) -> Int:
    """The work of a native Nat operation in 64-bit limb steps, capped just past the bound."""
    var cap = k.step_limit + 1
    var la = x.bit_length() // 64 + 1
    var lb = y.bit_length() // 64 + 1
    if op == k.n_Nat_mul or op == k.n_Nat_div or op == k.n_Nat_mod:
        return _mul_capped(la, lb, cap)
    if op == k.n_Nat_gcd:
        return _mul_capped(la + lb, la + lb, cap)
    if op == k.n_Nat_pow:
        if x.bit_length() <= 1:
            return min(la + lb, cap)
        if not y.fits_u64() or y.to_u64() > UInt64(cap * 64):
            return cap
        var r = _mul_capped(x.bit_length(), Int(y.to_u64()), cap * 64) // 64 + 1
        return _mul_capped(r, r, cap)
    if op == k.n_Nat_shiftLeft:
        if not y.fits_u64() or y.to_u64() > UInt64(cap * 64):
            return cap
        return min(la + Int(y.to_u64()) // 64 + 1, cap)
    return min(la + lb, cap)


def reduce_bin_nat(mut k: Kernel, op: UInt32, a: UInt32, b: UInt32) raises -> UInt32:
    var la = nat_lit_ext(k, whnf(k, a))
    if la == NONE:
        return NONE
    var lb = nat_lit_ext(k, whnf(k, b))
    if lb == NONE:
        return NONE
    var x = k.nat_val(la)
    var y = k.nat_val(lb)
    # One step can do arbitrary work on large literals: under a step limit, the
    # work is charged in 64-bit limbs (a product for multiplication and division).
    if k.bounded():
        k.charge(_nat_op_cost(k, op, x, y))
    if op == k.n_Nat_add:
        return k.mk_nat(nat_add(x, y))
    if op == k.n_Nat_sub:
        return k.mk_nat(nat_sub(x, y))
    if op == k.n_Nat_mul:
        return k.mk_nat(nat_mul(x, y))
    if op == k.n_Nat_div:
        return k.mk_nat(nat_div(x, y))
    if op == k.n_Nat_mod:
        return k.mk_nat(nat_mod(x, y))
    if op == k.n_Nat_gcd:
        return k.mk_nat(nat_gcd(x, y))
    if op == k.n_Nat_beq:
        return _bool_expr(k, nat_cmp(x, y) == 0)
    if op == k.n_Nat_ble:
        return _bool_expr(k, nat_cmp(x, y) <= 0)
    if op == k.n_Nat_land:
        return k.mk_nat(nat_land(x, y))
    if op == k.n_Nat_lor:
        return k.mk_nat(nat_lor(x, y))
    if op == k.n_Nat_xor:
        return k.mk_nat(nat_xor(x, y))
    if op == k.n_Nat_pow:
        if not y.fits_u64() or y.to_u64() > 0xFFFFFFFF:
            decline("Nat.pow exponent does not fit in 32 bits")
        if x.bit_length() > 1 and UInt64(x.bit_length()) * y.to_u64() > (1 << 30):
            decline("Nat.pow result too large")
        return k.mk_nat(nat_pow(x, y.to_u64()))
    if op == k.n_Nat_shiftLeft:
        if x.is_zero():
            return k.mk_nat(BigNat.zero())
        if not y.fits_u64() or y.to_u64() > (1 << 30):
            decline("Nat.shiftLeft amount too large")
        return k.mk_nat(nat_shl(x, Int(y.to_u64())))
    if op == k.n_Nat_shiftRight:
        if not y.fits_u64() or y.to_u64() > (1 << 40):
            return k.mk_nat(BigNat.zero())
        return k.mk_nat(nat_shr(x, Int(y.to_u64())))
    return NONE


def is_nat_bin_op(k: Kernel, n: UInt32) -> Bool:
    return (
        n == k.n_Nat_add
        or n == k.n_Nat_sub
        or n == k.n_Nat_mul
        or n == k.n_Nat_div
        or n == k.n_Nat_mod
        or n == k.n_Nat_gcd
        or n == k.n_Nat_beq
        or n == k.n_Nat_ble
        or n == k.n_Nat_land
        or n == k.n_Nat_lor
        or n == k.n_Nat_xor
        or n == k.n_Nat_pow
        or n == k.n_Nat_shiftLeft
        or n == k.n_Nat_shiftRight
    )


def reduce_nat(mut k: Kernel, e: UInt32) raises -> UInt32:
    if not k.nat_validated or k.exprs.k(e) != E_APP:
        return NONE
    var nargs = k.exprs.app_nargs(e)
    if nargs == 1:
        var f = k.exprs.ga(e)
        if f == k.e_nat_succ:
            var l = nat_lit_ext(k, whnf(k, k.exprs.gb(e)))
            if l == NONE:
                return NONE
            return k.mk_nat(nat_add(k.nat_val(l), BigNat.from_u64(1)))
    elif nargs == 2:
        var fa = k.exprs.ga(e)
        var f = k.exprs.ga(fa)
        if k.exprs.k(f) != E_CONST:
            return NONE
        var n = k.exprs.ga(f)
        if is_nat_bin_op(k, n) and k.exprs.gb(f) == 0 and k.native_nat_op(n):
            return reduce_bin_nat(k, n, k.exprs.gb(fa), k.exprs.gb(e))
    return NONE


def whnf(mut k: Kernel, e: UInt32) raises -> UInt32:
    k.count_whnf()
    var kind = k.exprs.k(e)
    if kind == E_BVAR or kind == E_SORT or kind == E_PI or kind == E_NAT or kind == E_STR:
        return e
    if kind == E_FVAR and k.fvar_value(e) == NONE:
        return e
    var hit = k.whnf_c.get(e)
    if hit != EMPTY32:
        return hit
    var t = e
    var fuel = WHNF_FUEL
    while True:
        if fuel == 0:
            decline("whnf fuel exhausted")
        fuel -= 1
        t = whnf_core(k, t)
        var rn = reduce_nat(k, t)
        if rn != NONE:
            t = rn
            break
        var u = unfold_definition(k, t)
        if u == NONE:
            break
        t = u
    k.whnf_c.put(e, t)
    return t


# ---------------------------------------------------------------------------
# definitional equality
# ---------------------------------------------------------------------------


def _eqv_find(mut k: Kernel, x: UInt32) -> UInt32:
    var r = x
    while True:
        var p = k.eqv.get(r)
        if p == EMPTY32 or p == r:
            break
        r = p
    # path compression
    var c = x
    while c != r:
        var p = k.eqv.get(c)
        if p == EMPTY32:
            break
        k.eqv.put(c, r)
        c = p
    return r


def eqv_is_equiv(mut k: Kernel, t: UInt32, s: UInt32) -> Bool:
    if t == s:
        return True
    return _eqv_find(k, t) == _eqv_find(k, s)


def eqv_add(mut k: Kernel, t: UInt32, s: UInt32):
    var rt = _eqv_find(k, t)
    var rs = _eqv_find(k, s)
    if rt != rs:
        k.eqv.put(rt, rs)


def is_def_eq_binding(mut k: Kernel, t0: UInt32, s0: UInt32, bkind: UInt8) raises -> Bool:
    var subst = List[UInt32]()
    var t = t0
    var s = s0
    while k.exprs.k(t) == bkind and k.exprs.k(s) == bkind:
        var tdom = k.exprs.ga(t)
        var sdom = k.exprs.ga(s)
        var stype = NONE
        if tdom != sdom:
            stype = k.exprs.instantiate_rev(sdom, subst)
            var ttype = k.exprs.instantiate_rev(tdom, subst)
            if not is_def_eq(k, ttype, stype):
                return False
        var tb = k.exprs.gb(t)
        var sb = k.exprs.gb(s)
        if k.exprs.has_loose(tb) or k.exprs.has_loose(sb):
            if stype == NONE:
                stype = k.exprs.instantiate_rev(sdom, subst)
            subst.append(k.mk_local(stype))
        else:
            subst.append(k.e_prop)
        t = tb
        s = sb
    return is_def_eq(k, k.exprs.instantiate_rev(t, subst), k.exprs.instantiate_rev(s, subst))


def quick_is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    if eqv_is_equiv(k, t, s):
        return LTRUE
    var tk = k.exprs.k(t)
    var sk = k.exprs.k(s)
    if tk == E_LAM and sk == E_LAM:
        return _lb(is_def_eq_binding(k, t, s, E_LAM))
    if tk == E_PI and sk == E_PI:
        return _lb(is_def_eq_binding(k, t, s, E_PI))
    if tk == E_SORT and sk == E_SORT:
        return _lb(levels_equiv(k, k.exprs.ga(t), k.exprs.ga(s)))
    if (tk == E_NAT and sk == E_NAT) or (tk == E_STR and sk == E_STR):
        return _lb(t == s)
    return LUNDEF


def is_def_eq_args(mut k: Kernel, t0: UInt32, s0: UInt32) raises -> Bool:
    var t = t0
    var s = s0
    while k.exprs.k(t) == E_APP and k.exprs.k(s) == E_APP:
        if not is_def_eq(k, k.exprs.gb(t), k.exprs.gb(s)):
            return False
        t = k.exprs.ga(t)
        s = k.exprs.ga(s)
    return k.exprs.k(t) != E_APP and k.exprs.k(s) != E_APP


def _levels_equiv_in_attempt(mut k: Kernel, x: UInt32, y: UInt32) raises -> Bool:
    """`LevelStore.is_equiv`, counting 16 visited levels as a step. It walks both levels as trees:
    once to normalize them, and in `leq` for two cases per parameter on the right of an `imax`,
    which it visits twice."""
    var todo: List[UInt32] = [x, y]
    var visits = 0
    while len(todo) > 0 and visits <= 16 * ATTEMPT_STEPS:
        var l = todo.pop()
        visits += 1
        var kind = k.levels.kind[Int(l)]
        if kind == L_SUCC or kind == L_MAX or kind == L_IMAX:
            todo.append(k.levels.ga(l))
        if kind == L_MAX or kind == L_IMAX:
            todo.append(k.levels.gb(l))
        if kind == L_IMAX:
            todo.append(k.levels.gb(l))
    if len(todo) > 0:
        k.charge(ATTEMPT_STEPS + 1)
    k.charge(visits // 16)
    if k.levels.normalize(x) == k.levels.normalize(y):
        return True
    var split = List[UInt32]()
    k.levels._collect_imax_params(x, False, split)
    k.levels._collect_imax_params(y, False, split)
    k.charge((visits << min(len(split), 16)) // 16)
    return k.levels.is_equiv(x, y)


def levels_equiv(mut k: Kernel, x: UInt32, y: UInt32) raises -> Bool:
    if k.attempting and x != y:
        return _levels_equiv_in_attempt(k, x, y)
    return k.levels.is_equiv(x, y)


def levels_equiv_list(mut k: Kernel, a: List[UInt32], b: List[UInt32]) raises -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if not levels_equiv(k, a[i], b[i]):
            return False
    return True


def const_levels_equiv(mut k: Kernel, a: UInt32, b: UInt32) raises -> Bool:
    """Compare interned level lists directly without allocating copies."""
    var x = k.exprs.gb(a)
    var y = k.exprs.gb(b)
    if x == y:
        return True
    if k.lls.size(x) != k.lls.size(y):
        return False
    for i in range(k.lls.size(x)):
        if not levels_equiv(k, k.lls.at(x, i), k.lls.at(y, i)):
            return False
    return True


def try_eta_expansion_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    if k.exprs.k(t) == E_LAM and k.exprs.k(s) != E_LAM:
        var stype = whnf(k, infer(k, s, True))
        if k.exprs.k(stype) != E_PI:
            return False
        var body = k.exprs.app(s, k.exprs.bvar(0))
        return is_def_eq(k, t, k.exprs.lam(k.exprs.ga(stype), body))
    if k.lean_438_rules:
        var f = k.exprs.app_fn(s)
        var ri = const_index(k, f)
        if ri >= 0 and k.env.consts[ri].kind == C_REC and len(k.env.consts[ri].rule_ctor) != 0:
            var major_idx = k.env.consts[ri].num_params + k.env.consts[ri].num_motives + k.env.consts[ri].num_minors + k.env.consts[ri].num_indices
            var nargs = k.exprs.app_nargs(s)
            if nargs <= major_idx and (k.env.consts[ri].k or is_non_rec_structure(k, k.env.consts[ri].induct)):
                var stype = whnf(k, infer(k, s, True))
                var locals = List[UInt32]()
                for _ in range(major_idx + 1 - nargs):
                    if k.exprs.k(stype) != E_PI:
                        return False
                    var x = k.mk_local(k.exprs.ga(stype))
                    locals.append(x)
                    stype = whnf(k, k.exprs.instantiate1(k.exprs.gb(stype), x))
                var reduced = inductive_reduce_rec(k, k.exprs.mk_apps(s, locals))
                if reduced != NONE:
                    return is_def_eq(k, t, k.mk_lam_fvars(locals, reduced))
    return False


def try_eta_struct_core(mut k: Kernel, var t: UInt32, var s: UInt32) raises -> Bool:
    var f = k.exprs.app_fn(s)
    var ci = const_index(k, f)
    if ci < 0 or k.env.consts[ci].kind != C_CTOR:
        return False
    var nparams = k.env.consts[ci].num_params
    var nfields = k.env.consts[ci].num_fields
    var induct = k.env.consts[ci].induct
    var nargs = k.exprs.app_nargs(s)
    if nargs > nparams + nfields or (not k.lean_438_rules and nargs != nparams + nfields):
        return False
    if nargs < nparams + nfields:
        if not is_non_rec_structure(k, induct):
            return False
        var stype = infer(k, s, True)
        if not is_def_eq(k, infer(k, t, True), stype):
            return False
        for _ in range(nargs, nparams + nfields):
            stype = whnf(k, stype)
            if k.exprs.k(stype) != E_PI:
                return False
            var x = k.mk_local(k.exprs.ga(stype))
            stype = k.exprs.instantiate1(k.exprs.gb(stype), x)
            t = k.exprs.app(t, x)
            s = k.exprs.app(s, x)
    if not is_non_rec_structure(k, induct):
        return False
    if not is_def_eq(k, infer(k, t, True), infer(k, s, True)):
        return False
    var args = k.exprs.app_args(s)
    for i in range(nparams, len(args)):
        if not is_def_eq(k, k.exprs.proj(induct, UInt32(i - nparams), t), args[i]):
            return False
    return True


def is_def_eq_app(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    if k.exprs.k(t) != E_APP or k.exprs.k(s) != E_APP:
        return False
    if k.exprs.app_nargs(t) != k.exprs.app_nargs(s):
        return False
    if not is_def_eq(k, k.exprs.app_fn(t), k.exprs.app_fn(s)):
        return False
    var ta = k.exprs.app_args(t)
    var sa = k.exprs.app_args(s)
    for i in range(len(ta)):
        if not is_def_eq(k, ta[i], sa[i]):
            return False
    return True


def is_def_eq_proof_irrel(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    var ttype = infer(k, t, True)
    if not is_prop(k, ttype):
        return LUNDEF
    return _lb(is_def_eq(k, ttype, infer(k, s, True)))


# what failed for a pair in `failure`: comparing the arguments, or also the branches taken, which
# an attempt does not try
comptime F_ARGS: UInt32 = 1
comptime F_ALL: UInt32 = 2


def _failure_key(t: UInt32, s: UInt32) -> UInt64:
    if t <= s:
        return (UInt64(t) << 32) | UInt64(s)
    return (UInt64(s) << 32) | UInt64(t)


def try_unfold_proj_app(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    if k.exprs.k(f) != E_PROJ:
        return NONE
    var r = whnf_core(k, e)
    return r if r != e else NONE


def hint_lt(hk1: UInt8, h1: UInt32, hk2: UInt8, h2: UInt32) -> Bool:
    """ReducibilityHints.lt' (lean4#2750)."""
    if hk2 == H_OPAQUE:
        return False
    if hk1 == H_ABBREV:
        return False
    if hk1 == H_OPAQUE:
        return True
    if hk2 == H_ABBREV:
        return True
    return h1 < h2


def _delta(mut k: Kernel, e: UInt32) raises -> UInt32:
    return whnf_core(k, unfold_definition(k, e), True)


def _cont(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    var r = quick_is_def_eq(k, tn, sn)
    if r == LUNDEF:
        return (RS_CONTINUE, tn, sn)
    if r == LTRUE:
        return (RS_TRUE, tn, sn)
    return (RS_FALSE, tn, sn)


def has_argument(k: Kernel, var app: UInt32, target: UInt32) -> Bool:
    while k.exprs.k(app) == E_APP:
        if k.exprs.gb(app) == target:
            return True
        app = k.exprs.ga(app)
    return False


def attempt[
    kind: Int, f: def(mut k: Kernel, tn: UInt32, sn: UInt32) thin raises -> Bool
](mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Bool:
    """Run `f`, which may find that two terms agree without some costly work, for a bounded number
    of steps; the terms it creates count too. False decides nothing: the caller goes on as if it
    had not tried. After enough steps in vain, the declaration stops trying attempts of that
    `kind`. Within another attempt only Nat operations are tried: the rest would use up its
    steps."""
    if k.wasted_steps[kind] >= WASTED_STEPS or (k.attempting and kind != A_NAT_OP):
        return False
    var nested = k.attempting
    if not nested:
        k.counted_size = k.exprs.size()
    k.attempting = True
    var limit = k.step_limit
    var eager = k.eager_reduce
    var start = k.steps
    k.step_limit = min(limit, start + ATTEMPT_STEPS)
    var agree = False
    try:
        agree = f(k, tn, sn)
    except err:
        k.eager_reduce = eager
        if k.steps > k.step_limit:
            if k.step_limit == limit:
                k.attempting = nested
                raise err^
            k.steps = k.step_limit  # an operation too large to start is charged all at once
    k.step_limit = limit
    k.attempting = nested
    if not agree and not nested:  # an outer attempt counts these steps itself
        k.wasted_steps[kind] += k.steps - start
    return agree


def take_branch(mut k: Kernel, e0: UInt32) raises -> UInt32:
    """Unfold `e0` while it is a match. Only for `attempt`: a large match counts as more steps."""
    var e = e0
    while True:
        var i = delta_index(k, e)
        if i < 0 or k.env.consts[i].match_size == 0:
            return e
        k.charge(k.env.consts[i].match_size // 16)
        e = _delta(k, e)


def _may_be_decided(k: Kernel, var e: UInt32, mut visits: Int) -> Bool:
    """Whether `e` is a match that may be worth unfolding: with local variables, only if an
    argument is a constant constructor (`true`), or a match of this kind."""
    var i = delta_index(k, e)
    if i < 0 or k.env.consts[i].match_size == 0:
        return False
    if not k.exprs.has_fvar(e):
        return True
    while k.exprs.k(e) == E_APP and visits > 0:
        visits -= 1
        var a = k.exprs.gb(e)
        if (k.exprs.k(a) == E_CONST and is_constructor_app(k, a)) or _may_be_decided(k, a, visits):
            return True
        e = k.exprs.ga(e)
    return False


def may_be_decided(k: Kernel, e: UInt32) -> Bool:
    var visits = 64
    return _may_be_decided(k, e, visits)


def take_same_branch(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Bool:
    var branch = take_branch(k, tn)
    return branch != tn and branch == take_branch(k, sn)


def branch_is(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Bool:
    return take_branch(k, tn) == sn


def may_take(k: Kernel, app: UInt32, target: UInt32) -> Bool:
    """Whether `app` is a match with a branch `fun _ => target`."""
    var e = app
    while k.exprs.k(e) == E_APP:
        var a = k.exprs.gb(e)
        if k.exprs.k(a) == E_LAM and k.exprs.gb(a) == target:
            return may_be_decided(k, app)
        e = k.exprs.ga(e)
    return False


def lazy_delta_reduction_step(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    var dt = delta_index(k, tn)
    var ds = delta_index(k, sn)
    if dt < 0 and ds < 0:
        return (RS_UNKNOWN, tn, sn)
    if dt >= 0 and ds < 0:
        var sn2 = try_unfold_proj_app(k, sn)
        if sn2 != NONE:
            return _cont(k, tn, sn2)
        return _cont(k, _delta(k, tn), sn)
    if dt < 0 and ds >= 0:
        var tn2 = try_unfold_proj_app(k, tn)
        if tn2 != NONE:
            return _cont(k, tn2, sn)
        return _cont(k, tn, _delta(k, sn))
    var htk = k.env.consts[dt].hint_kind
    var ht = k.env.consts[dt].hint_height
    var hsk = k.env.consts[ds].hint_kind
    var hs = k.env.consts[ds].hint_height
    if may_take(k, tn, sn) and attempt[A_BRANCH, branch_is](k, tn, sn):
        return (RS_TRUE, tn, sn)
    if may_take(k, sn, tn) and attempt[A_BRANCH, branch_is](k, sn, tn):
        return (RS_TRUE, tn, sn)
    # Reducing an enclosing application can expose the other side unchanged,
    # for example when the selected branch of a conditional is the target.
    if hint_lt(htk, ht, hsk, hs):
        if has_argument(k, tn, sn):
            return _cont(k, _delta(k, tn), sn)
        return _cont(k, tn, _delta(k, sn))
    if hint_lt(hsk, hs, htk, ht):
        if has_argument(k, sn, tn):
            return _cont(k, tn, _delta(k, sn))
        return _cont(k, _delta(k, tn), sn)
    var failed = k.failure.get(_failure_key(tn, sn))
    if (
        k.exprs.k(tn) == E_APP
        and k.exprs.k(sn) == E_APP
        and dt == ds
        and htk == H_REGULAR
        # A constant function may discard a costly argument. The hint only
        # changes the order of reduction. Both unfolded results must agree.
        and not k.env.consts[dt].unfold_first
        and failed != F_ALL
    ):
        # Calls whose matches are decided may agree without comparing the arguments they discard.
        if may_be_decided(k, tn) and attempt[A_BRANCH, take_same_branch](k, tn, sn):
            return (RS_TRUE, tn, sn)
        if failed != F_ARGS and const_levels_equiv(k, k.exprs.app_fn(tn), k.exprs.app_fn(sn)):
            if is_def_eq_args(k, tn, sn):
                return (RS_TRUE, tn, sn)
        k.failure.put(_failure_key(tn, sn), F_ARGS if k.attempting else F_ALL)
    return _cont(k, _delta(k, tn), _delta(k, sn))


def is_nat_zero(k: Kernel, t: UInt32) -> Bool:
    if t == k.e_nat_zero:
        return True
    return k.exprs.k(t) == E_NAT and k.nat_is_zero(k.exprs.ga(t))


def nat_succ_of(mut k: Kernel, t: UInt32) raises -> UInt32:
    if k.exprs.k(t) == E_NAT:
        var v = k.nat_val(t)
        if v.is_zero():
            return NONE
        return nat_lit_pred(k, v)
    if k.exprs.k(t) == E_APP and k.exprs.ga(t) == k.e_nat_succ:
        return k.exprs.gb(t)
    return NONE


def is_def_eq_offset(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    if not k.nat_validated:
        return LUNDEF
    if is_nat_zero(k, t) and is_nat_zero(k, s):
        return LTRUE
    var tp = nat_succ_of(k, t)
    if tp == NONE:
        return LUNDEF
    var sp = nat_succ_of(k, s)
    if sp == NONE:
        return LUNDEF
    return _lb(is_def_eq_core(k, tp, sp))


def _is_native_nat_op_app(k: Kernel, e: UInt32) -> Bool:
    if not k.nat_validated or k.exprs.k(e) != E_APP or k.exprs.app_nargs(e) != 2:
        return False
    var f = k.exprs.app_fn(e)
    return k.exprs.k(f) == E_CONST and is_nat_bin_op(k, k.exprs.ga(f)) and k.native_nat_op(k.exprs.ga(f))


def agree_unevaluated(mut k: Kernel, tn0: UInt32, sn0: UInt32) raises -> Bool:
    """Whether unfolding the side that is not a native Nat operation leads to a call to the same
    operation with equal operands. Evaluating it may be slow."""
    var tn = tn0
    var sn = sn0
    while True:
        var top = _is_native_nat_op_app(k, tn)
        var sop = _is_native_nat_op_app(k, sn)
        if top and sop:
            return k.exprs.app_fn(tn) == k.exprs.app_fn(sn) and is_def_eq_args(k, tn, sn)
        if top == sop:
            return False
        var other = sn if top else tn
        other = _delta(k, other) if delta_index(k, other) >= 0 else try_unfold_proj_app(k, other)
        if other == NONE:
            return False
        if top:
            sn = other
        else:
            tn = other


def lazy_delta_reduction(mut k: Kernel, tn0: UInt32, sn0: UInt32) raises -> Tuple[Int, UInt32, UInt32]:
    var tn = tn0
    var sn = sn0
    var fuel = LAZY_DELTA_FUEL
    var tried = False
    while True:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        var r = is_def_eq_offset(k, tn, sn)
        if r != LUNDEF:
            return (RS_TRUE if r == LTRUE else RS_FALSE, tn, sn)
        var closed = not k.exprs.has_fvar(tn) and not k.exprs.has_fvar(sn)
        if closed and not tried and (_is_native_nat_op_app(k, tn) or _is_native_nat_op_app(k, sn)):
            tried = True
            if attempt[A_NAT_OP, agree_unevaluated](k, tn, sn):
                return (RS_TRUE, tn, sn)
        if closed or k.eager_reduce:
            var tn2 = reduce_nat(k, tn)
            if tn2 != NONE:
                return (RS_TRUE if is_def_eq_core(k, tn2, sn) else RS_FALSE, tn2, sn)
            var sn2 = reduce_nat(k, sn)
            if sn2 != NONE:
                return (RS_TRUE if is_def_eq_core(k, tn, sn2) else RS_FALSE, tn, sn2)
        var step = lazy_delta_reduction_step(k, tn, sn)
        if step[0] != RS_CONTINUE:
            return step
        tn = step[1]
        sn = step[2]


def lazy_delta_proj_reduction(mut k: Kernel, t0: UInt32, s0: UInt32, sname: UInt32, idx: Int) raises -> Bool:
    var tn = t0
    var sn = s0
    var fuel = LAZY_DELTA_FUEL
    while True:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        var step = lazy_delta_reduction_step(k, tn, sn)
        if step[0] == RS_CONTINUE:
            tn = step[1]
            sn = step[2]
            continue
        if step[0] == RS_TRUE:
            return True
        tn = step[1]
        sn = step[2]
        var tf = reduce_proj_core(k, sname, idx, tn)
        if tf != NONE:
            var sf = reduce_proj_core(k, sname, idx, sn)
            if sf != NONE:
                return is_def_eq_core(k, tf, sf)
        return is_def_eq_core(k, tn, sn)


def try_string_lit_expansion_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    if k.exprs.k(t) != E_STR or k.exprs.k(s) != E_APP:
        return LUNDEF
    var mk = string_ctor_name(k)
    if mk == NONE or not k.is_const_of(k.exprs.ga(s), mk):
        return LUNDEF
    return _lb(is_def_eq_core(k, str_lit_to_ctor(k, t), s))


def try_string_lit_expansion(mut k: Kernel, t: UInt32, s: UInt32) raises -> Int:
    var r = try_string_lit_expansion_core(k, t, s)
    if r != LUNDEF:
        return r
    return try_string_lit_expansion_core(k, s, t)


def _is_unit_like(mut k: Kernel, type: UInt32) raises -> Bool:
    """Whether all values of `type` are equal. Remembered per declaration: nested structures ask
    about the same field type once for each path that leads to it."""
    var hit = k.unit_like_c.get(type)
    if hit != EMPTY32:
        return hit == 1
    var r = _is_unit_like_core(k, type)
    k.unit_like_c.put(type, UInt32(1) if r else UInt32(0))
    return r


def _is_unit_like_core(mut k: Kernel, var type: UInt32) raises -> Bool:
    type = whnf(k, type)
    while k.exprs.k(type) == E_PI:
        var x = k.mk_local(k.exprs.ga(type))
        type = whnf(k, k.exprs.instantiate1(k.exprs.gb(type), x))
    var I = k.exprs.app_fn(type)
    var ii = const_index(k, I)
    if ii < 0 or k.env.consts[ii].kind != C_INDUCT or not k.env.consts[ii].has_eta:
        return False
    var ci = k.env.find(k.env.consts[ii].ctors[0])
    if ci < 0:
        return False
    var lparams = k.env.consts[ci].lparams.copy()
    var ctype = k.instantiate_lparams(k.env.consts[ci].type, lparams, k.const_levels(I))
    var params = k.exprs.app_args(type)
    if len(params) != k.env.consts[ci].num_params:
        return False
    for i in range(len(params)):
        if k.exprs.k(ctype) != E_PI:
            return False
        ctype = k.exprs.instantiate1(k.exprs.gb(ctype), params[i])
    while k.exprs.k(ctype) == E_PI:
        var domain = k.exprs.ga(ctype)
        if not is_prop(k, domain) and not _is_unit_like(k, domain):
            return False
        var field = k.mk_local(domain)
        ctype = whnf(k, k.exprs.instantiate1(k.exprs.gb(ctype), field))
    return True


def is_def_eq_unit_like(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    var ttype = whnf(k, infer(k, t, True))
    if k.lean_438_rules:
        return _is_unit_like(k, ttype) and is_def_eq_core(k, ttype, infer(k, s, True))
    var I = k.exprs.app_fn(ttype)
    var ind_idx = const_index(k, I)
    if ind_idx < 0:
        return False
    ref ind = k.env.consts[ind_idx]
    if ind.kind != C_INDUCT:
        return False
    if ind.is_rec or len(ind.ctors) != 1 or ind.num_indices != 0:
        return False
    var ci = k.env.find(ind.ctors[0])
    if ci < 0 or k.env.consts[ci].num_fields != 0:
        return False
    return is_def_eq_core(k, ttype, infer(k, s, True))


def _same_projection(k: Kernel, t: UInt32, s: UInt32) -> Bool:
    var f = k.exprs.app_fn(t)
    var g = k.exprs.app_fn(s)
    return (
        k.exprs.k(f) == E_PROJ
        and k.exprs.k(g) == E_PROJ
        and k.exprs.ga(f) == k.exprs.ga(g)
        and k.exprs.gb(f) == k.exprs.gb(g)
        and k.exprs.app_nargs(t) == k.exprs.app_nargs(s)
    )


def agree_unprojected(mut k: Kernel, tn: UInt32, sn: UInt32) raises -> Bool:
    """Whether `s.i a` and `t.i b`, the same projection, have equal structures and arguments."""
    var f = k.exprs.app_fn(tn)
    var g = k.exprs.app_fn(sn)
    if not is_def_eq_args(k, tn, sn):
        return False
    return lazy_delta_proj_reduction(k, k.exprs.gc(f), k.exprs.gc(g), k.exprs.ga(f), Int(k.exprs.gb(f)))


def is_def_eq_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    k.count_defeq()
    k.tick()
    var q = quick_is_def_eq(k, t, s)
    if q != LUNDEF:
        # Direct callers of is_def_eq_core still reach here with t == s.
        k.settled(D_SAME if t == s else D_QUICK)
        return q == LTRUE
    if (not k.exprs.has_fvar(t) or k.eager_reduce) and s == k.e_bool_true:
        if whnf(k, t) == k.e_bool_true:
            k.settled(D_BOOL_TRUE)
            return True
    var tn = whnf_core(k, t, True)
    var sn = whnf_core(k, s, True)
    if tn != t or sn != s:
        var q2 = quick_is_def_eq(k, tn, sn)
        if q2 != LUNDEF:
            k.settled(D_QUICK_WHNF_CORE)
            return q2 == LTRUE
    var pi = is_def_eq_proof_irrel(k, tn, sn)
    if pi != LUNDEF:
        k.settled(D_PROOF_IRREL)
        return pi == LTRUE
    var ld = lazy_delta_reduction(k, tn, sn)
    if ld[0] == RS_TRUE:
        k.settled(D_LAZY_DELTA_TRUE)
        return True
    if ld[0] == RS_FALSE:
        k.settled(D_LAZY_DELTA_FALSE)
        return False
    tn = ld[1]
    sn = ld[2]
    var tk = k.exprs.k(tn)
    var sk = k.exprs.k(sn)
    if tk == E_CONST and sk == E_CONST:
        if k.exprs.ga(tn) == k.exprs.ga(sn):
            if const_levels_equiv(k, tn, sn):
                k.settled(D_CONST)
                return True
    elif tk == E_FVAR and sk == E_FVAR:
        if tn == sn:
            k.settled(D_FVAR)
            return True
    elif tk == E_PROJ and sk == E_PROJ:
        if k.exprs.ga(tn) == k.exprs.ga(sn) and k.exprs.gb(tn) == k.exprs.gb(sn):
            if lazy_delta_proj_reduction(k, k.exprs.gc(tn), k.exprs.gc(sn), k.exprs.ga(tn), Int(k.exprs.gb(tn))):
                k.settled(D_PROJ)
                return True
    if tk == E_APP and sk == E_APP and _same_projection(k, tn, sn) and attempt[A_PROJ, agree_unprojected](k, tn, sn):
        k.settled(D_PROJ)
        return True
    var tnn = whnf_core(k, tn)
    var snn = whnf_core(k, sn)
    if tnn != tn or snn != sn:
        k.settled(D_RETRY_WHNF_CORE)
        return is_def_eq_core(k, tnn, snn)
    if is_def_eq_app(k, tn, sn):
        k.settled(D_APP)
        return True
    if try_eta_expansion_core(k, tn, sn) or try_eta_expansion_core(k, sn, tn):
        k.settled(D_ETA)
        return True
    if try_eta_struct_core(k, tn, sn) or try_eta_struct_core(k, sn, tn):
        k.settled(D_ETA_STRUCT)
        return True
    var sl = try_string_lit_expansion(k, tn, sn)
    if sl != LUNDEF:
        k.settled(D_STRING_LIT)
        return sl == LTRUE
    if is_def_eq_unit_like(k, tn, sn):
        k.settled(D_UNIT_LIKE)
        return True
    k.settled(D_NOT_EQUAL)
    return False


def is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    # Most calls compare an expression with itself (`same` in a -D STATS run on the init
    # export). Answer those before the quick check and the union-find update, which has
    # nothing to record.
    if t == s:
        k.count_defeq()
        k.settled(D_SAME)
        return True
    var r = is_def_eq_core(k, t, s)
    if r:
        eqv_add(k, t, s)
    return r
