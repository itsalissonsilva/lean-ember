"""The type checker: type inference, weak-head normalization and definitional equality.

This is a port of the reference algorithm as implemented by Lean4Lean
(Lean4Lean/TypeChecker.lean, Inductive/Reduce.lean, Quot.lean; Apache-2.0), itself a
port of the C++ kernel. Function names follow Lean4Lean so the two can be read side
by side.
"""

from mojolean.store import NONE, ExprKind
from mojolean.env import ConstInfo, DeclKind
from mojolean.kernel import Kernel, SOFT_LIMIT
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


# `makes_proofs` and `find_proof_args` read no longer types: many constants may share one.
comptime MAX_BINDERS = 256


enum LBool(Equatable, TrivialRegisterPassable):
    """The answer of a comparison that may leave the question open."""

    case FALSE
    case TRUE
    case UNDEF

    @staticmethod
    @always_inline
    def of(b: Bool) -> Self:
        return Self.TRUE if b else Self.FALSE


enum ReductionStatus(Equatable, TrivialRegisterPassable):
    """What a step of lazy delta reduction did."""

    case CONTINUE  # reduced a side, or both
    case UNKNOWN  # nothing: neither side unfolds
    case TRUE  # found that they are equal
    case FALSE  # or that they are not

    @staticmethod
    @always_inline
    def of(answer: LBool) -> Self:
        """After comparing what was reduced."""
        if answer == .UNDEF:
            return Self.CONTINUE
        return Self.TRUE if answer == .TRUE else Self.FALSE

    @always_inline
    def answer(self) -> LBool:
        match self:
            case .TRUE:
                return .TRUE
            case .FALSE:
                return .FALSE
            case .CONTINUE | .UNKNOWN:
                return .UNDEF


comptime WHNF_FUEL: Int = 1 << 30
comptime LAZY_DELTA_FUEL: Int = 1 << 30
# steps of one `attempt`, and of the failed ones of a kind in a declaration
comptime ATTEMPT_STEPS: Int = 256
comptime WASTED_STEPS: Int = 4096
# kinds of `attempt`, each with its own count of failed steps
comptime A_NAT_OP: Int = 0
comptime A_BRANCH: Int = 1
comptime A_PROJ: Int = 2


@no_inline
def reject(msg: Some[Writable]) raises -> Never:
    raise Error("REJECT: ", msg)


@no_inline
def decline(msg: Some[Writable]) raises -> Never:
    raise Error("DECLINE: ", msg)


# ---------------------------------------------------------------------------
# small helpers
# ---------------------------------------------------------------------------


def const_index(k: Kernel, e: UInt32) -> Int:
    """Environment index of the constant at the head position `e` (must be a const), or -1."""
    if k.exprs.k(e) != .CONST:
        return -1
    return k.env.find(k.exprs.ga(e))


def const_of_kind(k: Kernel, e: UInt32, kind: DeclKind) -> Int:
    """`const_index` if that constant is of the given kind, else -1."""
    var i = const_index(k, e)
    return i if i >= 0 and k.env.consts[i].kind == kind else -1


def cheap_beta_reduce(mut k: Kernel, e: UInt32) -> UInt32:
    if k.exprs.k(e) != .APP:
        return e
    var head = k.exprs.app_fn(e)
    if k.exprs.k(head) != .LAM:
        return e
    var args = k.exprs.app_args(e)
    var i = 0
    var f = head
    while i < len(args) and k.exprs.k(f) == .LAM:
        f = k.exprs.gb(f)
        i += 1
    if not k.exprs.has_loose(f):
        return k.exprs.mk_app_range(f, args, i, len(args))
    if k.exprs.k(f) == .BVAR:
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
        return ci.kind == .INDUCT and ci.has_eta
    return ci.kind == .INDUCT and not ci.is_rec and len(ci.ctors) == 1 and ci.num_indices == 0


# ---------------------------------------------------------------------------
# ensure helpers
# ---------------------------------------------------------------------------


def ensure_sort(mut k: Kernel, e: UInt32) raises -> UInt32:
    if k.exprs.k(e) == .SORT:
        return e
    var r = whnf(k, e)
    if k.exprs.k(r) != .SORT:
        reject("type expected")
    return r


def ensure_pi(mut k: Kernel, e: UInt32) raises -> UInt32:
    if k.exprs.k(e) == .PI:
        return e
    var r = whnf(k, e)
    if k.exprs.k(r) != .PI:
        reject("function expected")
    return r


def ensure_type(mut k: Kernel, e: UInt32) raises -> UInt32:
    return ensure_sort(k, infer[True](k, e))


def get_sort_level(mut k: Kernel, e: UInt32) raises -> UInt32:
    var s = ensure_sort(k, infer[True](k, e))
    return sort_level(k, s)


def is_prop(mut k: Kernel, e: UInt32) raises -> Bool:
    return k.levels.is_always_zero(get_sort_level(k, e))


# ---------------------------------------------------------------------------
# type inference
# ---------------------------------------------------------------------------


def infer_constant[infer_only: Bool](mut k: Kernel, e: UInt32) raises -> UInt32:
    var name = k.exprs.ga(e)
    var idx = k.env.find(name)
    if idx < 0:
        reject(t"unknown constant '{k.name_str(name)}'")
    ref c = k.env.consts[idx]
    var ll = k.exprs.gb(e)
    var nl = k.lls.size(ll)
    if len(c.lparams) != nl:
        reject(t"incorrect number of universe levels for '{k.name_str(name)}'")
    if not infer_only:
        if c.safety == .UNSAFE and k.safety != .UNSAFE:
            reject(t"invalid declaration, it uses unsafe declaration '{k.name_str(name)}'")
        if c.kind == .DEFN and c.safety == .PARTIAL and k.safety == .SAFE:
            reject(t"invalid declaration, safe declaration must not contain partial declaration '{k.name_str(name)}'")
        for i in range(nl):
            if not k.level_params_ok(k.lls.at(ll, i)):
                reject("invalid reference to undefined universe level parameter")
    return k.instantiate_lparams_of(idx, k.in_table(k.env.consts[idx].type), e)


def infer_lambda[infer_only: Bool](mut k: Kernel, e: UInt32) raises -> UInt32:
    var fvars = List[UInt32]()
    return infer_lambda_in[infer_only](k, e, fvars)


def infer_lambda_in[infer_only: Bool](mut k: Kernel, e: UInt32, mut fvars: List[UInt32]) raises -> UInt32:
    """Open a lambda in the caller's substitution and close only its own binders."""
    var start = len(fvars)
    var cur = e
    while k.exprs.k(cur) == .LAM:
        var d = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        if not infer_only:
            _ = ensure_sort(k, infer[infer_only](k, d))
        fvars.append(k.mk_local(d))
        cur = k.exprs.gb(cur)
    var r = NONE
    if not infer_only and k.exprs.k(cur) == .APP and k.exprs.has_loose(cur):
        r = check_open_app(k, cur, fvars)
    if r == NONE:
        r = infer[infer_only](k, k.exprs.instantiate_rev(cur, fvars))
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
    if k.exprs.k(arg) != .LAM or not k.exprs.has_loose(arg):
        return NONE
    var f = k.exprs.ga(e)
    var n = 1
    while k.exprs.k(f) == .APP and k.exprs.gb(f) == arg:
        n += 1
        f = k.exprs.ga(f)
    if k.exprs.has_loose(f):
        return NONE
    var t = infer[False](k, f)
    var result = t
    for _ in range(n):
        if k.exprs.k(result) != .PI or k.exprs.has_loose(k.exprs.gb(result)):
            return NONE
        result = k.exprs.gb(result)
    var actual = infer_lambda_in[False](k, arg, fvars)
    for _ in range(n):
        check_arg_type(k, arg, k.exprs.ga(t), actual)
        t = k.exprs.gb(t)
    return result


def infer_pi[infer_only: Bool](mut k: Kernel, e: UInt32) raises -> UInt32:
    var fvars = List[UInt32]()
    var us = List[UInt32]()
    var cur = e
    while k.exprs.k(cur) == .PI:
        var d = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        var t1 = ensure_sort(k, infer[infer_only](k, d))
        us.append(sort_level(k, t1))
        fvars.append(k.mk_local(d))
        cur = k.exprs.gb(cur)
    var body = k.exprs.instantiate_rev(cur, fvars)
    var s = ensure_sort(k, infer[infer_only](k, body))
    var lvl = sort_level(k, s)
    for i in range(len(us) - 1, -1, -1):
        lvl = k.levels.imax_simp(us[i], lvl)
    return k.mk_sort(lvl)


def infer_app(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    var args = k.exprs.app_args(e)
    var ftype = infer[True](k, f)
    var j = 0
    for i in range(len(args)):
        if k.exprs.k(ftype) == .PI:
            ftype = k.exprs.gb(ftype)
        else:
            var inst = k.exprs.instantiate_rev_span(ftype, Span(args)[j:i])
            charge_instantiation(k, ftype)
            ftype = ensure_pi(k, inst)
            ftype = k.exprs.gb(ftype)
            j = i
    var type = k.exprs.instantiate_rev_span(ftype, Span(args)[j:])
    charge_instantiation(k, ftype)
    return type


def check_arg(mut k: Kernel, a: UInt32, dtype: UInt32) raises:
    var atype = infer[False](k, a)
    check_arg_type(k, a, dtype, atype)


def check_arg_type(mut k: Kernel, a: UInt32, dtype: UInt32, atype: UInt32) raises:
    if dtype == atype:
        k.work.count["defeq"]()
        k.work.settled["same"]()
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
            t"application type mismatch: argument {pp(k, a, 300)} has type {pp(k, atype, 400)}"
            t" but is expected to have type {pp(k, dtype, 400)}"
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
        if start == 0 or k.exprs.k(f) != .APP:
            t = infer[False](k, f)
            break
        t = k.checked_type(f)
        if t != EMPTY32:
            break
    var base = start
    for i in range(start, width):
        if k.exprs.k(t) != .PI:
            t = k.exprs.instantiate_rev_span(t, Span(args)[base:i])
            t = ensure_pi(k, t)
            base = i
        var domain = k.exprs.instantiate_rev_span(k.exprs.ga(t), Span(args)[base:i])
        check_arg(k, args[i], domain)
        t = k.exprs.gb(t)
    return k.exprs.instantiate_rev_span(t, Span(args)[base:width])


def infer_let[infer_only: Bool](mut k: Kernel, e: UInt32) raises -> UInt32:
    var fvars = List[UInt32]()
    var cur = e
    while k.exprs.k(cur) == .LET:
        var t = k.exprs.instantiate_rev(k.exprs.ga(cur), fvars)
        var v = k.exprs.instantiate_rev(k.exprs.gb(cur), fvars)
        if not infer_only:
            _ = ensure_sort(k, infer[infer_only](k, t))
            var vt = infer[infer_only](k, v)
            if not is_def_eq(k, vt, t):
                reject("let value type mismatch")
        fvars.append(k.mk_local(t, v))
        cur = k.exprs.gc(cur)
    var r = infer[infer_only](k, k.exprs.instantiate_rev(cur, fvars))
    r = cheap_beta_reduce(k, r)
    return k.mk_pi_fvars(fvars, r)


def infer_proj(mut k: Kernel, e: UInt32, stype: UInt32) raises -> UInt32:
    var sname = k.exprs.ga(e)
    var idx = Int(k.exprs.gb(e))
    var struct_e = k.exprs.gc(e)
    var type = whnf(k, stype)
    var I = k.exprs.app_fn(type)
    var args = k.exprs.app_args(type)
    if k.exprs.k(I) != .CONST or k.exprs.ga(I) != sname:
        reject("invalid projection: structure type mismatch")
    var ind_idx = k.env.find(sname)
    if ind_idx < 0:
        reject("invalid projection: not a structure")
    ref ind = k.env.consts[ind_idx]
    if ind.kind != .INDUCT or len(ind.ctors) != 1:
        reject("invalid projection: not a structure")
    if k.lean_438_rules and not ind.has_projections:
        reject("invalid projection: inductive type does not have projections")
    var nparams = ind.num_params
    if len(args) != nparams + ind.num_indices:
        reject("invalid projection: wrong number of arguments")
    var ci = k.env.find(ind.ctors[0])
    if ci < 0:
        reject("invalid projection: unknown constructor")
    if k.lls.size(k.exprs.gb(I)) != len(k.env.consts[ci].lparams):
        reject("invalid projection: incorrect number of universe levels")
    var r = k.instantiate_lparams_of(ci, k.env.consts[ci].type, I)
    for i in range(nparams):
        r = whnf(k, r)
        if k.exprs.k(r) != .PI:
            reject("invalid projection")
        var body = k.exprs.gb(r)
        r = k.exprs.instantiate1(body, args[i])
        charge_instantiation(k, body)
    # As in Lean4Lean's inferProj, inspect skipped field domains only when
    # the remaining constructor type has loose bound variables.
    var maybe_prop = not k.lean_438_rules and not k.levels.is_not_zero(get_sort_level(k, type))
    for i in range(idx):
        r = whnf(k, r)
        if k.exprs.k(r) != .PI:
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
    if k.exprs.k(r) != .PI:
        reject("invalid projection: index out of range")
    var dom = k.exprs.ga(r)
    if maybe_prop and not is_prop(k, dom):
        reject("invalid projection: data field of a proposition")
    return dom


def infer[infer_only: Bool](mut k: Kernel, e: UInt32) raises -> UInt32:
    k.work.count["infer"]()
    if k.exprs.has_loose(e):
        reject("type checker does not support loose bound variables")
    if infer_only:
        var hit = k.caches.infer_i.get(e)
        if hit != EMPTY32:
            return hit
    else:
        var hit = k.checked_type(e)
        if hit != EMPTY32:
            return hit
    var r = e  # every case sets it; the mutant without the `reject` of `.BVAR` needs a value
    match k.exprs.k(e):
        case .FVAR:
            r = k.fvar_type(e)
        case .SORT:
            var l = k.exprs.ga(e)
            if not infer_only and not k.level_params_ok(l):
                reject("invalid reference to undefined universe level parameter")
            r = k.mk_sort(k.levels.succ(l))
        case .CONST:
            r = infer_constant[infer_only](k, e)
        case .APP:
            if infer_only:
                r = infer_app(k, e)
            else:
                r = check_app(k, e)
        case .LAM:
            r = infer_lambda[infer_only](k, e)
        case .PI:
            r = infer_pi[infer_only](k, e)
        case .LET:
            r = infer_let[infer_only](k, e)
        case .NAT:
            if not infer_only and not k.nat_validated:
                reject("Nat literal used without a validated Nat declaration")
            r = k.e_nat
        case .STR:
            # As Lean4Lean: both are checked primitives (primitives.mojo), so the literal stands for
            # `String.ofList [Char.ofNat c, ...]`, a well-typed term of type `String`.
            if not infer_only and not (k.env.contains(k.n_Char_ofNat) and k.env.contains(k.n_String_ofList)):
                reject("String literal used without Char.ofNat and String.ofList in the environment")
            r = k.mk_const(k.n_String)
        case .PROJ:
            var st = infer[infer_only](k, k.exprs.gc(e))
            r = infer_proj(k, e, st)
        case .BVAR:
            reject("unexpected expression")
    if infer_only:
        k.caches.infer_i.put(e, r)
    else:
        k.caches.infer_c.put(e, r)
        k.remember_type(e, r)
    return r


# ---------------------------------------------------------------------------
# literals
# ---------------------------------------------------------------------------


def nat_lit_ext(mut k: Kernel, e: UInt32) -> UInt32:
    """`e` as a Nat literal expression if it is one (or `Nat.zero`), else NONE."""
    if e == k.e_nat_zero:
        return k.mk_nat(BigNat.zero())
    if k.exprs.k(e) == .NAT:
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
    var zero: List[UInt32] = [0]
    var char_e = k.mk_const(k.n_Char)
    var nil = k.exprs.app(k.mk_const(k.n_List_nil, zero), char_e)
    var cons = k.exprs.app(k.mk_const(k.n_List_cons, zero), char_e)
    var of_nat = k.mk_const(k.n_Char_ofNat)
    var chars: List[UInt64] = [UInt64(Int(c)) for c in s.codepoints()]
    var r = nil
    for c in reversed(chars):
        var ch = k.exprs.app(of_nat, k.mk_nat(BigNat.from_u64(c)))
        r = k.exprs.app(k.exprs.app(cons, ch), r)
    return k.exprs.app(k.mk_const(mk), r)


# ---------------------------------------------------------------------------
# recursor and quotient reduction
# ---------------------------------------------------------------------------


def is_constructor_app(k: Kernel, e: UInt32) -> Bool:
    return const_of_kind(k, k.exprs.app_fn(e), .CTOR) >= 0


def to_ctor_when_k(mut k: Kernel, rec_idx: Int, e: UInt32) raises -> UInt32:
    var app_type = whnf(k, infer[True](k, e))
    var I = k.exprs.app_fn(app_type)
    if k.exprs.k(I) != .CONST or k.exprs.ga(I) != k.env.consts[rec_idx].induct:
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
    if not is_def_eq(k, app_type, infer[True](k, new_app)):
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
    var etype = whnf(k, infer[True](k, e))
    if not k.is_const_of(k.exprs.app_fn(etype), induct):
        return e
    if k.lean_438_rules:
        return expand_eta_struct(k, etype, e)
    var s = whnf(k, infer[True](k, etype))
    if k.exprs.k(s) != .SORT or not k.levels.is_not_zero(sort_level(k, s)):
        return e
    return expand_eta_struct(k, etype, e)


def inductive_reduce_rec(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    var ri = const_of_kind(k, f, .REC)
    if ri < 0:
        return NONE
    if k.lean_438_rules:
        if len(k.env.consts[ri].rule_ctor) == 0:
            return NONE
        var induct = k.env.find(k.env.consts[ri].induct)
        if induct < 0 or not k.env.consts[induct].has_large_elim:
            return NONE
    var rec_args = k.exprs.app_args(e)
    var major_idx = k.env.consts[ri].major_idx()
    if major_idx >= len(rec_args):
        return NONE
    var major = rec_args[major_idx]
    if k.env.consts[ri].k:
        major = to_ctor_when_k(k, ri, major)
    var m = major
    if not k.lean_438_rules or not is_prop(k, infer[True](k, major)):
        m = whnf(k, major)
    var mk = k.exprs.k(m)
    if mk == .NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, m)
    elif mk == .STR:
        major = whnf(k, str_lit_to_ctor(k, m))
    else:
        major = to_ctor_when_struct(k, k.env.consts[ri].induct, m)
    var mf = k.exprs.app_fn(major)
    if k.exprs.k(mf) != .CONST:
        return NONE
    ref rec = k.env.consts[ri]
    var rule = rec.rule_for(k.exprs.ga(mf))
    if rule < 0:
        return NONE
    var major_args = k.exprs.app_args(major)
    var nfields = rec.rule_nfields[rule]
    if nfields > len(major_args):
        return NONE
    if k.lls.size(k.exprs.gb(f)) != len(rec.lparams):
        return NONE
    var before = rec.first_index_idx()
    var rhs = k.instantiate_lparams_of(ri, rec.rule_rhs[rule], f)
    rhs = k.exprs.mk_app_range(rhs, rec_args, 0, before)
    rhs = k.exprs.mk_app_range(rhs, major_args, len(major_args) - nfields, len(major_args))
    return k.exprs.mk_app_range(rhs, rec_args, major_idx + 1, len(rec_args))


def quot_reduce_rec(mut k: Kernel, e: UInt32) raises -> UInt32:
    var f = k.exprs.app_fn(e)
    if k.exprs.k(f) != .CONST:
        return NONE
    var fname = k.exprs.ga(f)
    var mk_pos: Int
    if fname == k.n_Quot_lift:
        mk_pos = 5
    elif fname == k.n_Quot_ind:
        mk_pos = 4
    else:
        return NONE
    var args = k.exprs.app_args(e)
    if mk_pos >= len(args):
        return NONE
    var mk = whnf(k, args[mk_pos])
    if not k.is_app_of_arity(mk, k.n_Quot_mk, 3):
        return NONE
    return k.exprs.mk_app_range(k.exprs.app(args[3], k.exprs.gb(mk)), args, mk_pos + 1, len(args))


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
    if k.exprs.k(c) == .STR:
        c = whnf(k, str_lit_to_ctor(k, c))
    var ci = const_of_kind(k, k.exprs.app_fn(c), .CTOR)
    if ci < 0 or k.env.consts[ci].induct != sname:
        return NONE
    var n = k.env.consts[ci].num_params + idx
    return k.exprs.app_args(c)[n] if n < k.exprs.app_nargs(c) else NONE


def reduce_proj[cheap_proj: Bool](mut k: Kernel, sname: UInt32, idx: Int, struct_e: UInt32) raises -> UInt32:
    var c = whnf_core[True](k, struct_e) if cheap_proj else whnf(k, struct_e)
    return reduce_proj_core(k, sname, idx, c)


def charge_instantiation(mut k: Kernel, body: UInt32) raises:
    """In an `attempt`, count the terms that an instantiation of `body` has just visited, which
    may all exist already, or those created since the last step if they are more."""
    if k.attempting and k.exprs.has_loose(body):
        var size = k.exprs.size()
        k.charge(max(k.exprs.memo.count, size - k.counted_size) // 16)
        k.counted_size = size


def apply_lambda(mut k: Kernel, f: UInt32, args: List[UInt32]) raises -> UInt32:
    """Consume the leading lambdas and reapply any remaining arguments."""
    var m = 0
    var body = f
    while m < len(args) and k.exprs.k(body) == .LAM:
        body = k.exprs.gb(body)
        m += 1
    var inst = k.exprs.instantiate_rev_span(body, Span(args)[:m])
    charge_instantiation(k, body)
    return k.exprs.mk_app_range(inst, args, m, len(args))


def whnf_core[cheap_proj: Bool = False](mut k: Kernel, e: UInt32) raises -> UInt32:
    k.work.count["whnf_core"]()
    k.tick()
    var kind = k.exprs.k(e)
    match kind:
        case .FVAR:
            var v = k.fvar_value(e)
            if v == NONE:
                return e
            return whnf_core[cheap_proj](k, v)
        case .BVAR | .SORT | .CONST | .LAM | .PI | .NAT | .STR:
            return e
        case .APP | .LET | .PROJ:
            pass
    var hit = k.caches.whnf_core_c.get(e)
    if hit != EMPTY32:
        return hit
    var r: UInt32
    if kind == .APP:
        var f0 = k.exprs.app_fn(e)
        var f = whnf_core[cheap_proj](k, f0)
        if k.exprs.k(f) == .LAM:
            r = whnf_core[cheap_proj](k, apply_lambda(k, f, k.exprs.app_args(e)))
        elif f == f0:
            var red = reduce_recursor(k, e)
            if red != NONE:
                r = whnf_core[cheap_proj](k, red)
            else:
                r = e
        else:
            var args = k.exprs.app_args(e)
            r = whnf_core[cheap_proj](k, k.exprs.mk_apps(f, args))
    elif kind == .LET:
        var body = k.exprs.instantiate1(k.exprs.gc(e), k.exprs.gb(e))
        charge_instantiation(k, k.exprs.gc(e))
        r = whnf_core[cheap_proj](k, body)
    else:
        var m = reduce_proj[cheap_proj](k, k.exprs.ga(e), Int(k.exprs.gb(e)), k.exprs.gc(e))
        if m != NONE:
            r = whnf_core[cheap_proj](k, m)
        else:
            r = e
    if not cheap_proj:
        k.caches.whnf_core_c.put(e, r)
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
    if k.exprs.k(e) != .CONST:
        return NONE
    var i = delta_index(k, e)
    if i < 0:
        return NONE
    var nl = k.lls.size(k.exprs.gb(e))
    if nl == 0:
        return k.in_table(k.env.consts[i].value)
    var hit = k.caches.unfold_c.get(e)
    if hit != EMPTY32:
        return hit
    var r = k.instantiate_lparams_of(i, k.in_table(k.env.consts[i].value), e)
    k.caches.unfold_c.put(e, r)
    return r


def reduce_cases_on(mut k: Kernel, e: UInt32) raises -> UInt32:
    """The branch a `casesOn` application takes when its major premise is a constructor or a Nat
    literal, else NONE. The same term as unfolding `casesOn` and reducing its recursor, without
    building the recursor's minor premises and induction hypotheses."""
    var i = delta_index(k, e)
    if i < 0 or k.env.consts[i].cases_rec < 0:
        return NONE
    if k.exprs.app_nargs(e) < k.env.consts[i].cases_arity:
        return NONE
    var args = k.exprs.app_args(e)
    var major = whnf(k, args[k.env.consts[i].cases_major])
    if k.exprs.k(major) == .NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, major)
    var c = k.exprs.app_fn(major)
    if k.exprs.k(c) != .CONST:
        return NONE
    ref cases = k.env.consts[i]
    ref rec = k.env.consts[cases.cases_rec]
    var rule = rec.rule_for(k.exprs.ga(c))
    if rule < 0:
        return NONE
    var nfields = rec.rule_nfields[rule]
    var major_args = k.exprs.app_args(major)
    if nfields > len(major_args):
        return NONE
    var rest = List[UInt32](capacity=nfields + len(args) - cases.cases_arity)
    rest.extend(Span(major_args)[len(major_args) - nfields :])
    rest.extend(Span(args)[cases.cases_arity :])
    return apply_lambda(k, args[cases.cases_minors[rule]], rest)


def unfold_definition(mut k: Kernel, e: UInt32) raises -> UInt32:
    if k.exprs.k(e) == .APP:
        var branch = reduce_cases_on(k, e)
        if branch != NONE:
            return branch
        var f0 = k.exprs.app_fn(e)
        var f = unfold_definition_core(k, f0)
        if f == NONE:
            return NONE
        var args = k.exprs.app_args(e)
        # Both callers continue with whnf_core. Consume a leading lambda now
        # to avoid interning the intermediate application and unpacking it again.
        if k.exprs.k(f) == .LAM:
            return apply_lambda(k, f, args)
        return k.exprs.mk_apps(f, args)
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
    return nat_bin_op(k, op, k.nat_val(la), k.nat_val(lb))


def nat_bin_op(mut k: Kernel, op: UInt32, x: BigNat, y: BigNat) raises -> UInt32:
    """The Nat literal or Bool constant `op x y` reduces to."""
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
        # Lean's reduce_pow requires a UInt32 exponent even for bases 0 and 1.
        # Only the separate result-size guard below is a local resource limit.
        if not y.fits_u64() or y.to_u64() > 0xFFFFFFFF:
            reject("Nat.pow exponent does not fit in 32 bits")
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
    if not k.nat_validated or k.exprs.k(e) != .APP:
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
        if k.exprs.k(f) != .CONST:
            return NONE
        var n = k.exprs.ga(f)
        if is_nat_bin_op(k, n) and k.exprs.gb(f) == 0 and k.native_nat_op(n):
            return reduce_bin_nat(k, n, k.exprs.gb(fa), k.exprs.gb(e))
    return NONE


def whnf(mut k: Kernel, e: UInt32) raises -> UInt32:
    k.work.count["whnf"]()
    match k.exprs.k(e):
        case .BVAR | .SORT | .PI | .NAT | .STR:
            return e
        case .FVAR:
            if k.fvar_value(e) == NONE:
                return e
        case .CONST | .APP | .LAM | .LET | .PROJ:
            pass
    var hit = k.caches.whnf_c.get(e)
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
    k.caches.whnf_c.put(e, t)
    return t


# ---------------------------------------------------------------------------
# definitional equality
# ---------------------------------------------------------------------------


def _eqv_find(mut k: Kernel, x: UInt32) -> UInt32:
    var r = x
    while True:
        var p = k.caches.eqv.get(r)
        if p == EMPTY32 or p == r:
            break
        r = p
    # path compression
    var c = x
    while c != r:
        var p = k.caches.eqv.get(c)
        if p == EMPTY32:
            break
        k.caches.eqv.put(c, r)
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
        k.caches.eqv.put(rt, rs)


def is_def_eq_binding[bkind: ExprKind](mut k: Kernel, t0: UInt32, s0: UInt32) raises -> Bool:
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


def quick_is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises -> LBool:
    if eqv_is_equiv(k, t, s):
        return .TRUE
    var tk = k.exprs.k(t)
    var sk = k.exprs.k(s)
    if tk == .LAM and sk == .LAM:
        return LBool.of(is_def_eq_binding[.LAM](k, t, s))
    if tk == .PI and sk == .PI:
        return LBool.of(is_def_eq_binding[.PI](k, t, s))
    if tk == .SORT and sk == .SORT:
        return LBool.of(levels_equiv(k, k.exprs.ga(t), k.exprs.ga(s)))
    if (tk == .NAT and sk == .NAT) or (tk == .STR and sk == .STR):
        return LBool.of(t == s)
    return .UNDEF


def level_of_type(k: Kernel, domains: List[UInt32], type: UInt32) -> UInt32:
    """The universe level of `type`, a constant or variable with or without arguments, under binders
    with these `domains`. NONE if the declared types do not show it."""
    var head = type
    var nargs = 0
    while k.exprs.k(head) == .APP:
        head = k.exprs.ga(head)
        nargs += 1
        if nargs > MAX_BINDERS:
            return NONE
    var above: UInt32  # the type of `head`
    var i = -1
    match k.exprs.k(head):
        case .CONST:
            i = k.env.find(k.exprs.ga(head))
            if i < 0:
                return NONE
            above = k.env.consts[i].type
        case .BVAR:
            above = domains[len(domains) - 1 - Int(k.exprs.ga(head))]
        case _:
            return NONE
    for _ in range(nargs):
        if k.exprs.k(above) != .PI:
            return NONE
        above = k.exprs.gb(above)
    if k.exprs.k(above) != .SORT:
        return NONE
    var level = k.exprs.ga(above)
    while k.levels.k(level) == .IMAX:  # zero if and only if its right side is
        level = k.levels.gb(level)
    if i >= 0 and k.levels.k(level) == .PARAM:  # as in `autoParam.{0} p`
        ref lparams = k.env.consts[i].lparams
        var levels = k.exprs.gb(head)
        if len(lparams) != k.lls.size(levels):
            return NONE
        for j in range(len(lparams)):
            if lparams[j] == k.levels.ga(level):
                return k.lls.at(levels, j)
    return level


def proof_args(mut k: Kernel, i: Int) -> UInt64:
    """The arguments of constant `i`, as bits, that are proofs by its declared type, whatever the other
    arguments and the universes are. They need not be compared, as in Lean's kernel since
    https://github.com/leanprover/lean4/pull/17715: if the others are equal in two applications,
    these prove the same proposition."""
    if not k.env.consts[i].proof_args_known:
        var found = find_proof_args(k, k.env.consts[i].type)
        k.env.consts[i].proof_args = found
        k.env.consts[i].proof_args_known = True
    return k.env.consts[i].proof_args


def find_proof_args(k: Kernel, type: UInt32) -> UInt64:
    if k.exprs.has_loose(type):  # not checked yet: another worker will reject it
        return 0
    var found = UInt64(0)
    var domains = List[UInt32]()
    var r = type
    while k.exprs.k(r) == .PI and len(domains) < 64:
        var n = len(domains)
        var d = k.exprs.ga(r)
        while k.exprs.k(d) == .PI and len(domains) < MAX_BINDERS:
            domains.append(k.exprs.ga(d))
            d = k.exprs.gb(d)
        var level = level_of_type(k, domains, d)
        if level != NONE and k.levels.is_always_zero(level):
            found |= UInt64(1) << UInt64(n)
        domains.shrink(n)
        domains.append(k.exprs.ga(r))
        r = k.exprs.gb(r)
    return found


def has_bit(bits: UInt64, i: Int) -> Bool:
    return i < 64 and (bits >> UInt64(i)) & 1 == 1


def proof_args_of(mut k: Kernel, f: UInt32, g: UInt32) -> UInt64:
    """`proof_args` if `f` and `g`, which are definitionally equal, are the same constant."""
    if k.exprs.k(f) != .CONST or k.exprs.k(g) != .CONST or k.exprs.ga(f) != k.exprs.ga(g):
        return 0
    var i = k.env.find(k.exprs.ga(f))
    return proof_args(k, i) if i >= 0 else 0


def is_def_eq_args(mut k: Kernel, t0: UInt32, s0: UInt32) raises -> Bool:
    """Whether two applications of definitionally equal functions have equal arguments."""
    var i = k.exprs.app_nargs(t0)
    if i != k.exprs.app_nargs(s0):
        return False
    var proofs = proof_args_of(k, k.exprs.app_fn(t0), k.exprs.app_fn(s0))
    var t = t0
    var s = s0
    while i > 0:
        i -= 1
        if not has_bit(proofs, i) and not is_def_eq(k, k.exprs.gb(t), k.exprs.gb(s)):
            return False
        t = k.exprs.ga(t)
        s = k.exprs.ga(s)
    return True


def levels_equiv_counted(mut k: Kernel, x: UInt32, y: UInt32) raises -> Bool:
    """`LevelStore.is_equiv`, counting 16 visited levels as a step. It walks both levels as trees:
    once to normalize them, and in `leq` for two cases per parameter on the right of an `imax`,
    which it visits twice. Raises if the levels are too large to walk."""
    var visits = k.levels.visits[Int(x)] + k.levels.visits[Int(y)]
    if visits > 16 * ATTEMPT_STEPS + 1:
        k.charge(ATTEMPT_STEPS + 1)
        raise Error(SOFT_LIMIT)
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
        return levels_equiv_counted(k, x, y)
    return k.levels.is_equiv(x, y)


def levels_equiv_list(mut k: Kernel, a: List[UInt32], b: List[UInt32]) raises -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if not levels_equiv(k, a[i], b[i]):
            return False
    return True


def try_eta_expansion_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    if k.exprs.k(t) == .LAM and k.exprs.k(s) != .LAM:
        var stype = whnf(k, infer[True](k, s))
        if k.exprs.k(stype) != .PI:
            return False
        var body = k.exprs.app(s, k.exprs.bvar(0))
        return is_def_eq(k, t, k.exprs.lam(k.exprs.ga(stype), body))
    if not k.lean_438_rules:
        return False
    # A recursor that lacks its major premise, and may not need it to reduce.
    var ri = const_of_kind(k, k.exprs.app_fn(s), .REC)
    if ri < 0:
        return False
    ref rec = k.env.consts[ri]
    if len(rec.rule_ctor) == 0 or not (rec.k or is_non_rec_structure(k, rec.induct)):
        return False
    var missing = rec.major_idx() + 1 - k.exprs.app_nargs(s)
    if missing <= 0:
        return False
    var stype = whnf(k, infer[True](k, s))
    var locals = List[UInt32](capacity=missing)
    for _ in range(missing):
        if k.exprs.k(stype) != .PI:
            return False
        var x = k.mk_local(k.exprs.ga(stype))
        locals.append(x)
        stype = whnf(k, k.exprs.instantiate1(k.exprs.gb(stype), x))
    var reduced = inductive_reduce_rec(k, k.exprs.mk_apps(s, locals))
    return reduced != NONE and is_def_eq(k, t, k.mk_lam_fvars(locals, reduced))


def try_eta_struct_core(mut k: Kernel, var t: UInt32, var s: UInt32) raises -> Bool:
    var ci = const_of_kind(k, k.exprs.app_fn(s), .CTOR)
    if ci < 0:
        return False
    var nparams = k.env.consts[ci].num_params
    var induct = k.env.consts[ci].induct
    var missing = nparams + k.env.consts[ci].num_fields - k.exprs.app_nargs(s)
    if missing < 0 or (missing > 0 and not k.lean_438_rules):
        return False
    if not is_non_rec_structure(k, induct):
        return False
    if missing > 0:
        var stype = infer[True](k, s)
        if not is_def_eq(k, infer[True](k, t), stype):
            return False
        for _ in range(missing):
            stype = whnf(k, stype)
            if k.exprs.k(stype) != .PI:
                return False
            var x = k.mk_local(k.exprs.ga(stype))
            stype = k.exprs.instantiate1(k.exprs.gb(stype), x)
            t = k.exprs.app(t, x)
            s = k.exprs.app(s, x)
    if not is_def_eq(k, infer[True](k, t), infer[True](k, s)):
        return False
    var args = k.exprs.app_args(s)
    for i in range(nparams, len(args)):
        if not is_def_eq(k, k.exprs.proj(induct, UInt32(i - nparams), t), args[i]):
            return False
    return True


def is_def_eq_app(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    if k.exprs.k(t) != .APP or k.exprs.k(s) != .APP:
        return False
    if k.exprs.app_nargs(t) != k.exprs.app_nargs(s):
        return False
    if not is_def_eq(k, k.exprs.app_fn(t), k.exprs.app_fn(s)):
        return False
    var proofs = proof_args_of(k, k.exprs.app_fn(t), k.exprs.app_fn(s))
    var ta = k.exprs.app_args(t)
    var sa = k.exprs.app_args(s)
    for i in range(len(ta)):
        if not has_bit(proofs, i) and not is_def_eq(k, ta[i], sa[i]):
            return False
    return True


def is_def_eq_proof_irrel(mut k: Kernel, t: UInt32, s: UInt32) raises -> LBool:
    var ttype = infer[True](k, t)
    if not is_prop(k, ttype):
        return .UNDEF
    return LBool.of(is_def_eq(k, ttype, infer[True](k, s)))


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
    if k.exprs.k(f) != .PROJ:
        return NONE
    var r = whnf_core(k, e)
    return r if r != e else NONE


def hint_lt(a: ConstInfo, b: ConstInfo) -> Bool:
    """ReducibilityHints.lt' (lean4#2750)."""
    if b.hint_kind == .OPAQUE or a.hint_kind == .ABBREV:
        return False
    if a.hint_kind == .OPAQUE or b.hint_kind == .ABBREV:
        return True
    return a.hint_height < b.hint_height


def _delta(mut k: Kernel, e: UInt32) raises -> UInt32:
    return whnf_core[True](k, unfold_definition(k, e))


def has_argument(k: Kernel, var app: UInt32, target: UInt32) -> Bool:
    while k.exprs.k(app) == .APP:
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
    while k.exprs.k(e) == .APP and visits > 0:
        visits -= 1
        var a = k.exprs.gb(e)
        if (k.exprs.k(a) == .CONST and is_constructor_app(k, a)) or _may_be_decided(k, a, visits):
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
    while k.exprs.k(e) == .APP:
        var a = k.exprs.gb(e)
        if k.exprs.k(a) == .LAM and k.exprs.gb(a) == target:
            return may_be_decided(k, app)
        e = k.exprs.ga(e)
    return False


def lazy_delta_reduction_step(mut k: Kernel, mut tn: UInt32, mut sn: UInt32) raises -> ReductionStatus:
    """Unfold `tn` or `sn`, or both, and compare them quickly."""
    var dt = delta_index(k, tn)
    var ds = delta_index(k, sn)
    if dt < 0 and ds < 0:
        return .UNKNOWN
    var unfold_t = dt >= 0
    var unfold_s = ds >= 0
    if ds < 0:
        var e = try_unfold_proj_app(k, sn)
        if e != NONE:
            sn = e
            unfold_t = False
    elif dt < 0:
        var e = try_unfold_proj_app(k, tn)
        if e != NONE:
            tn = e
            unfold_s = False
    else:
        if may_take(k, tn, sn) and attempt[A_BRANCH, branch_is](k, tn, sn):
            return .TRUE
        if may_take(k, sn, tn) and attempt[A_BRANCH, branch_is](k, sn, tn):
            return .TRUE
        ref ct = k.env.consts[dt]
        ref cs = k.env.consts[ds]
        # Reducing an enclosing application can expose the other side unchanged,
        # for example when the selected branch of a conditional is the target.
        if hint_lt(ct, cs):
            unfold_t = has_argument(k, tn, sn)
            unfold_s = not unfold_t
        elif hint_lt(cs, ct):
            unfold_s = has_argument(k, sn, tn)
            unfold_t = not unfold_s
        # Not for a constant function (`unfold_first`), which may discard a costly argument. That
        # only changes the order of reduction: both unfolded results must agree.
        elif (
            dt == ds and k.exprs.k(tn) == .APP and k.exprs.k(sn) == .APP
            and ct.hint_kind == .REGULAR and not ct.unfold_first
        ):
            var failed = k.caches.failure.get(_failure_key(tn, sn))
            if failed != F_ALL:
                # Calls whose matches are decided may agree without comparing the arguments they discard.
                if may_be_decided(k, tn) and attempt[A_BRANCH, take_same_branch](k, tn, sn):
                    return .TRUE
                var lt = k.const_levels(k.exprs.app_fn(tn))
                var ls = k.const_levels(k.exprs.app_fn(sn))
                if failed != F_ARGS and levels_equiv_list(k, lt, ls) and is_def_eq_args(k, tn, sn):
                    return .TRUE
                k.caches.failure.put(_failure_key(tn, sn), F_ARGS if k.attempting else F_ALL)
    if unfold_t:
        tn = _delta(k, tn)
    if unfold_s:
        sn = _delta(k, sn)
    return ReductionStatus.of(quick_is_def_eq(k, tn, sn))


def is_nat_zero(k: Kernel, t: UInt32) -> Bool:
    if t == k.e_nat_zero:
        return True
    return k.exprs.k(t) == .NAT and k.nat_is_zero(k.exprs.ga(t))


def nat_succ_of(mut k: Kernel, t: UInt32) raises -> UInt32:
    if k.exprs.k(t) == .NAT:
        var v = k.nat_val(t)
        if v.is_zero():
            return NONE
        return nat_lit_pred(k, v)
    if k.exprs.k(t) == .APP and k.exprs.ga(t) == k.e_nat_succ:
        return k.exprs.gb(t)
    return NONE


def is_def_eq_offset(mut k: Kernel, t: UInt32, s: UInt32) raises -> LBool:
    if not k.nat_validated:
        return .UNDEF
    if is_nat_zero(k, t) and is_nat_zero(k, s):
        return .TRUE
    var tp = nat_succ_of(k, t)
    if tp == NONE:
        return .UNDEF
    var sp = nat_succ_of(k, s)
    if sp == NONE:
        return .UNDEF
    return LBool.of(is_def_eq_core(k, tp, sp))


def _is_native_nat_op_app(k: Kernel, e: UInt32) -> Bool:
    if not k.nat_validated or k.exprs.k(e) != .APP or k.exprs.app_nargs(e) != 2:
        return False
    var f = k.exprs.app_fn(e)
    return k.exprs.k(f) == .CONST and is_nat_bin_op(k, k.exprs.ga(f)) and k.native_nat_op(k.exprs.ga(f))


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


def lazy_delta_reduction(mut k: Kernel, mut tn: UInt32, mut sn: UInt32) raises -> LBool:
    """Unfold `tn` and `sn` until they are known to be equal or not, or nothing unfolds."""
    var fuel = LAZY_DELTA_FUEL
    var tried = False
    while True:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        var r = is_def_eq_offset(k, tn, sn)
        if r != .UNDEF:
            return r
        var closed = not k.exprs.has_fvar(tn) and not k.exprs.has_fvar(sn)
        if closed and not tried and (_is_native_nat_op_app(k, tn) or _is_native_nat_op_app(k, sn)):
            tried = True
            if attempt[A_NAT_OP, agree_unevaluated](k, tn, sn):
                return .TRUE
        if closed or k.eager_reduce:
            var e = reduce_nat(k, tn)
            if e != NONE:
                return LBool.of(is_def_eq_core(k, e, sn))
            e = reduce_nat(k, sn)
            if e != NONE:
                return LBool.of(is_def_eq_core(k, tn, e))
        var step = lazy_delta_reduction_step(k, tn, sn)
        if step != .CONTINUE:
            return step.answer()


def lazy_delta_proj_reduction(mut k: Kernel, t0: UInt32, s0: UInt32, sname: UInt32, idx: Int) raises -> Bool:
    var tn = t0
    var sn = s0
    var fuel = LAZY_DELTA_FUEL
    var step = ReductionStatus.CONTINUE
    while step == .CONTINUE:
        if fuel == 0:
            decline("lazy delta reduction fuel exhausted")
        fuel -= 1
        step = lazy_delta_reduction_step(k, tn, sn)
    if step == .TRUE:
        return True
    var tf = reduce_proj_core(k, sname, idx, tn)
    if tf != NONE:
        var sf = reduce_proj_core(k, sname, idx, sn)
        if sf != NONE:
            return is_def_eq_core(k, tf, sf)
    return is_def_eq_core(k, tn, sn)


def try_string_lit_expansion_core(mut k: Kernel, t: UInt32, s: UInt32) raises -> LBool:
    if k.exprs.k(t) != .STR or k.exprs.k(s) != .APP:
        return .UNDEF
    var mk = string_ctor_name(k)
    if mk == NONE or not k.is_const_of(k.exprs.ga(s), mk):
        return .UNDEF
    return LBool.of(is_def_eq_core(k, str_lit_to_ctor(k, t), s))


def try_string_lit_expansion(mut k: Kernel, t: UInt32, s: UInt32) raises -> LBool:
    var r = try_string_lit_expansion_core(k, t, s)
    if r != .UNDEF:
        return r
    return try_string_lit_expansion_core(k, s, t)


def _is_unit_like(mut k: Kernel, type: UInt32) raises -> Bool:
    """Whether all values of `type` are equal. Remembered per declaration: nested structures ask
    about the same field type once for each path that leads to it."""
    var hit = k.caches.unit_like_c.get(type)
    if hit != EMPTY32:
        return hit == 1
    var r = _is_unit_like_core(k, type)
    k.caches.unit_like_c.put(type, UInt32(1) if r else UInt32(0))
    return r


def _is_unit_like_core(mut k: Kernel, var type: UInt32) raises -> Bool:
    # These may never end, and `whnf` has the values in its cache: a structure with a field of its own
    # type, behind an unsafe definition, and `T := A → T`, unsafe.
    k.tick()
    type = whnf(k, type)
    while k.exprs.k(type) == .PI:
        k.tick()
        var x = k.mk_local(k.exprs.ga(type))
        type = whnf(k, k.exprs.instantiate1(k.exprs.gb(type), x))
    var I = k.exprs.app_fn(type)
    var ii = const_of_kind(k, I, .INDUCT)
    if ii < 0 or not k.env.consts[ii].has_eta:
        return False
    var ci = k.env.find(k.env.consts[ii].ctors[0])
    if ci < 0:
        return False
    if k.lls.size(k.exprs.gb(I)) != len(k.env.consts[ci].lparams):
        return False  # from the value of an unsafe or partial definition, which is checked last
    var ctype = k.instantiate_lparams_of(ci, k.env.consts[ci].type, I)
    var params = k.exprs.app_args(type)
    if len(params) != k.env.consts[ci].num_params:
        return False
    for i in range(len(params)):
        if k.exprs.k(ctype) != .PI:
            return False
        ctype = k.exprs.instantiate1(k.exprs.gb(ctype), params[i])
    while k.exprs.k(ctype) == .PI:
        var domain = k.exprs.ga(ctype)
        if not is_prop(k, domain) and not _is_unit_like(k, domain):
            return False
        var field = k.mk_local(domain)
        ctype = whnf(k, k.exprs.instantiate1(k.exprs.gb(ctype), field))
    return True


def is_def_eq_unit_like(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    var ttype = whnf(k, infer[True](k, t))
    if k.lean_438_rules:
        return _is_unit_like(k, ttype) and is_def_eq_core(k, ttype, infer[True](k, s))
    var i = const_of_kind(k, k.exprs.app_fn(ttype), .INDUCT)
    if i < 0 or not is_non_rec_structure(k, k.env.consts[i].name):
        return False
    var ci = k.env.find(k.env.consts[i].ctors[0])
    if ci < 0 or k.env.consts[ci].num_fields != 0:
        return False
    return is_def_eq_core(k, ttype, infer[True](k, s))


def _same_projection(k: Kernel, t: UInt32, s: UInt32) -> Bool:
    var f = k.exprs.app_fn(t)
    var g = k.exprs.app_fn(s)
    return (
        k.exprs.k(f) == .PROJ
        and k.exprs.k(g) == .PROJ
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
    k.work.count["defeq"]()
    k.tick()
    var q = quick_is_def_eq(k, t, s)
    if q != .UNDEF:
        # Direct callers of is_def_eq_core still reach here with t == s.
        if t == s:
            k.work.settled["same"]()
        else:
            k.work.settled["quick"]()
        return q == .TRUE
    if (not k.exprs.has_fvar(t) or k.eager_reduce) and s == k.e_bool_true:
        if whnf(k, t) == k.e_bool_true:
            k.work.settled["bool_true"]()
            return True
    var tn = whnf_core[True](k, t)
    var sn = whnf_core[True](k, s)
    if tn != t or sn != s:
        var q2 = quick_is_def_eq(k, tn, sn)
        if q2 != .UNDEF:
            k.work.settled["quick_whnf_core"]()
            return q2 == .TRUE
    var pi = is_def_eq_proof_irrel(k, tn, sn)
    if pi != .UNDEF:
        k.work.settled["proof_irrel"]()
        return pi == .TRUE
    var ld = lazy_delta_reduction(k, tn, sn)
    if ld != .UNDEF:
        if ld == .TRUE:
            k.work.settled["lazy_delta_true"]()
        else:
            k.work.settled["lazy_delta_false"]()
        return ld == .TRUE
    var tk = k.exprs.k(tn)
    var sk = k.exprs.k(sn)
    if tk == .CONST and sk == .CONST:
        if k.exprs.ga(tn) == k.exprs.ga(sn):
            var lt = k.const_levels(tn)
            var ls = k.const_levels(sn)
            if levels_equiv_list(k, lt, ls):
                k.work.settled["const"]()
                return True
    elif tk == .FVAR and sk == .FVAR:
        if tn == sn:
            k.work.settled["fvar"]()
            return True
    elif tk == .PROJ and sk == .PROJ:
        if k.exprs.ga(tn) == k.exprs.ga(sn) and k.exprs.gb(tn) == k.exprs.gb(sn):
            if lazy_delta_proj_reduction(k, k.exprs.gc(tn), k.exprs.gc(sn), k.exprs.ga(tn), Int(k.exprs.gb(tn))):
                k.work.settled["proj"]()
                return True
    if tk == .APP and sk == .APP and _same_projection(k, tn, sn) and attempt[A_PROJ, agree_unprojected](k, tn, sn):
        k.work.settled["proj"]()
        return True
    var tnn = whnf_core(k, tn)
    var snn = whnf_core(k, sn)
    if tnn != tn or snn != sn:
        k.work.settled["retry_whnf_core"]()
        return is_def_eq_core(k, tnn, snn)
    if is_def_eq_app(k, tn, sn):
        k.work.settled["app"]()
        return True
    if try_eta_expansion_core(k, tn, sn) or try_eta_expansion_core(k, sn, tn):
        k.work.settled["eta"]()
        return True
    if try_eta_struct_core(k, tn, sn) or try_eta_struct_core(k, sn, tn):
        k.work.settled["eta_struct"]()
        return True
    var sl = try_string_lit_expansion(k, tn, sn)
    if sl != .UNDEF:
        k.work.settled["string_lit"]()
        return sl == .TRUE
    if is_def_eq_unit_like(k, tn, sn):
        k.work.settled["unit_like"]()
        return True
    k.work.settled["not_equal"]()
    return False


def is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises -> Bool:
    # Most calls compare an expression with itself (`same` in a -D STATS run on the init
    # export). Answer those before the quick check and the union-find update, which has
    # nothing to record.
    if t == s:
        k.work.count["defeq"]()
        k.work.settled["same"]()
        return True
    var r = is_def_eq_core(k, t, s)
    if r:
        eqv_add(k, t, s)
    return r
