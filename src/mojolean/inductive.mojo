"""Inductive declarations and the quotient package.

`add_inductive` is a port of Lean4Lean's `AddInductive.run` (Lean4Lean/Inductive/Add.lean,
Apache-2.0). The checker derives recursors for mutual and nested inductive types and
compares them with the export.
"""

from mojolean.store import NONE, ExprKind
from mojolean.env import ConstInfo, DeclKind, QuotKind, Safety
from mojolean.kernel import Kernel
from mojolean.hashmap import U32Map, U64Map, EMPTY32
from mojolean.tc import reject, infer, whnf, is_def_eq, ensure_sort, ensure_type, sort_level, levels_equiv_list


struct IndSpec(Copyable, Movable):
    """One inductive type of a declaration block, as read from the export."""

    var name: UInt32
    var type: UInt32
    var num_params: Int
    var num_indices: Int
    var is_rec: Bool
    var is_reflexive: Bool
    var is_impredicative: Bool
    var is_k: Bool
    var has_projections: Bool
    var has_eta: Bool
    var has_large_elim: Bool
    var num_nested: Int
    var ctor_names: List[UInt32]
    var ctor_types: List[UInt32]

    def __init__(out self, name: UInt32, type: UInt32):
        self.name = name
        self.type = type
        self.num_params = 0
        self.num_indices = 0
        self.is_rec = False
        self.is_reflexive = False
        self.is_impredicative = False
        self.is_k = False
        self.has_projections = False
        self.has_eta = False
        self.has_large_elim = False
        self.num_nested = 0
        self.ctor_names = List[UInt32]()
        self.ctor_types = List[UInt32]()


struct RecSpec(Copyable, Movable):
    """An exported recursor, compared against the derived one."""

    var name: UInt32
    var lparams: List[UInt32]
    var type: UInt32
    var num_params: Int
    var num_indices: Int
    var num_motives: Int
    var num_minors: Int
    var k: Bool
    var rule_ctor: List[UInt32]
    var rule_nfields: List[Int]
    var rule_rhs: List[UInt32]

    def __init__(out self, name: UInt32, var lparams: List[UInt32], type: UInt32):
        self.name = name
        self.lparams = lparams^
        self.type = type
        self.num_params = 0
        self.num_indices = 0
        self.num_motives = 0
        self.num_minors = 0
        self.k = False
        self.rule_ctor = List[UInt32]()
        self.rule_nfields = List[Int]()
        self.rule_rhs = List[UInt32]()


def check_name(k: Kernel, n: UInt32) raises:
    if k.env.contains(n):
        reject("already declared: " + k.name_str(n))


def check_dup_lparams(k: Kernel, lparams: List[UInt32]) raises:
    for i in range(len(lparams)):
        for j in range(i):
            if lparams[i] == lparams[j]:
                reject("duplicate universe level parameter")


# ---------------------------------------------------------------------------
# occurrence helpers
# ---------------------------------------------------------------------------


def has_ind_occ(k: Kernel, t: UInt32, names: List[UInt32]) -> Bool:
    var seen = U32Map()
    return _has_ind_occ(k, t, names, seen)


def _has_ind_occ(k: Kernel, t: UInt32, names: List[UInt32], mut seen: U32Map) -> Bool:
    if seen.contains(t):
        return False
    seen.put(t, 1)
    var kind = k.exprs.k(t)
    match kind:
        case .CONST:
            var n = k.exprs.ga(t)
            for i in range(len(names)):
                if names[i] == n:
                    return True
            return False
        case .APP | .LAM | .PI:
            return _has_ind_occ(k, k.exprs.ga(t), names, seen) or _has_ind_occ(k, k.exprs.gb(t), names, seen)
        case .LET:
            return (
                _has_ind_occ(k, k.exprs.ga(t), names, seen)
                or _has_ind_occ(k, k.exprs.gb(t), names, seen)
                or _has_ind_occ(k, k.exprs.gc(t), names, seen)
            )
        case .PROJ:
            return _has_ind_occ(k, k.exprs.gc(t), names, seen)
        case .BVAR | .FVAR | .SORT | .NAT | .STR:
            return False


def _check_uniform_occurrences(
    k: Kernel, t: UInt32, names: List[UInt32], lvls: List[UInt32], nparams: Int,
    depth: Int, mut seen: U64Map,
) raises:
    var key = (UInt64(depth) << 32) | UInt64(t)
    if seen.contains(key):
        return
    seen.put(key, 1)
    var kind = k.exprs.k(t)
    if kind == .CONST or kind == .APP:
        var head = k.exprs.app_fn(t)
        if k.exprs.k(head) == .CONST and _contains(names, k.exprs.ga(head)):
            var args = k.exprs.app_args(t)
            if len(args) <= nparams:
                if len(args) != nparams or depth < nparams:
                    reject("inductive occurrence does not use the declared parameters")
                var actual = k.const_levels(head)
                if len(actual) != len(lvls):
                    reject("inductive occurrence does not use the declared universes")
                for i in range(len(lvls)):
                    if actual[i] != lvls[i]:
                        reject("inductive occurrence does not use the declared universes")
                for i in range(nparams):
                    if k.exprs.k(args[i]) != .BVAR or Int(k.exprs.ga(args[i])) != depth - 1 - i:
                        reject("inductive occurrence does not use the declared parameters")
                return
    match kind:
        case .APP:
            _check_uniform_occurrences(k, k.exprs.ga(t), names, lvls, nparams, depth, seen)
            _check_uniform_occurrences(k, k.exprs.gb(t), names, lvls, nparams, depth, seen)
        case .LAM | .PI:
            _check_uniform_occurrences(k, k.exprs.ga(t), names, lvls, nparams, depth, seen)
            _check_uniform_occurrences(k, k.exprs.gb(t), names, lvls, nparams, depth + 1, seen)
        case .LET:
            _check_uniform_occurrences(k, k.exprs.ga(t), names, lvls, nparams, depth, seen)
            _check_uniform_occurrences(k, k.exprs.gb(t), names, lvls, nparams, depth, seen)
            _check_uniform_occurrences(k, k.exprs.gc(t), names, lvls, nparams, depth + 1, seen)
        case .PROJ:
            _check_uniform_occurrences(k, k.exprs.gc(t), names, lvls, nparams, depth, seen)
        case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
            pass


def valid_ind_app_idx(
    k: Kernel,
    t: UInt32,
    i: Int,
    ind_consts: List[UInt32],
    ind_names: List[UInt32],
    params: List[UInt32],
    nindices: List[Int],
) -> Bool:
    var I = k.exprs.app_fn(t)
    if I != ind_consts[i]:
        return False
    var args = k.exprs.app_args(t)
    if len(args) != len(params) + nindices[i]:
        return False
    for j in range(len(params)):
        if args[j] != params[j]:
            return False
    for j in range(len(params), len(args)):
        if has_ind_occ(k, args[j], ind_names):
            return False
    return True


def valid_ind_app(
    k: Kernel, t: UInt32, ind_consts: List[UInt32], ind_names: List[UInt32], params: List[UInt32], nindices: List[Int]
) -> Int:
    for i in range(len(ind_consts)):
        if valid_ind_app_idx(k, t, i, ind_consts, ind_names, params, nindices):
            return i
    return -1


def rec_arg_idx(
    k: Kernel, t0: UInt32, ind_consts: List[UInt32], ind_names: List[UInt32], params: List[UInt32], nindices: List[Int]
) -> Int:
    var t = t0
    while k.exprs.k(t) == .PI:
        t = k.exprs.gb(t)
    return valid_ind_app(k, t, ind_consts, ind_names, params, nindices)


def check_positivity(
    k: Kernel, t0: UInt32, ind_consts: List[UInt32], ind_names: List[UInt32], params: List[UInt32], nindices: List[Int]
) raises:
    var t = t0
    while k.exprs.k(t) == .PI:
        if has_ind_occ(k, k.exprs.ga(t), ind_names):
            reject("non positive occurrence of the datatypes being declared")
        t = k.exprs.gb(t)
    if has_ind_occ(k, t, ind_names) and valid_ind_app(k, t, ind_consts, ind_names, params, nindices) < 0:
        reject("non valid occurrence of the datatypes being declared")


def consume_field_annotations(mut k: Kernel, t: UInt32) -> UInt32:
    if k.exprs.k(t) != .PI:
        return t
    var dom = k.consume_type_annotations(k.exprs.ga(t))
    var body = consume_field_annotations(k, k.exprs.gb(t))
    return k.exprs.pi(dom, body)


def deep_whnf_field(mut k: Kernel, t0: UInt32) raises -> UInt32:
    var fvars = List[UInt32]()
    var t = t0
    while True:
        k.tick()  # it may never end, as in `_is_unit_like_core`
        t = whnf(k, t)
        if k.exprs.k(t) != .PI:
            break
        var fv = k.mk_local(k.consume_type_annotations(k.exprs.ga(t)))
        fvars.append(fv)
        t = k.exprs.instantiate1(k.exprs.gb(t), fv)
    return k.mk_pi_fvars(fvars, t)


def map_ih_conclusion(
    mut k: Kernel,
    ui: UInt32,
    is_pi: Bool,
    heads: List[UInt32],
    t: UInt32,
    depth: Int,
    ind_consts: List[UInt32],
    ind_names: List[UInt32],
    params: List[UInt32],
    nindices: List[Int],
) -> UInt32:
    """Rebuild a recursive field's normal form `∀ xs, I params is` as `∀/λ xs, head_I is (ui xs)`."""
    if k.exprs.k(t) == .PI:
        var body = map_ih_conclusion(
            k, ui, is_pi, heads, k.exprs.gb(t), depth + 1, ind_consts, ind_names, params, nindices
        )
        if is_pi:
            return k.exprs.pi(k.exprs.ga(t), body)
        return k.exprs.lam(k.exprs.ga(t), body)
    var it = valid_ind_app(k, t, ind_consts, ind_names, params, nindices)
    var args = k.exprs.app_args(t)
    var head = k.exprs.mk_app_range(heads[it], args, len(params), len(args))
    var call = ui
    for i in range(depth):
        call = k.exprs.app(call, k.exprs.bvar(UInt32(depth - 1 - i)))
    return k.exprs.app(head, call)


# ---------------------------------------------------------------------------
# the inductive declaration
# ---------------------------------------------------------------------------


struct CheckedInductiveTypes(Movable):
    var names: List[UInt32]
    var consts: List[UInt32]
    var params: List[UInt32]
    var num_indices: List[Int]
    var result_level: UInt32

    def __init__(out self):
        self.names = List[UInt32]()
        self.consts = List[UInt32]()
        self.params = List[UInt32]()
        self.num_indices = List[Int]()
        self.result_level = 0


struct CheckedConstructors(Movable):
    # Flattened in inductive type order, then in constructor order.
    var types: List[UInt32]
    var fields: List[List[UInt32]]

    def __init__(out self):
        self.types = List[UInt32]()
        self.fields = List[List[UInt32]]()


struct RecursorInfo(Movable):
    var motives: List[UInt32]
    var indices: List[List[UInt32]]
    var majors: List[UInt32]
    var minors: List[UInt32]

    def __init__(out self):
        self.motives = List[UInt32]()
        self.indices = List[List[UInt32]]()
        self.majors = List[UInt32]()
        self.minors = List[UInt32]()


def _add_inductive_core(
    mut k: Kernel, lparams: List[UInt32], nparams: Int, types: List[IndSpec], is_unsafe: Bool, num_nested: Int
) raises -> List[ConstInfo]:
    """Check a (non-nested, possibly mutual) block, add its types and constructors to the
    environment, and return the derived recursors (not yet added)."""
    check_dup_lparams(k, lparams)
    var safety = Safety.UNSAFE if is_unsafe else Safety.SAFE
    k.reset(lparams.copy(), safety)

    var lvls = List[UInt32]()
    for i in range(len(lparams)):
        lvls.append(k.levels.param(lparams[i]))
    var ind = _check_inductive_types(k, types, lvls, nparams)
    var first_type = k.env.size()
    _declare_inductive_types(k, types, lparams, nparams, safety, num_nested, ind)
    var constructors = _check_constructors(k, types, nparams, is_unsafe, ind)
    if k.lean_438_rules:
        # The current block is opaque while checking its constructor types.
        for d in range(len(types)):
            k.env.consts[first_type + d].kind = .INDUCT
        k.reset(lparams.copy(), safety)
    _declare_constructors(k, types, lparams, nparams, safety)
    var k_target = _is_k_target(k, types, nparams, ind.result_level)
    var elim = _elimination_level(k, types, lparams, ind.result_level, constructors, k_target)
    var rec_info = _make_motives(k, types, nparams, elim[0], ind)
    _make_minors(k, types, lvls, nparams, ind, constructors, rec_info)
    var recursors = _make_recursors(
        k, types, lparams, lvls, nparams, safety, elim[0], elim[1], k_target,
        ind, constructors, rec_info,
    )
    if k.lean_438_rules:
        _check_derived_recursors(k, recursors, lvls, ind, constructors, rec_info)
        k.reset(lparams.copy(), safety)
    return recursors^


def _check_inductive_types(
    mut k: Kernel, types: List[IndSpec], lvls: List[UInt32], nparams: Int
) raises -> CheckedInductiveTypes:
    var ind = CheckedInductiveTypes()
    for d in range(len(types)):
        ind.names.append(types[d].name)
    for d in range(len(types)):
        var type = types[d].type
        _ = infer(k, type, False)
        var i = 0
        var nidx = 0
        var cur = whnf(k, type)
        while k.exprs.k(cur) == .PI:
            k.tick()  # it may never end, as in `_is_unit_like_core`
            var dom = k.exprs.ga(cur)
            var body = k.exprs.gb(cur)
            if i < nparams:
                if d == 0:
                    var p = k.mk_local(k.consume_type_annotations(dom))
                    ind.params.append(p)
                    cur = whnf(k, k.exprs.instantiate1(body, p))
                else:
                    if not is_def_eq(k, dom, k.fvar_type(ind.params[i])):
                        reject("parameters of all inductive datatypes must match")
                    cur = whnf(k, k.exprs.instantiate1(body, ind.params[i]))
                i += 1
            else:
                var a = k.mk_local(k.consume_type_annotations(dom))
                cur = whnf(k, k.exprs.instantiate1(body, a))
                nidx += 1
        if i != nparams:
            reject("number of parameters mismatch in inductive datatype declaration")
        var s = ensure_sort(k, cur, cur)
        var lvl = sort_level(k, s)
        if d == 0:
            ind.result_level = lvl
        elif not k.levels.is_equiv(lvl, ind.result_level):
            reject("mutually inductive types must live in the same universe")
        if types[d].num_indices >= 0 and types[d].num_indices != nidx:
            reject("exported number of indices disagrees with the derived one")
        ind.num_indices.append(nidx)
        ind.consts.append(k.mk_const(types[d].name, lvls))
    if k.lean_438_rules:
        var impredicative = types[0].is_impredicative
        if impredicative and not k.levels.is_always_zero(ind.result_level):
            reject("impredicative inductive type must live in Prop")
        for d in range(1, len(types)):
            if types[d].is_impredicative != impredicative or types[d].has_large_elim != types[0].has_large_elim:
                reject("mutual inductive types must agree on impredicativity and large elimination")
    return ind^


def _declare_inductive_types(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], nparams: Int,
    safety: Safety, num_nested: Int, ind: CheckedInductiveTypes,
) raises:
    var is_rec = False
    var is_refl = False
    for d in range(len(types)):
        for c in range(len(types[d].ctor_types)):
            var t = types[d].ctor_types[c]
            while k.exprs.k(t) == .PI:
                var dom = k.exprs.ga(t)
                if has_ind_occ(k, dom, ind.names):
                    is_rec = True
                    if k.exprs.k(dom) == .PI:
                        is_refl = True
                t = k.exprs.gb(t)
    for d in range(len(types)):
        check_name(k, types[d].name)
        var kind = DeclKind.AXIOM if k.lean_438_rules else DeclKind.INDUCT
        var ci = ConstInfo(kind, types[d].name, lparams.copy(), types[d].type)
        ci.safety = safety
        ci.num_params = nparams
        ci.num_indices = ind.num_indices[d]
        ci.all = ind.names.copy()
        ci.ctors = types[d].ctor_names.copy()
        ci.is_rec = is_rec
        ci.is_reflexive = is_refl
        if k.lean_438_rules:
            ci.is_impredicative = types[d].is_impredicative
            ci.has_large_elim = types[d].has_large_elim
            ci.has_projections = types[d].has_projections
            ci.has_eta = types[d].has_eta
            ci.k = types[d].is_k
            if ci.has_projections and (len(ci.ctors) != 1 or ci.num_indices != 0 or types[d].is_impredicative):
                reject("projectable inductive type must be predicative, with one constructor and no indices")
            if ci.has_eta and (not ci.has_projections or is_rec):
                reject("eta expansion requires a projectable, nonrecursive type")
        ci.num_nested = num_nested
        k.env.add(ci^)


def _check_constructors(
    mut k: Kernel, types: List[IndSpec], nparams: Int, is_unsafe: Bool, ind: CheckedInductiveTypes
) raises -> CheckedConstructors:
    var constructors = CheckedConstructors()
    var impredicative = types[0].is_impredicative if k.lean_438_rules else k.levels.is_always_zero(ind.result_level)
    for d in range(len(types)):
        for c in range(len(types[d].ctor_names)):
            var n = types[d].ctor_names[c]
            for c2 in range(c):
                if types[d].ctor_names[c2] == n:
                    reject("duplicate constructor name")
            var t = types[d].ctor_types[c]
            _ = infer(k, t, False)
            var ctype = t
            for j in range(nparams):
                if k.exprs.k(ctype) != .PI:
                    reject("invalid return type for constructor")
                var dom = k.exprs.instantiate_rev(k.exprs.ga(ctype), _prefix(ind.params, j))
                if not is_def_eq(k, dom, k.fvar_type(ind.params[j])):
                    reject("constructor does not match inductive datatype parameters")
                ctype = k.exprs.gb(ctype)
            ctype = consume_field_annotations(k, k.exprs.instantiate_rev(ctype, ind.params))
            var bvs = List[UInt32]()
            var fields = List[UInt32]()
            var cur = ctype
            while k.exprs.k(cur) == .PI:
                var dom = k.exprs.instantiate_rev(k.exprs.ga(cur), bvs)
                var s = ensure_type(k, dom)
                if not (impredicative or k.levels.is_geq(ind.result_level, sort_level(k, s))):
                    reject("universe level of constructor argument is too big for the inductive datatype")
                var ndom = deep_whnf_field(k, dom)
                if not is_unsafe:
                    check_positivity(k, ndom, ind.consts, ind.names, ind.params, ind.num_indices)
                var arg = k.mk_local(dom)
                fields.append(k.exprs.abstract(ndom, bvs))
                bvs.append(arg)
                cur = k.exprs.gb(cur)
            var res = k.exprs.instantiate_rev(cur, bvs)
            if not valid_ind_app_idx(k, res, d, ind.consts, ind.names, ind.params, ind.num_indices):
                reject("invalid return type for constructor")
            constructors.types.append(ctype)
            constructors.fields.append(fields^)
    return constructors^


def _declare_constructors(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], nparams: Int, safety: Safety
) raises:
    for d in range(len(types)):
        for c in range(len(types[d].ctor_names)):
            var n = types[d].ctor_names[c]
            check_name(k, n)
            var t = types[d].ctor_types[c]
            var arity = 0
            var cur = t
            while k.exprs.k(cur) == .PI:
                arity += 1
                cur = k.exprs.gb(cur)
            var ci = ConstInfo(DeclKind.CTOR, n, lparams.copy(), t)
            ci.safety = safety
            ci.induct = types[d].name
            ci.cidx = c
            ci.num_params = nparams
            ci.num_fields = arity - nparams
            k.env.add(ci^)


def _elimination_level(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], result_level: UInt32,
    constructors: CheckedConstructors, k_target: Bool,
) raises -> Tuple[UInt32, UInt32]:
    var large = k.levels.is_not_zero(result_level)
    if k.lean_438_rules:
        if types[0].has_large_elim:
            if types[0].is_impredicative:
                reject("impredicative inductive types cannot eliminate into an arbitrary universe")
            if not large:
                var nctors = len(types[0].ctor_names)
                if len(types) != 1 or (nctors != 0 and not (nctors == 1 and (types[0].has_eta or k_target))):
                    reject("inductive type does not support large elimination")
        large = types[0].has_large_elim
    elif not large:
        if len(types) == 1:
            var nctors = len(types[0].ctor_names)
            if nctors == 0:
                large = True
            elif nctors == 1:
                var fvs = List[UInt32]()
                var to_check = List[UInt32]()
                var cur = constructors.types[0]
                while k.exprs.k(cur) == .PI:
                    var dom = k.exprs.instantiate_rev(k.exprs.ga(cur), fvs)
                    var arg = k.mk_local(dom)
                    if not k.levels.is_always_zero(sort_level(k, ensure_type(k, dom))):
                        to_check.append(arg)
                    fvs.append(arg)
                    cur = k.exprs.gb(cur)
                var res_args = k.exprs.app_args(k.exprs.instantiate_rev(cur, fvs))
                large = True
                for i in range(len(to_check)):
                    var found = False
                    for j in range(len(res_args)):
                        if res_args[j] == to_check[i]:
                            found = True
                    if not found:
                        large = False
    var elim_level: UInt32 = 0
    var elim_param: UInt32 = NONE
    if large:
        var u = k.names.intern_dotted("u")
        var suffix = 1
        while _contains(lparams, u):
            u = k.names.intern_dotted("u_" + String(suffix))
            suffix += 1
        elim_param = u
        elim_level = k.levels.param(u)
    return (elim_level, elim_param)


def _is_k_target(k: Kernel, types: List[IndSpec], nparams: Int, result_level: UInt32) raises -> Bool:
    var k_target = False
    if len(types) == 1 and k.levels.is_always_zero(result_level) and len(types[0].ctor_names) == 1:
        var t = types[0].ctor_types[0]
        var i = 0
        k_target = True
        while k.exprs.k(t) == .PI:
            if i >= nparams:
                k_target = False
            i += 1
            t = k.exprs.gb(t)
    if k.lean_438_rules:
        for d in range(1, len(types)):
            if types[d].is_k != types[0].is_k:
                reject("mutual inductive types must agree on the K rule")
        if types[0].is_k and not k_target:
            reject("the K rule requires a single-constructor proposition with no fields")
        return types[0].is_k
    return k_target


def _make_motives(
    mut k: Kernel, types: List[IndSpec], nparams: Int, elim_level: UInt32, ind: CheckedInductiveTypes
) raises -> RecursorInfo:
    var info = RecursorInfo()
    for d in range(len(types)):
        var cur = whnf(k, types[d].type)
        var i = 0
        var indices = List[UInt32]()
        while k.exprs.k(cur) == .PI:
            if i < nparams:
                cur = whnf(k, k.exprs.instantiate1(k.exprs.gb(cur), ind.params[i]))
                i += 1
            else:
                var a = k.mk_local(k.consume_type_annotations(k.exprs.ga(cur)))
                indices.append(a)
                cur = whnf(k, k.exprs.instantiate1(k.exprs.gb(cur), a))
        var t_ty = k.exprs.mk_apps(k.exprs.mk_apps(ind.consts[d], ind.params), indices)
        var major = k.mk_local(k.consume_type_annotations(t_ty))
        var mi = indices.copy()
        mi.append(major)
        var motive_ty = k.mk_pi_fvars(mi, k.mk_sort(elim_level))
        info.motives.append(k.mk_local(k.consume_type_annotations(motive_ty)))
        info.indices.append(indices^)
        info.majors.append(major)
    return info^


def _open_constructor_fields(
    mut k: Kernel,
    ind: CheckedInductiveTypes,
    constructors: CheckedConstructors,
    ctor_offset: Int,
    mut fields: List[UInt32],
    mut recursive_args: List[UInt32],
    mut recursive_types: List[UInt32],
) raises -> UInt32:
    """Open the field telescope shared by the minor premises and recursor rules."""
    var cur = constructors.types[ctor_offset]
    while k.exprs.k(cur) == .PI:
        var arg = k.mk_local(k.exprs.instantiate_rev(k.exprs.ga(cur), fields))
        var domain = k.exprs.instantiate_rev(constructors.fields[ctor_offset][len(fields)], fields)
        if rec_arg_idx(k, domain, ind.consts, ind.names, ind.params, ind.num_indices) >= 0:
            recursive_args.append(arg)
            recursive_types.append(domain)
        fields.append(arg)
        cur = k.exprs.gb(cur)
    return cur


def _make_minors(
    mut k: Kernel, types: List[IndSpec], lvls: List[UInt32], nparams: Int,
    ind: CheckedInductiveTypes, constructors: CheckedConstructors, mut info: RecursorInfo,
) raises:
    var ctor_offset = 0
    for d in range(len(types)):
        for c in range(len(types[d].ctor_names)):
            var bu = List[UInt32]()
            var u_args = List[UInt32]()
            var u_types = List[UInt32]()
            var result = _open_constructor_fields(
                k, ind, constructors, ctor_offset, bu, u_args, u_types
            )
            var res = k.exprs.instantiate_rev(result, bu)
            var it = valid_ind_app(k, res, ind.consts, ind.names, ind.params, ind.num_indices)
            var res_args = k.exprs.app_args(res)
            var intro = k.exprs.mk_apps(k.exprs.mk_apps(k.mk_const(types[d].ctor_names[c], lvls), ind.params), bu)
            var motive_app = k.exprs.app(k.exprs.mk_app_range(info.motives[it], res_args, nparams, len(res_args)), intro)
            var v = List[UInt32]()
            for ui in range(len(u_args)):
                var vty = map_ih_conclusion(
                    k, u_args[ui], True, info.motives, u_types[ui], 0, ind.consts, ind.names, ind.params, ind.num_indices
                )
                v.append(k.mk_local(vty))
            var minor_ty = k.mk_pi_fvars(bu, k.mk_pi_fvars(v, motive_app))
            info.minors.append(k.mk_local(k.consume_type_annotations(minor_ty)))
            ctor_offset += 1


def _make_recursors(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], lvls: List[UInt32],
    nparams: Int, safety: Safety, elim_level: UInt32, elim_param: UInt32, k_target: Bool,
    ind: CheckedInductiveTypes, constructors: CheckedConstructors, info: RecursorInfo,
) raises -> List[ConstInfo]:
    var rec_lparams = List[UInt32]()
    var rec_lvls = List[UInt32]()
    if elim_param != NONE:
        rec_lparams.append(elim_param)
        rec_lvls.append(elim_level)
    for i in range(len(lparams)):
        rec_lparams.append(lparams[i])
        rec_lvls.append(lvls[i])
    var rec_apps = List[UInt32]()
    for d in range(len(types)):
        var rn = k.names.mk_str(types[d].name, "rec")
        var ra = k.mk_const(rn, rec_lvls)
        ra = k.exprs.mk_apps(ra, ind.params)
        ra = k.exprs.mk_apps(ra, info.motives)
        ra = k.exprs.mk_apps(ra, info.minors)
        rec_apps.append(ra)

    var ctor_offset = 0
    var minor_idx = 0
    var out_recs = List[ConstInfo]()
    for d in range(len(types)):
        var rn = k.names.mk_str(types[d].name, "rec")
        var tail = info.indices[d].copy()
        tail.append(info.majors[d])
        var concl = k.exprs.app(k.exprs.mk_apps(info.motives[d], info.indices[d]), info.majors[d])
        var ty = k.mk_pi_fvars(tail, concl)
        ty = k.mk_pi_fvars(info.minors, ty)
        ty = k.mk_pi_fvars(info.motives, ty)
        ty = k.mk_pi_fvars(ind.params, ty)
        var ci = ConstInfo(DeclKind.REC, rn, rec_lparams.copy(), ty)
        ci.safety = safety
        ci.num_params = nparams
        ci.num_indices = ind.num_indices[d]
        ci.num_motives = len(info.motives)
        ci.num_minors = len(info.minors)
        ci.all = ind.names.copy()
        ci.k = k_target
        ci.induct = types[d].name
        if k.lean_438_rules and elim_param == NONE:
            out_recs.append(ci^)
            continue
        for c in range(len(types[d].ctor_names)):
            var bu = List[UInt32]()
            var u_args = List[UInt32]()
            var u_types = List[UInt32]()
            _ = _open_constructor_fields(
                k, ind, constructors, ctor_offset, bu, u_args, u_types
            )
            var v = List[UInt32]()
            for ui in range(len(u_args)):
                v.append(
                    map_ih_conclusion(
                        k, u_args[ui], False, rec_apps, u_types[ui], 0, ind.consts, ind.names, ind.params, ind.num_indices
                    )
                )
            var body = k.exprs.mk_apps(k.exprs.mk_apps(info.minors[minor_idx], bu), v)
            var rhs = k.mk_lam_fvars(bu, body)
            rhs = k.mk_lam_fvars(info.minors, rhs)
            rhs = k.mk_lam_fvars(info.motives, rhs)
            rhs = k.mk_lam_fvars(ind.params, rhs)
            ci.rule_ctor.append(types[d].ctor_names[c])
            ci.rule_nfields.append(len(bu))
            ci.rule_rhs.append(rhs)
            ctor_offset += 1
            minor_idx += 1
        out_recs.append(ci^)
    return out_recs^


def _check_derived_recursors(
    mut k: Kernel, recs: List[ConstInfo], lvls: List[UInt32], ind: CheckedInductiveTypes,
    constructors: CheckedConstructors, info: RecursorInfo,
) raises:
    for r in range(len(recs)):
        check_name(k, recs[r].name)
        k.env.add(recs[r].copy())
    var ctor_offset = 0
    for r in range(len(recs)):
        k.reset(recs[r].lparams.copy(), recs[r].safety)
        _ = ensure_type(k, recs[r].type)
        var rec_levels = List[UInt32]()
        for i in range(len(recs[r].lparams)):
            rec_levels.append(k.levels.param(recs[r].lparams[i]))
        var rec = k.mk_const(recs[r].name, rec_levels)
        rec = k.exprs.mk_apps(k.exprs.mk_apps(k.exprs.mk_apps(rec, ind.params), info.motives), info.minors)
        for c in range(len(recs[r].rule_ctor)):
            var fields = List[UInt32]()
            var cur = constructors.types[ctor_offset + c]
            while k.exprs.k(cur) == .PI:
                fields.append(k.mk_local(k.exprs.instantiate_rev(k.exprs.ga(cur), fields)))
                cur = k.exprs.gb(cur)
            var args = k.exprs.app_args(k.exprs.instantiate_rev(cur, fields))
            var intro = k.exprs.mk_apps(k.exprs.mk_apps(k.mk_const(recs[r].rule_ctor[c], lvls), ind.params), fields)
            var lhs = k.exprs.app(k.exprs.mk_app_range(rec, args, len(ind.params), len(args)), intro)
            var expected = infer(k, lhs, True)
            var reduct = whnf(k, lhs)
            if not is_def_eq(k, expected, infer(k, reduct, True)):
                reject("generated recursor rule does not preserve the type")
        ctor_offset += len(k.env.consts[k.env.find(recs[r].induct)].ctors)
    for r in range(len(recs)):
        k.env.remove(recs[r].name)
        _ = k.env.consts.pop()


# ---------------------------------------------------------------------------
# nested inductive types (port of Lean4Lean's ElimNestedInductive and restoreNested)
# ---------------------------------------------------------------------------


struct NestedState(Movable):
    var new_types: List[IndSpec]
    var aux_key: List[UInt32]  # the nested occurrence each auxiliary type stands for, open over `params`
    var aux_name: List[UInt32]
    var next_idx: Int
    var lvls: List[UInt32]
    var params: List[UInt32]

    def __init__(out self, var new_types: List[IndSpec], var lvls: List[UInt32]):
        self.new_types = new_types^
        self.aux_key = List[UInt32]()
        self.aux_name = List[UInt32]()
        self.next_idx = 1
        self.lvls = lvls^
        self.params = List[UInt32]()

    def aux_index(self, n: UInt32) -> Int:
        for i in range(len(self.aux_name)):
            if self.aux_name[i] == n:
                return i
        return -1


def _new_type_names(st: NestedState) -> List[UInt32]:
    var out = List[UInt32]()
    for i in range(len(st.new_types)):
        out.append(st.new_types[i].name)
    return out^


def _is_nested_app(mut k: Kernel, st: NestedState, e: UInt32) raises -> Int:
    if k.exprs.k(e) != .APP:
        return -1
    var f = k.exprs.app_fn(e)
    if k.exprs.k(f) != .CONST:
        return -1
    var ind_idx = k.env.find(k.exprs.ga(f))
    if ind_idx < 0:
        return -1
    ref ind = k.env.consts[ind_idx]
    if ind.kind != .INDUCT:
        return -1
    var args = k.exprs.app_args(e)
    var np = ind.num_params
    if np > len(args):
        return -1
    var names = _new_type_names(st)
    var nested = False
    var loose = False
    for i in range(np):
        if k.exprs.has_loose(args[i]):
            loose = True
        if has_ind_occ(k, args[i], names):
            nested = True
    if not nested:
        return -1
    if loose:
        reject("invalid nested inductive datatype, nested inductive datatypes parameters cannot contain local variables")
    return ind_idx


def _inst_forall_params(mut k: Kernel, e: UInt32, hi: Int, args: List[UInt32]) raises -> UInt32:
    var r = e
    for _ in range(hi):
        if k.exprs.k(r) != .PI:
            reject("invalid nested inductive datatype, ill-formed declaration")
        r = k.exprs.gb(r)
    var sub = _prefix(args, hi)
    return k.exprs.instantiate_rev(r, sub)


def _mk_unique_name(mut k: Kernel, mut st: NestedState, n: UInt32) -> UInt32:
    var i = st.next_idx
    while True:
        var r = k.names.append_index_after(n, i)
        if not k.env.contains(r):
            st.next_idx = i + 1
            return r
        i += 1


def _replace_if_nested(mut k: Kernel, mut st: NestedState, As: List[UInt32], e: UInt32) raises -> UInt32:
    var ind_idx = _is_nested_app(k, st, e)
    if ind_idx < 0:
        return NONE
    var f = k.exprs.app_fn(e)
    var args = k.exprs.app_args(e)
    var I_name = k.exprs.ga(f)
    var I_lvls = k.const_levels(f)
    if len(I_lvls) != len(k.env.consts[ind_idx].lparams):
        reject("invalid nested inductive datatype, incorrect number of universe levels")
    var I_np = k.env.consts[ind_idx].num_params
    var IAs = k.exprs.mk_app_range(f, args, 0, I_np)
    var Iparams = k.exprs.instantiate_rev(k.exprs.abstract(IAs, As), st.params)
    for j in range(len(st.aux_key)):
        if st.aux_key[j] == Iparams:
            var aux = k.exprs.mk_apps(k.mk_const(st.aux_name[j], st.lvls), As)
            return k.exprs.mk_app_range(aux, args, I_np, len(args))
    var result = NONE
    var all_names = k.env.consts[ind_idx].all.copy()
    var nested_prefix = k.names.intern_dotted("_nested")
    for jn in range(len(all_names)):
        var J_name = all_names[jn]
        var Ji = k.env.find(J_name)
        if Ji < 0:
            reject("invalid nested inductive datatype")
        var J = k.mk_const(J_name, I_lvls)
        var JAs = k.exprs.mk_app_range(J, args, 0, I_np)
        var auxJ = _mk_unique_name(k, st, k.names.append(nested_prefix, J_name))
        var jlp = k.env.consts[Ji].lparams.copy()
        var auxJ_type = k.instantiate_lparams(k.env.consts[Ji].type, jlp, I_lvls)
        auxJ_type = k.mk_pi_fvars(As, _inst_forall_params(k, auxJ_type, I_np, args))
        var key = k.exprs.instantiate_rev(k.exprs.abstract(JAs, As), st.params)
        st.aux_key.append(key)
        st.aux_name.append(auxJ)
        if J_name == I_name:
            var aux = k.exprs.mk_apps(k.mk_const(auxJ, st.lvls), As)
            result = k.exprs.mk_app_range(aux, args, I_np, len(args))
        var spec = IndSpec(auxJ, auxJ_type)
        spec.num_params = len(As)
        spec.num_indices = -1
        if k.lean_438_rules:
            spec.is_impredicative = st.new_types[0].is_impredicative
            spec.has_large_elim = st.new_types[0].has_large_elim
            spec.is_k = k.env.consts[Ji].k
            spec.has_projections = k.env.consts[Ji].has_projections
        var jctors = k.env.consts[Ji].ctors.copy()
        for c in range(len(jctors)):
            var ci = k.env.find(jctors[c])
            var clp = k.env.consts[ci].lparams.copy()
            var ctype = k.instantiate_lparams(k.env.consts[ci].type, clp, I_lvls)
            ctype = k.mk_pi_fvars(As, _inst_forall_params(k, ctype, I_np, args))
            spec.ctor_names.append(k.names.replace_prefix(jctors[c], J_name, auxJ))
            spec.ctor_types.append(ctype)
        st.new_types.append(spec^)
    return result


def _replace_all_nested(
    mut k: Kernel, mut st: NestedState, As: List[UInt32], e: UInt32, mut cache: U32Map
) raises -> UInt32:
    var hit = cache.get(e)
    if hit != EMPTY32:
        return hit
    var r = _replace_if_nested(k, st, As, e)
    if r == NONE:
        var kind = k.exprs.k(e)
        match kind:
            case .APP:
                var f = _replace_all_nested(k, st, As, k.exprs.ga(e), cache)
                var x = _replace_all_nested(k, st, As, k.exprs.gb(e), cache)
                r = k.exprs.app(f, x)
            case .LAM | .PI:
                var t = _replace_all_nested(k, st, As, k.exprs.ga(e), cache)
                var body = _replace_all_nested(k, st, As, k.exprs.gb(e), cache)
                r = k.exprs.lam(t, body) if kind == .LAM else k.exprs.pi(t, body)
            case .LET:
                var t = _replace_all_nested(k, st, As, k.exprs.ga(e), cache)
                var v = _replace_all_nested(k, st, As, k.exprs.gb(e), cache)
                var body = _replace_all_nested(k, st, As, k.exprs.gc(e), cache)
                r = k.exprs.let_(t, v, body)
            case .PROJ:
                var s = _replace_all_nested(k, st, As, k.exprs.gc(e), cache)
                r = k.exprs.proj(k.exprs.ga(e), k.exprs.gb(e), s)
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                r = e
    cache.put(e, r)
    return r


def _open_params(mut k: Kernel, e: UInt32, n: Int, binder_kind: ExprKind, mut As: List[UInt32]) raises -> UInt32:
    """Check each binder before opening it. Rebuilding a constructor type with
    mk_pi_fvars would otherwise turn a lambda in the export into a forall."""
    var cur = e
    for _ in range(n):
        if k.exprs.k(cur) != binder_kind:
            var expected = "forall" if binder_kind == .PI else "lambda"
            reject("invalid inductive parameter binder, expected " + String(expected))
        var a = k.mk_local(k.exprs.ga(cur))
        As.append(a)
        cur = k.exprs.instantiate1(k.exprs.gb(cur), a)
    return cur


def _uses_nested_aux(k: Kernel, e: UInt32, mut seen: U32Map) -> Bool:
    if seen.contains(e):
        return False
    seen.put(e, 1)
    var kind = k.exprs.k(e)
    match kind:
        case .CONST:
            return k.names.has_prefix_str(k.exprs.ga(e), "_nested")
        case .PROJ:
            return k.names.has_prefix_str(k.exprs.ga(e), "_nested") or _uses_nested_aux(k, k.exprs.gc(e), seen)
        case .APP | .LAM | .PI:
            return _uses_nested_aux(k, k.exprs.ga(e), seen) or _uses_nested_aux(k, k.exprs.gb(e), seen)
        case .LET:
            return (
                _uses_nested_aux(k, k.exprs.ga(e), seen)
                or _uses_nested_aux(k, k.exprs.gb(e), seen)
                or _uses_nested_aux(k, k.exprs.gc(e), seen)
            )
        case .BVAR | .FVAR | .SORT | .NAT | .STR:
            return False


def _restore_rec(
    mut k: Kernel,
    st: NestedState,
    rec_old: List[UInt32],
    rec_new: List[UInt32],
    As: List[UInt32],
    t: UInt32,
    mut cache: U32Map,
) raises -> UInt32:
    var hit = cache.get(t)
    if hit != EMPTY32:
        return hit
    var kind = k.exprs.k(t)
    var nparams = len(st.params)
    var r = NONE
    if kind == .CONST:
        var c = k.exprs.ga(t)
        for i in range(len(rec_old)):
            if rec_old[i] == c:
                r = k.mk_const(rec_new[i], k.const_levels(t))
    if r == NONE:
        var head = k.exprs.app_fn(t)
        if k.exprs.k(head) == .CONST:
            var c = k.exprs.ga(head)
            var j = st.aux_index(c)
            if j >= 0:
                var args = k.exprs.app_args(t)
                var nested = k.exprs.instantiate_rev(k.exprs.abstract(st.aux_key[j], st.params), As)
                r = k.exprs.mk_app_range(nested, args, nparams, len(args))
            else:
                var ci = k.env.find(c)
                if ci >= 0 and k.env.consts[ci].kind == .CTOR:
                    var j2 = st.aux_index(k.env.consts[ci].induct)
                    if j2 >= 0:
                        var args = k.exprs.app_args(t)
                        var nested = k.exprs.instantiate_rev(k.exprs.abstract(st.aux_key[j2], st.params), As)
                        var I = k.exprs.app_fn(nested)
                        var I_args = k.exprs.app_args(nested)
                        var c2 = k.mk_const(k.names.replace_prefix(c, st.aux_name[j2], k.exprs.ga(I)), k.const_levels(I))
                        r = k.exprs.mk_app_range(k.exprs.mk_apps(c2, I_args), args, nparams, len(args))
    if r == NONE:
        match kind:
            case .APP:
                var f = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.ga(t), cache)
                var x = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.gb(t), cache)
                r = k.exprs.app(f, x)
            case .LAM | .PI:
                var ty = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.ga(t), cache)
                var body = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.gb(t), cache)
                r = k.exprs.lam(ty, body) if kind == .LAM else k.exprs.pi(ty, body)
            case .LET:
                var ty = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.ga(t), cache)
                var v = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.gb(t), cache)
                var body = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.gc(t), cache)
                r = k.exprs.let_(ty, v, body)
            case .PROJ:
                var s = _restore_rec(k, st, rec_old, rec_new, As, k.exprs.gc(t), cache)
                r = k.exprs.proj(k.exprs.ga(t), k.exprs.gb(t), s)
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                r = t
    cache.put(t, r)
    return r


def _restore_nested(
    mut k: Kernel, st: NestedState, rec_old: List[UInt32], rec_new: List[UInt32], e: UInt32, binder_kind: ExprKind
) raises -> UInt32:
    var As = List[UInt32]()
    var body = _open_params(k, e, len(st.params), binder_kind, As)
    var cache = U32Map()
    var r = _restore_rec(k, st, rec_old, rec_new, As, body, cache)
    return k.mk_pi_fvars(As, r) if binder_kind == .PI else k.mk_lam_fvars(As, r)


def add_inductive(
    mut k: Kernel, lparams: List[UInt32], nparams: Int, types: List[IndSpec], recs: List[RecSpec], is_unsafe: Bool
) raises:
    for t in range(len(types)):
        for c in range(len(types[t].ctor_types)):
            var seen = U32Map()
            if _uses_nested_aux(k, types[t].ctor_types[c], seen):
                reject("invalid declaration, it uses the reserved prefix '_nested'")
    var lvls = List[UInt32]()
    for i in range(len(lparams)):
        lvls.append(k.levels.param(lparams[i]))
    if k.lean_438_rules:
        var names = List[UInt32]()
        for t in range(len(types)):
            names.append(types[t].name)
        var seen = U64Map()
        for t in range(len(types)):
            for c in range(len(types[t].ctor_types)):
                _check_uniform_occurrences(k, types[t].ctor_types[c], names, lvls, nparams, 0, seen)
    var st = NestedState(types.copy(), lvls^)
    k.reset(lparams.copy(), Safety.UNSAFE if is_unsafe else Safety.SAFE)
    _ = _open_params(k, types[0].type, nparams, .PI, st.params)
    var i = 0
    while i < len(st.new_types):
        # With a constructor `J (J a) → J a`, each type adds one more. It is compared with all before.
        k.charge(i + 1)
        var nctors = len(st.new_types[i].ctor_types)
        for c in range(nctors):
            var As = List[UInt32]()
            var body = _open_params(k, st.new_types[i].ctor_types[c], nparams, .PI, As)
            var cache = U32Map()
            var nb = _replace_all_nested(k, st, As, body, cache)
            st.new_types[i].ctor_types[c] = k.mk_pi_fvars(As, nb)
        i += 1
    var num_nested = len(st.aux_name)
    for t in range(len(types)):
        if types[t].num_nested != num_nested:
            reject("exported numNested disagrees with the derived value")
    var derived = _add_inductive_core(k, lparams, nparams, st.new_types, is_unsafe, num_nested)
    var ntypes = len(types)
    if num_nested == 0:
        for d in range(len(derived)):
            _compare_rec(k, derived[d], recs)
            check_name(k, derived[d].name)
            k.env.add(derived[d].copy())
        return
    # map auxiliary recursor names to `Main.rec_i`
    var rec_old = List[UInt32]()
    var rec_new = List[UInt32]()
    var main_rec = k.names.mk_str(types[0].name, "rec")
    for a in range(num_nested):
        rec_old.append(k.names.mk_str(st.new_types[ntypes + a].name, "rec"))
        rec_new.append(k.names.append_index_after(main_rec, a + 1))
    var orig_names = List[UInt32]()
    for t in range(ntypes):
        orig_names.append(types[t].name)
    var final_recs = List[ConstInfo]()
    for d in range(len(derived)):
        var ci = derived[d].copy()
        ci.type = _restore_nested(k, st, rec_old, rec_new, ci.type, .PI)
        for r in range(len(ci.rule_rhs)):
            ci.rule_rhs[r] = _restore_nested(k, st, rec_old, rec_new, ci.rule_rhs[r], .LAM)
        ci.all = orig_names.copy()
        if d >= ntypes:
            var a = d - ntypes
            ci.name = rec_new[a]
            ci.induct = k.exprs.ga(k.exprs.app_fn(st.aux_key[a]))
            for r in range(len(ci.rule_ctor)):
                var c = ci.rule_ctor[r]
                var cc = k.env.find(c)
                var j2 = st.aux_index(k.env.consts[cc].induct)
                var I = k.exprs.app_fn(st.aux_key[j2])
                ci.rule_ctor[r] = k.names.replace_prefix(c, st.aux_name[j2], k.exprs.ga(I))
        final_recs.append(ci^)
    # drop the auxiliary types and constructors; the original types list only themselves
    for a in range(num_nested):
        var spec_i = ntypes + a
        for c in range(len(st.new_types[spec_i].ctor_names)):
            k.env.remove(st.new_types[spec_i].ctor_names[c])
        k.env.remove(st.new_types[spec_i].name)
    for t in range(ntypes):
        var ind_idx = k.env.find(types[t].name)
        k.env.consts[ind_idx].all = orig_names.copy()
        for c in range(len(types[t].ctor_names)):
            var cc = k.env.find(types[t].ctor_names[c])
            k.env.consts[cc].type = types[t].ctor_types[c]
    for d in range(len(final_recs)):
        _compare_rec(k, final_recs[d], recs)
        check_name(k, final_recs[d].name)
        k.env.add(final_recs[d].copy())
    # the nested occurrences themselves must be well-typed
    for a in range(num_nested):
        _ = infer(k, st.aux_key[a], False)
    if k.lean_438_rules:
        for t in range(ntypes):
            for c in range(len(types[t].ctor_types)):
                _ = ensure_type(k, types[t].ctor_types[c])
        for r in range(len(final_recs)):
            k.reset(final_recs[r].lparams.copy(), final_recs[r].safety)
            _ = ensure_type(k, final_recs[r].type)
            for rule in range(len(final_recs[r].rule_rhs)):
                _ = infer(k, final_recs[r].rule_rhs[rule], False)


def _prefix(xs: List[UInt32], n: Int) -> List[UInt32]:
    var r = List[UInt32](capacity=n)
    for i in range(n):
        r.append(xs[i])
    return r^


def _contains(xs: List[UInt32], x: UInt32) -> Bool:
    for i in range(len(xs)):
        if xs[i] == x:
            return True
    return False


def _same_term(mut k: Kernel, x: UInt32, y: UInt32) raises -> Bool:
    """Are the terms the same, up to binder names, annotations, metadata and equivalent universe
    levels? Lean compares levels exactly, but which ones it simplifies when it derives a recursor
    depends on whether two levels are the same object in memory, so the ids cannot tell."""
    var todo: List[UInt32] = [x, y]
    var seen = U64Map()
    while len(todo) > 0:
        var b = todo.pop()
        var a = todo.pop()
        if a == b:
            continue
        var kind = k.exprs.k(a)
        if k.exprs.k(b) != kind:
            return False
        var key = (UInt64(a) << 32) | UInt64(b)
        if seen.contains(key):
            continue
        seen.put(key, 0)
        match kind:
            case .SORT:
                if not k.levels.is_equiv(k.exprs.ga(a), k.exprs.ga(b)):
                    return False
            case .CONST:
                if k.exprs.ga(a) != k.exprs.ga(b) or not levels_equiv_list(k, k.const_levels(a), k.const_levels(b)):
                    return False
            case .APP | .LAM | .PI | .LET:
                todo += [k.exprs.ga(a), k.exprs.ga(b), k.exprs.gb(a), k.exprs.gb(b)]
                if kind == .LET:
                    todo += [k.exprs.gc(a), k.exprs.gc(b)]
            case .PROJ:
                if k.exprs.ga(a) != k.exprs.ga(b) or k.exprs.gb(a) != k.exprs.gb(b):
                    return False
                todo += [k.exprs.gc(a), k.exprs.gc(b)]
            case .BVAR | .FVAR | .NAT | .STR:
                return False
    return True


def _compare_rec(mut k: Kernel, ours: ConstInfo, recs: List[RecSpec]) raises:
    """The exported recursor must be the derived one, as in Lean's `checkPostponedRecursors`: a type
    or rule that is only definitionally equal is rejected."""
    var found = -1
    for i in range(len(recs)):
        if recs[i].name == ours.name:
            found = i
    if found < 0:
        reject("recursor missing from the export: " + k.name_str(ours.name))
    if len(recs[found].lparams) != len(ours.lparams):
        reject("recursor universe parameters disagree")
    for i in range(len(ours.lparams)):
        if recs[found].lparams[i] != ours.lparams[i]:
            reject("recursor universe parameters disagree")
    if (
        recs[found].num_params != ours.num_params
        or recs[found].num_indices != ours.num_indices
        or recs[found].num_motives != ours.num_motives
        or recs[found].num_minors != ours.num_minors
        or recs[found].k != ours.k
    ):
        reject("recursor metadata disagrees with the derived recursor")
    if len(recs[found].rule_ctor) != len(ours.rule_ctor):
        reject("recursor rules disagree")
    if not _same_term(k, recs[found].type, ours.type):
        reject("recursor type disagrees with the derived recursor")
    for i in range(len(ours.rule_ctor)):
        if recs[found].rule_ctor[i] != ours.rule_ctor[i] or recs[found].rule_nfields[i] != ours.rule_nfields[i]:
            reject("recursor rules disagree")
        if not _same_term(k, recs[found].rule_rhs[i], ours.rule_rhs[i]):
            reject("recursor rule disagrees with the derived rule")


# ---------------------------------------------------------------------------
# quotients
# ---------------------------------------------------------------------------


def _arrow(mut k: Kernel, a: UInt32, b: UInt32) -> UInt32:
    return k.exprs.pi(a, k.exprs.lift(b, 0, 1))


def check_eq_type(mut k: Kernel) raises:
    var ei = k.env.find(k.n_Eq)
    if ei < 0 or k.env.consts[ei].kind != .INDUCT:
        reject("failed to initialize quot module, environment does not have 'Eq' type")
    if len(k.env.consts[ei].lparams) != 1 or len(k.env.consts[ei].ctors) != 1:
        reject("failed to initialize quot module, unexpected 'Eq' type")
    var u = k.levels.param(k.env.consts[ei].lparams[0])
    var alpha = k.mk_local(k.mk_sort(u))
    var fv = List[UInt32]()
    fv.append(alpha)
    var expected = k.mk_pi_fvars(fv, _arrow(k, alpha, _arrow(k, alpha, k.e_prop)))
    if k.env.consts[ei].type != expected:
        reject("failed to initialize quot module, 'Eq' has an unexpected type")
    var ri = k.env.find(k.env.consts[ei].ctors[0])
    if ri < 0 or len(k.env.consts[ri].lparams) != 1:
        reject("failed to initialize quot module, unexpected 'Eq' constructor")
    var u2 = k.levels.param(k.env.consts[ri].lparams[0])
    var alpha2 = k.mk_local(k.mk_sort(u2))
    var a = k.mk_local(alpha2)
    var ls = List[UInt32]()
    ls.append(u2)
    var eq_app = k.exprs.app(k.exprs.app(k.exprs.app(k.mk_const(k.n_Eq, ls), alpha2), a), a)
    var fv2 = List[UInt32]()
    fv2.append(alpha2)
    fv2.append(a)
    var expected_refl = k.mk_pi_fvars(fv2, eq_app)
    if k.env.consts[ri].type != expected_refl:
        reject("failed to initialize quot module, unexpected type for 'Eq' constructor")


def expected_quot_type(mut k: Kernel, kind: QuotKind, lparams: List[UInt32]) raises -> UInt32:
    var u = k.levels.param(lparams[0])
    var lu = List[UInt32]()
    lu.append(u)
    var alpha = k.mk_local(k.mk_sort(u))
    var rel_ty = _arrow(k, alpha, _arrow(k, alpha, k.e_prop))
    var r = k.mk_local(rel_ty)
    var fv = List[UInt32]()
    fv.append(alpha)
    fv.append(r)
    if kind == .TYPE:
        if k.lean_438_rules:
            return k.mk_pi_fvars(fv, k.mk_sort(k.levels.max_raw(k.levels.succ(0), u)))
        return k.mk_pi_fvars(fv, k.mk_sort(u))
    var quot_r = k.exprs.app(k.exprs.app(k.mk_const(k.n_Quot, lu), alpha), r)
    var a = k.mk_local(alpha)
    if kind == .CTOR:
        fv.append(a)
        return k.mk_pi_fvars(fv, quot_r)
    if kind == .LIFT:
        var v = k.levels.param(lparams[1])
        var lv = List[UInt32]()
        lv.append(v)
        var beta = k.mk_local(k.mk_sort(v))
        var f = k.mk_local(_arrow(k, alpha, beta))
        var b = k.mk_local(alpha)
        var rab = k.exprs.app(k.exprs.app(r, a), b)
        var fa = k.exprs.app(f, a)
        var fb = k.exprs.app(f, b)
        var eq = k.exprs.app(k.exprs.app(k.exprs.app(k.mk_const(k.n_Eq, lv), beta), fa), fb)
        var ab = List[UInt32]()
        ab.append(a)
        ab.append(b)
        var sanity = k.mk_pi_fvars(ab, _arrow(k, rab, eq))
        fv.append(beta)
        fv.append(f)
        return k.mk_pi_fvars(fv, _arrow(k, sanity, _arrow(k, quot_r, beta)))
    # Quot.ind
    var beta = k.mk_local(_arrow(k, quot_r, k.e_prop))
    var mk_a = k.exprs.app(k.exprs.app(k.exprs.app(k.mk_const(k.n_Quot_mk, lu), alpha), r), a)
    var av = List[UInt32]()
    av.append(a)
    var all_quot = k.mk_pi_fvars(av, k.exprs.app(beta, mk_a))
    var q = k.mk_local(quot_r)
    var qv = List[UInt32]()
    qv.append(q)
    var concl = k.mk_pi_fvars(qv, k.exprs.app(beta, q))
    fv.append(beta)
    return k.mk_pi_fvars(fv, k.exprs.pi(all_quot, k.exprs.lift(concl, 0, 1)))


def add_quot(mut k: Kernel, name: UInt32, var lparams: List[UInt32], type: UInt32, kind: QuotKind) raises:
    var expected_name: UInt32
    var place: Int
    var nl = 1
    match kind:
        case .TYPE:
            expected_name = k.n_Quot
            place = 0
        case .CTOR:
            expected_name = k.n_Quot_mk
            place = 1
        case .LIFT:
            expected_name = k.n_Quot_lift
            place = 2
            nl = 2
        case .IND:
            expected_name = k.n_Quot_ind
            place = 3
    if name != expected_name:
        reject("unexpected quotient declaration name")
    check_name(k, name)
    # Lean adds the four quotient constants together, after checking `Eq`. Each one's expected
    # type names the ones before it, so they must all be quotient constants, in this order
    # (other declarations may come between them).
    if place != k.env.quot_added:
        reject("quotient declarations must come in the order Quot, Quot.mk, Quot.lift, Quot.ind")
    if len(lparams) != nl:
        reject("unexpected universe parameters for quotient declaration")
    check_dup_lparams(k, lparams)
    if kind == .TYPE:
        check_eq_type(k)
    k.reset(lparams.copy(), .SAFE)
    var expected = expected_quot_type(k, kind, lparams)
    # Interned expressions ignore binder names and info, so this is leanchecker's exact check.
    if type != expected:
        reject("quotient declaration has an unexpected type")
    k.env.add(ConstInfo(DeclKind.QUOT, name, lparams^, type))
    k.env.quot_added += 1
    k.env.quot_init = k.env.quot_added == 4
