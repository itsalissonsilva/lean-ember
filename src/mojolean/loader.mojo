"""Reading a lean4export NDJSON stream and checking its declarations in order.

Names, levels and expressions are interned as they are read; the export's indices are
mapped to internal ids. Each declaration is checked when its line is reached, against
the environment of the declarations before it.
"""

from std.time import perf_counter_ns
from mojolean.store import NONE
from mojolean.env import (
    ConstInfo,
    C_AXIOM,
    C_DEFN,
    C_THM,
    C_OPAQUE,
    C_INDUCT,
    C_CTOR,
    C_REC,
    H_OPAQUE,
    H_ABBREV,
    H_REGULAR,
    SAFE,
    UNSAFE,
    PARTIAL,
    Q_TYPE,
    Q_CTOR,
    Q_LIFT,
    Q_IND,
)
from mojolean.kernel import Kernel
from mojolean.json import Json, J_STR, J_OBJ
from mojolean.tc import reject, decline, infer, ensure_sort, is_def_eq, is_prop, is_nat_bin_op
from mojolean.inductive import IndSpec, RecSpec, add_inductive, add_quot, check_name, check_dup_lparams
from mojolean.bignat import nat_from_decimal
from mojolean.pp import pp
from mojolean.nbe import nbe_selfcheck
from mojolean.nat_primitives import NatReference, matches_any, is_nat_type_name, check_nat_inductives
from mojolean.nat_reference import nat_references
from mojolean.primitives import (
    check_reserved_name, check_bool_inductives, is_string_primitive, check_string_primitive
)


struct Pending(Copyable, Movable):
    var idx: Int
    var safety: UInt8

    def __init__(out self, idx: Int, safety: UInt8):
        self.idx = idx
        self.safety = safety


struct Loader(Movable):
    var name_map: List[UInt32]
    var level_map: List[UInt32]
    var expr_map: List[UInt32]
    var pending: List[Pending]
    var nat_refs: List[NatReference]
    var decls: Int
    var line_no: Int
    var current: String
    var check_ns: Int  # time spent checking declarations (the rest is parsing)

    def __init__(out self):
        self.name_map = List[UInt32]()
        self.name_map.append(0)
        self.level_map = List[UInt32]()
        self.level_map.append(0)
        self.expr_map = List[UInt32]()
        self.pending = List[Pending]()
        self.nat_refs = List[NatReference]()
        self.decls = 0
        self.line_no = 0
        self.current = String("")
        self.check_ns = 0


def _set(mut m: List[UInt32], i: Int, v: UInt32):
    while len(m) <= i:
        m.append(NONE)
    m[i] = v


def _get(m: List[UInt32], i: Int, what: String) raises -> UInt32:
    if i < 0 or i >= len(m) or m[i] == NONE:
        reject("reference to undefined " + what + " #" + String(i))
    return m[i]


def _name(ld: Loader, j: Json, v: Int) raises -> UInt32:
    return _get(ld.name_map, j.int_of(v), "name")


def _names(ld: Loader, j: Json, arr: Int) raises -> List[UInt32]:
    var out = List[UInt32]()
    for e in j.elems(arr):
        out.append(_name(ld, j, e))
    return out^


def _expr(ld: Loader, j: Json, obj: Int, key: String) raises -> UInt32:
    return _get(ld.expr_map, j.int_at(obj, key), "expression")


def _obj_ints(mut j: Json, k1: StringSpan, k2: StringSpan, k3: StringSpan, k4: StringSpan) raises -> Tuple[Int, Int, Int, Int]:
    """Decode an object with up to four integer members (any order; other members skipped)."""
    var r1 = 0
    var r2 = 0
    var r3 = 0
    var r4 = 0
    j.c_expect(123)
    while True:
        var key = j.c_key()
        if j.c_is(key, k1):
            r1 = j.c_int()
        elif j.c_is(key, k2):
            r2 = j.c_int()
        elif j.c_is(key, k3):
            r3 = j.c_int()
        elif j.c_is(key, k4):
            r4 = j.c_int()
        else:
            j.c_skip()
        if not j.c_more(125):
            break
    return (r1, r2, r3, r4)


def fast_record(mut k: Kernel, mut ld: Loader, mut j: Json, start: Int, end: Int) raises -> Bool:
    """Decode a name, level or expression record directly from the bytes. Returns False
    (consuming nothing that matters) for any other record, which then takes the general path."""
    j.cur_begin(start, end)
    j.c_expect(123)
    var which = 0  # 1 name, 2 level, 3 expr
    var idx = -1
    var code = 0
    var x1 = 0
    var x2 = 0
    var x3 = 0
    var srng = (0, 0, False)
    var lvls = List[UInt32]()
    while True:
        var key = j.c_key()
        if j.c_is(key, "ie"):
            which = 3
            idx = j.c_int()
        elif j.c_is(key, "in"):
            which = 1
            idx = j.c_int()
        elif j.c_is(key, "il"):
            which = 2
            idx = j.c_int()
        elif j.c_is(key, "app"):
            code = 13
            var r = _obj_ints(j, "fn", "arg", "", "")
            x1 = r[0]
            x2 = r[1]
        elif j.c_is(key, "lam") or j.c_is(key, "forallE"):
            code = 14 if j.c_is(key, "lam") else 15
            var r = _obj_ints(j, "type", "body", "", "")
            x1 = r[0]
            x2 = r[1]
        elif j.c_is(key, "const"):
            code = 12
            j.c_expect(123)
            while True:
                var ck = j.c_key()
                if j.c_is(ck, "name"):
                    x1 = j.c_int()
                elif j.c_is(ck, "us"):
                    j.c_expect(91)
                    j._ws()
                    if j.pos < j.end and j.buf[j.pos] == 93:
                        j.pos += 1
                    else:
                        while True:
                            lvls.append(_get(ld.level_map, j.c_int(), "level"))
                            if not j.c_more(93):
                                break
                else:
                    j.c_skip()
                if not j.c_more(125):
                    break
        elif j.c_is(key, "bvar"):
            code = 10
            x1 = j.c_int()
        elif j.c_is(key, "sort"):
            code = 11
            x1 = j.c_int()
        elif j.c_is(key, "letE"):
            code = 16
            var r = _obj_ints(j, "type", "value", "body", "")
            x1 = r[0]
            x2 = r[1]
            x3 = r[2]
        elif j.c_is(key, "proj"):
            code = 17
            var r = _obj_ints(j, "typeName", "idx", "struct", "")
            x1 = r[0]
            x2 = r[1]
            x3 = r[2]
        elif j.c_is(key, "natVal") or j.c_is(key, "strVal"):
            code = 18 if j.c_is(key, "natVal") else 19
            srng = j.c_string()
        elif j.c_is(key, "mdata"):
            code = 20
            var r = _obj_ints(j, "expr", "", "", "")
            x1 = r[0]
        elif j.c_is(key, "str"):
            code = 1
            j.c_expect(123)
            while True:
                var nk = j.c_key()
                if j.c_is(nk, "pre"):
                    x1 = j.c_int()
                elif j.c_is(nk, "str"):
                    srng = j.c_string()
                else:
                    j.c_skip()
                if not j.c_more(125):
                    break
        elif j.c_is(key, "num"):
            code = 2
            var r = _obj_ints(j, "pre", "i", "", "")
            x1 = r[0]
            x2 = r[1]
        elif j.c_is(key, "succ"):
            code = 3
            x1 = j.c_int()
        elif j.c_is(key, "max") or j.c_is(key, "imax"):
            code = 4 if j.c_is(key, "max") else 5
            j.c_expect(91)
            x1 = j.c_int()
            _ = j.c_more(93)
            x2 = j.c_int()
            _ = j.c_more(93)
        elif j.c_is(key, "param"):
            code = 6
            x1 = j.c_int()
        else:
            return False
        if not j.c_more(125):
            break
    if which == 1:
        var id: UInt32
        if code == 1:
            id = k.names.mk_str(_get(ld.name_map, x1, "name"), j.range_string(srng[0], srng[1], srng[2]))
        else:
            id = k.names.mk_num(_get(ld.name_map, x1, "name"), UInt64(x2))
        _set(ld.name_map, idx, id)
        return True
    if which == 2:
        var id: UInt32
        if code == 3:
            id = k.levels.succ(_get(ld.level_map, x1, "level"))
        elif code == 4:
            id = k.levels.max_raw(_get(ld.level_map, x1, "level"), _get(ld.level_map, x2, "level"))
        elif code == 5:
            id = k.levels.imax_raw(_get(ld.level_map, x1, "level"), _get(ld.level_map, x2, "level"))
        else:
            id = k.levels.param(_get(ld.name_map, x1, "name"))
        _set(ld.level_map, idx, id)
        return True
    if which != 3:
        return False
    var e: UInt32
    if code == 10:
        e = k.exprs.bvar(UInt32(x1))
    elif code == 11:
        e = k.mk_sort(_get(ld.level_map, x1, "level"))
    elif code == 12:
        e = k.mk_const(_get(ld.name_map, x1, "name"), lvls)
    elif code == 13:
        e = k.exprs.app(_get(ld.expr_map, x1, "expression"), _get(ld.expr_map, x2, "expression"))
    elif code == 14:
        e = k.exprs.lam(_get(ld.expr_map, x1, "expression"), _get(ld.expr_map, x2, "expression"))
    elif code == 15:
        e = k.exprs.pi(_get(ld.expr_map, x1, "expression"), _get(ld.expr_map, x2, "expression"))
    elif code == 16:
        e = k.exprs.let_(
            _get(ld.expr_map, x1, "expression"), _get(ld.expr_map, x2, "expression"), _get(ld.expr_map, x3, "expression")
        )
    elif code == 17:
        e = k.exprs.proj(_get(ld.name_map, x1, "name"), UInt32(x2), _get(ld.expr_map, x3, "expression"))
    elif code == 18:
        e = k.mk_nat(nat_from_decimal(j.range_string(srng[0], srng[1], srng[2])))
    elif code == 19:
        e = k.mk_str(j.range_string(srng[0], srng[1], srng[2]))
    elif code == 20:
        e = _get(ld.expr_map, x1, "expression")
    else:
        # A raise, not decline(): the compiler needs to see that `e` is set on every path that continues.
        raise Error("DECLINE: unknown expression record (unsupported export format?)")
    _set(ld.expr_map, idx, e)
    return True


def process_line(mut k: Kernel, mut ld: Loader, mut j: Json, start: Int, end: Int) raises:
    if fast_record(k, ld, j, start, end):
        return
    var root = j.parse(start, end)
    if j.kind[root] != J_OBJ:
        reject("export record is not an object")
    # names
    var in_ = j.get(root, "in")
    if in_ >= 0:
        var idx = j.int_of(in_)
        var s = j.get(root, "str")
        var id: UInt32
        if s >= 0:
            id = k.names.mk_str(_name(ld, j, j.get(s, "pre")), j.str_at(s, "str"))
        else:
            var nm = j.get(root, "num")
            id = k.names.mk_num(_name(ld, j, j.get(nm, "pre")), UInt64(j.int_at(nm, "i")))
        _set(ld.name_map, idx, id)
        return
    # levels
    var il = j.get(root, "il")
    if il >= 0:
        var idx = j.int_of(il)
        var id: UInt32
        var v = j.get(root, "succ")
        if v >= 0:
            id = k.levels.succ(_get(ld.level_map, j.int_of(v), "level"))
        elif j.has(root, "max") or j.has(root, "imax"):
            var is_max = j.has(root, "max")
            var arr = j.elems(j.get(root, "max" if is_max else "imax"))
            var x = _get(ld.level_map, j.int_of(arr[0]), "level")
            var y = _get(ld.level_map, j.int_of(arr[1]), "level")
            id = k.levels.max_raw(x, y) if is_max else k.levels.imax_raw(x, y)
        else:
            id = k.levels.param(_name(ld, j, j.get(root, "param")))
        _set(ld.level_map, idx, id)
        return
    # expressions
    var ie = j.get(root, "ie")
    if ie >= 0:
        var idx = j.int_of(ie)
        var id = read_expr(k, ld, j, root)
        _set(ld.expr_map, idx, id)
        return
    var meta = j.get(root, "meta")
    if meta >= 0:
        var fmt = j.get(meta, "format")
        if fmt >= 0:
            var ver = j.str_at(fmt, "version")
            if not ver.startswith("3."):
                decline("unsupported export format version " + ver)
        return
    ld.decls += 1
    var t0 = perf_counter_ns()
    # Temporaries created while checking a definition-like declaration are referenced by
    # nothing once it is in the environment (all caches are per declaration), so the
    # expression store and local context are rolled back afterwards. Inductive and
    # quotient declarations keep theirs: derived recursors live in the environment.
    var mark_e = k.exprs.size()
    var mark_lc = len(k.lc_type)
    var keeps = j.has(root, "inductive") or j.has(root, "quot")
    read_decl(k, ld, j, root)
    if not keeps:
        k.exprs.truncate(mark_e)
        while len(k.lc_type) > mark_lc:
            _ = k.lc_type.pop()
            _ = k.lc_value.pop()
    ld.check_ns += Int(perf_counter_ns() - t0)


def load_nat_reference(mut k: Kernel, mut ld: Loader) raises:
    # Intern the trusted expressions into the same stores, so structural comparison
    # uses exact ids and is independent of the expression numbering in the input.
    for source in nat_references():
        ld.nat_refs.append(_load_nat_reference(k, source))


def _load_nat_reference(mut k: Kernel, source: String) raises -> NatReference:
    var reference = NatReference()
    var bytes = List[UInt8]()
    for b in source.as_bytes():
        bytes.append(b)
    var j = Json(bytes^)
    var refs = Loader()
    var start = 0
    var limit = j.size()
    while start < limit:
        var end = j.line_end(start, limit)
        if not fast_record(k, refs, j, start, end):
            var root = j.parse(start, end)
            var node = j.get(root, "reference")
            var name = _name(refs, j, j.get(node, "name"))
            var kind = j.str_at(node, "kind")
            var tag: UInt8
            if kind == "def":
                tag = C_DEFN
            elif kind == "ind":
                tag = C_INDUCT
            elif kind == "ctor":
                tag = C_CTOR
            elif kind == "rec":
                tag = C_REC
            elif kind == "thm":
                tag = C_THM
            elif kind == "opaque":
                tag = C_OPAQUE
            elif kind == "axiom":
                tag = C_AXIOM
            else:
                raise Error("invalid built-in Nat reference")
            var ci = ConstInfo(tag, name, _names(refs, j, j.get(node, "levelParams")), _expr(refs, j, node, "type"))
            ci.safety = UNSAFE if j.bool_at(node, "unsafe") else SAFE
            if tag == C_DEFN:
                ci.value = _expr(refs, j, node, "value")
            elif tag == C_INDUCT:
                ci.num_params = j.int_at(node, "numParams")
                ci.ctors = _names(refs, j, j.get(node, "ctors"))
                ci.all = _names(refs, j, j.get(node, "all"))
            elif tag == C_CTOR or tag == C_REC:
                ci.induct = _name(refs, j, j.get(node, "induct"))
            reference.env.add(ci^)
            var deps = j.get(node, "requires")
            if deps >= 0:
                reference.requires[name] = _names(refs, j, deps)
        start = end + 1
    return reference^


def read_expr(mut k: Kernel, ld: Loader, j: Json, root: Int) raises -> UInt32:
    var v = j.get(root, "bvar")
    if v >= 0:
        return k.exprs.bvar(UInt32(j.int_of(v)))
    v = j.get(root, "sort")
    if v >= 0:
        return k.mk_sort(_get(ld.level_map, j.int_of(v), "level"))
    v = j.get(root, "const")
    if v >= 0:
        var ls = List[UInt32]()
        for e in j.elems(j.get(v, "us")):
            ls.append(_get(ld.level_map, j.int_of(e), "level"))
        return k.mk_const(_name(ld, j, j.get(v, "name")), ls)
    v = j.get(root, "app")
    if v >= 0:
        return k.exprs.app(_expr(ld, j, v, "fn"), _expr(ld, j, v, "arg"))
    v = j.get(root, "lam")
    if v >= 0:
        return k.exprs.lam(_expr(ld, j, v, "type"), _expr(ld, j, v, "body"))
    v = j.get(root, "forallE")
    if v >= 0:
        return k.exprs.pi(_expr(ld, j, v, "type"), _expr(ld, j, v, "body"))
    v = j.get(root, "letE")
    if v >= 0:
        return k.exprs.let_(_expr(ld, j, v, "type"), _expr(ld, j, v, "value"), _expr(ld, j, v, "body"))
    v = j.get(root, "proj")
    if v >= 0:
        var sname = _name(ld, j, j.get(v, "typeName"))
        return k.exprs.proj(sname, UInt32(j.int_at(v, "idx")), _expr(ld, j, v, "struct"))
    v = j.get(root, "natVal")
    if v >= 0:
        if j.kind[v] != J_STR:
            reject("natVal must be a string")
        return k.mk_nat(nat_from_decimal(j.string_of(v)))
    v = j.get(root, "strVal")
    if v >= 0:
        return k.mk_str(j.string_of(v))
    v = j.get(root, "mdata")
    if v >= 0:
        return _expr(ld, j, v, "expr")
    # A raise, not decline(): the compiler needs to see that this function does not fall through.
    raise Error("DECLINE: unknown expression record (unsupported export format?)")


def _hints(j: Json, v: Int) raises -> Tuple[UInt8, UInt32]:
    var h = j.get(v, "hints")
    if h < 0:
        return (H_OPAQUE, UInt32(0))
    if j.kind[h] == J_STR:
        if j.str_eq(h, "abbrev"):
            return (H_ABBREV, UInt32(0))
        return (H_OPAQUE, UInt32(0))
    return (H_REGULAR, UInt32(j.int_at(h, "regular")))


def check_type_header(
    mut k: Kernel, name: UInt32, lparams: List[UInt32], type: UInt32, safety: UInt8, definition: Bool = False
) raises:
    if is_nat_type_name(k, name) or (not definition and is_nat_bin_op(k, name)):
        reject("invalid declaration for Nat primitive " + k.name_str(name))
    check_reserved_name(k, name, definition)
    check_name(k, name)
    check_dup_lparams(k, lparams)
    k.reset(lparams.copy(), safety)
    var s = infer(k, type, False)
    _ = ensure_sort(k, s, type)


def check_value(mut k: Kernel, type: UInt32, value: UInt32) raises:
    var vt = infer(k, value, False)
    if not is_def_eq(k, vt, type):
        reject("declaration type mismatch: value has type " + pp(k, vt, 400) + " but is declared as " + pp(k, type, 400))
    if k.nbe_check:
        nbe_selfcheck(k, type)
        nbe_selfcheck(k, value)


def read_decl(mut k: Kernel, mut ld: Loader, j: Json, root: Int) raises:
    var v = j.get(root, "axiom")
    if v >= 0:
        var name = _name(ld, j, j.get(v, "name"))
        ld.current = k.name_str(name)
        var lps = _names(ld, j, j.get(v, "levelParams"))
        var type = _expr(ld, j, v, "type")
        var safety = UNSAFE if j.bool_at(v, "isUnsafe") else SAFE
        check_type_header(k, name, lps, type, safety)
        var ci = ConstInfo(C_AXIOM, name, lps^, type)
        ci.safety = safety
        k.env.add(ci^)
        return
    v = j.get(root, "def")
    if v >= 0:
        var name = _name(ld, j, j.get(v, "name"))
        ld.current = k.name_str(name)
        var lps = _names(ld, j, j.get(v, "levelParams"))
        var type = _expr(ld, j, v, "type")
        var value = _expr(ld, j, v, "value")
        var sf = j.str_at(v, "safety")
        var safety = UNSAFE if sf == "unsafe" else (PARTIAL if sf == "partial" else SAFE)
        var hints = _hints(j, v)
        check_type_header(k, name, lps, type, safety, definition=True)
        var ci = ConstInfo(C_DEFN, name, lps.copy(), type)
        ci.value = value
        ci.safety = safety
        ci.hint_kind = hints[0]
        ci.hint_height = hints[1]
        var native_nat = is_nat_bin_op(k, name) and matches_any(ld.nat_refs, k, ci)
        var string_prim = is_string_primitive(k, name)
        if string_prim and safety != SAFE:
            reject("invalid definition for primitive " + k.name_str(name))
        if safety == SAFE:
            check_value(k, type, value)
            if string_prim:
                check_string_primitive(k, ci)
            k.env.add(ci^)
            if native_nat:
                k.native_nat_ops.put(name, 1)
        else:
            # unsafe and partial definitions may be (mutually) recursive: add first, check later
            var idx = k.env.size()
            k.env.add(ci^)
            ld.pending.append(Pending(idx, safety))
        return
    v = j.get(root, "thm")
    if v >= 0:
        var name = _name(ld, j, j.get(v, "name"))
        ld.current = k.name_str(name)
        var lps = _names(ld, j, j.get(v, "levelParams"))
        var type = _expr(ld, j, v, "type")
        var value = _expr(ld, j, v, "value")
        check_type_header(k, name, lps, type, SAFE)
        if not is_prop(k, type):
            reject("theorem type is not a proposition")
        check_value(k, type, value)
        var ci = ConstInfo(C_THM, name, lps^, type)
        ci.value = value
        k.env.add(ci^)
        return
    v = j.get(root, "opaque")
    if v >= 0:
        var name = _name(ld, j, j.get(v, "name"))
        ld.current = k.name_str(name)
        var lps = _names(ld, j, j.get(v, "levelParams"))
        var type = _expr(ld, j, v, "type")
        var value = _expr(ld, j, v, "value")
        var safety = UNSAFE if j.bool_at(v, "isUnsafe") else SAFE
        check_type_header(k, name, lps, type, safety)
        check_value(k, type, value)
        var ci = ConstInfo(C_OPAQUE, name, lps^, type)
        ci.value = value
        ci.safety = safety
        k.env.add(ci^)
        return
    v = j.get(root, "quot")
    if v >= 0:
        var name = _name(ld, j, j.get(v, "name"))
        ld.current = k.name_str(name)
        var lps = _names(ld, j, j.get(v, "levelParams"))
        var type = _expr(ld, j, v, "type")
        var ks = j.str_at(v, "kind")
        var kind = Q_TYPE
        if ks == "type":
            kind = Q_TYPE
        elif ks == "ctor":
            kind = Q_CTOR
        elif ks == "lift":
            kind = Q_LIFT
        elif ks == "ind":
            kind = Q_IND
        else:
            reject("unknown quotient kind: " + ks)
        add_quot(k, name, lps^, type, kind)
        return
    v = j.get(root, "inductive")
    if v >= 0:
        read_inductive(k, ld, j, v)
        return
    decline("unknown declaration record (unsupported export format?)")


def read_inductive(mut k: Kernel, mut ld: Loader, j: Json, v: Int) raises:
    var types_j = j.elems(j.get(v, "types"))
    var ctors_j = j.elems(j.get(v, "ctors"))
    var recs_j = j.elems(j.get(v, "recs"))
    if len(types_j) == 0:
        reject("empty inductive declaration")
    var lparams = _names(ld, j, j.get(types_j[0], "levelParams"))
    var nparams = j.int_at(types_j[0], "numParams")
    var is_unsafe = j.bool_at(types_j[0], "isUnsafe")
    # constructors by name
    var ctor_name = List[UInt32]()
    var ctor_type = List[UInt32]()
    var ctor_induct = List[UInt32]()
    var ctor_cidx = List[Int]()
    var ctor_nparams = List[Int]()
    var ctor_nfields = List[Int]()
    for c in ctors_j:
        ctor_name.append(_name(ld, j, j.get(c, "name")))
        ctor_type.append(_expr(ld, j, c, "type"))
        ctor_induct.append(_name(ld, j, j.get(c, "induct")))
        ctor_cidx.append(j.int_at(c, "cidx"))
        ctor_nparams.append(j.int_at(c, "numParams"))
        ctor_nfields.append(j.int_at(c, "numFields"))
        var clps = _names(ld, j, j.get(c, "levelParams"))
        if len(clps) != len(lparams):
            reject("constructor universe parameters disagree with the inductive type")
        for i in range(len(clps)):
            if clps[i] != lparams[i]:
                reject("constructor universe parameters disagree with the inductive type")
    var types = List[IndSpec]()
    for t in types_j:
        var spec = IndSpec(_name(ld, j, j.get(t, "name")), _expr(ld, j, t, "type"))
        ld.current = k.name_str(spec.name)
        spec.num_params = j.int_at(t, "numParams")
        spec.num_indices = j.int_at(t, "numIndices")
        spec.is_rec = j.bool_at(t, "isRec")
        spec.is_reflexive = j.bool_at(t, "isReflexive")
        spec.num_nested = j.int_at(t, "numNested")
        if spec.num_params != nparams or j.bool_at(t, "isUnsafe") != is_unsafe:
            reject("inconsistent inductive declaration block")
        var tl = _names(ld, j, j.get(t, "levelParams"))
        if len(tl) != len(lparams):
            reject("inconsistent universe parameters in inductive block")
        for i in range(len(tl)):
            if tl[i] != lparams[i]:
                reject("inconsistent universe parameters in inductive block")
        for cn in _names(ld, j, j.get(t, "ctors")):
            var found = -1
            for i in range(len(ctor_name)):
                if ctor_name[i] == cn:
                    found = i
            if found < 0:
                reject("constructor listed but not exported")
            spec.ctor_names.append(cn)
            spec.ctor_types.append(ctor_type[found])
        types.append(spec^)
    var total_ctors = 0
    for t in range(len(types)):
        total_ctors += len(types[t].ctor_names)
    if total_ctors != len(ctor_name):
        reject("exported constructor does not belong to the inductive block")
    var recs = List[RecSpec]()
    for r in recs_j:
        var spec = RecSpec(_name(ld, j, j.get(r, "name")), _names(ld, j, j.get(r, "levelParams")), _expr(ld, j, r, "type"))
        spec.num_params = j.int_at(r, "numParams")
        spec.num_indices = j.int_at(r, "numIndices")
        spec.num_motives = j.int_at(r, "numMotives")
        spec.num_minors = j.int_at(r, "numMinors")
        spec.k = j.bool_at(r, "k")
        for rule in j.elems(j.get(r, "rules")):
            spec.rule_ctor.append(_name(ld, j, j.get(rule, "ctor")))
            spec.rule_nfields.append(j.int_at(rule, "nfields"))
            spec.rule_rhs.append(_expr(ld, j, rule, "rhs"))
        recs.append(spec^)
    var num_nested = types[0].num_nested
    if len(recs) != len(types) + num_nested:
        reject("number of exported recursors disagrees with the derived declaration")
    var declares_nat = check_nat_inductives(k, types, lparams, is_unsafe)
    check_bool_inductives(k, types, lparams, is_unsafe)
    add_inductive(k, lparams, nparams, types, recs, is_unsafe)
    # the exported metadata must agree with what the checker derived
    for t in range(len(types)):
        var ii = k.env.find(types[t].name)
        if k.env.consts[ii].is_rec != types[t].is_rec or k.env.consts[ii].is_reflexive != types[t].is_reflexive:
            reject("exported isRec/isReflexive disagrees with the derived value")
    for i in range(len(ctor_name)):
        var ci = k.env.find(ctor_name[i])
        if (
            k.env.consts[ci].induct != ctor_induct[i]
            or k.env.consts[ci].cidx != ctor_cidx[i]
            or k.env.consts[ci].num_params != ctor_nparams[i]
            or k.env.consts[ci].num_fields != ctor_nfields[i]
        ):
            reject("exported constructor metadata disagrees with the derived value")
    if declares_nat:
        load_nat_reference(k, ld)
        k.nat_validated = True


def finish(mut k: Kernel, mut ld: Loader) raises:
    """Check the bodies of unsafe and partial definitions, which were added before checking."""
    for i in range(len(ld.pending)):
        var idx = ld.pending[i].idx
        ld.current = k.name_str(k.env.consts[idx].name)
        k.reset(k.env.consts[idx].lparams.copy(), ld.pending[i].safety)
        check_value(k, k.env.consts[idx].type, k.env.consts[idx].value)
