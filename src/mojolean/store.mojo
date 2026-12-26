"""Term storage: interned names, hash-consed universe levels and expressions.

Every name, level, level list and expression is identified by a dense UInt32 id.
Levels and expressions are hash-consed, so structural equality is id equality.
Expressions are kept as a structure of arrays (kind, a, b, c columns) together with
two cached attributes: the loose bound-variable range and a flag byte.
"""

from std.sys import get_defined_int
from mojolean.stats import STATS
from mojolean.hashmap import U32Map, U64Map, GenMap, EMPTY32

comptime NONE: UInt32 = 0xFFFFFFFF

# ---------------------------------------------------------------------------
# Names
# ---------------------------------------------------------------------------

comptime NAME_ANON: UInt8 = 0
comptime NAME_STR: UInt8 = 1
comptime NAME_NUM: UInt8 = 2


struct NameTable(Movable):
    var parent: List[UInt32]
    var kind: List[UInt8]
    var sval: List[String]
    var nval: List[UInt64]
    var index: Dict[String, UInt32]

    def __init__(out self):
        self.parent = List[UInt32]()
        self.kind = List[UInt8]()
        self.sval = List[String]()
        self.nval = List[UInt64]()
        self.index = Dict[String, UInt32]()
        self.parent.append(0)
        self.kind.append(NAME_ANON)
        self.sval.append(String(""))
        self.nval.append(0)

    def mk_str(mut self, p: UInt32, s: String) -> UInt32:
        var key = String(p) + ":" + s
        var found = self.index.get(key)
        if found:
            return found.value()
        var id = UInt32(len(self.kind))
        self.parent.append(p)
        self.kind.append(NAME_STR)
        self.sval.append(s)
        self.nval.append(0)
        self.index[key] = id
        return id

    def mk_num(mut self, p: UInt32, n: UInt64) -> UInt32:
        var key = String(p) + "#" + String(n)
        var found = self.index.get(key)
        if found:
            return found.value()
        var id = UInt32(len(self.kind))
        self.parent.append(p)
        self.kind.append(NAME_NUM)
        self.sval.append(String(""))
        self.nval.append(n)
        self.index[key] = id
        return id

    def intern_dotted(mut self, s: String) -> UInt32:
        """Intern a dotted name such as `Nat.succ` (components may not contain dots)."""
        var cur: UInt32 = 0
        for part in s.split("."):
            cur = self.mk_str(cur, String(part))
        return cur

    def to_string(self, id: UInt32) -> String:
        if id == 0:
            return String("[anonymous]")
        var parts = List[String]()
        var cur = id
        while cur != 0:
            if self.kind[Int(cur)] == NAME_STR:
                parts.append(self.sval[Int(cur)])
            else:
                parts.append(String(self.nval[Int(cur)]))
            cur = self.parent[Int(cur)]
        var s = String("")
        var i = len(parts) - 1
        while i >= 0:
            s += parts[i]
            if i > 0:
                s += "."
            i -= 1
        return s

    def append(mut self, a: UInt32, b: UInt32) -> UInt32:
        """Name concatenation `a ++ b`."""
        if b == 0:
            return a
        var p = self.append(a, self.parent[Int(b)])
        if self.kind[Int(b)] == NAME_STR:
            var s = self.sval[Int(b)]
            return self.mk_str(p, s)
        return self.mk_num(p, self.nval[Int(b)])

    def append_index_after(mut self, n: UInt32, idx: Int) -> UInt32:
        if self.kind[Int(n)] == NAME_STR:
            var s = self.sval[Int(n)] + "_" + String(idx)
            return self.mk_str(self.parent[Int(n)], s)
        return self.mk_str(n, "_" + String(idx))

    def replace_prefix(mut self, n: UInt32, pre: UInt32, new: UInt32) -> UInt32:
        if n == pre:
            return new
        if n == 0:
            return 0
        var p = self.replace_prefix(self.parent[Int(n)], pre, new)
        if self.kind[Int(n)] == NAME_STR:
            var s = self.sval[Int(n)]
            return self.mk_str(p, s)
        return self.mk_num(p, self.nval[Int(n)])

    def has_prefix_str(self, id: UInt32, first: String) -> Bool:
        """True if the outermost component of `id` is the string `first`."""
        var cur = id
        if cur == 0:
            return False
        while self.parent[Int(cur)] != 0:
            cur = self.parent[Int(cur)]
        return self.kind[Int(cur)] == NAME_STR and self.sval[Int(cur)] == first


# ---------------------------------------------------------------------------
# Universe levels
# ---------------------------------------------------------------------------

comptime L_ZERO: UInt8 = 0
comptime L_SUCC: UInt8 = 1
comptime L_MAX: UInt8 = 2
comptime L_IMAX: UInt8 = 3
comptime L_PARAM: UInt8 = 4


# What is known of a level for every assignment of its parameters, and where counting its nodes ends.
comptime LEVEL_ZERO: UInt8 = 1
comptime LEVEL_POSITIVE: UInt8 = 2
comptime MAX_VISITS = 1 << 40


struct LevelStore(Movable):
    var kind: List[UInt8]
    var a: List[UInt32]
    var b: List[UInt32]
    var hasp: List[Bool]
    # What would otherwise need a walk of the level, which may be a large tree of few nodes.
    var bases: List[UInt32]  # without its outer `succ`s
    var offsets: List[UInt32]  # how many those are
    var signs: List[UInt8]  # LEVEL_ZERO, LEVEL_POSITIVE or neither
    var visits: List[Int]  # nodes of its tree, the right side of an `imax` counted twice, up to MAX_VISITS
    var index: U64Map
    var norm_cache: U32Map

    def __init__(out self):
        self.kind = List[UInt8]()
        self.a = List[UInt32]()
        self.b = List[UInt32]()
        self.hasp = List[Bool]()
        self.bases = List[UInt32]()
        self.offsets = List[UInt32]()
        self.signs = List[UInt8]()
        self.visits = List[Int]()
        self.index = U64Map()
        self.norm_cache = U32Map()
        _ = self.mk(L_ZERO, 0, 0)

    def mk(mut self, k: UInt8, a: UInt32, b: UInt32) -> UInt32:
        var key = (UInt64(k) << 60) | (UInt64(a) << 30) | UInt64(b)
        var found = self.index.get(key)
        if found != EMPTY32:
            return found
        var id = UInt32(len(self.kind))
        var hp = k == L_PARAM
        var base = id
        var offset = UInt32(0)
        var sign = LEVEL_ZERO if k == L_ZERO else UInt8(0)
        var visits = 1
        if k == L_SUCC:
            hp = self.hasp[Int(a)]
            base = self.bases[Int(a)]
            offset = self.offsets[Int(a)] + 1
            sign = LEVEL_POSITIVE
            visits += self.visits[Int(a)]
        elif k == L_MAX or k == L_IMAX:
            hp = self.hasp[Int(a)] or self.hasp[Int(b)]
            var x = self.signs[Int(a)]
            var y = self.signs[Int(b)]
            sign = y
            visits += self.visits[Int(a)] + self.visits[Int(b)]
            if k == L_IMAX:
                visits += self.visits[Int(b)]
            elif x == LEVEL_POSITIVE or y == LEVEL_ZERO:
                sign = x
        self.kind.append(k)
        self.a.append(a)
        self.b.append(b)
        self.hasp.append(hp)
        self.bases.append(base)
        self.offsets.append(offset)
        self.signs.append(sign)
        self.visits.append(min(visits, MAX_VISITS))
        self.index.put(key, id)
        return id

    # By-value field getters: passing a copy (not a reference into the arrays) lets
    # callers hand these values to methods that mutate the store.
    @always_inline
    def ga(self, i: UInt32) -> UInt32:
        var j = Int(i)
        return self.a[j]

    @always_inline
    def gb(self, i: UInt32) -> UInt32:
        var j = Int(i)
        return self.b[j]

    @always_inline
    def k(self, l: UInt32) -> UInt8:
        return self.kind[Int(l)]

    @always_inline
    def has_param(self, l: UInt32) -> Bool:
        return self.hasp[Int(l)]

    def zero(self) -> UInt32:
        return 0

    def succ(mut self, l: UInt32) -> UInt32:
        return self.mk(L_SUCC, l, 0)

    def max_raw(mut self, x: UInt32, y: UInt32) -> UInt32:
        return self.mk(L_MAX, x, y)

    def imax_raw(mut self, x: UInt32, y: UInt32) -> UInt32:
        return self.mk(L_IMAX, x, y)

    def param(mut self, n: UInt32) -> UInt32:
        return self.mk(L_PARAM, n, 0)

    def succ_n(mut self, l: UInt32, n: Int) -> UInt32:
        var r = l
        for _ in range(n):
            r = self.succ(r)
        return r

    def base(self, l: UInt32) -> UInt32:
        return self.bases[Int(l)]

    def offset(self, l: UInt32) -> Int:
        return Int(self.offsets[Int(l)])

    def is_explicit(self, l: UInt32) -> Bool:
        return self.base(l) == 0

    def is_not_zero(self, l: UInt32) -> Bool:
        """True if `l` is non-zero for every assignment of its parameters."""
        return self.signs[Int(l)] == LEVEL_POSITIVE

    def is_always_zero(self, l: UInt32) -> Bool:
        """True if `l` is zero for every assignment of its parameters."""
        return self.signs[Int(l)] == LEVEL_ZERO

    def max_simp(mut self, l1: UInt32, l2: UInt32) -> UInt32:
        """`max` with the C++ kernel's local simplifications."""
        if self.is_explicit(l1) and self.is_explicit(l2):
            return l1 if self.offset(l1) >= self.offset(l2) else l2
        if l1 == l2:
            return l1
        if l1 == 0:
            return l2
        if l2 == 0:
            return l1
        if self.kind[Int(l2)] == L_MAX and (self.ga(l2) == l1 or self.gb(l2) == l1):
            return l2
        if self.base(l1) == self.base(l2):
            return l1 if self.offset(l1) > self.offset(l2) else l2
        return self.max_raw(l1, l2)

    def imax_simp(mut self, l1: UInt32, l2: UInt32) -> UInt32:
        if self.is_not_zero(l2):
            return self.max_simp(l1, l2)
        if l2 == 0:
            return l2
        if l1 == 0:
            return l2
        if l1 == l2:
            return l1
        return self.imax_raw(l1, l2)

    def instantiate(mut self, l: UInt32, params: List[UInt32], vals: List[UInt32]) -> UInt32:
        if not self.hasp[Int(l)]:
            return l
        var k = self.kind[Int(l)]
        if k == L_PARAM:
            var n = self.ga(l)
            for i in range(len(params)):
                if params[i] == n:
                    return vals[i]
            return l
        if k == L_SUCC:
            return self.succ(self.instantiate(self.ga(l), params, vals))
        var x = self.instantiate(self.ga(l), params, vals)
        var y = self.instantiate(self.gb(l), params, vals)
        if k == L_MAX:
            return self.max_simp(x, y)
        return self.imax_simp(x, y)

    # -- normalization and comparison, following the C++ kernel (level.cpp) --

    def _push_max_args(self, l: UInt32, mut out: List[UInt32]):
        if self.kind[Int(l)] == L_MAX:
            self._push_max_args(self.ga(l), out)
            self._push_max_args(self.gb(l), out)
        else:
            out.append(l)

    def _norm_lt(self, x: UInt32, y: UInt32) -> Bool:
        if x == y:
            return False
        var l1 = self.base(x)
        var l2 = self.base(y)
        if l1 != l2:
            var k1 = self.kind[Int(l1)]
            var k2 = self.kind[Int(l2)]
            if k1 != k2:
                return k1 < k2
            if k1 == L_PARAM:
                return self.ga(l1) < self.ga(l2)
            if self.ga(l1) != self.ga(l2):
                return self._norm_lt(self.ga(l1), self.ga(l2))
            return self._norm_lt(self.gb(l1), self.gb(l2))
        return self.offset(x) < self.offset(y)

    def normalize(mut self, l: UInt32) -> UInt32:
        var cached = self.norm_cache.get(l)
        if cached != EMPTY32:
            return cached
        var r = self.base(l)
        var k = self.offset(l)
        var rk = self.kind[Int(r)]
        var result: UInt32
        if rk == L_ZERO or rk == L_PARAM:
            result = l
        elif rk == L_IMAX:
            var l1 = self.normalize(self.ga(r))
            var l2 = self.normalize(self.gb(r))
            result = self.succ_n(self.imax_simp(l1, l2), k)
        else:
            var todo = List[UInt32]()
            self._push_max_args(r, todo)
            var args = List[UInt32]()
            for i in range(len(todo)):
                self._push_max_args(self.normalize(todo[i]), args)
            # insertion sort by _norm_lt
            for i in range(1, len(args)):
                var v = args[i]
                var j = i - 1
                while j >= 0 and self._norm_lt(v, args[j]):
                    args[j + 1] = args[j]
                    j -= 1
                args[j + 1] = v
            var rargs = List[UInt32]()
            var i = 0
            if self.is_explicit(args[i]):
                while i + 1 < len(args) and self.is_explicit(args[i + 1]):
                    i += 1
                var kk = self.offset(args[i])
                var j = i + 1
                while j < len(args):
                    if self.offset(args[j]) >= kk:
                        break
                    j += 1
                if j < len(args):
                    i += 1
            rargs.append(args[i])
            var prev_base = self.base(args[i])
            var prev_off = self.offset(args[i])
            i += 1
            while i < len(args):
                var cb = self.base(args[i])
                var co = self.offset(args[i])
                if prev_base == cb:
                    if prev_off < co:
                        prev_off = co
                        _ = rargs.pop()
                        rargs.append(args[i])
                else:
                    prev_base = cb
                    prev_off = co
                    rargs.append(args[i])
                i += 1
            for t in range(len(rargs)):
                rargs[t] = self.succ_n(rargs[t], k)
            var acc = rargs[len(rargs) - 1]
            var t2 = len(rargs) - 2
            while t2 >= 0:
                acc = self.max_raw(rargs[t2], acc)
                t2 -= 1
            result = acc
        self.norm_cache.put(l, result)
        return result

    def is_equiv(mut self, x: UInt32, y: UInt32) raises -> Bool:
        if x == y:
            return True
        if self.normalize(x) == self.normalize(y):
            return True
        return self.leq(x, y) and self.leq(y, x)

    def is_geq(mut self, x: UInt32, y: UInt32) raises -> Bool:
        if self._geq_core(self.normalize(x), self.normalize(y)):
            return True
        return self.leq(y, x)

    # -- complete comparison --
    #
    # `leq(x, y)` decides whether x <= y for every assignment of the universe parameters.
    # Parameters that occur on the right of an `imax` are split into the cases p = 0 and
    # p = q + 1; in each case every `imax` is resolved, and the levels become maxima of
    # `param + offset` atoms and a constant, which are compared atom by atom.

    def _collect_imax_params(self, l: UInt32, under: Bool, mut out: List[UInt32]):
        if not self.hasp[Int(l)]:
            return
        var k = self.kind[Int(l)]
        if k == L_PARAM:
            if under:
                var n = self.ga(l)
                for i in range(len(out)):
                    if out[i] == n:
                        return
                out.append(n)
        elif k == L_SUCC:
            self._collect_imax_params(self.ga(l), under, out)
        elif k == L_MAX:
            self._collect_imax_params(self.ga(l), under, out)
            self._collect_imax_params(self.gb(l), under, out)
        else:
            self._collect_imax_params(self.ga(l), under, out)
            self._collect_imax_params(self.gb(l), True, out)

    def _mp(
        self,
        l: UInt32,
        split: List[UInt32],
        mask: Int,
        mut const: Int,
        mut params: List[UInt32],
        mut offs: List[Int],
        add: Int,
    ):
        """Accumulate the max-plus form of succ^add(l) into (const, params/offs)."""
        var k = self.kind[Int(l)]
        if k == L_ZERO:
            if add > const:
                const = add
        elif k == L_SUCC:
            self._mp(self.ga(l), split, mask, const, params, offs, add + 1)
        elif k == L_MAX:
            self._mp(self.ga(l), split, mask, const, params, offs, add)
            self._mp(self.gb(l), split, mask, const, params, offs, add)
        elif k == L_IMAX:
            var c2 = 0
            var p2 = List[UInt32]()
            var o2 = List[Int]()
            self._mp(self.gb(l), split, mask, c2, p2, o2, 0)
            if c2 == 0 and len(p2) == 0:
                if add > const:
                    const = add
            else:
                self._mp(self.ga(l), split, mask, const, params, offs, add)
                self._mp(self.gb(l), split, mask, const, params, offs, add)
        else:
            var n = self.ga(l)
            var off = add
            for i in range(len(split)):
                if split[i] == n:
                    if (mask >> i) & 1 == 0:
                        if add > const:
                            const = add
                        return
                    off = add + 1
            if off > const:
                const = off
            for i in range(len(params)):
                if params[i] == n:
                    if off > offs[i]:
                        offs[i] = off
                    return
            params.append(n)
            offs.append(off)

    def leq(mut self, x: UInt32, y: UInt32) raises -> Bool:
        if x == y or x == 0:
            return True
        var split = List[UInt32]()
        self._collect_imax_params(x, False, split)
        self._collect_imax_params(y, False, split)
        if len(split) > 16:
            raise Error("DECLINE: universe comparison exceeds the limit of 16 imax parameters")
        for mask in range(1 << len(split)):
            var c1 = 0
            var p1 = List[UInt32]()
            var o1 = List[Int]()
            self._mp(x, split, mask, c1, p1, o1, 0)
            var c2 = 0
            var p2 = List[UInt32]()
            var o2 = List[Int]()
            self._mp(y, split, mask, c2, p2, o2, 0)
            # a constant is dominated by y's constant (which includes every atom's offset)
            if c1 > c2:
                return False
            for i in range(len(p1)):
                var ok = False
                for j in range(len(p2)):
                    if p2[j] == p1[i] and o2[j] >= o1[i]:
                        ok = True
                        break
                if not ok:
                    return False
        return True

    def _geq_core(mut self, l1: UInt32, l2: UInt32) raises -> Bool:
        if l1 == l2 or l2 == 0:
            return True
        var k1 = self.kind[Int(l1)]
        var k2 = self.kind[Int(l2)]
        if k2 == L_MAX:
            return self.is_geq(l1, self.ga(l2)) and self.is_geq(l1, self.gb(l2))
        if k1 == L_MAX and (self.is_geq(self.ga(l1), l2) or self.is_geq(self.gb(l1), l2)):
            return True
        if k2 == L_IMAX:
            return self.is_geq(l1, self.ga(l2)) and self.is_geq(l1, self.gb(l2))
        if k1 == L_IMAX:
            return self.is_geq(self.gb(l1), l2)
        var b1 = self.base(l1)
        var b2 = self.base(l2)
        var o1 = self.offset(l1)
        var o2 = self.offset(l2)
        if b1 == b2:
            return o1 >= o2
        if o1 == o2 and o1 > 0:
            return self.is_geq(b1, b2)
        return False


struct LevelLists(Movable):
    """Interned lists of level ids (the universe arguments of constants)."""

    var start: List[UInt32]
    var length: List[UInt32]
    var items: List[UInt32]
    var hasp: List[Bool]
    var index: U64Map  # content hash (probed linearly on collision) -> id

    def __init__(out self):
        self.start = List[UInt32]()
        self.length = List[UInt32]()
        self.items = List[UInt32]()
        self.hasp = List[Bool]()
        self.index = U64Map()
        self.start.append(0)
        self.length.append(0)
        self.hasp.append(False)

    @always_inline
    def has_param(self, ll: UInt32) -> Bool:
        return self.hasp[Int(ll)]

    def _same(self, id: UInt32, ls: List[UInt32]) -> Bool:
        if Int(self.length[Int(id)]) != len(ls):
            return False
        var s = Int(self.start[Int(id)])
        for i in range(len(ls)):
            if self.items[s + i] != ls[i]:
                return False
        return True

    def intern(mut self, ls: List[UInt32], levels: LevelStore) -> UInt32:
        if len(ls) == 0:
            return 0
        var h: UInt64 = 0x84222325CBF29CE4
        for i in range(len(ls)):
            h = (h ^ UInt64(ls[i])) * 0x100000001B3
        h &= 0x7FFFFFFFFFFFFFFF
        while True:
            var found = self.index.get(h)
            if found == EMPTY32:
                break
            if self._same(found, ls):
                return found
            h += 1
        var key = h
        var id = UInt32(len(self.start))
        self.start.append(UInt32(len(self.items)))
        self.length.append(UInt32(len(ls)))
        var hp = False
        for i in range(len(ls)):
            self.items.append(ls[i])
            if levels.hasp[Int(ls[i])]:
                hp = True
        self.hasp.append(hp)
        self.index.put(key, id)
        return id

    def get(self, id: UInt32) -> List[UInt32]:
        var out = List[UInt32]()
        var s = Int(self.start[Int(id)])
        for i in range(Int(self.length[Int(id)])):
            out.append(self.items[s + i])
        return out^

    def size(self, id: UInt32) -> Int:
        return Int(self.length[Int(id)])

    def at(self, id: UInt32, i: Int) -> UInt32:
        return self.items[Int(self.start[Int(id)]) + i]


# ---------------------------------------------------------------------------
# Expressions
# ---------------------------------------------------------------------------

comptime E_BVAR: UInt8 = 0
comptime E_FVAR: UInt8 = 1
comptime E_SORT: UInt8 = 2
comptime E_CONST: UInt8 = 3
comptime E_APP: UInt8 = 4
comptime E_LAM: UInt8 = 5
comptime E_PI: UInt8 = 6
comptime E_LET: UInt8 = 7
comptime E_NAT: UInt8 = 8
comptime E_STR: UInt8 = 9
comptime E_PROJ: UInt8 = 10

comptime F_FVAR: UInt8 = 1
comptime F_LPARAM: UInt8 = 2


def _ehash(k: UInt8, a: UInt32, b: UInt32, c: UInt32) -> UInt64:
    var h = UInt64(k) * 0x9E3779B97F4A7C15
    h ^= UInt64(a) * 0xC2B2AE3D27D4EB4F
    h = (h ^ (h >> 29)) * 0xBF58476D1CE4E5B9
    h ^= UInt64(b) * 0x165667B19E3779F9
    h = (h ^ (h >> 31)) * 0x94D049BB133111EB
    h ^= UInt64(c) * 0x27D4EB2F165667C5
    h ^= h >> 32
    return h


comptime LARGE_TABLE = get_defined_int["LARGE_TABLE", 1 << 25]()
"""Slots (256 MB) from which the expression table grows when 15/16 full, not half full. Its probes
are longer, but doubling it adds 512 MB or more to the peak. Mathlib fills 2^27 slots to 88%."""

comptime SLOT_EMPTY: UInt64 = 0xFFFFFFFFFFFFFFFF
"""An empty slot of the expression table (no node has id NONE, so no slot holds this)."""


@always_inline
def _etag(k: UInt8, a: UInt32, b: UInt32, c: UInt32) -> UInt32:
    """The low 32 bits of a node's hash: its home slot is `tag & mask`, and the slot keeps it."""
    return _ehash(k, a, b, c).cast[DType.uint32]()


@always_inline
def _slot(tag: UInt32, id: UInt32) -> UInt64:
    return (UInt64(tag) << 32) | UInt64(id)


@always_inline
def _slot_tag(s: UInt64) -> UInt32:
    return (s >> 32).cast[DType.uint32]()


@always_inline
def _slot_id(s: UInt64) -> UInt32:
    return s.cast[DType.uint32]()


# The loader validates expression references and each node follows its children.
# Rollback can therefore drop a suffix without invalidating any permanent node.
# The closed type cache holds only permanent ids. All other expression caches
# are cleared by reset or begin before their next lookup. The CI build with
# -D ASSERT=all checks the masked slot indices and column accesses as well.
struct ExprStore(Movable):
    var kind: List[UInt8]
    var a: List[UInt32]
    var b: List[UInt32]
    var c: List[UInt32]
    var lbr: List[UInt32]
    var flags: List[UInt8]
    # Hash-consing table: each slot holds a node's id and 32 bits of its hash (tag), so a
    # probe skips other nodes, and growing or deleting finds home slots, without reading
    # the node columns. The tag fixes the home slot, so the table has at most 2^32 slots.
    var slots: List[UInt64]
    var mask: Int
    var temp_start: Int
    var temp_slots: List[UInt32]
    var inst_map: GenMap
    var lift_map: GenMap
    var lower_map: GenMap
    var abs_map: GenMap
    var abs_pos: GenMap
    var one: List[UInt32]
    var n_intern: Int
    # In a worker process (`freeze`), the nodes below `frozen` are hash-consed in `fslots`, which
    # is not written, and the nodes from it up in `slots`.
    var frozen: Int
    var fslots: List[UInt64]
    var fmask: Int

    def __init__(out self):
        self.kind = List[UInt8]()
        self.n_intern = 0
        self.a = List[UInt32]()
        self.b = List[UInt32]()
        self.c = List[UInt32]()
        self.lbr = List[UInt32]()
        self.flags = List[UInt8]()
        self.slots = List[UInt64](length=1 << 16, fill=SLOT_EMPTY)
        self.mask = (1 << 16) - 1
        self.temp_start = -1
        self.temp_slots = List[UInt32]()
        self.inst_map = GenMap()
        self.lift_map = GenMap()
        self.lower_map = GenMap()
        self.abs_map = GenMap()
        self.abs_pos = GenMap()
        self.one = List[UInt32](length=1, fill=0)
        self.frozen = 0
        self.fslots = List[UInt64]()
        self.fmask = 0

    def freeze(mut self):
        """Hash-cons the nodes made from now on in a table of their own, and stop writing the
        table of the nodes so far. A worker process (procs.mojo) shares that table with its
        parent copy on write: inserting into it would copy every page it touches, and nodes are
        spread over all of them. The traversal memos start empty for the same reason."""
        debug_assert(self.temp_start < 0 and self.frozen == 0)
        self.frozen = self.size()
        self.fslots = self.slots^
        self.fmask = self.mask
        self.slots = List[UInt64](length=1 << 16, fill=SLOT_EMPTY)
        self.mask = (1 << 16) - 1
        self.inst_map = GenMap()
        self.lift_map = GenMap()
        self.lower_map = GenMap()
        self.abs_map = GenMap()
        self.abs_pos = GenMap()

    @always_inline
    def _find_frozen(self, tag: UInt32, k: UInt8, a: UInt32, b: UInt32, c: UInt32) -> UInt32:
        var h = Int(tag) & self.fmask
        while True:
            var s = self.fslots.unsafe_get(h)
            if s == SLOT_EMPTY:
                return NONE
            if _slot_tag(s) == tag:
                var sid = _slot_id(s)
                var si = Int(sid)
                if self.kind.unsafe_get(si) == k and self.a.unsafe_get(si) == a and self.b.unsafe_get(si) == b and self.c.unsafe_get(si) == c:
                    return sid
            h = (h + 1) & self.fmask

    def size(self) -> Int:
        return len(self.kind)

    @always_inline
    def ga(self, i: UInt32) -> UInt32:
        var j = Int(i)
        return self.a.unsafe_get(j)

    @always_inline
    def gb(self, i: UInt32) -> UInt32:
        var j = Int(i)
        return self.b.unsafe_get(j)

    @always_inline
    def gc(self, i: UInt32) -> UInt32:
        var j = Int(i)
        return self.c.unsafe_get(j)

    @always_inline
    def _place(mut self, slot: UInt64) -> Int:
        var h = Int(_slot_tag(slot)) & self.mask
        while self.slots.unsafe_get(h) != SLOT_EMPTY:
            h = (h + 1) & self.mask
        self.slots.unsafe_set(h, slot)
        return h

    @no_inline
    def _grow_if_full(mut self):
        """Grow the table, over half full, unless it is large and has room."""
        var cap = self.mask + 1
        if cap < LARGE_TABLE or (len(self.kind) - self.frozen) * 16 > cap * 15:
            self._grow()

    def _grow(mut self):
        var cap = (self.mask + 1) * 2
        var old = self.slots^
        self.slots = List[UInt64](length=cap, fill=SLOT_EMPTY)
        self.mask = cap - 1
        # Permanent nodes must come first so their probe chains never pass
        # through slots that rollback is about to clear.
        var limit = self.size() if self.temp_start < 0 else self.temp_start
        for j in range(len(old)):
            var s = old[j]
            if s != SLOT_EMPTY and Int(_slot_id(s)) < limit:
                _ = self._place(s)
        for j in range(len(self.temp_slots)):
            var h = self._place(old[Int(self.temp_slots[j])])
            self.temp_slots[j] = UInt32(h)

    def begin_temps(mut self):
        """Start one non-nested group of temporary expressions."""
        debug_assert(self.temp_start < 0)
        self.temp_start = self.size()

    @always_inline
    def temp_mark(self) -> Int:
        """The first id of the current group of temporaries (-1 outside a group)."""
        return self.temp_start

    def commit_temps(mut self):
        """Keep the expressions inserted since begin_temps: they become permanent."""
        debug_assert(self.temp_start >= 0)
        self.temp_start = -1
        self.temp_slots.shrink(0)

    def rollback(mut self):
        """Clear just the slots inserted since begin_temps, then reuse the ids."""
        var n = self.temp_start
        debug_assert(n >= 0 and n + len(self.temp_slots) == self.size())
        self.temp_start = -1
        for i in range(len(self.temp_slots)):
            self.slots.unsafe_set(Int(self.temp_slots.unsafe_get(i)), SLOT_EMPTY)
        self.temp_slots.shrink(0)
        self.kind.shrink(n)
        self.a.shrink(n)
        self.b.shrink(n)
        self.c.shrink(n)
        self.lbr.shrink(n)
        self.flags.shrink(n)

    def intern(mut self, k: UInt8, a: UInt32, b: UInt32, c: UInt32, lbr: UInt32, flags: UInt8) -> UInt32:
        comptime if STATS:
            self.n_intern += 1
        var tag = _etag(k, a, b, c)
        var h = Int(tag) & self.mask
        while True:
            var s = self.slots.unsafe_get(h)
            if s == SLOT_EMPTY:
                break
            if _slot_tag(s) == tag:
                var sid = _slot_id(s)
                var si = Int(sid)
                if self.kind.unsafe_get(si) == k and self.a.unsafe_get(si) == a and self.b.unsafe_get(si) == b and self.c.unsafe_get(si) == c:
                    return sid
            h = (h + 1) & self.mask
        if self.frozen > 0:
            var found = self._find_frozen(tag, k, a, b, c)
            if found != NONE:
                return found
        var id = UInt32(len(self.kind))
        self.kind.append(k)
        self.a.append(a)
        self.b.append(b)
        self.c.append(c)
        self.lbr.append(lbr)
        self.flags.append(flags)
        self.slots.unsafe_set(h, _slot(tag, id))
        if self.temp_start >= 0:
            self.temp_slots.append(UInt32(h))
        if (len(self.kind) - self.frozen) * 2 > self.mask + 1:
            self._grow_if_full()
        return id

    # -- constructors --

    def bvar(mut self, i: UInt32) -> UInt32:
        return self.intern(E_BVAR, i, 0, 0, i + 1, 0)

    def fvar(mut self, id: UInt32) -> UInt32:
        return self.intern(E_FVAR, id, 0, 0, 0, F_FVAR)

    def sort(mut self, l: UInt32, has_param: Bool) -> UInt32:
        return self.intern(E_SORT, l, 0, 0, 0, F_LPARAM if has_param else 0)

    def const(mut self, n: UInt32, ll: UInt32, has_param: Bool) -> UInt32:
        return self.intern(E_CONST, n, ll, 0, 0, F_LPARAM if has_param else 0)

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        var l = max(self.lbr.unsafe_get(Int(f)), self.lbr.unsafe_get(Int(x)))
        return self.intern(E_APP, f, x, 0, l, self.flags.unsafe_get(Int(f)) | self.flags.unsafe_get(Int(x)))

    def _binder(mut self, k: UInt8, t: UInt32, body: UInt32) -> UInt32:
        var lb = self.lbr.unsafe_get(Int(body))
        var l = max(self.lbr.unsafe_get(Int(t)), lb - 1 if lb > 0 else 0)
        return self.intern(k, t, body, 0, l, self.flags.unsafe_get(Int(t)) | self.flags.unsafe_get(Int(body)))

    def lam(mut self, t: UInt32, body: UInt32) -> UInt32:
        return self._binder(E_LAM, t, body)

    def pi(mut self, t: UInt32, body: UInt32) -> UInt32:
        return self._binder(E_PI, t, body)

    def let_(mut self, t: UInt32, v: UInt32, body: UInt32) -> UInt32:
        var lb = self.lbr.unsafe_get(Int(body))
        var l = max(max(self.lbr.unsafe_get(Int(t)), self.lbr.unsafe_get(Int(v))), lb - 1 if lb > 0 else 0)
        var f = self.flags.unsafe_get(Int(t)) | self.flags.unsafe_get(Int(v)) | self.flags.unsafe_get(Int(body))
        return self.intern(E_LET, t, v, body, l, f)

    def natlit(mut self, pool_id: UInt32) -> UInt32:
        return self.intern(E_NAT, pool_id, 0, 0, 0, 0)

    def strlit(mut self, pool_id: UInt32) -> UInt32:
        return self.intern(E_STR, pool_id, 0, 0, 0, 0)

    def proj(mut self, sname: UInt32, idx: UInt32, e: UInt32) -> UInt32:
        return self.intern(E_PROJ, sname, idx, e, self.lbr.unsafe_get(Int(e)), self.flags.unsafe_get(Int(e)))

    # -- accessors --

    def k(self, e: UInt32) -> UInt8:
        return self.kind.unsafe_get(Int(e))

    @always_inline
    def flg(self, e: UInt32) -> UInt8:
        return self.flags.unsafe_get(Int(e))

    def has_fvar(self, e: UInt32) -> Bool:
        return (self.flags.unsafe_get(Int(e)) & F_FVAR) != 0

    def has_lparam(self, e: UInt32) -> Bool:
        return (self.flags.unsafe_get(Int(e)) & F_LPARAM) != 0

    def has_loose(self, e: UInt32) -> Bool:
        return self.lbr.unsafe_get(Int(e)) > 0

    def app_fn(self, e: UInt32) -> UInt32:
        var r = e
        while self.kind.unsafe_get(Int(r)) == E_APP:
            r = self.ga(r)
        return r

    def app_nargs(self, e: UInt32) -> Int:
        var r = e
        var n = 0
        while self.kind.unsafe_get(Int(r)) == E_APP:
            r = self.ga(r)
            n += 1
        return n

    def app_args(self, e: UInt32) -> List[UInt32]:
        var n = self.app_nargs(e)
        var out = List[UInt32](length=n, fill=0)
        var r = e
        var i = n - 1
        while self.kind.unsafe_get(Int(r)) == E_APP:
            out[i] = self.gb(r)
            r = self.ga(r)
            i -= 1
        return out^

    def mk_app_range(mut self, f: UInt32, args: List[UInt32], start: Int, end: Int) -> UInt32:
        var r = f
        for i in range(start, end):
            r = self.app(r, args[i])
        return r

    def mk_apps(mut self, f: UInt32, args: List[UInt32]) -> UInt32:
        return self.mk_app_range(f, args, 0, len(args))

    # -- loose bound variable operations --
    #
    # Each traversal memoizes on (expression, binder depth) in a scratch GenMap owned by
    # the store; `begin()` invalidates it in O(1). The traversals do not call each other
    # re-entrantly except instantiate -> lift, which use different maps.

    def lift(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        """Add `d` to every loose bound variable with index >= `s`."""
        if d == 0 or self.lbr.unsafe_get(Int(e)) <= s:
            return e
        self.lift_map.begin()
        return self._lift(e, s, d)

    def _lift(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        if self.lbr.unsafe_get(Int(e)) <= s:
            return e
        var key = (UInt64(e) << 24) | UInt64(s)
        var hit = self.lift_map.get(key)
        if hit != EMPTY32:
            return hit
        var k = self.kind.unsafe_get(Int(e))
        var r: UInt32
        if k == E_BVAR:
            r = self.bvar(self.ga(e) + d)
        elif k == E_APP:
            var f = self._lift(self.ga(e), s, d)
            var x = self._lift(self.gb(e), s, d)
            r = self.app(f, x)
        elif k == E_LAM or k == E_PI:
            var t = self._lift(self.ga(e), s, d)
            var bd = self._lift(self.gb(e), s + 1, d)
            r = self._binder(k, t, bd)
        elif k == E_LET:
            var t = self._lift(self.ga(e), s, d)
            var v = self._lift(self.gb(e), s, d)
            var bd = self._lift(self.gc(e), s + 1, d)
            r = self.let_(t, v, bd)
        elif k == E_PROJ:
            var inner = self._lift(self.gc(e), s, d)
            r = self.proj(self.ga(e), self.gb(e), inner)
        else:
            r = e
        self.lift_map.put(key, r)
        return r

    def lower(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        """Subtract `d` from loose bound variables with index >= `s` (they must be >= s + d)."""
        if d == 0 or self.lbr.unsafe_get(Int(e)) <= s:
            return e
        self.lower_map.begin()
        return self._lower(e, s, d)

    def _lower(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        if self.lbr.unsafe_get(Int(e)) <= s:
            return e
        var key = (UInt64(e) << 24) | UInt64(s)
        var hit = self.lower_map.get(key)
        if hit != EMPTY32:
            return hit
        var k = self.kind.unsafe_get(Int(e))
        var r: UInt32
        if k == E_BVAR:
            r = self.bvar(self.ga(e) - d)
        elif k == E_APP:
            var f = self._lower(self.ga(e), s, d)
            var x = self._lower(self.gb(e), s, d)
            r = self.app(f, x)
        elif k == E_LAM or k == E_PI:
            var t = self._lower(self.ga(e), s, d)
            var bd = self._lower(self.gb(e), s + 1, d)
            r = self._binder(k, t, bd)
        elif k == E_LET:
            var t = self._lower(self.ga(e), s, d)
            var v = self._lower(self.gb(e), s, d)
            var bd = self._lower(self.gc(e), s + 1, d)
            r = self.let_(t, v, bd)
        elif k == E_PROJ:
            var inner = self._lower(self.gc(e), s, d)
            r = self.proj(self.ga(e), self.gb(e), inner)
        else:
            r = e
        self.lower_map.put(key, r)
        return r

    def has_loose_bvar(mut self, e: UInt32, i: UInt32) -> Bool:
        """Does loose bound variable `i` occur in `e`?"""
        # mk_binding finishes this search before calling lower, which starts
        # its own generation, so the two traversals can share one scratch map.
        self.lower_map.begin()
        return self._has_loose_bvar(e, i)

    def _has_loose_bvar(mut self, e: UInt32, i: UInt32) -> Bool:
        var bound = self.lbr.unsafe_get(Int(e))
        if bound <= i:
            return False
        if bound - 1 == i:
            return True
        var k = self.kind.unsafe_get(Int(e))
        if k == E_BVAR:
            return False
        # The same subterm can occur under different numbers of binders.
        # A successful search returns immediately, so every revisit is a miss.
        var key = (UInt64(e) << 32) | UInt64(i)
        if self.lower_map.contains(key):
            return False
        self.lower_map.put(key, 0)
        if k == E_APP:
            return self._has_loose_bvar(self.ga(e), i) or self._has_loose_bvar(self.gb(e), i)
        if k == E_LAM or k == E_PI:
            return self._has_loose_bvar(self.ga(e), i) or self._has_loose_bvar(self.gb(e), i + 1)
        if k == E_LET:
            return (
                self._has_loose_bvar(self.ga(e), i)
                or self._has_loose_bvar(self.gb(e), i)
                or self._has_loose_bvar(self.gc(e), i + 1)
            )
        if k == E_PROJ:
            return self._has_loose_bvar(self.gc(e), i)
        return False

    def instantiate(mut self, e: UInt32, vals: List[UInt32]) -> UInt32:
        """Replace loose bvar `j` (j < len(vals)) by `vals[j]`; higher bvars drop by len(vals)."""
        if self.lbr.unsafe_get(Int(e)) == 0 or len(vals) == 0:
            return e
        self.inst_map.begin()
        return self._inst(e, 0, Span(vals), False)

    def instantiate1(mut self, e: UInt32, v: UInt32) -> UInt32:
        if self.lbr.unsafe_get(Int(e)) == 0:
            return e
        self.inst_map.begin()
        return self._inst1(e, 0, v)

    def _inst1(mut self, e: UInt32, off: UInt32, v: UInt32) -> UInt32:
        if self.lbr.unsafe_get(Int(e)) <= off:
            return e
        var k = self.kind.unsafe_get(Int(e))
        if k == E_BVAR:
            # Resolve a bvar without the memo: the result is `v` or a hash-consed bvar. Only a
            # value that `lift` must shift is memoized, so it is built once per offset.
            var i = self.ga(e)
            if i != off:
                return self.bvar(i - 1)
            if off == 0 or self.lbr.unsafe_get(Int(v)) == 0:
                return v
        var key = (UInt64(e) << 24) | UInt64(off)
        var hit = self.inst_map.get(key)
        if hit != EMPTY32:
            return hit
        var r: UInt32
        if k == E_BVAR:  # i == off, off > 0 and lbr(v) > 0
            r = self.lift(v, 0, off)
        elif k == E_APP:
            var f = self._inst1(self.ga(e), off, v)
            var x = self._inst1(self.gb(e), off, v)
            r = self.app(f, x)
        elif k == E_LAM or k == E_PI:
            var t = self._inst1(self.ga(e), off, v)
            var bd = self._inst1(self.gb(e), off + 1, v)
            r = self._binder(k, t, bd)
        elif k == E_LET:
            var t = self._inst1(self.ga(e), off, v)
            var v2 = self._inst1(self.gb(e), off, v)
            var bd = self._inst1(self.gc(e), off + 1, v)
            r = self.let_(t, v2, bd)
        elif k == E_PROJ:
            var inner = self._inst1(self.gc(e), off, v)
            r = self.proj(self.ga(e), self.gb(e), inner)
        else:
            r = e
        self.inst_map.put(key, r)
        return r

    def instantiate_rev(mut self, e: UInt32, vals: List[UInt32]) -> UInt32:
        """Replace loose bvar `j` by `vals[len - 1 - j]` (Lean's instantiateRev)."""
        return self.instantiate_rev_span(e, Span(vals))

    @always_inline
    def instantiate_rev_span(mut self, e: UInt32, vals: Span[UInt32, _]) -> UInt32:
        if len(vals) == 0 or self.lbr.unsafe_get(Int(e)) == 0:
            return e
        if len(vals) == 1:
            return self.instantiate1(e, vals[0])
        self.inst_map.begin()
        return self._inst(e, 0, vals, True)

    def _inst(mut self, e: UInt32, off: UInt32, vals: Span[UInt32, _], rev: Bool) -> UInt32:
        if self.lbr.unsafe_get(Int(e)) <= off:
            return e
        var k = self.kind.unsafe_get(Int(e))
        if k == E_BVAR:
            # Resolve a bvar without the memo: the result is `v` or a hash-consed bvar. Only a
            # value that `lift` must shift is memoized, so it is built once per offset.
            var i = self.ga(e)
            var j = Int(i - off)
            var n = len(vals)
            if j >= n:
                return self.bvar(i - UInt32(n))
            var v = vals[n - 1 - j] if rev else vals[j]
            if off == 0 or self.lbr.unsafe_get(Int(v)) == 0:
                return v
        var key = (UInt64(e) << 24) | UInt64(off)
        var hit = self.inst_map.get(key)
        if hit != EMPTY32:
            return hit
        var r: UInt32
        if k == E_BVAR:  # j < n, off > 0 and the value has loose bvars
            var j = Int(self.ga(e) - off)
            var n = len(vals)
            r = self.lift(vals[n - 1 - j] if rev else vals[j], 0, off)
        elif k == E_APP:
            var f = self._inst(self.ga(e), off, vals, rev)
            var x = self._inst(self.gb(e), off, vals, rev)
            r = self.app(f, x)
        elif k == E_LAM or k == E_PI:
            var t = self._inst(self.ga(e), off, vals, rev)
            var bd = self._inst(self.gb(e), off + 1, vals, rev)
            r = self._binder(k, t, bd)
        elif k == E_LET:
            var t = self._inst(self.ga(e), off, vals, rev)
            var v2 = self._inst(self.gb(e), off, vals, rev)
            var bd = self._inst(self.gc(e), off + 1, vals, rev)
            r = self.let_(t, v2, bd)
        elif k == E_PROJ:
            var inner = self._inst(self.gc(e), off, vals, rev)
            r = self.proj(self.ga(e), self.gb(e), inner)
        else:
            r = e
        self.inst_map.put(key, r)
        return r

    def abstract(mut self, e: UInt32, fvars: List[UInt32]) -> UInt32:
        """Replace free variable expressions `fvars[i]` by bvar (n - 1 - i) (Lean's abstract)."""
        if not self.has_fvar(e) or len(fvars) == 0:
            return e
        self.abs_pos.begin()
        for i in range(len(fvars)):
            self.abs_pos.put(UInt64(fvars[i]), UInt32(i))
        self.abs_map.begin()
        return self._abs(e, 0, len(fvars))

    def _abs(mut self, e: UInt32, off: UInt32, n: Int) -> UInt32:
        if not self.has_fvar(e):
            return e
        var key = (UInt64(e) << 24) | UInt64(off)
        var hit = self.abs_map.get(key)
        if hit != EMPTY32:
            return hit
        var k = self.kind.unsafe_get(Int(e))
        var r: UInt32
        if k == E_FVAR:
            var p = self.abs_pos.get(UInt64(e))
            if p != EMPTY32:
                r = self.bvar(off + UInt32(n - 1 - Int(p)))
            else:
                r = e
        elif k == E_APP:
            var f = self._abs(self.ga(e), off, n)
            var x = self._abs(self.gb(e), off, n)
            r = self.app(f, x)
        elif k == E_LAM or k == E_PI:
            var t = self._abs(self.ga(e), off, n)
            var bd = self._abs(self.gb(e), off + 1, n)
            r = self._binder(k, t, bd)
        elif k == E_LET:
            var t = self._abs(self.ga(e), off, n)
            var v = self._abs(self.gb(e), off, n)
            var bd = self._abs(self.gc(e), off + 1, n)
            r = self.let_(t, v, bd)
        elif k == E_PROJ:
            var inner = self._abs(self.gc(e), off, n)
            r = self.proj(self.ga(e), self.gb(e), inner)
        else:
            r = e
        self.abs_map.put(key, r)
        return r
