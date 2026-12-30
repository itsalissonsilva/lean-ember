"""Term storage: interned names, hash-consed universe levels and expressions.

Every name, level, level list and expression is identified by a dense UInt32 id.
Levels and expressions are hash-consed, so structural equality is id equality.
An expression is a `Node` of 16 bytes: its kind and operands, and what is known of its variables.
"""

from std.memory import bitcast
from std.os import abort
from std.sys import get_defined_int, size_of
from mojolean.pages import WordTable, filled, push
from mojolean.stats import STATS
from mojolean.hashmap import U32Map, U64Map, GenMap, EMPTY32

comptime NONE: UInt32 = 0xFFFFFFFF

# ---------------------------------------------------------------------------
# Names
# ---------------------------------------------------------------------------

enum NameKind(Equatable, TrivialRegisterPassable):
    case ANON
    case STR
    case NUM


@always_inline
def _mix(h: UInt64, word: UInt64) -> UInt64:
    var x = (h ^ word) * 0x9E3779B97F4A7C15
    return x ^ (x >> 32)


struct NameTable(Movable):
    var parent: List[UInt32]
    var kind: List[NameKind]
    var sval: List[String]
    var nval: List[UInt64]
    var hashes: List[UInt32]
    # Open addressing with linear probing, at most half full. 0, the anonymous name, is an empty slot
    var slots: List[UInt32]

    def __init__(out self):
        self.parent = [0]
        self.kind = [NameKind.ANON]
        self.sval = [String("")]
        self.nval = [0]
        self.hashes = [0]
        self.slots = List[UInt32](length=1024, fill=0)

    def mk_str(mut self, p: UInt32, s: StringSpan) -> UInt32:
        var bytes = s.as_bytes()
        var n = len(bytes)
        var h = _mix(UInt64(n), UInt64(p))
        var i = 0
        while i + 8 <= n:
            h = _mix(h, bitcast[DType.uint64, 1](bytes.unsafe_ptr().unsafe_offset(i).unsafe_load[8]()))
            i += 8
        var rest: UInt64 = 0
        while i < n:
            rest = rest << 8 | UInt64(bytes.unsafe_get(i))
            i += 1
        var hash = _mix(h, rest).cast[DType.uint32]()
        var slot = Int(hash) & (len(self.slots) - 1)
        while True:
            var id = self.slots.unsafe_get(slot)
            if id == 0:
                break
            var at = Int(id)
            if self.hashes[at] == hash and self.parent[at] == p and self.kind[at] == .STR and self.sval[at] == s:
                return id
            slot = (slot + 1) & (len(self.slots) - 1)
        return self._add(slot, hash, p, .STR, String(s), 0)

    def mk_num(mut self, p: UInt32, n: UInt64) -> UInt32:
        var hash = _mix(_mix(1, UInt64(p)), n).cast[DType.uint32]()
        var slot = Int(hash) & (len(self.slots) - 1)
        while True:
            var id = self.slots.unsafe_get(slot)
            if id == 0:
                break
            var at = Int(id)
            if self.hashes[at] == hash and self.parent[at] == p and self.kind[at] == .NUM and self.nval[at] == n:
                return id
            slot = (slot + 1) & (len(self.slots) - 1)
        return self._add(slot, hash, p, .NUM, String(""), n)

    @always_inline
    def _add(mut self, slot: Int, hash: UInt32, p: UInt32, kind: NameKind, var s: String, n: UInt64) -> UInt32:
        """Add a name that is not in the table, whose probe ended at `slot`."""
        var id = UInt32(len(self.kind))
        self.parent.append(p)
        self.kind.append(kind)
        self.sval.append(s^)
        self.nval.append(n)
        self.hashes.append(hash)
        self.slots.unsafe_set(slot, id)
        if 2 * len(self.kind) > len(self.slots):
            self._grow()
        return id

    @no_inline
    def _grow(mut self):
        var mask = 2 * len(self.slots) - 1
        self.slots = filled(mask + 1, UInt32(0))
        for id in range(1, len(self.hashes)):
            var slot = Int(self.hashes[id]) & mask
            while self.slots.unsafe_get(slot) != 0:
                slot = (slot + 1) & mask
            self.slots.unsafe_set(slot, UInt32(id))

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
            if self.kind[Int(cur)] == .STR:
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
        if self.kind[Int(b)] == .STR:
            var s = self.sval[Int(b)]
            return self.mk_str(p, s)
        return self.mk_num(p, self.nval[Int(b)])

    def append_index_after(mut self, n: UInt32, idx: Int) -> UInt32:
        if self.kind[Int(n)] == .STR:
            var s = self.sval[Int(n)] + "_" + String(idx)
            return self.mk_str(self.parent[Int(n)], s)
        return self.mk_str(n, "_" + String(idx))

    def replace_prefix(mut self, n: UInt32, pre: UInt32, new: UInt32) -> UInt32:
        if n == pre:
            return new
        if n == 0:
            return 0
        var p = self.replace_prefix(self.parent[Int(n)], pre, new)
        if self.kind[Int(n)] == .STR:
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
        return self.kind[Int(cur)] == .STR and self.sval[Int(cur)] == first


# ---------------------------------------------------------------------------
# Universe levels
# ---------------------------------------------------------------------------

enum LevelKind(Equatable, TrivialRegisterPassable):
    case ZERO
    case SUCC
    case MAX
    case IMAX
    case PARAM

    def order(self) -> UInt8:
        """Its place in Lean's `level_kind`. `LevelStore.normalize` sorts by it, and `mk` has it in
        its keys, in 4 bits."""
        match self:
            case .ZERO:
                return 0
            case .SUCC:
                return 1
            case .MAX:
                return 2
            case .IMAX:
                return 3
            case .PARAM:
                return 4


enum LevelSign(Equatable, TrivialRegisterPassable):
    """What is known of a level for every assignment of its parameters."""

    case ZERO
    case POSITIVE
    case UNKNOWN


comptime MAX_VISITS = 1 << 40
"""Where counting the nodes of a level ends."""


struct LevelStore(Movable):
    var kind: List[LevelKind]
    var a: List[UInt32]
    var b: List[UInt32]
    var hasp: List[Bool]
    # What would otherwise need a walk of the level, which may be a large tree of few nodes.
    var bases: List[UInt32]  # without its outer `succ`s
    var offsets: List[UInt32]  # how many those are
    var signs: List[LevelSign]
    var visits: List[Int]  # nodes of its tree, the right side of an `imax` counted twice, up to MAX_VISITS
    var index: U64Map
    var norm_cache: U32Map

    def __init__(out self):
        self.kind = List[LevelKind]()
        self.a = List[UInt32]()
        self.b = List[UInt32]()
        self.hasp = List[Bool]()
        self.bases = List[UInt32]()
        self.offsets = List[UInt32]()
        self.signs = List[LevelSign]()
        self.visits = List[Int]()
        self.index = U64Map()
        self.norm_cache = U32Map()
        _ = self.mk(.ZERO, 0, 0)

    def mk(mut self, k: LevelKind, a: UInt32, b: UInt32) -> UInt32:
        var key = (UInt64(k.order()) << 60) | (UInt64(a) << 30) | UInt64(b)
        var found = self.index.get(key)
        if found != EMPTY32:
            return found
        var id = UInt32(len(self.kind))
        var hp = False
        var base = id
        var offset = UInt32(0)
        var sign = LevelSign.UNKNOWN
        var visits = 1
        match k:
            case .ZERO:
                sign = .ZERO
            case .PARAM:
                hp = True
            case .SUCC:
                hp = self.hasp[Int(a)]
                base = self.bases[Int(a)]
                offset = self.offsets[Int(a)] + 1
                sign = .POSITIVE
                visits += self.visits[Int(a)]
            case .MAX | .IMAX:
                hp = self.hasp[Int(a)] or self.hasp[Int(b)]
                var x = self.signs[Int(a)]
                var y = self.signs[Int(b)]
                sign = y
                visits += self.visits[Int(a)] + self.visits[Int(b)]
                if k == .IMAX:
                    visits += self.visits[Int(b)]
                elif x == .POSITIVE or y == .ZERO:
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
    def k(self, l: UInt32) -> LevelKind:
        return self.kind[Int(l)]

    @always_inline
    def has_param(self, l: UInt32) -> Bool:
        return self.hasp[Int(l)]

    def zero(self) -> UInt32:
        return 0

    def succ(mut self, l: UInt32) -> UInt32:
        return self.mk(.SUCC, l, 0)

    def max_raw(mut self, x: UInt32, y: UInt32) -> UInt32:
        return self.mk(.MAX, x, y)

    def imax_raw(mut self, x: UInt32, y: UInt32) -> UInt32:
        return self.mk(.IMAX, x, y)

    def param(mut self, n: UInt32) -> UInt32:
        return self.mk(.PARAM, n, 0)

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
        return self.signs[Int(l)] == .POSITIVE

    def is_always_zero(self, l: UInt32) -> Bool:
        """True if `l` is zero for every assignment of its parameters."""
        return self.signs[Int(l)] == .ZERO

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
        if self.kind[Int(l2)] == .MAX and (self.ga(l2) == l1 or self.gb(l2) == l1):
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
        match k:
            case .ZERO:
                return l
            case .PARAM:
                var n = self.ga(l)
                for i in range(len(params)):
                    if params[i] == n:
                        return vals[i]
                return l
            case .SUCC:
                return self.succ(self.instantiate(self.ga(l), params, vals))
            case .MAX | .IMAX:
                var x = self.instantiate(self.ga(l), params, vals)
                var y = self.instantiate(self.gb(l), params, vals)
                return self.max_simp(x, y) if k == .MAX else self.imax_simp(x, y)

    # -- normalization and comparison, following the C++ kernel (level.cpp) --

    def _push_max_args(self, l: UInt32, mut out: List[UInt32]):
        if self.kind[Int(l)] == .MAX:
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
                return k1.order() < k2.order()
            if k1 == .PARAM:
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
        var result: UInt32
        match self.kind[Int(r)]:
            case .ZERO | .PARAM | .SUCC:  # a base is not a `succ`
                result = l
            case .IMAX:
                var l1 = self.normalize(self.ga(r))
                var l2 = self.normalize(self.gb(r))
                result = self.succ_n(self.imax_simp(l1, l2), k)
            case .MAX:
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
        match self.kind[Int(l)]:
            case .ZERO:
                pass
            case .PARAM:
                if under:
                    var n = self.ga(l)
                    for i in range(len(out)):
                        if out[i] == n:
                            return
                    out.append(n)
            case .SUCC:
                self._collect_imax_params(self.ga(l), under, out)
            case .MAX:
                self._collect_imax_params(self.ga(l), under, out)
                self._collect_imax_params(self.gb(l), under, out)
            case .IMAX:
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
        match self.kind[Int(l)]:
            case .ZERO:
                if add > const:
                    const = add
            case .SUCC:
                self._mp(self.ga(l), split, mask, const, params, offs, add + 1)
            case .MAX:
                self._mp(self.ga(l), split, mask, const, params, offs, add)
                self._mp(self.gb(l), split, mask, const, params, offs, add)
            case .IMAX:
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
            case .PARAM:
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
        if k2 == .MAX:
            return self.is_geq(l1, self.ga(l2)) and self.is_geq(l1, self.gb(l2))
        if k1 == .MAX and (self.is_geq(self.ga(l1), l2) or self.is_geq(self.gb(l1), l2)):
            return True
        if k2 == .IMAX:
            return self.is_geq(l1, self.ga(l2)) and self.is_geq(l1, self.gb(l2))
        if k1 == .IMAX:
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

    def _same(self, id: UInt32, ls: Span[UInt32, _]) -> Bool:
        if Int(self.length[Int(id)]) != len(ls):
            return False
        var s = Int(self.start[Int(id)])
        for i in range(len(ls)):
            if self.items[s + i] != ls[i]:
                return False
        return True

    def intern(mut self, ls: Span[UInt32, _], levels: LevelStore) -> UInt32:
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
        var out = List[UInt32](capacity=self.size(id))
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

enum ExprKind(Equatable, TrivialRegisterPassable):
    """The kind of an expression. A `match` over it names every kind, without `case _`, so that the
    compiler tells where a new one is missing."""

    case BVAR
    case FVAR
    case SORT
    case CONST
    case APP
    case LAM
    case PI
    case NAT
    case STR
    case LET
    case PROJ  # the last one: see `of`

    @staticmethod
    @always_inline
    def of(info: UInt32) -> Self:
        """The kind in the `info` of a `Node`. Mojo does not promise that an enum is its case's index
        in one byte."""
        comptime assert size_of[Self]() == 1 and Self.PROJ.bits() == 10
        var bits = UInt8(info & KIND_MASK)
        debug_assert(UInt32(bits) <= Self.PROJ.bits(), "not a kind of expression")
        return Pointer(to=bits).unsafe_bitcast[Self]()[]

    @always_inline
    def bits(self) -> UInt32:
        return UInt32(Pointer(to=self).unsafe_bitcast[UInt8]()[])


comptime KIND_MASK: UInt32 = 15
comptime F_FVAR: UInt32 = 16
comptime F_LPARAM: UInt32 = 32
comptime ONE_LOOSE: UInt32 = 64
comptime MAX_BVAR = (1 << 20) - 2
"""The largest index of a bound variable in an export, as in Lean (`src/kernel/expr.cpp`)."""
comptime MAX_NODE_BVAR = (1 << 26) - 2
"""The largest that a `Node` can hold: instantiating moves variables under binders."""


@fieldwise_init
struct Node(TrivialRegisterPassable):
    """An expression in 16 bytes. `info` has its kind in the low 4 bits, then F_FVAR and F_LPARAM if
    it has free variables or universe parameters, and in the other 26 bits one more than the
    largest index of its loose bound variables, 0 if it has none. `c` is the body of a `let`, the
    structure of a projection, and else `ExprStore.reads`. The kind and operands decide the rest."""

    var info: UInt32
    var a: UInt32
    var b: UInt32
    var c: UInt32

    @always_inline
    def same(self, other: Self) -> Bool:
        return ((self.info ^ other.info) | (self.a ^ other.a) | (self.b ^ other.b) | (self.c ^ other.c)) == 0

    @always_inline
    def tag(self) -> UInt32:
        """The low 32 bits of the node's hash, which its slot keeps."""
        var h = UInt64(self.info & KIND_MASK) * 0x9E3779B97F4A7C15
        h ^= UInt64(self.a) * 0xC2B2AE3D27D4EB4F
        h = (h ^ (h >> 29)) * 0xBF58476D1CE4E5B9
        h ^= UInt64(self.b) * 0x165667B19E3779F9
        h = (h ^ (h >> 31)) * 0x94D049BB133111EB
        h ^= UInt64(self.c) * 0x27D4EB2F165667C5
        return (h ^ (h >> 32)).cast[DType.uint32]()

    @always_inline
    def home(self, tag: UInt32) -> UInt32:
        """The line of the table to look in first, before masking: that of the newest operand, since
        it was often made just before and the line is then in cache."""
        var k = self.info & KIND_MASK
        if k - ExprKind.APP.bits() <= ExprKind.PI.bits() - ExprKind.APP.bits():
            return max(self.a, self.b) >> 2
        if k == ExprKind.LET.bits():
            return max(self.a, self.b, self.c) >> 2
        if k == ExprKind.PROJ.bits():
            return self.c >> 2
        return tag >> 3  # the low bits choose the slot in the line


@always_inline
def _join(x: UInt32, y: UInt32) -> UInt32:
    """The `info` of a node with parts of `info` `x` and `y`, but for its kind."""
    return ((x | y) & (F_FVAR | F_LPARAM)) | (max(x, y) & ~(ONE_LOOSE - 1))


@always_inline
def _under_binder(info: UInt32) -> UInt32:
    """What the body of a binder adds to the binder's `info`."""
    return info - ONE_LOOSE if info >= ONE_LOOSE else info


@always_inline
def _reads_under_binder(reads: UInt32) -> UInt32:
    """What the body of a binder adds to the binder's `reads`. The last bit stays."""
    return (reads >> 1) | (reads & (1 << 31))


comptime LARGE_TABLE = get_defined_int["LARGE_TABLE", 1 << 25]()
"""Slots (256 MB) from which the expression table grows when 15/16 full, not half full. Its probes
are longer, but doubling it adds 512 MB or more to the peak. Mathlib fills 2^27 slots to 88%."""

comptime SLOT_EMPTY: UInt64 = 0xFFFFFFFFFFFFFFFF
"""An empty slot of the expression table (no node has id NONE, so no slot holds this)."""


@always_inline
def _slot(tag: UInt32, id: UInt32) -> UInt64:
    return (UInt64(tag) << 32) | UInt64(id)


comptime LINE = 8
"""Slots in a cache line."""


@always_inline
def _probe[
    frozen: Bool = False
](slots: WordTable, lines: Int, nodes: List[Node], tag: UInt32, node: Node, limit: Int = 0) -> Tuple[UInt32, Int]:
    """The id of `node`, or NONE and the slot to put it in. A node is in its home line or, if that
    was full, in the next one with room, at steps that its tag fixes. They are long, since a full
    line has full lines around it, and odd, so they visit every line. Only the newest nodes are
    ever removed, so a line that was full when a node passed it still is.

    With `frozen`, look only for the nodes below `limit`: another process may be adding later ones."""
    var line = Int(node.home(tag)) & (lines - 1)
    while True:
        for i in range(LINE):
            var h = line * LINE + ((Int(tag) + i) & (LINE - 1))
            var s = slots.unsafe_get(h)
            if s == SLOT_EMPTY:
                return (NONE, h)
            if _slot_tag(s) == tag:
                var id = _slot_id(s)
                comptime if frozen:
                    if Int(id) >= limit:
                        continue
                if nodes.unsafe_get(Int(id)).same(node):
                    return (id, h)
        line = (line + Int((tag >> 7) | 1)) & (lines - 1)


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
# -D ASSERT=all checks the masked slot indices and node accesses as well.
struct ExprStore(Movable):
    var nodes: List[Node]
    # Hash-consing table: each slot holds a node's id and 32 bits of its hash (tag), so a
    # probe skips other nodes, and growing need not hash again. See `_probe`.
    var slots: WordTable
    var mask: Int
    var temp_start: Int
    var temp_slots: List[UInt32]
    # `reads` of the `let`s and projections with loose variables. `rollback` leaves its entries, so
    # making a node always writes its own.
    var other_reads: U32Map
    var inst_map: GenMap
    var lift_map: GenMap
    var lower_map: GenMap
    var abs_map: GenMap
    var abs_pos: GenMap
    var one: List[UInt32]
    var n_intern: Int
    # Whether forked processes share the table (`share`).
    var shared: Bool
    # In a forked process (`freeze`), the nodes below `frozen` are hash-consed in `fslots`, which
    # only its parent writes, and the nodes from it up in `slots`.
    var frozen: Int
    var fslots: WordTable
    var fmask: Int

    def __init__(out self):
        self.nodes = List[Node]()
        self.n_intern = 0
        self.slots = WordTable(1 << 16, SLOT_EMPTY)
        self.mask = (1 << 16) - 1
        self.temp_start = -1
        self.temp_slots = List[UInt32]()
        self.other_reads = U32Map()
        self.inst_map = GenMap()
        self.lift_map = GenMap()
        self.lower_map = GenMap()
        self.abs_map = GenMap()
        self.abs_pos = GenMap()
        self.one = List[UInt32](length=1, fill=0)
        self.shared = False
        self.frozen = 0
        self.fslots = WordTable(0, SLOT_EMPTY)
        self.fmask = 0

    def share(mut self):
        """Keep the table in memory shared with the processes forked from now on, so that adding
        nodes, which are spread over all of it, copies no pages. Those processes must `freeze`."""
        self.shared = True
        self._resize(self.mask + 1)

    def freeze(mut self):
        """Hash-cons the nodes made from now on in a table of their own, since the parent of this
        process goes on writing the one it shares. The traversal memos start empty, so as not to
        copy the pages of the parent's."""
        debug_assert(self.temp_start < 0 and self.frozen == 0)
        self.frozen = self.size()
        self.fslots = self.slots^
        self.fmask = self.mask
        self.shared = False
        self.slots = WordTable(1 << 16, SLOT_EMPTY)
        self.mask = (1 << 16) - 1
        self.inst_map = GenMap()
        self.lift_map = GenMap()
        self.lower_map = GenMap()
        self.abs_map = GenMap()
        self.abs_pos = GenMap()

    def size(self) -> Int:
        return len(self.nodes)

    @always_inline
    def at(ref self, e: UInt32) -> ref[origin_of(self.nodes.unsafe_get(0))] Node:
        return self.nodes.unsafe_get(Int(e))

    @always_inline
    def ga(self, e: UInt32) -> UInt32:
        return self.at(e).a

    @always_inline
    def gb(self, e: UInt32) -> UInt32:
        return self.at(e).b

    @always_inline
    def gc(self, e: UInt32) -> UInt32:
        return self.at(e).c

    def expect(mut self, count: Int):
        """Make the table as large as it would get with `count` nodes. Growing it takes 1 to 2% of
        the instructions of a run."""
        var cap = self.mask + 1
        while count * 2 > cap and (cap < LARGE_TABLE or count * 16 > cap * 15):
            cap *= 2
        if cap > self.mask + 1:
            self._resize(cap)

    @no_inline
    def _grow_if_full(mut self):
        """Grow the table, over half full, unless it is large and has room."""
        var cap = self.mask + 1
        if cap < LARGE_TABLE or (len(self.nodes) - self.frozen) * 16 > cap * 15:
            self._resize((self.mask + 1) * 2)

    def _resize(mut self, cap: Int):
        var old = self.slots^
        self.slots = WordTable(cap, SLOT_EMPTY, self.shared)
        self.mask = cap - 1
        # Temporaries come last (see `_probe`).
        var limit = self.size() if self.temp_start < 0 else self.temp_start
        for j in range(len(old)):
            var s = old.unsafe_get(j)
            if s != SLOT_EMPTY and Int(_slot_id(s)) < limit:
                _ = self._place(s)
        for j in range(len(self.temp_slots)):
            self.temp_slots[j] = UInt32(self._place(old.unsafe_get(Int(self.temp_slots[j]))))

    @always_inline
    def _place(mut self, slot: UInt64) -> Int:
        """Put a node that is not in the table where `_probe` looks for it."""
        ref node = self.nodes.unsafe_get(Int(_slot_id(slot)))
        var h = _probe(self.slots, (self.mask + 1) // LINE, self.nodes, _slot_tag(slot), node)[1]
        self.slots.unsafe_set(h, slot)
        return h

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
        self.nodes.shrink(n)

    def intern(mut self, node: Node) -> UInt32:
        comptime if STATS:
            self.n_intern += 1
        var tag = node.tag()
        var found = _probe(self.slots, (self.mask + 1) // LINE, self.nodes, tag, node)
        if found[0] != NONE:
            return found[0]
        var h = found[1]
        if self.frozen > 0:
            var frozen = _probe[frozen=True](self.fslots, (self.fmask + 1) // LINE, self.nodes, tag, node, self.frozen)[0]
            if frozen != NONE:
                return frozen
        var id = UInt32(len(self.nodes))
        push(self.nodes, node)
        self.slots.unsafe_set(h, _slot(tag, id))
        if self.temp_start >= 0:
            self.temp_slots.append(UInt32(h))
        if (len(self.nodes) - self.frozen) * 2 > self.mask + 1:
            self._grow_if_full()
        return id

    # -- constructors --

    def bvar(mut self, i: UInt32) -> UInt32:
        if i > MAX_NODE_BVAR:
            abort("bound variable index exceeds its limit")
        return self.intern(Node(ExprKind.BVAR.bits() | (i + 1) * ONE_LOOSE, i, 0, UInt32(1) << min(i, 31)))

    def fvar(mut self, id: UInt32) -> UInt32:
        return self.intern(Node(ExprKind.FVAR.bits() | F_FVAR, id, 0, 0))

    def sort(mut self, l: UInt32, has_param: Bool) -> UInt32:
        return self.intern(Node(ExprKind.SORT.bits() | (F_LPARAM if has_param else 0), l, 0, 0))

    def const(mut self, n: UInt32, ll: UInt32, has_param: Bool) -> UInt32:
        return self.intern(Node(ExprKind.CONST.bits() | (F_LPARAM if has_param else 0), n, ll, 0))

    @always_inline
    def info(self, e: UInt32) -> UInt32:
        return self.at(e).info

    @always_inline
    def reads(self, e: UInt32) -> UInt32:
        """The loose bound variables of `e`: bit `i` for variable `i`, and the last bit for all from
        31 on. Under binders, one of those also sets bits of variables that `e` may not read."""
        ref node = self.at(e)
        match ExprKind.of(node.info):
            case .LET | .PROJ:  # `c` is an operand
                return self.other_reads.get(e) if node.info >= ONE_LOOSE else 0
            case .BVAR | .FVAR | .SORT | .CONST | .APP | .LAM | .PI | .NAT | .STR:
                return node.c

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        var info = _join(self.info(f), self.info(x))
        return self.intern(Node(ExprKind.APP.bits() | info, f, x, self.reads(f) | self.reads(x)))

    def _binder(mut self, k: ExprKind, t: UInt32, body: UInt32) -> UInt32:
        var info = _join(self.info(t), _under_binder(self.info(body)))
        return self.intern(Node(k.bits() | info, t, body, self.reads(t) | _reads_under_binder(self.reads(body))))

    def lam(mut self, t: UInt32, body: UInt32) -> UInt32:
        return self._binder(.LAM, t, body)

    def pi(mut self, t: UInt32, body: UInt32) -> UInt32:
        return self._binder(.PI, t, body)

    def let_(mut self, t: UInt32, v: UInt32, body: UInt32) -> UInt32:
        var info = _join(_join(self.info(t), self.info(v)), _under_binder(self.info(body)))
        var e = self.intern(Node(ExprKind.LET.bits() | info, t, v, body))
        if info >= ONE_LOOSE:
            self.other_reads.put(e, self.reads(t) | self.reads(v) | _reads_under_binder(self.reads(body)))
        return e

    def natlit(mut self, pool_id: UInt32) -> UInt32:
        return self.intern(Node(ExprKind.NAT.bits(), pool_id, 0, 0))

    def strlit(mut self, pool_id: UInt32) -> UInt32:
        return self.intern(Node(ExprKind.STR.bits(), pool_id, 0, 0))

    def proj(mut self, sname: UInt32, idx: UInt32, e: UInt32) -> UInt32:
        var r = self.intern(Node(ExprKind.PROJ.bits() | (self.info(e) & ~KIND_MASK), sname, idx, e))
        if self.has_loose(e):
            self.other_reads.put(r, self.reads(e))
        return r

    # -- accessors --

    @always_inline
    def k(self, e: UInt32) -> ExprKind:
        return ExprKind.of(self.info(e))

    @always_inline
    def loose(self, e: UInt32) -> UInt32:
        """One more than the largest index of a loose bound variable of `e`, 0 if it has none."""
        return self.info(e) // ONE_LOOSE

    @always_inline
    def has_fvar(self, e: UInt32) -> Bool:
        return (self.info(e) & F_FVAR) != 0

    @always_inline
    def has_lparam(self, e: UInt32) -> Bool:
        return (self.info(e) & F_LPARAM) != 0

    @always_inline
    def has_loose(self, e: UInt32) -> Bool:
        return self.info(e) >= ONE_LOOSE

    def app_fn(self, e: UInt32) -> UInt32:
        var r = e
        while self.k(r) == .APP:
            r = self.ga(r)
        return r

    def app_nargs(self, e: UInt32) -> Int:
        var r = e
        var n = 0
        while self.k(r) == .APP:
            r = self.ga(r)
            n += 1
        return n

    def app_args(self, e: UInt32) -> List[UInt32]:
        var n = self.app_nargs(e)
        var out = List[UInt32](length=n, fill=0)
        var r = e
        var i = n - 1
        while self.k(r) == .APP:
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
        if d == 0 or self.loose(e) <= s:
            return e
        self.lift_map.begin()
        return self._lift(e, s, d)

    def _lift(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        if self.loose(e) <= s:
            return e
        var key = (UInt64(e) << 24) | UInt64(s)
        var hit = self.lift_map.get(key)
        if hit != EMPTY32:
            return hit
        var k = self.k(e)
        var r: UInt32
        match k:
            case .BVAR:
                r = self.bvar(self.ga(e) + d)
            case .APP:
                var f = self._lift(self.ga(e), s, d)
                var x = self._lift(self.gb(e), s, d)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._lift(self.ga(e), s, d)
                var bd = self._lift(self.gb(e), s + 1, d)
                r = self._binder(k, t, bd)
            case .LET:
                var t = self._lift(self.ga(e), s, d)
                var v = self._lift(self.gb(e), s, d)
                var bd = self._lift(self.gc(e), s + 1, d)
                r = self.let_(t, v, bd)
            case .PROJ:
                var inner = self._lift(self.gc(e), s, d)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .FVAR | .SORT | .CONST | .NAT | .STR:
                r = e
        self.lift_map.put(key, r)
        return r

    def lower(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        """Subtract `d` from loose bound variables with index >= `s` (they must be >= s + d)."""
        if d == 0 or self.loose(e) <= s:
            return e
        self.lower_map.begin()
        return self._lower(e, s, d)

    def _lower(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        if self.loose(e) <= s:
            return e
        var key = (UInt64(e) << 24) | UInt64(s)
        var hit = self.lower_map.get(key)
        if hit != EMPTY32:
            return hit
        var k = self.k(e)
        var r: UInt32
        match k:
            case .BVAR:
                r = self.bvar(self.ga(e) - d)
            case .APP:
                var f = self._lower(self.ga(e), s, d)
                var x = self._lower(self.gb(e), s, d)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._lower(self.ga(e), s, d)
                var bd = self._lower(self.gb(e), s + 1, d)
                r = self._binder(k, t, bd)
            case .LET:
                var t = self._lower(self.ga(e), s, d)
                var v = self._lower(self.gb(e), s, d)
                var bd = self._lower(self.gc(e), s + 1, d)
                r = self.let_(t, v, bd)
            case .PROJ:
                var inner = self._lower(self.gc(e), s, d)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .FVAR | .SORT | .CONST | .NAT | .STR:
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
        var bound = self.loose(e)
        if bound <= i:
            return False
        if bound - 1 == i:
            return True
        var k = self.k(e)
        if k == .BVAR:
            return False
        # The same subterm can occur under different numbers of binders.
        # A successful search returns immediately, so every revisit is a miss.
        var key = (UInt64(e) << 32) | UInt64(i)
        if self.lower_map.contains(key):
            return False
        self.lower_map.put(key, 0)
        match k:
            case .APP:
                return self._has_loose_bvar(self.ga(e), i) or self._has_loose_bvar(self.gb(e), i)
            case .LAM | .PI:
                return self._has_loose_bvar(self.ga(e), i) or self._has_loose_bvar(self.gb(e), i + 1)
            case .LET:
                return (
                    self._has_loose_bvar(self.ga(e), i)
                    or self._has_loose_bvar(self.gb(e), i)
                    or self._has_loose_bvar(self.gc(e), i + 1)
                )
            case .PROJ:
                return self._has_loose_bvar(self.gc(e), i)
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                return False

    def instantiate(mut self, e: UInt32, vals: List[UInt32]) -> UInt32:
        """Replace loose bvar `j` (j < len(vals)) by `vals[j]`; higher bvars drop by len(vals)."""
        if self.loose(e) == 0 or len(vals) == 0:
            return e
        self.inst_map.begin()
        return self._inst(e, 0, Span(vals), False)

    def instantiate1(mut self, e: UInt32, v: UInt32) -> UInt32:
        if self.loose(e) == 0:
            return e
        self.inst_map.begin()
        return self._inst1(e, 0, v)

    def _inst1(mut self, e: UInt32, off: UInt32, v: UInt32) -> UInt32:
        if self.loose(e) <= off:
            return e
        var k = self.k(e)
        if k == .BVAR:
            # Resolve a bvar without the memo: the result is `v` or a hash-consed bvar. Only a
            # value that `lift` must shift is memoized, so it is built once per offset.
            var i = self.ga(e)
            if i != off:
                return self.bvar(i - 1)
            if off == 0 or self.loose(v) == 0:
                return v
        var key = (UInt64(e) << 24) | UInt64(off)
        var hit = self.inst_map.get(key)
        if hit != EMPTY32:
            return hit
        var r: UInt32
        match k:
            case .BVAR:  # i == off, off > 0 and `v` has loose bvars
                r = self.lift(v, 0, off)
            case .APP:
                var f = self._inst1(self.ga(e), off, v)
                var x = self._inst1(self.gb(e), off, v)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._inst1(self.ga(e), off, v)
                var bd = self._inst1(self.gb(e), off + 1, v)
                r = self._binder(k, t, bd)
            case .LET:
                var t = self._inst1(self.ga(e), off, v)
                var v2 = self._inst1(self.gb(e), off, v)
                var bd = self._inst1(self.gc(e), off + 1, v)
                r = self.let_(t, v2, bd)
            case .PROJ:
                var inner = self._inst1(self.gc(e), off, v)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .FVAR | .SORT | .CONST | .NAT | .STR:
                r = e
        self.inst_map.put(key, r)
        return r

    def instantiate_rev(mut self, e: UInt32, vals: List[UInt32]) -> UInt32:
        """Replace loose bvar `j` by `vals[len - 1 - j]` (Lean's instantiateRev)."""
        return self.instantiate_rev_span(e, Span(vals))

    @always_inline
    def instantiate_rev_span(mut self, e: UInt32, vals: Span[UInt32, _]) -> UInt32:
        if len(vals) == 0 or self.loose(e) == 0:
            return e
        if len(vals) == 1:
            return self.instantiate1(e, vals[0])
        self.inst_map.begin()
        return self._inst(e, 0, vals, True)

    def _inst(mut self, e: UInt32, off: UInt32, vals: Span[UInt32, _], rev: Bool) -> UInt32:
        if self.loose(e) <= off:
            return e
        var k = self.k(e)
        if k == .BVAR:
            # Resolve a bvar without the memo: the result is `v` or a hash-consed bvar. Only a
            # value that `lift` must shift is memoized, so it is built once per offset.
            var i = self.ga(e)
            var j = Int(i - off)
            var n = len(vals)
            if j >= n:
                return self.bvar(i - UInt32(n))
            var v = vals[n - 1 - j] if rev else vals[j]
            if off == 0 or self.loose(v) == 0:
                return v
        var key = (UInt64(e) << 24) | UInt64(off)
        var hit = self.inst_map.get(key)
        if hit != EMPTY32:
            return hit
        var r: UInt32
        match k:
            case .BVAR:  # j < n, off > 0 and the value has loose bvars
                var j = Int(self.ga(e) - off)
                var n = len(vals)
                r = self.lift(vals[n - 1 - j] if rev else vals[j], 0, off)
            case .APP:
                var f = self._inst(self.ga(e), off, vals, rev)
                var x = self._inst(self.gb(e), off, vals, rev)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._inst(self.ga(e), off, vals, rev)
                var bd = self._inst(self.gb(e), off + 1, vals, rev)
                r = self._binder(k, t, bd)
            case .LET:
                var t = self._inst(self.ga(e), off, vals, rev)
                var v2 = self._inst(self.gb(e), off, vals, rev)
                var bd = self._inst(self.gc(e), off + 1, vals, rev)
                r = self.let_(t, v2, bd)
            case .PROJ:
                var inner = self._inst(self.gc(e), off, vals, rev)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .FVAR | .SORT | .CONST | .NAT | .STR:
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
        var k = self.k(e)
        var r: UInt32
        match k:
            case .FVAR:
                var p = self.abs_pos.get(UInt64(e))
                if p != EMPTY32:
                    r = self.bvar(off + UInt32(n - 1 - Int(p)))
                else:
                    r = e
            case .APP:
                var f = self._abs(self.ga(e), off, n)
                var x = self._abs(self.gb(e), off, n)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._abs(self.ga(e), off, n)
                var bd = self._abs(self.gb(e), off + 1, n)
                r = self._binder(k, t, bd)
            case .LET:
                var t = self._abs(self.ga(e), off, n)
                var v = self._abs(self.gb(e), off, n)
                var bd = self._abs(self.gc(e), off + 1, n)
                r = self.let_(t, v, bd)
            case .PROJ:
                var inner = self._abs(self.gc(e), off, n)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .BVAR | .SORT | .CONST | .NAT | .STR:
                r = e
        self.abs_map.put(key, r)
        return r
