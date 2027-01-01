"""Term storage: interned names, hash-consed universe levels and expressions.

Every name, level, level list and expression is identified by a dense UInt32 id.
Levels and expressions are hash-consed, so structural equality is id equality, but for the
expressions that the reader adds (`ExprStore.add_app`): see `ExprStore.in_table`.
An expression is a `Node` of 16 bytes: its kind and operands, and what is known of its variables.
"""

from std.memory import bitcast
from std.os import abort
from std.sys import get_defined_int, size_of
from mojolean.pages import WordTable, filled, push
from mojolean.stats import STATS
from mojolean.hashmap import EMPTY32, EMPTY_SLOT, U32Map, U64Map, U32Scratch, U64Scratch, slot_id, slot_of, slot_tag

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
        return self._intern(_mix(h, rest), p, .STR, s, 0)

    def mk_num(mut self, p: UInt32, n: UInt64) -> UInt32:
        return self._intern(_mix(_mix(1, UInt64(p)), n), p, .NUM, "", n)

    @always_inline
    def _intern(mut self, h: UInt64, p: UInt32, kind: NameKind, s: StringSpan, n: UInt64) -> UInt32:
        """The name that adds to `p` a component: the string `s`, or the number `n`."""
        var hash = h.cast[DType.uint32]()
        var slot = Int(hash) & (len(self.slots) - 1)
        while True:
            var found = self.slots.unsafe_get(slot)
            if found == 0:
                break
            var at = Int(found)
            if (
                self.hashes[at] == hash and self.parent[at] == p and self.kind[at] == kind
                and self.nval[at] == n and self.sval[at] == s
            ):
                return found
            slot = (slot + 1) & (len(self.slots) - 1)
        var id = UInt32(len(self.kind))
        self.parent.append(p)
        self.kind.append(kind)
        self.sval.append(String(s))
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
        for i in reversed(range(len(parts))):
            s += parts[i]
            if i > 0:
                s += "."
        return s

    def append(mut self, a: UInt32, b: UInt32) -> UInt32:
        """Name concatenation `a ++ b`."""
        if b == 0:
            return a
        return self._with_last_of(self.append(a, self.parent[Int(b)]), b)

    def _with_last_of(mut self, p: UInt32, n: UInt32) -> UInt32:
        """`p` with the last component of `n` added."""
        if self.kind[Int(n)] == .STR:
            var s = self.sval[Int(n)]
            return self.mk_str(p, s)
        return self.mk_num(p, self.nval[Int(n)])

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
        return self._with_last_of(self.replace_prefix(self.parent[Int(n)], pre, new), n)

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


struct MaxPlus(Movable):
    """A level without `imax`: the maximum of a constant and some `parameter + offset`, each
    parameter once. The constant is at least every offset."""

    var constant: Int
    var params: List[UInt32]
    var offsets: List[Int]

    def __init__(out self):
        self.constant = 0
        self.params = List[UInt32]()
        self.offsets = List[Int]()

    def is_zero(self) -> Bool:
        return self.constant == 0 and len(self.params) == 0

    def add_constant(mut self, n: Int):
        self.constant = max(self.constant, n)

    def add_param(mut self, param: UInt32, offset: Int):
        self.add_constant(offset)
        for i in range(len(self.params)):
            if self.params[i] == param:
                self.offsets[i] = max(self.offsets[i], offset)
                return
        self.params.append(param)
        self.offsets.append(offset)

    def at_most(self, other: Self) -> Bool:
        """Whether this is at most `other` for every assignment of the parameters."""
        if self.constant > other.constant:
            return False
        for i in range(len(self.params)):
            var found = False
            for j in range(len(other.params)):
                if other.params[j] == self.params[i] and other.offsets[j] >= self.offsets[i]:
                    found = True
                    break
            if not found:
                return False
        return True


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
                result = self._normalize_max(r, k)
        self.norm_cache.put(l, result)
        return result

    def _normalize_max(mut self, l: UInt32, k: Int) -> UInt32:
        """The normal form of `succ^k(l)`, where `l` is a `max`."""
        var todo = List[UInt32]()
        self._push_max_args(l, todo)
        var args = List[UInt32]()
        for arg in todo:
            self._push_max_args(self.normalize(arg), args)
        # insertion sort by _norm_lt
        for i in range(1, len(args)):
            var v = args[i]
            var j = i - 1
            while j >= 0 and self._norm_lt(v, args[j]):
                args[j + 1] = args[j]
                j -= 1
            args[j + 1] = v
        # Those with the same base are together, the largest one last: it is enough.
        var kept = List[UInt32]()
        for i in range(len(args)):
            if i + 1 == len(args) or self.base(args[i]) != self.base(args[i + 1]):
                kept.append(args[i])
        # A constant is the first one. It is not needed if another level has as many `succ`s.
        var first = 0
        if self.is_explicit(kept[0]):
            for i in range(1, len(kept)):
                if self.offset(kept[i]) >= self.offset(kept[0]):
                    first = 1
                    break
        for i in range(first, len(kept)):
            kept[i] = self.succ_n(kept[i], k)
        var r = kept[len(kept) - 1]
        for i in reversed(range(first, len(kept) - 1)):
            r = self.max_raw(kept[i], r)
        return r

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
                if under and self.ga(l) not in out:
                    out.append(self.ga(l))
            case .SUCC:
                self._collect_imax_params(self.ga(l), under, out)
            case .MAX:
                self._collect_imax_params(self.ga(l), under, out)
                self._collect_imax_params(self.gb(l), under, out)
            case .IMAX:
                self._collect_imax_params(self.ga(l), under, out)
                self._collect_imax_params(self.gb(l), True, out)

    def _add_max_plus(self, l: UInt32, add: Int, split: List[UInt32], mask: Int, mut out: MaxPlus):
        """Add `succ^add(l)` to `out`, in the case `mask`: the parameter `split[i]` is a successor if
        bit `i` is set, and else 0."""
        match self.kind[Int(l)]:
            case .ZERO:
                out.add_constant(add)
            case .SUCC:
                self._add_max_plus(self.ga(l), add + 1, split, mask, out)
            case .MAX:
                self._add_max_plus(self.ga(l), add, split, mask, out)
                self._add_max_plus(self.gb(l), add, split, mask, out)
            case .IMAX:
                var right = MaxPlus()
                self._add_max_plus(self.gb(l), 0, split, mask, right)
                if right.is_zero():
                    out.add_constant(add)
                else:
                    self._add_max_plus(self.ga(l), add, split, mask, out)
                    self._add_max_plus(self.gb(l), add, split, mask, out)
            case .PARAM:
                var n = self.ga(l)
                var offset = add
                for i in range(len(split)):
                    if split[i] == n:
                        if (mask >> i) & 1 == 0:
                            return out.add_constant(add)
                        offset = add + 1
                out.add_param(n, offset)

    def leq(mut self, x: UInt32, y: UInt32) raises -> Bool:
        if x == y or x == 0:
            return True
        var split = List[UInt32]()
        self._collect_imax_params(x, False, split)
        self._collect_imax_params(y, False, split)
        if len(split) > 16:
            raise Error("DECLINE: universe comparison exceeds the limit of 16 imax parameters")
        for mask in range(1 << len(split)):
            var left = MaxPlus()
            self._add_max_plus(x, 0, split, mask, left)
            var right = MaxPlus()
            self._add_max_plus(y, 0, split, mask, right)
            if not left.at_most(right):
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
        self.start = [0]
        self.length = [0]
        self.items = List[UInt32]()
        self.hasp = [False]
        self.index = U64Map()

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
        for l in ls:
            h = (h ^ UInt64(l)) * 0x100000001B3
        h &= 0x7FFFFFFFFFFFFFFF
        while True:
            var found = self.index.get(h)
            if found == EMPTY32:
                break
            if self._same(found, ls):
                return found
            h += 1
        var id = UInt32(len(self.start))
        self.start.append(UInt32(len(self.items)))
        self.length.append(UInt32(len(ls)))
        var hp = False
        for l in ls:
            self.items.append(l)
            hp = hp or levels.has_param(l)
        self.hasp.append(hp)
        self.index.put(h, id)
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
comptime MANY: UInt32 = 1 << 31
"""The bit of `ExprStore.reads` for all variables from 31 on. If it is not set, the mask is exact."""
comptime F_FVAR: UInt32 = 16
comptime F_LPARAM: UInt32 = 32
comptime F_APPLIED: UInt32 = 64
comptime F_APPLIED_TWICE: UInt32 = 128
comptime ONE_LOOSE: UInt32 = 256
comptime MAX_BVAR = (1 << 20) - 2
"""The largest index of a bound variable in an export, as in Lean (`src/kernel/expr.cpp`)."""
comptime MAX_NODE_BVAR = (1 << 24) - 2
"""The largest that a `Node` can hold: instantiating moves variables under binders."""


@fieldwise_init
struct Node(TrivialRegisterPassable):
    """An expression in 16 bytes. `info` has its kind in the low 4 bits, then F_FVAR and F_LPARAM if
    it has free variables or universe parameters, F_APPLIED and F_APPLIED_TWICE (see `applied_twice`),
    and in the other 24 bits one more than the largest index of its loose bound variables, 0 if it
    has none. `c` is the body of a `let`, the structure of a projection, and else `ExprStore.reads`.
    The kind and operands decide the rest, but for F_APPLIED and F_APPLIED_TWICE."""

    var info: UInt32
    var a: UInt32
    var b: UInt32
    var c: UInt32

    @always_inline
    def same(self, other: Self) -> Bool:
        return (((self.info ^ other.info) & KIND_MASK) | (self.a ^ other.a) | (self.b ^ other.b) | (self.c ^ other.c)) == 0

    @always_inline
    def tag(self) -> UInt32:
        """32 bits of the node's hash, which its slot keeps."""
        var h = (UInt64(self.a) << 32 | UInt64(self.b)) * 0x9E3779B97F4A7C15
        h ^= (UInt64(self.c) << 32 | UInt64(self.info & KIND_MASK)) * 0xC2B2AE3D27D4EB4F
        h = (h ^ (h >> 32)) * 0xBF58476D1CE4E5B9
        return (h >> 32).cast[DType.uint32]()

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
    return (reads >> 1) | (reads & MANY)


comptime LARGE_TABLE = get_defined_int["LARGE_TABLE", 1 << 25]()
"""Slots (256 MB) from which the expression table grows when 15/16 full, not half full. Its probes
are longer, but doubling it adds 512 MB or more to the peak."""

comptime LINE = 8
"""Slots in a cache line."""


@always_inline
def _probe[
    frozen: Bool = False
](slots: WordTable, mask: Int, nodes: List[Node], tag: UInt32, node: Node, limit: Int = 0) -> Tuple[UInt32, Int]:
    """The id of `node`, or NONE and the slot to put it in. A node is in its home line or, if that
    was full, in the next one with room, at steps that its tag fixes. They are long, since a full
    line has full lines around it, and odd, so they visit every line. Only the newest nodes are
    ever removed, so a line that was full when a node passed it still is.

    With `frozen`, look only for the nodes below `limit`: another process may be adding others."""
    var line_mask = mask >> 3
    comptime assert LINE == 1 << 3
    var line = Int(node.home(tag)) & line_mask
    while True:
        for i in range(LINE):
            var h = line * LINE + ((Int(tag) + i) & (LINE - 1))
            var s = slots.unsafe_get(h)
            if s == EMPTY_SLOT:
                return (NONE, h)
            if slot_tag(s) == tag:
                var id = slot_id(s)
                comptime if frozen:
                    if Int(id) >= limit:
                        continue
                if nodes.unsafe_get(Int(id)).same(node):
                    return (id, h)
        line = (line + Int((tag >> 7) | 1)) & line_mask


# The loader validates expression references and each node follows its children.
# Rollback can therefore drop a suffix without invalidating any permanent node.
# The closed type cache holds only permanent ids. All other expression caches
# are cleared by `reset` or `clear` before their next lookup. The CI build with
# -D ASSERT=all checks the masked slot indices and node accesses as well.
struct ExprStore(Movable):
    var nodes: List[Node]
    # Hash-consing table: each slot holds a node's id and 32 bits of its hash (tag), so a
    # probe skips other nodes, and growing need not hash again. See `_probe`.
    var slots: WordTable
    var mask: Int
    var used: Int  # slots that hold a node
    var temp_start: Int
    var temp_slots: List[UInt32]
    # `reads` of the `let`s and projections with loose variables. `rollback` leaves its entries, so
    # making a node always writes its own.
    var other_reads: U32Map
    var memo: U64Scratch  # of the traversal in progress (`_rewrite`)
    var lift_memo: U64Scratch  # the same for `lift`, which another traversal may call
    var positions: U64Scratch  # the free variables that `abstract` binds -> their bound variables
    # What `in_table` found: a bit for each expression that is in the table itself, and the ids of the
    # others, those of temporaries apart; then the ones it has to put there when these end, and its stack.
    var entered: List[UInt64]
    var table_ids: U32Map
    var temp_table_ids: U32Scratch
    var to_keep: List[UInt32]
    var to_enter: List[UInt32]
    var n_intern: Int
    # Whether forked processes share the table (`share`).
    var shared: Bool
    # In a forked process (`freeze`), `fslots`, which only its parent writes, has nodes below `frozen`,
    # and `slots` those that the process makes or enters (`in_table`).
    var frozen: Int
    var fslots: WordTable
    var fmask: Int

    def __init__(out self):
        self.nodes = List[Node]()
        self.n_intern = 0
        self.slots = WordTable(1 << 16, EMPTY_SLOT)
        self.mask = (1 << 16) - 1
        self.used = 0
        self.temp_start = -1
        self.temp_slots = List[UInt32]()
        self.other_reads = U32Map()
        self.memo = U64Scratch()
        self.lift_memo = U64Scratch()
        self.positions = U64Scratch()
        self.entered = List[UInt64]()
        self.table_ids = U32Map()
        self.temp_table_ids = U32Scratch()
        self.to_keep = List[UInt32]()
        self.to_enter = List[UInt32]()
        self.shared = False
        self.frozen = 0
        self.fslots = WordTable(0, EMPTY_SLOT)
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
        self.slots = WordTable(1 << 16, EMPTY_SLOT)
        self.mask = (1 << 16) - 1
        self.used = 0
        self.memo = U64Scratch()
        self.lift_memo = U64Scratch()
        self.positions = U64Scratch()
        self.temp_table_ids = U32Scratch()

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

    @no_inline
    def _grow_if_full(mut self):
        """Grow the table, over half full, unless it is large and has room."""
        var cap = self.mask + 1
        if cap < LARGE_TABLE or self.used * 16 > cap * 15:
            self._resize((self.mask + 1) * 2)

    def _resize(mut self, cap: Int):
        var old = self.slots^
        self.slots = WordTable(cap, EMPTY_SLOT, self.shared)
        self.mask = cap - 1
        # Temporaries come last (see `_probe`).
        var limit = self.size() if self.temp_start < 0 else self.temp_start
        for j in range(len(old)):
            var s = old.unsafe_get(j)
            if s != EMPTY_SLOT and Int(slot_id(s)) < limit:
                _ = self._place(s)
        for j in range(len(self.temp_slots)):
            self.temp_slots[j] = UInt32(self._place(old.unsafe_get(Int(self.temp_slots[j]))))

    @always_inline
    def _place(mut self, slot: UInt64) -> Int:
        """Put a node that is not in the table where `_probe` looks for it."""
        ref node = self.nodes.unsafe_get(Int(slot_id(slot)))
        var h = _probe(self.slots, self.mask, self.nodes, slot_tag(slot), node)[1]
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
        self._end_temps()

    def rollback(mut self):
        """Clear just the slots inserted since begin_temps, then reuse the ids."""
        var n = self.temp_start
        debug_assert(n >= 0 and n + len(self.temp_slots) == self.size())
        for i in range(len(self.temp_slots)):
            self.slots.unsafe_set(Int(self.temp_slots.unsafe_get(i)), EMPTY_SLOT)
        self.used -= len(self.temp_slots)
        self.nodes.shrink(n)
        self._end_temps()

    def intern(mut self, node: Node) -> UInt32:
        comptime if STATS:
            self.n_intern += 1
        var tag = node.tag()
        var found = _probe(self.slots, self.mask, self.nodes, tag, node)
        if found[0] != NONE:
            return found[0]
        var h = found[1]
        if self.frozen > 0:
            var frozen = _probe[frozen=True](self.fslots, self.fmask, self.nodes, tag, node, self.frozen)[0]
            if frozen != NONE:
                return frozen
        var id = UInt32(len(self.nodes))
        push(self.nodes, node)
        self.slots.unsafe_set(h, slot_of(tag, id))
        if self.temp_start >= 0:
            self.temp_slots.append(UInt32(h))
        self.used += 1
        if self.used * 2 > self.mask + 1:
            self._grow_if_full()
        return id

    @always_inline
    def add_app(mut self, f: UInt32, x: UInt32) -> UInt32:
        """An application for the reader, which adds most expressions without a look at the table: an
        export has each one once. If not, or if the kernel had made it, it gets a second id."""
        var fi = self.info(f)
        var info = _join(fi, self.info(x))
        if not self.shared:  # a write to an old node would copy a page that other processes share
            self.nodes.unsafe_get(Int(f)).info = fi | F_APPLIED | (fi & F_APPLIED) << 1
        push(self.nodes, Node(ExprKind.APP.bits() | info, f, x, self.reads(f) | self.reads(x)))
        return UInt32(len(self.nodes) - 1)

    @always_inline
    def add_binder(mut self, k: ExprKind, t: UInt32, body: UInt32) -> UInt32:
        """The same for a function or a function type."""
        var info = _join(self.info(t), _under_binder(self.info(body)))
        push(self.nodes, Node(k.bits() | info, t, body, self.reads(t) | _reads_under_binder(self.reads(body))))
        return UInt32(len(self.nodes) - 1)

    def in_table(mut self, e: UInt32) -> UInt32:
        """The expression equal to `e`, which the reader added, that the constructors below return. The
        base engine and the inductive types use only these, since they compare expressions by id. The
        fast engine does not need them: for it, different ids mean nothing.

        Outside a group of temporaries this puts `e` itself and its parts in the table, for good. In
        one it makes temporary copies, as the table can only lose its newest nodes, and the group's
        end does the former. So a process visits each expression twice at most."""
        var r = self._known_in_table(e)
        if r != NONE:
            return r
        debug_assert(len(self.to_enter) == 0)
        self.to_enter.append(e)
        while len(self.to_enter) > 0:
            var x = self.to_enter[len(self.to_enter) - 1]
            if self._known_in_table(x) == NONE:
                var parts = len(self.to_enter)
                match self.k(x):
                    case .APP | .LAM | .PI:
                        self._enter_first(self.gb(x))
                        self._enter_first(self.ga(x))
                    case .LET:
                        self._enter_first(self.gc(x))
                        self._enter_first(self.gb(x))
                        self._enter_first(self.ga(x))
                    case .PROJ:
                        self._enter_first(self.gc(x))
                    case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                        pass
                if len(self.to_enter) > parts:
                    continue
                self._enter(x)
            _ = self.to_enter.pop()
        r = self._known_in_table(e)
        if self.temp_start >= 0 and Int(r) >= self.temp_start and Int(e) < self.temp_start:
            self.to_keep.append(e)
        return r

    def _known_in_table(self, e: UInt32) -> UInt32:
        """`in_table` if it is known, else NONE."""
        match self.k(e):
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                return e
            case .APP | .LAM | .PI | .LET | .PROJ:
                pass
        var word = Int(e >> 6)
        if word < len(self.entered) and (self.entered.unsafe_get(word) >> UInt64(e & 63)) & 1 == 1:
            return e
        var r = self.table_ids.get(e)
        return r if r != EMPTY32 else self.temp_table_ids.get(e)

    @always_inline
    def _enter_first(mut self, part: UInt32):
        if self._known_in_table(part) == NONE:
            self.to_enter.append(part)

    def _enter(mut self, e: UInt32):
        """`in_table` for an expression whose parts are known."""
        var old = self.nodes.unsafe_get(Int(e))
        var r: UInt32
        match self.k(e):
            case .APP:
                var f = self._known_in_table(old.a)
                var x = self._known_in_table(old.b)
                r = self._put(e) if f == old.a and x == old.b else self.app(f, x)
            case .LAM | .PI:
                var t = self._known_in_table(old.a)
                var body = self._known_in_table(old.b)
                r = self._put(e) if t == old.a and body == old.b else self._binder(self.k(e), t, body)
            case .LET:
                var t = self._known_in_table(old.a)
                var v = self._known_in_table(old.b)
                r = self.let_(t, v, self._known_in_table(old.c))
            case .PROJ:
                r = self.proj(old.a, old.b, self._known_in_table(old.c))
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                return
        var lasts = self.temp_start < 0 or Int(r) < self.temp_start
        if r == e and lasts:
            var word = Int(e >> 6)
            if word >= len(self.entered):
                self.entered.resize(max(word + 1, self.size() // 64 + 1), 0)
            self.entered.unsafe_set(word, self.entered.unsafe_get(word) | (UInt64(1) << UInt64(e & 63)))
        elif lasts:
            self.table_ids.put(e, r)
        else:
            self.temp_table_ids.put(e, r)

    def _put(mut self, e: UInt32) -> UInt32:
        """`intern` for the node of `e`, which the reader added: outside a group of temporaries, `e`
        itself goes in the table."""
        var node = self.nodes.unsafe_get(Int(e))
        if self.temp_start >= 0:
            return self.intern(node)
        var tag = node.tag()
        var found = _probe(self.slots, self.mask, self.nodes, tag, node)
        if found[0] != NONE:
            return found[0]
        if self.frozen > 0:
            var frozen = _probe[frozen=True](self.fslots, self.fmask, self.nodes, tag, node, self.frozen)[0]
            if frozen != NONE:
                return frozen
        self.slots.unsafe_set(found[1], slot_of(tag, e))
        self.used += 1
        if self.used * 2 > self.mask + 1:
            self._grow_if_full()
        return e

    def _end_temps(mut self):
        """Put in the table for good what `in_table` was asked for in the group that ended."""
        self.temp_start = -1
        self.temp_slots.shrink(0)
        self.temp_table_ids.clear()
        while len(self.to_keep) > 0:
            _ = self.in_table(self.to_keep.pop())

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
        var r = self.intern(Node(ExprKind.PROJ.bits() | _join(self.info(e), 0), sname, idx, e))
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

    @always_inline
    def applied_twice(self, e: UInt32) -> Bool:
        """Whether `add_app` has added two applications of `e`. It doesn't tell with worker processes."""
        return (self.info(e) & F_APPLIED_TWICE) != 0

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

    # -- traversals --

    def _rewrite[R: Rewrite, //](mut self, rule: R, e: UInt32, off: UInt32) -> UInt32:
        """`e`, which is under `off` binders, with its leaves replaced by `rule`. `memo` holds the
        results by expression and `off`; the caller must have emptied it."""
        comptime if R.LEAF == .BVAR:
            if self.loose(e) <= off:
                return e
        else:
            if not self.has_fvar(e):
                return e
        var k = self.k(e)
        if k == R.LEAF:
            return rule.leaf(self, e, off)
        var key = _under(e, off)
        var hit = self.memo.get(key)
        if hit != EMPTY32:
            return hit
        var r: UInt32
        match k:
            case .APP:
                var f = self._rewrite(rule, self.ga(e), off)
                var x = self._rewrite(rule, self.gb(e), off)
                r = self.app(f, x)
            case .LAM | .PI:
                var t = self._rewrite(rule, self.ga(e), off)
                var body = self._rewrite(rule, self.gb(e), off + 1)
                r = self._binder(k, t, body)
            case .LET:
                var t = self._rewrite(rule, self.ga(e), off)
                var v = self._rewrite(rule, self.gb(e), off)
                var body = self._rewrite(rule, self.gc(e), off + 1)
                r = self.let_(t, v, body)
            case .PROJ:
                var inner = self._rewrite(rule, self.gc(e), off)
                r = self.proj(self.ga(e), self.gb(e), inner)
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                r = e
        self.memo.put(key, r)
        return r

    def lift(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        """Add `d` to every loose bound variable with index >= `s`."""
        if d == 0 or self.loose(e) <= s:
            return e
        # An instantiation may be using `memo`.
        swap(self.memo, self.lift_memo)
        self.memo.clear()
        var r = self._rewrite(Shift(d), e, s)
        swap(self.memo, self.lift_memo)
        return r

    def lower(mut self, e: UInt32, s: UInt32, d: UInt32) -> UInt32:
        """Subtract `d` from loose bound variables with index >= `s` (they must be >= s + d)."""
        if d == 0 or self.loose(e) <= s:
            return e
        self.memo.clear()
        return self._rewrite(Shift(0 - d), e, s)

    def has_loose_bvar(mut self, e: UInt32, i: UInt32) -> Bool:
        """Does loose bound variable `i` occur in `e`?"""
        self.memo.clear()
        return self._has_loose_bvar(e, i)

    def _has_loose_bvar(mut self, e: UInt32, i: UInt32) -> Bool:
        var bound = self.loose(e)
        if bound <= i:
            return False
        if bound - 1 == i:
            return True
        # The same subterm can occur under different numbers of binders.
        # A successful search returns immediately, so every revisit is a miss.
        var key = _under(e, i)
        if self.memo.contains(key):
            return False
        self.memo.put(key, 0)
        match self.k(e):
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

    def instantiate1(mut self, e: UInt32, v: UInt32) -> UInt32:
        """Replace loose bvar 0 by `v`; the others drop by one."""
        return self.instantiate_rev_span(e, Span(unsafe_ptr=Pointer(to=v), length=1))

    def instantiate_rev(mut self, e: UInt32, vals: List[UInt32]) -> UInt32:
        return self.instantiate_rev_span(e, Span(vals))

    @always_inline
    def instantiate_rev_span(mut self, e: UInt32, vals: Span[UInt32, _]) -> UInt32:
        """Replace loose bvar `j` by `vals[len - 1 - j]` (Lean's instantiateRev); the others drop by
        `len`."""
        if len(vals) == 0 or self.loose(e) == 0:
            return e
        self.memo.clear()
        return self._rewrite(InstantiateRev(vals), e, 0)

    def _lift_once(mut self, e: UInt32, v: UInt32, off: UInt32) -> UInt32:
        """The value `v` of the bound variable `e` under `off` binders, built once for each `off`."""
        if off == 0 or self.loose(v) == 0:
            return v
        var key = _under(e, off)
        var r = self.memo.get(key)
        if r == EMPTY32:
            r = self.lift(v, 0, off)
            self.memo.put(key, r)
        return r

    def abstract(mut self, e: UInt32, fvars: List[UInt32]) -> UInt32:
        return self.abstract(e, Span(fvars))

    def abstract(mut self, e: UInt32, fvars: Span[UInt32, _]) -> UInt32:
        """Replace free variable expressions `fvars[i]` by bvar (n - 1 - i) (Lean's abstract)."""
        if not self.has_fvar(e) or len(fvars) == 0:
            return e
        self.positions.clear()
        for i in range(len(fvars)):
            self.positions.put(UInt64(fvars[i]), UInt32(len(fvars) - 1 - i))
        self.memo.clear()
        return self._rewrite(Abstract(), e, 0)


@always_inline
def _under(e: UInt32, off: UInt32) -> UInt64:
    """The key of `e` under `off` binders in a memo. `e` is in the low half, which
    the product in `_h64` spreads over more of the slot's bits."""
    return (UInt64(off) << 32) | UInt64(e)


trait Rewrite(TrivialRegisterPassable):
    """What `ExprStore._rewrite` changes in an expression."""

    comptime LEAF: ExprKind
    """`BVAR`, for the loose ones, or `FVAR`: nothing else changes."""

    def leaf(self, mut exprs: ExprStore, e: UInt32, off: UInt32) -> UInt32:
        """What replaces the leaf `e`, which is under `off` binders."""
        ...


@fieldwise_init
struct Shift(Rewrite):
    """Add `d`, modulo 2^32, to the loose bound variables."""

    comptime LEAF = ExprKind.BVAR
    var d: UInt32

    @always_inline
    def leaf(self, mut exprs: ExprStore, e: UInt32, off: UInt32) -> UInt32:
        return exprs.bvar(exprs.ga(e) + self.d)


@fieldwise_init
struct InstantiateRev[origin: ImmOrigin](Rewrite):
    """Replace the first loose bound variables by `vals`, of which the last one is for variable 0."""

    comptime LEAF = ExprKind.BVAR
    var vals: Span[UInt32, Self.origin]

    @always_inline
    def leaf(self, mut exprs: ExprStore, e: UInt32, off: UInt32) -> UInt32:
        var n = len(self.vals)
        var i = exprs.ga(e)
        var j = Int(i - off)
        return exprs.bvar(i - UInt32(n)) if j >= n else exprs._lift_once(e, self.vals[n - 1 - j], off)


@fieldwise_init
struct Abstract(Rewrite):
    """Bind the free variables of `ExprStore.positions`."""

    comptime LEAF = ExprKind.FVAR

    @always_inline
    def leaf(self, mut exprs: ExprStore, e: UInt32, off: UInt32) -> UInt32:
        var i = exprs.positions.get(UInt64(e))
        return e if i == EMPTY32 else exprs.bvar(off + i)
