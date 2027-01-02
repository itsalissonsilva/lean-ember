"""Copies among the expressions of an export.

Bound variables are numbered from the inside, so a term that occurs under different binders is written
with different numbers, and is another expression each time. Two terms are *copies* if they differ
only in the numbers of their loose variables and these are in the same order. What the fast engine
finds for a term then holds for its copies, if the variables that they read have the same values, in
order.

The idea is from Diesis and lojok.
"""

from std.bit import count_trailing_zeros
from std.memory import pack_bits
from std.sys import CompilationTarget
from std.sys._assembly import inlined_assembly
from mojolean.hashmap import EMPTY32, EMPTY_SLOT, slot_id, slot_of, slot_tag
from mojolean.pages import Table, WordTable
from mojolean.store import KIND_MASK, LINE, MANY, ONE_LOOSE, ExprKind, ExprStore


@always_inline
def places(x: UInt32, among: UInt32) -> UInt32:
    """Where the bits of `x` are among those of `among`: bit `i` is set if the `i`-th one is in `x`."""
    comptime if CompilationTarget._has_feature["bmi2"]():
        return inlined_assembly["pext $2, $1, $0", UInt32, constraints="=r,r,r", has_side_effect=False](x, among)
    else:
        return places_one_by_one(x, among)


def places_one_by_one(x: UInt32, among: UInt32) -> UInt32:
    var r: UInt32 = 0
    var bit: UInt32 = 1
    var rest = among
    while rest != 0:
        if x & rest & (~rest + 1) != 0:
            r |= bit
        bit <<= 1
        rest &= rest - 1
    return r


@fieldwise_init
struct Shape(TrivialRegisterPassable):
    """What copies have in common: for each operand its first copy, and which of the variables that
    the term reads it reads (`places`)."""

    var a: UInt64
    var b: UInt64
    var c: UInt64

    @always_inline
    def same(self, other: Self) -> Bool:
        return ((self.a ^ other.a) | (self.b ^ other.b) | (self.c ^ other.c)) == 0

    @always_inline
    def tag(self) -> UInt32:
        """31 bits of its hash: not the tag of an empty slot."""
        # Each part has its own factor: the ids in two of them may grow in step
        var h = self.a * 0x9E3779B97F4A7C15 + self.b * 0xC2B2AE3D27D4EB4F + self.c * 0xBF58476D1CE4E5B9
        return (h >> 33).cast[DType.uint32]()


comptime TAGS: UInt32 = 0xAAAA
"""Where the tags are in a line of slots, as 32-bit words."""


struct Copies(Movable):
    var first: Table[UInt32, .FIRST_COPIES]
    """The first copy of each permanent expression: itself if it is the first one, has no loose
    variables, or reads one after the first 31."""
    var slots: WordTable  # of the first copies, by `Shape`: as in `_probe`, in lines
    var used: Int
    var variable: UInt32  # the first bound variable, or EMPTY32

    def __init__(out self):
        self.first = Table[UInt32, .FIRST_COPIES]()
        self.slots = WordTable(1024, EMPTY_SLOT)
        self.used = 0
        self.variable = EMPTY32

    def freeze(mut self):
        """In a forked process, which makes few permanent expressions: start a table for them, so that
        its parent does not copy the pages that it writes."""
        self.slots = WordTable(LINE, EMPTY_SLOT)
        self.used = 0

    def extend(mut self, exprs: ExprStore):
        """Find the first copies of the permanent expressions made since the last call."""
        var end = exprs.size() if exprs.temp_mark() < 0 else exprs.temp_mark()
        for i in range(len(self.first), end):
            var e = UInt32(i)
            var info = exprs.at(e).info
            if info & KIND_MASK == ExprKind.APP.bits():  # most are: as below, with fewer steps
                var reads = exprs.at(e).c.cast[DType.int32]()
                self.first.append(self._find[.APP](exprs, e) if reads > 0 else e)
            elif info < ONE_LOOSE or exprs.reads(e) & MANY != 0:
                self.first.append(e)
            else:
                self.first.append(self._first(exprs, e, ExprKind.of(info)))

    @always_inline
    def _first(mut self, exprs: ExprStore, e: UInt32, kind: ExprKind) -> UInt32:
        """The first copy of `e`, which is of this kind and has loose variables."""
        match kind:
            case .APP:
                return self._find[.APP](exprs, e)
            case .LAM:
                return self._find[.LAM](exprs, e)
            case .PI:
                return self._find[.PI](exprs, e)
            case .LET:
                return self._find[.LET](exprs, e)
            case .PROJ:
                return self._find[.PROJ](exprs, e)
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                if self.variable == EMPTY32:
                    self.variable = e
                return self.variable

    @always_inline
    def _part(self, exprs: ExprStore, x: UInt32, reads: UInt32) -> UInt64:
        """An operand of a term that reads `reads`."""
        return UInt64(self.first.unsafe_get(Int(x))) << 32 | UInt64(places(exprs.reads(x), reads))

    @always_inline
    def _body(self, exprs: ExprStore, x: UInt32, reads: UInt32) -> UInt64:
        """An operand under the binder of the term. It reads the binder's variable if its first copy
        reads one more than these."""
        return UInt64(self.first.unsafe_get(Int(x))) << 32 | UInt64(places(exprs.reads(x) >> 1, reads))

    @always_inline
    def _shape[kind: ExprKind](self, exprs: ExprStore, e: UInt32) -> Shape:
        """The `Shape` of `e`, which is of this kind. One of another kind may have the same."""
        ref node = exprs.at(e)
        var reads = exprs.reads(e)
        comptime if kind == .APP:
            return Shape(self._part(exprs, node.a, reads), self._part(exprs, node.b, reads), 0)
        elif kind == .LET:
            var body = self._body(exprs, node.c, reads)
            return Shape(self._part(exprs, node.a, reads), self._part(exprs, node.b, reads), body)
        elif kind == .PROJ:
            return Shape(UInt64(node.a) << 32 | UInt64(node.b), UInt64(self.first.unsafe_get(Int(node.c))), 1)
        else:
            return Shape(self._part(exprs, node.a, reads), self._body(exprs, node.b, reads), UInt64(kind.bits()))

    @always_inline
    def _find[kind: ExprKind](mut self, exprs: ExprStore, e: UInt32) -> UInt32:
        """The first copy of `e`, which becomes one if there is none."""
        var shape = self._shape[kind](exprs, e)
        var tag = shape.tag()
        var line_mask = Int(UInt(len(self.slots)) // LINE) - 1  # without the steps for a negative length
        var line = Int(tag) & line_mask
        while True:
            var words = self.slots.line(line * LINE)
            var same = UInt32(pack_bits[dtype=DType.uint16](words.eq(tag))) & TAGS
            while same != 0:
                var q = slot_id(self.slots.unsafe_get(line * LINE + Int(count_trailing_zeros(same)) // 2))
                if exprs.at(q).info & KIND_MASK == kind.bits() and self._shape[kind](exprs, q).same(shape):
                    return q
                same &= same - 1
            var empty = UInt32(pack_bits[dtype=DType.uint16](words.eq(EMPTY32))) & TAGS
            if empty != 0:
                self.slots.unsafe_set(line * LINE + Int(count_trailing_zeros(empty)) // 2, slot_of(tag, e))
                self.used += 1
                if self.used * 4 > len(self.slots) * 3:
                    self._grow()
                return e
            line = (line + 1) & line_mask

    @no_inline
    def _grow(mut self):
        var old = self.slots^
        self.slots = WordTable(len(old) * 2, EMPTY_SLOT)
        var mask = len(self.slots) - 1
        for j in range(len(old)):
            var s = old.unsafe_get(j)
            if s != EMPTY_SLOT:
                var i = Int(slot_tag(s)) * LINE & mask
                while self.slots.unsafe_get(i) != EMPTY_SLOT:
                    i = (i + 1) & mask
                self.slots.unsafe_set(i, s)
