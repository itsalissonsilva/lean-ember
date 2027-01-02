"""Randomized test of copies among expressions: two have the same first copy only if writing them with
their loose variables numbered in order gives the same text."""

from mojolean.copies import Copies, places, places_one_by_one
from mojolean.store import MANY, ExprStore
from std.bit import pop_count
from std.random import random_ui64, seed
from std.testing import assert_equal


def loose_variables(s: ExprStore, e: UInt32, under: UInt32, mut found: List[UInt32]):
    """The loose variables of `e` under `under` binders, added to `found` in order."""
    var k = s.k(e)
    if k == .BVAR:
        if s.ga(e) < under:
            return
        var v = s.ga(e) - under
        var i = 0
        while i < len(found) and found[i] < v:
            i += 1
        if i == len(found) or found[i] != v:
            found.insert(i, v)
    elif k == .APP:
        loose_variables(s, s.ga(e), under, found)
        loose_variables(s, s.gb(e), under, found)
    elif k == .LAM or k == .PI:
        loose_variables(s, s.ga(e), under, found)
        loose_variables(s, s.gb(e), under + 1, found)
    elif k == .LET:
        loose_variables(s, s.ga(e), under, found)
        loose_variables(s, s.gb(e), under, found)
        loose_variables(s, s.gc(e), under + 1, found)
    elif k == .PROJ:
        loose_variables(s, s.gc(e), under, found)


def write(s: ExprStore, e: UInt32, under: UInt32, loose: List[UInt32], mut out: String):
    var k = s.k(e)
    out.write("(", k.bits(), " ")
    if k == .BVAR:
        if s.ga(e) < under:
            out.write("bound ", s.ga(e))
        else:
            for i in range(len(loose)):
                if loose[i] == s.ga(e) - under:
                    out.write("loose ", i)
    elif k == .APP:
        write(s, s.ga(e), under, loose, out)
        write(s, s.gb(e), under, loose, out)
    elif k == .LAM or k == .PI:
        write(s, s.ga(e), under, loose, out)
        write(s, s.gb(e), under + 1, loose, out)
    elif k == .LET:
        write(s, s.ga(e), under, loose, out)
        write(s, s.gb(e), under, loose, out)
        write(s, s.gc(e), under + 1, loose, out)
    elif k == .PROJ:
        out.write(s.ga(e), ".", s.gb(e))
        write(s, s.gc(e), under, loose, out)
    else:
        out.write(s.ga(e))
    out.write(")")


def random_term(mut s: ExprStore, size: Int) -> UInt32:
    """A term with up to `size` operators. Few constants and variables, so that there are copies."""
    if size == 0:
        var r = random_ui64(0, 20)
        if r < 5:
            return s.const(UInt32(r), 0, False)
        return s.bvar(UInt32(random_ui64(0, 3) if r < 20 else random_ui64(28, 34)))
    var left = Int(random_ui64(0, UInt64(size - 1)))
    var a = random_term(s, left)
    var kind = random_ui64(0, 9)
    if kind == 0:
        return s.proj(UInt32(random_ui64(0, 1)), UInt32(random_ui64(0, 1)), a)
    var b = random_term(s, size - 1 - left)
    if kind == 1:
        return s.let_(a, b, random_term(s, left))
    if kind < 4:
        return s.lam(a, b)
    if kind < 6:
        return s.pi(a, b)
    return s.app(a, b)


def main() raises:
    seed(5)
    for _ in range(10_000):
        var among = random_ui64(0, (1 << 32) - 1).cast[DType.uint32]()
        var x = random_ui64(0, (1 << 32) - 1).cast[DType.uint32]() & among
        var r = places(x, among)
        assert_equal(r, places_one_by_one(x, among))
        assert_equal(pop_count(r), pop_count(x))
    var s = ExprStore()
    var copies = Copies()
    while s.size() < 60_000:
        for _ in range(500):
            _ = random_term(s, Int(random_ui64(0, 5)))
        copies.extend(s)
        # temporary expressions have none, and others take their ids
        s.begin_temps()
        _ = random_term(s, 5)
        copies.extend(s)
        if random_ui64(0, 1) == 0:
            s.commit_temps()
        else:
            s.rollback()
        assert_equal(len(copies.first) <= s.size(), True)
    copies.extend(s)
    assert_equal(len(copies.first), s.size())
    var first = Dict[String, UInt32]()
    var shared = 0
    for i in range(s.size()):
        var e = UInt32(i)
        if not s.has_loose(e) or s.reads(e) & MANY != 0:
            assert_equal(copies.first.unsafe_get(i), e)
            continue
        var loose = List[UInt32]()
        loose_variables(s, e, 0, loose)
        var text = String()
        write(s, e, 0, loose, text)
        if text not in first:
            first[text] = e
        assert_equal(copies.first.unsafe_get(i), first[text])
        shared += Int(first[text] != e)
    print("ok copies:", s.size(), "expressions,", shared, "of them later copies")
