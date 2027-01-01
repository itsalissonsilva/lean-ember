"""Randomized test of the fast engine's environments against lists of values."""

from mojolean.environments import (
    NEAR, NO_VALUE, OWN_ROOT, SETS, SPACE, UNREAD, Environments, Values, hash_by_products, only, pack, spread, take_one_by_one,
)
from mojolean.hashmap import EMPTY32
from mojolean.store import MANY
from mojolean.values import ValueStore
from std.bit import pop_count
from std.random import random_ui64, seed
from std.testing import assert_equal, assert_false, assert_true


def random_set(most: Int) -> UInt32:
    """A set of the first 31 variables, with about `most` of them."""
    var mask: UInt32 = 0
    for _ in range(most):
        mask |= UInt32(1) << UInt32(random_ui64(0, 30))
    return mask


def packed(values: List[UInt32], mask: UInt32) -> List[UInt32]:
    """The values of the variables in `mask`, in order."""
    var out = List[UInt32]()
    for i in range(31):
        if (mask >> UInt32(i)) & 1 == 1:
            out.append(values[i])
    return out^


def check_block(block: Values, expected: List[UInt32], start: Int, rest: UInt32) raises:
    for i in range(NEAR):
        assert_equal(block[i], expected[start + i] if start + i < len(expected) else rest)


def check_blocks() raises:
    var values: List[UInt32] = [10, 11, 12, 13, 14, 15, 16, 17]
    var block = Values(10, 11, 12, 13, 14, 15, 16, 17)
    for _ in range(100):
        var lanes = SIMD[DType.int32, NEAR](0)
        for i in range(NEAR):
            lanes[i] = Int32(random_ui64(0, NEAR - 1))
        var taken = take_one_by_one(block, lanes)
        for i in range(NEAR):
            assert_equal(taken[i], values[Int(lanes[i])])
    for mask in range(SETS):
        var some = List[UInt32]()
        for i in range(NEAR):
            var read = (mask >> i) & 1 == 1
            assert_equal(only(block, UInt32(mask))[i], values[i] if read else UNREAD)
            if read:
                some.append(values[i])
        check_block(pack(block, UInt32(mask)), some, 0, NO_VALUE)
        var back = spread(pack(block, UInt32(mask)), UInt32(mask))
        for i in range(NEAR):
            assert_equal(back[i], only(block, UInt32(mask))[i])


def check_stacks() raises:
    var e = Environments()
    var values = List[UInt32]()  # the newest one first
    for i in range(200):
        values.append(UInt32(1000 - i))
    for context in [False, True]:
        for v in reversed(values):
            if context:
                e.bind(v)
            else:
                e.push(v)
    for _ in range(2000):
        for at in [e.top, e.context]:
            var i = Int(random_ui64(0, 199))
            assert_equal(e.value(at + i), values[i])
            var mask = random_set(NEAR)
            check_block(e.read_far(at, mask), packed(values, mask), 0, NO_VALUE)
    var context = e.context
    var top = e.top
    for n in [0, 1, 7, 8, 9, 150]:
        e.copy(context, n)
        for i in range(n):
            assert_equal(e.value(e.top + i), values[i])
        e.top = top
    e.unbind()
    assert_equal(e.value(e.context), values[1])
    assert_true(e.has_room(1000))
    assert_false(e.has_room(SPACE))


def check_moved() raises:
    """Values of some variables given to as many others."""
    var e = Environments()
    for i in range(40):
        e.push(UInt32(100 + i))
    for _ in range(5000):
        var mask = random_set(NEAR)
        var there = random_set(NEAR)
        while pop_count(there) > pop_count(mask):
            there &= there - 1
        while pop_count(mask) > pop_count(there):
            mask &= mask - 1
        var n = e.put_moved(e.top, mask, there)
        assert_equal(n * NEAR >= 32 - Int(count_zeros(there)), True)
        var to = e.scratch(n)
        var left = mask
        for i in range(n * NEAR):
            var expected = UNREAD
            if (there >> UInt32(i)) & 1 == 1:
                expected = e.value(e.top + 31 - Int(count_zeros(left & (~left + 1))))
                left &= left - 1
            assert_equal(to.unsafe_offset(i)[], expected)


def check_closures() raises:
    """One id for equal environments, also as the table grows, and other ids for others."""
    var e = Environments()
    var ids = Dict[String, UInt32]()
    var all = List[List[UInt32]]()
    var roots = List[UInt32]()
    for _ in range(40_000):
        var values = List[UInt32]()
        for _ in range(48):
            values.append(UInt32(random_ui64(1, 2)))
        for v in reversed(values):
            e.push(v)
        # some with few variables, so that equal ones are found
        var mask = random_set(Int(random_ui64(1, 12)))
        var loose = 32 - Int(count_zeros(mask))
        if random_ui64(0, 3) == 0:
            mask |= MANY
            loose = Int(random_ui64(32, 48))
        var root = UInt32(random_ui64(0, 1))
        var expected = List[UInt32]()
        var found: UInt32
        if random_ui64(0, 1) == 0 and mask & MANY == 0:
            found = e.find(e.put_packed(e.top, mask), root)
            expected = packed(values, mask)
            while len(expected) % NEAR != 0:
                expected.append(NO_VALUE)
        else:
            found = e.find(e.put_only(e.top, mask, loose), root)
            for i in range((loose + NEAR - 1) // NEAR * NEAR):
                var read = i < loose and (i >= 31 or (mask >> UInt32(i)) & 1 == 1)
                expected.append(values[i] if read else UNREAD)
        e.top += len(values)
        var key = String(root)
        for v in expected:
            key.write(" ", v)
        if key not in ids:
            assert_equal(Int(found), len(all))
            ids[key] = found
            all.append(expected^)
            roots.append(root)
        else:
            assert_equal(found, ids[key])
    for i in range(len(all)):
        ref row = e.rows[i]
        assert_equal(row.root, roots[i])
        var top = e.top
        e.enter(UInt32(i))
        assert_equal(top - e.top, len(all[i]))
        for j in range(len(all[i])):
            assert_equal(e.value(e.top + j), all[i][j])
        e.top = top
    print("ok environments:", len(all))


def count_zeros(mask: UInt32) -> UInt32:
    """Above the last bit of `mask`."""
    var n: UInt32 = 0
    while n < 32 and (mask >> (31 - n)) & 1 == 0:
        n += 1
    return n


def check_roots() raises:
    var v = ValueStore()
    for _ in range(3):
        v.clear()
        var roots = List[UInt32]()
        for r in [(3, 1), (3, 2), (4, 1)]:
            assert_equal(v.root(UInt32(r[0]), UInt32(r[1])), EMPTY32)
            roots.append(v.new_root(UInt32(r[0]), UInt32(r[1]), False))
        assert_equal(v.new_root(5, 1, True), OWN_ROOT)
        assert_equal(v.root(5, 1), OWN_ROOT)
        assert_equal(v.root(3, 1), roots[0])
        assert_equal(v.root_params(roots[1]), 3)
        assert_equal(v.root_levels(roots[1]), 2)


def check_hash() raises:
    """Each value, and `x`, changes the hash used without AES."""
    var block = Values(1, 2, 3, 4, 5, 6, 7, 8)
    var h = hash_by_products(block, 9)
    assert_true(h != hash_by_products(block, 10))
    for i in range(NEAR):
        var other = block
        other[i] = 0
        assert_true(h != hash_by_products(other, 9))


def main() raises:
    seed(5)
    check_blocks()
    check_stacks()
    check_moved()
    check_closures()
    check_roots()
    check_hash()
