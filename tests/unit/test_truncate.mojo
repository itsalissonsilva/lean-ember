"""Randomized test of ExprStore.truncate, the per-declaration rollback.

Each round marks the store size, interns random nodes (some already present, many new),
truncates back to the mark, and checks that the store holds exactly the nodes below the
mark: each of them still interns to its id, and every dropped node is new again. Undoing
insertions newest first needs no backward shift in `_unslot` unless the table was rebuilt
in between, so every few rounds a fresh store grows its table inside the round (the table
starts at 2^16 slots and grows past 2^15 nodes). The key space is small so that probe
chains collide.
Run: mojo run -I src tests/unit/test_truncate.mojo
"""

from mojolean.store import ExprStore
from std.random import random_ui64, seed


def key(k: UInt8, a: UInt32, b: UInt32, c: UInt32) -> UInt64:
    return (UInt64(k) << 48) | (UInt64(a) << 32) | (UInt64(b) << 16) | UInt64(c)


def rand_node() -> Tuple[UInt8, UInt32, UInt32, UInt32]:
    return (
        UInt8(random_ui64(0, 10)),
        UInt32(random_ui64(0, 200)),
        UInt32(random_ui64(0, 200)),
        UInt32(random_ui64(0, 3)),
    )


def main() raises:
    seed(7)
    var s = ExprStore()
    var kept = Dict[UInt64, UInt32]()
    var grown = 0
    for r in range(120):
        if r % 8 == 0:  # a fresh store, so that a later round grows the table
            s = ExprStore()
            kept = Dict[UInt64, UInt32]()
            for _ in range(Int(random_ui64(0, 30000))):
                var t = rand_node()
                kept[key(t[0], t[1], t[2], t[3])] = s.intern(t[0], t[1], t[2], t[3], 0, 0)
        var mark = s.size()
        var slots_before = s.mask + 1
        var added = Dict[UInt64, UInt32]()
        var n = Int(random_ui64(20000, 40000)) if r % 8 == 1 else Int(random_ui64(0, 500))
        for _ in range(n):
            var t = rand_node()
            var kk = key(t[0], t[1], t[2], t[3])
            var id = s.intern(t[0], t[1], t[2], t[3], 0, 0)
            if kk in kept:
                if id != kept[kk]:
                    raise Error("existing node got a new id")
            elif kk in added:
                if id != added[kk]:
                    raise Error("node added this round got a second id")
            else:
                if Int(id) != s.size() - 1 or Int(id) < mark:
                    raise Error("new node did not get the next id")
                added[kk] = id
        if s.mask + 1 != slots_before:
            grown += 1
        s.truncate(mark)
        if s.size() != mark:
            raise Error("truncate left " + String(s.size()) + " nodes, mark " + String(mark))
        for item in kept.items():
            var kk = item.key
            var id = s.intern(
                UInt8(kk >> 48), UInt32((kk >> 32) & 0xFFFF), UInt32((kk >> 16) & 0xFFFF), UInt32(kk & 0xFFFF), 0, 0
            )
            if id != item.value or s.size() != mark:
                raise Error("a node below the mark was lost")
        for item in added.items():
            var kk = item.key
            var id = s.intern(
                UInt8(kk >> 48), UInt32((kk >> 32) & 0xFFFF), UInt32((kk >> 16) & 0xFFFF), UInt32(kk & 0xFFFF), 0, 0
            )
            if Int(id) != mark:
                raise Error("a dropped node was still in the table")
            s.truncate(mark)
        s.truncate(mark)  # nothing to drop
        if r % 8 == 5:  # sometimes keep what was added, so the kept set grows
            for item in added.items():
                var kk = item.key
                kept[kk] = s.intern(
                    UInt8(kk >> 48), UInt32((kk >> 32) & 0xFFFF), UInt32((kk >> 16) & 0xFFFF), UInt32(kk & 0xFFFF), 0, 0
                )
    if grown < 10:
        raise Error("only " + String(grown) + " rounds grew the table")
    print("ok truncate:", grown, "rounds grew the table")
