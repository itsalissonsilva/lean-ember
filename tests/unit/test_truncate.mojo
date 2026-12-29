"""Randomized test of ExprStore.rollback.

Each round interns random nodes, rolls back, then checks every old and new id.
Some rounds force a resize while temporary nodes are present. The permanent
nodes must still be reachable after clearing the rebuilt temporary slot log.
The small key space makes probe chains collide.
"""

from mojolean.store import ExprStore, Node
from std.random import random_ui64, seed


def key(n: Node) -> UInt64:
    return (UInt64(n.info) << 48) | (UInt64(n.a) << 32) | (UInt64(n.b) << 16) | UInt64(n.c)


def node_of(key: UInt64) -> Node:
    return Node(UInt32(key >> 48), UInt32((key >> 32) & 0xFFFF), UInt32((key >> 16) & 0xFFFF), UInt32(key & 0xFFFF))


def rand_node() -> Node:
    return Node(
        UInt32(random_ui64(0, 10)),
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
                kept[key(t)] = s.intern(t)
        var mark = s.size()
        s.begin_temps()
        var slots_before = s.mask + 1
        var added = Dict[UInt64, UInt32]()
        var n = Int(random_ui64(20000, 40000)) if r % 8 == 1 else Int(random_ui64(0, 500))
        for _ in range(n):
            var t = rand_node()
            var kk = key(t)
            var id = s.intern(t)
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
        s.rollback()
        if s.size() != mark:
            raise Error("truncate left " + String(s.size()) + " nodes, mark " + String(mark))
        for item in kept.items():
            var kk = item.key
            var id = s.intern(node_of(kk))
            if id != item.value or s.size() != mark:
                raise Error("a node below the mark was lost")
        for item in added.items():
            s.begin_temps()
            var kk = item.key
            var id = s.intern(node_of(kk))
            if Int(id) != mark or s.size() != mark + 1:
                raise Error("a dropped node was still in the table")
            s.rollback()
        s.begin_temps()
        s.rollback()  # nothing to drop
        if r % 8 == 5:  # sometimes keep what was added, so the kept set grows
            for item in added.items():
                var kk = item.key
                kept[kk] = s.intern(node_of(kk))
    if grown < 10:
        raise Error("only " + String(grown) + " rounds grew the table")
    print("ok truncate:", grown, "rounds grew the table")
