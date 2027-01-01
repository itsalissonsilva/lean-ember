"""Randomized test of the expression table when nearly full, against a dictionary.

Build it with `-D LARGE_TABLE=65536`, so that the table grows at 15/16 and most lines are full.
Rounds of new nodes are kept, committed or rolled back, before and after `freeze`. A forked
process looks for its nodes while its parent adds others.
"""

from mojolean.pages import WordTable
from mojolean.procs import WORKERS_SUPPORTED, SharedRegion, exit_now, exited_normally, fork_worker, reap, sleep_us
from mojolean.hashmap import EMPTY_SLOT
from mojolean.store import LARGE_TABLE, ExprKind, ExprStore, Node
from std.random import random_ui64, seed


def key(n: Node) -> UInt64:
    return (UInt64(n.info) << 56) | (UInt64(n.a) << 36) | (UInt64(n.b) << 16) | UInt64(n.c)


def rand_node() -> Node:
    """A node with operands, half of the time among few, so that many share their newest one."""
    var most = UInt64(200) if random_ui64(0, 1) == 0 else UInt64(100000)
    var kind = UInt32(random_ui64(0, 10))
    if kind in (ExprKind.APP.bits(), ExprKind.LAM.bits(), ExprKind.PI.bits(), ExprKind.LET.bits(), ExprKind.PROJ.bits()):
        return Node(kind, UInt32(random_ui64(0, most)), UInt32(random_ui64(0, most)), UInt32(random_ui64(0, 3)))
    return Node(kind, UInt32(random_ui64(0, 20000)), 0, 0)


def check_expect(count: Int) raises:
    """A table made for `count` nodes keeps those it had, and is as large as one that grew."""
    var s = ExprStore()
    for i in range(30000):
        _ = s.intern(Node(0, UInt32(i), 0, 0))
    s.expect(count)
    var mask = s.mask
    for i in range(count):
        if Int(s.intern(Node(0, UInt32(i), 0, 0))) != i:
            raise Error("expect lost a node")
    if s.mask != mask:
        raise Error("the table grew before it had the expected nodes")
    var grown = ExprStore()
    for i in range(count):
        _ = grown.intern(Node(0, UInt32(i), 0, 0))
    if grown.mask != mask:
        raise Error("the table is not as large as one that grew")


def used(table: WordTable) -> Int:
    var count = 0
    for i in range(len(table)):
        count += Int(table.unsafe_get(i) != EMPTY_SLOT)
    return count


def looks_right(mut s: ExprStore, old: Int, count: Int) -> Bool:
    """Whether a forked process finds the nodes of its parent, and not those added since."""
    for i in range(count):
        if Int(s.intern(Node(0, UInt32(i), 0, 0))) != i:
            return False
    return s.size() == max(old, count)


def check_shared() raises:
    """A forked process keeps its ids while its parent fills the table that they share."""
    comptime OLD = 20000
    comptime ALL = 60000  # the table is then nearly full
    var s = ExprStore()
    s.share()
    for i in range(OLD):
        _ = s.intern(Node(0, UInt32(i), 0, 0))
    var mask = s.mask
    var sh = SharedRegion(1, 0)
    var pid = fork_worker()
    if pid == 0:
        s.freeze()
        var ok = True
        while ok and sh.word(0)[].load() == 0:
            ok = looks_right(s, OLD, OLD)
            sleep_us(100)
        # the first of the parent's new nodes, at the limit, and one with another id there
        ok = ok and Int(s.intern(Node(0, OLD, 0, 0))) == OLD
        ok = ok and Int(s.intern(Node(0, ALL - 1, 0, 0))) == OLD + 1
        ok = ok and used(s.fslots) >= ALL  # shared, not copied
        exit_now(0 if ok and looks_right(s, OLD + 2, OLD) else 1)
    if pid < 0:
        raise Error("could not start a process")
    for r in range(3):
        if r < 2:
            s.begin_temps()
        for i in range(OLD, ALL):
            if Int(s.intern(Node(0, UInt32(i), 0, 0))) != i:
                raise Error("a new node did not get the next id")
        if r < 2:
            s.rollback()
    if s.mask != mask:
        raise Error("the table was replaced, so the processes did not share it")
    for i in range(ALL, ALL + 10000):
        _ = s.intern(Node(0, UInt32(i), 0, 0))
    if s.mask == mask:
        raise Error("the table was not replaced")
    sh.word(0)[].store(1)
    var status = Int32(0)
    if reap(pid, status, True) != pid or not exited_normally(status):
        raise Error("a forked process does not share the table, or saw the nodes that its parent added")
    _ = sh^  # pointers to its words do not keep it alive


def main() raises:
    comptime assert LARGE_TABLE == 65536, "build with -D LARGE_TABLE=65536"
    for count in [40000, 70000, 300000]:
        check_expect(count)
    comptime if WORKERS_SUPPORTED:
        check_shared()
    seed(11)
    var s = ExprStore()
    var kept = Dict[UInt64, UInt32]()
    var nodes = List[Node]()
    var fullest = 0  # in thousandths
    for r in range(60):
        if r == 25:
            s.freeze()
        if r % 3 != 0:
            s.begin_temps()
        var mark = s.size()
        var added = Dict[UInt64, UInt32]()
        var new = List[Node]()
        for _ in range(Int(random_ui64(0, 9000))):
            var n = rand_node()
            var k = key(n)
            var id = s.intern(n)
            if k in kept or k in added:
                if id != (kept[k] if k in kept else added[k]):
                    raise Error("a node got a second id")
            else:
                if Int(id) != s.size() - 1:
                    raise Error("a new node did not get the next id")
                added[k] = id
                new.append(n)
            fullest = max(fullest, (s.size() - s.frozen) * 1000 // (s.mask + 1))
        if r % 3 == 1:
            s.rollback()
            if s.size() != mark:
                raise Error("rollback left nodes")
        else:
            if r % 3 == 2:
                s.commit_temps()
            for n in new:
                kept[key(n)] = added[key(n)]
                nodes.append(n)
        for n in nodes:
            if s.intern(n) != kept[key(n)]:
                raise Error("a kept node was lost")
        if s.size() != len(nodes):
            raise Error("a kept node was added again")
    if fullest < 900:
        raise Error("the table was never nearly full")
    print("ok full table:", s.size(), "nodes, at most", fullest, "thousandths full")
