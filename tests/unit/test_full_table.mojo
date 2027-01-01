"""Randomized test of the expression table when nearly full, against a dictionary.

Build it with `-D LARGE_TABLE=65536`, so that the table grows at 15/16 and most lines are full.
Rounds of new nodes are kept, committed or rolled back, before and after `freeze`. A forked
process looks for its nodes while its parent adds others. Expressions added without the table, as the
reader does, are then looked up with `in_table`.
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


def add(mut s: ExprStore, kind: UInt64, x: UInt32, y: UInt32, z: UInt32) -> UInt32:
    """A new expression as the reader makes it."""
    if kind == 0:
        return s.add_app(x, y)
    if kind <= 2:
        return s.add_binder(ExprKind.LAM if kind == 1 else ExprKind.PI, x, y)
    return s.let_(x, z, y) if kind == 3 else s.proj(0, 0, x)


def again(mut s: ExprStore, e: UInt32) -> UInt32:
    """What the constructors return for the parts of `e`."""
    var n = s.at(e)
    match s.k(e):
        case .APP:
            return s.app(n.a, n.b)
        case .LAM:
            return s.lam(n.a, n.b)
        case .PI:
            return s.pi(n.a, n.b)
        case .LET:
            return s.let_(n.a, n.b, n.c)
        case .PROJ:
            return s.proj(n.a, n.b, n.c)
        case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
            return e


def check_reader() raises:
    """`in_table` gives one id to equal expressions that were added without the table: that of the
    constructors. The next groups of temporaries make no more copies."""
    var s = ExprStore()
    var made: List[UInt32] = [s.const(0, 0, False), s.const(1, 0, False), s.bvar(0)]
    var shape: List[UInt64] = [0, 1, 2]  # equal for equal expressions
    var shapes = Dict[UInt64, UInt64]()
    var parts: List[SIMD[DType.uint64, 4]] = [0, 0, 0]  # the kind, and the places in `made`
    var latest: Dict[UInt64, Int] = {0: 0, 1: 1, 2: 2}  # the place of the last one of a shape
    var found = Dict[UInt64, UInt32]()
    for r in range(60):
        if r == 30:
            s.freeze()
        for _ in range(400):
            var few = UInt64(min(60, len(made) - 1))
            var p = SIMD[DType.uint64, 4](
                random_ui64(0, 4), random_ui64(0, few), random_ui64(0, few), random_ui64(0, 2)
            )
            if len(made) > 100 and random_ui64(0, 1) == 0:  # a copy of another one, made of copies
                p = parts[Int(random_ui64(3, UInt64(len(made) - 1)))]
                for n in range(1, 4):
                    p[n] = UInt64(latest[shape[Int(p[n])]])
            elif random_ui64(0, 1) == 0:
                p[1] = UInt64(len(made) - 1)
            var kind, i, j, l = p[0], Int(p[1]), Int(p[2]), Int(p[3])
            made.append(add(s, kind, made[i], made[j], made[l]))
            parts.append(p)
            var k = (kind + 1) << 60 | shape[i] << 30
            if kind <= 3:
                k |= shape[j] << 4
            if kind == 3:
                k |= shape[l]
            if k not in shapes:
                shapes[k] = UInt64(len(shape))
            shape.append(shapes[k])
            latest[shapes[k]] = len(shape) - 1
        var asked = List[Int](length=300, fill_with=lambda _i {imm}: Int(random_ui64(0, UInt64(len(made) - 1))))
        for group in range(3):  # the last one is outside a group of temporaries
            if group < 2:
                s.begin_temps()
            var mark = s.size()
            var now = Dict[UInt64, UInt32]()
            for i in asked:
                var id = s.in_table(made[i])
                if s.in_table(id) != id or again(s, id) != id:
                    raise Error("an expression in the table has another id there")
                if now.get(shape[i], id) != id:
                    raise Error("equal expressions got two ids")
                now[shape[i]] = id
                if group == 0:
                    _ = s.app(id, UInt32(r % 3))  # a temporary of the kernel, in between
                else:
                    if found.get(shape[i], id) != id:
                        raise Error("the id of an expression changed")
                    found[shape[i]] = id
            if group > 0 and s.size() != mark:
                raise Error("a second group copied the expressions again")
            if group == 0 and r % 2 == 0:
                s.commit_temps()
            elif group < 2:
                s.rollback()
        if s.used != used(s.slots):
            raise Error("the count of the table's nodes is wrong")


def main() raises:
    comptime assert LARGE_TABLE == 65536, "build with -D LARGE_TABLE=65536"
    comptime if WORKERS_SUPPORTED:
        check_shared()
    seed(11)
    check_reader()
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
            fullest = max(fullest, s.used * 1000 // (s.mask + 1))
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
