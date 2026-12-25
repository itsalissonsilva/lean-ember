"""Values of the fast engine (fast.mojo): terms evaluated in an environment, so beta reduction
extends an environment instead of copying a body.

Values and environments are interned ids into columns, so equal ids mean equal values; different
ids mean nothing. Of the export's expressions they hold binders only, never one made while
checking.

| Kind | a | b |
| --- | --- | --- |
| V_SORT | level | |
| V_NAT, V_STR | literal, in `Kernel.nats` or `strs` | |
| V_LOCAL | level: larger than that of any variable in its type | type |
| V_CONST | index in the environment | universe arguments |
| V_APP | function: a constant, variable, projection or application | argument |
| V_PROJ | index in `fields` | structure |
| V_LAM, V_PI | lambda or Pi expression | environment |
| V_LAM_TYPE | lambda expression `fun x : A => b` | environment |

V_LAM_TYPE is the type of a lambda, the Pi `(x : A) -> type of b`, whose body no expression spells.

An environment is a cell (value of bound variable 0, rest), and ends in a root: the constant whose
universe parameters are instantiated and their values, or ENV_NONE for the declaration's own.
"""

from mojolean.hashmap import U64Scratch, EMPTY32

comptime V_SORT: UInt8 = 0
comptime V_NAT: UInt8 = 1
comptime V_STR: UInt8 = 2
comptime V_LOCAL: UInt8 = 3
comptime V_CONST: UInt8 = 4
comptime V_APP: UInt8 = 5
comptime V_PROJ: UInt8 = 6
comptime V_LAM: UInt8 = 7
comptime V_PI: UInt8 = 8
comptime V_LAM_TYPE: UInt8 = 9

comptime ENV_CELL: UInt8 = 0
comptime ENV_ROOT: UInt8 = 1
comptime ENV_NONE: UInt32 = 0


@always_inline
def pair(a: UInt32, b: UInt32) -> UInt64:
    return (UInt64(a) << 32) | UInt64(b)


struct Interner(Movable):
    """Dense ids for (kind, a, b), emptied in O(1)."""

    var kind: List[UInt8]
    var a: List[UInt32]
    var b: List[UInt32]
    var slots: List[UInt64]  # generation and id; a slot of an older generation is free
    var gen: UInt64

    def __init__(out self):
        self.kind = List[UInt8]()
        self.a = List[UInt32]()
        self.b = List[UInt32]()
        self.slots = List[UInt64](length=1024, fill=0)
        self.gen = 1

    @always_inline
    def size(self) -> Int:
        return len(self.kind)

    @always_inline
    def _slot(self, kind: UInt8, a: UInt32, b: UInt32) -> Int:
        var h = (pair(a, b) ^ (UInt64(kind) << 60)) * 0x9E3779B97F4A7C15
        return Int(h ^ (h >> 32)) & (len(self.slots) - 1)

    def intern(mut self, kind: UInt8, a: UInt32, b: UInt32) -> UInt32:
        """The id of (kind, a, b): `size()` before the call if it is new."""
        var i = self._slot(kind, a, b)
        while True:
            var s = self.slots.unsafe_get(i)
            if (s >> 32) != self.gen:
                break
            var id = Int(s & 0xFFFFFFFF)
            if self.a.unsafe_get(id) == a and self.b.unsafe_get(id) == b and self.kind.unsafe_get(id) == kind:
                return UInt32(id)
            i = (i + 1) & (len(self.slots) - 1)
        var id = len(self.kind)
        self.slots.unsafe_set(i, (self.gen << 32) | UInt64(id))
        self.kind.append(kind)
        self.a.append(a)
        self.b.append(b)
        if id * 2 > len(self.slots):
            self._grow()
        return UInt32(id)

    def _grow(mut self):
        self.slots = List[UInt64](length=len(self.slots) * 2, fill=0)
        for id in range(len(self.kind)):
            var i = self._slot(self.kind[id], self.a[id], self.b[id])
            while (self.slots.unsafe_get(i) >> 32) == self.gen:
                i = (i + 1) & (len(self.slots) - 1)
            self.slots.unsafe_set(i, (self.gen << 32) | UInt64(id))

    def clear(mut self):
        self.kind.clear()
        self.a.clear()
        self.b.clear()
        self.gen += 1


struct ValueStore(Movable):
    var cells: Interner
    # one more than the largest level of a variable in the value, 0 if it has none
    var depth_of: List[UInt32]
    # memos, EMPTY32 if not computed: `whnf_core`, the same with `cheap`, `whnf` and `value_type`
    var core: List[UInt32]
    var core_cheap: List[UInt32]
    var full: List[UInt32]
    var type: List[UInt32]
    var envs: Interner
    var env_depth: List[UInt32]
    var env_root: List[UInt32]
    var fields: Interner  # projections: (0, structure name, field index)
    # memos of fast.mojo
    var evals: U64Scratch  # (expression, environment) -> value
    var level: U64Scratch  # (level, root) -> level
    var levels: U64Scratch  # (level list, root) -> level list
    var checked: U64Scratch  # (expression, environment) -> type, if it is well typed
    var equal: U64Scratch  # pair of values -> 1 if definitionally equal, 0 if not found to be
    var failure: U64Scratch  # pairs of applications whose arguments are not equal
    var stack: List[UInt32]  # arguments waiting to be applied, the first one on top
    var depth: Int  # of recursion
    var eager: Bool  # as `Kernel.eager_reduce`

    def __init__(out self):
        self.cells = Interner()
        self.depth_of = List[UInt32]()
        self.core = List[UInt32]()
        self.core_cheap = List[UInt32]()
        self.full = List[UInt32]()
        self.type = List[UInt32]()
        self.envs = Interner()
        self.env_depth = List[UInt32]()
        self.env_root = List[UInt32]()
        self.fields = Interner()
        self.evals = U64Scratch()
        self.level = U64Scratch()
        self.levels = U64Scratch()
        self.checked = U64Scratch()
        self.equal = U64Scratch()
        self.failure = U64Scratch()
        self.stack = List[UInt32]()
        self.depth = 0
        self.eager = False

    def begin(mut self):
        """Drop every value, before a declaration."""
        self.cells.clear()
        self.depth_of.clear()
        self.core.clear()
        self.core_cheap.clear()
        self.full.clear()
        self.type.clear()
        self.envs.clear()
        self.env_depth.clear()
        self.env_root.clear()
        self.fields.clear()
        self.evals.clear()
        self.level.clear()
        self.levels.clear()
        self.checked.clear()
        self.equal.clear()
        self.failure.clear()
        self.stack.clear()
        self.depth = 0
        self.eager = False
        _ = self.root(EMPTY32, 0)  # ENV_NONE

    @always_inline
    def k(self, v: UInt32) -> UInt8:
        return self.cells.kind.unsafe_get(Int(v))

    @always_inline
    def ga(self, v: UInt32) -> UInt32:
        return self.cells.a.unsafe_get(Int(v))

    @always_inline
    def gb(self, v: UInt32) -> UInt32:
        return self.cells.b.unsafe_get(Int(v))

    @always_inline
    def dep(self, v: UInt32) -> UInt32:
        return self.depth_of.unsafe_get(Int(v))

    @always_inline
    def is_pi(self, v: UInt32) -> Bool:
        return self.k(v) == V_PI or self.k(v) == V_LAM_TYPE

    def _value(mut self, kind: UInt8, a: UInt32, b: UInt32, depth: UInt32) -> UInt32:
        var v = self.cells.intern(kind, a, b)
        if Int(v) == len(self.depth_of):
            self.depth_of.append(depth)
            self.core.append(EMPTY32)
            self.core_cheap.append(EMPTY32)
            self.full.append(EMPTY32)
            self.type.append(EMPTY32)
        return v

    def sort(mut self, level: UInt32) -> UInt32:
        return self._value(V_SORT, level, 0, 0)

    def nat(mut self, i: UInt32) -> UInt32:
        return self._value(V_NAT, i, 0, 0)

    def str(mut self, i: UInt32) -> UInt32:
        return self._value(V_STR, i, 0, 0)

    def const(mut self, index: UInt32, levels: UInt32) -> UInt32:
        return self._value(V_CONST, index, levels, 0)

    def local(mut self, level: UInt32, type: UInt32) -> UInt32:
        """The variable of `level`, which must be at least `dep(type)`, and the `dep` of every
        value it must be different from."""
        return self._value(V_LOCAL, level, type, level + 1)

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        return self._value(V_APP, f, x, max(self.dep(f), self.dep(x)))

    def proj(mut self, field: UInt32, s: UInt32) -> UInt32:
        return self._value(V_PROJ, field, s, self.dep(s))

    def field(mut self, struct_name: UInt32, i: UInt32) -> UInt32:
        return self.fields.intern(0, struct_name, i)

    def closure(mut self, kind: UInt8, e: UInt32, env: UInt32) -> UInt32:
        return self._value(kind, e, env, self.env_depth[Int(env)])

    def _env(mut self, kind: UInt8, a: UInt32, b: UInt32, depth: UInt32, root: UInt32) -> UInt32:
        var env = self.envs.intern(kind, a, b)
        if Int(env) == len(self.env_depth):
            self.env_depth.append(depth)
            self.env_root.append(env if kind == ENV_ROOT else root)
        return env

    def push(mut self, env: UInt32, v: UInt32) -> UInt32:
        """`env` with `v` as bound variable 0."""
        return self._env(ENV_CELL, v, env, max(self.dep(v), self.env_depth[Int(env)]), self.env_root[Int(env)])

    def root(mut self, index: UInt32, levels: UInt32) -> UInt32:
        """The empty environment for the terms of constant `index` with universe arguments
        `levels`."""
        if levels == 0 and self.envs.size() > 0:
            return ENV_NONE
        return self._env(ENV_ROOT, index, levels, 0, 0)

    def bound(self, env: UInt32, i: UInt32) raises -> UInt32:
        """The value of bound variable `i`."""
        var at = env
        for _ in range(Int(i)):
            if self.envs.kind[Int(at)] == ENV_ROOT:
                break
            at = self.envs.b[Int(at)]
        if self.envs.kind[Int(at)] == ENV_ROOT:
            raise Error("loose bound variable")
        return self.envs.a[Int(at)]
