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
| V_PROJ | number of its field (`field`) | structure |
| V_LAM, V_PI | lambda or Pi expression | environment |
| V_LAM_TYPE | lambda expression `fun x : A => b` | environment |

V_LAM_TYPE is the type of a lambda, the Pi `(x : A) -> type of b`, whose body no expression spells.

An environment is a cell (value of bound variable 0, rest), and ends in a root: the constant whose
universe parameters are instantiated and their values, or ENV_NONE for the declaration's own.
"""

from std.sys import get_defined_int
from mojolean.hashmap import U32Scratch, U64Scratch, EMPTY32

comptime V_SORT: UInt32 = 0
comptime V_NAT: UInt32 = 1
comptime V_STR: UInt32 = 2
comptime V_LOCAL: UInt32 = 3
comptime V_CONST: UInt32 = 4
comptime V_APP: UInt32 = 5
comptime V_PROJ: UInt32 = 6
comptime V_LAM: UInt32 = 7
comptime V_PI: UInt32 = 8
comptime V_LAM_TYPE: UInt32 = 9

# A session, the declarations between two `clear`s, ends when it has this many values.
comptime MAX_VALUES = get_defined_int["MAX_VALUES", 1 << 21]()

comptime EVAL_BITS = get_defined_int["EVAL_BITS", 20]()
comptime EVAL_SLOTS = 1 << EVAL_BITS

comptime EMPTY_SLOT: UInt64 = 0xFFFFFFFFFFFFFFFF

comptime ENV_CELL: UInt32 = 0
comptime ENV_ROOT: UInt32 = 1
comptime ENV_NONE: UInt32 = 0


@always_inline
def pair(a: UInt32, b: UInt32) -> UInt64:
    return (UInt64(a) << 32) | UInt64(b)


trait Interned(TrivialRegisterPassable):
    def same(self, other: Self) -> Bool:
        """Whether both have the same `kind`, `a` and `b`, which decide the rest."""
        ...

    def tag(self) -> UInt32:
        """A hash of those fields."""
        ...


@fieldwise_init
struct Value(Interned):
    var kind: UInt32
    var a: UInt32
    var b: UInt32
    var depth: UInt32  # more than the level of any variable in it; 0 only if it has none
    # memos, EMPTY32 if not computed: `whnf_core`, the same with `cheap`, `whnf` and `value_type`
    var core: UInt32
    var core_cheap: UInt32
    var full: UInt32
    var type: UInt32

    @always_inline
    def same(self, other: Self) -> Bool:
        return self.a == other.a and self.b == other.b and self.kind == other.kind

    @always_inline
    def tag(self) -> UInt32:
        return _tag(self.kind, self.a, self.b)


@fieldwise_init
struct Env(Interned):
    var kind: UInt32
    var a: UInt32
    var b: UInt32
    var depth: UInt32  # of its values
    var root: UInt32

    @always_inline
    def same(self, other: Self) -> Bool:
        return self.a == other.a and self.b == other.b and self.kind == other.kind

    @always_inline
    def tag(self) -> UInt32:
        return _tag(self.kind, self.a, self.b)


@always_inline
def _tag(kind: UInt32, a: UInt32, b: UInt32) -> UInt32:
    var h = (pair(a, b) ^ (UInt64(kind) << 60)) * 0x9E3779B97F4A7C15
    return (h ^ (h >> 32)).cast[DType.uint32]()


struct Interner[T: Interned](Movable):
    """Dense ids for records."""

    var rows: List[Self.T]
    var slots: List[UInt64]  # the tag and id of a record, or EMPTY_SLOT

    def __init__(out self):
        self.rows = List[Self.T]()
        self.slots = List[UInt64](length=1024, fill=EMPTY_SLOT)

    @always_inline
    def size(self) -> Int:
        return len(self.rows)

    @always_inline
    def at(ref self, id: UInt32) -> ref[origin_of(self.rows.unsafe_get(0))] Self.T:
        return self.rows.unsafe_get(Int(id))

    @always_inline
    def intern(mut self, row: Self.T) -> UInt32:
        var tag = row.tag()
        var mask = len(self.slots) - 1
        var i = Int(tag) & mask
        while True:
            var s = self.slots.unsafe_get(i)
            if s == EMPTY_SLOT:
                break
            if (s >> 32).cast[DType.uint32]() == tag:
                var id = s.cast[DType.uint32]()
                if self.at(id).same(row):
                    return id
            i = (i + 1) & mask
        return self._add(row, tag, i)

    @no_inline
    def _add(mut self, row: Self.T, tag: UInt32, slot: Int) -> UInt32:
        var id = UInt32(len(self.rows))
        self.slots.unsafe_set(slot, pair(tag, id))
        self.rows.append(row)
        if len(self.rows) * 2 > len(self.slots):
            var old = self.slots^
            self.slots = List[UInt64](length=len(old) * 2, fill=EMPTY_SLOT)
            var mask = len(self.slots) - 1
            for j in range(len(old)):
                if old[j] != EMPTY_SLOT:
                    var i = Int(old[j] >> 32) & mask
                    while self.slots.unsafe_get(i) != EMPTY_SLOT:
                        i = (i + 1) & mask
                    self.slots.unsafe_set(i, old[j])
        return id

    def clear(mut self):
        self.rows.clear()
        for i in range(len(self.slots)):
            self.slots.unsafe_set(i, EMPTY_SLOT)


struct ValueStore(Movable):
    var cells: Interner[Value]
    var envs: Interner[Env]
    var fields: List[UInt64]  # projections: structure name and field index
    var field_of: U64Scratch  # their numbers
    # memos of fast.mojo
    # (expression, environment) and value, in the slot of their hash. It may forget: evaluating
    # again gives the same value.
    var eval_keys: List[UInt64]
    var eval_vals: List[UInt32]
    var level: U64Scratch  # (level, root) -> level
    var levels: U64Scratch  # (level list, root) -> level list
    var checked: U64Scratch  # (expression, environment) -> type, if well typed in this declaration
    var checked_closed: U32Scratch  # the same for terms well typed in every declaration
    var equal: U64Scratch  # pair of values -> 1 if definitionally equal, 0 if not found to be
    var reads: U32Scratch  # expression -> the complement of its `reads_mask` (fast.mojo), never EMPTY32
    var failure: U64Scratch  # pairs of applications -> what comparing their arguments said, unless equal
    var wasted: Int  # steps of this declaration in comparisons of arguments without an answer
    var stack: List[UInt32]  # arguments waiting to be applied, the first one on top
    var pending: List[UInt32]  # arguments waiting to be checked, the first one on top
    var depth: Int  # of recursion
    var counted: Int  # values and environments already counted as steps
    # the last declaration: what decides which terms are well typed, and the constants it could see
    var lparams: List[UInt32]
    var safety: UInt8
    var limit: Int
    var eager: Bool  # as `Kernel.eager_reduce`

    def __init__(out self):
        self.cells = Interner[Value]()
        self.envs = Interner[Env]()
        self.fields = List[UInt64]()
        self.field_of = U64Scratch()
        self.eval_keys = List[UInt64](length=1, fill=EMPTY_SLOT)
        self.eval_vals = List[UInt32](length=1, fill=0)
        self.level = U64Scratch()
        self.levels = U64Scratch()
        self.checked = U64Scratch()
        self.checked_closed = U32Scratch()
        self.equal = U64Scratch()
        self.reads = U32Scratch()
        self.failure = U64Scratch()
        self.wasted = 0
        self.stack = List[UInt32]()
        self.pending = List[UInt32]()
        self.depth = 0
        self.counted = 0
        self.eager = False
        self.lparams = List[UInt32]()
        self.safety = 0
        self.limit = 0

    def begin(mut self, lparams: List[UInt32], safety: UInt8, limit: Int):
        """Start a declaration that sees the constants before `limit`. Values and memos are kept:
        they hold permanent expressions only, and what they say stays true when more constants are
        visible. They are all dropped if fewer are, or past a size."""
        self.stack.clear()
        self.pending.clear()
        self.depth = 0
        self.eager = False
        self.wasted = 0
        if limit < self.limit or self.envs.size() == 0 or self.cells.size() > MAX_VALUES:
            self.clear()
        if safety != self.safety or lparams != self.lparams:
            self.checked.clear()
            self.lparams = lparams.copy()
            self.safety = safety
        self.limit = limit
        self.counted = self.size()

    @always_inline
    def size(self) -> Int:
        """How many values and environments there are."""
        return self.cells.size() + self.envs.size()

    def clear(mut self):
        """Drop every value."""
        self.cells.clear()
        self.envs.clear()
        self.fields.clear()
        self.field_of.clear()
        self.eval_keys = List[UInt64](length=EVAL_SLOTS, fill=EMPTY_SLOT)
        self.eval_vals.resize(EVAL_SLOTS, 0)
        self.level.clear()
        self.levels.clear()
        self.checked.clear()
        self.checked_closed.clear()
        self.equal.clear()
        self.reads.clear()
        self.failure.clear()
        _ = self.root(EMPTY32, 0)  # ENV_NONE
        _ = self.sort(0)  # UNREAD, in fast.mojo

    @always_inline
    def k(self, v: UInt32) -> UInt32:
        return self.cells.at(v).kind

    @always_inline
    def ga(self, v: UInt32) -> UInt32:
        return self.cells.at(v).a

    @always_inline
    def gb(self, v: UInt32) -> UInt32:
        return self.cells.at(v).b

    @always_inline
    def dep(self, v: UInt32) -> UInt32:
        return self.cells.at(v).depth

    @always_inline
    def is_pi(self, v: UInt32) -> Bool:
        return self.k(v) == V_PI or self.k(v) == V_LAM_TYPE

    @always_inline
    def env_depth(self, env: UInt32) -> UInt32:
        return self.envs.at(env).depth

    @always_inline
    def env_root(self, env: UInt32) -> UInt32:
        return self.envs.at(env).root

    @staticmethod
    @always_inline
    def eval_slot(key: UInt64) -> Int:
        return Int((key * 0x9E3779B97F4A7C15) >> UInt64(64 - EVAL_BITS))

    @always_inline
    def _value(mut self, kind: UInt32, a: UInt32, b: UInt32, depth: UInt32) -> UInt32:
        return self.cells.intern(Value(kind, a, b, depth, EMPTY32, EMPTY32, EMPTY32, EMPTY32))

    def sort(mut self, level: UInt32) -> UInt32:
        return self._value(V_SORT, level, 0, 0)

    def nat(mut self, i: UInt32) -> UInt32:
        return self._value(V_NAT, i, 0, 0)

    def str(mut self, i: UInt32) -> UInt32:
        return self._value(V_STR, i, 0, 0)

    def const(mut self, index: UInt32, levels: UInt32) -> UInt32:
        return self._value(V_CONST, index, levels, 0)

    def local(mut self, level: UInt32, type: UInt32) -> UInt32:
        """The variable of `level`, which must be more than the level of every variable that `type`,
        or a value it must be different from, reads. `dep` is enough, but it may count variables
        that are in an environment and not read."""
        return self._value(V_LOCAL, level, type, level + 1)

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        return self._value(V_APP, f, x, max(self.dep(f), self.dep(x)))

    def proj(mut self, field: UInt32, s: UInt32) -> UInt32:
        return self._value(V_PROJ, field, s, self.dep(s))

    def field(mut self, struct_name: UInt32, i: UInt32) -> UInt32:
        var key = pair(struct_name, i)
        var n = self.field_of.get(key)
        if n == EMPTY32:
            n = UInt32(len(self.fields))
            self.fields.append(key)
            self.field_of.put(key, n)
        return n

    def struct_name(self, field: UInt32) -> UInt32:
        return (self.fields[Int(field)] >> 32).cast[DType.uint32]()

    def field_index(self, field: UInt32) -> Int:
        return Int(self.fields[Int(field)] & 0xFFFFFFFF)

    def closure(mut self, kind: UInt32, e: UInt32, env: UInt32) -> UInt32:
        return self._value(kind, e, env, self.env_depth(env))

    @always_inline
    def push(mut self, env: UInt32, v: UInt32) -> UInt32:
        """`env` with `v` as bound variable 0."""
        ref rest = self.envs.at(env)
        return self.envs.intern(Env(ENV_CELL, v, env, max(self.dep(v), rest.depth), rest.root))

    def root(mut self, index: UInt32, levels: UInt32) -> UInt32:
        """The empty environment for the terms of constant `index` with universe arguments
        `levels`."""
        if levels == 0 and self.envs.size() > 0:
            return ENV_NONE
        var env = self.envs.intern(Env(ENV_ROOT, index, levels, 0, 0))
        self.envs.at(env).root = env
        return env

    @always_inline
    def drop(self, env: UInt32, n: Int) -> UInt32:
        """`env` without its first `n` cells, or without all of them if it has fewer."""
        var at = env
        for _ in range(n):
            if self.envs.at(at).kind != ENV_CELL:
                break
            at = self.envs.at(at).b
        return at

    @always_inline
    def bound(self, env: UInt32, i: UInt32) raises -> UInt32:
        """The value of bound variable `i`. There may be none: the value of an unsafe or partial
        definition is checked last, so it can be unfolded with loose variables."""
        var at = env
        for _ in range(Int(i)):
            if self.envs.at(at).kind != ENV_CELL:
                raise Error("loose bound variable")
            at = self.envs.at(at).b
        if self.envs.at(at).kind != ENV_CELL:
            raise Error("loose bound variable")
        return self.envs.at(at).a
