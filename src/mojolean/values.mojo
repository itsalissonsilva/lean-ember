"""Values of the fast engine (fast.mojo): terms evaluated in an environment, so beta reduction
extends an environment instead of copying a body.

Values and environments are interned ids into columns, so equal ids mean equal values; different
ids mean nothing. Of the export's expressions they hold binders only, never one made while
checking.

| `ValueKind` | a | b |
| --- | --- | --- |
| SORT | level | |
| NAT, STR | literal, in `Kernel.nats` or `strs` | |
| LOCAL | level: larger than that of any variable in its type | type |
| CONST | index in the environment | universe arguments |
| APP | function: a constant, variable or projection | its arguments, in `args` |
| PROJ | number of its field (`field`) | structure |
| LAM, PI | lambda or Pi expression | environment |
| LAM_TYPE | lambda expression `fun x : A => b` | environment |

LAM_TYPE is the type of a lambda, the Pi `(x : A) -> type of b`, whose body no expression spells.

An environment is a cell (value of bound variable 0, rest), and ends in a root: a list of universe
parameters and their values, or ENV_NONE if each parameter stands for itself.
"""

from std.sys import get_defined_int, is_defined, size_of
from mojolean.env import Safety
from mojolean.hashmap import U32Scratch, U64Scratch, EMPTY32
from mojolean.pages import filled, make_room, push, with_capacity

# A session, the declarations between two `clear`s, ends when it has this many values. Eight
# arguments, which take the memory of one, count as one.
comptime MAX_VALUES = get_defined_int["MAX_VALUES", 1 << 21]()

comptime EVAL_BITS = get_defined_int["EVAL_BITS", 20]()
comptime EVAL_SLOTS = 1 << EVAL_BITS
comptime TRIM_BITS = get_defined_int["TRIM_BITS", 12]()

comptime EMPTY_SLOT: UInt64 = 0xFFFFFFFFFFFFFFFF

comptime ENV_NONE: UInt32 = 0
comptime FAR = 4


# With `-D FAST_WHY`, fast.mojo prints why each declaration is left.
comptime FAST_WHY = is_defined["FAST_WHY"]()


struct Left(Movable, Writable):
    """Why the fast engine leaves a declaration. It is empty without `FAST_WHY`, so functions return
    in registers: an `Error` takes 40 bytes, which each return writes even if there is none."""

    var why: Array[StaticString, 1 if FAST_WHY else 0]

    @always_inline
    def __init__(out self, why: StaticString):
        self.why = Array[StaticString, 1 if FAST_WHY else 0](fill=why)

    def write_to(self, mut writer: Some[Writer]):
        comptime if FAST_WHY:
            writer.write(self.why[0])


enum ValueKind(Equatable, TrivialRegisterPassable):
    case SORT
    case NAT
    case STR
    case LOCAL
    case CONST
    case APP
    case PROJ
    case LAM
    case PI
    case LAM_TYPE


@always_inline
def pair(a: UInt32, b: UInt32) -> UInt64:
    return (UInt64(a) << 32) | UInt64(b)


trait Interned(TrivialRegisterPassable):
    def same(self, other: Self) -> Bool:
        """Whether both have the same fields, but for those that the others decide."""
        ...

    def tag(self) -> UInt32:
        """A hash of those fields."""
        ...


@fieldwise_init
struct Value(Interned):
    var kind: ValueKind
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
    var a: UInt32
    var b: UInt32  # of a root, itself: a walk that goes too far stays there
    var depth: UInt32  # of its values
    var root: UInt32
    var far: UInt32  # what is left without the first `FAR` values
    var child: UInt32  # the first environment that `push` made from this one, or EMPTY32

    @always_inline
    def same(self, other: Self) -> Bool:
        return self.a == other.a and self.b == other.b

    @always_inline
    def tag(self) -> UInt32:
        return _mix(pair(self.a, self.b))


@always_inline
def _mix(x: UInt64) -> UInt32:
    var h = x * 0x9E3779B97F4A7C15
    return (h ^ (h >> 32)).cast[DType.uint32]()


@always_inline
def _tag[Kind: TrivialRegisterPassable](kind: Kind, a: UInt32, b: UInt32) -> UInt32:
    comptime assert size_of[Kind]() == 1
    var bits = UInt64(Pointer(to=kind).unsafe_bitcast[UInt8]()[])
    return _mix(pair(a, b) ^ (bits << 60))


@fieldwise_init
struct Evaluated(TrivialRegisterPassable):
    """An expression in an environment, and its value."""

    var key: UInt64
    var value: UInt32


struct Interner[T: Interned](Movable):
    """Dense ids for records."""

    var rows: List[Self.T]
    var slots: List[UInt64]  # the tag and id of a record, or EMPTY_SLOT
    var used: Int  # slots: a record may be found in another way (`ValueStore.push`)

    def __init__(out self):
        self.rows = List[Self.T]()
        self.slots = List[UInt64](length=1024, fill=EMPTY_SLOT)
        self.used = 0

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

    @always_inline
    def _add(mut self, row: Self.T, tag: UInt32, slot: Int) -> UInt32:
        var id = UInt32(len(self.rows))
        self.slots.unsafe_set(slot, pair(tag, id))
        push(self.rows, row)
        self.used += 1
        if self.used * 2 > len(self.slots):
            self._grow()
        return id

    @no_inline
    def _grow(mut self):
        var old = self.slots^
        self.slots = filled(len(old) * 2, EMPTY_SLOT)
        var mask = len(self.slots) - 1
        for j in range(len(old)):
            if old[j] != EMPTY_SLOT:
                var i = Int(old[j] >> 32) & mask
                while self.slots.unsafe_get(i) != EMPTY_SLOT:
                    i = (i + 1) & mask
                self.slots.unsafe_set(i, old[j])

    def clear(mut self):
        if self.rows.capacity() == 0:
            # From the start, or each worker process would copy its rows many times as they grow.
            self.rows = with_capacity[Self.T](MAX_VALUES)
        self.rows.clear()
        self.used = 0
        for i in range(len(self.slots)):
            self.slots.unsafe_set(i, EMPTY_SLOT)


struct ValueStore(Movable):
    var cells: Interner[Value]
    var envs: Interner[Env]
    var roots: List[UInt64]  # universe parameters (`Env.param_lists`) and arguments
    var root_of: U64Scratch  # their environments
    var args: List[UInt32]  # of applications: how many, then the last one first
    var fields: List[UInt64]  # projections: structure name and field index
    var field_of: U64Scratch  # their numbers
    # memos of fast.mojo
    # Each in the slot of its hash. It may forget: evaluating again gives the same value.
    var evaluated: List[Evaluated]
    var trimmed: List[Evaluated]  # (variables read, environment) -> environment
    var level: U64Scratch  # (level, root) -> level
    var levels: U64Scratch  # (level list, root) -> level list
    var checked: U64Scratch  # (expression, environment) -> type, if well typed in this declaration
    var checked_closed: U32Scratch  # the same for terms well typed in every declaration
    var equal: U64Scratch  # pair of values -> 1 if definitionally equal, 0 if not found to be
    var failure: U64Scratch  # pairs of applications -> what comparing their arguments said, unless equal
    var wasted: Int  # steps of this declaration in comparisons of arguments without an answer
    var stack: List[UInt32]  # arguments waiting to be applied, the first one on top; also scratch space above a saved `base`
    var pending: List[UInt32]  # arguments waiting to be checked, the first one on top
    var depth: Int  # of recursion
    var counted: Int  # values and environments already counted as steps
    # the last declaration: what decides which terms are well typed, and the constants it could see
    var lparams: List[UInt32]
    var safety: Safety
    var limit: Int
    var eager: Bool  # as `Kernel.eager_reduce`

    def __init__(out self):
        self.cells = Interner[Value]()
        self.envs = Interner[Env]()
        self.roots = List[UInt64]()
        self.root_of = U64Scratch()
        self.args = List[UInt32]()
        self.fields = List[UInt64]()
        self.field_of = U64Scratch()
        self.trimmed = List[Evaluated](length=1, fill=Evaluated(EMPTY_SLOT, 0))
        self.evaluated = List[Evaluated](length=1, fill=Evaluated(EMPTY_SLOT, 0))
        self.level = U64Scratch()
        self.levels = U64Scratch()
        self.checked = U64Scratch()
        self.checked_closed = U32Scratch()
        self.equal = U64Scratch()
        self.failure = U64Scratch()
        self.wasted = 0
        self.stack = List[UInt32]()
        self.pending = List[UInt32]()
        self.depth = 0
        self.counted = 0
        self.eager = False
        self.lparams = List[UInt32]()
        self.safety = .SAFE
        self.limit = 0

    def begin(mut self, lparams: List[UInt32], safety: Safety, limit: Int):
        """Start a declaration that sees the constants before `limit`. Values and memos are kept:
        they hold permanent expressions only, and what they say stays true when more constants are
        visible. They are all dropped if fewer are, or past a size."""
        self.stack.clear()
        self.pending.clear()
        self.depth = 0
        self.eager = False
        self.wasted = 0
        if limit < self.limit or self.envs.size() == 0 or self.cells.size() + len(self.args) // 8 > MAX_VALUES:
            self.clear()
        if safety != self.safety or lparams != self.lparams:
            self.checked.clear()
            self.lparams = lparams.copy()
            self.safety = safety
        self.limit = limit
        self.counted = self.size()

    @always_inline
    def size(self) -> Int:
        """How many values and environments there are, for the budget of steps. Four arguments
        count as one, about the work of copying them."""
        return self.cells.size() + self.envs.size() + len(self.args) // 4

    def clear(mut self):
        """Drop every value."""
        self.cells.clear()
        self.envs.clear()
        self.roots.clear()
        self.root_of.clear()
        self.args.clear()
        self.fields.clear()
        self.field_of.clear()
        self.evaluated = filled(EVAL_SLOTS, Evaluated(EMPTY_SLOT, 0))
        self.trimmed = filled(1 << TRIM_BITS, Evaluated(EMPTY_SLOT, 0))
        self.level.clear()
        self.levels.clear()
        self.checked.clear()
        self.checked_closed.clear()
        self.equal.clear()
        self.failure.clear()
        _ = self.new_root(EMPTY32, 0, False)  # ENV_NONE
        _ = self.sort(0)  # UNREAD, in fast.mojo

    @always_inline
    def k(self, v: UInt32) -> ValueKind:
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
        return self.k(v) == .PI or self.k(v) == .LAM_TYPE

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

    @staticmethod
    @always_inline
    def trim_slot(key: UInt64) -> Int:
        return Int((key * 0x9E3779B97F4A7C15) >> UInt64(64 - TRIM_BITS))

    @always_inline
    def _value(mut self, kind: ValueKind, a: UInt32, b: UInt32, depth: UInt32) -> UInt32:
        return self.cells.intern(Value(kind, a, b, depth, EMPTY32, EMPTY32, EMPTY32, EMPTY32))

    def sort(mut self, level: UInt32) -> UInt32:
        return self._value(.SORT, level, 0, 0)

    def nat(mut self, i: UInt32) -> UInt32:
        return self._value(.NAT, i, 0, 0)

    def str(mut self, i: UInt32) -> UInt32:
        return self._value(.STR, i, 0, 0)

    def const(mut self, index: UInt32, levels: UInt32) -> UInt32:
        return self._value(.CONST, index, levels, 0)

    def local(mut self, level: UInt32, type: UInt32) -> UInt32:
        """The variable of `level`, which must be more than the level of every variable that `type`,
        or a value it must be different from, reads. `dep` is enough, but it may count variables
        that are in an environment and not read."""
        return self._value(.LOCAL, level, type, level + 1)

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        var base = len(self.stack)
        self.stack.append(x)
        return self.app_stack(f, base)

    @always_inline
    def nargs(self, v: UInt32) -> Int:
        """The number of arguments of the application `v`."""
        return Int(self.args.unsafe_get(Int(self.gb(v))))

    @always_inline
    def arg(self, v: UInt32, i: Int) -> UInt32:
        """Argument `i` of the application `v`."""
        var at = Int(self.gb(v))
        var n = Int(self.args.unsafe_get(at))
        debug_assert(self.k(v) == .APP and 0 <= i < n, "no such argument")
        return self.args.unsafe_get(at + n - i)

    def push_args(mut self, v: UInt32):
        """Put the arguments of the application `v` on the stack."""
        var at = Int(self.gb(v))
        for i in range(at + 1, at + 1 + Int(self.args.unsafe_get(at))):
            self.stack.append(self.args.unsafe_get(i))

    @always_inline
    def push_range(mut self, v: UInt32, start: Int, end: Int):
        """Put the arguments of `v` from `start` to `end` on the stack, the first one on top."""
        for i in reversed(range(start, end)):
            self.stack.append(self.arg(v, i))

    def app_stack(mut self, f0: UInt32, base: Int) -> UInt32:
        """`f0`, not a lambda, applied to the arguments on the stack above `base`, removing them."""
        var f = f0
        if self.k(f) == .APP:
            self.push_args(f)
            f = self.ga(f)
        var n = len(self.stack) - base
        var h = (UInt64(f) << 32 | UInt64(n)) * 0x9E3779B97F4A7C15
        for i in range(base, base + n):
            h = ((h ^ (h >> 32)) ^ UInt64(self.stack.unsafe_get(i))) * 0x9E3779B97F4A7C15
        var tag = (h ^ (h >> 32)).cast[DType.uint32]()
        var mask = len(self.cells.slots) - 1
        var slot = Int(tag) & mask
        while True:
            var s = self.cells.slots.unsafe_get(slot)
            if s == EMPTY_SLOT:
                break
            if (s >> 32).cast[DType.uint32]() == tag:
                var id = s.cast[DType.uint32]()
                if self._is_app(id, f, base, n):
                    self.stack.shrink(base)
                    return id
            slot = (slot + 1) & mask
        var at = UInt32(len(self.args))
        var depth = self.dep(f)
        make_room(self.args, n + 1)
        self.args.resize(unsafe_uninit_length=len(self.args) + n + 1)
        self.args.unsafe_set(Int(at), UInt32(n))
        for i in range(n):
            var x = self.stack.unsafe_get(base + i)
            depth = max(depth, self.dep(x))
            self.args.unsafe_set(Int(at) + 1 + i, x)
        self.stack.shrink(base)
        return self.cells._add(Value(.APP, f, at, depth, EMPTY32, EMPTY32, EMPTY32, EMPTY32), tag, slot)

    @always_inline
    def _is_app(self, v: UInt32, f: UInt32, base: Int, n: Int) -> Bool:
        ref row = self.cells.at(v)
        if row.kind != .APP or row.a != f:
            return False
        var at = Int(row.b)
        if Int(self.args.unsafe_get(at)) != n:
            return False
        for i in range(n):
            if self.args.unsafe_get(at + 1 + i) != self.stack.unsafe_get(base + i):
                return False
        return True

    def proj(mut self, field: UInt32, s: UInt32) -> UInt32:
        return self._value(.PROJ, field, s, self.dep(s))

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

    @always_inline
    def closure(mut self, kind: ValueKind, e: UInt32, env: UInt32) -> UInt32:
        return self._value(kind, e, env, self.env_depth(env))

    @always_inline
    def push(mut self, env: UInt32, v: UInt32) -> UInt32:
        """`env` with `v` as bound variable 0. The first environment made from `env` is not in the
        table: `env` has its number. So two thirds of the calls need no search."""
        ref rest = self.envs.at(env)
        if rest.child != EMPTY32 and self.envs.at(rest.child).a == v:
            return rest.child
        var row = Env(v, env, max(self.dep(v), rest.depth), rest.root, self.steps(env, FAR - 1), EMPTY32)
        if rest.child != EMPTY32:
            return self.envs.intern(row)
        var id = UInt32(self.envs.size())
        push(self.envs.rows, row)
        self.envs.at(env).child = id
        return id

    def root(self, params: UInt32, levels: UInt32) -> UInt32:
        """The empty environment for terms with the universe parameters `params` given the
        arguments `levels`, or EMPTY32 if there is none yet. Constants with the same parameters
        share it, and so its memos."""
        return ENV_NONE if levels == 0 else self.root_of.get(pair(params, levels))

    def new_root(mut self, params: UInt32, levels: UInt32, own: Bool) -> UInt32:
        """Make that environment. It is ENV_NONE if `own`: each parameter stands for itself."""
        var key = pair(params, levels)
        var env = ENV_NONE
        if not own:
            env = UInt32(self.envs.size())
            push(self.envs.rows, Env(UInt32(len(self.roots)), env, 0, env, env, EMPTY32))
            self.roots.append(key)
        self.root_of.put(key, env)
        return env

    def root_params(self, root: UInt32) -> UInt32:
        return (self.roots[Int(self.envs.at(root).a)] >> 32).cast[DType.uint32]()

    def root_levels(self, root: UInt32) -> UInt32:
        return self.roots[Int(self.envs.at(root).a)].cast[DType.uint32]()

    @always_inline
    def is_root(self, env: UInt32) -> Bool:
        return self.envs.at(env).b == env

    @always_inline
    def steps(self, env: UInt32, n: Int) -> UInt32:
        var at = env
        for _ in range(n):
            at = self.envs.at(at).b
        return at

    @always_inline
    def drop(self, env: UInt32, n: Int) -> UInt32:
        """`env` without its first `n` cells, or without all of them if it has fewer."""
        var at = env
        var left = n
        while left >= FAR:
            at = self.envs.at(at).far
            left -= FAR
        return self.steps(at, left)

    @always_inline
    def bound(self, env: UInt32, i: UInt32) raises Left -> UInt32:
        """The value of bound variable `i`. There may be none: the value of an unsafe or partial
        definition is checked last, so it can be unfolded with loose variables."""
        var at = self.drop(env, Int(i))
        if self.is_root(at):
            raise Left("loose bound variable")
        return self.envs.at(at).a
