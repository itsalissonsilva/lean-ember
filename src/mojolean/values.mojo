"""Values of the fast engine (fast.mojo): terms evaluated with values for their bound variables
(environments.mojo), so beta reduction adds a value instead of copying a body.

Values are interned ids, so equal ids mean equal values; different ids mean nothing. Of the
export's expressions they hold binders only, never one made while checking.

| `ValueKind` | a | b |
| --- | --- | --- |
| SORT | level | |
| NAT, STR | literal, in `Kernel.nats` or `strs` | |
| LOCAL | level (`ValueStore.local`) | type |
| CONST | index in the environment | universe arguments |
| APP | function: a constant, variable or projection | its arguments, in `args` |
| PROJ | number of its field (`field`) | structure |
| LAM, PI | lambda or Pi expression | environment |
| LAM_TYPE | lambda expression `fun x : A => b` | environment |

LAM_TYPE is the type of a lambda, the Pi `(x : A) -> type of b`, whose body no expression spells.
"""

from std.sys import get_defined_int, is_defined, size_of
from mojolean.env import Safety
from mojolean.environments import NEAR, NO_VALUE, NOT_KNOWN, OWN_ROOT, Environments, Values, hash_values
from mojolean.hashmap import EMPTY32, EMPTY_SLOT, U32Scratch, U64Scratch, grown, slot_id, slot_of, slot_tag
from mojolean.pages import filled, make_room, push, with_capacity

# A session, the declarations between two `clear`s, ends when it has this many values. Eight
# arguments, which take the memory of one, count as one.
comptime MAX_VALUES = get_defined_int["MAX_VALUES", 1 << 21]()

# The sizes of `ValueStore.evaluated`, `closed` and `typed`.
comptime EVAL_BITS = get_defined_int["EVAL_BITS", 20]()
comptime CLOSED_BITS = get_defined_int["CLOSED_BITS", 19]()
comptime TYPE_BITS = get_defined_int["TYPE_BITS", 19]()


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
    var open: UInt8  # 1 if there is a variable in it, else 0
    var a: UInt32
    var b: UInt32
    # memos, EMPTY32 if not computed: `unfold_definition`, `whnf_core`, the same with `cheap`, `whnf`
    # and `value_type`
    var unfolded: UInt32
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
struct Key(TrivialRegisterPassable):
    """A term with values for its variables, and its value, its type or both. It takes a cache line."""

    var values: Values  # of the variables that it reads, in order
    var term: UInt32  # its first copy
    var root: UInt32  # of its universe parameters; in `typed`, `typed_root`
    var value: UInt32
    var term_value: UInt32  # in `typed`: the value of the term, EMPTY32 if not computed

    @always_inline
    def __init__(out self, values: Values, term: UInt32, root: UInt32):
        self = Self(values, term, root, EMPTY32, EMPTY32)

    @always_inline
    def same(self, other: Self) -> Bool:
        return self.term == other.term and self.root == other.root and self.values.eq(other.values).reduce_and()

    @always_inline
    def slot(self, bits: Int) -> Int:
        return Int(hash_values(self.values, pair(self.term, self.root)) >> UInt64(64 - bits))

    @always_inline
    def with_value(self, value: UInt32) -> Self:
        return Self(self.values, self.term, self.root, value, EMPTY32)


@fieldwise_init
struct Closed(TrivialRegisterPassable):
    """A term without loose variables, its root, and its value."""

    var key: UInt64
    var value: UInt32

    @staticmethod
    @always_inline
    def key_of(e: UInt32, root: UInt32) -> UInt64:
        return pair(root, e)

    @staticmethod
    @always_inline
    def slot(key: UInt64) -> Int:
        return Int((key * 0x9E3779B97F4A7C15) >> UInt64(64 - CLOSED_BITS))


comptime NOTHING = Key(Values(NO_VALUE), EMPTY32, EMPTY32)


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
            if slot_tag(s) == tag:
                var id = slot_id(s)
                if self.at(id).same(row):
                    return id
            i = (i + 1) & mask
        return self._add(row, tag, i)

    @always_inline
    def _add(mut self, row: Self.T, tag: UInt32, slot: Int) -> UInt32:
        var id = UInt32(len(self.rows))
        self.slots.unsafe_set(slot, slot_of(tag, id))
        push(self.rows, row)
        if len(self.rows) * 2 > len(self.slots):
            self.slots = grown(self.slots)
        return id

    def clear(mut self):
        if self.rows.capacity() == 0:
            # From the start, or each worker process would copy its rows many times as they grow.
            self.rows = with_capacity[Self.T](MAX_VALUES)
        self.rows.clear()
        for i in range(len(self.slots)):
            self.slots.unsafe_set(i, EMPTY_SLOT)


struct ValueStore(Movable):
    var cells: Interner[Value]
    var envs: Environments
    var roots: List[UInt64]  # universe parameters (`Env.param_lists`) and arguments
    var root_of: U64Scratch  # their roots
    var args: List[UInt32]  # of applications: how many, then the last one first
    var fields: List[UInt64]  # projections: structure name and field index
    var field_of: U64Scratch  # their numbers
    # memos of fast.mojo
    # The first three keep an entry in the slot of its hash until another takes it: to compute it
    # again gives the same value.
    var evaluated: List[Key]  # terms -> value
    var closed: List[Closed]  # the same for terms without loose variables
    var typed: List[Key]  # terms that are well typed -> type and value
    var params: UInt32  # `param_set` of the declaration: the root in `typed` for terms with universe parameters
    var param_sets: U64Scratch  # (set, name) -> the set with this name too
    var level: U64Scratch  # (level, root) -> level
    var levels: U64Scratch  # (level list, root) -> level list
    var checked_closed: U32Scratch  # as `typed`, for terms well typed in every declaration
    var equal: U64Scratch  # pair of values -> 1 if definitionally equal, 0 if not found to be
    var failure: U64Scratch  # pairs of applications -> what comparing their arguments said, unless equal
    var ends: U64Scratch  # (field, structure) -> `end_of_projections`
    var wasted: Int  # steps of this declaration in comparisons of arguments without an answer
    var stack: List[UInt32]  # arguments waiting to be applied, the first one on top; also scratch space above a saved `base`
    var pending: List[UInt32]  # arguments waiting to be checked, the first one on top
    var scopes: List[UInt32]  # of the binders that are open, the types of their variables
    var depth: Int  # of recursion
    var counted: Int  # values and environments already counted as steps
    # the last declaration: what decides which terms are well typed, and the constants it could see
    var lparams: List[UInt32]
    var safety: Safety
    var limit: Int
    var eager: Bool  # as `Kernel.eager_reduce`

    def __init__(out self):
        self.cells = Interner[Value]()
        self.envs = Environments()
        self.roots = List[UInt64]()
        self.root_of = U64Scratch()
        self.args = List[UInt32]()
        self.fields = List[UInt64]()
        self.field_of = U64Scratch()
        self.evaluated = List[Key](length=1, fill=NOTHING)
        self.typed = List[Key](length=1, fill=NOTHING)
        self.closed = List[Closed](length=1, fill=Closed(EMPTY_SLOT, 0))
        self.params = 0
        self.param_sets = U64Scratch()
        self.level = U64Scratch()
        self.levels = U64Scratch()
        self.checked_closed = U32Scratch()
        self.equal = U64Scratch()
        self.failure = U64Scratch()
        self.ends = U64Scratch()
        self.wasted = 0
        self.stack = List[UInt32]()
        self.pending = List[UInt32]()
        self.scopes = List[UInt32]()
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
        self.scopes.clear()
        self.envs.empty_stacks()
        self.depth = 0
        self.eager = False
        self.wasted = 0
        if limit < self.limit or len(self.roots) == 0 or self.cells.size() + len(self.args) // 8 > MAX_VALUES:
            self.clear()
        if safety != self.safety or lparams != self.lparams:
            self.lparams = lparams.copy()
            self.safety = safety
            self.params = self.param_set()
        self.limit = limit
        self.counted = self.size()

    @always_inline
    def size(self) -> Int:
        """How many values and environments there are, for the budget of steps. Four arguments
        count as one, about the work of copying them."""
        return self.cells.size() + self.envs.size() + len(self.args) // 4

    def param_set(mut self) -> UInt32:
        """A number for the universe parameters of the declaration, in any order, and its safety. It is 0
        for a safe one without any."""
        var r: UInt32
        match self.safety:
            case .SAFE:
                r = 0
            case .UNSAFE:
                r = 1
            case .PARTIAL:
                r = 2
        var names = self.lparams.copy()
        sort(names)
        for name in names:
            var longer = self.param_sets.get(pair(r, name))
            if longer == EMPTY32:
                longer = UInt32(self.param_sets.count) + 3
                self.param_sets.put(pair(r, name), longer)
            r = longer
        return r

    def clear(mut self):
        """Drop every value."""
        self.cells.clear()
        self.envs.clear()
        self.roots.clear()
        self.root_of.clear()
        self.args.clear()
        self.fields.clear()
        self.field_of.clear()
        self.evaluated = filled(1 << EVAL_BITS, NOTHING)
        self.typed = filled(1 << TYPE_BITS, NOTHING)
        self.closed = filled(1 << CLOSED_BITS, Closed(EMPTY_SLOT, 0))
        self.level.clear()
        self.levels.clear()
        self.checked_closed.clear()
        self.equal.clear()
        self.failure.clear()
        self.ends.clear()
        self.roots.append(0)  # OWN_ROOT
        _ = self.sort(0)  # UNREAD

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
    def open(self, v: UInt32) -> UInt32:
        return UInt32(self.cells.at(v).open)

    @always_inline
    def is_pi(self, v: UInt32) -> Bool:
        return self.k(v) == .PI or self.k(v) == .LAM_TYPE

    @always_inline
    def _value(mut self, kind: ValueKind, a: UInt32, b: UInt32, open: UInt32) -> UInt32:
        return self.cells.intern(Value(kind, UInt8(open), a, b, EMPTY32, EMPTY32, EMPTY32, EMPTY32, EMPTY32))

    def sort(mut self, level: UInt32) -> UInt32:
        return self._value(.SORT, level, 0, 0)

    def nat(mut self, i: UInt32) -> UInt32:
        return self._value(.NAT, i, 0, 0)

    def str(mut self, i: UInt32) -> UInt32:
        return self._value(.STR, i, 0, 0)

    def const(mut self, index: UInt32, levels: UInt32) -> UInt32:
        return self._value(.CONST, index, levels, 0)

    def local(mut self, level: UInt32, type: UInt32) -> UInt32:
        """A variable for a binder that is opened. Those in use at a time must differ, so `level` is
        the number of open binders with variables of the same type."""
        return self._value(.LOCAL, level, type, 1)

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

    @always_inline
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
            if slot_tag(s) == tag:
                var id = slot_id(s)
                if self._is_app(id, f, base, n):
                    self.stack.shrink(base)
                    return id
            slot = (slot + 1) & mask
        var at = UInt32(len(self.args))
        var open = self.open(f)
        make_room(self.args, n + 1)
        self.args.resize(unsafe_uninit_length=len(self.args) + n + 1)
        self.args.unsafe_set(Int(at), UInt32(n))
        for i in range(n):
            var x = self.stack.unsafe_get(base + i)
            open |= self.open(x)
            self.args.unsafe_set(Int(at) + 1 + i, x)
        self.stack.shrink(base)
        return self.cells._add(Value(.APP, UInt8(open), f, at, EMPTY32, EMPTY32, EMPTY32, EMPTY32, EMPTY32), tag, slot)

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
        return self._value(.PROJ, field, s, self.open(s))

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
        if self.envs.rows.unsafe_get(Int(env)).open == NOT_KNOWN:
            self._set_open(env)
        return self._value(kind, e, env, self.envs.rows.unsafe_get(Int(env)).open)

    @always_inline
    def lambda_type(mut self, v: UInt32) -> UInt32:
        """The type of the lambda `v`."""
        return self._value(.LAM_TYPE, self.ga(v), self.gb(v), self.open(v))

    @no_inline
    def _set_open(mut self, env: UInt32):
        ref row = self.envs.rows.unsafe_get(Int(env))
        var open: UInt32 = 0
        for b in range(Int(row.at), Int(row.at) + Int(row.size)):
            ref values = self.envs.blocks.unsafe_get(b)
            for i in range(NEAR):
                open |= self.open(values[i])
        row.open = open

    def root(self, params: UInt32, levels: UInt32) -> UInt32:
        """The root for terms with the universe parameters `params` given the arguments `levels`, or
        EMPTY32 if there is none yet. Constants with the same parameters share it, and so its
        memos."""
        return OWN_ROOT if levels == 0 else self.root_of.get(pair(params, levels))

    def new_root(mut self, params: UInt32, levels: UInt32, own: Bool) -> UInt32:
        """Make that root. It is OWN_ROOT if `own`: each parameter stands for itself."""
        var key = pair(params, levels)
        var root = OWN_ROOT
        if not own:
            root = UInt32(len(self.roots))
            self.roots.append(key)
        self.root_of.put(key, root)
        return root

    def root_params(self, root: UInt32) -> UInt32:
        return (self.roots[Int(root)] >> 32).cast[DType.uint32]()

    def root_levels(self, root: UInt32) -> UInt32:
        return self.roots[Int(root)].cast[DType.uint32]()
