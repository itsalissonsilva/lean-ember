"""Environments of the fast engine: the values of bound variables.

While a term is evaluated, they lie on a stack that grows down: if the newest one is at `at`, that of
variable `i` is at `at + i`. There are two stacks, of the binders that `check` has opened, the
*context*, and of everything else.

Only a closure keeps its environment (`Env`), without the values of variables that its term does not
read. Environments are found by their values, so equal ones have one id.

Values are copied, compared and hashed in blocks of NEAR.
"""

from std.bit import count_leading_zeros, pop_count
from std.builtin.globals import global_constant
from std.memory import bitcast
from std.sys import CompilationTarget, llvm_intrinsic
from mojolean.hashmap import EMPTY32, EMPTY_SLOT, grown, slot_id, slot_of, slot_tag
from mojolean.pages import push, with_capacity

comptime NEAR = 8
comptime Values = SIMD[DType.uint32, NEAR]
comptime NO_VALUE: UInt32 = EMPTY32

# The value of a variable that is not read: the first one of a session, a sort.
comptime UNREAD: UInt32 = 0

# A root gives the values of a term's universe parameters. With this one each stands for itself.
comptime OWN_ROOT: UInt32 = 0

comptime SETS = 1 << NEAR
"""How many sets of the variables of a block there are. A set is a mask."""
comptime NO_LANE: UInt64 = 0x80
"""In `PACK` and `SPREAD`, a lane without a value. It is negative as an Int8."""


def _pack_table() -> Array[UInt64, SETS]:
    """For each set, a byte for each lane of `pack`: the variable that it gets, or NO_LANE."""
    var table = Array[UInt64, SETS](fill=0)
    for mask in range(SETS):
        var n = 0
        for i in range(NEAR):
            if (mask >> i) & 1 == 1:
                table[mask] |= UInt64(i) << UInt64(8 * n)
                n += 1
        for i in range(n, NEAR):
            table[mask] |= NO_LANE << UInt64(8 * i)
    return table^


def _spread_table() -> Array[UInt64, SETS]:
    """For each set, a byte for each variable: its place in the set, or NO_LANE if it is not in it."""
    var table = Array[UInt64, SETS](fill=0)
    for mask in range(SETS):
        var n = 0
        for i in range(NEAR):
            if (mask >> i) & 1 == 1:
                table[mask] |= UInt64(n) << UInt64(8 * i)
                n += 1
            else:
                table[mask] |= NO_LANE << UInt64(8 * i)
    return table^


comptime PACK = _pack_table()
comptime SPREAD = _spread_table()


@always_inline
def _lanes[table: Array[UInt64, SETS]](mask: UInt32) -> SIMD[DType.int32, NEAR]:
    ref bytes = global_constant[table]().unsafe_get(Int(mask))
    return Pointer(to=bytes).unsafe_bitcast[SIMD[DType.int8, NEAR]]()[].cast[DType.int32]()


@always_inline
def _take(values: Values, lanes: SIMD[DType.int32, NEAR]) -> Values:
    """The value in each of `lanes`; any if it is NO_LANE."""
    comptime if CompilationTarget.has_avx2():
        return llvm_intrinsic["llvm.x86.avx2.permd", Values, has_side_effect=False](values, lanes)
    else:
        return take_one_by_one(values, lanes)


@always_inline
def take_one_by_one(values: Values, lanes: SIMD[DType.int32, NEAR]) -> Values:
    var r = Values(0)
    comptime for i in range(NEAR):
        r[i] = values[Int(lanes[i] & (NEAR - 1))]
    return r


@always_inline
def pack(values: Values, mask: UInt32) -> Values:
    """The values of the variables in `mask`, in order, and then NO_VALUE."""
    var lanes = _lanes[PACK](mask)
    return _take(values, lanes) | (lanes >> 31).cast[DType.uint32]()


@always_inline
def spread(values: Values, mask: UInt32) -> Values:
    """The reverse: the variables in `mask` get the values in order, and the others UNREAD."""
    comptime assert UNREAD == 0
    var lanes = _lanes[SPREAD](mask)
    return _take(values, lanes) & ~(lanes >> 31).cast[DType.uint32]()


@always_inline
def only(values: Values, mask: UInt32) -> Values:
    """`values` with UNREAD for the variables that are not in `mask`."""
    comptime assert UNREAD == 0
    comptime BITS = Values(1, 2, 4, 8, 16, 32, 64, 128)
    return (Values(mask) & BITS).eq(BITS).select(values, Values(UNREAD))


@always_inline
def hash_values(values: Values, x: UInt64) -> UInt64:
    """A hash of `values` and `x`, all of whose bits are good."""
    comptime if CompilationTarget.is_x86() and CompilationTarget._has_feature["aes"]():
        var halves = bitcast[DType.uint64, NEAR // 2](values)
        var key = SIMD[DType.uint64, 2](x, x)
        var h = _aes(halves.slice[2](), halves.slice[2, offset=2]())
        h = _aes(h ^ key, h)
        return _aes(h, key)[0]
    else:
        return hash_by_products(values, x)


@always_inline
def _aes(state: SIMD[DType.uint64, 2], key: SIMD[DType.uint64, 2]) -> SIMD[DType.uint64, 2]:
    """A round of AES, which mixes the bits of `state` and adds `key`."""
    return llvm_intrinsic["llvm.x86.aesni.aesenc", SIMD[DType.uint64, 2], has_side_effect=False](state, key)


@always_inline
def hash_by_products(values: Values, x: UInt64) -> UInt64:
    var h = x * 0xD6E8FEB86659FD93
    for w in range(NEAR // 2):
        h = (h ^ (h >> 32) ^ bitcast[DType.uint64, NEAR // 2](values)[w]) * 0x9E3779B97F4A7C15
    return (h ^ (h >> 32)) * 0xBF58476D1CE4E5B9


comptime SPACE = 1 << 21
"""Words of both stacks."""
comptime CONTEXT = 1 << 16
"""Where the context starts. It has room for the variables of each level of recursion. The other stack
starts at the end of the space and stops here."""
comptime MARGIN = 8 * NEAR
"""Words left free at both ends of a stack, since blocks are read and written whole."""


comptime NOT_KNOWN: UInt32 = 2


@fieldwise_init
struct Env(TrivialRegisterPassable):
    """The environment of a closure, or the values in a key (`wide_key`)."""

    var at: UInt32  # its first block in `Environments.blocks`
    var size: UInt32  # how many blocks it has
    var root: UInt32
    var open: UInt32  # 1 if there is a variable in its values, 0 if not, or NOT_KNOWN


struct Environments(Movable):
    var space: List[UInt32]  # of both stacks; its length stays 0
    var top: Int  # where the newest value is, in each stack
    var context: Int
    var rows: List[Env]
    var blocks: List[Values]
    var slots: List[UInt64]  # the tag and id of each row, or EMPTY_SLOT

    def __init__(out self):
        self.space = with_capacity[UInt32](SPACE)
        self.top = SPACE - MARGIN
        self.context = CONTEXT - MARGIN
        self.rows = List[Env]()
        self.blocks = List[Values]()
        self.slots = List[UInt64](length=1024, fill=EMPTY_SLOT)

    def clear(mut self):
        """Drop the environments of closures."""
        self.rows.clear()
        self.blocks.clear()
        for i in range(len(self.slots)):
            self.slots.unsafe_set(i, EMPTY_SLOT)

    @always_inline
    def size(self) -> Int:
        """How many blocks there are."""
        return len(self.blocks)

    def empty_stacks(mut self):
        self.top = SPACE - MARGIN
        self.context = CONTEXT - MARGIN

    # -- the stacks --

    @always_inline
    def _word(self, at: Int) -> MutPointer[UInt32, MutUntrackedOrigin]:
        debug_assert(0 <= at <= SPACE - NEAR, "outside the stacks")
        return self.space.unsafe_ptr().unsafe_offset(at).unsafe_mut_cast[True]().unsafe_origin_cast[MutUntrackedOrigin]()

    @always_inline
    def value(self, at: Int) -> UInt32:
        return self._word(at)[]

    @always_inline
    def load(self, at: Int) -> Values:
        return self._word(at).unsafe_load[width=NEAR]()

    @always_inline
    def store(mut self, at: Int, values: Values):
        self._word(at).unsafe_store(values)

    @always_inline
    def has_room(self, n: Int) -> Bool:
        """Whether `n` more values fit on the stack."""
        return self.top - n >= CONTEXT + MARGIN

    @always_inline
    def push(mut self, v: UInt32):
        self.top -= 1
        self._word(self.top)[] = v

    @always_inline
    def bind(mut self, v: UInt32):
        """Open a binder of the context."""
        self.context -= 1
        self._word(self.context)[] = v

    @always_inline
    def unbind(mut self):
        self.context += 1

    @always_inline
    def enter(mut self, env: UInt32):
        """Put the values of `env` on the stack."""
        ref row = self.rows.unsafe_get(Int(env))
        var at = Int(row.at)
        var n = Int(row.size)
        self.top -= n * NEAR
        for i in range(n):
            self.store(self.top + i * NEAR, self.blocks.unsafe_get(at + i))

    def copy(mut self, at: Int, n: Int):
        """Put the newest `n` values at `at` on the stack, and maybe some more."""
        var blocks = (n + NEAR - 1) // NEAR
        self.top -= blocks * NEAR
        for i in range(blocks):
            self.store(self.top + i * NEAR, self.load(at + i * NEAR))

    @always_inline
    def pack_to(self, to: MutPointer[UInt32, _], at: Int, mask: UInt32):
        """Write the values of the variables in `mask`, in order, and then some NO_VALUE: they take
        NEAR words at least."""
        var left = mask
        var from_ = at
        var n = 0
        while True:
            var part = left & (SETS - 1)
            to.unsafe_offset(n).unsafe_store(pack(self.load(from_), part))
            left >>= NEAR
            if left == 0:
                return
            n += Int(pop_count(part))
            from_ += NEAR

    @always_inline
    def read_far(self, at: Int, mask: UInt32) -> Values:
        """`pack` for a mask of any variables, at most NEAR."""
        var out = Array[UInt32, 5 * NEAR](uninitialized=True)
        self.pack_to(out.unsafe_ptr(), at, mask)
        return out.unsafe_ptr().unsafe_load[width=NEAR]()

    # -- the environments of closures --

    @always_inline
    def scratch(mut self, n: Int) -> MutPointer[UInt32, MutUntrackedOrigin]:
        """Where to write the blocks of an environment to `find`, in the free part of the stack: `n`,
        and part of one more. The margin is enough for those of 31 variables."""
        return self._word(self.top - (n + 1) * NEAR)

    @always_inline
    def put_packed(mut self, at: Int, mask: UInt32) -> Int:
        """Write blocks with the values of the variables in `mask`, in order. Returns how many."""
        var n = (Int(pop_count(mask)) + NEAR - 1) // NEAR
        var to = self.scratch(n)
        self.pack_to(to, at, mask)
        to.unsafe_offset(Int(pop_count(mask))).unsafe_store(Values(NO_VALUE))
        return n

    def put_moved(mut self, at: Int, mask: UInt32, there: UInt32) -> Int:
        """Write blocks in which the variables in `there` have the values of those in `mask`, at most
        NEAR, in order. Returns how many."""
        var values = Array[UInt32, 2 * NEAR](fill=NO_VALUE)
        values.unsafe_ptr().unsafe_store(self.read_far(at, mask))
        var n = (32 - Int(count_leading_zeros(there)) + NEAR - 1) // NEAR
        var to = self.scratch(n)
        var used = 0
        for i in range(n):
            var part = (there >> UInt32(i * NEAR)) & (SETS - 1)
            var next = values.unsafe_ptr().unsafe_offset(used).unsafe_load[width=NEAR]()
            to.unsafe_offset(i * NEAR).unsafe_store(spread(next, part))
            used += Int(pop_count(part))
        return n

    def put_only(mut self, at: Int, mask: UInt32, loose: Int) -> Int:
        """Write blocks with the values of the variables in `mask`, each in its place, and UNREAD
        between them. Its last bit stands for all from 31 to `loose`. Returns how many."""
        var n = (loose + NEAR - 1) // NEAR
        var to = self.scratch(n)
        for i in range(n):
            var part = UInt32(SETS - 1)
            if i < 32 // NEAR:
                part = (mask >> UInt32(i * NEAR)) & (SETS - 1)
            if (i + 1) * NEAR > loose:
                part &= (UInt32(1) << UInt32(loose - i * NEAR)) - 1
            to.unsafe_offset(i * NEAR).unsafe_store(only(self.load(at + i * NEAR), part))
        return n

    @always_inline
    def find_block(mut self, values: Values, root: UInt32) -> UInt32:
        """`find` for one block."""
        self.scratch(1).unsafe_store(values)
        return self.find(1, root)

    @always_inline
    def find(mut self, n: Int, root: UInt32) -> UInt32:
        """The environment with the `n` blocks written to `scratch(n)`."""
        var new = self.scratch(n)
        var h = UInt64(root) * 0x9E3779B97F4A7C15
        for i in range(n):
            h = hash_values(new.unsafe_offset(i * NEAR).unsafe_load[width=NEAR](), h)
        var tag = (h >> 32).cast[DType.uint32]()
        var mask = len(self.slots) - 1
        var i = Int(tag) & mask
        while True:
            var s = self.slots.unsafe_get(i)
            if s == EMPTY_SLOT:
                return self._add(n, root, i, tag)
            if slot_tag(s) == tag and self._is(slot_id(s), n, root):
                return slot_id(s)
            i = (i + 1) & mask

    @always_inline
    def _is(mut self, env: UInt32, n: Int, root: UInt32) -> Bool:
        ref row = self.rows.unsafe_get(Int(env))
        var at = Int(row.at)
        if Int(row.size) != n or row.root != root:
            return False
        var new = self.scratch(n)
        for i in range(n):
            if not self.blocks.unsafe_get(at + i).eq(new.unsafe_offset(i * NEAR).unsafe_load[width=NEAR]()).reduce_and():
                return False
        return True

    @no_inline
    def _add(mut self, n: Int, root: UInt32, slot: Int, tag: UInt32) -> UInt32:
        var new = self.scratch(n)
        var env = UInt32(len(self.rows))
        self.slots.unsafe_set(slot, slot_of(tag, env))
        push(self.rows, Env(UInt32(len(self.blocks)), UInt32(n), root, NOT_KNOWN))
        for i in range(n):
            push(self.blocks, new.unsafe_offset(i * NEAR).unsafe_load[width=NEAR]())
        if len(self.rows) * 2 > len(self.slots):
            self.slots = grown(self.slots)
        return env
