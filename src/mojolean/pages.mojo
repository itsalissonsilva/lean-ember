"""Lists in huge pages, for the tables that are read at random.

With 4 KiB pages, translating addresses takes much of the time of such a read. Many Linux systems
give 2 MiB pages only where a program asks for them, and only for memory not yet written. So these
functions ask between allocating the memory of a long list and filling it. Without huge pages the
lists work the same.
"""

from std.ffi import _null, c_size_t, external_call
from std.os import abort
from std.sys import CompilationTarget, get_defined_bool, get_defined_int, size_of
from std.sys._libc import MAP_ANONYMOUS, MAP_PRIVATE, MAP_SHARED, PROT_READ, PROT_WRITE, mmap, munmap

comptime _HUGE = 1 << 21
comptime _MADV_HUGEPAGE: Int32 = 14

comptime HUGE_MIN = get_defined_int["HUGE_MIN", 2 * _HUGE]()
"""Lists of fewer bytes stay in usual pages: a huge page is all in memory once a byte is written."""


def _must_ask(shared: Bool) -> Bool:
    """Whether Linux gives huge pages only on request, for private or for shared memory. Where it
    gives them to every program, asking also makes it join fragmented memory at once, which can take
    longer than they save."""
    try:
        if shared:
            with open("/sys/kernel/mm/transparent_hugepage/shmem_enabled", "r") as f:
                return "[advise]" in f.read()
        with open("/sys/kernel/mm/transparent_hugepage/enabled", "r") as f:
            return "[madvise]" in f.read()
    except:
        return False


@no_inline
def _ask(start: Int, bytes: Int, shared: Bool = False):
    """Ask for huge pages where they fit in `bytes` bytes from the address `start`."""
    var first = (start + _HUGE - 1) & -_HUGE
    var end = (start + bytes) & -_HUGE
    if end > first and _must_ask(shared):
        # it is only advice: a failure changes nothing
        _ = external_call["madvise", Int32](first, end - first, _MADV_HUGEPAGE)


@always_inline
def with_capacity[T: Copyable & Deinitable](n: Int) -> List[T]:
    """An empty list with room for `n` elements, in huge pages if it is long. Linux gives the memory
    only as it is written."""
    var out = List[T](capacity=n)
    comptime if CompilationTarget.is_linux():
        if n * size_of[T]() >= HUGE_MIN:
            _ask(Int(out.unsafe_ptr()), n * size_of[T]())
    return out^


def map_memory(bytes: Int, shared: Bool) raises -> MutPointer[UInt64, MutUntrackedOrigin]:
    """Zeroed memory in pages of its own, until `unmap_memory`. If `shared`, processes forked
    later share it."""
    var kind = MAP_SHARED if shared else MAP_PRIVATE
    var data = mmap(_null[NoneType], c_size_t(bytes), PROT_READ | PROT_WRITE, kind | MAP_ANONYMOUS, -1, 0)
    if Int(data) == -1:
        raise Error("could not map memory")
    return data.unsafe_bitcast[UInt64]()


def unmap_memory(data: MutPointer[UInt64, _], bytes: Int):
    _ = munmap(data.unsafe_bitcast[NoneType](), c_size_t(bytes))


struct WordTable(Movable, Sized):
    """A table of 64-bit words, in huge pages if it is long. If `shared`, the processes forked later
    see what this one writes to it, and writing copies no pages; many systems give such memory no
    huge pages."""

    var data: MutPointer[UInt64, MutUntrackedOrigin]
    var words: Int

    @always_inline  # else the fill is not vectorized
    def __init__(out self, words: Int, value: UInt64, shared: Bool = False):
        self.words = words
        try:
            self.data = map_memory(max(words, 1) * 8, shared)
        except:
            abort("out of memory")
        comptime if CompilationTarget.is_linux():
            if words * 8 >= HUGE_MIN:
                _ask(Int(self.data), words * 8, shared)
        Span(unsafe_ptr=self.data, length=words).fill(value)

    def __deinit__(deinit self):
        unmap_memory(self.data, max(self.words, 1) * 8)

    def __len__(self) -> Int:
        return self.words

    @always_inline
    def _at(self, i: Int) -> MutPointer[UInt64, MutUntrackedOrigin]:
        debug_assert(0 <= i < self.words, "index out of the table")
        return self.data.unsafe_offset(i)

    @always_inline
    def unsafe_get(self, i: Int) -> UInt64:
        return self._at(i)[]

    @always_inline
    def line(self, at: Int) -> SIMD[DType.uint32, 16]:
        """The 8 words from `at` on, in halves: first the low one."""
        return self._at(at).unsafe_bitcast[UInt32]().unsafe_load[width=16]()

    @always_inline
    def unsafe_set(mut self, i: Int, value: UInt64):
        self._at(i)[] = value


def filled[T: Copyable & Deinitable](n: Int, value: T) -> List[T]:
    """`List[T](length=n, fill=value)`, in huge pages if it is long."""
    var out = with_capacity[T](n)
    out.resize(n, value)
    return out^


@always_inline
def push[T: Copyable & Deinitable](mut list: List[T], var value: T):
    """`list.append(value)`, which stays in huge pages when it grows."""
    if len(list) == list.capacity():
        _double(list)
    list.append(value^)


@always_inline
def make_room[T: Copyable & Deinitable](mut list: List[T], n: Int):
    """Room for `n` more elements, as `push` makes it for one."""
    while list.capacity() - len(list) < n:
        _double(list)


comptime CONSTANT_ADDRESSES = get_defined_bool[
    "CONSTANT_ADDRESSES", CompilationTarget.is_linux() and CompilationTarget.is_x86()
]()
"""Whether each `Table` is at an address known when compiling, which need not be read from memory."""

comptime _TABLE_BYTES = 1 << 36  # 2^32 expressions, as many as there are ids
comptime _FIRST_TABLE = 1 << 42
"""The address of the first table. Mojo's allocator, TCMalloc, asks for memory at random addresses with
0, 3 or 4 in bits 42 to 44, and Linux places the rest much higher. These have 1 there."""

comptime _FIRST_BYTES = 1 << 20

comptime _MAP_FIXED_NOREPLACE: Int32 = 0x100000
"""Linux's flag to map memory at an address only if nothing is there."""


enum TableName(Equatable, TrivialRegisterPassable):
    """The tables, which are in memory in this order."""

    case EXPRESSIONS
    case FIRST_COPIES
    case VALUES
    case ARGUMENTS
    case EVALUATED
    case CLOSED
    case TYPED

    @always_inline
    def address(self) -> Int:
        comptime assert size_of[Self]() == 1
        return _FIRST_TABLE + Int(Pointer(to=self).unsafe_bitcast[UInt8]()[]) * _TABLE_BYTES


struct Table[T: TrivialRegisterPassable, name: TableName](Movable, Sized):
    """A list. With `CONSTANT_ADDRESSES` it grows in place, and only one of each name can have
    elements at a time in a process."""

    var list: List[Self.T]  # its elements, without constant addresses
    var count: Int  # with them: how many it has,
    var room: Int  # and how many fit in its memory

    def __init__(out self):
        self.list = List[Self.T]()
        self.count = 0
        self.room = 0

    def __deinit__(deinit self):
        if self.room > 0:
            _ = munmap(_address(Self.name.address()), c_size_t(self.room * size_of[Self.T]()))

    @no_inline
    def _grow(mut self):
        """Double its memory."""
        comptime assert _FIRST_BYTES % size_of[Self.T]() == 0, "the memory would not end with an element"
        var bytes = self.room * size_of[Self.T]()
        var more = max(bytes, _FIRST_BYTES)
        var end = Self.name.address() + bytes
        var flags = MAP_PRIVATE | MAP_ANONYMOUS | _MAP_FIXED_NOREPLACE
        if bytes + more > _TABLE_BYTES:
            abort("a table is full")
        if Int(mmap(_address(end), c_size_t(more), PROT_READ | PROT_WRITE, flags, -1, 0)) != end:
            abort("could not map the memory of a table")
        if more >= HUGE_MIN:
            _ask(end, more)
        self.room = (bytes + more) // size_of[Self.T]()

    @always_inline
    def capacity(self) -> Int:
        return self.room if CONSTANT_ADDRESSES else self.list.capacity()

    @always_inline
    def make_room(mut self, n: Int):
        """Room for `n` more elements."""
        comptime if CONSTANT_ADDRESSES:
            while self.room - self.count < n:
                self._grow()
        else:
            make_room(self.list, n)

    @always_inline
    def __len__(self) -> Int:
        return self.count if CONSTANT_ADDRESSES else len(self.list)

    @always_inline
    def unsafe_get(ref self, i: Int) -> ref[List[Self.T]._InteriorOrigin[origin_of(self.list)]] Self.T:
        debug_assert(0 <= i < len(self), "index out of the table")
        comptime if CONSTANT_ADDRESSES:
            return Pointer[Self.T, List[Self.T]._InteriorOrigin[origin_of(self.list)]](
                unsafe_from_address=Self.name.address() + i * size_of[Self.T]()
            )[]
        else:
            return self.list.unsafe_get(i)

    @always_inline
    def unsafe_set(mut self, i: Int, value: Self.T):
        comptime if CONSTANT_ADDRESSES:
            self.unsafe_get(i) = value
        else:
            self.list.unsafe_set(i, value)

    @always_inline
    def append(mut self, value: Self.T):
        comptime if CONSTANT_ADDRESSES:
            if self.count == self.room:
                self._grow()
            self.count += 1
            self.unsafe_set(self.count - 1, value)
        else:
            push(self.list, value)

    @always_inline
    def resize(mut self, *, unsafe_uninit_length: Int):
        """Change its length, for which it must have room."""
        debug_assert(unsafe_uninit_length <= self.capacity(), "no room in the table")
        comptime if CONSTANT_ADDRESSES:
            self.count = unsafe_uninit_length
        else:
            self.list.resize(unsafe_uninit_length=unsafe_uninit_length)

    def fill(mut self, n: Int, value: Self.T):
        """Make it `n` times `value`."""
        comptime if CONSTANT_ADDRESSES:
            self.count = 0
            self.make_room(n)
            self.count = n
            for i in range(n):
                self.unsafe_set(i, value)
        else:
            self.list = filled(n, value)

    @always_inline
    def shrink(mut self, n: Int):
        self.resize(unsafe_uninit_length=n)

    def clear(mut self):
        self.shrink(0)


@always_inline
def _address(at: Int) -> MutPointer[NoneType, MutUntrackedOrigin]:
    return MutPointer[NoneType, MutUntrackedOrigin](unsafe_from_address=at)


@no_inline
def _double[T: Copyable & Deinitable](mut list: List[T]):
    var larger = with_capacity[T](max(16, 2 * list.capacity()))
    larger.extend(list^)
    list = larger^
