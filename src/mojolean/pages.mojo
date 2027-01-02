"""Lists in huge pages, for the tables that are read at random.

With 4 KiB pages, translating addresses takes much of the time of such a read. Many Linux systems
give 2 MiB pages only where a program asks for them, and only for memory not yet written. So these
functions ask between allocating the memory of a long list and filling it. Without huge pages the
lists work the same.
"""

from std.ffi import _null, c_size_t, external_call
from std.os import abort
from std.sys import CompilationTarget, get_defined_int, size_of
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


comptime FIXED_BYTES = 1 << 36
comptime MAP_NORESERVE: Int32 = 0x4000
comptime MAP_FIXED: Int32 = 0x10
comptime MAP_FIXED_NOREPLACE: Int32 = 0x100000


struct Fixed[T: TrivialRegisterPassable, slot: Int](Movable, Sized):
    """A list at a constant address."""

    comptime BASE = (1 << 42) + Self.slot * FIXED_BYTES
    var count: Int

    def __init__(out self, again: Bool = False):
        """Empty. `again` in a forked process, to drop the pages of its parent."""
        self.count = 0
        var how = MAP_FIXED if again else MAP_FIXED_NOREPLACE
        var got = mmap(
            Pointer[NoneType, MutUntrackedOrigin](unsafe_from_address=Self.BASE), c_size_t(FIXED_BYTES),
            PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | how, -1, 0,
        )
        if Int(got) != Self.BASE:
            abort("no memory at the address")
        _ask(Self.BASE, FIXED_BYTES)

    @always_inline
    def __len__(self) -> Int:
        return self.count

    def capacity(self) -> Int:
        return FIXED_BYTES // size_of[Self.T]()

    @always_inline
    def _at(self, i: Int) -> Pointer[Self.T, MutUntrackedOrigin]:
        debug_assert(0 <= i < self.count, "index out of the list")
        return Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=Self.BASE + i * size_of[Self.T]())

    @always_inline
    def unsafe_get(ref self, i: Int) -> ref[self] Self.T:
        return Pointer[Self.T, origin_of(self)](
            unsafe_from_address=Self.BASE + i * size_of[Self.T]()
        )[]

    @always_inline
    def unsafe_set(mut self, i: Int, value: Self.T):
        self._at(i)[] = value

    @always_inline
    def append(mut self, value: Self.T):
        self.count += 1
        self._at(self.count - 1)[] = value

    @always_inline
    def resize(mut self, *, unsafe_uninit_length: Int):
        self.count = unsafe_uninit_length

    def fill(mut self, n: Int, value: Self.T):
        self.count = n
        for i in range(n):
            self._at(i)[] = value

    @always_inline
    def shrink(mut self, n: Int):
        self.count = n

    def clear(mut self):
        self.count = 0

    @always_inline
    def pop(mut self) -> Self.T:
        self.count -= 1
        return Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=Self.BASE + self.count * size_of[Self.T]())[]

    def span(self, start: Int) -> Span[Self.T, MutUntrackedOrigin]:
        var first = Pointer[Self.T, MutUntrackedOrigin](unsafe_from_address=Self.BASE + start * size_of[Self.T]())
        return Span(unsafe_ptr=first, length=self.count - start)



@no_inline
def _double[T: Copyable & Deinitable](mut list: List[T]):
    var larger = with_capacity[T](max(16, 2 * list.capacity()))
    larger.extend(list^)
    list = larger^
