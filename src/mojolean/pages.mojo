"""Lists in huge pages, for the tables that are read at random.

With 4 KiB pages, translating addresses takes much of the time of such a read. Many Linux systems
give 2 MiB pages only where a program asks for them, and only for memory not yet written. So these
functions ask between allocating the memory of a long list and filling it. Without huge pages the
lists work the same.
"""

from std.ffi import external_call
from std.os import abort
from std.sys import CompilationTarget, get_defined_int, size_of

comptime _HUGE = 1 << 21
comptime _MADV_HUGEPAGE: Int32 = 14
comptime _PROT_READ_WRITE: Int32 = 0x1 | 0x2
comptime _MAP_SHARED_ANONYMOUS: Int32 = 0x01 | 0x20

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


struct WordTable(Movable, Sized):
    """A table of 64-bit words, in huge pages if it is long. If `shared` (Linux only), the processes
    forked later see what this one writes to it, and writing copies no pages; many systems give
    such memory no huge pages."""

    var data: MutPointer[UInt64, MutUntrackedOrigin]
    var words: Int
    var shared: Bool

    @always_inline  # else the fill is not vectorized
    def __init__(out self, words: Int, value: UInt64, shared: Bool = False):
        var bytes = max(words, 8) * 8
        self.words = words
        self.shared = shared
        var addr: Int
        if shared:
            addr = external_call["mmap", Int](0, bytes, _PROT_READ_WRITE, _MAP_SHARED_ANONYMOUS, Int32(-1), 0)
        else:
            addr = external_call["aligned_alloc", Int](64, bytes)
        if addr == 0 or addr == -1:
            abort("out of memory")
        comptime if CompilationTarget.is_linux():
            if bytes >= HUGE_MIN:
                _ask(addr, bytes, shared)
        self.data = {unsafe_from_address = addr}
        Span(unsafe_ptr=self.data, length=words).fill(value)

    def __deinit__(deinit self):
        if self.shared:
            _ = external_call["munmap", Int32](Int(self.data), max(self.words, 8) * 8)
        else:
            external_call["free", NoneType](Int(self.data))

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


@no_inline
def _double[T: Copyable & Deinitable](mut list: List[T]):
    var larger = with_capacity[T](max(16, 2 * list.capacity()))
    larger.extend(list^)
    list = larger^
