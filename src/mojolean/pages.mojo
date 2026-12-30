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


def _must_ask() -> Bool:
    """Whether Linux gives huge pages only on request. Where it gives them to every program, asking
    also makes it join fragmented memory at once, which can take longer than they save."""
    try:
        with open("/sys/kernel/mm/transparent_hugepage/enabled", "r") as f:
            return "[madvise]" in f.read()
    except:
        return False


@no_inline
def _ask(start: Int, bytes: Int):
    """Ask for huge pages where they fit in `bytes` bytes from the address `start`."""
    var first = (start + _HUGE - 1) & -_HUGE
    var end = (start + bytes) & -_HUGE
    if end > first and _must_ask():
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


struct ZeroedTable(Movable, Sized):
    """A table of 64-bit words, all 0 at first, aligned to cache lines and in huge pages if it is
    long. The system gives its memory only as it is used. If `shared` (Linux only), the processes
    forked later see what this one writes, and writing copies no pages."""

    var addr: Int
    var words: Int
    var block: Int  # what to free: the address from `calloc`, or 0 if mapped

    def __init__(out self, words: Int, shared: Bool = False):
        var bytes = words * 8
        self.words = words
        if shared:
            self.block = 0
            self.addr = external_call["mmap", Int](0, bytes, _PROT_READ_WRITE, _MAP_SHARED_ANONYMOUS, Int32(-1), 0)
            if self.addr == -1:
                abort("out of memory")
        else:
            self.block = external_call["calloc", Int](bytes + 64, 1)
            if self.block == 0:
                abort("out of memory")
            self.addr = (self.block + 63) & -64
        comptime if CompilationTarget.is_linux():
            if bytes >= HUGE_MIN:
                _ask(self.addr, bytes)

    def __deinit__(deinit self):
        if self.block != 0:
            external_call["free", NoneType](self.block)
        else:
            _ = external_call["munmap", Int32](self.addr, self.words * 8)

    def __len__(self) -> Int:
        return self.words

    @always_inline
    def _at(self, i: Int) -> Pointer[UInt64, MutUntrackedOrigin]:
        debug_assert(0 <= i < self.words, "index out of the table")
        return Pointer[UInt64, MutUntrackedOrigin](unsafe_from_address=self.addr + 8 * i)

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
