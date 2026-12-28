"""Lists in huge pages, for the tables that are read at random.

With 4 KiB pages, translating addresses takes much of the time of such a read. Linux gives a program
2 MiB pages where it asks for them, by default only there, and only for memory not yet written. So
these functions ask between allocating the memory of a long list and filling it. Without huge pages
the lists work the same.
"""

from std.ffi import external_call
from std.sys import CompilationTarget, get_defined_int, size_of

comptime _HUGE = 1 << 21
comptime _MADV_HUGEPAGE: Int32 = 14

comptime HUGE_MIN = get_defined_int["HUGE_MIN", 2 * _HUGE]()
"""Lists of fewer bytes stay in usual pages: a huge page is all in memory once a byte is written."""


def _with_capacity[T: Copyable & Deinitable](n: Int) -> List[T]:
    var out = List[T](capacity=n)
    comptime if CompilationTarget.is_linux():
        var bytes = n * size_of[T]()
        if bytes >= HUGE_MIN:
            var start = Int(out.unsafe_ptr())
            var first = (start + _HUGE - 1) & -_HUGE
            var end = (start + bytes) & -_HUGE
            if end > first:
                # it is only advice: a failure changes nothing
                _ = external_call["madvise", Int32](first, end - first, _MADV_HUGEPAGE)
    return out^


def filled[T: Copyable & Deinitable](n: Int, value: T) -> List[T]:
    """`List[T](length=n, fill=value)`, in huge pages if it is long."""
    var out = _with_capacity[T](n)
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
    var larger = _with_capacity[T](max(16, 2 * list.capacity()))
    larger.extend(list^)
    list = larger^
