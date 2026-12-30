"""Worker processes for checking declarations in parallel (docs/PARALLEL.md).

A worker is a `fork` of the checker: it inherits the reader's stores and environment copy on
write, but for the table of expressions, which it only reads (`Kernel.freeze`). So the checking
code runs unchanged, with no locking and no extra cost per access. The workers and the parent
communicate through an anonymous shared mapping. Linux only: the constants below are Linux's, and
`main` rejects `--jobs` above 1 elsewhere.
"""

from std.ffi import external_call
from std.atomic import Atomic
from std.sys import CompilationTarget

comptime WORKERS_SUPPORTED = CompilationTarget.is_linux()

comptime _PROT_READ_WRITE: Int32 = 0x1 | 0x2
comptime _MAP_SHARED_ANONYMOUS: Int32 = 0x01 | 0x20
comptime _PR_SET_PDEATHSIG: Int32 = 1
comptime _PR_SET_DUMPABLE: Int32 = 4
comptime _WNOHANG: Int32 = 1
comptime SIGKILL: Int32 = 9
comptime _RLIMIT_STACK: Int32 = 3
comptime _STACK: UInt64 = 1 << 30  # not unlimited: an endless recursion must not take all the memory


struct SharedRegion(Movable):
    """Memory shared with the worker processes forked after it was mapped: 64-bit words, which
    can be updated atomically, followed by bytes."""

    var addr: Int
    var size: Int
    var words: Int

    def __init__(out self, words: Int, bytes: Int) raises:
        self.words = words
        self.size = ((words * 8 + bytes + 4095) // 4096) * 4096
        self.addr = external_call["mmap", Int](0, self.size, _PROT_READ_WRITE, _MAP_SHARED_ANONYMOUS, Int32(-1), 0)
        if self.addr == -1 or self.addr == 0:
            raise Error("could not map memory shared with the worker processes")

    def __deinit__(deinit self):
        _ = external_call["munmap", Int32](self.addr, self.size)

    @always_inline
    def word(self, i: Int) -> Pointer[Atomic[Int64], MutUntrackedOrigin]:
        debug_assert(0 <= i < self.words)
        return Pointer[Atomic[Int64], MutUntrackedOrigin](unsafe_from_address=self.addr + 8 * i)

    @always_inline
    def byte(self, i: Int) -> Pointer[UInt8, MutUntrackedOrigin]:
        debug_assert(0 <= i and self.words * 8 + i < self.size)
        return Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=self.addr + 8 * self.words + i)

    def lower_to(self, i: Int, v: Int):
        """Atomically set word `i` to `v` if `v` is smaller."""
        var cur = self.word(i)[].load()
        while Int64(v) < cur:
            if self.word(i)[].compare_exchange(cur, Int64(v)):
                return


def fork_worker() -> Int:
    """Fork a worker: 0 in the worker, its process id in the parent, -1 on failure. A worker
    is killed when its parent exits, so an interrupted run leaves no workers behind."""
    var parent = external_call["getpid", Int32]()
    var pid = Int(external_call["fork", Int32]())
    if pid == 0:
        comptime if WORKERS_SUPPORTED:
            _ = external_call["prctl", Int32](_PR_SET_PDEATHSIG, Int(SIGKILL), 0, 0, 0)
        if external_call["getppid", Int32]() != parent:
            exit_now(1)
    return pid


def exit_now(status: Int):
    """End a worker without running exit handlers, which belong to the parent (open files)."""
    external_call["_exit", NoneType](Int32(status))


def crash_quietly():
    """If this process crashes, end it without a core file or the runtime's report."""
    comptime if WORKERS_SUPPORTED:
        _ = external_call["prctl", Int32](_PR_SET_DUMPABLE, 0, 0, 0, 0)
        for sig in range(4, 12):  # SIGILL to SIGSEGV
            _ = external_call["signal", Int](Int32(sig), Int(0))


def reap(pid: Int, mut status: Int32, block: Bool) -> Int:
    """`waitpid`: the process id of an ended child (`pid`, or any child if -1), 0 if none ended
    and `block` is false, -1 on error."""
    return Int(external_call["waitpid", Int32](Int32(pid), Pointer(to=status), Int32(0) if block else _WNOHANG))


def kill(pid: Int, sig: Int32):
    _ = external_call["kill", Int32](Int32(pid), sig)


def sleep_us(us: Int):
    _ = external_call["usleep", Int32](UInt32(us))


def exited_normally(status: Int32) -> Bool:
    """WIFEXITED with exit status 0."""
    return (status & 0x7F) == 0 and ((status >> 8) & 0xFF) == 0


def term_signal(status: Int32) -> Int:
    """The signal that ended a child, or 0 if it exited."""
    var s = Int(status & 0x7F)
    return s if s != 0 and s != 0x7F else 0


def default_sigchld():
    """Restore the default action of SIGCHLD. A run started with it ignored (which `exec`
    keeps) would have its workers reaped by the kernel, out of the parent's sight."""
    comptime if WORKERS_SUPPORTED:
        _ = external_call["signal", Int](Int32(17), Int(0))


def raise_stack_limit():
    """Let the stack of this process and of its workers grow to `_STACK`, if the system allows it.
    The usual 8 MiB are too few for some valid terms, which are checked by recursion."""
    comptime if CompilationTarget.is_linux():
        var limits: Array[UInt64, 2] = [0, 0]  # soft and hard
        if external_call["getrlimit", Int32](_RLIMIT_STACK, Pointer(to=limits)) == 0:
            var most = min(limits[1], _STACK)
            if limits[0] < most:
                limits[0] = most
                # if it fails, deep terms fail as before
                _ = external_call["setrlimit", Int32](_RLIMIT_STACK, Pointer(to=limits))
