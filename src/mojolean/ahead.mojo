"""Decoding an export ahead of the reader, in a process of its own (docs/PARALLEL.md).

The decoder reads the file block by block and matches the usual records (`_app_record`,
`_binder_record`). The reader interns what they say, and reads every other line itself. The blocks
are in memory shared by both, used in turn. A block has the bytes read from the file and an entry
of 12 bytes per line: an application, lambda or pi and its index, then its two operands; or the
bytes of another line. If the decoder cannot go on, or ends, the reader goes on without it.
"""

from std.sys import get_defined_int
from std.ffi import external_call
from std.time import perf_counter_ns
from mojolean.json import Json, char
from mojolean.kernel import Kernel
from mojolean.loader import Loader, WINDOW, _app_record, _binder_record, process_line
from mojolean.procs import SharedRegion, SIGKILL, crash_quietly, default_sigchld, exit_now, fork_worker, kill, reap, sleep_us

comptime BLOCKS = 4
comptime BLOCK_BYTES = get_defined_int["BLOCK_BYTES", 1 << 23]()
comptime ENTRY_BYTES = 12
# An application of the usual layout takes at least 38 bytes. A block with shorter lines ends early.
comptime BLOCK_ENTRIES = BLOCK_BYTES // 32
comptime BLOCK_SIZE = BLOCK_BYTES + BLOCK_ENTRIES * ENTRY_BYTES

# Shorter files are read without a decoder.
comptime AHEAD_MIN = get_defined_int["AHEAD_MIN", 1 << 24]()

# Words of the shared memory: how many blocks are decoded and how many read, then four per block.
comptime DECODED = 0
comptime READ = 1
comptime HEADER = 2
comptime BLOCK_WORDS = 3  # entries, offset in the file of the first line, whether it is the last

comptime APP: UInt32 = 0
comptime LAM: UInt32 = 1
comptime PI: UInt32 = 2
comptime LINE: UInt32 = 3

comptime MORE = 0
comptime END = 1
comptime STOPPED = 2  # the reader must go on from the offset


@always_inline
def _word(b: Int, i: Int) -> Int:
    return HEADER + (b % BLOCKS) * BLOCK_WORDS + i


def _decode(sh: SharedRegion, fd: Int):
    """The decoder's loop."""
    var offset = 0  # in the file, of the block's first byte
    var carried = 0  # bytes at the end of the last block that belong to this one
    var carried_from = Pointer[UInt8, MutUntrackedOrigin](unsafe_from_address=sh.addr)
    var b = 0
    while True:
        while b - Int(sh.word(READ)[].load()) >= BLOCKS - 1:  # the last block read may be carried from
            sleep_us(50)
        var p = sh.byte((b % BLOCKS) * BLOCK_SIZE)
        _ = external_call["memcpy", Int](Int(p), Int(carried_from), carried)
        var limit = carried
        var status = MORE
        while limit < BLOCK_BYTES:
            var n = external_call["pread", Int](Int32(fd), p.unsafe_offset(limit), BLOCK_BYTES - limit, offset + limit)
            if n <= 0:
                status = END if n == 0 else STOPPED
                break
            limit += n
        var entries = p.unsafe_offset(BLOCK_BYTES).unsafe_bitcast[UInt32]()
        var n = 0
        var start = 0
        if status != STOPPED:
            while n < BLOCK_ENTRIES and start < limit:
                var at = start
                var x = 0
                var y = 0
                var idx = 0
                var is_lam = False
                var kind = LINE
                if start + WINDOW <= limit:
                    if _app_record(p, at, x, y, idx):
                        kind = APP
                    else:
                        at = start
                        if _binder_record(p, at, is_lam, x, y, idx):
                            kind = LAM if is_lam else PI
                if kind == LINE:
                    at = start
                    while at < limit and p.unsafe_offset(at)[] != char["\n"]:
                        at += 1
                    if at == limit and status != END:
                        break
                    idx = 0
                    x = start
                    y = at
                    at += 1
                entries.unsafe_offset(3 * n)[] = UInt32(idx) | (kind << 30)
                entries.unsafe_offset(3 * n + 1)[] = UInt32(x)
                entries.unsafe_offset(3 * n + 2)[] = UInt32(y)
                n += 1
                start = at
            start = min(start, limit)
            if status == END and start < limit:
                status = MORE
            elif n == 0 and status == MORE:
                status = STOPPED  # a line longer than a block
        sh.word(_word(b, 0))[].store(Int64(n))
        sh.word(_word(b, 1))[].store(Int64(offset))
        sh.word(_word(b, 2))[].store(Int64(status))
        sh.word(DECODED)[].store(Int64(b + 1))
        if status != MORE:
            exit_now(0)
        carried = limit - start
        carried_from = p.unsafe_offset(start)
        offset += start
        b += 1


def _read_block(mut k: Kernel, mut ld: Loader, mut j: Json, sh: SharedRegion, b: Int) raises:
    var p = sh.byte((b % BLOCKS) * BLOCK_SIZE)
    var entries = p.unsafe_offset(BLOCK_BYTES).unsafe_bitcast[UInt32]()
    var n = Int(sh.word(_word(b, 0))[].load())
    for i in range(n):
        var head = entries.unsafe_offset(3 * i)[]
        var x = Int(entries.unsafe_offset(3 * i + 1)[])
        var y = Int(entries.unsafe_offset(3 * i + 2)[])
        var kind = head >> 30
        ld.line_no += 1
        if kind == LINE:
            if y > x:
                if y - x > j.size():
                    j.buf = List[UInt8](length=y - x, fill=0)
                _ = external_call["memcpy", Int](Int(j.buf.unsafe_ptr()), Int(p.unsafe_offset(x)), y - x)
                process_line(k, ld, j, 0, y - x)
            continue
        var f = ld.expr_map.get(x, "expression")
        var a = ld.expr_map.get(y, "expression")
        var e: UInt32
        if kind == APP:
            e = k.exprs.app(f, a)
        elif kind == LAM:
            e = k.exprs.lam(f, a)
        else:
            e = k.exprs.pi(f, a)
        ld.expr_map.set(Int(head & 0x3FFFFFFF), e, "expression")


def read_ahead(mut k: Kernel, mut ld: Loader, mut j: Json, path: String) raises -> Int:
    """Read the export with a decoder process. Returns the offset from which the caller must read
    the rest, or -1 if there is none."""
    var name = List[UInt8](path.as_bytes())
    name.append(0)
    var fd = Int(external_call["open64", Int32](Int(name.unsafe_ptr()), Int32(0)))
    _ = name^
    if fd < 0 or external_call["lseek64", Int](Int32(fd), 0, Int32(2)) < AHEAD_MIN:
        return 0
    var sh = SharedRegion(HEADER + BLOCKS * BLOCK_WORDS, BLOCKS * BLOCK_SIZE)
    default_sigchld()
    var pid = fork_worker()
    if pid == 0:
        crash_quietly()
        _decode(sh, fd)
    if pid < 0:
        return 0
    var b = 0
    var waited = 0
    while True:
        var t0 = perf_counter_ns()
        while Int(sh.word(DECODED)[].load()) == b:
            sleep_us(20)
            var st = Int32(0)
            if reap(pid, st, False) != 0 and Int(sh.word(DECODED)[].load()) == b:
                return -2
        waited += Int(perf_counter_ns() - t0)
        var status = Int(sh.word(_word(b, 2))[].load())
        if status == STOPPED:
            var offset = Int(sh.word(_word(b, 1))[].load())
            _ = sh^  # its words have no origin: keep it mapped until here
            return offset
        _read_block(k, ld, j, sh, b)
        b += 1
        sh.word(READ)[].store(Int64(b))
        if status == END:
            print("waited", waited // 1000000, "ms")
            return -1
