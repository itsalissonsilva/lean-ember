"""Usage: table NODES [REPEAT]. Hash-cons a batch of expression nodes on the GPU and on one CPU
core, and compare the answers and the times.

NODES is what dump.mojo writes. With REPEAT > 1 the batch asks again for every node, in another
order, REPEAT - 1 times, as the checker does when it rebuilds terms that exist.
The answer for a node is the lowest position in the batch that holds the same node.
"""

from std.atomic import Atomic, Ordering
from std.bit import next_power_of_two
from std.math import ceildiv
from std.sys import argv
from std.time import perf_counter_ns
from max.gpu import global_idx
from max.gpu.host import DeviceContext

comptime In = ImmPointer[UInt32, ImmUnsafeUntrackedOrigin]
comptime Out = MutPointer[UInt32, MutUnsafeUntrackedOrigin]
comptime BLOCK = 256
comptime CHUNK = 1 << 20
"""Nodes in one launch. A launch must stay well under a second: the GPU also draws the desktop."""
comptime MAX_PROBES = 1 << 12
"""Bound of a probe loop, so that a mistake can't hang the GPU."""


def hash(k: UInt32, a: UInt32, b: UInt32, c: UInt32) -> UInt32:
    """A hash with only 32-bit products, which GPUs do much faster than 64-bit ones."""
    var h = (k * 0x9E3779B1) ^ a
    h = (h ^ (h >> 15)) * 0x85EBCA77
    h = ((h ^ (h >> 13)) + b) * 0xC2B2AE3D
    h = ((h ^ (h >> 16)) + c) * 0x27D4EB2F
    h = (h ^ (h >> 15)) * 0x165667B1
    return h ^ (h >> 16)


def slot_of[dt: DType](h: UInt32, id: UInt32) -> Scalar[dt]:
    """A slot holds the id, and with 64 bits also the hash, so that a probe skips other nodes."""
    comptime if dt == .uint64:
        return ((UInt64(h) << 32) | UInt64(id)).cast[dt]()
    else:
        return id.cast[dt]()


def insert[dt: DType](
    nodes: In, slots: MutPointer[Scalar[dt], MutUnsafeUntrackedOrigin], found: Out, failed: Out,
    mask: UInt32, start: UInt32, end: UInt32,
):
    """Claim or find the slot of each node, and write its position in `found`."""
    var i = start + UInt32(global_idx.x)
    if i >= end:
        return
    var row = nodes.unsafe_offset(4 * Int(i)).unsafe_load[width=4](0)
    var h = hash(row[0], row[1], row[2], row[3])
    var mine = slot_of[dt](h, i)
    var p = h & mask
    for _ in range(MAX_PROBES):
        var slot = slots.unsafe_offset(Int(p))
        var seen = Atomic.load[ordering=Ordering.relaxed](slot)
        if seen == ~Scalar[dt](0):
            if Atomic.compare_exchange[
                success_ordering=Ordering.relaxed, failure_ordering=Ordering.relaxed
            ](slot, seen, mine):
                found.unsafe_offset(Int(i))[] = p
                return
        # The nodes were all written before the launch, so any id in a slot can be read.
        var maybe = True
        comptime if dt == .uint64:
            maybe = (seen >> 32).cast[DType.uint32]() == h
        if maybe:
            var id = seen.cast[DType.uint32]()
            var other = nodes.unsafe_offset(4 * Int(id)).unsafe_load[width=4](0)
            if (other ^ row).reduce_or() == 0:
                # The lowest position wins, whatever the order of the work-items.
                if i < id:
                    Atomic.min[ordering=Ordering.relaxed](slot, mine)
                found.unsafe_offset(Int(i))[] = p
                return
        p = (p + 1) & mask
    _ = Atomic.fetch_add(failed, 1)


def answer[dt: DType](
    slots: ImmPointer[Scalar[dt], ImmUnsafeUntrackedOrigin], found: Out, start: UInt32, end: UInt32
):
    var i = start + UInt32(global_idx.x)
    if i < end:
        var o = found.unsafe_offset(Int(i))
        o[] = slots.unsafe_offset(Int(o[]))[].cast[DType.uint32]()


def ms(start: Int, stop: Int) -> Float64:
    return Float64((stop - start) // 1000) / 1000


def on_gpu[dt: DType](ctx: DeviceContext, batch: List[UInt32], want: List[UInt32], cap: Int) raises:
    var n = len(want)
    comptime k1 = insert[dt]
    comptime k2 = answer[dt]
    var f1 = ctx.compile_function[k1]()
    var f2 = ctx.compile_function[k2]()
    var nodes = ctx.enqueue_create_buffer[.uint32](4 * n)
    var slots = ctx.enqueue_create_buffer[dt](cap)
    var out = ctx.enqueue_create_buffer[.uint32](n)
    var failed = ctx.enqueue_create_buffer[.uint32](1)
    var got = List[UInt32](length=n, fill=0)
    for run in range(3):
        failed.enqueue_fill(0)
        ctx.synchronize()
        var t0 = perf_counter_ns()
        ctx.enqueue_copy(nodes, batch.unsafe_ptr())
        ctx.synchronize()
        var t1 = perf_counter_ns()
        slots.enqueue_fill(~Scalar[dt](0))
        ctx.synchronize()
        var t2 = perf_counter_ns()
        var longest = 0
        for start in range(0, n, CHUNK):
            var end = min(n, start + CHUNK)
            var t = perf_counter_ns()
            ctx.enqueue_function(
                f1, nodes, slots, out, failed, UInt32(cap - 1), UInt32(start), UInt32(end),
                grid_dim=ceildiv(end - start, BLOCK), block_dim=BLOCK,
            )
            ctx.synchronize()
            longest = max(longest, perf_counter_ns() - t)
        var t3 = perf_counter_ns()
        for start in range(0, n, CHUNK):
            var end = min(n, start + CHUNK)
            ctx.enqueue_function(
                f2, slots, out, UInt32(start), UInt32(end),
                grid_dim=ceildiv(end - start, BLOCK), block_dim=BLOCK,
            )
        ctx.synchronize()
        var t4 = perf_counter_ns()
        ctx.enqueue_copy(got.unsafe_ptr(), out)
        ctx.synchronize()
        var t5 = perf_counter_ns()
        var wrong = 0
        for i in range(n):
            wrong += Int(got[i] != want[i])
        with failed.map_to_host() as f:
            wrong += Int(f[0])
        print(
            t"gpu {dt} run {run}: total {ms(t0, t5)} ms (send {ms(t0, t1)}, clear {ms(t1, t2)},",
            t"insert {ms(t2, t3)}, answer {ms(t3, t4)}, receive {ms(t4, t5)};",
            t"longest launch {ms(0, longest)}), {wrong} wrong",
        )


def on_cpu(batch: List[UInt32], mut out: List[UInt32], cap: Int):
    """The checker's table (ExprStore.intern): 64-bit slots with the hash and the id."""
    for run in range(3):
        var t0 = perf_counter_ns()
        var slots = List[UInt64](length=cap, fill=~UInt64(0))
        var t1 = perf_counter_ns()
        var mask = cap - 1
        var nodes = batch.unsafe_ptr()
        for i in range(len(out)):
            var row = nodes.unsafe_offset(4 * i).unsafe_load[width=4](0)
            var h = hash(row[0], row[1], row[2], row[3])
            var p = Int(h) & mask
            var id = UInt32(i)
            while True:
                var seen = slots.unsafe_get(p)
                if seen == ~UInt64(0):
                    slots.unsafe_get(p) = slot_of[.uint64](h, id)
                    break
                if (seen >> 32).cast[DType.uint32]() == h:
                    var other = seen.cast[DType.uint32]()
                    var r = nodes.unsafe_offset(4 * Int(other)).unsafe_load[width=4](0)
                    if (r ^ row).reduce_or() == 0:
                        id = other
                        break
                p = (p + 1) & mask
            out.unsafe_get(i) = id
        var t2 = perf_counter_ns()
        print(t"cpu, one core, run {run}: total {ms(t0, t2)} ms (clear {ms(t0, t1)})")


def main() raises:
    var repeat = Int(String(argv()[2])) if len(argv()) > 2 else 1
    var batch: List[UInt32]
    with open(String(argv()[1]), "r") as f:
        var bytes = f.read_bytes()
        batch = List[UInt32](length=len(bytes) // 4 * repeat, fill=0)
        var words = bytes.unsafe_ptr().unsafe_bitcast[UInt32]()
        for i in range(len(bytes) // 4):
            batch[i] = words.unsafe_offset(i)[]
        _ = bytes^
    var n = len(batch) // 4 // repeat
    for r in range(1, repeat):
        for i in range(n):
            # A step coprime with n (a prime over it) visits every node once.
            var j = (i * 1_000_000_007 + r) % n
            for w in range(4):
                batch[4 * (r * n + i) + w] = batch[4 * j + w]
    var cap = next_power_of_two(2 * n)
    var want = List[UInt32](length=n * repeat, fill=0)
    print(t"{n} nodes, batch of {n * repeat}, {cap} slots")
    on_cpu(batch, want, cap)
    var ctx = DeviceContext()
    on_gpu[.uint32](ctx, batch, want, cap)
    on_gpu[.uint64](ctx, batch, want, cap)
