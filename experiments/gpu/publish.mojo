"""Does a work-item that loses a CAS see the data the winner wrote before it?

Each work-item writes a payload in its own row, then claims a slot with its row number. A loser
reads the winner's row. `stale` counts rows that were not complete.
"""

from std.atomic import Atomic, Ordering
from max.gpu import global_idx
from max.gpu.host import DeviceContext

comptime Out = MutPointer[UInt32, MutUnsafeUntrackedOrigin]
comptime N = 1 << 16
comptime BLOCK = 256
comptime WORDS = 4


def word(row: UInt32, w: Int, round: UInt32) -> UInt32:
    return (row * 0x9E3779B1) ^ (UInt32(w) * 0x85EBCA77) ^ (round * 0xC2B2AE3D) ^ 1


def kernel[order: Ordering](rows: Out, slots: Out, counts: Out, n_slots: UInt32, round: UInt32):
    var i = global_idx.x
    var id = UInt32(i)
    for w in range(WORDS):
        rows.unsafe_offset(i * WORDS + w)[] = word(id, w, round)
    var seen = UInt32(0)
    # Neighbouring work-items, of the same and of other groups, meet in a slot.
    if Atomic.compare_exchange[success_ordering=order, failure_ordering=order](
        slots.unsafe_offset(Int((id * 0x9E3779B1) % n_slots)), seen, id + 1
    ):
        _ = Atomic.fetch_add(counts, 1)
        return
    var winner = seen - 1
    for w in range(WORDS):
        if rows.unsafe_offset(Int(winner) * WORDS + w)[] != word(winner, w, round):
            _ = Atomic.fetch_add(counts.unsafe_offset(1), 1)
            return
    _ = Atomic.fetch_add(counts.unsafe_offset(2), 1)


def check[order: Ordering](ctx: DeviceContext, name: StaticString) raises:
    var rows = ctx.enqueue_create_buffer[.uint32](N * WORDS)
    var slots = ctx.enqueue_create_buffer[.uint32](N)
    var counts = ctx.enqueue_create_buffer[.uint32](3)
    comptime k = kernel[order]
    var f = ctx.compile_function[k]()
    for n_slots in [16, 1024, 16384]:
        counts.enqueue_fill(0)
        for round in range(50):
            slots.enqueue_fill(0)
            ctx.enqueue_function(
                f, rows, slots, counts, UInt32(n_slots), UInt32(round),
                grid_dim=N // BLOCK, block_dim=BLOCK,
            )
            ctx.synchronize()
        with counts.map_to_host() as c:
            print(name, "slots", n_slots, "winners", c[0], "stale", c[1], "complete", c[2])


def main() raises:
    var ctx = DeviceContext()
    check[Ordering.relaxed](ctx, "relaxed")
    check[Ordering.sequential](ctx, "sequential")
