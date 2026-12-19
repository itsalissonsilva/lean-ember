"""Command-line entry point of mojolean.

    mojolean FILE.ndjson

Exit status follows the Lean Kernel Arena: 0 accepted, 1 rejected, 2 declined,
3 internal error.
"""

from std.sys import argv, exit, stderr
from std.time import perf_counter_ns
from mojolean.kernel import Kernel, D_COUNT, DEFEQ_BRANCHES
from mojolean.stats import STATS
from mojolean.loader import Loader, process_line, finish
from mojolean.json import Json


comptime INPUT_BUFFER_SIZE = 1 << 20


def run(mut k: Kernel, mut ld: Loader, path: String) raises:
    var file = open(path, "r")
    var j = Json(List[UInt8](length=INPUT_BUFFER_SIZE, fill=0))
    var pending = 0
    while True:
        # Only grow when a single record fills the buffer.
        if pending == j.size():
            var larger = List[UInt8](length=2 * pending, fill=0)
            for i in range(pending):
                larger[i] = j.buf[i]
            j.buf = larger^
        var count = file.read(Span(j.buf)[pending:])
        if count == 0:
            if pending > 0:
                ld.line_no += 1
                process_line(k, ld, j, 0, pending)
            break

        var limit = pending + count
        var start = 0
        # The retained bytes have already been scanned for a newline.
        var scan = pending
        while scan < limit:
            var end = j.line_end(scan, limit)
            if end == limit:
                break
            ld.line_no += 1
            if end > start:
                process_line(k, ld, j, start, end)
            start = end + 1
            scan = start

        pending = limit - start
        if start > 0:
            for i in range(pending):
                j.buf[i] = j.buf[start + i]
    finish(k, ld)


def main():
    var args = argv()
    if len(args) < 2:
        print("usage: mojolean FILE.ndjson")
        exit(3)
    var path = String(args[1])
    var k = Kernel()
    var ld = Loader()
    for i in range(len(args)):
        if String(args[i]) == "--nbe-check":
            k.nbe_check = True
    var t0 = perf_counter_ns()
    try:
        run(k, ld, path)
    except e:
        var msg = String(e)
        if msg.startswith("DECLINE:"):
            print("declined:", ld.current, "-", msg)
            exit(2)
        if msg.startswith("REJECT:"):
            print("rejected:", ld.current, "(line", String(ld.line_no) + "):", msg)
            exit(1)
        print("error:", ld.current, "(line", String(ld.line_no) + "):", msg)
        exit(3)
    var ms = Float64(perf_counter_ns() - t0) / 1e6
    var check_ms = Float64(ld.check_ns) / 1e6
    print(
        "accepted",
        ld.decls,
        "declarations in",
        Int(ms),
        "ms (checking",
        Int(check_ms),
        "ms, reading",
        Int(ms - check_ms),
        "ms);",
        k.exprs.size(),
        "expressions",
    )
    if k.nbe_check:
        print(
            "nbe check:", k.nbe_checked, "normal forms,", k.nbe_whnf_checked, "whnf results and",
            k.nbe_type_checked, "types agree;", k.nbe_type_defeq, "more types by defeq;",
            k.nbe_modulo_lets, "only modulo lets;", k.nbe_skipped, "over budget;", k.nbe_declined, "declined",
        )
    for i in range(len(args)):
        if String(args[i]) == "--stats":
            comptime if not STATS:
                print("--stats: counters not compiled in; rebuild with scripts/build.sh -D STATS", file=stderr)
                continue
            print(
                "stats: infer", k.n_infer, "whnf", k.n_whnf, "whnf_core", k.n_whnf_core,
                "defeq", k.n_defeq, "interns", k.exprs.n_intern, "nodes", k.exprs.size(),
                "levels", len(k.levels.kind), "names", len(k.names.kind),
            )
            var settled = String("stats: defeq settled by")
            comptime for b in range(D_COUNT):
                comptime name = DEFEQ_BRANCHES[b]
                settled.write(" ", name, " ", k.defeq_by[b])
            print(settled)
    exit(0)
