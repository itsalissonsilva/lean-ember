"""Command-line entry point of mojolean.

    mojolean [--engine E] [--jobs N] [--stats] [--] FILE.ndjson

Exit status follows the Lean Kernel Arena: 0 accepted, 1 rejected, 2 declined,
3 internal error.
"""

from std.os.path import getsize
from std.sys import argv, exit, stderr
from std.time import perf_counter_ns
from mojolean.kernel import Kernel
from mojolean.store import NONE
from mojolean.stats import STATS, COUNTERS, DEFEQ_BRANCHES
from mojolean.fast import Engine
from mojolean.loader import Loader, process_line, usual_records, finish, drain
from mojolean.json import Json
from mojolean.procs import WORKERS_SUPPORTED, raise_stack_limit


comptime INPUT_BUFFER_SIZE = 1 << 20
comptime MAX_JOBS = 256
# Init, Std and the first part of Mathlib have an expression every 55 to 58 bytes. Counting on fewer
# keeps the table from being larger than they need.
comptime BYTES_PER_NODE = 64
# This gives a table of 1 GB, enough for Mathlib. It is wasted if a large file has few expressions
# or fails early.
comptime MAX_EXPECTED = 1 << 26


def file_size(path: String) -> Int:
    """The bytes in `path`: 0 for a pipe, or if the name is gone since the file was opened."""
    try:
        return getsize(path)
    except:
        return 0


def run(mut k: Kernel, mut ld: Loader, path: String) raises:
    """Read the export, then check what is still queued. A failure while reading comes after
    the declarations queued before it, so those are checked first (docs/PARALLEL.md)."""
    try:
        var file = open(path, "r")
        if ld.jobs > 1:
            k.exprs.share()
        k.exprs.expect(min(file_size(path) // BYTES_PER_NODE, MAX_EXPECTED))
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
            while True:
                start = usual_records(k, ld, j, start, limit)
                scan = max(scan, start)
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
    except err:
        # A failure while reading comes after the queued declarations, so they are checked
        # first; a failure of one of them is already the verdict.
        if not ld.failed:
            drain(k, ld)
        raise err^
    finish(k, ld)


def usage_error(message: Some[Writable]) -> Never:
    print("error:", message, file=stderr)
    print("Run mojolean --help for usage.", file=stderr)
    exit(3)


def main():
    var args = argv()
    var path = String("")
    var have_path = False
    var options = True
    var show_stats = False
    var jobs = 1
    var expect_jobs = False
    var engine = Engine.FAST
    var expect_engine = False
    for i in range(1, len(args)):
        var arg = String(args[i])
        if expect_jobs:
            expect_jobs = False
            try:
                jobs = Int(arg)
            except:
                usage_error(t"--jobs expects a number from 1 to {MAX_JOBS}, got {arg}")
            if jobs < 1 or jobs > MAX_JOBS:
                usage_error(t"--jobs expects a number from 1 to {MAX_JOBS}, got {arg}")
            comptime if not WORKERS_SUPPORTED:
                if jobs > 1:
                    usage_error("--jobs above 1 needs Linux")
            continue
        if expect_engine:
            expect_engine = False
            if arg == "base":
                engine = .BASE
            elif arg == "fast":
                engine = .FAST
            elif arg == "both":
                engine = .BOTH
            else:
                usage_error(String("--engine expects base, fast or both, got ", arg))
            continue
        if options and (arg == "--help" or arg == "-h"):
            print("usage: mojolean [--engine E] [--jobs N] [--stats] [--] FILE.ndjson")
            print("Check declarations in a Lean 4 NDJSON export.")
            print("  --engine E   fast (default; base checks what it does not accept), base,")
            print("               or both (fails if only fast accepts).")
            print("  --jobs N     Check declarations in N worker processes (default 1: none; Linux).")
            print("  --stats      Print work counters when built with -D STATS.")
            print("  --           Treat subsequent arguments as paths.")
            print("Exit status 0 accepted, 1 rejected, 2 declined, 3 usage or internal error.")
            exit(0)
        if options and arg == "--":
            options = False
            continue
        if options and arg == "--jobs":
            expect_jobs = True
            continue
        if options and arg == "--engine":
            expect_engine = True
            continue
        if options and arg == "--stats":
            show_stats = True
            continue
        if options and arg.startswith("-"):
            usage_error(t"unknown option {arg}")
        if have_path:
            usage_error(t"expected one input file, got an extra argument {arg}")
        path = arg^
        have_path = True
    if expect_jobs:
        usage_error("--jobs expects a number")
    if expect_engine:
        usage_error("--engine expects base, fast or both")
    if not have_path or path == "":
        usage_error("expected an input NDJSON file")

    raise_stack_limit()
    var k = Kernel()
    var ld = Loader()
    ld.jobs = jobs
    ld.engine = engine
    var t0 = perf_counter_ns()
    try:
        run(k, ld, path)
    except e:
        var msg = String(e)
        var status = 3
        var label = String("error:")
        if msg.startswith("DECLINE:"):
            status = 2
            label = "declined:"
        elif msg.startswith("REJECT:"):
            status = 1
            label = "rejected:"
        if ld.line_no == 0:
            print(label, path + ":", msg)
        else:
            var subject = k.name_str(ld.current) if ld.decl_line == ld.line_no and ld.current != NONE else path
            print(label, subject, "(line", String(ld.line_no) + "):", msg)
        exit(status)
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
    if show_stats:
        comptime if STATS:
            print(
                "stats: infer", k.work.of["infer"](), "whnf", k.work.of["whnf"](),
                "whnf_core", k.work.of["whnf_core"](), "defeq", k.work.of["defeq"](),
                "interns", k.exprs.n_intern, "nodes", k.exprs.size(), "levels", len(k.levels.kind),
                "names", len(k.names.kind), "closed_hits", k.work.of["closed_hits"](),
                "rollbacks", ld.rollbacks, "fast", k.work.of["fast"](), "fast_left", k.work.of["fast_left"](),
            )
            var settled = String("stats: defeq settled by")
            comptime for b in range(len(DEFEQ_BRANCHES)):
                comptime name = DEFEQ_BRANCHES[b]
                comptime at = len(COUNTERS) + b
                settled.write(" ", name, " ", k.work.counts[at])
            print(settled)
        else:
            print("--stats requested. Rebuild with scripts/build.sh -D STATS to compile the counters.", file=stderr)
    exit(0)
