"""Command-line entry point of mojolean.

    mojolean FILE.ndjson

Exit status follows the Lean Kernel Arena: 0 accepted, 1 rejected, 2 declined,
3 internal error.
"""

from std.sys import argv, exit
from std.time import perf_counter_ns
from mojolean.kernel import Kernel
from mojolean.loader import Loader, process_line, finish
from mojolean.json import Json


def run(mut k: Kernel, mut ld: Loader, path: String) raises:
    var j = Json(open(path, "r").read_bytes())
    var start = 0
    var n = j.size()
    while start < n:
        var end = j.line_end(start)
        ld.line_no += 1
        if end > start:
            process_line(k, ld, j, start, end)
        start = end + 1
    finish(k, ld)


def main():
    var args = argv()
    if len(args) < 2:
        print("usage: mojolean FILE.ndjson")
        exit(3)
    var path = String(args[1])
    var k = Kernel()
    var ld = Loader()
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
    for i in range(len(args)):
        if String(args[i]) == "--stats":
            print(
                "stats: infer", k.n_infer, "whnf", k.n_whnf, "whnf_core", k.n_whnf_core,
                "defeq", k.n_defeq, "interns", k.exprs.n_intern, "nodes", k.exprs.size(),
                "levels", len(k.levels.kind), "names", len(k.names.kind),
            )
    exit(0)
