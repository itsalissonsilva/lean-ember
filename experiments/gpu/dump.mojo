"""Usage: dump EXPORT OUT. Check an export and write its expression nodes, four UInt32 each (kind, a, b,
c), in id order. Built with the checker's own Mojo version."""

from std.sys import argv
from main import run
from mojolean.kernel import Kernel
from mojolean.loader import Loader


def main() raises:
    var k = Kernel()
    var ld = Loader()
    run(k, ld, String(argv()[1]))
    var n = k.exprs.size()
    var rows = List[UInt32](capacity=4 * n)
    for i in range(n):
        rows.append(UInt32(k.exprs.kind[i]))
        rows.append(k.exprs.a[i])
        rows.append(k.exprs.b[i])
        rows.append(k.exprs.c[i])
    with open(String(argv()[2]), "w") as f:
        f.write_bytes(Span(unsafe_ptr=rows.unsafe_ptr().unsafe_bitcast[UInt8](), length=16 * n))
    print(n, "nodes")
