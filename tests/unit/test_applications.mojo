"""Applications are equal only if their heads and all their arguments are.

There are enough of them with one head for some to have the same 32-bit tag, so that only comparing
their arguments tells them apart.
"""

from mojolean.values import ValueStore


def main() raises:
    var v = ValueStore()
    var x = List[UInt32]()
    for i in range(1000):
        x.append(v.nat(UInt32(i)))
    var f = x[0]
    var ids = List[UInt32]()
    for again in range(2):
        for i in range(500_000):
            var app = v.app(v.app(f, x[i // 1000]), x[i % 1000])
            if v.ga(app) != f or v.nargs(app) != 2 or v.arg(app, 0) != x[i // 1000] or v.arg(app, 1) != x[i % 1000]:
                raise Error("an application got the id of another")
            if again == 0:
                ids.append(app)
            elif app != ids[i]:
                raise Error("an application got a second id")
    print("ok applications:", len(ids))
