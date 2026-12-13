"""Randomized test of ScratchMap against a Dict.

Puts (keys 0 and all-ones included), then get, contains and count, then clear. Halfway
through, the generation is moved near its wrap point so that the wrap path in clear runs.
Run: mojo run -I src tests/unit/test_scratchmap.mojo
"""

from mojolean.hashmap import ScratchMap, EMPTY32
from std.random import random_ui64, seed

def check[dt: DType](rounds: Int) raises:
    var m = ScratchMap[dt]()
    var refm = Dict[UInt64, UInt32]()
    var ones = ~Scalar[dt](0)
    for r in range(rounds):
        if r == rounds // 2:
            m.gen = 0xFFFFFFFC  # the wrap path in clear runs within the next clears
        var n = Int(random_ui64(0, 3000))
        var span = random_ui64(1, 5000)
        for _ in range(n):
            var kk = random_ui64(0, span)
            var k: Scalar[dt]
            if kk == 0: k = 0
            elif kk == 1: k = ones
            else: k = Scalar[dt](kk)
            var v = UInt32(random_ui64(0, 1000000))
            m.put(k, v)
            refm[UInt64(k.cast[DType.uint64]())] = v
        if m.count != len(refm):
            raise Error("count mismatch " + String(m.count) + " " + String(len(refm)))
        for item in refm.items():
            var k = item.key.cast[dt]()
            if m.get(k) != item.value or not m.contains(k):
                raise Error("lookup mismatch")
        for _ in range(200):
            var kk = random_ui64(0, 1 << 40)
            var k = Scalar[dt](kk)
            var present = UInt64(k.cast[DType.uint64]()) in refm
            if m.contains(k) != present:
                raise Error("contains mismatch")
        m.clear()
        refm = Dict[UInt64, UInt32]()
        if m.contains(0) or m.contains(ones) or m.get(5) != EMPTY32:
            raise Error("not empty after clear")
    print("ok", dt, "gen", m.gen, "cap", m.mask + 1)

def main() raises:
    seed(42)
    check[DType.uint32](400)
    check[DType.uint64](400)
