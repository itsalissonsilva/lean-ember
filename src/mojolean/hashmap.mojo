"""Flat open-addressing hash maps with integer keys, used for every hot cache.

Linear probing over parallel key/value arrays, power-of-two capacity, at most 50% load.
The all-ones key is reserved as the empty marker.
"""

from std.collections import List

comptime EMPTY32: UInt32 = 0xFFFFFFFF
comptime EMPTY64: UInt64 = 0xFFFFFFFFFFFFFFFF


@always_inline
def _h64(k: UInt64) -> UInt64:
    var h = k * 0x9E3779B97F4A7C15
    return h ^ (h >> 29)


struct U32Map(Movable):
    """UInt32 -> UInt32. `get` returns EMPTY32 for absent keys."""

    var keys: List[UInt32]
    var vals: List[UInt32]
    var mask: Int
    var count: Int

    def __init__(out self, cap: Int = 16):
        var c = 16
        while c < cap:
            c *= 2
        self.keys = List[UInt32](length=c, fill=EMPTY32)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        self.count = 0

    @always_inline
    def get(self, k: UInt32) -> UInt32:
        var i = Int(_h64(UInt64(k))) & self.mask
        while True:
            var kk = self.keys[i]
            if kk == k:
                return self.vals[i]
            if kk == EMPTY32:
                return EMPTY32
            i = (i + 1) & self.mask

    def contains(self, k: UInt32) -> Bool:
        return self.get(k) != EMPTY32

    def put(mut self, k: UInt32, v: UInt32):
        var i = Int(_h64(UInt64(k))) & self.mask
        while True:
            var kk = self.keys[i]
            if kk == k:
                self.vals[i] = v
                return
            if kk == EMPTY32:
                self.keys[i] = k
                self.vals[i] = v
                self.count += 1
                if self.count * 2 > self.mask + 1:
                    self._grow()
                return
            i = (i + 1) & self.mask

    def _grow(mut self):
        var old_k = self.keys^
        var old_v = self.vals^
        var c = (self.mask + 1) * 2
        self.keys = List[UInt32](length=c, fill=EMPTY32)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        for j in range(len(old_k)):
            var k = old_k[j]
            if k != EMPTY32:
                var i = Int(_h64(UInt64(k))) & self.mask
                while self.keys[i] != EMPTY32:
                    i = (i + 1) & self.mask
                self.keys[i] = k
                self.vals[i] = old_v[j]

    def clear(mut self):
        if self.mask + 1 > 1 << 16:
            self.keys = List[UInt32](length=16, fill=EMPTY32)
            self.vals = List[UInt32](length=16, fill=0)
            self.mask = 15
        else:
            for i in range(self.mask + 1):
                self.keys[i] = EMPTY32
        self.count = 0


struct GenMap(Movable):
    """A reusable scratch map UInt64 -> UInt32 for the duration of one traversal.

    `begin()` starts a new generation in O(1): entries stamped with an older generation
    count as empty, so a table that grew large once never has to be cleared again.
    """

    var keys: List[UInt64]
    var vals: List[UInt32]
    var gens: List[UInt32]
    var gen: UInt32
    var mask: Int
    var count: Int

    def __init__(out self):
        self.keys = List[UInt64](length=64, fill=0)
        self.vals = List[UInt32](length=64, fill=0)
        self.gens = List[UInt32](length=64, fill=0)
        self.gen = 1
        self.mask = 63
        self.count = 0

    def begin(mut self):
        if self.gen == 0xFFFFFFFE:
            for i in range(self.mask + 1):
                self.gens[i] = 0
            self.gen = 0
        self.gen += 1
        self.count = 0

    @always_inline
    def get(self, k: UInt64) -> UInt32:
        var i = Int(_h64(k)) & self.mask
        while self.gens[i] == self.gen:
            if self.keys[i] == k:
                return self.vals[i]
            i = (i + 1) & self.mask
        return EMPTY32

    def put(mut self, k: UInt64, v: UInt32):
        var i = Int(_h64(k)) & self.mask
        while self.gens[i] == self.gen:
            if self.keys[i] == k:
                self.vals[i] = v
                return
            i = (i + 1) & self.mask
        self.keys[i] = k
        self.vals[i] = v
        self.gens[i] = self.gen
        self.count += 1
        if self.count * 2 > self.mask + 1:
            self._grow()

    def _grow(mut self):
        var old_k = self.keys^
        var old_v = self.vals^
        var old_g = self.gens^
        var c = (self.mask + 1) * 2
        self.keys = List[UInt64](length=c, fill=0)
        self.vals = List[UInt32](length=c, fill=0)
        self.gens = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        for j in range(len(old_k)):
            if old_g[j] == self.gen:
                var i = Int(_h64(old_k[j])) & self.mask
                while self.gens[i] == self.gen:
                    i = (i + 1) & self.mask
                self.keys[i] = old_k[j]
                self.vals[i] = old_v[j]
                self.gens[i] = self.gen


struct U64Map(Movable):
    """UInt64 -> UInt32. `get` returns EMPTY32 for absent keys."""

    var keys: List[UInt64]
    var vals: List[UInt32]
    var mask: Int
    var count: Int

    def __init__(out self, cap: Int = 16):
        var c = 16
        while c < cap:
            c *= 2
        self.keys = List[UInt64](length=c, fill=EMPTY64)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        self.count = 0

    @always_inline
    def get(self, k: UInt64) -> UInt32:
        var i = Int(_h64(k)) & self.mask
        while True:
            var kk = self.keys[i]
            if kk == k:
                return self.vals[i]
            if kk == EMPTY64:
                return EMPTY32
            i = (i + 1) & self.mask

    def contains(self, k: UInt64) -> Bool:
        var i = Int(_h64(k)) & self.mask
        while True:
            var kk = self.keys[i]
            if kk == k:
                return True
            if kk == EMPTY64:
                return False
            i = (i + 1) & self.mask

    def put(mut self, k: UInt64, v: UInt32):
        var i = Int(_h64(k)) & self.mask
        while True:
            var kk = self.keys[i]
            if kk == k:
                self.vals[i] = v
                return
            if kk == EMPTY64:
                self.keys[i] = k
                self.vals[i] = v
                self.count += 1
                if self.count * 2 > self.mask + 1:
                    self._grow()
                return
            i = (i + 1) & self.mask

    def _grow(mut self):
        var old_k = self.keys^
        var old_v = self.vals^
        var c = (self.mask + 1) * 2
        self.keys = List[UInt64](length=c, fill=EMPTY64)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        for j in range(len(old_k)):
            var k = old_k[j]
            if k != EMPTY64:
                var i = Int(_h64(k)) & self.mask
                while self.keys[i] != EMPTY64:
                    i = (i + 1) & self.mask
                self.keys[i] = k
                self.vals[i] = old_v[j]

    def clear(mut self):
        if self.mask + 1 > 1 << 16:
            self.keys = List[UInt64](length=16, fill=EMPTY64)
            self.vals = List[UInt32](length=16, fill=0)
            self.mask = 15
        else:
            for i in range(self.mask + 1):
                self.keys[i] = EMPTY64
        self.count = 0
