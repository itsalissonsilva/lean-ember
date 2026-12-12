"""Flat open-addressing hash maps with integer keys, used for every hot cache.

Linear probing over parallel key/value arrays, power-of-two capacity, at most 50% load.
The all-ones key is reserved as the empty marker.
"""

comptime EMPTY32: UInt32 = 0xFFFFFFFF


@always_inline
def _h64(k: UInt64) -> UInt64:
    var h = k * 0x9E3779B97F4A7C15
    return h ^ (h >> 29)


struct IntMap[dt: DType](Movable):
    """Scalar[dt] -> UInt32. `get` returns EMPTY32 for absent keys; the all-ones key is reserved."""

    comptime EMPTY: Scalar[Self.dt] = ~Scalar[Self.dt](0)

    var keys: List[Scalar[Self.dt]]
    var vals: List[UInt32]
    var mask: Int
    var count: Int

    def __init__(out self, cap: Int = 16):
        var c = 16
        while c < cap:
            c *= 2
        self.keys = List[Scalar[Self.dt]](length=c, fill=Self.EMPTY)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        self.count = 0

    @always_inline
    def _slot(self, k: Scalar[Self.dt]) -> Int:
        return Int(_h64(k.cast[DType.uint64]())) & self.mask

    @always_inline
    def get(self, k: Scalar[Self.dt]) -> UInt32:
        var i = self._slot(k)
        while True:
            var slot_key = self.keys[i]
            if slot_key == k:
                return self.vals[i]
            if slot_key == Self.EMPTY:
                return EMPTY32
            i = (i + 1) & self.mask

    def contains(self, k: Scalar[Self.dt]) -> Bool:
        var i = self._slot(k)
        while True:
            var slot_key = self.keys[i]
            if slot_key == k:
                return True
            if slot_key == Self.EMPTY:
                return False
            i = (i + 1) & self.mask

    def put(mut self, k: Scalar[Self.dt], v: UInt32):
        var i = self._slot(k)
        while True:
            var slot_key = self.keys[i]
            if slot_key == k:
                self.vals[i] = v
                return
            if slot_key == Self.EMPTY:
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
        self.keys = List[Scalar[Self.dt]](length=c, fill=Self.EMPTY)
        self.vals = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        for j in range(len(old_k)):
            var k = old_k[j]
            if k != Self.EMPTY:
                var i = self._slot(k)
                while self.keys[i] != Self.EMPTY:
                    i = (i + 1) & self.mask
                self.keys[i] = k
                self.vals[i] = old_v[j]

    def clear(mut self):
        if self.mask + 1 > 1 << 16:
            self.keys = List[Scalar[Self.dt]](length=16, fill=Self.EMPTY)
            self.vals = List[UInt32](length=16, fill=0)
            self.mask = 15
        else:
            for i in range(self.mask + 1):
                self.keys[i] = Self.EMPTY
        self.count = 0


comptime U32Map = IntMap[DType.uint32]
"""UInt32 -> UInt32."""
comptime U64Map = IntMap[DType.uint64]
"""UInt64 -> UInt32."""


struct ScratchMap[dt: DType](Movable):
    """An IntMap whose `clear` is O(1), for caches that are emptied very often.

    Each slot carries the generation it was written in; `clear` starts a new generation, so
    older entries count as empty without touching the table (as in GenMap). The per-
    declaration caches are cleared once per declaration, and clearing an IntMap writes every
    slot of a table that may have grown to tens of thousands of slots.
    """

    var keys: List[Scalar[Self.dt]]
    var vals: List[UInt32]
    var gens: List[UInt32]
    var gen: UInt32
    var mask: Int
    var count: Int

    def __init__(out self):
        self.keys = List[Scalar[Self.dt]](length=16, fill=0)
        self.vals = List[UInt32](length=16, fill=0)
        self.gens = List[UInt32](length=16, fill=0)
        self.gen = 1
        self.mask = 15
        self.count = 0

    @always_inline
    def _slot(self, k: Scalar[Self.dt]) -> Int:
        return Int(_h64(k.cast[DType.uint64]())) & self.mask

    @always_inline
    def get(self, k: Scalar[Self.dt]) -> UInt32:
        var i = self._slot(k)
        while self.gens[i] == self.gen:
            if self.keys[i] == k:
                return self.vals[i]
            i = (i + 1) & self.mask
        return EMPTY32

    def contains(self, k: Scalar[Self.dt]) -> Bool:
        var i = self._slot(k)
        while self.gens[i] == self.gen:
            if self.keys[i] == k:
                return True
            i = (i + 1) & self.mask
        return False

    def put(mut self, k: Scalar[Self.dt], v: UInt32):
        var i = self._slot(k)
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
        self.keys = List[Scalar[Self.dt]](length=c, fill=0)
        self.vals = List[UInt32](length=c, fill=0)
        self.gens = List[UInt32](length=c, fill=0)
        self.mask = c - 1
        for j in range(len(old_k)):
            if old_g[j] == self.gen:
                var i = self._slot(old_k[j])
                while self.gens[i] == self.gen:
                    i = (i + 1) & self.mask
                self.keys[i] = old_k[j]
                self.vals[i] = old_v[j]
                self.gens[i] = self.gen

    def clear(mut self):
        if self.gen == 0xFFFFFFFE:
            for i in range(self.mask + 1):
                self.gens[i] = 0
            self.gen = 0
        self.gen += 1
        self.count = 0


comptime U32Scratch = ScratchMap[DType.uint32]
"""UInt32 -> UInt32, cleared in O(1)."""
comptime U64Scratch = ScratchMap[DType.uint64]
"""UInt64 -> UInt32, cleared in O(1)."""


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
