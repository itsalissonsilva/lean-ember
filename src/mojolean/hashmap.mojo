"""Flat open-addressing hash maps with integer keys, used for every hot cache.

Linear probing over parallel key/value arrays, power-of-two capacity, at most 50% load.
IntMap reserves the all-ones key as its empty marker. ScratchMap (and GenMap, its UInt64
form) marks empty slots by generation instead, so every key is allowed and clearing is O(1).
Every slot index is masked by `mask` (capacity - 1), so the probes use unsafe_get/unsafe_set;
a -D ASSERT=all build still bounds-checks them.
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
            var slot_key = self.keys.unsafe_get(i)
            if slot_key == k:
                return self.vals.unsafe_get(i)
            if slot_key == Self.EMPTY:
                return EMPTY32
            i = (i + 1) & self.mask

    def contains(self, k: Scalar[Self.dt]) -> Bool:
        var i = self._slot(k)
        while True:
            var slot_key = self.keys.unsafe_get(i)
            if slot_key == k:
                return True
            if slot_key == Self.EMPTY:
                return False
            i = (i + 1) & self.mask

    def put(mut self, k: Scalar[Self.dt], v: UInt32):
        var i = self._slot(k)
        while True:
            var slot_key = self.keys.unsafe_get(i)
            if slot_key == k:
                self.vals.unsafe_set(i, v)
                return
            if slot_key == Self.EMPTY:
                self.keys.unsafe_set(i, k)
                self.vals.unsafe_set(i, v)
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
                while self.keys.unsafe_get(i) != Self.EMPTY:
                    i = (i + 1) & self.mask
                self.keys.unsafe_set(i, k)
                self.vals.unsafe_set(i, old_v[j])

    def clear(mut self):
        if self.mask + 1 > 1 << 16:
            self.keys = List[Scalar[Self.dt]](length=16, fill=Self.EMPTY)
            self.vals = List[UInt32](length=16, fill=0)
            self.mask = 15
        else:
            for i in range(self.mask + 1):
                self.keys.unsafe_set(i, Self.EMPTY)
        self.count = 0


comptime U32Map = IntMap[DType.uint32]
"""UInt32 -> UInt32."""
comptime U64Map = IntMap[DType.uint64]
"""UInt64 -> UInt32."""


struct ScratchMap[dt: DType](Movable):
    """Scalar[dt] -> UInt32 with the API of IntMap, for maps that are emptied very often.

    Each slot carries the generation it was written in; `clear` starts a new generation, so
    older entries count as empty without touching the table. Clearing an IntMap writes every
    slot instead, and the per-declaration caches, cleared before every declaration, grow to
    up to about a million slots. Unlike IntMap, every key is allowed, and the table never
    shrinks: it keeps the largest size it reached.

    The hot methods are inlined because a call copies the fields of a struct this small in and out.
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
        while self.gens.unsafe_get(i) == self.gen:
            if self.keys.unsafe_get(i) == k:
                return self.vals.unsafe_get(i)
            i = (i + 1) & self.mask
        return EMPTY32

    @always_inline
    def contains(self, k: Scalar[Self.dt]) -> Bool:
        var i = self._slot(k)
        while self.gens.unsafe_get(i) == self.gen:
            if self.keys.unsafe_get(i) == k:
                return True
            i = (i + 1) & self.mask
        return False

    @always_inline
    def put(mut self, k: Scalar[Self.dt], v: UInt32):
        var i = self._slot(k)
        while self.gens.unsafe_get(i) == self.gen:
            if self.keys.unsafe_get(i) == k:
                self.vals.unsafe_set(i, v)
                return
            i = (i + 1) & self.mask
        self.keys.unsafe_set(i, k)
        self.vals.unsafe_set(i, v)
        self.gens.unsafe_set(i, self.gen)
        self.count += 1
        if self.count * 2 > self.mask + 1:
            self._grow()

    @no_inline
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
                while self.gens.unsafe_get(i) == self.gen:
                    i = (i + 1) & self.mask
                self.keys.unsafe_set(i, old_k[j])
                self.vals.unsafe_set(i, old_v[j])
                self.gens.unsafe_set(i, self.gen)

    def begin(mut self):
        """Start a new traversal: the same as `clear` (the name used by GenMap callers)."""
        self.clear()

    def clear(mut self):
        if self.gen == 0xFFFFFFFE:
            for i in range(self.mask + 1):
                self.gens.unsafe_set(i, 0)
            self.gen = 0
        self.gen += 1
        self.count = 0


comptime U32Scratch = ScratchMap[DType.uint32]
"""UInt32 -> UInt32, cleared in O(1)."""
comptime U64Scratch = ScratchMap[DType.uint64]
"""UInt64 -> UInt32, cleared in O(1)."""


comptime GenMap = ScratchMap[DType.uint64]
"""A reusable scratch map UInt64 -> UInt32 for the duration of one traversal: `begin()` starts
a new generation in O(1), so a table that grew large once never has to be cleared again."""
