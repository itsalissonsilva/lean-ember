"""Flat open-addressing hash maps with integer keys, used for every hot cache.

Linear probing over parallel key/value arrays, power-of-two capacity, at most 50% load.
IntMap reserves the all-ones key as its empty marker. ScratchMap marks empty slots by
generation instead, so every key is allowed and clearing is O(1).
Every slot index is masked by `mask` (capacity - 1), so the probes use unsafe_get/unsafe_set;
a -D ASSERT=all build still bounds-checks them.
"""

from mojolean.pages import filled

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
        self.keys = filled(c, Self.EMPTY)
        self.vals = filled(c, UInt32(0))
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


@fieldwise_init
struct ScratchSlot(TrivialRegisterPassable):
    """A slot of a ScratchMap, in 16 bytes so that a lookup reads one cache line."""

    var key: UInt64
    var val: UInt32
    var gen: UInt32  # the generation it was written in


struct ScratchMap[dt: DType](Movable):
    """Scalar[dt] -> UInt32 with the API of IntMap, for maps that are emptied very often.

    Each slot carries the generation it was written in; `clear` starts a new generation, so
    older entries count as empty without touching the table. Clearing an IntMap writes every
    slot instead, and the per-declaration caches, cleared before every declaration, grow to
    up to about a million slots. Unlike IntMap, every key is allowed, and the table never
    shrinks: it keeps the largest size it reached.

    The hot methods are inlined because a call copies the fields of a struct this small in and out.
    """

    var slots: List[ScratchSlot]
    var gen: UInt32
    var mask: Int
    var count: Int

    def __init__(out self):
        self.slots = List[ScratchSlot](length=16, fill=ScratchSlot(0, 0, 0))
        self.gen = 1
        self.mask = 15
        self.count = 0

    @always_inline
    def _find(self, k: UInt64) -> Int:
        """The slot of `k`, or the empty one where it would go."""
        var i = Int(_h64(k)) & self.mask
        while True:
            ref s = self.slots.unsafe_get(i)
            if s.gen != self.gen or s.key == k:
                return i
            i = (i + 1) & self.mask

    @always_inline
    def get(self, k: Scalar[Self.dt]) -> UInt32:
        ref s = self.slots.unsafe_get(self._find(k.cast[DType.uint64]()))
        return s.val if s.gen == self.gen else EMPTY32

    @always_inline
    def contains(self, k: Scalar[Self.dt]) -> Bool:
        return self.slots.unsafe_get(self._find(k.cast[DType.uint64]())).gen == self.gen

    @always_inline
    def put(mut self, k: Scalar[Self.dt], v: UInt32):
        var key = k.cast[DType.uint64]()
        var i = self._find(key)
        var new = self.slots.unsafe_get(i).gen != self.gen
        self.slots.unsafe_set(i, ScratchSlot(key, v, self.gen))
        if new:
            self.count += 1
            if self.count * 2 > self.mask + 1:
                self._grow()

    @no_inline
    def _grow(mut self):
        var old = self.slots^
        var c = (self.mask + 1) * 2
        self.slots = filled(c, ScratchSlot(0, 0, 0))
        self.mask = c - 1
        for j in range(len(old)):
            if old[j].gen == self.gen:
                self.slots.unsafe_set(self._find(old[j].key), old[j])

    def clear(mut self):
        if self.gen == 0xFFFFFFFE:
            for i in range(self.mask + 1):
                self.slots.unsafe_get(i).gen = 0
            self.gen = 0
        self.gen += 1
        self.count = 0


comptime U32Scratch = ScratchMap[DType.uint32]
"""UInt32 -> UInt32, cleared in O(1)."""
comptime U64Scratch = ScratchMap[DType.uint64]
"""UInt64 -> UInt32, cleared in O(1)."""


# ---------------------------------------------------------------------------
# tables of ids: a slot has 32 bits of the hash of a record, its tag, and its id in another list
# ---------------------------------------------------------------------------

comptime EMPTY_SLOT: UInt64 = 0xFFFFFFFFFFFFFFFF
"""No record has id EMPTY32, so no slot with one is this."""


@always_inline
def slot_of(tag: UInt32, id: UInt32) -> UInt64:
    return UInt64(tag) << 32 | UInt64(id)


@always_inline
def slot_tag(s: UInt64) -> UInt32:
    return (s >> 32).cast[DType.uint32]()


@always_inline
def slot_id(s: UInt64) -> UInt32:
    return s.cast[DType.uint32]()


@no_inline
def grown(old: List[UInt64]) -> List[UInt64]:
    """A table twice as large with the same slots, each in the first free place from its tag on."""
    var slots = filled(len(old) * 2, EMPTY_SLOT)
    var mask = len(slots) - 1
    for j in range(len(old)):
        var s = old.unsafe_get(j)
        if s != EMPTY_SLOT:
            var i = Int(slot_tag(s)) & mask
            while slots.unsafe_get(i) != EMPTY_SLOT:
                i = (i + 1) & mask
            slots.unsafe_set(i, s)
    return slots^
