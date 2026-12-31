"""Products of very large numbers with a number-theoretic transform.

Two numbers cut into digits of `bits` bits are polynomials at x = 2^bits. Their product is computed
modulo x^n - 1 and modulo the prime P, both too large to change it: n exceeds its degree, and
`digit_bits` keeps its coefficients below P. The arithmetic is exact, with no floating point.
"""

from std.bit import prev_power_of_two

comptime P: UInt64 = 0xFFFFFFFF00000001
"""2^64 - 2^32 + 1. P - 1 is a multiple of 2^32, so there are roots of unity of order 2^k, k <= 32."""

comptime EPSILON: UInt64 = 0xFFFFFFFF
"""2^64 modulo P."""

comptime ROOT: UInt64 = 1753635133440165772
"""A root of unity of order 2^32: 7^((P - 1) / 2^32)."""

comptime BLOCK = 1 << 12
"""Transforms of this size stay in the nearest caches; larger ones are split in two first."""


@always_inline
def _add(a: UInt64, b: UInt64) -> UInt64:
    var gap = P - b
    return a - gap if a >= gap else a + b


@always_inline
def _sub(a: UInt64, b: UInt64) -> UInt64:
    return a - b if a >= b else a + (P - b)


@always_inline
def _mul(a: UInt64, b: UInt64) -> UInt64:
    """The product modulo P, by 2^64 = 2^32 - 1 and 2^96 = -1."""
    var t = UInt128(a) * UInt128(b)
    var low = UInt64(t & 0xFFFFFFFFFFFFFFFF)
    var high = UInt64(t >> 64)
    var top = high >> 32
    var r = low - top
    if low < top:
        r -= EPSILON
    var middle = (high & EPSILON) * EPSILON
    var s = r + middle
    if s < r:
        s += EPSILON
    return s - P if s >= P else s


def _twiddles(half: Int) -> List[UInt64]:
    """w[i] for i < half, where w[0] = 1 and w[2^t + j] = w[j] * z for z of order 2^(t + 2).
    No root has an order over 2^32: a longer transform stops at the check of `roots`."""
    var roots = List[UInt64](length=33, fill=ROOT)  # roots[k] has order 2^k
    for k in range(31, -1, -1):
        roots[k] = _mul(roots[k + 1], roots[k + 1])
    var w = List[UInt64](capacity=half)
    w.append(1)
    var t = 0
    while len(w) < half:
        for j in range(1 << t):
            w.append(_mul(w[j], roots[t + 2]))
        t += 1
    return w^


def _forward(mut x: List[UInt64], w: List[UInt64], start: Int, size: Int, index: Int):
    """Evaluate the `size` coefficients at `start`, a polynomial modulo x^size - w[index]^2, at the
    roots of that modulus: reduce it modulo x^half - w[index] and x^half + w[index], and so on."""
    if size > BLOCK:
        _split(x, w[index], start, size // 2)
        _forward(x, w, start, size // 2, 2 * index)
        _forward(x, w, start + size // 2, size // 2, 2 * index + 1)
        return
    var half = size // 2
    var blocks = 1
    while half > 0:
        for b in range(blocks):
            _split(x, w.unsafe_get(index * blocks + b), start + 2 * half * b, half)
        half //= 2
        blocks *= 2


@always_inline
def _split(mut x: List[UInt64], root: UInt64, start: Int, half: Int):
    for i in range(start, start + half):
        var a = x.unsafe_get(i)
        var b = _mul(x.unsafe_get(i + half), root)
        x.unsafe_set(i, _add(a, b))
        x.unsafe_set(i + half, _sub(a, b))


def _backward(mut x: List[UInt64], w: List[UInt64], start: Int, size: Int, index: Int):
    """Undo `_forward`, but for a factor `size`."""
    if size > BLOCK:
        _backward(x, w, start, size // 2, 2 * index)
        _backward(x, w, start + size // 2, size // 2, 2 * index + 1)
        _join(x, w, index, start, size // 2)
        return
    var half = 1
    var blocks = size // 2
    while blocks > 0:
        for b in range(blocks):
            _join(x, w, index * blocks + b, start + 2 * half * b, half)
        half *= 2
        blocks //= 2


@always_inline
def _join(mut x: List[UInt64], w: List[UInt64], index: Int, start: Int, half: Int):
    # The inverse of w[i] is -w[j], where j mirrors i among the indices with the same highest bit.
    var negated = P - 1
    if index > 0:
        negated = w.unsafe_get(3 * prev_power_of_two(index) - 1 - index)
    for i in range(start, start + half):
        var a = x.unsafe_get(i)
        var b = x.unsafe_get(i + half)
        x.unsafe_set(i, _add(a, b))
        x.unsafe_set(i + half, _mul(_sub(b, a), negated))


def digit_bits(limbs: Int) -> Int:
    """The most bits per digit if the smaller factor has `limbs` limbs. A coefficient adds at most
    one product of two digits for each digit of that factor; it stays below 2^63."""
    var bits = 28
    while (32 * limbs + bits - 1) // bits >= 1 << (63 - 2 * bits):
        bits -= 1
    return bits


def _digits(limbs: List[UInt32], bits: Int, size: Int) -> List[UInt64]:
    """The digits of a number, lowest first, padded with zeros to `size`."""
    var x = List[UInt64](length=size, fill=0)
    var mask = (UInt64(1) << UInt64(bits)) - 1
    var pending: UInt64 = 0
    var have = 0
    var at = 0
    for i in range(len(limbs)):
        pending |= UInt64(limbs.unsafe_get(i)) << UInt64(have)
        have += 32
        while have >= bits:
            x[at] = pending & mask
            at += 1
            pending >>= UInt64(bits)
            have -= bits
    if have > 0:
        x[at] = pending
    return x^


def transform_mul(a: List[UInt32], b: List[UInt32]) -> List[UInt32]:
    """The limbs of the product of two nonzero numbers, maybe with zeros on top."""
    var bits = digit_bits(min(len(a), len(b)))
    var digits = (32 * len(a) + bits - 1) // bits + (32 * len(b) + bits - 1) // bits
    var size = 1
    while size < digits:
        size *= 2
    var w = _twiddles(max(size // 2, 1))
    var x = _digits(a, bits, size)
    _forward(x, w, 0, size, 0)
    if a == b:
        for i in range(size):
            x.unsafe_set(i, _mul(x.unsafe_get(i), x.unsafe_get(i)))
    else:
        var y = _digits(b, bits, size)
        _forward(y, w, 0, size, 0)
        for i in range(size):
            x.unsafe_set(i, _mul(x.unsafe_get(i), y.unsafe_get(i)))
    _backward(x, w, 0, size, 0)
    var scale: UInt64 = 1  # the inverse of `size`: 1 halved once for each factor 2
    var n = size
    while n > 1:
        scale = scale // 2 if scale % 2 == 0 else scale // 2 + P // 2 + 1
        n //= 2
    var limbs = List[UInt32](capacity=len(a) + len(b) + 2)
    var mask = (UInt64(1) << UInt64(bits)) - 1
    var carry: UInt64 = 0
    var pending: UInt64 = 0
    var have = 0
    for i in range(digits):  # the coefficients above are zero
        carry += _mul(x.unsafe_get(i), scale)
        pending |= (carry & mask) << UInt64(have)
        carry >>= UInt64(bits)
        have += bits
        if have >= 32:
            limbs.append(UInt32(pending & 0xFFFFFFFF))
            pending >>= 32
            have -= 32
    if have > 0:
        limbs.append(UInt32(pending))
    return limbs^
