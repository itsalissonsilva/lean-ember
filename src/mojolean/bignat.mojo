"""Arbitrary-precision natural numbers for Lean's `Nat` literal extension.

Representation: little-endian base-2^32 limbs with no leading zero limbs, so
zero is the empty list and equal values have equal limb lists. All operations
return fresh values. The algorithms are textbook (schoolbook and Karatsuba
multiplication, a transform for the largest numbers in transform.mojo, Knuth
algorithm D for division); they are part of the trusted base and are tested
against Python integers in tests/unit/test_bignat.py.
"""

from std.sys import get_defined_int

from mojolean.json import char
from mojolean.transform import transform_mul


@fieldwise_init
struct BigNat(Copyable, Movable):
    var limbs: List[UInt32]

    @staticmethod
    def zero() -> BigNat:
        return BigNat(List[UInt32]())

    @staticmethod
    def from_u64(v: UInt64) -> BigNat:
        var limbs = List[UInt32]()
        if v != 0:
            limbs.append(UInt32(v & 0xFFFFFFFF))
            var hi = UInt32(v >> 32)
            if hi != 0:
                limbs.append(hi)
        return BigNat(limbs^)

    def is_zero(self) -> Bool:
        return len(self.limbs) == 0

    def fits_u64(self) -> Bool:
        return len(self.limbs) <= 2

    def to_u64(self) -> UInt64:
        """Low 64 bits (exact when fits_u64())."""
        var r: UInt64 = 0
        if len(self.limbs) > 0:
            r = UInt64(self.limbs[0])
        if len(self.limbs) > 1:
            r |= UInt64(self.limbs[1]) << 32
        return r

    def bit_length(self) -> Int:
        var n = len(self.limbs)
        if n == 0:
            return 0
        var top = self.limbs[n - 1]
        var bits = 0
        while top != 0:
            bits += 1
            top >>= 1
        return (n - 1) * 32 + bits

    def hash(self) -> UInt64:
        var h: UInt64 = 0x9E3779B97F4A7C15
        for i in range(len(self.limbs)):
            h = (h ^ UInt64(self.limbs[i])) * 0x100000001B3
            h ^= h >> 29
        return h

    def eq(self, other: BigNat) -> Bool:
        if len(self.limbs) != len(other.limbs):
            return False
        for i in range(len(self.limbs)):
            if self.limbs[i] != other.limbs[i]:
                return False
        return True


def _trim(mut limbs: List[UInt32]):
    while len(limbs) > 0 and limbs[len(limbs) - 1] == 0:
        _ = limbs.pop()


def nat_cmp(a: BigNat, b: BigNat) -> Int:
    var na = len(a.limbs)
    var nb = len(b.limbs)
    if na != nb:
        return -1 if na < nb else 1
    var i = na - 1
    while i >= 0:
        if a.limbs[i] != b.limbs[i]:
            return -1 if a.limbs[i] < b.limbs[i] else 1
        i -= 1
    return 0


def nat_add(a: BigNat, b: BigNat) -> BigNat:
    var n = max(len(a.limbs), len(b.limbs))
    var r = List[UInt32](capacity=n + 1)
    var carry: UInt64 = 0
    for i in range(n):
        var s = carry
        if i < len(a.limbs):
            s += UInt64(a.limbs[i])
        if i < len(b.limbs):
            s += UInt64(b.limbs[i])
        r.append(UInt32(s & 0xFFFFFFFF))
        carry = s >> 32
    if carry != 0:
        r.append(UInt32(carry))
    return BigNat(r^)


def nat_sub(a: BigNat, b: BigNat) -> BigNat:
    """Truncated subtraction: max(a - b, 0), as Lean's `Nat.sub`."""
    if nat_cmp(a, b) <= 0:
        return BigNat.zero()
    var r = List[UInt32](capacity=len(a.limbs))
    var borrow: Int64 = 0
    for i in range(len(a.limbs)):
        var d = Int64(a.limbs[i]) - borrow
        if i < len(b.limbs):
            d -= Int64(b.limbs[i])
        if d < 0:
            d += 0x100000000
            borrow = 1
        else:
            borrow = 0
        r.append(UInt32(d))
    _trim(r)
    return BigNat(r^)


comptime KARATSUBA_LIMBS = 256
"""The size of the smaller factor from which Karatsuba's method is faster, if they
are of similar size."""


comptime TRANSFORM_LIMBS = get_defined_int["TRANSFORM_LIMBS", 2500]()
"""The size of the smaller factor from which a transform is faster."""


def nat_mul(a: BigNat, b: BigNat) -> BigNat:
    var smaller = min(len(a.limbs), len(b.limbs))
    if smaller < KARATSUBA_LIMBS:
        return _mul_schoolbook(a, b)
    if smaller >= TRANSFORM_LIMBS:
        var zeros_a = _low_zeros(a)
        var zeros_b = _low_zeros(b)
        if zeros_a + zeros_b > 0:  # common in powers of two
            var product = nat_mul(_limbs(a, zeros_a, len(a.limbs)), _limbs(b, zeros_b, len(b.limbs)))
            return nat_shl(product, 32 * (zeros_a + zeros_b))
        var limbs = transform_mul(a.limbs, b.limbs)
        _trim(limbs)
        return BigNat(limbs^)
    # With a = a1 * B + a0 and b = b1 * B + b0, where B = 2^(32 * half), the middle term
    # a1 * b0 + a0 * b1 is (a0 + a1) * (b0 + b1) - a0 * b0 - a1 * b1: three products, not four.
    var half = max(len(a.limbs), len(b.limbs)) // 2
    var a0 = _limbs(a, 0, half)
    var a1 = _limbs(a, half, len(a.limbs))
    var b0 = _limbs(b, 0, half)
    var b1 = _limbs(b, half, len(b.limbs))
    if a0.is_zero():  # common in powers of two
        return nat_shl(nat_mul(a1, b), 32 * half)
    if b0.is_zero():
        return nat_shl(nat_mul(a, b1), 32 * half)
    var low = nat_mul(a0, b0)
    var high = nat_mul(a1, b1)
    var middle = nat_sub(nat_sub(nat_mul(nat_add(a0, a1), nat_add(b0, b1)), low), high)
    return nat_add(nat_add(low, nat_shl(middle, 32 * half)), nat_shl(high, 64 * half))


def _low_zeros(a: BigNat) -> Int:
    """How many limbs of `a`, not zero, are zero below the lowest one that is not."""
    var n = 0
    while a.limbs[n] == 0:
        n += 1
    return n


def _limbs(a: BigNat, start: Int, end: Int) -> BigNat:
    """The number that the limbs of `a` from `start` to `end` form."""
    var r = List[UInt32]()
    for i in range(start, min(end, len(a.limbs))):
        r.append(a.limbs[i])
    _trim(r)
    return BigNat(r^)


def _mul_schoolbook(a: BigNat, b: BigNat) -> BigNat:
    """The product, 64 bits of each factor at a time."""
    if a.fits_u64() and b.fits_u64():
        var t = UInt128(a.to_u64()) * UInt128(b.to_u64())
        var small: List[UInt32] = [
            UInt32(t & 0xFFFFFFFF),
            UInt32((t >> 32) & 0xFFFFFFFF),
            UInt32((t >> 64) & 0xFFFFFFFF),
            UInt32(t >> 96),
        ]
        _trim(small)
        return BigNat(small^)
    var x = _pairs(a)
    var y = _pairs(b)
    var r = List[UInt64](length=len(x) + len(y), fill=0)
    for i in range(len(x)):
        if x.unsafe_get(i) == 0:  # common in powers of two
            continue
        var carry: UInt64 = 0
        var xi = UInt128(x.unsafe_get(i))
        for j in range(len(y)):
            # At most (2^64 - 1)^2 + 2 * (2^64 - 1) = 2^128 - 1.
            var t = xi * UInt128(y.unsafe_get(j)) + UInt128(r.unsafe_get(i + j)) + UInt128(carry)
            r.unsafe_set(i + j, UInt64(t & 0xFFFFFFFFFFFFFFFF))
            carry = UInt64(t >> 64)
        r.unsafe_set(i + len(y), carry)
    var limbs = List[UInt32](capacity=2 * len(r))
    for v in r:
        limbs.append(UInt32(v & 0xFFFFFFFF))
        limbs.append(UInt32(v >> 32))
    _trim(limbs)
    return BigNat(limbs^)


def _pairs(a: BigNat) -> List[UInt64]:
    """The limbs of `a` two by two."""
    var r = List[UInt64](capacity=(len(a.limbs) + 1) // 2)
    for i in range(0, len(a.limbs), 2):
        var high = UInt64(a.limbs[i + 1]) if i + 1 < len(a.limbs) else 0
        r.append((high << 32) | UInt64(a.limbs[i]))
    return r^


def _mul_small_add(mut limbs: List[UInt32], m: UInt32, add: UInt32):
    var carry = UInt64(add)
    for i in range(len(limbs)):
        var t = UInt64(limbs[i]) * UInt64(m) + carry
        limbs[i] = UInt32(t & 0xFFFFFFFF)
        carry = t >> 32
    if carry != 0:
        limbs.append(UInt32(carry))


def _divmod_small(a: BigNat, d: UInt32) -> Tuple[BigNat, UInt32]:
    var q = List[UInt32](length=len(a.limbs), fill=0)
    var rem: UInt64 = 0
    var i = len(a.limbs) - 1
    while i >= 0:
        var cur = (rem << 32) | UInt64(a.limbs[i])
        q[i] = UInt32(cur // UInt64(d))
        rem = cur % UInt64(d)
        i -= 1
    _trim(q)
    return (BigNat(q^), UInt32(rem))


def nat_shl(a: BigNat, s: Int) -> BigNat:
    if a.is_zero() or s == 0:
        return a.copy()
    var words = s // 32
    var bits = s % 32
    var r = List[UInt32](length=words, fill=0)
    if bits == 0:
        for i in range(len(a.limbs)):
            r.append(a.limbs[i])
    else:
        var carry: UInt32 = 0
        for i in range(len(a.limbs)):
            var v = a.limbs[i]
            r.append((v << UInt32(bits)) | carry)
            carry = v >> UInt32(32 - bits)
        if carry != 0:
            r.append(carry)
    _trim(r)
    return BigNat(r^)


def nat_shr(a: BigNat, s: Int) -> BigNat:
    var words = s // 32
    var bits = s % 32
    if words >= len(a.limbs):
        return BigNat.zero()
    var n = len(a.limbs) - words
    var r = List[UInt32](length=n, fill=0)
    for i in range(n):
        var lo = a.limbs[i + words]
        var v = lo >> UInt32(bits) if bits > 0 else lo
        if bits > 0 and i + words + 1 < len(a.limbs):
            v |= a.limbs[i + words + 1] << UInt32(32 - bits)
        r[i] = v
    _trim(r)
    return BigNat(r^)


def nat_divmod(a: BigNat, b: BigNat) -> Tuple[BigNat, BigNat]:
    """Euclidean division; division by zero yields (0, a) as in Lean."""
    if b.is_zero():
        return (BigNat.zero(), a.copy())
    if nat_cmp(a, b) < 0:
        return (BigNat.zero(), a.copy())
    if len(b.limbs) == 1:
        var qr = _divmod_small(a, b.limbs[0])
        return (qr[0].copy(), BigNat.from_u64(UInt64(qr[1])))
    # Knuth, TAOCP vol. 2, 4.3.1, algorithm D.
    var top = b.limbs[len(b.limbs) - 1]
    var shift = 0
    while (top & 0x80000000) == 0:
        top <<= 1
        shift += 1
    var v = nat_shl(b, shift)
    var u_big = nat_shl(a, shift)
    var u = u_big.limbs.copy()
    if len(u) == len(a.limbs):
        u.append(0)
    if len(u) < len(a.limbs) + 1:
        u.append(0)
    var n = len(v.limbs)
    var m = len(u) - n - 1
    var q = List[UInt32](length=m + 1, fill=0)
    var vtop = UInt64(v.limbs[n - 1])
    var vnext = UInt64(v.limbs[n - 2])
    var j = m
    while j >= 0:
        var num = (UInt64(u[j + n]) << 32) | UInt64(u[j + n - 1])
        var qhat = num // vtop
        var rhat = num % vtop
        while qhat >= 0x100000000 or qhat * vnext > ((rhat << 32) | UInt64(u[j + n - 2])):
            qhat -= 1
            rhat += vtop
            if rhat >= 0x100000000:
                break
        # multiply and subtract
        var borrow: Int64 = 0
        var carry: UInt64 = 0
        for i in range(n):
            var p = qhat * UInt64(v.limbs[i]) + carry
            carry = p >> 32
            var t = Int64(u[i + j]) - borrow - Int64(p & 0xFFFFFFFF)
            if t < 0:
                t += 0x100000000
                borrow = 1
            else:
                borrow = 0
            u[i + j] = UInt32(t)
        var t2 = Int64(u[j + n]) - borrow - Int64(carry)
        if t2 < 0:
            u[j + n] = UInt32(t2 + 0x100000000)
            # add back
            qhat -= 1
            var c2: UInt64 = 0
            for i in range(n):
                var s = UInt64(u[i + j]) + UInt64(v.limbs[i]) + c2
                u[i + j] = UInt32(s & 0xFFFFFFFF)
                c2 = s >> 32
            u[j + n] = UInt32((UInt64(u[j + n]) + c2) & 0xFFFFFFFF)
        else:
            u[j + n] = UInt32(t2)
        q[j] = UInt32(qhat)
        j -= 1
    _trim(q)
    var rem_limbs = List[UInt32](capacity=n)
    for i in range(n):
        rem_limbs.append(u[i])
    _trim(rem_limbs)
    var rem = nat_shr(BigNat(rem_limbs^), shift)
    return (BigNat(q^), rem^)


def nat_div(a: BigNat, b: BigNat) -> BigNat:
    var qr = nat_divmod(a, b)
    return qr[0].copy()


def nat_mod(a: BigNat, b: BigNat) -> BigNat:
    var qr = nat_divmod(a, b)
    return qr[1].copy()


def nat_gcd(a: BigNat, b: BigNat) -> BigNat:
    var x = a.copy()
    var y = b.copy()
    while not y.is_zero():
        var r = nat_mod(x, y)
        x = y^
        y = r^
    return x^


def nat_pow(base: BigNat, exp: UInt64) -> BigNat:
    var result = BigNat.from_u64(1)
    var b = base.copy()
    var e = exp
    while e > 0:
        if (e & 1) == 1:
            result = nat_mul(result, b)
        e >>= 1
        if e > 0:
            b = nat_mul(b, b)
    return result^


def _bitwise(a: BigNat, b: BigNat, op: Int) -> BigNat:
    var n = max(len(a.limbs), len(b.limbs))
    var r = List[UInt32](capacity=n)
    for i in range(n):
        var x: UInt32 = a.limbs[i] if i < len(a.limbs) else 0
        var y: UInt32 = b.limbs[i] if i < len(b.limbs) else 0
        if op == 0:
            r.append(x & y)
        elif op == 1:
            r.append(x | y)
        else:
            r.append(x ^ y)
    _trim(r)
    return BigNat(r^)


def nat_land(a: BigNat, b: BigNat) -> BigNat:
    return _bitwise(a, b, 0)


def nat_lor(a: BigNat, b: BigNat) -> BigNat:
    return _bitwise(a, b, 1)


def nat_xor(a: BigNat, b: BigNat) -> BigNat:
    return _bitwise(a, b, 2)


def nat_log2(a: BigNat) -> BigNat:
    var bl = a.bit_length()
    if bl == 0:
        return BigNat.zero()
    return BigNat.from_u64(UInt64(bl - 1))


def nat_from_decimal(s: String) raises -> BigNat:
    var limbs = List[UInt32]()
    var bytes = s.as_bytes()
    var i = 0
    var n = len(bytes)
    if n == 0:
        raise Error("empty natural number literal")
    # consume 9 decimal digits at a time
    while i < n:
        var chunk: UInt32 = 0
        var mul: UInt32 = 1
        var k = 0
        while k < 9 and i < n:
            var c = bytes[i]
            if c < char["0"] or c > char["9"]:
                raise Error("invalid digit in natural number literal")
            chunk = chunk * 10 + UInt32(c - char["0"])
            mul *= 10
            i += 1
            k += 1
        _mul_small_add(limbs, mul, chunk)
    _trim(limbs)
    return BigNat(limbs^)


def nat_to_decimal(a: BigNat) -> String:
    if a.is_zero():
        return String("0")
    var parts = List[UInt32]()
    var x = a.copy()
    while not x.is_zero():
        var qr = _divmod_small(x, 1000000000)
        parts.append(qr[1])
        x = qr[0].copy()
    var s = String(parts[len(parts) - 1])
    var i = len(parts) - 2
    while i >= 0:
        var p = String(parts[i])
        var pad = 9 - p.byte_length()
        for _ in range(pad):
            s += "0"
        s += p
        i -= 1
    return s
