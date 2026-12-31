#!/usr/bin/env python3
"""Differential test of src/mojolean/bignat.mojo against Python integers.

Usage: python3 tests/unit/test_bignat.py <path-to-bignat_cli-binary> [count]
"""
import os
import random
import subprocess
import sys
import tempfile


P = 2**64 - 2**32 + 1  # the modulus of transform.mojo


def gen(rng: random.Random) -> int:
    kind = rng.randrange(6)
    if kind == 0:
        return rng.randrange(0, 4)
    if kind == 1:
        return rng.randrange(0, 2**32)
    if kind == 2:
        return rng.randrange(0, 2**64)
    if kind == 3:
        return 2 ** rng.randrange(0, 300) - rng.randrange(0, 2)
    return rng.getrandbits(rng.randrange(1, 900))


def gen_large(rng: random.Random) -> int:
    """A number of up to 40,000 bits: random, nearly all ones, or mostly zeros."""
    bits = rng.choice([64, 8160, 8192, 8224, 16384, rng.randrange(1, 40000)])
    kind = rng.randrange(3)
    if kind == 0:
        return rng.getrandbits(bits)
    if kind == 1:
        return (2**bits - 1) ^ (1 << rng.randrange(bits))
    return rng.getrandbits(64) << bits | rng.getrandbits(64)


def gen_huge(rng: random.Random) -> int:
    """An odd number large enough for a transform (TRANSFORM_LIMBS): random or nearly all ones."""
    bits = rng.choice([80032, 131072, 131073, rng.randrange(80032, 200000)])
    if rng.randrange(2):
        return rng.getrandbits(bits) | 1 << (bits - 1) | 1
    return 2**bits - 1 - (rng.randrange(2) << rng.randrange(1, bits))


def expected(op: str, a: int, b: int) -> int:
    if op == "add":
        return a + b
    if op == "sub":
        return max(a - b, 0)
    if op == "mul":
        return a * b
    if op == "div":
        return a // b if b else 0
    if op == "mod":
        return a % b if b else a
    if op == "gcd":
        import math
        return math.gcd(a, b)
    if op == "pow":
        return a**b
    if op == "land":
        return a & b
    if op == "lor":
        return a | b
    if op == "xor":
        return a ^ b
    if op == "shl":
        return a << b
    if op == "shr":
        return a >> b
    if op == "cmp":
        return (a > b) - (a < b)
    if op == "log2":
        return max(a.bit_length() - 1, 0)
    if op == "ones":
        return 1
    if op == "padd":
        return (a + b) % P
    if op == "psub":
        return (a - b) % P
    if op == "pmul":
        return a * b % P
    raise ValueError(op)


def main() -> int:
    sys.set_int_max_str_digits(0)
    binary = sys.argv[1]
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rng = random.Random(20261206)
    ops = ["add", "sub", "mul", "div", "mod", "gcd", "land", "lor", "xor", "cmp", "log2", "shl", "shr", "pow"]
    cases = []
    for _ in range(count):
        op = rng.choice(ops)
        a, b = gen(rng), gen(rng)
        if op in ("shl", "shr"):
            b = rng.randrange(0, 200)
        if op == "pow":
            a, b = rng.randrange(0, 2**40), rng.randrange(0, 30)
        if op in ("div", "mod") and rng.random() < 0.5:
            # divisor with a long quotient exercises algorithm D
            b = rng.getrandbits(rng.randrange(33, 400)) | 1
            a = b * rng.getrandbits(rng.randrange(1, 400)) + rng.randrange(0, b)
        cases.append((op, a, b))
    for _ in range(count // 10):  # large enough for Karatsuba's method
        cases.append(("mul", gen_large(rng), gen_large(rng)))
    for _ in range(count // 10):  # factors that end in many zero limbs
        shift = rng.randrange(8000, 20000)
        cases.append(("mul", gen_large(rng) << shift, gen_large(rng)))
        cases.append(("mul", gen_large(rng), gen_large(rng) << shift))
    for _ in range(count // 300):
        a, b = gen_huge(rng), gen_huge(rng)
        cases += [("mul", a, b), ("mul", a, a), ("mul", a << rng.randrange(32, 9000), b)]
    for a, b in ((3, 20000), (2, 30000), (12, 9000), (2**64 - 1, 300)):
        cases.append(("pow", a, b))
    # Transforms of many sizes and widths of digit, with every digit at its maximum.
    for a, b in ((2500, 2500), (6399, 6400), (6400, 6400), (25000, 25000), (2500, 100000), (300000, 280000)):
        cases.append(("ones", a, b))
    edges = [x + d for x in (0, 2**31, 2**32, 2**33, 2**63, P - 2**32, P) for d in (-2, -1, 0, 1, 2) if 0 <= x + d < P]
    cases += [(op, a, b) for op in ("padd", "psub", "pmul") for a in edges for b in edges]
    with tempfile.NamedTemporaryFile("w", delete=False, suffix=".txt") as f:
        for op, a, b in cases:
            f.write(f"{op} {a} {b}\n")
        path = f.name
    try:
        out = subprocess.run([binary, path], capture_output=True, text=True, check=True).stdout.split()
    finally:
        os.unlink(path)
    failures = 0
    for (op, a, b), got in zip(cases, out):
        want = expected(op, a, b)
        if str(want) != got:
            failures += 1
            if failures <= 10:
                print(f"FAIL {op} {a} {b}: got {got}, want {want}")
    if len(out) != len(cases):
        print(f"FAIL: {len(out)} results for {len(cases)} cases")
        return 1
    print(f"bignat: {len(cases) - failures}/{len(cases)} passed")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
