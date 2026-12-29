"""Reads lines `op a b` (decimal) from the file given as argv[1] and prints one result per line.
Used by tests/unit/test_bignat.py to compare against Python integers."""

from std.sys import argv
from mojolean.bignat import (
    nat_add,
    nat_sub,
    nat_mul,
    nat_div,
    nat_mod,
    nat_gcd,
    nat_pow,
    nat_land,
    nat_lor,
    nat_xor,
    nat_shl,
    nat_shr,
    nat_cmp,
    nat_log2,
    nat_from_decimal,
    nat_to_decimal,
)


def main() raises:
    var text = open(String(argv()[1]), "r").read()
    var out = String()
    for line in text.split("\n"):
        if line.byte_length() == 0:
            continue
        var parts = line.split(" ")
        var op = String(parts[0])
        var a = nat_from_decimal(String(parts[1]))
        var b = nat_from_decimal(String(parts[2]))
        var r: String
        if op == "add":
            r = nat_to_decimal(nat_add(a, b))
        elif op == "sub":
            r = nat_to_decimal(nat_sub(a, b))
        elif op == "mul":
            var product = nat_mul(a, b)
            r = nat_to_decimal(product)
            if nat_cmp(product, nat_from_decimal(r)) != 0:
                r = "untrimmed"
        elif op == "div":
            r = nat_to_decimal(nat_div(a, b))
        elif op == "mod":
            r = nat_to_decimal(nat_mod(a, b))
        elif op == "gcd":
            r = nat_to_decimal(nat_gcd(a, b))
        elif op == "pow":
            r = nat_to_decimal(nat_pow(a, b.to_u64()))
        elif op == "land":
            r = nat_to_decimal(nat_land(a, b))
        elif op == "lor":
            r = nat_to_decimal(nat_lor(a, b))
        elif op == "xor":
            r = nat_to_decimal(nat_xor(a, b))
        elif op == "shl":
            r = nat_to_decimal(nat_shl(a, Int(b.to_u64())))
        elif op == "shr":
            r = nat_to_decimal(nat_shr(a, Int(b.to_u64())))
        elif op == "cmp":
            r = String(nat_cmp(a, b))
        elif op == "log2":
            r = nat_to_decimal(nat_log2(a))
        else:
            r = "?"
        out += r + "\n"
    print(out, end="")
