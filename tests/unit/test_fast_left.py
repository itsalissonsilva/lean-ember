#!/usr/bin/env python3
"""Declarations that the fast engine must accept by itself: the base engine would hide that it doesn't.

    python3 tests/unit/test_fast_left.py CHECKER_WITH_STATS INIT_PRELUDE
"""
import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).parents[1] / "extra"))
import gen  # noqa: E402


def forall(x, name, domains, left, right, type_):
    """A theorem: `left = right` for all values of the domains, by reflexivity."""
    b = x.name("x")
    eq, refl = (x.app(x.const(x.name(*n), x.lnum(1)), type_) for n in (("Eq",), ("Eq", "refl")))
    statement, proof = x.app(eq, left, right), x.app(refl, right)
    for d in reversed(domains):
        statement, proof = x.pi(b, d, statement), x.lam(b, d, proof)
    x.thm(x.name(name), statement, proof)


def one_step(prelude):
    """Equations that one step settles, where the normal form of a side takes thousands: `x + 2000 =
    succ (x + 1999)`, `ble 0 (x + 5000) = true`, and `pick true x (x + 5000) = pick true x y`."""
    x, nat, define, _, _ = gen._cases_env(prelude, ("Nat", "add"), ("Nat", "ble"), ("Bool",))
    v, bool_ = x.bvar, x.const(x.name("Bool"))
    true = x.const(x.name("Bool", "true"))
    plus = lambda n: x.app(x.const(x.name("Nat", "add")), v(0), x.nat(n))
    forall(x, "succ", [nat], plus(2000), x.app(x.const(x.name("Nat", "succ")), plus(1999)), nat)
    forall(x, "ble", [nat], x.app(x.const(x.name("Nat", "ble")), x.nat(0), plus(5000)), true, bool_)
    rec = x.app(x.const(x.name("Bool", "rec"), x.lnum(1)), x.lam(x.name("x"), bool_, nat))
    pick = define("pick", [bool_, nat, nat], nat, x.app(rec, v(0), v(1), v(2)))
    gen._set_height(x, 1)
    forall(x, "branch", [nat, nat], x.app(pick, true, v(0), plus(5000)), x.app(pick, true, v(0), v(1)), nat)
    return x


def proofs(prelude):
    """Different proofs of one proposition are equal, whatever the type of the constant that gives them:
    `∀ p : Prop, p`, `∀ α : Sort u, α → α`, a family in `Sort u` or `Sort (imax 1 u)`, a definition that
    unfolds to a function type, and a variable applied to another."""
    x, nat, _, _, _ = gen._cases_env(prelude)
    b, v, prop, u = x.name("x"), x.bvar, x.sort(0), x.name("u")
    level = x.lparam(u)

    def axiom(name, type_, lps=()):
        x.axiom(x.name(name), type_, lps)
        return x.const(x.name(name), *(0 for _ in lps))

    P = axiom("P", prop)
    q = axiom("q", P)
    x.defn(x.name("D"), x.pi(b, nat, prop), x.lam(b, nat, x.pi(b, nat, P)))
    cases = [
        (x.app(axiom("any", x.pi(b, prop, v(0))), P), q, P),
        (x.app(axiom("same", x.pi(b, x.sort(level), x.pi(b, v(0), v(1))), (u,)), P, q), q, P),
        (x.app(axiom("more", x.pi(b, nat, x.app(x.const(x.name("D")), v(0)))), x.nat(1), x.nat(2)), q, P),
        (x.app(axiom("apply", x.pi(b, x.pi(b, nat, prop), x.pi(b, nat, x.app(v(1), v(0))))),
               x.lam(b, nat, P), x.nat(1)), q, P),
    ]
    for i, l in enumerate((level, x._level(("imax", x.lnum(1), level), {"imax": [x.lnum(1), level]}))):
        family = axiom(f"F{i}", x.pi(b, nat, x.sort(l)), (u,))
        general = x.pi(b, nat, x.app(x.const(x.name(f"F{i}"), level), v(0)))
        left, right = (x.app(axiom(f"{n}{i}", general, (u,)), x.nat(3)) for n in "fg")
        cases.append((left, right, x.app(family, x.nat(3))))
    for i, (left, right, type_) in enumerate(cases):
        Q = axiom(f"Q{i}", x.pi(b, type_, prop))
        x.thm(x.name(f"t{i}"), x.app(Q, right), axiom(f"h{i}", x.app(Q, left)))
    return x


def shared_prefix(prelude):
    """`g x y` is applied twice, and checked once as an argument."""
    x, nat, define, _, _ = gen._cases_env(prelude)
    b, v = x.name("x"), x.bvar
    x.axiom(x.name("g"), x.pi(b, nat, x.pi(b, nat, x.pi(b, nat, nat))))
    x.axiom(x.name("h"), x.pi(b, x.pi(b, nat, nat), x.pi(b, nat, x.pi(b, nat, nat))))
    prefix = x.app(x.const(x.name("g")), v(1), v(0))
    define("f", [nat, nat], nat, x.app(x.const(x.name("h")), prefix, x.app(prefix, v(1)), x.app(prefix, v(0))))
    return x


def usual(data):
    """The export with its records written as `lean4export` does, which the reader matches whole."""
    return b"".join(json.dumps(json.loads(l), sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
                    + b"\n" for l in data.splitlines())


def main(checker, prelude):
    with TemporaryDirectory() as tmp:
        for make in (one_step, proofs, shared_prefix):
            path = Path(tmp) / "test.ndjson"
            path.write_bytes(usual(make(Path(prelude)).data()))
            r = subprocess.run([checker, "--stats", path], capture_output=True, text=True, timeout=60)
            left = re.search(r" fast_left (\d+)", r.stdout + r.stderr)
            if r.returncode != 0 or left is None or left[1] != "0":
                sys.exit(f"{make.__name__}: exit {r.returncode}, {left and left[0]}\n{r.stdout}{r.stderr}")
    print("The fast engine accepts what it must: 3 cases passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
