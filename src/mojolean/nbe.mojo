"""Normalization by evaluation, phase 1a (docs/NBE.md): evaluation and readback.

`nbe_eval` evaluates an expression in an environment of values. Beta reduction applies a
closure by extending its environment, without substituting into the body. Let-bound free
variables stay atoms, as in the type checker, where only `whnf_core` unfolds them.
Constants stay neutral: delta, iota and projection reduction are in nbe_whnf.mojo.

`nbe_quote` reads a value back into an expression. A closure is read back by applying it
to a local identified by its de Bruijn level, so the result is the beta normal form.

`nbe_selfcheck` (the --nbe-check flag) is a differential test: for each declaration's type
and value it computes the beta-zeta normal form twice, by evaluation and readback and by
substitution with the checker's own `instantiate`, and requires the same expression id.
It exercises the evaluator on every export without affecting verdicts.
"""

from mojolean.store import NONE, E_BVAR, E_FVAR, E_APP, E_LAM, E_PI, E_LET, E_PROJ
from mojolean.values import V_ATOM, V_LVL, V_APP, V_PROJ, V_CLO, ENV_EMPTY
from mojolean.kernel import Kernel
from mojolean.hashmap import EMPTY32
from mojolean.pp import pp

comptime NBE_FUEL = "NBE_FUEL"
# Budget of one self-check: evaluation, readback and normalization steps, and recursion depth.
comptime SELFCHECK_FUEL = 200_000
comptime MAX_DEPTH = 1_000


@always_inline
def _tick(mut k: Kernel) raises:
    k.vals.fuel -= 1
    if k.vals.fuel < 0:
        raise Error(NBE_FUEL)


def nbe_eval(mut k: Kernel, e: UInt32, env0: UInt32) raises -> UInt32:
    """The value of `e`, whose loose bound variables take their values from `env0`."""
    var kind = k.exprs.kind[Int(e)]
    if kind == E_BVAR:
        return _bound(k, env0, k.exprs.ga(e))
    # A closed expression does not read the environment, so it shares one memo entry.
    var env = env0 if k.exprs.lbr[Int(e)] > 0 else ENV_EMPTY
    if kind != E_APP and kind != E_LAM and kind != E_PI and kind != E_LET and kind != E_PROJ:
        return k.vals.atom(e, kind == E_FVAR)
    if kind == E_LAM or kind == E_PI:
        # Closures are hash-consed on (binder, environment) already: no memo entry needed.
        return k.vals.clo(e, env, k.exprs.has_fvar(e))
    var key = (UInt64(e) << 32) | UInt64(env)
    var memoize = env == ENV_EMPTY
    if memoize:
        var hit = k.vals.memo.get(key)
        if hit != EMPTY32:
            return hit
    _tick(k)
    k.vals.depth += 1
    if k.vals.depth > MAX_DEPTH:
        raise Error(NBE_FUEL)
    var r: UInt32
    if kind == E_APP:
        # Evaluate the spine's head once, then apply it to each argument in order.
        # The arguments go on a shared stack, innermost last, so no list is allocated per
        # application; nested evaluations push above `base` and pop back to it.
        var base = len(k.vals.stack)
        var f = e
        while k.exprs.kind[Int(f)] == E_APP:
            k.vals.stack.append(k.exprs.gb(f))
            f = k.exprs.ga(f)
        r = nbe_eval(k, f, env)
        var i = len(k.vals.stack) - 1
        while i >= base:
            r = nbe_apply(k, r, nbe_eval(k, k.vals.stack[i], env))
            i -= 1
        k.vals.stack.resize(base, 0)
    elif kind == E_LAM or kind == E_PI:
        r = k.vals.clo(e, env, k.exprs.has_fvar(e))
    elif kind == E_LET:
        var v = nbe_eval(k, k.exprs.gb(e), env)
        r = nbe_eval(k, k.exprs.gc(e), k.vals.push(env, v))
    else:
        # Key the projection on its structure name and index only, not on its source.
        var shape = k.exprs.proj(k.exprs.ga(e), k.exprs.gb(e), k.exprs.bvar(0))
        r = k.vals.proj(shape, nbe_eval(k, k.exprs.gc(e), env))
    k.vals.depth -= 1
    if memoize:
        k.vals.memo.put(key, r)
    return r


def _bound(k: Kernel, env: UInt32, i: UInt32) raises -> UInt32:
    var c = env
    for _ in range(Int(i)):
        if c == ENV_EMPTY:
            raise Error("NBE: unbound de Bruijn index")
        c = k.vals.env_tail[Int(c)]
    if c == ENV_EMPTY:
        raise Error("NBE: unbound de Bruijn index")
    return k.vals.env_head[Int(c)]


def nbe_apply(mut k: Kernel, f: UInt32, x: UInt32) raises -> UInt32:
    """`f` applied to `x`: beta reduction for a lambda closure, else a neutral application."""
    if k.vals.k(f) == V_CLO:
        var be = k.vals.ga(f)
        if k.exprs.kind[Int(be)] == E_LAM:
            return nbe_eval(k, k.exprs.gb(be), k.vals.push(k.vals.gb(f), x))
    return k.vals.app(f, x)


def nbe_quote(mut k: Kernel, v: UInt32, depth: UInt32) raises -> UInt32:
    """The expression for `v` under `depth` binders introduced by readback."""
    var kind = k.vals.k(v)
    if kind == V_ATOM:
        return k.vals.ga(v)
    if kind == V_LVL:
        debug_assert(k.vals.ga(v) < depth, "readback level out of scope")
        return k.exprs.bvar(depth - 1 - k.vals.ga(v))
    var key = (UInt64(v) << 32) | UInt64(depth)
    var hit = k.vals.quoted.get(key)
    if hit != EMPTY32:
        return hit
    _tick(k)
    k.vals.depth += 1
    if k.vals.depth > MAX_DEPTH:
        raise Error(NBE_FUEL)
    var r: UInt32
    if kind == V_APP:
        r = k.exprs.app(nbe_quote(k, k.vals.ga(v), depth), nbe_quote(k, k.vals.gb(v), depth))
    elif kind == V_PROJ:
        var pe = k.vals.ga(v)
        r = k.exprs.proj(k.exprs.ga(pe), k.exprs.gb(pe), nbe_quote(k, k.vals.gb(v), depth))
    else:
        var be = k.vals.ga(v)
        var env = k.vals.gb(v)
        var dom = nbe_quote(k, nbe_eval(k, k.exprs.ga(be), env), depth)
        var local = k.vals.lvl(depth)
        var body = nbe_quote(k, nbe_eval(k, k.exprs.gb(be), k.vals.push(env, local)), depth + 1)
        if k.exprs.kind[Int(be)] == E_LAM:
            r = k.exprs.lam(dom, body)
        else:
            r = k.exprs.pi(dom, body)
    k.vals.depth -= 1
    k.vals.quoted.put(key, r)
    return r


def ref_nf(mut k: Kernel, e: UInt32, unfold_lets: Bool = False) raises -> UInt32:
    """The beta-zeta normal form of `e` by substitution, independently of the evaluator.
    Constants, projections and free variables stay as they are, as in `nbe_eval`. With
    `unfold_lets`, let-bound free variables are replaced by their definitions too, so two
    terms that differ only by such unfoldings get the same normal form."""
    var kind = k.exprs.kind[Int(e)]
    if unfold_lets and kind == E_FVAR:
        var def_ = k.lc_value[Int(k.exprs.ga(e))]
        return e if def_ == NONE else ref_nf(k, def_, True)
    if kind != E_APP and kind != E_LAM and kind != E_PI and kind != E_LET and kind != E_PROJ:
        return e
    var hit = k.vals.ref_nf_lets.get(e) if unfold_lets else k.vals.ref_nf.get(e)
    if hit != EMPTY32:
        return hit
    _tick(k)
    k.vals.depth += 1
    if k.vals.depth > MAX_DEPTH:
        raise Error(NBE_FUEL)
    var r: UInt32
    if kind == E_LAM or kind == E_PI:
        var dom = ref_nf(k, k.exprs.ga(e), unfold_lets)
        var body = ref_nf(k, k.exprs.gb(e), unfold_lets)
        r = k.exprs.lam(dom, body) if kind == E_LAM else k.exprs.pi(dom, body)
    elif kind == E_LET:
        r = ref_nf(k, k.exprs.instantiate1(k.exprs.gc(e), k.exprs.gb(e)), unfold_lets)
    elif kind == E_PROJ:
        r = k.exprs.proj(k.exprs.ga(e), k.exprs.gb(e), ref_nf(k, k.exprs.gc(e), unfold_lets))
    else:
        # Reduce the head against the arguments: beta and zeta.
        var args = List[UInt32]()  # innermost last
        var h = e
        while True:
            var hk = k.exprs.kind[Int(h)]
            if hk == E_APP:
                args.append(k.exprs.gb(h))
                h = k.exprs.ga(h)
            elif hk == E_LAM and len(args) > 0:
                h = k.exprs.instantiate1(k.exprs.gb(h), args.pop())
            elif hk == E_LET:
                h = k.exprs.instantiate1(k.exprs.gc(h), k.exprs.gb(h))
            elif unfold_lets and hk == E_FVAR and k.lc_value[Int(k.exprs.ga(h))] != NONE:
                h = k.lc_value[Int(k.exprs.ga(h))]
            else:
                break
        r = ref_nf(k, h, unfold_lets)
        var i = len(args) - 1
        while i >= 0:
            r = k.exprs.app(r, ref_nf(k, args[i], unfold_lets))
            i -= 1
    k.vals.depth -= 1
    if unfold_lets:
        k.vals.ref_nf_lets.put(e, r)
    else:
        k.vals.ref_nf.put(e, r)
    return r


comptime NF_DIFFER = 0
comptime NF_SAME = 1
comptime NF_SAME_MODULO_LETS = 2


def compare_nf(mut k: Kernel, a: UInt32, b: UInt32) raises -> Int:
    """Whether `a` and `b` have the same normal form (NF_SAME), the same once let-bound free
    variables are unfolded too (NF_SAME_MODULO_LETS), or neither (NF_DIFFER). The second
    case arises when `infer_let` returns a type that mentions the free variables it
    introduced for `let` bindings (as in `Classical.em`), while evaluation substituted the
    bound values."""
    if ref_nf(k, a) == ref_nf(k, b):
        return NF_SAME
    if ref_nf(k, a, True) == ref_nf(k, b, True):
        return NF_SAME_MODULO_LETS
    return NF_DIFFER


def nbe_selfcheck(mut k: Kernel, e: UInt32) raises:
    """Check that evaluation and readback give the same normal form as substitution.
    Expressions that exceed the budget are skipped."""
    k.vals.clear()
    k.vals.fuel = SELFCHECK_FUEL
    var q: UInt32
    var r: UInt32
    try:
        q = nbe_quote(k, nbe_eval(k, e, ENV_EMPTY), 0)
        r = ref_nf(k, e)
    except err:
        if String(err) == NBE_FUEL:
            k.nbe_skipped += 1
            return
        raise err^
    k.nbe_checked += 1
    if q != r:
        raise Error("NBE: evaluation of " + pp(k, e, 200) + " reads back as " + pp(k, q, 200) + " but its normal form is " + pp(k, r, 200))
