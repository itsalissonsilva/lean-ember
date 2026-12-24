"""Regression tests for dependent applications and the closed type cache."""

from mojolean.env import SAFE, UNSAFE, ConstInfo, C_DEFN, H_REGULAR
from mojolean.loader import discards_argument
from mojolean.hashmap import EMPTY32
from mojolean.kernel import Kernel, CLOSED_SLOTS
from mojolean.nbe import check_lambda, evaluate, quote, agrees
from mojolean.closures import Value
from mojolean.store import E_PI
from mojolean.tc import infer, whnf, is_def_eq, lazy_delta_reduction_step, RS_TRUE


def expect_bad_arg(mut k: Kernel, e: UInt32) raises:
    try:
        _ = infer(k, e, False)
    except err:
        if String(err).startswith("REJECT: application type mismatch"):
            return
        raise err
    raise Error("accepted an argument of the wrong type")


def applications() raises:
    var k = Kernel()
    var prop = k.e_prop
    var type0 = k.mk_sort(k.levels.succ(0))
    var p = k.mk_local(prop)
    var x = k.exprs.bvar(0)
    var y = k.exprs.bvar(1)
    # f : (A : Type) -> A -> A, with a beta redex hiding the second Pi.
    var family = k.exprs.lam(type0, k.exprs.pi(x, y))
    var f = k.mk_local(k.exprs.pi(type0, k.exprs.app(family, x)))
    var fp = k.exprs.app(f, prop)
    if infer(k, k.exprs.app(fp, p), False) != prop:
        raise Error("lost a dependent argument while exposing a Pi")
    if k.exprs.k(whnf(k, infer(k, fp, False))) != E_PI:
        raise Error("partial application lost its function type")
    expect_bad_arg(k, k.exprs.app(fp, prop))

    # g : (A : Type) -> A -> ... -> A with nine arguments of type A.
    var t = k.exprs.bvar(9)
    for i in range(9):
        t = k.exprs.pi(k.exprs.bvar(UInt32(8 - i)), t)
    var g = k.mk_local(k.exprs.pi(type0, t))
    var good = k.exprs.app(g, prop)
    var bad = good
    for i in range(9):
        good = k.exprs.app(good, p)
        bad = k.exprs.app(bad, prop if i == 5 else p)
    if infer(k, good, False) != prop:
        raise Error("lost the first argument across a batch boundary")
    expect_bad_arg(k, bad)


def open_lambdas() raises:
    var k = Kernel()
    var prop = k.e_prop
    var type0 = k.mk_sort(k.levels.succ(0))
    var arrow = k.exprs.pi(prop, prop)
    var wrap = k.mk_local(k.exprs.pi(arrow, k.exprs.pi(arrow, prop)))
    var x = k.exprs.bvar(0)
    var y = k.exprs.bvar(1)
    var capture = k.exprs.lam(prop, y)
    var body = k.exprs.app(k.exprs.app(wrap, capture), capture)
    if infer(k, k.exprs.lam(prop, body), False) != arrow:
        raise Error("lost the enclosing variable of a shared lambda")
    # The very same open expression has a different type under this binder.
    expect_bad_arg(k, k.exprs.lam(type0, body))

    # A shared argument still has to match each domain independently.
    var mixed = k.mk_local(k.exprs.pi(arrow, arrow))
    var wrong = k.exprs.app(k.exprs.app(mixed, capture), capture)
    expect_bad_arg(k, k.exprs.lam(prop, wrong))

    # A dependent result needs the actual argument. Here (fun _ => p) q
    # reduces to p, so the outer function has type (p : Prop) -> p.
    var q = k.mk_local(prop)
    var dep = k.mk_local(k.exprs.pi(arrow, k.exprs.app(x, q)))
    var dependent = k.exprs.lam(prop, k.exprs.app(dep, capture))
    if not is_def_eq(k, infer(k, dependent, False), k.exprs.pi(prop, x)):
        raise Error("lost the argument in a dependent result")

    # A lambda with two binders still sees the outer variable at index 2.
    var two = k.exprs.lam(prop, k.exprs.lam(prop, k.exprs.bvar(2)))
    var use_two = k.mk_local(k.exprs.pi(k.exprs.pi(prop, arrow), prop))
    if infer(k, k.exprs.lam(prop, k.exprs.app(use_two, two)), False) != arrow:
        raise Error("closed a binder from the enclosing scope")

    # Every layer captures the outermost binder. Materializing the entire
    # suffix at every step would leave quadratically many temporary nodes.
    comptime depth = 128
    var term = k.exprs.bvar(depth - 1)
    for _ in range(depth):
        var arg = k.exprs.lam(prop, term)
        term = k.exprs.app(k.exprs.app(wrap, arg), arg)
    var before = k.exprs.size()
    if infer(k, term, False) != prop or k.exprs.size() - before > 8 * depth:
        raise Error("shared lambda chain rebuilt its remaining bodies")


def closure_checking() raises:
    var k = Kernel()
    var prop = k.e_prop
    var type0 = k.mk_sort(k.levels.succ(0))
    var x = k.exprs.bvar(0)
    var y = k.exprs.bvar(1)
    var z = k.exprs.bvar(2)
    # (A : Type) -> A -> A. Use a function whose remaining Pi appears
    # only after a beta step, then check its application under both binders.
    var result = k.exprs.pi(type0, k.exprs.pi(x, y))
    var family = k.exprs.lam(type0, k.exprs.pi(x, y))
    var f = k.mk_local(k.exprs.pi(type0, k.exprs.app(family, x)))
    var call = k.exprs.app(k.exprs.app(f, y), x)
    var value = k.exprs.lam(type0, k.exprs.lam(x, call))
    if not check_lambda(k, value, result):
        raise Error("dependent result lost an argument while exposing its Pi")

    # The same open syntax can refer to different locals. Entering an
    # additional binder during readback must leave its bound variable alone.
    var a = k.mk_local(prop)
    var b = k.mk_local(prop)
    var left = k.closures.push(0, Value(a, 0))
    var right = k.closures.push(0, Value(b, 0))
    var g = k.mk_local(k.exprs.pi(prop, prop))
    var term = k.exprs.app(g, x)
    var l = evaluate(k, term, left)
    var r = evaluate(k, term, right)
    if agrees(k, l, r) or quote(k, l) != k.exprs.app(g, a) or quote(k, r) != k.exprs.app(g, b):
        raise Error("a captured variable was read from another environment")
    var env = k.closures.push(left, r)
    var lam = k.exprs.lam(prop, k.exprs.app(k.exprs.lam(prop, z), y))
    var closed = quote(k, evaluate(k, lam, env))
    var values: List[UInt32] = [a, k.exprs.app(g, b)]
    if closed != k.exprs.instantiate_rev(lam, values):
        raise Error("closure readback differs from capture-avoiding substitution")


def shared_let_type() raises:
    var k = Kernel()
    var prop = k.e_prop
    var p = k.mk_local(prop)
    var combine = k.mk_local(k.exprs.pi(prop, k.exprs.pi(prop, prop)))
    var x = k.mk_local(prop, p)
    var y = k.mk_local(prop, p)
    var locals = List[UInt32]()
    locals.append(x)
    locals.append(y)

    # Each level shares both arguments. Looking for the unused y must not
    # visit all 2^60 leaves, and dropping y must lower x from #1 to #0.
    var body = x
    var expected = k.exprs.bvar(0)
    for _ in range(60):
        body = k.exprs.app(k.exprs.app(combine, body), body)
        expected = k.exprs.app(k.exprs.app(combine, expected), expected)
    if k.mk_pi_fvars(locals, body) != k.exprs.let_(prop, p, expected):
        raise Error("closing a shared type kept the wrong let binder")

    # The domain and body share a node. Only the body sees #1 as the
    # requested outer variable, so a memo keyed by expression alone fails.
    var shared = k.exprs.app(k.exprs.bvar(3), k.exprs.bvar(1))
    var both = k.exprs.pi(shared, shared)
    if not k.exprs.has_loose_bvar(both, 0):
        raise Error("missed a loose variable under a binder")


def cache_lifetime() raises:
    var k = Kernel()
    var prop = k.e_prop
    var type0 = k.mk_sort(k.levels.succ(0))
    var local = k.mk_local(prop)
    var u = k.levels.param(k.names.intern_dotted("u"))
    var poly = k.mk_sort(u)
    var permanent = k.exprs.size()
    k.exprs.begin_temps()
    k.reset(List[UInt32](), SAFE)
    k.stable_limit = permanent
    if infer(k, prop, False) != type0:
        raise Error("wrong type of Prop")
    # The result of inferring Type is a temporary even though Type is permanent.
    var temp = infer(k, type0, False)
    _ = infer(k, temp, False)
    _ = infer(k, local, False)
    k.remember_type(poly, prop)
    k.exprs.rollback()
    k.reset(List[UInt32](), UNSAFE)
    if k.checked_type(prop) != EMPTY32:
        raise Error("a reset must disable sharing until the next safe header")
    var reused = k.exprs.pi(prop, prop)
    if reused != temp:
        raise Error("test did not reuse the temporary id")
    # Make the colliding id permanent too, so the lookup has to check its key.
    var collision = prop + UInt32(CLOSED_SLOTS)
    while k.exprs.size() <= Int(collision):
        _ = k.exprs.bvar(UInt32(k.exprs.size()))
    k.exprs.begin_temps()
    k.reset(List[UInt32](), SAFE)
    k.stable_limit = k.exprs.temp_start
    if k.checked_type(prop) != type0:
        raise Error("lost a closed type across declarations")
    if k.checked_type(type0) != EMPTY32 or k.checked_type(reused) != EMPTY32:
        raise Error("cache retained a temporary key or type")
    if k.checked_type(local) != EMPTY32 or k.checked_type(poly) != EMPTY32:
        raise Error("cache retained a local or a universe parameter")
    if k.checked_type(collision) != EMPTY32:
        raise Error("cache hit on a different expression id")
    k.exprs.rollback()


def unfolding() raises:
    var k = Kernel()
    var prop = k.e_prop
    var p = k.mk_local(prop)
    var q = k.mk_local(prop)
    var x = k.exprs.bvar(0)
    var identity = k.exprs.lam(prop, x)
    var arrow = k.exprs.pi(prop, prop)
    var ty = k.exprs.pi(prop, arrow)
    var name = k.names.intern_dotted("dropFirst")
    var ci = ConstInfo(C_DEFN, name, List[UInt32](), ty)
    ci.value = k.exprs.lam(prop, identity)
    ci.hint_kind = H_REGULAR
    ci.unfold_first = discards_argument(k, ci.value)
    k.env.add(ci^)
    var f = k.mk_const(name, List[UInt32]())
    var wrapper = k.exprs.lam(prop, k.exprs.app(f, x))
    if not discards_argument(k, wrapper) or discards_argument(k, identity):
        raise Error("wrong unfolding hint for a wrapper or identity")
    # dropFirst p p and dropFirst q p agree. The second argument still matters.
    var fp = k.exprs.app(f, p)
    var fq = k.exprs.app(f, q)
    var left = k.exprs.app(fp, p)
    if not is_def_eq(k, left, k.exprs.app(fq, p)):
        raise Error("failed to unfold a constant function")
    if is_def_eq(k, left, k.exprs.app(fq, q)):
        raise Error("ignored an argument after unfolding")

    # The target has the higher hint, but unfolding idProp first settles
    # the comparison immediately in both directions.
    var id_name = k.names.intern_dotted("idProp")
    var id_fn = ConstInfo(C_DEFN, id_name, List[UInt32](), arrow)
    id_fn.value = identity
    id_fn.hint_kind = H_REGULAR
    k.env.add(id_fn^)
    var target_name = k.names.intern_dotted("target")
    var target_def = ConstInfo(C_DEFN, target_name, List[UInt32](), prop)
    target_def.value = k.exprs.pi(prop, x)
    target_def.hint_kind = H_REGULAR
    target_def.hint_height = 2
    k.env.add(target_def^)
    var target = k.mk_const(target_name, List[UInt32]())
    var call = k.exprs.app(k.mk_const(id_name, List[UInt32]()), target)
    if lazy_delta_reduction_step(k, call, target)[0] != RS_TRUE:
        raise Error("expected the enclosing application to unfold first")
    if lazy_delta_reduction_step(k, target, call)[0] != RS_TRUE:
        raise Error("unfolding order depends on argument order")


def main() raises:
    applications()
    open_lambdas()
    closure_checking()
    shared_let_type()
    cache_lifetime()
    unfolding()
    print("dependent applications, cache lifetime and unfolding passed")
