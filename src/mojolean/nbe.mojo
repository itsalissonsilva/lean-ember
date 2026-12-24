"""Check a lambda against a Pi and infer applications in a local environment.

Values pair syntax with the bindings still needed to interpret it. A variable
evaluates to its binding. Applying a Pi extends its environment with the checked
argument. Conversion can compare neutral applications without rebuilding them.
The expression checker handles reductions outside this fragment.
"""

from mojolean.closures import Value
from mojolean.store import E_APP, E_BVAR, E_LAM, E_PI
from mojolean.hashmap import EMPTY32
from mojolean.kernel import Kernel
from mojolean.tc import infer, ensure_pi, ensure_sort, check_arg_type, is_def_eq


@always_inline
def evaluate(k: Kernel, term: UInt32, env: UInt32) -> Value:
    if not k.exprs.has_loose(term):
        return Value(term, 0)
    if k.exprs.k(term) == E_BVAR:
        return k.closures.lookup(env, k.exprs.ga(term))
    return Value(term, env)


def quote(mut k: Kernel, v: Value) -> UInt32:
    """Read back only the argument values needed by this term."""
    if v.env == 0:
        return v.term
    var hit = k.closures.quoted.get(v.key())
    if hit != EMPTY32:
        return hit
    var result: UInt32
    if k.exprs.k(v.term) == E_APP:
        var f = quote(k, evaluate(k, k.exprs.ga(v.term), v.env))
        var x = quote(k, evaluate(k, k.exprs.gb(v.term), v.env))
        result = k.exprs.app(f, x)
    else:
        var n = Int(k.exprs.lbr[Int(v.term)])
        var args = List[UInt32](capacity=n)
        var env = v.env
        for _ in range(n):
            var cell = k.closures.cells[Int(env) - 1].copy()
            args.append(quote(k, cell.value))
            env = cell.tail
        result = k.exprs.instantiate(v.term, args)
    k.closures.quoted.put(v.key(), result)
    return result


def same(k: Kernel, a: Value, b: Value, mut budget: Int) -> Bool:
    """A sufficient equality test. Limit the walk through shared subterms."""
    if a.key() == b.key():
        return True
    if budget == 0 or (a.env == 0 and b.env == 0):
        return False
    if k.exprs.k(a.term) != E_APP or k.exprs.k(b.term) != E_APP:
        return False
    budget -= 1
    return same(k, evaluate(k, k.exprs.ga(a.term), a.env), evaluate(k, k.exprs.ga(b.term), b.env), budget) and same(
        k, evaluate(k, k.exprs.gb(a.term), a.env), evaluate(k, k.exprs.gb(b.term), b.env), budget
    )


def agrees(k: Kernel, a: Value, b: Value) -> Bool:
    var budget = 24
    return same(k, a, b, budget)


def remember(mut k: Kernel, v: Value, type: Value):
    k.closures.inferred.put(v.key(), UInt32(len(k.closures.types)))
    k.closures.types.append(type)


def check_argument(mut k: Kernel, arg: Value, domain: Value) raises:
    if arg.env != 0 and k.exprs.k(arg.term) == E_LAM and k.exprs.k(domain.term) == E_PI:
        # A shared lambda can occur at different domains. Remember the type we
        # established and compare it with the next domain on every subsequent use.
        if k.closures.inferred.get(arg.key()) == EMPTY32 and check_lambda_at(k, arg, domain):
            remember(k, arg, domain)
            return
    var actual = infer_value(k, arg)
    if not agrees(k, actual, domain):
        var expected = quote(k, domain)
        var inferred = quote(k, actual)
        if expected != inferred:
            check_arg_type(k, quote(k, arg), expected, inferred)


def infer_value(mut k: Kernel, v: Value) raises -> Value:
    """The source environment contains only fresh locals. Check every argument
    before extending the result type's closure, even if its body ignores it."""
    if v.env == 0:
        return Value(infer(k, v.term, False), 0)
    var hit = k.closures.inferred.get(v.key())
    if hit != EMPTY32:
        return k.closures.types[Int(hit)].copy()
    var result: Value
    if k.exprs.k(v.term) == E_APP:
        var f = evaluate(k, k.exprs.ga(v.term), v.env)
        var arg = evaluate(k, k.exprs.gb(v.term), v.env)
        var pi = infer_value(k, f)
        if k.exprs.k(pi.term) != E_PI:
            pi = Value(ensure_pi(k, quote(k, pi), v.term), 0)
        var domain = evaluate(k, k.exprs.ga(pi.term), pi.env)
        check_argument(k, arg, domain)
        var body = k.exprs.gb(pi.term)
        result = Value(body, 0)
        if k.exprs.has_loose(body):
            result = evaluate(k, body, k.closures.push(pi.env, arg))
    else:
        result = Value(infer(k, quote(k, v), False), 0)
    remember(k, v, result)
    return result


def check_lambda_at(mut k: Kernel, value: Value, type: Value) raises -> Bool:
    """Introduce a single local for each matching pair of binders. The caller
    has checked the type, so identical domains are already known to be types."""
    var env = value.env
    var tenv = type.env
    var body = value.term
    var expected = type.term
    while k.exprs.k(body) == E_LAM and k.exprs.k(expected) == E_PI:
        var annotation = evaluate(k, k.exprs.ga(body), env)
        var target = evaluate(k, k.exprs.ga(expected), tenv)
        var domain = quote(k, annotation)
        if not agrees(k, annotation, target):
            _ = ensure_sort(k, infer(k, domain, False), domain)
            if not is_def_eq(k, domain, quote(k, target)):
                return False
        var x = Value(k.mk_local(domain), 0)
        var shared = env == tenv
        env = k.closures.push(env, x)
        tenv = env if shared else k.closures.push(tenv, x)
        body = k.exprs.gb(body)
        expected = k.exprs.gb(expected)
    var actual = infer_value(k, evaluate(k, body, env))
    var result = evaluate(k, expected, tenv)
    return agrees(k, actual, result) or is_def_eq(k, quote(k, actual), quote(k, result))


def check_lambda(mut k: Kernel, value: UInt32, type: UInt32) raises -> Bool:
    debug_assert(not k.exprs.has_loose(value) and not k.exprs.has_loose(type))
    return check_lambda_at(k, Value(value, 0), Value(type, 0))
