"""The fast engine (docs/NBE.md): it accepts a declaration or leaves it to the checker of
tc.mojo, which decides from scratch, so every rejection and every message comes from there.

It follows tc.mojo rule by rule, on values (values.mojo) instead of expressions: `check` is `infer`
with checks, `value_type` is `infer` without them, and the names of the other functions are the same.
It has none of tc.mojo's bounded attempts (`attempting`), which only save work, but one of its own, in
`compare_args`.
Raising, like answering False, only means that the declaration is left.
"""

from std.bit import count_leading_zeros, count_trailing_zeros
from std.sys import get_defined_int, is_defined
from mojolean.kernel import Kernel, SOFT_LIMIT
from mojolean.hashmap import EMPTY32
from mojolean.store import NONE
from mojolean.env import Safety
from mojolean.bignat import BigNat, nat_add, nat_sub
from mojolean.values import ENV_NONE, FAST_WHY, Evaluated, Left, pair
from mojolean.tc import (
    ATTEMPT_STEPS,
    LFALSE, LTRUE, LUNDEF, RS_CONTINUE, RS_UNKNOWN, RS_TRUE, RS_FALSE,
    hint_lt, is_nat_bin_op, is_non_rec_structure, levels_equiv_counted, nat_bin_op,
)


enum Engine(Equatable, TrivialRegisterPassable):
    """`--engine`: which engine checks a queued declaration."""

    case BASE  # tc.mojo only
    case FAST  # tc.mojo only for what the fast engine does not accept
    case BOTH  # both; it is an error if only the fast engine accepts


comptime ENGINES_DISAGREE = "only the fast engine accepts this declaration: "

# A planted bug, for tests/unit/test_engine.py: the fast engine accepts everything.
comptime FAST_BUG = is_defined["FAST_BUG"]()

# The work of one declaration, and its recursion, which must fit in the default 8 MiB stack. A lower
# limit leaves large proofs to tc.mojo, where they cost more; a higher one wastes more on the rest.
comptime MAX_STEPS = 1 << 23
comptime MAX_DEPTH = 1000

# How many cells, arguments, fields or constructors a loop visits in the time of a step. Every loop
# that may be long counts them: exports can make a few steps visit any number.
comptime WALK = 16

# An application with this many arguments is long: see `check_app`.
comptime LONG_APP = 8

# The steps that `compare_args` may take for a definition (`-D ARGS_STEPS`). An abbreviation is cheap
# to unfold, so it gets fewer. After enough steps without an answer, a declaration stops trying.
comptime ARGS_STEPS = get_defined_int["ARGS_STEPS", 1 << 14]()
comptime ABBREV_ARGS_STEPS = ARGS_STEPS // 16
comptime WASTED_ARGS_STEPS = 8 * ARGS_STEPS
# What `failure` says of the arguments of two applications: not equal, or no answer in those steps.
comptime DIFFERENT: UInt32 = 1
comptime UNDECIDED: UInt32 = 2

# The value of a variable that is not read: the first one of a session, a sort.
comptime UNREAD: UInt32 = 0


def fast_accepts(
    mut k: Kernel, lparams: List[UInt32], safety: Safety, type: UInt32, value: UInt32, theorem: Bool
) -> Bool:
    """Whether the declaration is well typed: `type` is a type (a proposition for a `theorem`),
    `value`, unless `NONE`, has it, and neither uses a constant that `safety` rules out. False
    decides nothing."""
    comptime if FAST_BUG:
        return True
    if k.exprs.has_loose(type) or (value != NONE and k.exprs.has_loose(value)):
        return False
    k.reset(lparams.copy(), safety)
    k.vals.begin(lparams, safety, k.env.limit)
    var limit = k.step_limit
    k.step_limit = min(limit, k.steps + MAX_STEPS)
    var accepted = False
    try:
        check_declaration(k, type, value, theorem)
        accepted = True
    except err:
        comptime if FAST_WHY:
            print("left", k.name_str(k.env.consts[k.env.limit].name), err)
    k.steps = min(k.steps, k.step_limit)  # an operation too large to start is charged all at once
    k.step_limit = limit
    return accepted


def check_declaration(mut k: Kernel, type: UInt32, value: UInt32, theorem: Bool) raises Left:
    var level = check_sort(k, type, ENV_NONE)
    if theorem and not k.levels.is_always_zero(level):
        raise Left("theorem type is not a proposition")
    if value != NONE:
        check_has_type(k, value, ENV_NONE, eval(k, type, ENV_NONE))


@always_inline
def charge(mut k: Kernel, n: Int) raises Left:
    """As `Kernel.charge`, but raising `Left`."""
    k.steps += n
    if k.steps > k.step_limit:
        raise Left(SOFT_LIMIT)


@always_inline
def walked(mut k: Kernel, n: Int) raises Left:
    """Count a loop that visits `n` things."""
    if n >= WALK:
        charge(k, n // WALK)


@always_inline
def enter(mut k: Kernel) raises Left:
    """Count a step, the values made since the last one, and a level of recursion. The caller
    subtracts the level when it returns."""
    var size = k.vals.size()
    charge(k, 1 + size - k.vals.counted)
    k.vals.counted = size
    k.vals.depth += 1
    if k.vals.depth > MAX_DEPTH:
        raise Left("too deep")


# ---------------------------------------------------------------------------
# evaluation
# ---------------------------------------------------------------------------


@always_inline
def scope(k: Kernel, e: UInt32, env: UInt32) -> UInt32:
    """The part of `env` that `e` reads, so that memos are shared: a closed term reads at most its
    universe parameters."""
    if k.exprs.has_loose(e):
        return env
    if k.exprs.has_lparam(e):
        return k.vals.env_root(env)
    return ENV_NONE


@always_inline
def trim(mut k: Kernel, e: UInt32, env: UInt32) -> UInt32:
    """`env`, the `scope` of `e`, without the values of variables that `e` does not read. Equal
    terms are then more often the same value, and the variables that comparing them creates do
    not depend on where they were found."""
    if not k.exprs.has_loose(e):
        return env
    var mask = k.exprs.reads(e)
    var key = pair(mask, env)
    var slot = k.vals.trim_slot(key)
    ref known = k.vals.trimmed.unsafe_get(slot)
    if known.key == key:
        return known.value
    var r = without_unread(k, mask, env)
    k.vals.trimmed.unsafe_set(slot, Evaluated(key, r))
    return r


@no_inline
def without_unread(mut k: Kernel, mask: UInt32, env: UInt32) -> UInt32:
    """`env` without the values of variables that are not in `mask`."""
    var n = 32 - Int(count_leading_zeros(mask))  # the cells to look at
    var full = n == 32
    if full:
        n = 31  # keep the others
    var cells = Array[UInt32, 32](uninitialized=True)  # their values in the result
    var at = env
    var seen = 0
    var changed = 0  # how many of them to make again: up to the last value left out
    var rest = env  # what they go on top of
    while seen < n:
        ref cell = k.vals.envs.at(at)
        if cell.b == at:
            break
        at = cell.b
        var v = cell.a
        var unread = (mask >> UInt32(seen)) & 1 == 0
        cells.unsafe_get(seen) = UNREAD if unread else v
        seen += 1
        if unread and v != UNREAD:
            changed = seen
            rest = at
    if not full and not k.vals.is_root(at):
        changed = seen
        rest = k.vals.env_root(env)
    for i in reversed(range(changed)):
        rest = k.vals.push(rest, cells.unsafe_get(i))
    return rest


@always_inline
def memo_key(mut k: Kernel, e: UInt32, env: UInt32) -> UInt64:
    """The key of what is known about `e` in `env`, its `scope`. It leaves out the first cells of
    `env` that `e` does not read. How many they are depends only on `e`."""
    if not k.exprs.has_loose(e):
        return pair(e, env)
    return pair(e, k.vals.drop(env, Int(count_trailing_zeros(k.exprs.reads(e)))))


def root(mut k: Kernel, i: Int, levels: UInt32) raises Left -> UInt32:
    """The environment for the terms of constant `i` with the universe arguments `levels`."""
    var params = k.env.consts[i].params
    var env = k.vals.root(params, levels)
    if env != EMPTY32:
        return env
    walked(k, len(k.env.param_lists[Int(params)]))
    ref names = k.env.param_lists[Int(params)]
    var own = True  # each parameter stands for itself, as in ENV_NONE
    for j in range(len(names)):
        var l = k.lls.at(levels, j)
        own = own and k.levels.k(l) == .PARAM and k.levels.ga(l) == names[j]
    return k.vals.new_root(params, levels, own)


def level_in(mut k: Kernel, l: UInt32, env: UInt32) raises Left -> UInt32:
    """Level `l` with the universe arguments of `env`, as `LevelStore.instantiate`, but visiting a
    level shared by several others once."""
    var root = k.vals.env_root(env)
    if root == ENV_NONE or not k.levels.has_param(l):
        return l
    var key = pair(l, root)
    var hit = k.vals.level.get(key)
    if hit != EMPTY32:
        return hit
    enter(k)
    var kind = k.levels.k(l)
    var a = k.levels.ga(l)
    var r = l
    match kind:
        case .ZERO:
            pass
        case .PARAM:
            ref lparams = k.env.param_lists[Int(k.vals.root_params(root))]
            for i in range(len(lparams)):
                if lparams[i] == a:
                    r = k.lls.at(k.vals.root_levels(root), i)
                    break
            walked(k, len(k.env.param_lists[Int(k.vals.root_params(root))]))
        case .SUCC:
            r = k.levels.succ(level_in(k, a, root))
        case .MAX | .IMAX:
            var x = level_in(k, a, root)
            var y = level_in(k, k.levels.gb(l), root)
            r = k.levels.max_simp(x, y) if kind == .MAX else k.levels.imax_simp(x, y)
    k.vals.depth -= 1
    k.vals.level.put(key, r)
    return r


def levels_in(mut k: Kernel, ll: UInt32, env: UInt32) raises Left -> UInt32:
    """`level_in` for a list of levels."""
    var root = k.vals.env_root(env)
    if root == ENV_NONE or not k.lls.has_param(ll):
        return ll
    var key = pair(ll, root)
    var hit = k.vals.levels.get(key)
    if hit != EMPTY32:
        return hit
    var n = k.lls.size(ll)
    walked(k, n)
    var base = len(k.vals.stack)
    for i in range(n):
        var l = level_in(k, k.lls.at(ll, i), root)
        k.vals.stack.append(l)
    var r = k.lls.intern(Span(k.vals.stack)[base:], k.levels)
    k.vals.stack.shrink(base)
    k.vals.levels.put(key, r)
    return r


def constant(mut k: Kernel, name: UInt32, ll: UInt32) raises Left -> UInt32:
    """The value of a constant, which must be visible and get as many levels as it takes."""
    var i = k.env.find(name)
    if i < 0:
        raise Left("unknown constant")
    if len(k.env.consts[i].lparams) != k.lls.size(ll):
        raise Left("wrong number of universe levels")
    return k.vals.const(UInt32(i), ll)


@always_inline
def variable(mut k: Kernel, e: UInt32, env: UInt32) raises Left -> UInt32:
    """The value of the bound variable `e`."""
    var i = k.exprs.ga(e)
    walked(k, Int(i))
    return k.vals.bound(env, i)


@always_inline
def eval(mut k: Kernel, e: UInt32, env0: UInt32) raises Left -> UInt32:
    """The value of `e` in `env0`, with beta and `let` reduced at its head and in its arguments."""
    var kind = k.exprs.k(e)
    if kind == .BVAR:
        return variable(k, e, env0)
    debug_assert(k.exprs.temp_mark() < 0 or Int(e) < k.exprs.temp_mark(), "a value holds a temporary expression")
    var env = scope(k, e, env0)
    if kind == .LAM:
        return k.vals.closure(.LAM, e, trim(k, e, env))
    if kind == .PI:
        return k.vals.closure(.PI, e, trim(k, e, env))
    var key = memo_key(k, e, env)
    ref known = k.vals.evaluated.unsafe_get(k.vals.eval_slot(key))
    if known.key == key:
        return known.value
    return eval_new(k, e, env, key)


@no_inline
def eval_new(mut k: Kernel, e: UInt32, env: UInt32, key: UInt64) raises Left -> UInt32:
    """`eval` for a term that is not in its memo: `key` is its `memo_key`."""
    enter(k)
    var r: UInt32
    match k.exprs.k(e):
        case .APP:
            var base = len(k.vals.stack)
            var f = e
            while k.exprs.k(f) == .APP:
                var arg = k.exprs.gb(f)
                var x = eval(k, arg, env)
                k.vals.stack.append(x)
                f = k.exprs.ga(f)
            walked(k, len(k.vals.stack) - base)
            var fv = eval(k, f, env)
            var kind = k.vals.k(fv)
            if kind == .LAM or kind == .APP:
                r = apply_stack(k, fv, base)
            else:  # as `apply_stack`, without a call in the usual case
                r = k.vals.app_stack(fv, base)
        case .LET:
            var v = eval(k, k.exprs.gb(e), env)
            r = eval(k, k.exprs.gc(e), k.vals.push(env, v))
        case .PROJ:
            var s = eval(k, k.exprs.gc(e), env)
            r = k.vals.proj(k.vals.field(k.exprs.ga(e), k.exprs.gb(e)), s)
        case .CONST:
            r = constant(k, k.exprs.ga(e), levels_in(k, k.exprs.gb(e), env))
        case .SORT:
            r = k.vals.sort(level_in(k, k.exprs.ga(e), env))
        case .NAT:
            r = k.vals.nat(k.exprs.ga(e))
        case .STR:
            r = k.vals.str(k.exprs.ga(e))
        case .BVAR | .FVAR | .LAM | .PI:
            raise Left("unexpected expression")
    k.vals.depth -= 1
    k.vals.evaluated.unsafe_set(k.vals.eval_slot(key), Evaluated(key, r))
    return r


def apply_stack(mut k: Kernel, f0: UInt32, base: Int) raises Left -> UInt32:
    """Apply `f0` to the arguments on the stack above `base`, removing them."""
    var f = f0
    while len(k.vals.stack) > base:
        if k.vals.k(f) == .LAM:
            var body = k.vals.ga(f)
            var env = k.vals.gb(f)
            while len(k.vals.stack) > base and k.exprs.k(body) == .LAM:
                env = k.vals.push(env, k.vals.stack.pop())
                body = k.exprs.gb(body)
            f = eval(k, body, env)
        else:
            if k.vals.k(f) == .APP:
                walked(k, k.vals.nargs(f))
            return k.vals.app_stack(f, base)
    return f


def push_args(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """Put the arguments of `v` on the stack, and return its head."""
    if k.vals.k(v) != .APP:
        return v
    walked(k, k.vals.nargs(v))
    k.vals.push_args(v)
    return k.vals.ga(v)


def apply(mut k: Kernel, f: UInt32, x: UInt32) raises Left -> UInt32:
    k.vals.stack.append(x)
    return apply_stack(k, f, len(k.vals.stack) - 1)


def apply_range(mut k: Kernel, f: UInt32, v: UInt32, start: Int, end: Int) raises Left -> UInt32:
    """Apply `f` to the arguments of `v` from `start` to `end`."""
    var base = len(k.vals.stack)
    walked(k, end - start)
    for i in range(end - 1, start - 1, -1):
        k.vals.stack.append(k.vals.arg(v, i))
    return apply_stack(k, f, base)


def open(mut k: Kernel, v: UInt32, x: UInt32) raises Left -> UInt32:
    """The body of a lambda or Pi value with `x` as its variable."""
    var r = eval(k, k.exprs.gb(k.vals.ga(v)), k.vals.push(k.vals.gb(v), x))
    return value_type(k, r) if k.vals.k(v) == .LAM_TYPE else r


def domain(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The domain of a lambda or Pi value."""
    return eval(k, k.exprs.ga(k.vals.ga(v)), k.vals.gb(v))


@always_inline
def head(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    return k.vals.ga(v) if k.vals.k(v) == .APP else v


def head_levels(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The universe arguments of the constant at the head of `v`."""
    var f = head(k, v)
    return k.vals.gb(f)


def head_const(mut k: Kernel, v: UInt32) raises Left -> Int:
    """The index in the environment of the constant at the head of `v`, or -1."""
    var f = head(k, v)
    return Int(k.vals.ga(f)) if k.vals.k(f) == .CONST else -1


@always_inline
def count_args(mut k: Kernel, v: UInt32) raises Left -> Int:
    """How many arguments `v` has, for a loop that reads them with `k.vals.arg`."""
    if k.vals.k(v) != .APP:
        return 0
    var n = k.vals.nargs(v)
    walked(k, n)
    return n


# ---------------------------------------------------------------------------
# types of values
# ---------------------------------------------------------------------------


@always_inline
def value_type(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The type of the well-typed value `v`."""
    ref row = k.vals.cells.at(v)
    if row.kind == .LOCAL:
        return row.b
    if row.type != EMPTY32:
        return row.type
    return new_type(k, v)


@no_inline
def new_type(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`value_type` for a value whose type is not known."""
    var kind = k.vals.k(v)
    if kind == .LAM:
        return k.vals.closure(.LAM_TYPE, k.vals.ga(v), k.vals.gb(v))
    enter(k)
    var r: UInt32
    match kind:
        case .APP:
            var base = len(k.vals.stack)
            var f = push_args(k, v)
            r = value_type(k, f)
            while len(k.vals.stack) > base:
                if not k.vals.is_pi(r):
                    r = whnf(k, r)
                if k.vals.k(r) == .PI:
                    var body = k.vals.ga(r)
                    var env = k.vals.gb(r)
                    while len(k.vals.stack) > base and k.exprs.k(body) == .PI:
                        env = k.vals.push(env, k.vals.stack.pop())
                        body = k.exprs.gb(body)
                    r = eval(k, body, env)
                elif k.vals.k(r) == .LAM_TYPE:
                    r = open(k, r, k.vals.stack.pop())
                else:
                    raise Left("function expected")
        case .CONST:
            var i = Int(k.vals.ga(v))
            var env = root(k, i, k.vals.gb(v))
            r = eval(k, k.env.consts[i].type, env)
        case .PROJ:
            var s = k.vals.gb(v)
            var stype = value_type(k, s)
            r = proj_type(k, k.vals.ga(v), s, stype)
        case .SORT:
            r = k.vals.sort(k.levels.succ(k.vals.ga(v)))
        case .NAT:
            r = constant(k, k.n_Nat, 0)
        case .STR:
            r = constant(k, k.n_String, 0)
        case .PI | .LAM_TYPE:
            var d = domain(k, v)
            var u = sort_of(k, d)
            var b = open(k, v, k.vals.local(k.vals.dep(v), d))
            r = k.vals.sort(k.levels.imax_simp(u, sort_of(k, b)))
        case .LOCAL | .LAM:
            raise Left("unexpected value")
    k.vals.depth -= 1
    k.vals.cells.at(v).type = r
    return r


def sort_level(mut k: Kernel, t: UInt32) raises Left -> UInt32:
    """The level of the sort that `t` reduces to."""
    var s = whnf(k, t)
    if k.vals.k(s) != .SORT:
        raise Left("type expected")
    return k.vals.ga(s)


def sort_of(mut k: Kernel, t: UInt32) raises Left -> UInt32:
    """The level of the type of the type `t`."""
    return sort_level(k, value_type(k, t))


def is_prop(mut k: Kernel, t: UInt32) raises Left -> Bool:
    return k.levels.is_always_zero(sort_of(k, t))


def whnf_pi(mut k: Kernel, t: UInt32) raises Left -> UInt32:
    var r = t if k.vals.is_pi(t) else whnf(k, t)
    if not k.vals.is_pi(r):
        raise Left("function expected")
    return r


def proj_type(mut k: Kernel, field: UInt32, s: UInt32, stype: UInt32) raises Left -> UInt32:
    """The type of a projection of `s : stype`, with every check of `infer_proj`."""
    var sname = k.vals.struct_name(field)
    var idx = k.vals.field_index(field)
    var type = whnf(k, stype)
    var i = head_const(k, type)
    if i < 0 or k.env.consts[i].name != sname:
        raise Left("invalid projection: structure type mismatch")
    if k.env.consts[i].kind != .INDUCT or len(k.env.consts[i].ctors) != 1:
        raise Left("invalid projection: not a structure")
    if k.lean_438_rules and not k.env.consts[i].has_projections:
        raise Left("invalid projection: inductive type does not have projections")
    var nargs = count_args(k, type)
    var nparams = k.env.consts[i].num_params
    if nargs != nparams + k.env.consts[i].num_indices:
        raise Left("invalid projection: wrong number of arguments")
    var levels = head_levels(k, type)
    var c = constant(k, k.env.consts[i].ctors[0], levels)
    var r = value_type(k, c)
    walked(k, nparams + idx)
    for j in range(nparams):
        r = open(k, whnf_pi(k, r), k.vals.arg(type, j))
    var maybe_prop = not k.lean_438_rules and not k.levels.is_not_zero(sort_of(k, type))
    for j in range(idx):
        r = whnf_pi(k, r)
        if maybe_prop and reads_variable(k, k.vals.ga(r)):
            if not is_prop(k, domain(k, r)):
                raise Left("invalid projection: dependent data field of a proposition")
        r = open(k, r, k.vals.proj(k.vals.field(sname, UInt32(j)), s))
    var d = domain(k, whnf_pi(k, r))
    if maybe_prop and not is_prop(k, d):
        raise Left("invalid projection: data field of a proposition")
    return d


# ---------------------------------------------------------------------------
# checking
# ---------------------------------------------------------------------------


@always_inline
def in_every_declaration(k: Kernel, e: UInt32) -> Bool:
    """Whether what `check` finds about `e` in a safe declaration holds in every later one."""
    return not k.exprs.has_loose(e) and not k.exprs.has_lparam(e)


@always_inline
def checked_type(mut k: Kernel, e: UInt32, env: UInt32) -> UInt32:
    """The type of `e` if it is known to be well typed in `env`, else EMPTY32."""
    if in_every_declaration(k, e):
        var t = k.vals.checked_closed.get(e)
        if t != EMPTY32 or k.safety == .SAFE:
            return t
    return k.vals.checked.get(memo_key(k, e, env))


def remember_type(mut k: Kernel, e: UInt32, env: UInt32, type: UInt32):
    if k.safety == .SAFE and in_every_declaration(k, e):
        k.vals.checked_closed.put(e, type)
    else:
        var key = memo_key(k, e, env)
        k.vals.checked.put(key, type)


def check(mut k: Kernel, e: UInt32, env0: UInt32) raises Left -> UInt32:
    """The type of `e`, after checking that it is well typed. `env0` gives each bound variable a
    variable of its type, or its definition if a `let` binds it."""
    var kind = k.exprs.k(e)
    if kind == .BVAR:
        return value_type(k, variable(k, e, env0))
    var env = scope(k, e, env0)
    var hit = checked_type(k, e, env)
    if hit != EMPTY32:
        return hit
    return check_new(k, e, env)


@no_inline
def check_new(mut k: Kernel, e: UInt32, env: UInt32) raises Left -> UInt32:
    """`check` for a term that is not known to be well typed in `env`, its `scope`."""
    enter(k)
    var r: UInt32
    match k.exprs.k(e):
        case .APP:
            r = check_app(k, e, env)
        case .CONST:
            r = check_constant(k, e)
        case .LAM:
            _ = check_sort(k, k.exprs.ga(e), env)
            var d = eval(k, k.exprs.ga(e), env)
            var x = k.vals.local(k.vals.env_depth(env), d)
            _ = check(k, k.exprs.gb(e), k.vals.push(env, x))
            r = k.vals.closure(.LAM_TYPE, e, trim(k, e, env))
        case .PI:
            var u = check_sort(k, k.exprs.ga(e), env)
            var d = eval(k, k.exprs.ga(e), env)
            var x = k.vals.local(k.vals.env_depth(env), d)
            r = k.vals.sort(k.levels.imax_simp(u, check_sort(k, k.exprs.gb(e), k.vals.push(env, x))))
        case .LET:
            r = check(k, k.exprs.gc(e), check_let(k, e, env))
        case .SORT:
            var l = k.exprs.ga(e)
            if not k.level_params_ok(l):
                raise Left("undefined universe level parameter")
            r = k.vals.sort(k.levels.succ(l))
        case .NAT:
            if not k.nat_validated:
                raise Left("Nat literal without a validated Nat")
            r = constant(k, k.n_Nat, 0)
        case .STR:
            if not (k.env.contains(k.n_Char_ofNat) and k.env.contains(k.n_String_ofList)):
                raise Left("String literal without its primitives")
            r = constant(k, k.n_String, 0)
        case .PROJ:
            var stype = check(k, k.exprs.gc(e), env)
            var s = eval(k, k.exprs.gc(e), env)
            r = proj_type(k, k.vals.field(k.exprs.ga(e), k.exprs.gb(e)), s, stype)
        case .BVAR | .FVAR:
            raise Left("unexpected expression")
    k.vals.depth -= 1
    remember_type(k, e, env, r)
    return r


def check_sort(mut k: Kernel, e: UInt32, env: UInt32) raises Left -> UInt32:
    """Check that `e` is a type, and return the level of its sort."""
    return sort_level(k, check(k, e, env))


def check_constant(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    var ll = k.exprs.gb(e)
    var v = constant(k, k.exprs.ga(e), ll)
    ref c = k.env.consts[Int(k.vals.ga(v))]
    if c.safety == .UNSAFE and k.safety != .UNSAFE:
        raise Left("unsafe constant")
    if c.kind == .DEFN and c.safety == .PARTIAL and k.safety == .SAFE:
        raise Left("partial constant")
    for i in range(k.lls.size(ll)):
        if not k.level_params_ok(k.lls.at(ll, i)):
            raise Left("undefined universe level parameter")
    return value_type(k, v)


def check_let(mut k: Kernel, e: UInt32, env: UInt32) raises Left -> UInt32:
    """Check the type and the value of a `let`, and return the environment of its body."""
    _ = check_sort(k, k.exprs.ga(e), env)
    check_has_type(k, k.exprs.gb(e), env, eval(k, k.exprs.ga(e), env))
    return k.vals.push(env, eval(k, k.exprs.gb(e), env))


def check_app(mut k: Kernel, e: UInt32, env: UInt32) raises Left -> UInt32:
    var base = len(k.vals.pending)
    var f = e
    var t = EMPTY32
    while k.exprs.k(f) == .APP and t == EMPTY32:
        k.vals.pending.append(k.exprs.gb(f))
        f = k.exprs.ga(f)
        # the type of a prefix is rarely known; but a term with all those of a long one must not
        # take the square of its size
        if len(k.vals.pending) - base >= LONG_APP:
            t = checked_type(k, f, scope(k, f, env))
    walked(k, len(k.vals.pending) - base)
    if t == EMPTY32:
        t = check(k, f, env)
    while len(k.vals.pending) > base:
        t = whnf_pi(k, t)
        if k.vals.k(t) == .LAM_TYPE:
            var x = k.vals.pending.pop()
            check_arg(k, x, env, domain(k, t))
            t = open(k, t, eval(k, x, env))
            continue
        var pi = k.vals.ga(t)
        var pi_env = k.vals.gb(t)
        while len(k.vals.pending) > base and k.exprs.k(pi) == .PI:
            var x = k.vals.pending.pop()
            check_arg(k, x, env, eval(k, k.exprs.ga(pi), pi_env))
            # a variable that is not read may have any value
            pi_env = k.vals.push(pi_env, eval(k, x, env) if reads_variable(k, pi) else UNREAD)
            pi = k.exprs.gb(pi)
        t = eval(k, pi, pi_env)
    return t


def reads_variable(mut k: Kernel, e: UInt32) -> Bool:
    """Whether the body of the binder `e` reads its variable. It may be True if it does not."""
    var body = k.exprs.gb(e)
    return k.exprs.reads(body) & 1 == 1


def check_arg(mut k: Kernel, e: UInt32, env: UInt32, type: UInt32) raises Left:
    if not k.is_app_of_arity(e, k.n_eagerReduce, 2):
        return check_has_type(k, e, env, type)
    var t = check(k, e, env)
    var saved = k.vals.eager
    k.vals.eager = True
    if not is_def_eq(k, type, t):
        raise Left("type mismatch")
    k.vals.eager = saved


@always_inline
def check_has_type(mut k: Kernel, e: UInt32, env: UInt32, type: UInt32) raises Left:
    """Check that `e` is well typed and has type `type`."""
    var kind = k.exprs.k(e)
    if kind == .LAM or kind == .LET:
        check_body(k, e, scope(k, e, env), type)
    else:
        check_type(k, e, scope(k, e, env), type)


@always_inline
def check_type(mut k: Kernel, e: UInt32, env: UInt32, type: UInt32) raises Left:
    """`check_has_type` by comparing `type` with the type of `e`, in its `scope`."""
    if not is_def_eq(k, type, check(k, e, env)):
        raise Left("type mismatch")


@no_inline
def check_body(mut k: Kernel, e: UInt32, env: UInt32, type: UInt32) raises Left:
    """`check_has_type` for a lambda or `let`, in its `scope`. A lambda is checked with the variable
    and the type that comparing its type with `type` would use, so its body is typed once."""
    if k.exprs.k(e) == .LET:
        enter(k)
        check_has_type(k, k.exprs.gc(e), check_let(k, e, env), type)
        k.vals.depth -= 1
        return
    if checked_type(k, e, env) != EMPTY32:
        return check_type(k, e, env, type)
    var t = type if k.vals.is_pi(type) else whnf(k, type)
    if not k.vals.is_pi(t):
        return check_type(k, e, env, type)
    enter(k)
    _ = check_sort(k, k.exprs.ga(e), env)
    var d = eval(k, k.exprs.ga(e), env)
    if not is_def_eq(k, domain(k, t), d):
        raise Left("type mismatch")
    var x = k.vals.local(max(k.vals.env_depth(env), k.vals.dep(t)), d)
    check_has_type(k, k.exprs.gb(e), k.vals.push(env, x), open(k, t, x))
    k.vals.depth -= 1
    remember_type(k, e, env, k.vals.closure(.LAM_TYPE, e, trim(k, e, env)))


# ---------------------------------------------------------------------------
# literals
# ---------------------------------------------------------------------------


def nat_index(mut k: Kernel, v: UInt32) -> UInt32:
    """The number of the Nat literal `v` (or `Nat.zero`) in `k.nats`, else NONE."""
    if k.vals.k(v) == .NAT:
        return k.vals.ga(v)
    if is_name(k, v, k.n_Nat_zero):
        return k.intern_nat(BigNat.zero())
    return NONE


@always_inline
def is_name(k: Kernel, v: UInt32, name: UInt32) -> Bool:
    """Whether `v` is the constant `name`."""
    return k.vals.k(v) == .CONST and k.env.consts[Int(k.vals.ga(v))].name == name


def nat_pred(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The predecessor of a Nat literal, which must not be zero."""
    var n = k.nat_at(k.vals.ga(v))
    charge(k, n.bit_length() // 64)
    return k.vals.nat(k.intern_nat(nat_sub(n, BigNat.from_u64(1))))


def nat_lit_to_ctor(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    if k.nat_is_zero(k.vals.ga(v)):
        return constant(k, k.n_Nat_zero, 0)
    return k.vals.app(constant(k, k.n_Nat_succ, 0), nat_pred(k, v))


def str_lit_to_ctor(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    var s = k.str_at(k.vals.ga(v))
    charge(k, 8 * s.byte_length())  # each character makes several values
    var levels: List[UInt32] = [k.levels.zero()]
    var ll = k.lls.intern(levels, k.levels)
    var char = constant(k, k.n_Char, 0)
    var cons = k.vals.app(constant(k, k.n_List_cons, ll), char)
    var of_nat = constant(k, k.n_Char_ofNat, 0)
    var r = k.vals.app(constant(k, k.n_List_nil, ll), char)
    var points = List[UInt64]()
    for c in s.codepoints():
        points.append(UInt64(Int(c)))
    for i in range(len(points) - 1, -1, -1):
        var c = k.vals.app(of_nat, k.vals.nat(k.intern_nat(BigNat.from_u64(points[i]))))
        r = k.vals.app(k.vals.app(cons, c), r)
    return k.vals.app(constant(k, k.n_String_ofList, 0), r)


# ---------------------------------------------------------------------------
# weak head reduction
# ---------------------------------------------------------------------------


def ctor_of(mut k: Kernel, v: UInt32) raises Left -> Int:
    """The index of the constructor that `v` applies, or -1."""
    var i = head_const(k, v)
    return i if i >= 0 and k.env.consts[i].kind == .CTOR else -1


def to_ctor_when_k(mut k: Kernel, rec: Int, v: UInt32) raises Left -> UInt32:
    var type = whnf(k, value_type(k, v))
    var i = head_const(k, type)
    if i < 0 or k.env.consts[i].name != k.env.consts[rec].induct or len(k.env.consts[i].ctors) == 0:
        return v
    var nargs = count_args(k, type)
    var nparams = k.env.consts[rec].num_params
    if nparams > nargs:
        return v
    var levels = head_levels(k, type)
    var c = constant(k, k.env.consts[i].ctors[0], levels)
    c = apply_range(k, c, type, 0, nparams)
    return c if is_def_eq(k, type, value_type(k, c)) else v


def to_ctor_when_struct(mut k: Kernel, induct: UInt32, v: UInt32) raises Left -> UInt32:
    if not is_non_rec_structure(k, induct) or ctor_of(k, v) >= 0:
        return v
    var type = whnf(k, value_type(k, v))
    var i = head_const(k, type)
    if i < 0 or k.env.consts[i].name != induct or len(k.env.consts[i].ctors) == 0:
        return v
    if not k.lean_438_rules and not k.levels.is_not_zero(sort_of(k, type)):
        return v
    var levels = head_levels(k, type)
    var r = constant(k, k.env.consts[i].ctors[0], levels)
    ref ctor = k.env.consts[Int(k.vals.ga(r))]
    var nparams = ctor.num_params
    var nfields = ctor.num_fields
    var nargs = count_args(k, type)
    walked(k, nparams + nfields)
    var base = len(k.vals.stack)
    for j in range(nfields - 1, -1, -1):
        k.vals.stack.append(k.vals.proj(k.vals.field(induct, UInt32(j)), v))
    for j in range(min(nparams, nargs) - 1, -1, -1):
        k.vals.stack.append(k.vals.arg(type, j))
    return apply_stack(k, r, base)


def reduce_rec(mut k: Kernel, v: UInt32, rec: Int) raises Left -> UInt32:
    """`inductive_reduce_rec`: `v` applies the recursor `rec`. NONE if it does not reduce."""
    if k.lean_438_rules:
        if len(k.env.consts[rec].rule_ctor) == 0:
            return NONE
        var i = k.env.find(k.env.consts[rec].induct)
        if i < 0 or not k.env.consts[i].has_large_elim:
            return NONE
    var before = k.env.consts[rec].num_params + k.env.consts[rec].num_motives + k.env.consts[rec].num_minors
    var major_idx = before + k.env.consts[rec].num_indices
    var nargs = count_args(k, v)
    if major_idx >= nargs:
        return NONE
    var major = k.vals.arg(v, major_idx)
    if k.env.consts[rec].k:
        major = to_ctor_when_k(k, rec, major)
    if not k.lean_438_rules or not is_prop(k, value_type(k, major)):
        major = whnf(k, major)
    if k.vals.k(major) == .NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, major)
    elif k.vals.k(major) == .STR:
        major = whnf(k, str_lit_to_ctor(k, major))
    else:
        major = to_ctor_when_struct(k, k.env.consts[rec].induct, major)
    var c = head_const(k, major)
    if c < 0:
        return NONE
    walked(k, len(k.env.consts[rec].rule_ctor))
    ref r = k.env.consts[rec]
    for j in range(len(r.rule_ctor)):
        if r.rule_ctor[j] != k.env.consts[c].name:
            continue
        var nfields = r.rule_nfields[j]
        var nf = count_args(k, major)
        if nfields > nf:
            return NONE
        var env = root(k, rec, head_levels(k, v))
        var rhs = eval(k, k.env.consts[rec].rule_rhs[j], env)
        var base = len(k.vals.stack)
        for q in range(nargs - 1, major_idx, -1):
            k.vals.stack.append(k.vals.arg(v, q))
        for q in range(nf - 1, nf - nfields - 1, -1):
            k.vals.stack.append(k.vals.arg(major, q))
        for q in range(before - 1, -1, -1):
            k.vals.stack.append(k.vals.arg(v, q))
        return apply_stack(k, rhs, base)
    return NONE


def reduce_quot(mut k: Kernel, v: UInt32, i: Int) raises Left -> UInt32:
    """`quot_reduce_rec`: `v` applies the quotient constant `i`. NONE if it does not reduce."""
    var mk_pos: Int
    if k.env.consts[i].name == k.n_Quot_lift:
        mk_pos = 5
    elif k.env.consts[i].name == k.n_Quot_ind:
        mk_pos = 4
    else:
        return NONE
    var nargs = count_args(k, v)
    if not k.env.quot_init or mk_pos >= nargs:
        return NONE
    var mk = whnf(k, k.vals.arg(v, mk_pos))
    if count_args(k, mk) != 3 or not is_name(k, head(k, mk), k.n_Quot_mk):
        return NONE
    return apply_range(k, apply(k, k.vals.arg(v, 3), k.vals.arg(mk, 2)), v, mk_pos + 1, nargs)


def reduce_proj_core(mut k: Kernel, field: UInt32, s: UInt32) raises Left -> UInt32:
    """The field of the constructor application `s`, or NONE."""
    var c = whnf(k, str_lit_to_ctor(k, s)) if k.vals.k(s) == .STR else s
    var i = ctor_of(k, c)
    if i < 0 or k.env.consts[i].induct != k.vals.struct_name(field):
        return NONE
    var nargs = count_args(k, c)
    var n = k.env.consts[i].num_params + k.vals.field_index(field)
    return k.vals.arg(c, n) if n < nargs else NONE


@always_inline
def whnf_core(mut k: Kernel, v: UInt32, cheap: Bool = False) raises Left -> UInt32:
    """Weak head reduction without unfolding definitions. With `cheap`, the structure of a
    projection is reduced in the same way, not by `whnf`."""
    ref row = k.vals.cells.at(v)
    if row.kind != .APP and row.kind != .PROJ:
        return v
    var hit = row.core_cheap if cheap else row.core
    return hit if hit != EMPTY32 else new_core(k, v, cheap)


@no_inline
def new_core(mut k: Kernel, v: UInt32, cheap: Bool) raises Left -> UInt32:
    """`whnf_core` for an application or projection whose result is not known."""
    enter(k)
    var r = v
    match k.vals.k(v):
        case .PROJ:
            var s = k.vals.gb(v)
            s = whnf_core(k, s, True) if cheap else whnf(k, s)
            var m = reduce_proj_core(k, k.vals.ga(v), s)
            if m != NONE:
                r = whnf_core(k, m, cheap)
        case .APP:
            var f = head(k, v)
            if k.vals.k(f) == .PROJ:
                var g = whnf_core(k, f, cheap)
                if g != f:
                    var base = len(k.vals.stack)
                    _ = push_args(k, v)
                    r = whnf_core(k, apply_stack(k, g, base), cheap)
            elif k.vals.k(f) == .CONST:
                var i = Int(k.vals.ga(f))
                var m = NONE
                if k.env.consts[i].kind == .REC:
                    m = reduce_rec(k, v, i)
                elif k.env.consts[i].kind == .QUOT:
                    m = reduce_quot(k, v, i)
                if m != NONE:
                    r = whnf_core(k, m, cheap)
        case .SORT | .NAT | .STR | .LOCAL | .CONST | .LAM | .PI | .LAM_TYPE:
            raise Left("unexpected value")
    k.vals.depth -= 1
    if cheap:
        k.vals.cells.at(v).core_cheap = r
    else:
        k.vals.cells.at(v).core = r
    return r


def delta_index(mut k: Kernel, v: UInt32) raises Left -> Int:
    """The index of the definition or theorem at the head of `v`, or -1."""
    var i = head_const(k, v)
    return i if i >= 0 and k.env.consts[i].has_delta() else -1


def reduce_cases_on(mut k: Kernel, v: UInt32, i: Int) raises Left -> UInt32:
    """The branch that the `casesOn` application `v` takes, or NONE."""
    var nargs = count_args(k, v)
    var arity = k.env.consts[i].cases_arity
    if nargs < arity:
        return NONE
    var major = whnf(k, k.vals.arg(v, k.env.consts[i].cases_major))
    if k.vals.k(major) == .NAT:
        if not k.nat_validated:
            return NONE
        major = nat_lit_to_ctor(k, major)
    var c = head_const(k, major)
    if c < 0:
        return NONE
    walked(k, len(k.env.consts[k.env.consts[i].cases_rec].rule_ctor))
    ref rec = k.env.consts[k.env.consts[i].cases_rec]
    for j in range(len(rec.rule_ctor)):
        if rec.rule_ctor[j] != k.env.consts[c].name:
            continue
        var nfields = rec.rule_nfields[j]
        var nf = count_args(k, major)
        if nf < nfields:
            return NONE
        var minor = k.vals.arg(v, k.env.consts[i].cases_minors[j])
        var base = len(k.vals.stack)
        for q in range(nargs - 1, arity - 1, -1):
            k.vals.stack.append(k.vals.arg(v, q))
        for q in range(nf - 1, nf - nfields - 1, -1):
            k.vals.stack.append(k.vals.arg(major, q))
        return apply_stack(k, minor, base)
    return NONE


def unfold_definition(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`v` with its head unfolded, or NONE."""
    var i = delta_index(k, v)
    if i < 0:
        return NONE
    if k.env.consts[i].cases_rec >= 0:
        var branch = reduce_cases_on(k, v, i)
        if branch != NONE:
            return branch
    var env = root(k, i, head_levels(k, v))
    var f = eval(k, k.env.consts[i].value, env)
    var base = len(k.vals.stack)
    _ = push_args(k, v)
    return apply_stack(k, f, base)


def native_nat_op(k: Kernel, v: UInt32) -> UInt32:
    """The name of the native Nat operation that `v` applies to two arguments, or NONE."""
    if not k.nat_validated or k.vals.k(v) != .APP or k.vals.nargs(v) != 2:
        return NONE
    var f = k.vals.ga(v)
    if k.vals.k(f) != .CONST or k.vals.gb(f) != 0:
        return NONE
    var name = k.env.consts[Int(k.vals.ga(f))].name
    return name if is_nat_bin_op(k, name) and k.native_nat_op(name) else NONE


def reduce_nat(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    if not k.nat_validated or k.vals.k(v) != .APP:
        return NONE
    if k.vals.nargs(v) == 1 and is_name(k, k.vals.ga(v), k.n_Nat_succ):
        var n = nat_index(k, whnf(k, k.vals.arg(v, 0)))
        if n == NONE:
            return NONE
        var pred = k.nat_at(n)
        charge(k, pred.bit_length() // 64)
        return k.vals.nat(k.intern_nat(nat_add(pred, BigNat.from_u64(1))))
    var op = native_nat_op(k, v)
    if op == NONE:
        return NONE
    var x = nat_index(k, whnf(k, k.vals.arg(v, 0)))
    if x == NONE:
        return NONE
    var y = nat_index(k, whnf(k, k.vals.arg(v, 1)))
    if y == NONE:
        return NONE
    var r: UInt32
    try:
        r = nat_bin_op(k, op, k.nat_at(x), k.nat_at(y))
    except:
        raise Left("Nat operation too large, or no steps left")
    if r == NONE:
        return NONE
    # not `eval`: its cache outlives the declaration, and this expression does not
    if k.exprs.k(r) == .NAT:
        return k.vals.nat(k.exprs.ga(r))
    return constant(k, k.exprs.ga(r), k.exprs.gb(r))


@always_inline
def whnf(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    ref row = k.vals.cells.at(v)
    match row.kind:
        case .SORT | .NAT | .STR | .LOCAL | .LAM | .PI | .LAM_TYPE:
            return v
        case .CONST | .APP | .PROJ:
            return row.full if row.full != EMPTY32 else new_whnf(k, v)


@no_inline
def new_whnf(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`whnf` for a value whose result is not known."""
    enter(k)
    var t = v
    while True:
        charge(k, 1)
        t = whnf_core(k, t)
        var n = reduce_nat(k, t)
        if n != NONE:
            t = n
            break
        var u = unfold_definition(k, t)
        if u == NONE:
            break
        t = u
    k.vals.depth -= 1
    k.vals.cells.at(v).full = t
    return t


# ---------------------------------------------------------------------------
# definitional equality
# ---------------------------------------------------------------------------


@always_inline
def unordered(t: UInt32, s: UInt32) -> UInt64:
    return pair(min(t, s), max(t, s))


@always_inline
def is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    """Whether two well-typed values are definitionally equal. False if that is not found."""
    return t == s or compare(k, t, s)


def compare(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    """`is_def_eq` for values with different ids."""
    var key = unordered(t, s)
    var hit = k.vals.equal.get(key)
    if hit == 1 or (hit == 0 and not k.vals.eager):
        return hit == 1
    enter(k)
    var r = is_def_eq_core(k, t, s)
    k.vals.depth -= 1
    k.vals.equal.put(key, UInt32(1) if r else UInt32(0))
    return r


def quick_is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Int:
    if t == s:
        return LTRUE
    var tk = k.vals.k(t)
    var sk = k.vals.k(s)
    if (tk == .LAM and sk == .LAM) or (k.vals.is_pi(t) and k.vals.is_pi(s)):
        return LTRUE if is_def_eq_binding(k, t, s) else LFALSE
    if tk == .SORT and sk == .SORT:
        return LTRUE if level_equiv(k, k.vals.ga(t), k.vals.ga(s)) else LFALSE
    if (tk == .NAT and sk == .NAT) or (tk == .STR and sk == .STR):
        return LFALSE
    return LUNDEF


def is_def_eq_binding(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    var d = domain(k, s)
    if not is_def_eq(k, domain(k, t), d):
        return False
    var x = k.vals.local(max(k.vals.dep(t), k.vals.dep(s)), d)
    var tb = open(k, t, x)
    return is_def_eq(k, tb, open(k, s, x))


def is_def_eq_args(mut k: Kernel, t0: UInt32, s0: UInt32) raises Left -> Bool:
    """Whether two applications have the same number of arguments, and equal ones."""
    var n = k.vals.nargs(t0)
    if n != k.vals.nargs(s0):
        return False
    walked(k, n)
    for i in range(n - 1, -1, -1):
        if not is_def_eq(k, k.vals.arg(t0, i), k.vals.arg(s0, i)):
            return False
    return True


def compare_args(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Int:
    """Compare two applications of one constant by their arguments, before reducing them: for a
    definition, in a limited number of steps. LFALSE only for inductive types: they do not reduce, are
    not proofs, and no eta rule applies to them."""
    if k.vals.k(t) != .APP or k.vals.k(s) != .APP:
        return LUNDEF
    var f = head(k, t)
    var g = head(k, s)
    if k.vals.k(f) != .CONST or k.vals.k(g) != .CONST or k.vals.ga(f) != k.vals.ga(g):
        return LUNDEF
    ref c = k.env.consts[Int(k.vals.ga(f))]
    if c.kind == .INDUCT:
        var same = levels_equiv(k, k.vals.gb(f), k.vals.gb(g)) and is_def_eq_args(k, t, s)
        return LTRUE if same else LFALSE
    if c.kind != .DEFN or c.unfold_first:  # theorems are proofs
        return LUNDEF
    var steps = ARGS_STEPS if c.hint_kind == .REGULAR else ABBREV_ARGS_STEPS
    var same = levels_equiv(k, k.vals.gb(f), k.vals.gb(g)) and try_args(k, t, s, steps)
    return LTRUE if same else LUNDEF


def try_args(mut k: Kernel, t: UInt32, s: UInt32, steps: Int) raises Left -> Bool:
    """`is_def_eq_args` within a number of steps; False if they do not suffice."""
    var key = unordered(t, s)
    if k.vals.wasted >= WASTED_ARGS_STEPS or k.vals.failure.contains(key):
        return False
    var start = k.steps
    var limit = k.step_limit
    var stack = len(k.vals.stack)
    var pending = len(k.vals.pending)
    var depth = k.vals.depth
    var eager = k.vals.eager
    k.step_limit = min(limit, k.steps + steps)
    var same = False
    var answer = DIFFERENT
    try:
        same = is_def_eq_args(k, t, s)
    except err:
        if k.steps > k.step_limit and k.step_limit == limit:
            raise err^
        answer = UNDECIDED
        k.steps = min(k.steps, k.step_limit)  # as in `fast_accepts`
        k.vals.wasted += k.steps - start
        k.vals.stack.shrink(stack)
        k.vals.pending.shrink(pending)
        k.vals.depth = depth
        k.vals.eager = eager
    k.step_limit = limit
    if not same:
        k.vals.failure.put(key, answer)
    return same


def level_equiv(mut k: Kernel, x: UInt32, y: UInt32) raises Left -> Bool:
    if x == y:
        return True
    var visits = min(k.levels.visits[Int(x)] + k.levels.visits[Int(y)], 16 * ATTEMPT_STEPS)
    charge(k, visits * visits // 256)  # to normalize a level may take the square of its size
    try:
        return levels_equiv_counted(k, x, y)
    except:
        raise Left(SOFT_LIMIT)


def levels_equiv(mut k: Kernel, a: UInt32, b: UInt32) raises Left -> Bool:
    """Whether two lists of levels are equivalent."""
    if a == b:
        return True
    if k.lls.size(a) != k.lls.size(b):
        return False
    walked(k, k.lls.size(a))
    for i in range(k.lls.size(a)):
        var x = k.lls.at(a, i)
        var y = k.lls.at(b, i)
        if not level_equiv(k, x, y):
            return False
    return True


def delta(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    return whnf_core(k, unfold_definition(k, v), True)


def try_unfold_proj_app(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    if k.vals.k(head(k, v)) != .PROJ:
        return NONE
    var r = whnf_core(k, v)
    return r if r != v else NONE


def has_argument(mut k: Kernel, v: UInt32, x: UInt32) raises Left -> Bool:
    var n = k.vals.nargs(v) if k.vals.k(v) == .APP else 0
    walked(k, n)
    for i in range(n):
        if k.vals.arg(v, i) == x:
            return True
    return False


def lazy_delta_step(mut k: Kernel, mut t: UInt32, mut s: UInt32) raises Left -> Int:
    """`lazy_delta_reduction_step`: unfold `t` or `s`, or both, and compare them quickly."""
    var i = delta_index(k, t)
    var j = delta_index(k, s)
    if i < 0 and j < 0:
        return RS_UNKNOWN
    charge(k, 1)
    var unfold_t = i >= 0
    var unfold_s = j >= 0
    if j < 0:
        var u = try_unfold_proj_app(k, s)
        if u != NONE:
            s = u
            unfold_t = False
    elif i < 0:
        var u = try_unfold_proj_app(k, t)
        if u != NONE:
            t = u
            unfold_s = False
    else:
        ref c = k.env.consts[i]
        ref d = k.env.consts[j]
        if hint_lt(c.hint_kind, c.hint_height, d.hint_kind, d.hint_height):
            unfold_t = has_argument(k, t, s)
            unfold_s = not unfold_t
        elif hint_lt(d.hint_kind, d.hint_height, c.hint_kind, c.hint_height):
            unfold_s = has_argument(k, s, t)
            unfold_t = not unfold_s
        elif i == j and k.vals.k(t) == .APP and k.vals.k(s) == .APP and c.hint_kind == .REGULAR and not c.unfold_first:
            var key = unordered(t, s)
            if k.vals.failure.get(key) != DIFFERENT:
                if levels_equiv(k, head_levels(k, t), head_levels(k, s)) and is_def_eq_args(k, t, s):
                    return RS_TRUE
                k.vals.failure.put(key, DIFFERENT)
    if unfold_t:
        t = delta(k, t)
    if unfold_s:
        s = delta(k, s)
    var q = quick_is_def_eq(k, t, s)
    if q == LUNDEF:
        return RS_CONTINUE
    return RS_TRUE if q == LTRUE else RS_FALSE


def nat_succ_of(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The Nat that `v` is the successor of, or NONE."""
    if k.vals.k(v) == .NAT:
        return NONE if k.nat_is_zero(k.vals.ga(v)) else nat_pred(k, v)
    if k.vals.k(v) == .APP and k.vals.nargs(v) == 1 and is_name(k, k.vals.ga(v), k.n_Nat_succ):
        return k.vals.arg(v, 0)
    return NONE


def is_nat_zero(k: Kernel, v: UInt32) -> Bool:
    return is_name(k, v, k.n_Nat_zero) or (k.vals.k(v) == .NAT and k.nat_is_zero(k.vals.ga(v)))


def is_def_eq_offset(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Int:
    if not k.nat_validated:
        return LUNDEF
    if is_nat_zero(k, t) and is_nat_zero(k, s):
        return LTRUE
    var tp = nat_succ_of(k, t)
    if tp == NONE:
        return LUNDEF
    var sp = nat_succ_of(k, s)
    if sp == NONE:
        return LUNDEF
    return LTRUE if is_def_eq(k, tp, sp) else LFALSE


def lazy_delta_reduction(mut k: Kernel, mut t: UInt32, mut s: UInt32) raises Left -> Int:
    while True:
        var r = is_def_eq_offset(k, t, s)
        if r != LUNDEF:
            return RS_TRUE if r == LTRUE else RS_FALSE
        if k.vals.eager or (k.vals.dep(t) == 0 and k.vals.dep(s) == 0):
            var u = reduce_nat(k, t)
            if u != NONE:
                return RS_TRUE if is_def_eq(k, u, s) else RS_FALSE
            u = reduce_nat(k, s)
            if u != NONE:
                return RS_TRUE if is_def_eq(k, t, u) else RS_FALSE
        var step = lazy_delta_step(k, t, s)
        if step != RS_CONTINUE:
            return step


def lazy_delta_proj_reduction(mut k: Kernel, t0: UInt32, s0: UInt32, field: UInt32) raises Left -> Bool:
    """Whether `field` of `t0` and of `s0` are equal."""
    var t = t0
    var s = s0
    var step = RS_CONTINUE
    while step == RS_CONTINUE:
        step = lazy_delta_step(k, t, s)
    if step == RS_TRUE:
        return True
    var tf = reduce_proj_core(k, field, t)
    if tf != NONE:
        var sf = reduce_proj_core(k, field, s)
        if sf != NONE:
            return is_def_eq(k, tf, sf)
    return is_def_eq(k, t, s)


def is_def_eq_app(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    if k.vals.k(t) != .APP or k.vals.k(s) != .APP:
        return False
    return is_def_eq(k, head(k, t), head(k, s)) and is_def_eq_args(k, t, s)


def try_eta_expansion(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    if k.vals.k(t) == .LAM and k.vals.k(s) != .LAM:
        var type = whnf(k, value_type(k, s))
        if not k.vals.is_pi(type):
            return False
        var d = domain(k, type)
        if not is_def_eq(k, domain(k, t), d):
            return False
        var x = k.vals.local(max(k.vals.dep(t), k.vals.dep(s)), d)
        return is_def_eq(k, open(k, t, x), apply(k, s, x))
    if not k.lean_438_rules or k.vals.k(t) == .LAM:
        return False
    # A recursor that lacks its major premise, and may not need it to reduce.
    var i = head_const(k, s)
    if i < 0 or k.env.consts[i].kind != .REC or len(k.env.consts[i].rule_ctor) == 0:
        return False
    if not k.env.consts[i].k and not is_non_rec_structure(k, k.env.consts[i].induct):
        return False
    ref rec = k.env.consts[i]
    var missing = rec.num_params + rec.num_motives + rec.num_minors + rec.num_indices + 1 - count_args(k, s)
    if missing <= 0:
        return False
    # Compare both applied to the missing arguments, once the recursor is known to reduce.
    var type = value_type(k, s)
    if not is_def_eq(k, value_type(k, t), type):
        return False
    var ta = t
    var sa = s
    var level = max(k.vals.dep(t), k.vals.dep(s))
    walked(k, missing)
    for _ in range(missing):
        type = whnf(k, type)
        if not k.vals.is_pi(type):
            return False
        var x = k.vals.local(level, domain(k, type))
        level += 1
        ta = apply(k, ta, x)
        sa = apply(k, sa, x)
        type = open(k, type, x)
    var reduced = reduce_rec(k, sa, i)
    return reduced != NONE and is_def_eq(k, ta, reduced)


def try_eta_struct(mut k: Kernel, t0: UInt32, s0: UInt32) raises Left -> Bool:
    var t = t0
    var s = s0
    var i = ctor_of(k, s)
    if i < 0 or not is_non_rec_structure(k, k.env.consts[i].induct):
        return False
    var nparams = k.env.consts[i].num_params
    var missing = nparams + k.env.consts[i].num_fields - count_args(k, s)
    if missing < 0 or (missing > 0 and not k.lean_438_rules):
        return False
    var type = value_type(k, s)
    if not is_def_eq(k, value_type(k, t), type):
        return False
    var level = max(k.vals.dep(t), k.vals.dep(s))
    walked(k, missing)
    for _ in range(missing):
        type = whnf(k, type)
        if not k.vals.is_pi(type):
            return False
        var x = k.vals.local(level, domain(k, type))
        level += 1
        t = apply(k, t, x)
        s = apply(k, s, x)
        type = open(k, type, x)
    var nargs = count_args(k, s)
    for j in range(nparams, nargs):
        var field = k.vals.field(k.env.consts[i].induct, UInt32(j - nparams))
        if not is_def_eq(k, k.vals.proj(field, t), k.vals.arg(s, j)):
            return False
    return True


def try_string_lit_expansion(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    if k.vals.k(t) != .STR or k.vals.k(s) != .APP or k.vals.nargs(s) != 1 or not is_name(k, k.vals.ga(s), k.n_String_ofList):
        return False
    return is_def_eq(k, str_lit_to_ctor(k, t), s)


def is_unit_like(mut k: Kernel, type0: UInt32) raises Left -> Bool:
    """Whether all values of a type are equal (`_is_unit_like` with the rules of Lean 4.38, else
    a structure without fields)."""
    enter(k)
    var r = is_unit_like_core(k, type0)
    k.vals.depth -= 1
    return r


def is_unit_like_core(mut k: Kernel, type0: UInt32) raises Left -> Bool:
    var type = whnf(k, type0)
    if k.lean_438_rules:
        while k.vals.is_pi(type):
            charge(k, 1)  # `T := A → T`, unsafe, is not checked yet
            type = whnf(k, open(k, type, k.vals.local(k.vals.dep(type), domain(k, type))))
    var i = head_const(k, type)
    if i < 0 or k.env.consts[i].kind != .INDUCT or not is_non_rec_structure(k, k.env.consts[i].name):
        return False
    var levels = head_levels(k, type)
    var c = constant(k, k.env.consts[i].ctors[0], levels)
    ref ctor = k.env.consts[Int(k.vals.ga(c))]
    if not k.lean_438_rules:
        return ctor.num_fields == 0
    var num_params = ctor.num_params
    var nargs = count_args(k, type)
    if nargs != num_params:
        return False
    var fields = value_type(k, c)
    for j in range(nargs):
        fields = open(k, whnf_pi(k, fields), k.vals.arg(type, j))
    fields = whnf(k, fields)
    while k.vals.is_pi(fields):
        charge(k, 1)
        var d = domain(k, fields)
        if not is_prop(k, d) and not is_unit_like(k, d):
            return False
        fields = whnf(k, open(k, fields, k.vals.local(k.vals.dep(fields), d)))
    return True


def is_def_eq_core(mut k: Kernel, t0: UInt32, s0: UInt32) raises Left -> Bool:
    """The rules of `is_def_eq_core` in the same order, after `compare_args`."""
    var q = quick_is_def_eq(k, t0, s0)
    if q == LUNDEF:
        q = compare_args(k, t0, s0)
    if q != LUNDEF:
        return q == LTRUE
    if (k.vals.dep(t0) == 0 or k.vals.eager) and is_name(k, s0, k.n_Bool_true) and whnf(k, t0) == s0:
        return True
    var t = whnf_core(k, t0, True)
    var s = whnf_core(k, s0, True)
    if t != t0 or s != s0:
        q = quick_is_def_eq(k, t, s)
        if q != LUNDEF:
            return q == LTRUE
    var type = value_type(k, t)
    if is_prop(k, type):
        return is_def_eq(k, type, value_type(k, s))
    var r = lazy_delta_reduction(k, t, s)
    if r == RS_TRUE or r == RS_FALSE:
        return r == RS_TRUE
    var tk = k.vals.k(t)
    var sk = k.vals.k(s)
    if tk == .CONST and sk == .CONST and k.vals.ga(t) == k.vals.ga(s):
        if levels_equiv(k, k.vals.gb(t), k.vals.gb(s)):
            return True
    if tk == .PROJ and sk == .PROJ and k.vals.ga(t) == k.vals.ga(s):
        if lazy_delta_proj_reduction(k, k.vals.gb(t), k.vals.gb(s), k.vals.ga(t)):
            return True
    var tn = whnf_core(k, t)
    var sn = whnf_core(k, s)
    if tn != t or sn != s:
        return is_def_eq(k, tn, sn)
    if is_def_eq_app(k, t, s):
        return True
    if try_eta_expansion(k, t, s) or try_eta_expansion(k, s, t):
        return True
    if try_eta_struct(k, t, s) or try_eta_struct(k, s, t):
        return True
    if try_string_lit_expansion(k, t, s) or try_string_lit_expansion(k, s, t):
        return True
    type = whnf(k, value_type(k, t))
    return is_unit_like(k, type) and is_def_eq(k, type, value_type(k, s))
