"""The fast engine (docs/NBE.md): it accepts a declaration or leaves it to the checker of
tc.mojo, which decides from scratch, so every rejection and every message comes from there.

It follows tc.mojo rule by rule, on values (values.mojo) instead of expressions: `check` is `infer`
with checks, `value_type` is `infer` without them, and the names of the other functions are the same.
It has none of tc.mojo's bounded attempts (`attempting`), which only save work, but one of its own, in
`compare_args`.
Raising, like answering False, only means that the declaration is left.
"""

from std.bit import pop_count
from std.sys import get_defined_int, is_defined
from mojolean.kernel import Kernel, SOFT_LIMIT
from mojolean.hashmap import EMPTY32
from mojolean.environments import NEAR, NO_VALUE, OWN_ROOT, SETS, UNREAD, Values, only, pack, spread
from mojolean.store import MANY, NONE
from mojolean.env import Safety, ProofKind
from mojolean.bignat import BigNat, nat_add, nat_sub
from mojolean.values import EVAL_BITS, FAST_WHY, NOTHING, TYPE_BITS, Closed, Key, Left, ValueKind, pair
from mojolean.tc import (
    ATTEMPT_STEPS, LBool, ReductionStatus,
    MAX_BINDERS, has_bit, hint_lt, is_nat_bin_op, is_non_rec_structure, level_of_type, levels_equiv_counted,
    nat_bin_op, proof_args,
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

# How many definitions `project` unfolds for each field before it asks for the `whnf` of the structure,
# which is kept.
comptime MAX_UNFOLDED = 8

# How many variables `without_eta` removes.
comptime MAX_ETA = 16

# An application with this many arguments is long: see `check_app`.
comptime LONG_APP = 8

# How many nested lambdas or Pis are checked together. The next ones are looked up first, so that a
# term with all the ends of a long chain doesn't take the square of its length. So are closed ones,
# which may follow many other binders.
comptime BINDERS_AT_ONCE = 8

# The steps that `compare_args` may take for a definition (`-D ARGS_STEPS`). An abbreviation is cheap
# to unfold, so it gets fewer. After enough steps without an answer, a declaration stops trying.
comptime ARGS_STEPS = get_defined_int["ARGS_STEPS", 1 << 14]()
comptime ABBREV_ARGS_STEPS = ARGS_STEPS // 16
comptime WASTED_ARGS_STEPS = 8 * ARGS_STEPS
# What `failure` says of the arguments of two applications: not equal, or no answer in those steps.
comptime DIFFERENT: UInt32 = 1
comptime UNDECIDED: UInt32 = 2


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
    k.copies.extend(k.exprs)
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
    var level = check_sort(k, type)
    if theorem and not k.levels.is_always_zero(level):
        raise Left("theorem type is not a proposition")
    if value != NONE:
        check_has_type(k, value, eval(k, type, k.vals.envs.context, OWN_ROOT))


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


comptime WIDE: UInt32 = EMPTY32 - 1
"""The last value in the key of a term that reads more than NEAR variables. No value has this id."""


@always_inline
def first_copy(k: Kernel, e: UInt32) -> UInt32:
    return k.copies.first.unsafe_get(Int(e))


@always_inline
def key_of(mut k: Kernel, e: UInt32, at: Int, root: UInt32) raises Left -> Key:
    """What the value of `e` depends on, if its root is `root` and the values of its variables are at
    `at`. The values of those that it does not read are left out. It is the same for its copies."""
    var mask = k.exprs.reads(e)
    if mask < SETS:
        return Key(pack(k.vals.envs.load(at), mask), first_copy(k, e), root)
    if mask & MANY == 0 and pop_count(mask) <= NEAR:
        return Key(k.vals.envs.read_far(at, mask), first_copy(k, e), root)
    return wide_key(k, e, at, root, mask)


@no_inline
def wide_key(mut k: Kernel, e: UInt32, at: Int, root: UInt32, mask: UInt32) raises Left -> Key:
    """`key_of` for a term that reads more than NEAR variables: an environment has their values."""
    var n: Int
    if mask & MANY == 0:
        n = k.vals.envs.put_packed(at, mask)
    else:
        n = put_only(k, e, at, mask)
    var values = Values(NO_VALUE)
    values[0] = k.vals.envs.find(n, OWN_ROOT)
    values[NEAR - 1] = WIDE
    return Key(values, first_copy(k, e), root)


@always_inline
def own_root(k: Kernel, e: UInt32, root: UInt32) -> UInt32:
    """The root that `e` needs."""
    return root if k.exprs.has_lparam(e) else OWN_ROOT


def put_only(mut k: Kernel, e: UInt32, at: Int, mask: UInt32) raises Left -> Int:
    """`Environments.put_only` for the variables that `e` reads, `mask`."""
    var loose = Int(k.exprs.loose(e))
    if not k.vals.envs.has_room(loose):
        raise Left("too many variables")
    walked(k, loose)
    return k.vals.envs.put_only(at, mask, loose)


def closure(mut k: Kernel, kind: ValueKind, e: UInt32, at: Int, root: UInt32) raises Left -> UInt32:
    """The value of the binder `e`: that of its first copy, if `e` reads at most NEAR variables. Its
    environment has no values of variables that it does not read."""
    var own = own_root(k, e, root)
    var mask = k.exprs.reads(e)
    if mask == 0:
        return k.vals.closure(kind, e, k.vals.envs.find(0, own))
    var q = first_copy(k, e)
    var there = k.exprs.reads(q)
    if mask | there < SETS:
        var near = k.vals.envs.load(at)
        near = only(near, mask) if mask == there else spread(pack(near, mask), there)
        return k.vals.closure(kind, q, k.vals.envs.find_block(near, own))
    if mask & MANY == 0 and pop_count(mask) <= NEAR:
        return k.vals.closure(kind, q, k.vals.envs.find(k.vals.envs.put_moved(at, mask, there), own))
    return k.vals.closure(kind, e, k.vals.envs.find(put_only(k, e, at, mask), own))


@always_inline
def enter_env(mut k: Kernel, env: UInt32, more: Int) raises Left -> UInt32:
    """Put the values of a closure's environment on the stack, with room for `more`, and return its
    root."""
    ref row = k.vals.envs.rows.unsafe_get(Int(env))
    if not k.vals.envs.has_room(Int(row.size) * NEAR + more):
        raise Left("too many variables")
    var root = row.root
    k.vals.envs.enter(env)
    return root


def fresh(mut k: Kernel, type: UInt32) raises Left -> UInt32:
    """A variable of `type` for a binder that is opened. The caller restores `ValueStore.scopes` once
    no value with the variable is in use. Such a value has only variables of open binders, so this
    one, which differs from theirs, is not in it. Its level depends only on those of the same type, so
    equal terms under other binders get the same variables."""
    walked(k, len(k.vals.scopes))
    var level: UInt32 = 0
    for i in range(len(k.vals.scopes)):
        level += UInt32(Int(k.vals.scopes.unsafe_get(i) == type))
    k.vals.scopes.append(type)
    return k.vals.local(level, type)


def root(mut k: Kernel, i: Int, levels: UInt32) raises Left -> UInt32:
    """The root for the terms of constant `i` with the universe arguments `levels`."""
    var params = k.env.consts[i].params
    var known = k.vals.root(params, levels)
    if known != EMPTY32:
        return known
    walked(k, len(k.env.param_lists[Int(params)]))
    ref names = k.env.param_lists[Int(params)]
    var own = True  # each parameter stands for itself, as in OWN_ROOT
    for j in range(len(names)):
        var l = k.lls.at(levels, j)
        own = own and k.levels.k(l) == .PARAM and k.levels.ga(l) == names[j]
    return k.vals.new_root(params, levels, own)


def level_in(mut k: Kernel, l: UInt32, root: UInt32) raises Left -> UInt32:
    """Level `l` with the universe arguments of `root`, as `LevelStore.instantiate`, but visiting a
    level shared by several others once."""
    if root == OWN_ROOT or not k.levels.has_param(l):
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


def levels_in(mut k: Kernel, ll: UInt32, root: UInt32) raises Left -> UInt32:
    """`level_in` for a list of levels."""
    if root == OWN_ROOT or not k.lls.has_param(ll):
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


def eval_closed_term(mut k: Kernel, e: UInt32, root: UInt32) raises Left -> UInt32:
    """`eval` for a type, value or rule of a constant. An unsafe or partial one is checked after the
    declarations that use it, and with `--jobs` any may be, so it may have loose variables."""
    if k.exprs.has_loose(e):
        raise Left("loose bound variable")
    return eval(k, e, k.vals.envs.top, root)


@always_inline
def eval(mut k: Kernel, e: UInt32, at: Int, root: UInt32) raises Left -> UInt32:
    """The value of `e`, with beta and `let` reduced at its head and in its arguments. The values of
    its variables are at `at`, and those of its universe parameters are `root`'s."""
    if k.exprs.k(e) == .BVAR:
        return k.vals.envs.value(at + Int(k.exprs.ga(e)))
    return eval_term(k, e, at, root)


@no_inline
def eval_term(mut k: Kernel, e: UInt32, at: Int, root: UInt32) raises Left -> UInt32:
    debug_assert(k.exprs.temp_mark() < 0 or Int(e) < k.exprs.temp_mark(), "a value holds a temporary expression")
    var own = own_root(k, e, root)
    if not k.exprs.has_loose(e):
        var key = Closed.key_of(e, own)
        ref known = k.vals.closed.unsafe_get(Closed.slot(key))
        return known.value if known.key == key else eval_closed(k, e, own)
    var key = key_of(k, e, at, own)
    ref known = k.vals.evaluated.unsafe_get(key.slot(EVAL_BITS))
    if known.same(key):
        return known.value
    var kind = k.exprs.k(e)
    var r: UInt32
    if kind == .LAM:
        r = closure(k, .LAM, e, at, own)
    elif kind == .PI:
        r = closure(k, .PI, e, at, own)
    else:
        r = eval_new(k, e, at, own)
    k.vals.evaluated.unsafe_set(key.slot(EVAL_BITS), key.with_value(r))
    return r


@no_inline
def eval_closed(mut k: Kernel, e: UInt32, root: UInt32) raises Left -> UInt32:
    """`eval` for a term without loose variables that is not in its memo."""
    var r: UInt32
    match k.exprs.k(e):
        case .LAM:
            r = closure(k, .LAM, e, 0, root)
        case .PI:
            r = closure(k, .PI, e, 0, root)
        case .APP | .CONST | .SORT | .LET | .PROJ | .NAT | .STR | .BVAR | .FVAR:
            r = eval_new(k, e, k.vals.envs.top, root)
    var key = Closed.key_of(e, root)
    k.vals.closed.unsafe_set(Closed.slot(key), Closed(key, r))
    return r


@no_inline
def eval_new(mut k: Kernel, e: UInt32, at: Int, root: UInt32) raises Left -> UInt32:
    """`eval` for a term that is not in its memo."""
    enter(k)
    var r: UInt32
    match k.exprs.k(e):
        case .APP:
            var base = len(k.vals.stack)
            var f = e
            while k.exprs.k(f) == .APP:
                var arg = k.exprs.gb(f)
                var x = eval(k, arg, at, root)
                k.vals.stack.append(x)
                f = k.exprs.ga(f)
            walked(k, len(k.vals.stack) - base)
            var fv = eval(k, f, at, root)
            var kind = k.vals.k(fv)
            if kind == .LAM or kind == .APP:
                r = apply_stack(k, fv, base)
            else:  # as `apply_stack`, without a call in the usual case
                r = k.vals.app_stack(fv, base)
        case .LET:
            var v = eval(k, k.exprs.gb(e), at, root)
            var n = Int(k.exprs.loose(e))
            if not k.vals.envs.has_room(n + NEAR):
                raise Left("too many variables")
            walked(k, n)
            var top = k.vals.envs.top
            k.vals.envs.copy(at, n)
            k.vals.envs.push(v)
            r = eval(k, k.exprs.gc(e), k.vals.envs.top, root)
            k.vals.envs.top = top
        case .PROJ:
            var s = eval(k, k.exprs.gc(e), at, root)
            r = k.vals.proj(k.vals.field(k.exprs.ga(e), k.exprs.gb(e)), s)
        case .CONST:
            r = constant(k, k.exprs.ga(e), levels_in(k, k.exprs.gb(e), root))
        case .SORT:
            r = k.vals.sort(level_in(k, k.exprs.ga(e), root))
        case .NAT:
            r = k.vals.nat(k.exprs.ga(e))
        case .STR:
            r = k.vals.str(k.exprs.ga(e))
        case .BVAR | .FVAR | .LAM | .PI:
            raise Left("unexpected expression")
    k.vals.depth -= 1
    return r


def apply_stack(mut k: Kernel, f0: UInt32, base: Int) raises Left -> UInt32:
    """Apply `f0` to the arguments on the stack above `base`, removing them."""
    var f = f0
    while len(k.vals.stack) > base:
        if k.vals.k(f) == .LAM:
            var body = k.vals.ga(f)
            var top = k.vals.envs.top
            var root = enter_env(k, k.vals.gb(f), len(k.vals.stack) - base)
            while len(k.vals.stack) > base and k.exprs.k(body) == .LAM:
                k.vals.envs.push(k.vals.stack.pop())
                body = k.exprs.gb(body)
            f = eval(k, body, k.vals.envs.top, root)
            k.vals.envs.top = top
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
    k.vals.push_range(v, start, end)
    return apply_stack(k, f, base)


def open(mut k: Kernel, v: UInt32, x: UInt32) raises Left -> UInt32:
    """The body of a lambda or Pi value with `x` as its variable."""
    var top = k.vals.envs.top
    var root = enter_env(k, k.vals.gb(v), 1)
    k.vals.envs.push(x)
    var r = eval(k, k.exprs.gb(k.vals.ga(v)), k.vals.envs.top, root)
    k.vals.envs.top = top
    return value_type(k, r) if k.vals.k(v) == .LAM_TYPE else r


def open_fresh(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`open` with a new variable."""
    var d = domain(k, v)
    return open(k, v, fresh(k, d))


def domain(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The domain of a lambda or Pi value."""
    var top = k.vals.envs.top
    var root = enter_env(k, k.vals.gb(v), 0)
    var r = eval(k, k.exprs.ga(k.vals.ga(v)), k.vals.envs.top, root)
    k.vals.envs.top = top
    return r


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


def first_ctor(mut k: Kernel, i: Int, type: UInt32) raises Left -> UInt32:
    """The first constructor of the inductive type `i`, with the universe arguments of `type`."""
    var levels = head_levels(k, type)
    return constant(k, k.env.consts[i].ctors[0], levels)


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
        return k.vals.lambda_type(v)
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
                    var top = k.vals.envs.top
                    var root = enter_env(k, k.vals.gb(r), len(k.vals.stack) - base)
                    while len(k.vals.stack) > base and k.exprs.k(body) == .PI:
                        k.vals.envs.push(k.vals.stack.pop())
                        body = k.exprs.gb(body)
                    r = eval(k, body, k.vals.envs.top, root)
                    k.vals.envs.top = top
                elif k.vals.k(r) == .LAM_TYPE:
                    r = open(k, r, k.vals.stack.pop())
                else:
                    raise Left("function expected")
        case .CONST:
            var i = Int(k.vals.ga(v))
            var root = root(k, i, k.vals.gb(v))
            r = eval_closed_term(k, k.env.consts[i].type, root)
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
            var scopes = len(k.vals.scopes)
            var b = open(k, v, fresh(k, d))
            r = k.vals.sort(k.levels.imax_simp(u, sort_of(k, b)))
            k.vals.scopes.shrink(scopes)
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


def may_be_proof(mut k: Kernel, v: UInt32) raises Left -> Bool:
    """False if it is known without the type of `v` that it is no proof."""
    match k.vals.k(v):
        case .SORT | .PI | .NAT | .STR:
            return False
        case .LOCAL | .LAM | .LAM_TYPE | .PROJ:
            return True
        case .CONST | .APP:
            pass
    var i = head_const(k, v)
    if i < 0:
        return True
    if k.env.consts[i].proofs == .NOT_KNOWN:
        var proofs = makes_proofs(k, k.env.consts[i].type)
        k.env.consts[i].proofs = proofs
    return k.env.consts[i].proofs != .NEVER


def makes_proofs(k: Kernel, type: UInt32) -> ProofKind:
    """`NEVER` if a constant of this type, applied or not, is never a proof. That is so if
    the type of its result is a sort, or is in a sort that is not `Prop` for any universes."""
    if k.exprs.has_loose(type):  # not checked yet: another worker will reject it
        return .MAYBE
    var domains = List[UInt32]()
    var r = type
    while k.exprs.k(r) == .PI:
        domains.append(k.exprs.ga(r))
        r = k.exprs.gb(r)
        if len(domains) > MAX_BINDERS:
            return .MAYBE
    if k.exprs.k(r) == .SORT:
        return .NEVER
    var level = level_of_type(k, domains, r)
    return .NEVER if level != NONE and k.levels.is_not_zero(level) else .MAYBE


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
    var c = first_ctor(k, i, type)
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
def typed_root(k: Kernel, e: UInt32) -> UInt32:
    """What decides whether `e` is well typed, besides the values of its variables."""
    return 0 if k.safety == .SAFE and not k.exprs.has_lparam(e) else k.vals.params


@always_inline
def checked_type(mut k: Kernel, e: UInt32, mut key: Key) raises Left -> UInt32:
    """The type of `e` if it is known to be well typed in the context, else EMPTY32. Sets `key` to
    what `remember_type` takes."""
    if in_every_declaration(k, e):
        var t = k.vals.checked_closed.get(e)
        if t != EMPTY32 or k.safety == .SAFE:
            return t
    key = key_of(k, e, k.vals.envs.context, typed_root(k, e))
    ref known = k.vals.typed.unsafe_get(key.slot(TYPE_BITS))
    return known.value if known.same(key) else EMPTY32


@always_inline
def remember_type(mut k: Kernel, e: UInt32, key: Key, type: UInt32):
    if k.safety == .SAFE and in_every_declaration(k, e):
        k.vals.checked_closed.put(e, type)
    else:
        k.vals.typed.unsafe_set(key.slot(TYPE_BITS), key.with_value(type))


@always_inline
def eval_here(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    """`eval` in the context."""
    return eval(k, e, k.vals.envs.context, OWN_ROOT)


@always_inline
def check(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    """The type of `e`, after checking that it is well typed. The context gives each bound
    variable a variable of its type, or its definition if a `let` binds it."""
    var kind = k.exprs.k(e)
    if kind == .BVAR:
        return value_type(k, k.vals.envs.value(k.vals.envs.context + Int(k.exprs.ga(e))))
    var key = NOTHING
    var hit = checked_type(k, e, key)
    if hit != EMPTY32:
        return hit
    var r = check_new(k, e)
    remember_type(k, e, key, r)
    return r


@always_inline
def check_and_eval(mut k: Kernel, e: UInt32, mut value: UInt32) raises Left -> UInt32:
    """`check`, and sets `value` to that of `e` in the context. The entry in `typed` has both."""
    if k.exprs.k(e) == .BVAR:
        value = k.vals.envs.value(k.vals.envs.context + Int(k.exprs.ga(e)))
        return value_type(k, value)
    if in_every_declaration(k, e):
        var type = check(k, e)
        value = eval_here(k, e)
        return type
    var key = key_of(k, e, k.vals.envs.context, typed_root(k, e))
    var slot = key.slot(TYPE_BITS)
    ref known = k.vals.typed.unsafe_get(slot)
    if known.same(key):
        key = known
    else:
        key.value = check_new(k, e)
    if key.term_value == EMPTY32:
        key.term_value = eval_here(k, e)
        k.vals.typed.unsafe_set(slot, key)
    value = key.term_value
    return key.value


@no_inline
def check_new(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    """`check` for a term that is not known to be well typed in the context."""
    enter(k)
    var scopes = len(k.vals.scopes)
    var r: UInt32
    match k.exprs.k(e):
        case .APP:
            r = check_app(k, e)
        case .CONST:
            r = check_constant(k, e)
        case .LAM:
            var d: UInt32 = EMPTY32
            _ = check_sort(k, k.exprs.ga(e), d)
            var x = fresh(k, d)
            k.vals.envs.bind(x)
            _ = check(k, k.exprs.gb(e))
            k.vals.envs.unbind()
            r = closure(k, .LAM_TYPE, e, k.vals.envs.context, OWN_ROOT)
        case .PI:
            var sorts = Array[UInt32, BINDERS_AT_ONCE](uninitialized=True)
            var body = e
            var binders = 0
            while (
                k.exprs.k(body) == .PI
                and binders < BINDERS_AT_ONCE
                and (binders == 0 or k.exprs.has_loose(body))
            ):
                var d: UInt32 = EMPTY32
                sorts[binders] = check_sort(k, k.exprs.ga(body), d)
                k.vals.envs.bind(fresh(k, d))
                body = k.exprs.gb(body)
                binders += 1
            var u = check_sort(k, body)
            while binders > 0:
                binders -= 1
                u = k.levels.imax_simp(sorts.unsafe_get(binders), u)
                k.vals.envs.unbind()
            r = k.vals.sort(u)
        case .LET:
            check_let(k, e)
            r = check(k, k.exprs.gc(e))
            k.vals.envs.unbind()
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
            var s: UInt32 = EMPTY32
            var stype = check_and_eval(k, k.exprs.gc(e), s)
            r = proj_type(k, k.vals.field(k.exprs.ga(e), k.exprs.gb(e)), s, stype)
        case .BVAR | .FVAR:
            raise Left("unexpected expression")
    k.vals.depth -= 1
    k.vals.scopes.shrink(scopes)
    return r


def check_sort(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    """Check that `e` is a type, and return the level of its sort."""
    return sort_level(k, check(k, e))


def check_sort(mut k: Kernel, e: UInt32, mut value: UInt32) raises Left -> UInt32:
    """The same, and sets `value` to that of `e`."""
    return sort_level(k, check_and_eval(k, e, value))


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


def check_let(mut k: Kernel, e: UInt32) raises Left:
    """Check the type and the value of a `let`, and put the value in the context."""
    var type: UInt32 = EMPTY32
    _ = check_sort(k, k.exprs.ga(e), type)
    check_has_type(k, k.exprs.gb(e), type)
    var v = eval_here(k, k.exprs.gb(e))
    k.vals.envs.bind(v)


def check_app(mut k: Kernel, e: UInt32) raises Left -> UInt32:
    var base = len(k.vals.pending)
    var f = e
    var t = EMPTY32
    while k.exprs.k(f) == .APP and t == EMPTY32:
        k.vals.pending.append(k.exprs.gb(f))
        f = k.exprs.ga(f)
        # the type of a prefix is rarely known; but a term with all those of a long one must not
        # take the square of its size
        if len(k.vals.pending) - base >= LONG_APP:
            var key = NOTHING
            t = checked_type(k, f, key)
    walked(k, len(k.vals.pending) - base)
    if t == EMPTY32:
        t = check(k, f)
    while len(k.vals.pending) > base:
        t = whnf_pi(k, t)
        if k.vals.k(t) == .LAM_TYPE:
            var x = k.vals.pending.pop()
            t = open(k, t, check_arg(k, x, domain(k, t), True))
            continue
        var pi = k.vals.ga(t)
        var top = k.vals.envs.top
        var root = enter_env(k, k.vals.gb(t), len(k.vals.pending) - base)
        while len(k.vals.pending) > base and k.exprs.k(pi) == .PI:
            var x = k.vals.pending.pop()
            var type = eval(k, k.exprs.ga(pi), k.vals.envs.top, root)
            k.vals.envs.push(check_arg(k, x, type, reads_variable(k, pi)))
            pi = k.exprs.gb(pi)
        t = eval(k, pi, k.vals.envs.top, root)
        k.vals.envs.top = top
    return t


def reads_variable(mut k: Kernel, e: UInt32) -> Bool:
    """Whether the body of the binder `e` reads its variable. It may be True if it does not."""
    var body = k.exprs.gb(e)
    return k.exprs.reads(body) & 1 == 1


@always_inline
def check_arg(mut k: Kernel, e: UInt32, type: UInt32, used: Bool) raises Left -> UInt32:
    """Check that `e` is well typed and has type `type`. Returns its value, or UNREAD if not `used`:
    a variable that is not read may have any value."""
    var kind = k.exprs.k(e)
    if k.is_app_of_arity(e, k.n_eagerReduce, 2):
        var t = check(k, e)
        var saved = k.vals.eager
        k.vals.eager = True
        if not is_def_eq(k, type, t):
            raise Left("type mismatch")
        k.vals.eager = saved
    elif used and kind != .LAM and kind != .LET:
        var value: UInt32 = EMPTY32
        if not is_def_eq(k, type, check_and_eval(k, e, value)):
            raise Left("type mismatch")
        return value
    else:
        check_has_type(k, e, type)
    return eval_here(k, e) if used else UNREAD


@always_inline
def check_has_type(mut k: Kernel, e: UInt32, type: UInt32) raises Left:
    """Check that `e` is well typed and has type `type`."""
    var kind = k.exprs.k(e)
    if kind == .LAM or kind == .LET:
        check_body(k, e, type)
    else:
        check_type(k, e, type)


@always_inline
def check_type(mut k: Kernel, e: UInt32, type: UInt32) raises Left:
    """`check_has_type` by comparing `type` with the type of `e`."""
    if not is_def_eq(k, type, check(k, e)):
        raise Left("type mismatch")


@no_inline
def check_body(mut k: Kernel, e: UInt32, type: UInt32) raises Left:
    """`check_has_type` for a lambda or `let`. Nested lambdas are followed together with their type: each
    gets the variable that comparing both types would use, so the body is typed once."""
    if k.exprs.k(e) == .LET:
        enter(k)
        check_let(k, e)
        check_has_type(k, k.exprs.gc(e), type)
        k.vals.envs.unbind()
        k.vals.depth -= 1
        return
    var key = NOTHING
    if checked_type(k, e, key) != EMPTY32:
        return check_type(k, e, type)
    var t = type if k.vals.k(type) == .PI else whnf(k, type)
    if k.vals.k(t) != .PI:
        return check_type(k, e, type)
    enter(k)
    var scopes = len(k.vals.scopes)
    var top = k.vals.envs.top
    var root = enter_env(k, k.vals.gb(t), BINDERS_AT_ONCE)
    var body = e
    var pi = k.vals.ga(t)
    var binders = 0
    while (
        k.exprs.k(body) == .LAM
        and k.exprs.k(pi) == .PI
        and binders < BINDERS_AT_ONCE
        and (binders == 0 or k.exprs.has_loose(body))
    ):
        var d: UInt32 = EMPTY32
        _ = check_sort(k, k.exprs.ga(body), d)
        if not is_def_eq(k, eval(k, k.exprs.ga(pi), k.vals.envs.top, root), d):
            raise Left("type mismatch")
        var x = fresh(k, d)
        k.vals.envs.bind(x)
        k.vals.envs.push(x)
        body = k.exprs.gb(body)
        pi = k.exprs.gb(pi)
        binders += 1
    var body_type = eval(k, pi, k.vals.envs.top, root)
    k.vals.envs.top = top
    check_has_type(k, body, body_type)
    for _ in range(binders):
        k.vals.envs.unbind()
    k.vals.scopes.shrink(scopes)
    k.vals.depth -= 1
    remember_type(k, e, key, closure(k, .LAM_TYPE, e, k.vals.envs.context, OWN_ROOT))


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
    var c = first_ctor(k, i, type)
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
    var r = first_ctor(k, i, type)
    ref ctor = k.env.consts[Int(k.vals.ga(r))]
    var nparams = ctor.num_params
    var nfields = ctor.num_fields
    var nargs = count_args(k, type)
    walked(k, nparams + nfields)
    var base = len(k.vals.stack)
    for j in range(nfields - 1, -1, -1):
        k.vals.stack.append(k.vals.proj(k.vals.field(induct, UInt32(j)), v))
    k.vals.push_range(type, 0, min(nparams, nargs))
    return apply_stack(k, r, base)


def reduce_rec(mut k: Kernel, v: UInt32, rec: Int) raises Left -> UInt32:
    """`inductive_reduce_rec`: `v` applies the recursor `rec`. NONE if it does not reduce."""
    if k.lean_438_rules:
        if len(k.env.consts[rec].rule_ctor) == 0:
            return NONE
        var i = k.env.find(k.env.consts[rec].induct)
        if i < 0 or not k.env.consts[i].has_large_elim:
            return NONE
    var before = k.env.consts[rec].first_index_idx()
    var major_idx = k.env.consts[rec].major_idx()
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
    var rule = k.env.consts[rec].rule_for(k.env.consts[c].name)
    if rule < 0:
        return NONE
    var nfields = k.env.consts[rec].rule_nfields[rule]
    var nf = count_args(k, major)
    if nfields > nf:
        return NONE
    var root = root(k, rec, head_levels(k, v))
    var rhs = eval_closed_term(k, k.env.consts[rec].rule_rhs[rule], root)
    var base = len(k.vals.stack)
    k.vals.push_range(v, major_idx + 1, nargs)
    k.vals.push_range(major, nf - nfields, nf)
    k.vals.push_range(v, 0, before)
    return apply_stack(k, rhs, base)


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


def project(mut k: Kernel, field: UInt32, s: UInt32) raises Left -> UInt32:
    """The field of the structure `s`, or NONE: `reduce_proj_core` of its `whnf`. If a definition
    builds it, the other fields are not evaluated."""
    var t = s
    for _ in range(MAX_UNFOLDED):
        if k.vals.cells.at(t).full != EMPTY32:
            t = k.vals.cells.at(t).full
            break
        charge(k, 1)
        t = whnf_core(k, t)
        var i = delta_index(k, t)
        if i < 0:
            break
        var nargs = count_args(k, t)
        if k.env.consts[i].makes_arity == nargs:
            return built_field(k, field, t, i)
        var u = reduce_nat(k, t)
        if u != NONE:
            t = u
            break
        t = unfold_definition(k, t)
    else:
        t = whnf(k, t)
    k.vals.cells.at(s).full = t
    return reduce_proj_core(k, field, t)


def selected(mut k: Kernel, v: UInt32, i: Int) raises Left -> Tuple[UInt32, UInt32]:
    """The field that constant `i`, which takes one (`field_arity`), takes in its application `v`, and of
    what structure. `v` has enough arguments."""
    var arity = k.env.consts[i].field_arity
    walked(k, arity)
    var body = k.env.consts[i].value
    for _ in range(arity):
        body = k.exprs.gb(body)
    var s = k.vals.arg(v, arity - 1 - Int(k.exprs.ga(k.exprs.gc(body))))
    return k.vals.field(k.exprs.ga(body), k.exprs.gb(body)), s


def end_of_projections(mut k: Kernel, field0: UInt32, s0: UInt32) raises Left -> UInt32:
    """What `field0` of `s0` is after all projections at its head, or NONE if the first one is stuck:
    `HMul.hMul (instHMul i)` ends where `Mul.mul i` does."""
    var key = pair(field0, s0)
    var hit = k.vals.ends.get(key)
    if hit != EMPTY32:
        return hit
    var r = NONE
    var same_end = List[UInt64]()  # other projections that end there
    var next = project(k, field0, s0)
    while next != NONE:
        charge(k, 1)  # `unsafe def x : S := ⟨x.1⟩` has no end
        r = without_eta(k, next)
        var i = head_const(k, r)
        if i < 0:
            break
        var arity = k.env.consts[i].field_arity
        var nargs = count_args(k, r)
        if arity < 0 or nargs < arity:
            break
        var field, s = selected(k, r, i)
        next = k.vals.ends.get(pair(field, s))
        if next == EMPTY32:
            next = project(k, field, s)
            if next != NONE and nargs == arity:
                same_end.append(pair(field, s))
        if next != NONE and nargs > arity:
            next = apply_range(k, next, r, arity, nargs)
    if r != NONE:
        k.vals.ends.put(key, r)
        for other in same_end:
            k.vals.ends.put(other, r)
    return r


def without_eta(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`f` if `v` is `fun x1 .. xm => f x1 .. xm`, else `v`."""
    if k.vals.k(v) != .LAM:
        return v
    var body = k.vals.ga(v)
    var m = 0
    while k.exprs.k(body) == .LAM:
        if m == MAX_ETA:
            return v
        body = k.exprs.gb(body)
        m += 1
    for i in range(m):
        if k.exprs.k(body) != .APP or k.exprs.k(k.exprs.gb(body)) != .BVAR or Int(k.exprs.ga(k.exprs.gb(body))) != i:
            return v
        body = k.exprs.ga(body)
    if k.exprs.reads(body) & (MANY | ((1 << UInt32(m)) - 1)) != 0:
        return v
    var top = k.vals.envs.top
    var root = enter_env(k, k.vals.gb(v), m)
    for _ in range(m):
        k.vals.envs.push(UNREAD)
    var r = eval(k, body, k.vals.envs.top, root)
    k.vals.envs.top = top
    return r


def built_field(mut k: Kernel, field: UInt32, v: UInt32, i: Int) raises Left -> UInt32:
    """The field of the structure that constant `i` builds, applied in `v` to all its parameters."""
    var root = root(k, i, head_levels(k, v))
    var n = k.env.consts[i].makes_arity
    if not k.vals.envs.has_room(n + NEAR):
        raise Left("too many variables")
    walked(k, n)
    var top = k.vals.envs.top
    var body = k.env.consts[i].value
    for j in range(n):
        k.vals.envs.push(k.vals.arg(v, j))
        body = k.exprs.gb(body)
    var lets = 0
    while k.exprs.k(body) == .LET:
        lets += 1
        if lets % WALK == 0:
            charge(k, 1)
        var x = eval(k, k.exprs.gb(body), k.vals.envs.top, root)
        if not k.vals.envs.has_room(NEAR + 1):
            raise Left("too many variables")
        k.vals.envs.push(x)
        body = k.exprs.gc(body)
    ref ctor = k.env.consts[k.env.find(k.exprs.ga(k.exprs.app_fn(body)))]
    var r = NONE
    if ctor.induct == k.vals.struct_name(field) and k.vals.field_index(field) < ctor.num_fields:
        var after = ctor.num_fields - 1 - k.vals.field_index(field)
        walked(k, after)
        for _ in range(after):
            body = k.exprs.ga(body)
        r = eval(k, k.exprs.gb(body), k.vals.envs.top, root)
    k.vals.envs.top = top
    return r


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
            var field = k.vals.ga(v)
            var m = reduce_proj_core(k, field, whnf_core(k, s, True)) if cheap else project(k, field, s)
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
    var rule = rec.rule_for(k.env.consts[c].name)
    if rule < 0:
        return NONE
    var nfields = rec.rule_nfields[rule]
    var nf = count_args(k, major)
    if nfields > nf:
        return NONE
    var minor = k.vals.arg(v, k.env.consts[i].cases_minors[rule])
    var base = len(k.vals.stack)
    k.vals.push_range(v, arity, nargs)
    k.vals.push_range(major, nf - nfields, nf)
    return apply_stack(k, minor, base)


def unfold_definition(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """`v` with its head unfolded, or NONE."""
    var hit = k.vals.cells.at(v).unfolded
    if hit != EMPTY32:
        return hit
    var i = delta_index(k, v)
    if i < 0:
        return NONE
    var r = new_unfolding(k, v, i)
    k.vals.cells.at(v).unfolded = r
    return r


def takes_field(mut k: Kernel, v: UInt32, i: Int) raises Left -> Bool:
    """Whether constant `i`, applied in `v`, takes a field of an argument."""
    return k.env.consts[i].field_arity >= 0 and count_args(k, v) >= k.env.consts[i].field_arity


def unfold_projection(mut k: Kernel, v: UInt32, i: Int) raises Left -> UInt32:
    """`v` with constant `i` at its head, which takes a field, unfolded by one step."""
    var field, s = selected(k, v, i)
    var nargs = count_args(k, v)
    return apply_range(k, k.vals.proj(field, s), v, k.env.consts[i].field_arity, nargs)


@no_inline
def new_unfolding(mut k: Kernel, v: UInt32, i: Int) raises Left -> UInt32:
    """`unfold_definition` for a value with the definition `i` at its head."""
    if k.env.consts[i].cases_rec >= 0:
        var branch = reduce_cases_on(k, v, i)
        if branch != NONE:
            return branch
    var arity = k.env.consts[i].field_arity
    if arity >= 0:
        var nargs = count_args(k, v)
        if nargs >= arity:
            var field, s = selected(k, v, i)
            var r = end_of_projections(k, field, s)
            if r == NONE:
                return unfold_projection(k, v, i)
            return r if nargs == arity else apply_range(k, r, v, arity, nargs)
    var root = root(k, i, head_levels(k, v))
    var f = eval_closed_term(k, k.env.consts[i].value, root)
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
    var scopes = len(k.vals.scopes)
    var r = is_def_eq_core(k, t, s)
    k.vals.scopes.shrink(scopes)
    k.vals.depth -= 1
    k.vals.equal.put(key, UInt32(1) if r else UInt32(0))
    return r


def quick_is_def_eq(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> LBool:
    if t == s:
        return .TRUE
    var tk = k.vals.k(t)
    var sk = k.vals.k(s)
    if (tk == .LAM and sk == .LAM) or (k.vals.is_pi(t) and k.vals.is_pi(s)):
        return LBool.of(is_def_eq_binding(k, t, s))
    if tk == .SORT and sk == .SORT:
        return LBool.of(level_equiv(k, k.vals.ga(t), k.vals.ga(s)))
    if (tk == .NAT and sk == .NAT) or (tk == .STR and sk == .STR):
        return .FALSE
    return .UNDEF


def is_def_eq_binding(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    var d = domain(k, s)
    if not is_def_eq(k, domain(k, t), d):
        return False
    var x = fresh(k, d)
    var tb = open(k, t, x)
    return is_def_eq(k, tb, open(k, s, x))


def is_def_eq_args(mut k: Kernel, t0: UInt32, s0: UInt32) raises Left -> Bool:
    """Whether two applications have the same number of arguments, and equal ones."""
    var n = k.vals.nargs(t0)
    if n != k.vals.nargs(s0):
        return False
    walked(k, n)
    var proofs = UInt64(0)
    var f = head(k, t0)
    if k.vals.k(f) == .CONST and f == head(k, s0):
        proofs = proof_args(k, Int(k.vals.ga(f)))
    for i in range(n - 1, -1, -1):
        if not has_bit(proofs, i) and not is_def_eq(k, k.vals.arg(t0, i), k.vals.arg(s0, i)):
            return False
    return True


def compare_args(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> LBool:
    """Compare two applications of one constant by their arguments, before reducing them: for a
    definition, in a limited number of steps. `FALSE` only for inductive types: they do not reduce, are
    not proofs, and no eta rule applies to them."""
    if k.vals.k(t) != .APP or k.vals.k(s) != .APP:
        return .UNDEF
    var f = head(k, t)
    var g = head(k, s)
    if k.vals.k(f) != .CONST or k.vals.k(g) != .CONST or k.vals.ga(f) != k.vals.ga(g):
        return .UNDEF
    ref c = k.env.consts[Int(k.vals.ga(f))]
    if c.kind == .INDUCT:
        var same = levels_equiv(k, k.vals.gb(f), k.vals.gb(g)) and is_def_eq_args(k, t, s)
        return LBool.of(same)
    if c.kind != .DEFN or c.unfold_first:  # theorems are proofs
        return .UNDEF
    var steps = ARGS_STEPS if c.hint_kind == .REGULAR else ABBREV_ARGS_STEPS
    var same = levels_equiv(k, k.vals.gb(f), k.vals.gb(g)) and try_args(k, t, s, steps)
    return .TRUE if same else .UNDEF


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
    var top = k.vals.envs.top
    var scopes = len(k.vals.scopes)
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
        k.vals.envs.top = top
        k.vals.scopes.shrink(scopes)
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


def is_final(mut k: Kernel, v: UInt32) raises Left -> Bool:
    """Whether `v` is a sort, a function or its type, or an application of an inductive type or of a
    constructor. Not of one of Nat or Bool: `reduce_nat` would evaluate what one step may not need."""
    match k.vals.k(v):
        case .SORT | .PI | .LAM:
            return True
        case .LOCAL | .NAT | .STR | .PROJ | .LAM_TYPE:
            return False
        case .CONST | .APP:
            pass
    var i = head_const(k, v)
    if i < 0:
        return False
    ref c = k.env.consts[i]
    if c.kind != .CTOR:
        return c.kind == .INDUCT
    return c.name not in (k.n_Nat_zero, k.n_Nat_succ, k.n_Bool_false, k.n_Bool_true)


def lazy_delta_step(mut k: Kernel, mut t: UInt32, mut s: UInt32) raises Left -> ReductionStatus:
    """`lazy_delta_reduction_step`: unfold `t` or `s`, or both, and compare them quickly."""
    var i = delta_index(k, t)
    var j = delta_index(k, s)
    if i < 0 and j < 0:
        return .UNKNOWN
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
        if hint_lt(c, d):
            unfold_t = has_argument(k, t, s)
            unfold_s = not unfold_t
        elif hint_lt(d, c):
            unfold_s = has_argument(k, s, t)
            unfold_t = not unfold_s
        elif i == j and k.vals.k(t) == .APP and k.vals.k(s) == .APP and c.hint_kind == .REGULAR and not c.unfold_first:
            var key = unordered(t, s)
            if k.vals.failure.get(key) != DIFFERENT:
                if levels_equiv(k, head_levels(k, t), head_levels(k, s)) and is_def_eq_args(k, t, s):
                    return .TRUE
                k.vals.failure.put(key, DIFFERENT)
        elif i == j and takes_field(k, t, i) and takes_field(k, s, i) and k.vals.failure.get(unordered(t, s)) == UNDECIDED:
            # Their structures take long to compare, so perhaps also to evaluate: do that step by step.
            t = whnf_core(k, unfold_projection(k, t, i), True)
            s = whnf_core(k, unfold_projection(k, s, i), True)
            return ReductionStatus.of(quick_is_def_eq(k, t, s))
    if j < 0 and unfold_t and is_final(k, s):  # no step before the last one can settle it
        t = whnf(k, t)
    elif i < 0 and unfold_s and is_final(k, t):
        s = whnf(k, s)
    else:
        if unfold_t:
            t = delta(k, t)
        if unfold_s:
            s = delta(k, s)
    return ReductionStatus.of(quick_is_def_eq(k, t, s))


def nat_succ_of(mut k: Kernel, v: UInt32) raises Left -> UInt32:
    """The Nat that `v` is the successor of, or NONE."""
    if k.vals.k(v) == .NAT:
        return NONE if k.nat_is_zero(k.vals.ga(v)) else nat_pred(k, v)
    if k.vals.k(v) == .APP and k.vals.nargs(v) == 1 and is_name(k, k.vals.ga(v), k.n_Nat_succ):
        return k.vals.arg(v, 0)
    return NONE


def is_nat_zero(k: Kernel, v: UInt32) -> Bool:
    return is_name(k, v, k.n_Nat_zero) or (k.vals.k(v) == .NAT and k.nat_is_zero(k.vals.ga(v)))


def is_def_eq_offset(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> LBool:
    if not k.nat_validated:
        return .UNDEF
    if is_nat_zero(k, t) and is_nat_zero(k, s):
        return .TRUE
    var tp = nat_succ_of(k, t)
    if tp == NONE:
        return .UNDEF
    var sp = nat_succ_of(k, s)
    if sp == NONE:
        return .UNDEF
    return LBool.of(is_def_eq(k, tp, sp))


def lazy_delta_reduction(mut k: Kernel, mut t: UInt32, mut s: UInt32) raises Left -> LBool:
    while True:
        var r = is_def_eq_offset(k, t, s)
        if r != .UNDEF:
            return r
        if k.vals.eager or (k.vals.open(t) == 0 and k.vals.open(s) == 0):
            var u = reduce_nat(k, t)
            if u != NONE:
                return LBool.of(is_def_eq(k, u, s))
            u = reduce_nat(k, s)
            if u != NONE:
                return LBool.of(is_def_eq(k, t, u))
        var step = lazy_delta_step(k, t, s)
        if step != .CONTINUE:
            return step.answer()


def lazy_delta_proj_reduction(mut k: Kernel, t0: UInt32, s0: UInt32, field: UInt32) raises Left -> Bool:
    """Whether `field` of `t0` and of `s0` are equal."""
    var t = t0
    var s = s0
    var step = ReductionStatus.CONTINUE
    while step == .CONTINUE:
        step = lazy_delta_step(k, t, s)
    if step == .TRUE:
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


def apply_to_missing(mut k: Kernel, mut t: UInt32, mut s: UInt32, type0: UInt32, missing: Int) raises Left -> Bool:
    """Apply `t` and `s`, of type `type0`, to `missing` new variables. False if they take fewer."""
    var type = type0
    walked(k, missing)
    for _ in range(missing):
        type = whnf(k, type)
        if not k.vals.is_pi(type):
            return False
        var d = domain(k, type)
        var x = fresh(k, d)
        t = apply(k, t, x)
        s = apply(k, s, x)
        type = open(k, type, x)
    return True


def try_eta_expansion(mut k: Kernel, t: UInt32, s: UInt32) raises Left -> Bool:
    if k.vals.k(t) == .LAM and k.vals.k(s) != .LAM:
        var type = whnf(k, value_type(k, s))
        if not k.vals.is_pi(type):
            return False
        var d = domain(k, type)
        if not is_def_eq(k, domain(k, t), d):
            return False
        var x = fresh(k, d)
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
    var missing = rec.major_idx() + 1 - count_args(k, s)
    if missing <= 0:
        return False
    # Compare both applied to the missing arguments, once the recursor is known to reduce.
    var type = value_type(k, s)
    if not is_def_eq(k, value_type(k, t), type):
        return False
    var ta = t
    var sa = s
    if not apply_to_missing(k, ta, sa, type, missing):
        return False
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
    if not apply_to_missing(k, t, s, type, missing):
        return False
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
            type = whnf(k, open_fresh(k, type))
    var i = head_const(k, type)
    if i < 0 or k.env.consts[i].kind != .INDUCT or not is_non_rec_structure(k, k.env.consts[i].name):
        return False
    var c = first_ctor(k, i, type)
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
        fields = whnf(k, open(k, fields, fresh(k, d)))
    return True


def is_def_eq_core(mut k: Kernel, t0: UInt32, s0: UInt32) raises Left -> Bool:
    """The rules of `is_def_eq_core` in the same order, after `compare_args`."""
    var q = quick_is_def_eq(k, t0, s0)
    if q == .UNDEF:
        q = compare_args(k, t0, s0)
    if q != .UNDEF:
        return q == .TRUE
    if (k.vals.open(t0) == 0 or k.vals.eager) and is_name(k, s0, k.n_Bool_true) and whnf(k, t0) == s0:
        return True
    var t = whnf_core(k, t0, True)
    var s = whnf_core(k, s0, True)
    if t != t0 or s != s0:
        q = quick_is_def_eq(k, t, s)
        if q != .UNDEF:
            return q == .TRUE
    if may_be_proof(k, t) and may_be_proof(k, s):
        var type = value_type(k, t)
        if is_prop(k, type):
            return is_def_eq(k, type, value_type(k, s))
    var r = lazy_delta_reduction(k, t, s)
    if r != .UNDEF:
        return r == .TRUE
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
    var type = whnf(k, value_type(k, t))
    return is_unit_like(k, type) and is_def_eq(k, type, value_type(k, s))
