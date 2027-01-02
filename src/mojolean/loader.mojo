"""Reading a lean4export NDJSON stream and checking its declarations in order.

Names, levels and expressions are stored as they are read, and the export's indices mapped to their
ids. Equal ones have one id, but for some expressions (`ExprStore.add_app`).
Each declaration is added to the environment when its line is read;
definitions, theorems, opaques and axioms are queued and checked in file order (in this
process or in worker processes), each against the declarations before it.
"""

from std.bit import count_trailing_zeros
from std.time import perf_counter_ns
from std.sys import get_defined_int
from mojolean.hashmap import IntMap
from mojolean.pages import push
from mojolean.store import NONE, MAX_BVAR, ExprKind, ExprStore
from mojolean.env import ConstInfo, DeclKind, HintKind, QuotKind, Safety, NO_LIMIT
from mojolean.kernel import Kernel, SOFT_LIMIT, N_COUNTERS
from mojolean.fast import ENGINES_DISAGREE, Engine, fast_accepts
from mojolean.procs import SharedRegion, fork_worker, exit_now, reap, kill, sleep_us, exited_normally, term_signal, SIGKILL, default_sigchld, crash_quietly
from mojolean.json import Json, NextIndex, char, differs, digits, short_number, skip, string_stops, two_numbers
from mojolean.tc import reject, decline, infer, ensure_sort, is_def_eq, is_prop, is_nat_bin_op
from mojolean.inductive import IndSpec, RecSpec, add_inductive, add_quot, check_name, check_dup_lparams
from mojolean.bignat import BigNat, nat_from_decimal
from mojolean.pp import pp
from mojolean.nat_primitives import NatReference, matches_any, is_nat_type_name, check_nat_inductives
from mojolean.nat_reference import nat_references
from mojolean.primitives import (
    check_reserved_name, check_bool_inductives, is_string_primitive, check_string_primitive
)


# Reduction steps an inductive or quotient declaration may take while earlier declarations
# are still unchecked (`_read_bounded`); `-D SOFT_STEPS=N` changes it. No inductive in
# `init` or `std` reaches it (the `--stats` of a `-D STATS` build counts rollbacks).
comptime SOFT_STEPS = get_defined_int["SOFT_STEPS", 4096]()

# How long a process that tries such a declaration without the bound may take (`_ends_alone`).
# Those of a Mathlib prefix take at most 0.08 s.
comptime TRIAL_US = 500_000

comptime MATCH_SIZE_LIMIT: Int = 4096

# Queued declarations are checked once this many are waiting, while their expressions are
# still in cache; `-D TASK_BATCH=N` changes it (CI also runs with every check at the end).
comptime TASK_BATCH = get_defined_int["TASK_BATCH", 64]()

# With worker processes (`--jobs N`, N > 1), workers start on the queued declarations while
# the reader goes on (`_overlap`), once no earlier batch is still being checked and at least
# PAR_BATCH declarations wait, and a quarter of those given to workers so far (PAR_GROWTH):
# each start copies the reader's page tables, and every page the reader then writes is copied
# again, so batches grow to keep the starts few. `-D PAR_BATCH=N` changes it.
comptime PAR_BATCH = get_defined_int["PAR_BATCH", 2048]()
comptime PAR_GROWTH = 4

# A worker claims at most this many declarations at a time, fewer from a small batch. Neighbours
# use the same definitions, and the fast engine keeps their values in the worker that checks them.
# More would save more work, but leave more slow neighbours to one worker.
comptime CLAIM = 8

# The memory shared with worker processes (`_launch`) starts with these words. The bytes are each
# worker's message, then one per queued declaration, set to 1 once it is checked.
comptime NEXT = 0  # the next queued declaration to claim
comptime FIRST_FAILED = 1  # the first one that failed, or NO_FAILURE
comptime FINISHED = 2  # how many workers have finished
comptime HEADER_WORDS = 3
comptime NO_FAILURE = Int(1) << 62

# Then each worker has these (`_worker_word`), and its work counters from FIRST_COUNTER on.
comptime CURRENT = 0  # the declaration it is checking, or -1
comptime FAILED = 1  # the one that failed in it, or -1
comptime MSG_SIZE = 2  # the length of its message
comptime FIRST_COUNTER = 3
comptime WORKER_WORDS = FIRST_COUNTER + N_COUNTERS
comptime MSG_BYTES = 1 << 16  # a longer message is not passed back: the parent repeats the check

# A worker waits this long before it records a failure. CI's checked build sets it, so other
# workers take the declarations after the failure first (test_streaming.py, "non-terminating
# check after a failure"), and the parent must stop them.
comptime FAILURE_DELAY_US = get_defined_int["FAILURE_DELAY_US", 0]()


@fieldwise_init
struct Task(TrivialRegisterPassable):
    """A declaration whose check is deferred until `drain`. It is checked against the constants
    before it (`idx`, its index in the environment) and with the reader's state at its line."""

    var idx: Int
    var line: Int
    var safety: Safety
    var nat_validated: Bool
    var quot_init: Bool
    var string_prim: Bool


@fieldwise_init
struct Pending(TrivialRegisterPassable):
    """An unsafe or partial definition whose value `finish` checks."""

    var idx: Int
    var safety: Safety
    var line: Int


struct ExportIndices(Movable):
    """Keep ordinary contiguous exports in a flat list. Allocate by record for sparse ids."""

    var dense: List[UInt32]
    var sparse: IntMap[DType.uint64]

    def __init__(out self, has_zero: Bool):
        self.dense = List[UInt32]()
        if has_zero:
            self.dense.append(0)
        self.sparse = IntMap[DType.uint64]()

    @always_inline
    def set(mut self, i: Int, v: UInt32, what: StaticString) raises:
        if i == len(self.dense) and self.sparse.count == 0:
            push(self.dense, v)
        else:
            self._set_sparse(i, v, what)

    @no_inline
    def _set_sparse(mut self, i: Int, v: UInt32, what: StaticString) raises:
        if i < 0:
            reject(String("negative ", what, " index #", i))
        var n = len(self.dense)
        var key = UInt64(i)
        if i < n or self.sparse.get(key) != NONE:
            reject(String("duplicate ", what, " index #", i))
        if i == n:
            self.dense.append(v)
        else:
            self.sparse.put(key, v)

    @always_inline
    def get(self, i: Int, what: StaticString) raises -> UInt32:
        if 0 <= i < len(self.dense):
            return self.dense.unsafe_get(i)
        return self._get_sparse(i, what)

    @no_inline
    def _get_sparse(self, i: Int, what: StaticString) raises -> UInt32:
        var found = self.sparse.get(UInt64(i)) if i >= 0 else NONE
        if found == NONE:
            raise Error("REJECT: reference to undefined ", what, " #", i)
        return found


struct Loader(Movable):
    var lvls: List[UInt32]  # the levels of the constant being read
    var name_map: ExportIndices
    var level_map: ExportIndices
    var expr_map: ExportIndices
    var next_index: NextIndex
    var pending: List[Pending]
    var tasks: List[Task]  # declarations read but not yet checked, in file order
    var next_task: Int  # the first of `tasks` not yet checked
    var rollbacks: Int  # declarations for which `_read_bounded` checked the queued ones first
    var failed: Bool  # a queued declaration failed; it is the verdict
    var nat_refs: List[NatReference]
    var decls: Int
    var line_no: Int
    var decl_line: Int
    var current: UInt32  # name of the declaration being read or checked, or NONE
    var check_ns: Int  # time spent checking declarations (the rest is parsing)
    var has_meta: Bool
    var engine: Engine  # `--engine` (fast.mojo)
    var jobs: Int  # worker processes that check queued declarations (1: none, check in-process)
    var flight: List[Flight]  # the batch workers are checking, if any: tasks next_task..launched
    var launched: Int
    var started: Int  # declarations given to workers so far

    def __init__(out self):
        self.lvls = List[UInt32]()
        self.name_map = ExportIndices(True)
        self.level_map = ExportIndices(True)
        self.expr_map = ExportIndices(False)
        self.next_index = NextIndex()
        self.pending = List[Pending]()
        self.tasks = List[Task]()
        self.next_task = 0
        self.rollbacks = 0
        self.failed = False
        self.nat_refs = List[NatReference]()
        self.decls = 0
        self.line_no = 0
        self.decl_line = 0
        self.current = NONE
        self.check_ns = 0
        self.has_meta = False
        self.engine = .FAST
        self.jobs = 1
        self.flight = List[Flight]()
        self.launched = 0
        self.started = 0

    def go_to(mut self, k: Kernel, idx: Int, line: Int):
        """Report the next errors at the declaration `idx` of the environment, read from `line`."""
        self.line_no = line
        self.decl_line = line
        self.current = k.env.consts[idx].name


def _expr_index(i: Int, what: StaticString, maximum: Int = 0xFFFFFFFF) raises -> UInt32:
    if i < 0 or i > maximum:
        raise Error("REJECT: ", what, " index exceeds the supported range")
    return UInt32(i)


def _name(ld: Loader, j: Json, v: Int) raises -> UInt32:
    return ld.name_map.get(j.int_of(v), "name")


def _names(ld: Loader, j: Json, arr: Int) raises -> List[UInt32]:
    var out = List[UInt32]()
    for e in j.elems(arr):
        out.append(_name(ld, j, e))
    return out^


def _expr(ld: Loader, j: Json, obj: Int, key: StringSpan) raises -> UInt32:
    return ld.expr_map.get(j.int_at(obj, key), "expression")


def _once(seen: Bool) raises:
    """Reject a member that was already read: other readers may take the first or the last one."""
    if seen:
        reject("repeated member in an export record")


def _obj_ints(mut j: Json, k1: StringSpan, k2: StringSpan, k3: StringSpan, k4: StringSpan) raises -> Tuple[Int, Int, Int, Int]:
    """Decode an object with up to four integer members (any order; other members skipped). A missing
    one is -1."""
    var r1 = -1
    var r2 = -1
    var r3 = -1
    var r4 = -1
    j.c_expect(char["{"])
    while True:
        var key = j.c_key()
        if j.c_is(key, k1):
            _once(r1 >= 0)
            r1 = j.c_int()
        elif j.c_is(key, k2):
            _once(r2 >= 0)
            r2 = j.c_int()
        elif j.c_is(key, k3):
            _once(r3 >= 0)
            r3 = j.c_int()
        elif j.c_is(key, k4):
            _once(r4 >= 0)
            r4 = j.c_int()
        else:
            j.c_skip()
        if not j.c_more(char["}"]):
            break
    return (r1, r2, r3, r4)


comptime WINDOW = 128
"""Bytes that `usual_records` may read from the start of a record, whatever they hold. The longest
usual layouts, a pi with numbers of 9 digits and a name with a string of `SHORT_NAME` - 1 bytes, take
110 and 113, and `differs` reads up to 7 more."""


@always_inline
def _app_record(p: ImmPointer[UInt8, _], mut at: Int, mut f: Int, mut arg: Int, mut idx: Int) -> Bool:
    """Match leanexport's usual layout of an application at `p`, up to its newline."""
    var bad: UInt64 = 0
    skip['{"app":{"arg":'](p, at, bad)
    if bad != 0:
        return False
    arg = short_number(p, at, bad)
    skip[',"fn":'](p, at, bad)
    f = short_number(p, at, bad)
    skip['},"ie":'](p, at, bad)
    idx = short_number(p, at, bad)
    skip["}\n"](p, at, bad)
    return bad == 0


@always_inline
def _binder_fields(p: ImmPointer[UInt8, _], mut at: Int, mut type: Int, mut body: Int, mut bad: UInt64):
    """Match the usual layout of a binder's fields. Its name and `binderInfo` are not used."""
    skip['{"binderInfo":"'](p, at, bad)
    if differs["default"](p, at) == 0:
        at += 7
    elif differs["implicit"](p, at) == 0:
        at += 8
    elif differs["instImplicit"](p, at) == 0:
        at += 12
    else:
        skip["strictImplicit"](p, at, bad)
    skip['","body":'](p, at, bad)
    body = short_number(p, at, bad)
    skip[',"name":'](p, at, bad)
    _ = short_number(p, at, bad)
    skip[',"type":'](p, at, bad)
    type = short_number(p, at, bad)


@always_inline
def _binder_record(p: ImmPointer[UInt8, _], mut at: Int, mut is_lam: Bool, mut type: Int, mut body: Int, mut idx: Int) -> Bool:
    """Match leanexport's usual lambda and pi layouts, as `_app_record` does."""
    var bad: UInt64 = 0
    is_lam = differs['{"ie":'](p, at) == 0
    if is_lam:
        at += 6
        idx = short_number(p, at, bad)
        skip[',"lam":'](p, at, bad)
        if bad != 0:
            return False
        _binder_fields(p, at, type, body, bad)
        skip["}}\n"](p, at, bad)
    else:
        skip['{"forallE":'](p, at, bad)
        if bad != 0:
            return False
        _binder_fields(p, at, type, body, bad)
        skip['},"ie":'](p, at, bad)
        idx = short_number(p, at, bad)
        skip["}\n"](p, at, bad)
    return bad == 0


@always_inline
def _next_app(p: ImmPointer[UInt8, _], mut at: Int, mut f: Int, mut arg: Int, next: NextIndex) -> Bool:
    """`_app_record` for one with numbers of up to 8 digits and the index `next`. If there is another
    record, `at` stays."""
    if next.length == 0:
        return False
    var bad: UInt64 = 0
    var x = at
    skip['{"app":{"arg":'](p, x, bad)
    var ends = digits(p, x)
    var n = Int(count_trailing_zeros(ends))
    var y = x + n
    skip[',"fn":'](p, y, bad)
    var m = Int(count_trailing_zeros(ends >> UInt32((n + 6) & 31)))
    var z = y + m
    skip['},"ie":'](p, z, bad)
    if bad != 0 or not (1 <= n <= 8) or not (1 <= m <= 8) or not next.is_at(p, z):
        return False
    z += next.length
    skip["}\n"](p, z, bad)
    if bad != 0:
        return False
    var numbers = two_numbers(p, x, n, y, m)
    arg = Int(numbers[0])
    f = Int(numbers[1])
    at = z
    return True


@always_inline
def _run_of_apps(
    mut exprs: ExprStore, mut ids: List[UInt32], mut next: NextIndex, p: ImmPointer[UInt8, _], start: Int, last: Int
) -> Int:
    """Read applications from `start` on while `_next_app` takes them, what they refer to is in `ids`,
    the expressions of the export, and there is room for them without growing a list. None may start
    after `last`. Returns where the first other line starts."""
    var n = len(ids)
    var e = exprs.size()
    var room = min(ids.capacity() - n, exprs.nodes.capacity() - e)
    var end = n + room
    # Both have their full length meanwhile, and are not read past `n` and `e`
    ids.resize(unsafe_uninit_length=end)
    exprs.nodes.resize(unsafe_uninit_length=e + room)
    var at = start
    while n < end and at <= last:
        var f = 0
        var arg = 0
        var after = at
        if not _next_app(p, after, f, arg, next) or f >= n or arg >= n:
            break
        exprs.nodes.unsafe_set(e, exprs.app_node(ids.unsafe_get(f), ids.unsafe_get(arg)))
        ids.unsafe_set(n, UInt32(e))
        e += 1
        n += 1
        at = after
        next.be(n)
    ids.resize(unsafe_uninit_length=n)
    exprs.nodes.resize(unsafe_uninit_length=e)
    return at


comptime SHORT_NAME = 64
"""Names whose string has this many bytes or more go to the general decoder."""


@always_inline
def _short_string(p: ImmPointer[UInt8, _], mut at: Int) -> Bool:
    """Move past the bytes before a quote. False if there are others that need care (an escape, a
    control character or one that is not ASCII) or too many."""
    comptime assert SHORT_NAME % 8 == 0
    var end = at + SHORT_NAME
    while at < end:
        var stops = string_stops(p, at)
        if stops != 0:
            at += Int(count_trailing_zeros(stops)) >> 3
            return p.unsafe_offset(at)[] == char['"']
        at += 8
    return False


@always_inline
def _name_record(p: ImmPointer[UInt8, _], mut at: Int, mut idx: Int, mut pre: Int, mut text: Int, mut number: Int) -> Bool:
    """Match leanexport's usual layouts of names, as `_app_record` does. `text` is where the string
    of a name starts, and `number` its length; or `text` is -1, and `number` that of the name."""
    var bad: UInt64 = 0
    skip['{"in":'](p, at, bad)
    if bad != 0:
        return False
    idx = short_number(p, at, bad)
    if differs[',"str":{"pre":'](p, at) == 0:
        at += 14
        pre = short_number(p, at, bad)
        skip[',"str":"'](p, at, bad)
        text = at
        if not _short_string(p, at):
            return False
        number = at - text
        skip['"}}\n'](p, at, bad)
    else:
        text = -1
        skip[',"num":{"i":'](p, at, bad)
        number = short_number(p, at, bad)
        skip[',"pre":'](p, at, bad)
        pre = short_number(p, at, bad)
        skip["}}\n"](p, at, bad)
    return bad == 0


def usual_records(mut k: Kernel, mut ld: Loader, j: Json, start0: Int, limit: Int) raises -> Int:
    """Read applications, binders and names in the usual layout, nearly all the records, from `start0`
    on. Returns where the first other record starts, or one too close to `limit`."""
    debug_assert(0 <= start0 and limit <= len(j.buf))
    var p = j.buf.unsafe_ptr()
    var start = start0
    var next = ld.next_index
    while start + WINDOW <= limit:
        var at = start
        var x = 0
        var y = 0
        var idx = 0
        next.be(len(ld.expr_map.dense))
        if ld.expr_map.sparse.count == 0:
            var before = len(ld.expr_map.dense)
            start = _run_of_apps(k.exprs, ld.expr_map.dense, next, p, start, limit - WINDOW)
            ld.line_no += len(ld.expr_map.dense) - before
            if start + WINDOW > limit:
                break
            at = start
        var number = 0
        var is_lam = False
        # The references are checked as in the general decoder, sparse and undefined ones too
        if _app_record(p, at, x, y, idx):
            ld.line_no += 1
            var e = k.exprs.add_app(ld.expr_map.get(x, "expression"), ld.expr_map.get(y, "expression"))
            ld.expr_map.set(idx, e, "expression")
            start = at
            continue
        at = start
        if _binder_record(p, at, is_lam, x, y, idx):
            ld.line_no += 1
            var t = ld.expr_map.get(x, "expression")
            var b = ld.expr_map.get(y, "expression")
            ld.expr_map.set(idx, k.exprs.add_binder(ExprKind.LAM if is_lam else ExprKind.PI, t, b), "expression")
            start = at
            continue
        at = start
        var text = 0
        if not _name_record(p, at, idx, x, text, number):
            break
        ld.line_no += 1
        var pre = ld.name_map.get(x, "name")
        var id: UInt32
        if text >= 0:
            id = k.names.mk_str(pre, StringSpan(unsafe_from_utf8=Span(j.buf)[text : text + number]))
        else:
            id = k.names.mk_num(pre, UInt64(number))
        ld.name_map.set(idx, id, "name")
        start = at
    ld.next_index = next
    return start


enum IndexKind(Equatable, TrivialRegisterPassable):
    """What the index of a record numbers."""

    case NONE
    case NAME  # "in"
    case LEVEL  # "il"
    case EXPR  # "ie"


enum RecordKind(Equatable, TrivialRegisterPassable):
    """What a name, level or expression record holds."""

    case NONE
    # names
    case NAME_STR
    case NAME_NUM
    # levels
    case SUCC
    case MAX
    case IMAX
    case PARAM
    # expressions
    case BVAR
    case SORT
    case CONST
    case APP
    case LAM
    case PI
    case LET
    case PROJ
    case NAT
    case STR
    case MDATA


def fast_record(mut k: Kernel, mut ld: Loader, mut j: Json, start: Int, end: Int) raises -> Bool:
    """Decode a name, level or expression record directly from the bytes. Returns False
    (consuming nothing that matters) for any other record, which then takes the general path. So
    does one with two bodies, or whose body is not of its index: the general path reports it."""
    j.cur_begin(start, end)
    j.c_expect(char["{"])
    var index_kind = IndexKind.NONE
    var idx = -1
    var kind = RecordKind.NONE
    # -1 until read
    var x1 = -1
    var x2 = -1
    var x3 = -1
    var number: UInt64 = 0
    var srng = (-1, 0, False)
    ld.lvls.clear()
    while True:
        var key = j.c_key()
        if j.c_is(key, "ie") or j.c_is(key, "in") or j.c_is(key, "il"):
            if index_kind != .NONE:
                reject("multiple indices in one export record")
            if j.c_is(key, "ie"):
                index_kind = .EXPR
            else:
                index_kind = IndexKind.NAME if j.c_is(key, "in") else IndexKind.LEVEL
            idx = j.c_int()
        elif kind != .NONE:
            return False
        elif j.c_is(key, "app"):
            kind = .APP
            var r = _obj_ints(j, "fn", "arg", "", "")
            x1 = r[0]
            x2 = r[1]
        elif j.c_is(key, "lam") or j.c_is(key, "forallE"):
            kind = RecordKind.LAM if j.c_is(key, "lam") else RecordKind.PI
            var r = _obj_ints(j, "type", "body", "", "")
            x1 = r[0]
            x2 = r[1]
        elif j.c_is(key, "const"):
            kind = .CONST
            j.c_expect(char["{"])
            while True:
                var ck = j.c_key()
                if j.c_is(ck, "name"):
                    _once(x1 >= 0)
                    x1 = j.c_int()
                elif j.c_is(ck, "us"):
                    _once(x2 >= 0)
                    x2 = 0
                    j.c_expect(char["["])
                    j._ws()
                    if not j._take(char["]"]):
                        while True:
                            ld.lvls.append(ld.level_map.get(j.c_int(), "level"))
                            if not j.c_more(char["]"]):
                                break
                else:
                    j.c_skip()
                if not j.c_more(char["}"]):
                    break
            if x2 < 0:
                return False
        elif j.c_is(key, "bvar"):
            kind = .BVAR
            x1 = j.c_int()
        elif j.c_is(key, "sort"):
            kind = .SORT
            x1 = j.c_int()
        elif j.c_is(key, "letE"):
            kind = .LET
            var r = _obj_ints(j, "type", "value", "body", "")
            x1 = r[0]
            x2 = r[1]
            x3 = r[2]
        elif j.c_is(key, "proj"):
            kind = .PROJ
            var r = _obj_ints(j, "typeName", "idx", "struct", "")
            x1 = r[0]
            x2 = r[1]
            x3 = r[2]
        elif j.c_is(key, "natVal") or j.c_is(key, "strVal"):
            kind = RecordKind.NAT if j.c_is(key, "natVal") else RecordKind.STR
            srng = j.c_string()
        elif j.c_is(key, "mdata"):
            kind = .MDATA
            var r = _obj_ints(j, "expr", "", "", "")
            x1 = r[0]
        elif j.c_is(key, "str"):
            kind = .NAME_STR
            j.c_expect(char["{"])
            while True:
                var nk = j.c_key()
                if j.c_is(nk, "pre"):
                    _once(x1 >= 0)
                    x1 = j.c_int()
                elif j.c_is(nk, "str"):
                    _once(srng[0] >= 0)
                    srng = j.c_string()
                else:
                    j.c_skip()
                if not j.c_more(char["}"]):
                    break
            if srng[0] < 0:
                return False
        elif j.c_is(key, "num"):
            kind = .NAME_NUM
            j.c_expect(char["{"])
            while True:
                var nk = j.c_key()
                if j.c_is(nk, "pre"):
                    _once(x1 >= 0)
                    x1 = j.c_int()
                elif j.c_is(nk, "i"):
                    _once(x2 >= 0)
                    x2 = 0
                    number = j.c_uint()
                else:
                    j.c_skip()
                if not j.c_more(char["}"]):
                    break
            if x2 < 0:
                return False
        elif j.c_is(key, "succ"):
            kind = .SUCC
            x1 = j.c_int()
        elif j.c_is(key, "max") or j.c_is(key, "imax"):
            kind = RecordKind.MAX if j.c_is(key, "max") else RecordKind.IMAX
            j.c_expect(char["["])
            x1 = j.c_int()
            if not j.c_more(char["]"]):
                return False
            x2 = j.c_int()
            if j.c_more(char["]"]):
                return False
        elif j.c_is(key, "param"):
            kind = .PARAM
            x1 = j.c_int()
        else:
            return False
        if not j.c_more(char["}"]):
            break
    j.c_end()
    if index_kind == .NAME:
        var id: UInt32
        if kind == .NAME_STR:
            id = k.names.mk_str(ld.name_map.get(x1, "name"), j.range_string(srng[0], srng[1], srng[2]))
        elif kind == .NAME_NUM:
            id = k.names.mk_num(ld.name_map.get(x1, "name"), number)
        else:
            return False
        ld.name_map.set(idx, id, "name")
        return True
    if index_kind == .LEVEL:
        var id: UInt32
        if kind == .SUCC:
            id = k.levels.succ(ld.level_map.get(x1, "level"))
        elif kind == .MAX:
            id = k.levels.max_raw(ld.level_map.get(x1, "level"), ld.level_map.get(x2, "level"))
        elif kind == .IMAX:
            id = k.levels.imax_raw(ld.level_map.get(x1, "level"), ld.level_map.get(x2, "level"))
        elif kind == .PARAM:
            id = k.levels.param(ld.name_map.get(x1, "name"))
        else:
            return False
        ld.level_map.set(idx, id, "level")
        return True
    if index_kind != .EXPR:
        return False
    var e: UInt32
    match kind:
        case .BVAR:
            e = k.exprs.bvar(_expr_index(x1, "bound variable", MAX_BVAR))
        case .SORT:
            e = k.mk_sort(ld.level_map.get(x1, "level"))
        case .CONST:
            e = k.mk_const(ld.name_map.get(x1, "name"), ld.lvls)
        case .APP:
            e = k.exprs.app(ld.expr_map.get(x1, "expression"), ld.expr_map.get(x2, "expression"))
        case .LAM:
            e = k.exprs.lam(ld.expr_map.get(x1, "expression"), ld.expr_map.get(x2, "expression"))
        case .PI:
            e = k.exprs.pi(ld.expr_map.get(x1, "expression"), ld.expr_map.get(x2, "expression"))
        case .LET:
            e = k.exprs.let_(
                ld.expr_map.get(x1, "expression"), ld.expr_map.get(x2, "expression"), ld.expr_map.get(x3, "expression")
            )
        case .PROJ:
            e = k.exprs.proj(
                ld.name_map.get(x1, "name"), _expr_index(x2, "projection field"), ld.expr_map.get(x3, "expression")
            )
        case .NAT:
            e = k.mk_nat(nat_from_decimal(j.range_string(srng[0], srng[1], srng[2])))
        case .STR:
            e = k.mk_str(j.range_string(srng[0], srng[1], srng[2]))
        case .MDATA:
            e = ld.expr_map.get(x1, "expression")
        case .NONE | .NAME_STR | .NAME_NUM | .SUCC | .MAX | .IMAX | .PARAM:
            return False
    ld.expr_map.set(idx, e, "expression")
    return True


comptime BODIES: List[StaticString] = [
    "thm", "def", "inductive", "opaque", "axiom", "quot", "meta",
    "str", "num", "succ", "max", "imax", "param",
    "bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "byteArrayVal", "mdata",
]
"""What a record may hold, besides its index: one of these. The first ones are the usual ones in
`process_line`, since `fast_record` reads most of the others."""


def _is_body(j: Json, member: Int) raises -> Bool:
    comptime for i in range(len(BODIES)):
        comptime name = BODIES[i]
        if j._key_is(member, name):
            return True
    return False


def process_line(mut k: Kernel, mut ld: Loader, mut j: Json, start: Int, end: Int) raises:
    """Read one record in any layout."""
    if fast_record(k, ld, j, start, end):
        return
    var root = j.parse(start, end)
    if j.nodes[root].kind != .OBJ:
        reject("export record is not an object")
    var index = -1
    var body = -1
    var key = j.nodes[root].first
    while key >= 0:
        if j._key_is(key, "in") or j._key_is(key, "il") or j._key_is(key, "ie"):
            if index >= 0:
                reject("multiple indices in one export record")
            index = key
        elif _is_body(j, key):
            if body >= 0:
                reject("more than one body in an export record")
            body = key
        key = j.nodes[key].next
    if index < 0:
        _read_body(k, ld, j, body)
        return
    # names
    var in_ = j.get(root, "in")
    if in_ >= 0:
        var idx = j.int_of(in_)
        var s = j.get(root, "str")
        var id: UInt32
        if s >= 0:
            id = k.names.mk_str(_name(ld, j, j.get(s, "pre")), j.str_at(s, "str"))
        else:
            var nm = j.get(root, "num")
            id = k.names.mk_num(_name(ld, j, j.get(nm, "pre")), j.uint_of(j.get(nm, "i")))
        ld.name_map.set(idx, id, "name")
        return
    # levels
    var il = j.get(root, "il")
    if il >= 0:
        var idx = j.int_of(il)
        var id: UInt32
        var v = j.get(root, "succ")
        if v >= 0:
            id = k.levels.succ(ld.level_map.get(j.int_of(v), "level"))
        elif j.has(root, "max") or j.has(root, "imax"):
            var is_max = j.has(root, "max")
            var arr = j.elems(j.get(root, "max" if is_max else "imax"))
            if len(arr) != 2:
                reject("expected two operands for a universe level")
            var x = ld.level_map.get(j.int_of(arr[0]), "level")
            var y = ld.level_map.get(j.int_of(arr[1]), "level")
            id = k.levels.max_raw(x, y) if is_max else k.levels.imax_raw(x, y)
        else:
            id = k.levels.param(_name(ld, j, j.get(root, "param")))
        ld.level_map.set(idx, id, "level")
        return
    # expressions
    var idx = j.int_of(j.get(root, "ie"))
    ld.expr_map.set(idx, read_expr(k, ld, j, root), "expression")


comptime UNKNOWN_RECORD = "unknown declaration record (unsupported export format?)"


def _read_body(mut k: Kernel, mut ld: Loader, j: Json, body: Int) raises:
    """Read metadata or a declaration, whose member of the record is `body` (-1: it has none)."""
    if body < 0:
        decline(UNKNOWN_RECORD)
    if j._key_is(body, "meta"):
        if ld.has_meta or ld.decls != 0:
            reject("export metadata must occur once, before declarations")
        ld.has_meta = True
        var fmt = j.get(body, "format")
        if fmt >= 0:
            var ver = j.str_at(fmt, "version")
            if ver.startswith("3.2."):
                k.lean_438_rules = True
            elif not ver.startswith("3.0.") and not ver.startswith("3.1."):
                decline(t"unsupported export format version {ver}")
        return
    ld.decls += 1
    ld.decl_line = ld.line_no
    ld.current = NONE
    var c0 = ld.check_ns
    var t0 = perf_counter_ns()
    # Temporaries created while checking a definition-like declaration are referenced by
    # nothing once it is in the environment (the closed cache excludes them), so the
    # expression store and local context are rolled back afterwards. Inductive and
    # quotient declarations keep theirs: derived recursors live in the environment.
    var mark_lc = k.lc_size()
    var keeps = j._key_is(body, "inductive") or j._key_is(body, "quot")
    if keeps and (len(ld.tasks) > ld.next_task or len(ld.flight) > 0):
        _read_bounded(k, ld, j, body, mark_lc)
    else:
        if not keeps:
            k.exprs.begin_temps()
        try:
            read_decl(k, ld, j, body)
        except err:
            # `run` checks the queued declarations next, with their own temporaries
            if not keeps:
                k.stable_limit = 0
                k.exprs.rollback()
            raise err^
        if not keeps:
            k.stable_limit = 0
            k.exprs.rollback()
            k.lc_truncate(mark_lc)
    # `drain` counts its own time; this keeps it from being counted twice
    ld.check_ns = c0 + Int(perf_counter_ns() - t0)
    if ld.jobs > 1:
        _overlap(k, ld)
    elif len(ld.tasks) - ld.next_task >= TASK_BATCH:
        drain(k, ld)


def _read_bounded(mut k: Kernel, mut ld: Loader, j: Json, body: Int, mark_lc: Int) raises:
    """Check an inductive or quotient declaration while earlier declarations are still unchecked.
    Its checks may unfold their bodies, which the streaming checker never did for a body that
    fails, so a non-terminating one could stall it. It runs with a bound on reduction steps,
    which also bounds the recursion depth; past it, the declaration is rolled back, the queued
    declarations are checked (the first failure is the verdict), and it runs again without
    the bound. If workers are checking a batch, it need not end first if `_ends_alone`."""
    var mark_env = k.env.size()
    var quot_added = k.env.quot_added
    var quot_init = k.env.quot_init
    k.steps = 0
    k.step_limit = SOFT_STEPS
    k.exprs.begin_temps()
    try:
        read_decl(k, ld, j, body)
    except err:
        k.step_limit = NO_LIMIT
        k.exprs.rollback()
        if String(err) != SOFT_LIMIT:
            raise err^
        k.env.truncate(mark_env)
        k.env.quot_added = quot_added
        k.env.quot_init = quot_init
        k.lc_truncate(mark_lc)
        if len(ld.flight) == 0 or not _ends_alone(k, ld, j, body):
            ld.rollbacks += 1
            drain(k, ld)
        read_decl(k, ld, j, body)
        return
    k.exprs.commit_temps()
    k.step_limit = NO_LIMIT


def _fork(mut k: Kernel) -> Int:
    """`fork_worker`, with the kernel of the new process ready to use. Every fork must go through
    here (`Kernel.freeze`)."""
    var pid = fork_worker()
    if pid == 0:
        k.freeze()
    return pid


def _ends_alone(mut k: Kernel, mut ld: Loader, j: Json, body: Int) -> Bool:
    """Whether a forked process accepts the declaration within TRIAL_US. Then so does this one,
    which is in the same state. If the check does not terminate, or runs out of stack, only
    that process does."""
    default_sigchld()
    var pid = _fork(k)
    if pid == 0:
        crash_quietly()
        try:
            read_decl(k, ld, j, body)
        except:
            exit_now(1)
        exit_now(0)
    if pid < 0:
        return False
    var end = perf_counter_ns() + TRIAL_US * 1000
    var status = Int32(0)
    while True:
        var ended = reap(pid, status, False)
        if ended != 0:
            return ended == pid and exited_normally(status)
        if perf_counter_ns() > end:
            kill(pid, SIGKILL)
            _ = reap(pid, status, True)
            return False
        sleep_us(200)


def load_nat_reference(mut k: Kernel, mut ld: Loader) raises:
    # Intern the trusted expressions into the same stores, so structural comparison
    # uses exact ids and is independent of the expression numbering in the input.
    for source in nat_references():
        ld.nat_refs.append(_load_nat_reference(k, source))


def _load_nat_reference(mut k: Kernel, source: String) raises -> NatReference:
    var reference = NatReference()
    var bytes = List[UInt8]()
    for b in source.as_bytes():
        bytes.append(b)
    var j = Json(bytes^)
    var refs = Loader()
    var start = 0
    var limit = j.size()
    while start < limit:
        var end = j.line_end(start, limit)
        if not fast_record(k, refs, j, start, end):
            var root = j.parse(start, end)
            var node = j.get(root, "reference")
            var name = _name(refs, j, j.get(node, "name"))
            var kind = j.str_at(node, "kind")
            var tag: DeclKind
            if kind == "def":
                tag = .DEFN
            elif kind == "ind":
                tag = .INDUCT
            elif kind == "ctor":
                tag = .CTOR
            elif kind == "rec":
                tag = .REC
            elif kind == "thm":
                tag = .THM
            elif kind == "opaque":
                tag = .OPAQUE
            elif kind == "axiom":
                tag = .AXIOM
            else:
                raise Error("invalid built-in Nat reference")
            var ci = ConstInfo(tag, name, _names(refs, j, j.get(node, "levelParams")), _expr(refs, j, node, "type"))
            ci.safety = Safety.UNSAFE if j.bool_at(node, "unsafe") else Safety.SAFE
            match tag:
                case .DEFN:
                    ci.value = _expr(refs, j, node, "value")
                case .INDUCT:
                    ci.num_params = j.int_at(node, "numParams")
                    ci.ctors = _names(refs, j, j.get(node, "ctors"))
                    ci.all = _names(refs, j, j.get(node, "all"))
                    if j.has(node, "hasLargeElim"):
                        reference.lean_438_rules = True
                        ci.is_impredicative = j.bool_at(node, "isImpredicative")
                        ci.k = j.bool_at(node, "isK")
                        ci.has_projections = j.bool_at(node, "hasProjections")
                        ci.has_eta = j.bool_at(node, "hasEta")
                        ci.has_large_elim = j.bool_at(node, "hasLargeElim")
                case .CTOR | .REC:
                    ci.induct = _name(refs, j, j.get(node, "induct"))
                case .AXIOM | .THM | .OPAQUE | .QUOT:
                    pass
            reference.env.add(ci^)
            var deps = j.get(node, "requires")
            if deps >= 0:
                reference.requires[name] = _names(refs, j, deps)
        start = end + 1
    return reference^


def _hex_digit(c: UInt8) raises -> UInt64:
    if c >= char["0"] and c <= char["9"]:
        return UInt64(c - char["0"])
    if c < char["a"] or c > char["f"]:
        reject("byte array literals require lowercase hexadecimal digits")
    return UInt64(c - char["a"] + 10)


def _read_byte_array(mut k: Kernel, hex: String) raises -> UInt32:
    var digits = hex.as_bytes()
    if len(digits) % 2 != 0:
        reject("byte array literal must contain complete hexadecimal byte pairs")
    var zero: List[UInt32] = [0]
    var byte_type = k.mk_const(k.names.intern_dotted("UInt8"))
    var array_type = k.exprs.app(k.mk_const(k.names.intern_dotted("Array"), zero), byte_type)
    var name = k.names.intern_dotted("ByteArray")
    var ind = k.env.find(name)
    var ctor_name = k.names.intern_dotted("ByteArray.mk")
    var ctor = k.env.find(ctor_name)
    if ind < 0 or ctor < 0:
        reject("byte array literal requires the ByteArray structure")
    var ctor_type = k.exprs.pi(array_type, k.mk_const(name))
    if (
        k.env.consts[ind].kind != .INDUCT or not k.env.consts[ind].has_eta
        or k.env.consts[ctor].kind != .CTOR or k.env.consts[ctor].induct != name
        or k.env.consts[ctor].type != ctor_type
    ):
        reject("byte array literal requires the standard ByteArray constructor type")
    # Lean exposes the literal's data as an array of UInt8 values. Lower to
    # the corresponding constructor term and check that term as usual.
    var items = k.exprs.app(k.mk_const(k.n_List_nil, zero), byte_type)
    var cons = k.exprs.app(k.mk_const(k.n_List_cons, zero), byte_type)
    var of_nat = k.mk_const(k.names.intern_dotted("UInt8.ofNat"))
    for i in range(len(digits) - 2, -1, -2):
        var value = (_hex_digit(digits[i]) << 4) | _hex_digit(digits[i + 1])
        var item = k.exprs.app(of_nat, k.mk_nat(BigNat.from_u64(value)))
        items = k.exprs.app(k.exprs.app(cons, item), items)
    var array_mk = k.exprs.app(k.mk_const(k.names.intern_dotted("Array.mk"), zero), byte_type)
    return k.exprs.app(k.mk_const(ctor_name), k.exprs.app(array_mk, items))


def read_expr(mut k: Kernel, ld: Loader, j: Json, root: Int) raises -> UInt32:
    var v = j.get(root, "bvar")
    if v >= 0:
        return k.exprs.bvar(_expr_index(j.int_of(v), "bound variable", MAX_BVAR))
    v = j.get(root, "sort")
    if v >= 0:
        return k.mk_sort(ld.level_map.get(j.int_of(v), "level"))
    v = j.get(root, "const")
    if v >= 0:
        var ls = List[UInt32]()
        for e in j.elems(j.get(v, "us")):
            ls.append(ld.level_map.get(j.int_of(e), "level"))
        return k.mk_const(_name(ld, j, j.get(v, "name")), ls)
    v = j.get(root, "app")
    if v >= 0:
        return k.exprs.app(_expr(ld, j, v, "fn"), _expr(ld, j, v, "arg"))
    v = j.get(root, "lam")
    if v >= 0:
        return k.exprs.lam(_expr(ld, j, v, "type"), _expr(ld, j, v, "body"))
    v = j.get(root, "forallE")
    if v >= 0:
        return k.exprs.pi(_expr(ld, j, v, "type"), _expr(ld, j, v, "body"))
    v = j.get(root, "letE")
    if v >= 0:
        return k.exprs.let_(_expr(ld, j, v, "type"), _expr(ld, j, v, "value"), _expr(ld, j, v, "body"))
    v = j.get(root, "proj")
    if v >= 0:
        var sname = _name(ld, j, j.get(v, "typeName"))
        return k.exprs.proj(sname, _expr_index(j.int_at(v, "idx"), "projection field"), _expr(ld, j, v, "struct"))
    v = j.get(root, "natVal")
    if v >= 0:
        if j.nodes[v].kind != .STR:
            reject("natVal must be a string")
        return k.mk_nat(nat_from_decimal(j.string_of(v)))
    v = j.get(root, "strVal")
    if v >= 0:
        return k.mk_str(j.string_of(v))
    v = j.get(root, "byteArrayVal")
    if v >= 0 and k.lean_438_rules:
        if j.nodes[v].kind != .STR:
            reject("byteArrayVal must be a hexadecimal string")
        return _read_byte_array(k, j.string_of(v))
    v = j.get(root, "mdata")
    if v >= 0:
        return _expr(ld, j, v, "expr")
    # A raise, not decline(): the compiler needs to see that this function does not fall through.
    raise Error("DECLINE: unknown expression record (unsupported export format?)")


def _hints(j: Json, v: Int) raises -> Tuple[HintKind, UInt32]:
    var h = j.get(v, "hints")
    if h >= 0 and j.nodes[h].kind == .OBJ:
        return (HintKind.REGULAR, UInt32(j.int_at(h, "regular")))
    var hints = j.string_of(h)
    if hints == "abbrev":
        return (HintKind.ABBREV, UInt32(0))
    if hints != "opaque":
        raise Error("unknown hints in export: ", hints)
    return (HintKind.OPAQUE, UInt32(0))


def check_header_names(
    k: Kernel, name: UInt32, lparams: List[UInt32], definition: Bool = False
) raises:
    """The checks of a declaration's name and universe parameters, which the reader runs before
    adding it to the environment, so a duplicate never enters it."""
    if is_nat_type_name(k, name) or (not definition and is_nat_bin_op(k, name)):
        reject(t"invalid declaration for Nat primitive {k.name_str(name)}")
    check_reserved_name(k, name, definition)
    check_name(k, name)
    check_dup_lparams(k, lparams)


def check_header_type(mut k: Kernel, lparams: List[UInt32], type: UInt32, safety: Safety) raises:
    k.reset(lparams.copy(), safety)
    # Here the environment grows only by adding fresh names. The inductive
    # checker, which can temporarily add and remove names, leaves this disabled.
    if safety == .SAFE:
        k.stable_limit = k.exprs.temp_mark()
    var s = infer[False](k, type)
    _ = ensure_sort(k, s)


def check_value(mut k: Kernel, type: UInt32, value: UInt32) raises:
    var vt = infer[False](k, value)
    if not is_def_eq(k, vt, type):
        reject(t"declaration type mismatch: value has type {pp(k, vt, 400)} but is declared as {pp(k, type, 400)}")


def discards_argument(k: Kernel, value: UInt32) -> Bool:
    """Recognize a constant function, including a call to an earlier one."""
    if k.exprs.k(value) != .LAM:
        return False
    var body = k.exprs.gb(value)
    if not k.exprs.has_loose(body):
        return True
    if k.exprs.k(body) != .APP:
        return False
    var f = k.exprs.ga(body)
    if k.exprs.k(f) != .CONST:
        return False
    var i = k.env.find(k.exprs.ga(f))
    return i >= 0 and k.env.consts[i].unfold_first


def match_size(k: Kernel, value: UInt32) -> Int:
    """The size of a definition that is a match, else 0. The body of a match applies the recursor
    of a non-recursive type, or an earlier match, as `cond` and `dite` do. The size counts the
    terms that unfolding instantiates, up to a limit."""
    var body = value
    while k.exprs.k(body) == .LAM:
        body = k.exprs.gb(body)
    var f = k.exprs.app_fn(body)
    var i = k.env.find(k.exprs.ga(f)) if body != value and k.exprs.k(f) == .CONST else -1
    if i < 0:
        return 0
    if k.env.consts[i].kind == .REC:
        var ind = k.env.find(k.env.consts[i].induct)
        if ind < 0 or k.env.consts[ind].is_rec:
            return 0
    elif k.env.consts[i].match_size == 0:
        return 0
    var todo: List[UInt32] = [body]
    var size = 1
    while len(todo) > 0 and size < MATCH_SIZE_LIMIT:
        var e = todo.pop()
        if not k.exprs.has_loose(e):
            continue
        size += 1
        match k.exprs.k(e):
            case .APP | .LAM | .PI:
                todo.append(k.exprs.ga(e))
                todo.append(k.exprs.gb(e))
            case .LET:
                todo.append(k.exprs.ga(e))
                todo.append(k.exprs.gb(e))
                todo.append(k.exprs.gc(e))
            case .PROJ:
                todo.append(k.exprs.gc(e))
            case .BVAR | .FVAR | .SORT | .CONST | .NAT | .STR:
                pass
    return size


def find_cases_on(k: Kernel, value: UInt32, mut ci: ConstInfo):
    """Recognize `casesOn` by its value, not its name: a recursor applied to parameters of the
    definition, where each minor premise takes exactly the constructor's fields and the induction
    hypotheses and passes exactly the fields, in order, to a parameter. The type is never a
    proposition: with the Lean 4.38 rules, a recursor does not evaluate a proof."""
    if k.exprs.has_loose(value):  # ill-typed, but its check may still be queued
        return
    var body = value
    var arity = 0
    while k.exprs.k(body) == .LAM:
        body = k.exprs.gb(body)
        arity += 1
    var f = k.exprs.app_fn(body)
    if arity == 0 or k.exprs.k(f) != .CONST:
        return
    var r = k.env.find(k.exprs.ga(f))
    if r < 0:
        return
    ref c = k.env.consts[r]
    if c.kind != .REC or c.k or c.num_motives != 1 or len(c.rule_ctor) != c.num_minors:
        return
    var ind = k.env.find(c.induct)
    if ind < 0:
        return
    var sort = k.env.consts[ind].type
    while k.exprs.k(sort) == .PI:
        sort = k.exprs.gb(sort)
    if k.exprs.k(sort) != .SORT or not k.levels.is_not_zero(k.exprs.ga(sort)):
        return
    var args = k.exprs.app_args(body)
    if len(args) != c.num_params + 1 + c.num_minors + c.num_indices + 1:
        return
    var major = args[len(args) - 1]
    if k.exprs.k(major) != .BVAR:
        return
    var minors = List[Int](capacity=c.num_minors)
    for j in range(c.num_minors):
        var m = args[c.num_params + 1 + j]
        var depth = 0
        while k.exprs.k(m) == .LAM:
            m = k.exprs.gb(m)
            depth += 1
        var nf = c.rule_nfields[j]
        # The body of the recursor's rule applies the minor premise to the fields and hypotheses.
        var rhs = c.rule_rhs[j]
        while k.exprs.k(rhs) == .LAM:
            rhs = k.exprs.gb(rhs)
        if depth != k.exprs.app_nargs(rhs) or k.exprs.app_nargs(m) != nf:
            return
        # the last field first: field `q` is bound variable `depth - 1 - q`
        for i in range(depth - nf, depth):
            var a = k.exprs.gb(m)
            if k.exprs.k(a) != .BVAR or Int(k.exprs.ga(a)) != i:
                return
            m = k.exprs.ga(m)
        if k.exprs.k(m) != .BVAR or Int(k.exprs.ga(m)) < depth:
            return
        minors.append(arity - 1 - (Int(k.exprs.ga(m)) - depth))
    ci.cases_rec = r
    ci.cases_arity = arity
    ci.cases_major = arity - 1 - Int(k.exprs.ga(major))
    ci.cases_minors = minors^


def find_fields(k: Kernel, value: UInt32, mut ci: ConstInfo):
    """Recognize a definition that builds a structure, perhaps after some `let`s, as instances do, and
    one that takes a field of a parameter, as projection functions do."""
    if k.exprs.has_loose(value):  # ill-typed, but its check may still be queued
        return
    var body = value
    var arity = 0
    while k.exprs.k(body) == .LAM:
        body = k.exprs.gb(body)
        arity += 1
    if k.exprs.k(body) == .PROJ:
        if k.exprs.k(k.exprs.gc(body)) == .BVAR:
            ci.field_arity = arity
        return
    while k.exprs.k(body) == .LET:
        body = k.exprs.gc(body)
    var f = k.exprs.app_fn(body)
    if k.exprs.k(f) != .CONST:
        return
    var c = k.env.find(k.exprs.ga(f))
    if c >= 0 and k.env.consts[c].kind == .CTOR:
        if k.exprs.app_nargs(body) == k.env.consts[c].num_params + k.env.consts[c].num_fields:
            ci.makes_arity = arity


def _defer(mut k: Kernel, mut ld: Loader, var ci: ConstInfo, string_prim: Bool = False):
    """Add a declaration to the environment now and queue its check."""
    var safety = ci.safety
    ld.tasks.append(Task(k.env.size(), ld.line_no, safety, k.nat_validated, k.env.quot_init, string_prim))
    k.env.add(ci^)


def check_task(mut k: Kernel, mut ld: Loader, t: Task) raises:
    """Check a deferred declaration as the streaming checker did when it reached its line."""
    var name = k.env.consts[t.idx].name
    var lps = k.env.consts[t.idx].lparams.copy()
    var type = k.env.consts[t.idx].type
    var value = k.env.consts[t.idx].value
    ld.go_to(k, t.idx, t.line)
    k.env.limit = t.idx
    k.nat_validated = t.nat_validated
    k.env.quot_init = t.quot_init
    var kind = k.env.consts[t.idx].kind
    var has_value: Bool
    match kind:
        case .AXIOM:
            has_value = False
        case .DEFN:
            has_value = t.safety == .SAFE  # else `finish` checks the value
        case .THM | .OPAQUE:
            has_value = True
        case .QUOT | .INDUCT | .CTOR | .REC:
            raise Error("unexpected declaration")
    var accepted = False
    if ld.engine != .BASE and not t.string_prim:
        accepted = fast_accepts(k, lps, t.safety, type, value if has_value else NONE, kind == .THM)
        if accepted:
            k.work.count["fast"]()
        else:
            k.work.count["fast_left"]()
        if accepted and ld.engine == .FAST:
            return
    type = k.exprs.in_table(type)
    if has_value:
        value = k.exprs.in_table(value)
    try:
        check_header_type(k, lps, type, t.safety)
        if kind == .THM and not is_prop(k, type):
            reject("theorem type is not a proposition")
        if has_value:
            check_value(k, type, value)
        if t.string_prim:
            if not has_value:
                reject(t"invalid definition for primitive {k.name_str(name)}")
            var ci = k.env.consts[t.idx].copy()
            ci.type = type
            check_string_primitive(k, ci)
    except err:
        if accepted:
            raise Error(String(ENGINES_DISAGREE, err))
        raise err^


def drain(mut k: Kernel, mut ld: Loader) raises:
    """Check every queued declaration in file order, stopping at the first failure (raised with
    the loader's position set to that declaration, and recorded in `failed`). Otherwise the
    reader's view and position are restored."""
    if len(ld.flight) > 0:
        _collect(k, ld)
    if ld.jobs > 1 and len(ld.tasks) - ld.next_task > 1:
        _launch(k, ld)
        if len(ld.flight) > 0:
            _collect(k, ld)
    else:
        _check_in_process(k, ld, len(ld.tasks))
    ld.tasks.clear()
    ld.next_task = 0
    ld.launched = 0


def _overlap(mut k: Kernel, mut ld: Loader) raises:
    """With worker processes, after a declaration is read: collect the workers' batch if it is
    finished or has failed, and start a batch of the declarations queued since, so reading goes
    on while they are checked. A batch grows with what is read while the previous one runs."""
    if len(ld.flight) > 0:
        if ld.decls % 256 == 0:
            try:
                _ = ld.flight[0].reap_ended()  # a worker that died is noticed here
            except err:
                ld.failed = True
                raise err^
        if ld.flight[0].ready():
            _collect(k, ld)
    if len(ld.flight) == 0 and len(ld.tasks) - ld.next_task >= max(PAR_BATCH, ld.started // PAR_GROWTH):
        _launch(k, ld)


def _check_in_process(mut k: Kernel, mut ld: Loader, stop: Int) raises:
    """Check the queued declarations from `ld.next_task` up to `stop` in this process."""
    var nat_validated = k.nat_validated
    var quot_init = k.env.quot_init
    var line = ld.line_no
    var decl_line = ld.decl_line
    var current = ld.current
    var mark_lc = k.lc_size()
    while ld.next_task < stop:
        var t0 = perf_counter_ns()
        k.exprs.begin_temps()
        try:
            check_task(k, ld, ld.tasks[ld.next_task])
        except err:
            ld.failed = True
            k.stable_limit = 0
            k.exprs.rollback()
            raise err^
        ld.next_task += 1
        k.stable_limit = 0
        k.exprs.rollback()
        k.lc_truncate(mark_lc)
        ld.check_ns += Int(perf_counter_ns() - t0)
    k.env.limit = NO_LIMIT
    k.nat_validated = nat_validated
    k.env.quot_init = quot_init
    ld.line_no = line
    ld.decl_line = decl_line
    ld.current = current


def _worker(mut k: Kernel, mut ld: Loader, sh: SharedRegion, w: Int, n: Int, done_at: Int):
    """The loop of worker process `w`: check queued declarations, claimed in file order, until
    none is left or one before the next has failed. A failure is recorded, and ends the loop."""
    var first = ld.next_task
    var mark_lc = k.lc_size()
    var claim = max(1, min(CLAIM, n // (8 * ld.jobs)))
    var i = 0
    var claimed = 0  # the end of the declarations claimed; `i` is the next of them
    while True:
        if i == claimed:
            i = Int(sh.word(NEXT)[].fetch_add(Int64(claim)))
            claimed = i + claim
        if i >= n or i > Int(sh.word(FIRST_FAILED)[].load()):
            break
        sh.word(_worker_word(w, CURRENT))[].store(Int64(i))
        k.exprs.begin_temps()
        try:
            check_task(k, ld, ld.tasks[first + i])
        except err:
            comptime if FAILURE_DELAY_US > 0:
                sleep_us(FAILURE_DELAY_US)
            var msg = String(err)
            if len(msg.as_bytes()) > MSG_BYTES and msg.startswith(ENGINES_DISAGREE):
                # what the fast engine accepts depends on the values this worker has
                msg = String(ENGINES_DISAGREE, "(its error is too long to show)")
            var bytes = msg.as_bytes()
            if len(bytes) <= MSG_BYTES:
                for j in range(len(bytes)):
                    sh.byte(w * MSG_BYTES + j)[] = bytes[j]
            sh.word(_worker_word(w, MSG_SIZE))[].store(Int64(len(bytes)))
            sh.word(_worker_word(w, FAILED))[].store(Int64(i))
            sh.lower_to(FIRST_FAILED, i)
            break
        k.stable_limit = 0
        k.exprs.rollback()
        k.lc_truncate(mark_lc)
        sh.byte(done_at + i)[] = 1
        i += 1
    var c = k.counters()
    for j in range(N_COUNTERS):
        sh.word(_worker_word(w, FIRST_COUNTER + j))[].store(Int64(c[j]))
    _ = sh.word(FINISHED)[].fetch_add(1)
    exit_now(0)


struct Flight(Movable):
    """A batch of queued declarations that worker processes are checking."""

    var sh: SharedRegion
    var jobs: Int  # the workers the shared memory has room for (some may not have started)
    var n: Int  # the declarations of the batch
    var pids: List[Int]
    var status: List[Int32]
    var ended: List[Bool]
    var crashed_at: List[Int]  # the declaration a worker died checking, or -1
    var alive: Int
    var base: List[Int]  # the parent's work counters when the workers were forked

    def __init__(out self, var sh: SharedRegion, jobs: Int, n: Int, var pids: List[Int], var base: List[Int]):
        self.sh = sh^
        self.jobs = jobs
        self.n = n
        self.alive = len(pids)
        self.status = List[Int32](length=len(pids), fill=0)
        self.ended = List[Bool](length=len(pids), fill=False)
        self.crashed_at = List[Int](length=len(pids), fill=-1)
        self.pids = pids^
        self.base = base^

    def ready(self) -> Bool:
        """Whether every worker has finished or ended, or a declaration has failed."""
        return (
            Int(self.sh.word(FINISHED)[].load()) == self.jobs
            or self.alive == 0
            or Int(self.sh.word(FIRST_FAILED)[].load()) < NO_FAILURE
        )

    def reap_ended(mut self) raises -> Int:
        """Reap the workers that have ended, without waiting, and return how many. A worker that
        died while checking a declaration (and had not finished it) fails it at once, so the
        others stop at it."""
        var count = 0
        while self.alive > 0:
            var st = Int32(0)
            var pid = reap(-1, st, False)
            if pid == 0:
                break
            if pid < 0:
                raise Error("lost track of the worker processes")
            for w in range(len(self.pids)):
                if self.pids[w] == pid and not self.ended[w]:
                    self.status[w] = st
                    self.ended[w] = True
                    self.alive -= 1
                    count += 1
                    var cur = Int(self.sh.word(_worker_word(w, CURRENT))[].load())
                    if (
                        not exited_normally(st)
                        and cur >= 0
                        and self.sh.byte(_done_at(self.jobs) + cur)[] == 0
                        and self.sh.word(_worker_word(w, FAILED))[].load() < 0
                    ):
                        self.crashed_at[w] = cur
                        self.sh.lower_to(FIRST_FAILED, cur)
        return count


@always_inline
def _worker_word(w: Int, field: Int) -> Int:
    """Where the word `field` of worker `w` is."""
    return HEADER_WORDS + w * WORKER_WORDS + field


@always_inline
def _done_at(workers: Int) -> Int:
    """Where the bytes marking checked declarations start, after the workers' messages."""
    return workers * MSG_BYTES


def _launch(mut k: Kernel, mut ld: Loader) raises:
    """Start worker processes on the queued declarations not yet started (`ld.flight`). They
    inherit the reader's state copy on write, so the reader can go on while they check."""
    debug_assert(len(ld.flight) == 0)
    var t0 = perf_counter_ns()
    if ld.next_task > 0:
        # every declaration before `next_task` is checked
        var rest = List[Task](capacity=len(ld.tasks) - ld.next_task)
        for i in range(ld.next_task, len(ld.tasks)):
            rest.append(ld.tasks[i])
        ld.tasks = rest^
        ld.next_task = 0
    var n = len(ld.tasks)
    var jobs = min(ld.jobs, n)
    var sh = SharedRegion(HEADER_WORDS + jobs * WORKER_WORDS, _done_at(jobs) + n)
    sh.word(FIRST_FAILED)[].store(Int64(NO_FAILURE))
    for w in range(jobs):
        sh.word(_worker_word(w, CURRENT))[].store(-1)
        sh.word(_worker_word(w, FAILED))[].store(-1)
    if ld.engine != .BASE:
        k.copies.extend(k.exprs)  # once for all workers
    var base = k.counters()
    default_sigchld()
    var pids = List[Int]()
    for w in range(jobs):
        var pid = _fork(k)
        if pid == 0:
            _worker(k, ld, sh, w, n, _done_at(jobs))
        if pid < 0:
            break
        pids.append(pid)
    if len(pids) == 0:
        # no worker could be started: check in this process
        _check_in_process(k, ld, n)
        return
    if len(pids) < jobs:
        # the workers that did start claim every declaration; the missing ones count as finished
        _ = sh.word(FINISHED)[].fetch_add(Int64(jobs - len(pids)))
    ld.flight.append(Flight(sh^, jobs, n, pids^, base^))
    ld.launched = n
    ld.started += n
    ld.check_ns += Int(perf_counter_ns() - t0)


def _collect(mut k: Kernel, mut ld: Loader) raises:
    """Wait for the workers of `ld.flight`. The verdict is the first failure in file order,
    which is final once every declaration before it is checked: the workers still running are
    then stopped, since a declaration after a failure may never finish (it can unfold the
    ill-typed body). A worker that dies fails the declaration it was checking."""
    var t0 = perf_counter_ns()
    var f = ld.flight.pop()
    var n = f.n
    var jobs = len(f.pids)
    var done_at = _done_at(f.jobs)
    var stopped = False
    var prefix = 0  # the declarations before it are checked
    while f.alive > 0:
        var ended: Int
        try:
            ended = f.reap_ended()
        except err:
            ld.failed = True
            raise err^
        if ended > 0:
            continue
        var fail = Int(f.sh.word(FIRST_FAILED)[].load())
        if fail < NO_FAILURE:
            while prefix < fail and f.sh.byte(done_at + prefix)[] == 1:
                prefix += 1
            if prefix >= fail:
                for w in range(jobs):
                    if not f.ended[w]:
                        kill(f.pids[w], SIGKILL)
                for w in range(jobs):
                    if not f.ended[w]:
                        _ = reap(f.pids[w], f.status[w], True)
                        f.ended[w] = True
                f.alive = 0
                stopped = True
                break
        sleep_us(200)
    ld.check_ns += Int(perf_counter_ns() - t0)
    var fail = Int(f.sh.word(FIRST_FAILED)[].load())
    for w in range(jobs):
        if exited_normally(f.status[w]) and not stopped:
            var c = List[Int](length=N_COUNTERS, fill=0)
            for j in range(N_COUNTERS):
                c[j] = Int(f.sh.word(_worker_word(w, FIRST_COUNTER + j))[].load())
            k.add_counters(c, f.base)
    # Every declaration before the verdict must be checked (a worker could die after claiming
    # some and before recording them).
    for i in range(min(fail, n)):
        if f.sh.byte(done_at + i)[] != 1:
            var lost = ld.tasks[ld.next_task + i]
            ld.go_to(k, lost.idx, lost.line)
            ld.failed = True
            raise Error("a worker process ended without checking this declaration")
    if fail == NO_FAILURE:
        ld.next_task = ld.launched
        return
    var t = ld.tasks[ld.next_task + fail]
    ld.next_task += fail
    ld.go_to(k, t.idx, t.line)
    ld.failed = True
    for w in range(jobs):
        if f.crashed_at[w] == fail:
            var sig = term_signal(f.status[w])
            if sig > 0:
                raise Error(String("worker process killed by signal ", sig, " while checking this declaration"))
            raise Error("worker process exited while checking this declaration")
    for w in range(jobs):
        if Int(f.sh.word(_worker_word(w, FAILED))[].load()) == fail:
            var m = Int(f.sh.word(_worker_word(w, MSG_SIZE))[].load())
            if m > MSG_BYTES:
                # too long to pass back: `tc.mojo` is deterministic, so repeat it here
                _check_in_process(k, ld, ld.next_task + 1)
                raise Error("a declaration that failed in a worker process passed when checked again")
            var bytes = List[UInt8](capacity=m)
            for j in range(m):
                bytes.append(f.sh.byte(w * MSG_BYTES + j)[])
            raise Error(String(unsafe_from_utf8=Span(bytes)))
    raise Error("lost the failure of a worker process")


def _safety(j: Json, v: Int) raises -> Safety:
    var name = j.str_at(v, "safety")
    if name == "unsafe":
        return .UNSAFE
    if name == "partial":
        return .PARTIAL
    if name != "safe":
        raise Error("unknown safety in export: ", name)
    return .SAFE


def _quot_kind(j: Json, v: Int) raises -> QuotKind:
    var name = j.str_at(v, "kind")
    if name == "ctor":
        return .CTOR
    if name == "lift":
        return .LIFT
    if name == "ind":
        return .IND
    if name != "type":
        reject(t"unknown quotient kind: {name}")
    return .TYPE


def read_decl(mut k: Kernel, mut ld: Loader, j: Json, v: Int) raises:
    """Add the declaration `v`, a member of its record."""
    var kind: DeclKind
    if j._key_is(v, "thm"):
        kind = .THM
    elif j._key_is(v, "def"):
        kind = .DEFN
    elif j._key_is(v, "inductive"):
        read_inductive(k, ld, j, v)
        return
    elif j._key_is(v, "opaque"):
        kind = .OPAQUE
    elif j._key_is(v, "axiom"):
        kind = .AXIOM
    elif j._key_is(v, "quot"):
        kind = .QUOT
    else:
        decline(UNKNOWN_RECORD)
    var name = _name(ld, j, j.get(v, "name"))
    ld.current = name
    var ci = ConstInfo(kind, name, _names(ld, j, j.get(v, "levelParams")), _expr(ld, j, v, "type"))
    if kind == .QUOT:
        add_quot(k, name, ci.lparams.copy(), k.exprs.in_table(ci.type), _quot_kind(j, v))
        return
    if kind != .AXIOM:
        ci.value = _expr(ld, j, v, "value")
    if kind == .DEFN:
        ci.safety = _safety(j, v)
        ci.hint_kind, ci.hint_height = _hints(j, v)
    elif kind != .THM:
        ci.safety = Safety.UNSAFE if j.bool_at(v, "isUnsafe") else Safety.SAFE
    check_header_names(k, name, ci.lparams, definition=kind == .DEFN)
    if kind != .DEFN:
        _defer(k, ld, ci^)
        return
    var native_nat = is_nat_bin_op(k, name) and matches_any(ld.nat_refs, k, ci)
    var string_prim = is_string_primitive(k, name)
    var idx = k.env.size()
    var safety = ci.safety
    if safety == .SAFE:
        ci.unfold_first = discards_argument(k, ci.value)
        ci.match_size = match_size(k, ci.value)
        find_cases_on(k, ci.value, ci)
        find_fields(k, ci.value, ci)
        _defer(k, ld, ci^, string_prim)
        # It reduces natively for the declarations after it (`Kernel.native_nat_op`); if its
        # own check fails, that failure comes first anyway.
        if native_nat:
            k.native_nat_ops.put(name, UInt32(idx))
    else:
        # unsafe and partial definitions may be (mutually) recursive: their type is checked
        # in order, their value after everything else (`finish`)
        _defer(k, ld, ci^, string_prim)
        ld.pending.append(Pending(idx, safety, ld.line_no))


def read_inductive(mut k: Kernel, mut ld: Loader, j: Json, v: Int) raises:
    var types_j = j.elems(j.get(v, "types"))
    var ctors_j = j.elems(j.get(v, "ctors"))
    var recs_j = j.elems(j.get(v, "recs"))
    if len(types_j) == 0:
        reject("empty inductive declaration")
    var lparams = _names(ld, j, j.get(types_j[0], "levelParams"))
    var nparams = j.int_at(types_j[0], "numParams")
    var is_unsafe = j.bool_at(types_j[0], "isUnsafe")
    # constructors by name
    var ctor_name = List[UInt32]()
    var ctor_type = List[UInt32]()
    var ctor_induct = List[UInt32]()
    var ctor_cidx = List[Int]()
    var ctor_nparams = List[Int]()
    var ctor_nfields = List[Int]()
    for c in ctors_j:
        ctor_name.append(_name(ld, j, j.get(c, "name")))
        ctor_type.append(k.exprs.in_table(_expr(ld, j, c, "type")))
        ctor_induct.append(_name(ld, j, j.get(c, "induct")))
        ctor_cidx.append(j.int_at(c, "cidx"))
        ctor_nparams.append(j.int_at(c, "numParams"))
        ctor_nfields.append(j.int_at(c, "numFields"))
        if _names(ld, j, j.get(c, "levelParams")) != lparams:
            reject("constructor universe parameters disagree with the inductive type")
    var types = List[IndSpec]()
    for t in types_j:
        var spec = IndSpec(_name(ld, j, j.get(t, "name")), k.exprs.in_table(_expr(ld, j, t, "type")))
        ld.current = spec.name
        spec.num_params = j.int_at(t, "numParams")
        spec.num_indices = j.int_at(t, "numIndices")
        spec.is_rec = j.bool_at(t, "isRec")
        if k.lean_438_rules:
            spec.is_impredicative = j.bool_at(t, "isImpredicative")
            spec.is_k = j.bool_at(t, "isK")
            spec.has_projections = j.bool_at(t, "hasProjections")
            spec.has_eta = j.bool_at(t, "hasEta")
            spec.has_large_elim = j.bool_at(t, "hasLargeElim")
        else:
            spec.is_reflexive = j.bool_at(t, "isReflexive")
        spec.num_nested = j.int_at(t, "numNested")
        if spec.num_params != nparams or j.bool_at(t, "isUnsafe") != is_unsafe:
            reject("inconsistent inductive declaration block")
        if _names(ld, j, j.get(t, "levelParams")) != lparams:
            reject("inconsistent universe parameters in inductive block")
        for cn in _names(ld, j, j.get(t, "ctors")):
            var found = -1
            for i in range(len(ctor_name)):
                if ctor_name[i] == cn:
                    found = i
            if found < 0:
                reject("constructor listed but not exported")
            spec.ctor_names.append(cn)
            spec.ctor_types.append(ctor_type[found])
        types.append(spec^)
    var total_ctors = 0
    for t in range(len(types)):
        total_ctors += len(types[t].ctor_names)
    if total_ctors != len(ctor_name):
        reject("exported constructor does not belong to the inductive block")
    var recs = List[RecSpec]()
    for r in recs_j:
        var type = k.exprs.in_table(_expr(ld, j, r, "type"))
        var spec = RecSpec(_name(ld, j, j.get(r, "name")), _names(ld, j, j.get(r, "levelParams")), type)
        spec.num_params = j.int_at(r, "numParams")
        spec.num_indices = j.int_at(r, "numIndices")
        spec.num_motives = j.int_at(r, "numMotives")
        spec.num_minors = j.int_at(r, "numMinors")
        spec.k = j.bool_at(r, "k")
        for rule in j.elems(j.get(r, "rules")):
            spec.rule_ctor.append(_name(ld, j, j.get(rule, "ctor")))
            spec.rule_nfields.append(j.int_at(rule, "nfields"))
            spec.rule_rhs.append(k.exprs.in_table(_expr(ld, j, rule, "rhs")))
        recs.append(spec^)
    var num_nested = types[0].num_nested
    if len(recs) != len(types) + num_nested:
        reject("number of exported recursors disagrees with the derived declaration")
    var declares_nat = check_nat_inductives(k, types, lparams, is_unsafe)
    check_bool_inductives(k, types, lparams, is_unsafe)
    add_inductive(k, lparams, nparams, types, recs, is_unsafe)
    # the exported metadata must agree with what the checker derived
    for t in range(len(types)):
        var ii = k.env.find(types[t].name)
        if k.env.consts[ii].is_rec != types[t].is_rec:
            reject("exported isRec disagrees with the derived value")
        if not k.lean_438_rules and k.env.consts[ii].is_reflexive != types[t].is_reflexive:
            reject("exported isRec/isReflexive disagrees with the derived value")
    for i in range(len(ctor_name)):
        var ci = k.env.find(ctor_name[i])
        if (
            k.env.consts[ci].induct != ctor_induct[i]
            or k.env.consts[ci].cidx != ctor_cidx[i]
            or k.env.consts[ci].num_params != ctor_nparams[i]
            or k.env.consts[ci].num_fields != ctor_nfields[i]
        ):
            reject("exported constructor metadata disagrees with the derived value")
    if declares_nat:
        load_nat_reference(k, ld)
        k.nat_validated = True


def finish(mut k: Kernel, mut ld: Loader) raises:
    """Check the bodies of unsafe and partial definitions, which were added before checking.
    They see the whole environment and the state at the end of the export."""
    drain(k, ld)
    for i in range(len(ld.pending)):
        var idx = ld.pending[i].idx
        ld.go_to(k, idx, ld.pending[i].line)
        k.reset(k.env.consts[idx].lparams.copy(), ld.pending[i].safety)
        var type = k.exprs.in_table(k.env.consts[idx].type)
        check_value(k, type, k.exprs.in_table(k.env.consts[idx].value))
