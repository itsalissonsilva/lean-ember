"""Kernel state: term stores, environment, local context and type-checker caches.

The type checker (tc.mojo), inductive declarations (inductive.mojo) and the export
loader (loader.mojo) are free functions over a single `Kernel` value.

Errors are raised as `Error("REJECT: ...")` when a declaration is ill-typed and as
`Error("DECLINE: ...")` when the input uses something this checker does not support.
"""

from mojolean.stats import STATS
from mojolean.store import (
    NONE,
    F_FVAR,
    F_LPARAM,
    NameTable,
    LevelStore,
    LevelLists,
    ExprStore,
)
from mojolean.env import Env, Safety, NO_LIMIT
from mojolean.bignat import BigNat
from mojolean.values import ValueStore
from mojolean.hashmap import U32Map, U64Map, U32Scratch, U64Scratch, GenMap, EMPTY32


# The branch of `is_def_eq_core` that answers each call, counted in a -D STATS build
# (`same` is also counted by the identical-handle shortcut in `is_def_eq`).
# Counts are per call: `retry_whnf_core` forwards to a nested call, which is
# counted again, and lazy delta's nested calls are counted too.
comptime D_SAME: Int = 0
comptime D_QUICK: Int = 1
comptime D_BOOL_TRUE: Int = 2
comptime D_QUICK_WHNF_CORE: Int = 3
comptime D_PROOF_IRREL: Int = 4
comptime D_LAZY_DELTA_TRUE: Int = 5
comptime D_LAZY_DELTA_FALSE: Int = 6
comptime D_CONST: Int = 7
comptime D_FVAR: Int = 8
comptime D_PROJ: Int = 9
comptime D_RETRY_WHNF_CORE: Int = 10
comptime D_APP: Int = 11
comptime D_ETA: Int = 12
comptime D_ETA_STRUCT: Int = 13
comptime D_STRING_LIT: Int = 14
comptime D_UNIT_LIKE: Int = 15
comptime D_NOT_EQUAL: Int = 16
comptime D_COUNT: Int = 17
comptime DEFEQ_BRANCHES: Array[StaticString, D_COUNT] = [
    "same",
    "quick",
    "bool_true",
    "quick_whnf_core",
    "proof_irrel",
    "lazy_delta_true",
    "lazy_delta_false",
    "const",
    "fvar",
    "proj",
    "retry_whnf_core",
    "app",
    "eta",
    "eta_struct",
    "string_lit",
    "unit_like",
    "not_equal",
]


comptime N_COUNTERS = 8 + D_COUNT
"""The number of work counters in `Kernel.counters`."""


comptime CLOSED_SLOTS = 1 << 16


comptime SOFT_LIMIT = "SOFT: step limit reached"


struct Kernel(Movable):
    var names: NameTable
    var levels: LevelStore
    var lls: LevelLists
    var exprs: ExprStore
    var env: Env
    var lean_438_rules: Bool
    var nat_validated: Bool
    var native_nat_ops: U32Map
    var nats: List[BigNat]
    var nat_index: U64Map
    var strs: List[String]
    var str_index: Dict[String, UInt32]

    # local context, indexed by free-variable id
    var lc_type: List[UInt32]
    var lc_value: List[UInt32]

    # per-declaration checker state
    var lparams: List[UInt32]
    var safety: Safety
    var eager_reduce: Bool
    # reduction steps (whnf_core and is_def_eq_core calls), and the count past which they raise
    # SOFT_LIMIT. It bounds inductive checks in the reader (loader.mojo) and each `attempt`
    # (tc.mojo); the steps of those that fail add up in `wasted_steps`.
    var steps: Int
    var step_limit: Int
    var wasted_steps: Array[Int, 3]
    var attempting: Bool
    var counted_size: Int  # of `exprs`, at the last step of an attempt
    var infer_i: U32Scratch
    var infer_c: U32Scratch
    # Only safe definition headers and bodies can share checked, closed types.
    # The low word is the exact expression id, the high word its type.
    var closed_types: List[UInt64]
    var stable_limit: Int
    var n_closed_hits: Int
    var whnf_core_c: U32Scratch
    var whnf_c: U32Scratch
    var unfold_c: U32Scratch
    var eqv: U32Scratch
    var failure: U64Scratch
    var unit_like_c: U32Scratch
    var vals: ValueStore  # of the fast engine
    var lp_map: GenMap
    # work counters, counted only in a -D STATS build (printed with --stats)
    var n_whnf: Int
    var n_whnf_core: Int
    var n_defeq: Int
    var n_infer: Int
    var n_fast: Int  # declarations the fast engine accepted (fast.mojo)
    var n_fast_left: Int  # and those it left to the checker
    var defeq_by: Array[Int, D_COUNT]

    # well-known names
    var n_Nat: UInt32
    var n_Nat_zero: UInt32
    var n_Nat_succ: UInt32
    var n_Nat_add: UInt32
    var n_Nat_sub: UInt32
    var n_Nat_mul: UInt32
    var n_Nat_div: UInt32
    var n_Nat_mod: UInt32
    var n_Nat_gcd: UInt32
    var n_Nat_beq: UInt32
    var n_Nat_ble: UInt32
    var n_Nat_pow: UInt32
    var n_Nat_land: UInt32
    var n_Nat_lor: UInt32
    var n_Nat_xor: UInt32
    var n_Nat_shiftLeft: UInt32
    var n_Nat_shiftRight: UInt32
    var n_Nat_log2: UInt32
    var n_Bool: UInt32
    var n_Bool_true: UInt32
    var n_Bool_false: UInt32
    var n_String: UInt32
    var n_String_ofList: UInt32
    var n_Char: UInt32
    var n_Char_ofNat: UInt32
    var n_List: UInt32
    var n_List_nil: UInt32
    var n_List_cons: UInt32
    var n_Eq: UInt32
    var n_Quot: UInt32
    var n_Quot_mk: UInt32
    var n_Quot_lift: UInt32
    var n_Quot_ind: UInt32
    var n_eagerReduce: UInt32
    var n_optParam: UInt32
    var n_outParam: UInt32
    var n_autoParam: UInt32
    var n_semiOutParam: UInt32

    # frequently used expressions
    var e_prop: UInt32
    var e_nat: UInt32
    var e_nat_zero: UInt32
    var e_nat_succ: UInt32
    var e_bool_true: UInt32
    var e_bool_false: UInt32

    def __init__(out self):
        self.names = NameTable()
        self.levels = LevelStore()
        self.lls = LevelLists()
        self.exprs = ExprStore()
        self.env = Env()
        self.lean_438_rules = False
        self.nat_validated = False
        self.native_nat_ops = U32Map()
        self.nats = List[BigNat]()
        self.nat_index = U64Map()
        self.strs = List[String]()
        self.str_index = Dict[String, UInt32]()
        self.lc_type = List[UInt32]()
        self.lc_value = List[UInt32]()
        self.lparams = List[UInt32]()
        self.safety = .SAFE
        self.eager_reduce = False
        self.steps = 0
        self.step_limit = NO_LIMIT
        self.wasted_steps = Array[Int, 3](fill=0)
        self.attempting = False
        self.counted_size = 0
        self.infer_i = U32Scratch()
        self.infer_c = U32Scratch()
        self.closed_types = List[UInt64](length=CLOSED_SLOTS, fill=0xFFFFFFFFFFFFFFFF)
        self.stable_limit = 0
        self.n_closed_hits = 0
        self.whnf_core_c = U32Scratch()
        self.whnf_c = U32Scratch()
        self.unfold_c = U32Scratch()
        self.eqv = U32Scratch()
        self.failure = U64Scratch()
        self.unit_like_c = U32Scratch()
        self.vals = ValueStore()
        self.lp_map = GenMap()
        self.n_whnf = 0
        self.n_whnf_core = 0
        self.n_defeq = 0
        self.n_infer = 0
        self.n_fast = 0
        self.n_fast_left = 0
        self.defeq_by = Array[Int, D_COUNT](fill=0)
        self.n_Nat = self.names.intern_dotted("Nat")
        self.n_Nat_zero = self.names.intern_dotted("Nat.zero")
        self.n_Nat_succ = self.names.intern_dotted("Nat.succ")
        self.n_Nat_add = self.names.intern_dotted("Nat.add")
        self.n_Nat_sub = self.names.intern_dotted("Nat.sub")
        self.n_Nat_mul = self.names.intern_dotted("Nat.mul")
        self.n_Nat_div = self.names.intern_dotted("Nat.div")
        self.n_Nat_mod = self.names.intern_dotted("Nat.mod")
        self.n_Nat_gcd = self.names.intern_dotted("Nat.gcd")
        self.n_Nat_beq = self.names.intern_dotted("Nat.beq")
        self.n_Nat_ble = self.names.intern_dotted("Nat.ble")
        self.n_Nat_pow = self.names.intern_dotted("Nat.pow")
        self.n_Nat_land = self.names.intern_dotted("Nat.land")
        self.n_Nat_lor = self.names.intern_dotted("Nat.lor")
        self.n_Nat_xor = self.names.intern_dotted("Nat.xor")
        self.n_Nat_shiftLeft = self.names.intern_dotted("Nat.shiftLeft")
        self.n_Nat_shiftRight = self.names.intern_dotted("Nat.shiftRight")
        self.n_Nat_log2 = self.names.intern_dotted("Nat.log2")
        self.n_Bool = self.names.intern_dotted("Bool")
        self.n_Bool_true = self.names.intern_dotted("Bool.true")
        self.n_Bool_false = self.names.intern_dotted("Bool.false")
        self.n_String = self.names.intern_dotted("String")
        self.n_String_ofList = self.names.intern_dotted("String.ofList")
        self.n_Char = self.names.intern_dotted("Char")
        self.n_Char_ofNat = self.names.intern_dotted("Char.ofNat")
        self.n_List = self.names.intern_dotted("List")
        self.n_List_nil = self.names.intern_dotted("List.nil")
        self.n_List_cons = self.names.intern_dotted("List.cons")
        self.n_Eq = self.names.intern_dotted("Eq")
        self.n_Quot = self.names.intern_dotted("Quot")
        self.n_Quot_mk = self.names.intern_dotted("Quot.mk")
        self.n_Quot_lift = self.names.intern_dotted("Quot.lift")
        self.n_Quot_ind = self.names.intern_dotted("Quot.ind")
        self.n_eagerReduce = self.names.intern_dotted("eagerReduce")
        self.n_optParam = self.names.intern_dotted("optParam")
        self.n_outParam = self.names.intern_dotted("outParam")
        self.n_autoParam = self.names.intern_dotted("autoParam")
        self.n_semiOutParam = self.names.intern_dotted("semiOutParam")
        self.e_prop = self.exprs.sort(0, False)
        self.e_nat = self.exprs.const(self.n_Nat, 0, False)
        self.e_nat_zero = self.exprs.const(self.n_Nat_zero, 0, False)
        self.e_nat_succ = self.exprs.const(self.n_Nat_succ, 0, False)
        self.e_bool_true = self.exprs.const(self.n_Bool_true, 0, False)
        self.e_bool_false = self.exprs.const(self.n_Bool_false, 0, False)

    @always_inline
    def nat_at(self, i: UInt32) -> BigNat:
        return self.nats[Int(i)].copy()

    @always_inline
    def nat_eq(self, i: UInt32, v: BigNat) -> Bool:
        return self.nats[Int(i)].eq(v)

    @always_inline
    def nat_is_zero(self, i: UInt32) -> Bool:
        return self.nats[Int(i)].is_zero()

    @always_inline
    def str_at(self, i: UInt32) -> String:
        return self.strs[Int(i)]

    @always_inline
    def native_nat_op(self, n: UInt32) -> Bool:
        """Whether the Nat operation `n` reduces natively for the declaration being checked:
        `native_nat_ops` maps it to the index of its definition, which must be visible."""
        var at = self.native_nat_ops.get(n)
        return at != EMPTY32 and Int(at) < self.env.limit

    def bounded(self) -> Bool:
        return self.step_limit != NO_LIMIT

    def charge(mut self, n: Int) raises:
        """Count `n` steps of work at once (see `tick`)."""
        self.steps += n
        if n > 100000:
            print("!", n, self.names.to_string(self.env.consts[self.env.limit].name) if self.env.limit < self.env.size() else String("?"))
        if self.steps > self.step_limit:
            raise Error(SOFT_LIMIT)

    @always_inline
    def tick(mut self) raises:
        self.steps += 1
        if self.attempting:  # a step may instantiate a large body: 16 new terms are one more
            self.steps += (self.exprs.size() - self.counted_size) // 16
            self.counted_size = self.exprs.size()
        if self.steps > self.step_limit:
            raise Error(SOFT_LIMIT)

    # ------------------------------------------------------------------
    # work counters: no-ops unless built with -D STATS
    # ------------------------------------------------------------------

    @always_inline
    def count_infer(mut self):
        comptime if STATS:
            self.n_infer += 1

    @always_inline
    def count_whnf(mut self):
        comptime if STATS:
            self.n_whnf += 1

    @always_inline
    def count_whnf_core(mut self):
        comptime if STATS:
            self.n_whnf_core += 1

    @always_inline
    def count_defeq(mut self):
        comptime if STATS:
            self.n_defeq += 1

    @always_inline
    def count_fast(mut self, accepted: Bool):
        comptime if STATS:
            if accepted:
                self.n_fast += 1
            else:
                self.n_fast_left += 1

    @always_inline
    def settled(mut self, branch: Int):
        """Count the `is_def_eq`/`is_def_eq_core` branch that answered a call."""
        comptime if STATS:
            self.defeq_by[branch] += 1

    def counters(self) -> List[Int]:
        """The work counters (`N_COUNTERS` of them), which a worker process hands to its parent."""
        var c = List[Int](capacity=N_COUNTERS)
        c.append(self.n_whnf)
        c.append(self.n_whnf_core)
        c.append(self.n_defeq)
        c.append(self.n_infer)
        c.append(self.n_closed_hits)
        c.append(self.exprs.n_intern)
        c.append(self.n_fast)
        c.append(self.n_fast_left)
        for i in range(D_COUNT):
            c.append(self.defeq_by[i])
        return c^

    def add_counters(mut self, c: List[Int], base: List[Int]):
        """Add the work a worker did, `c` less the counts `base` it started from."""
        self.n_whnf += c[0] - base[0]
        self.n_whnf_core += c[1] - base[1]
        self.n_defeq += c[2] - base[2]
        self.n_infer += c[3] - base[3]
        self.n_closed_hits += c[4] - base[4]
        self.exprs.n_intern += c[5] - base[5]
        self.n_fast += c[6] - base[6]
        self.n_fast_left += c[7] - base[7]
        for i in range(D_COUNT):
            self.defeq_by[i] += c[8 + i] - base[8 + i]

    # ------------------------------------------------------------------
    # per-declaration state
    # ------------------------------------------------------------------

    @always_inline
    def checked_type(mut self, e: UInt32) -> UInt32:
        var hit = self.infer_c.get(e)
        if hit != EMPTY32:
            return hit
        if Int(e) < self.stable_limit:
            var entry = self.closed_types[Int(e) & (CLOSED_SLOTS - 1)]
            if entry.cast[DType.uint32]() == e:
                comptime if STATS:
                    self.n_closed_hits += 1
                return (entry >> 32).cast[DType.uint32]()
        return EMPTY32

    @always_inline
    def remember_type(mut self, e: UInt32, t: UInt32):
        # Both ids must survive rollback. Neither may depend on the current
        # universe parameters or local context. infer already checked that e has no loose variables.
        if Int(max(e, t)) < self.stable_limit:
            if (self.exprs.info(e) | self.exprs.info(t)) & (F_FVAR | F_LPARAM) == 0 and not self.exprs.has_loose(t):
                self.closed_types[Int(e) & (CLOSED_SLOTS - 1)] = (UInt64(t) << 32) | UInt64(e)

    def freeze(mut self):
        """Prepare a worker process (procs.mojo): what it inherited from its parent is shared copy
        on write, so it stops writing the expression table and starts its caches afresh, rather
        than copy every page of them it would touch."""
        self.exprs.freeze()
        self.infer_i = U32Scratch()
        self.infer_c = U32Scratch()
        self.whnf_core_c = U32Scratch()
        self.whnf_c = U32Scratch()
        self.unfold_c = U32Scratch()
        self.eqv = U32Scratch()
        self.failure = U64Scratch()
        self.unit_like_c = U32Scratch()
        self.vals = ValueStore()
        self.lp_map = GenMap()

    def reset(mut self, var lparams: List[UInt32], safety: Safety):
        self.lparams = lparams^
        self.safety = safety
        self.eager_reduce = False
        self.infer_i.clear()
        self.infer_c.clear()
        self.stable_limit = 0
        self.wasted_steps = Array[Int, 3](fill=0)
        self.attempting = False
        self.counted_size = 0
        self.whnf_core_c.clear()
        self.whnf_c.clear()
        self.unfold_c.clear()
        self.eqv.clear()
        self.failure.clear()
        self.unit_like_c.clear()

    # ------------------------------------------------------------------
    # term construction helpers
    # ------------------------------------------------------------------

    def mk_sort(mut self, l: UInt32) -> UInt32:
        return self.exprs.sort(l, self.levels.has_param(l))

    def mk_const(mut self, n: UInt32, ls: List[UInt32]) -> UInt32:
        var ll = self.lls.intern(ls, self.levels)
        return self.exprs.const(n, ll, self.lls.has_param(ll))

    def const_levels(self, e: UInt32) -> List[UInt32]:
        return self.lls.get(self.exprs.gb(e))

    def name_str(self, n: UInt32) -> String:
        return self.names.to_string(n)

    def intern_nat(mut self, var v: BigNat) -> UInt32:
        var h = v.hash()
        while True:
            var found = self.nat_index.get(h)
            if found == EMPTY32:
                break
            if self.nat_eq(found, v):
                return found
            h += 1
        var id = UInt32(len(self.nats))
        self.nats.append(v^)
        self.nat_index.put(h, id)
        return id

    def mk_nat(mut self, var v: BigNat) -> UInt32:
        var id = self.intern_nat(v^)
        return self.exprs.natlit(id)

    def nat_val(self, e: UInt32) -> BigNat:
        """Value of a Nat literal expression."""
        return self.nat_at(self.exprs.ga(e))

    def mk_str(mut self, s: String) -> UInt32:
        if case .some(id) = self.str_index.get(s):
            return self.exprs.strlit(id)
        var id = UInt32(len(self.strs))
        self.strs.append(s)
        self.str_index[s] = id
        return self.exprs.strlit(id)

    def mk_local(mut self, type: UInt32, value: UInt32 = NONE) -> UInt32:
        var id = UInt32(len(self.lc_type))
        self.lc_type.append(type)
        self.lc_value.append(value)
        return self.exprs.fvar(id)

    @always_inline
    def lc_size(self) -> Int:
        return len(self.lc_type)

    def lc_truncate(mut self, n: Int):
        """Drop the local declarations from index `n` on."""
        self.lc_type.shrink(n)
        self.lc_value.shrink(n)

    @always_inline
    def fvar_type(self, fv: UInt32) -> UInt32:
        return self.lc_type[Int(self.exprs.ga(fv))]

    @always_inline
    def fvar_value(self, fv: UInt32) -> UInt32:
        return self.lc_value[Int(self.exprs.ga(fv))]

    def mk_binding(mut self, is_pi: Bool, fvars: List[UInt32], body: UInt32) -> UInt32:
        """Close `body` over `fvars` (outermost first). Let-variables become `let` binders,
        dropped when unused, as in the C++ kernel's mk_binding."""
        var n = len(fvars)
        var r = self.exprs.abstract(body, fvars)
        var i = n - 1
        while i >= 0:
            var fv = fvars[i]
            var prefix = List[UInt32](capacity=i)
            for j in range(i):
                prefix.append(fvars[j])
            var ty = self.exprs.abstract(self.fvar_type(fv), prefix)
            var val = self.fvar_value(fv)
            if val != NONE:
                if self.exprs.has_loose_bvar(r, 0):
                    var v = self.exprs.abstract(val, prefix)
                    r = self.exprs.let_(ty, v, r)
                else:
                    r = self.exprs.lower(r, 1, 1)
            elif is_pi:
                r = self.exprs.pi(ty, r)
            else:
                r = self.exprs.lam(ty, r)
            i -= 1
        return r

    def mk_pi_fvars(mut self, fvars: List[UInt32], body: UInt32) -> UInt32:
        return self.mk_binding(True, fvars, body)

    def mk_lam_fvars(mut self, fvars: List[UInt32], body: UInt32) -> UInt32:
        return self.mk_binding(False, fvars, body)

    def instantiate_lparams(mut self, e: UInt32, params: List[UInt32], vals: List[UInt32]) -> UInt32:
        if len(params) == 0 or not self.exprs.has_lparam(e):
            return e
        self.lp_map.begin()
        return self._inst_lp(e, params, vals)

    def _inst_lp(mut self, e: UInt32, params: List[UInt32], vals: List[UInt32]) -> UInt32:
        if not self.exprs.has_lparam(e):
            return e
        var hit = self.lp_map.get(UInt64(e))
        if hit != EMPTY32:
            return hit
        var k = self.exprs.k(e)
        var r: UInt32
        match k:
            case .SORT:
                r = self.mk_sort(self.levels.instantiate(self.exprs.ga(e), params, vals))
            case .CONST:
                var ls = self.const_levels(e)
                for i in range(len(ls)):
                    ls[i] = self.levels.instantiate(ls[i], params, vals)
                r = self.mk_const(self.exprs.ga(e), ls)
            case .APP:
                var f = self._inst_lp(self.exprs.ga(e), params, vals)
                var x = self._inst_lp(self.exprs.gb(e), params, vals)
                r = self.exprs.app(f, x)
            case .LAM:
                var t = self._inst_lp(self.exprs.ga(e), params, vals)
                var bd = self._inst_lp(self.exprs.gb(e), params, vals)
                r = self.exprs.lam(t, bd)
            case .PI:
                var t = self._inst_lp(self.exprs.ga(e), params, vals)
                var bd = self._inst_lp(self.exprs.gb(e), params, vals)
                r = self.exprs.pi(t, bd)
            case .LET:
                var t = self._inst_lp(self.exprs.ga(e), params, vals)
                var v = self._inst_lp(self.exprs.gb(e), params, vals)
                var bd = self._inst_lp(self.exprs.gc(e), params, vals)
                r = self.exprs.let_(t, v, bd)
            case .PROJ:
                var s = self._inst_lp(self.exprs.gc(e), params, vals)
                r = self.exprs.proj(self.exprs.ga(e), self.exprs.gb(e), s)
            case .BVAR | .FVAR | .NAT | .STR:
                r = e
        self.lp_map.put(UInt64(e), r)
        return r

    def level_params_ok(self, l: UInt32) -> Bool:
        """Every universe parameter in `l` is one of the current declaration's."""
        if not self.levels.has_param(l):
            return True
        match self.levels.k(l):
            case .ZERO:
                return True
            case .PARAM:
                var n = self.levels.ga(l)
                for i in range(len(self.lparams)):
                    if self.lparams[i] == n:
                        return True
                return False
            case .SUCC:
                return self.level_params_ok(self.levels.ga(l))
            case .MAX | .IMAX:
                return self.level_params_ok(self.levels.ga(l)) and self.level_params_ok(self.levels.gb(l))

    def is_const_of(self, e: UInt32, n: UInt32) -> Bool:
        return self.exprs.k(e) == .CONST and self.exprs.ga(e) == n

    def is_app_of_arity(self, e: UInt32, n: UInt32, arity: Int) -> Bool:
        return self.is_const_of(self.exprs.app_fn(e), n) and self.exprs.app_nargs(e) == arity

    def consume_type_annotations(self, e: UInt32) -> UInt32:
        """Strip `optParam`, `autoParam`, `outParam` and `semiOutParam` wrappers."""
        var r = e
        while True:
            if self.is_app_of_arity(r, self.n_optParam, 2) or self.is_app_of_arity(r, self.n_autoParam, 2):
                r = self.exprs.gb(self.exprs.ga(r))
            elif self.is_app_of_arity(r, self.n_outParam, 1) or self.is_app_of_arity(r, self.n_semiOutParam, 1):
                r = self.exprs.gb(r)
            else:
                return r
