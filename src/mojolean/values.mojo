"""Semantic values for normalization by evaluation (docs/NBE.md).

A value is a dense UInt32 id into column arrays, like an expression. Values are
hash-consed, so equal ids mean equal values; the converse does not hold, so an id
comparison is a sufficient test of definitional equality, never a reason to answer false.

Kinds and fields:
  V_ATOM  a = expression id of a sort, constant, literal or free variable (let-bound ones too:
          `nbe_whnf_core` unfolds them)
  V_LVL   a = de Bruijn level of a local introduced while reading a closure back
  V_APP   a = function value (a neutral: atom, level, projection or application), b = argument
  V_PROJ  a = the projection `proj(name, index, bvar 0)`, which gives the structure name and
          field index, b = value of the structure
  V_CLO   a = lambda or Pi expression id, b = environment of its free bound variables

An environment is an interned list of values: ENV_EMPTY, or a cell (head value, tail
environment). De Bruijn index 0 is the head.

Values hold expression ids, which `ExprStore.truncate` invalidates. Under --nbe-check the store
is cleared in `Kernel.reset`, so it is kept within a declaration and never read across
declarations; `nbe_selfcheck` also clears it.
"""

from mojolean.hashmap import U32Scratch, U64Scratch, EMPTY32

comptime V_ATOM: UInt8 = 0
comptime V_LVL: UInt8 = 1
comptime V_APP: UInt8 = 2
comptime V_PROJ: UInt8 = 3
comptime V_CLO: UInt8 = 4

comptime ENV_EMPTY: UInt32 = 0


@always_inline
def _pair(a: UInt32, b: UInt32) -> UInt64:
    return (UInt64(a) << 32) | UInt64(b)


struct ValueStore(Movable):
    var kind: List[UInt8]
    var a: List[UInt32]
    var b: List[UInt32]
    # whether the value mentions a free variable (as `has_fvar` for expressions)
    var open: List[Bool]
    # hash-consing, one table per kind
    var atoms: U32Scratch
    var lvls: U32Scratch
    var apps: U64Scratch
    var projs: U64Scratch
    var clos: U64Scratch
    # environments: cell i is (env_head[i], env_tail[i]); cell 0 is the empty environment
    var env_head: List[UInt32]
    var env_tail: List[UInt32]
    var env_open: List[Bool]
    var envs: U64Scratch
    # evaluation memo: (expression, environment) -> value
    var memo: U64Scratch
    # readback memo: (value, depth) -> expression
    var quoted: U64Scratch
    # memo of the substitution-based normal form the self-check compares against
    var ref_nf: U32Scratch
    var ref_nf_lets: U32Scratch  # the same, also unfolding let-bound free variables
    # weak head normal forms (nbe_whnf.mojo): whnf_core and whnf
    var whnf_core_v: U32Scratch
    var whnf_v: U32Scratch
    var whnf_core_cheap_v: U32Scratch  # whnf_core with cheap projections
    # types of values (nbe_type.mojo)
    var type_v: U32Scratch
    # values of recursor rule right-hand sides: (rule rhs, head constant) -> value
    var rule_v: U64Scratch
    # lazy delta pairs whose arguments were already found unequal (nbe_defeq.mojo)
    var failure: U64Scratch
    # pairs of values found definitionally equal (nbe_defeq.mojo), as `eqv` for expressions
    var equal: U64Scratch
    # set while --nbe-check compares a whnf result or a type, so the checks are not reentered
    # scratch stack for application arguments during evaluation
    var stack: List[UInt32]
    var busy: Bool
    # work budget and recursion depth; running out raises NBE_FUEL
    var fuel: Int
    var depth: Int

    def __init__(out self):
        self.kind = List[UInt8]()
        self.a = List[UInt32]()
        self.b = List[UInt32]()
        self.open = List[Bool]()
        self.atoms = U32Scratch()
        self.lvls = U32Scratch()
        self.apps = U64Scratch()
        self.projs = U64Scratch()
        self.clos = U64Scratch()
        self.env_head = List[UInt32](length=1, fill=0)
        self.env_tail = List[UInt32](length=1, fill=0)
        self.env_open = List[Bool](length=1, fill=False)
        self.envs = U64Scratch()
        self.memo = U64Scratch()
        self.quoted = U64Scratch()
        self.ref_nf = U32Scratch()
        self.ref_nf_lets = U32Scratch()
        self.whnf_core_v = U32Scratch()
        self.whnf_v = U32Scratch()
        self.whnf_core_cheap_v = U32Scratch()
        self.type_v = U32Scratch()
        self.rule_v = U64Scratch()
        self.failure = U64Scratch()
        self.equal = U64Scratch()
        self.stack = List[UInt32]()
        self.busy = False
        self.fuel = 0
        self.depth = 0

    def clear(mut self):
        """Drop every value and environment. The tables keep their capacity."""
        self.kind.clear()
        self.a.clear()
        self.b.clear()
        self.open.clear()
        self.atoms.clear()
        self.lvls.clear()
        self.apps.clear()
        self.projs.clear()
        self.clos.clear()
        self.env_head.resize(1, 0)
        self.env_tail.resize(1, 0)
        self.env_open.resize(1, False)
        self.envs.clear()
        self.memo.clear()
        self.quoted.clear()
        self.ref_nf.clear()
        self.ref_nf_lets.clear()
        self.whnf_core_v.clear()
        self.whnf_v.clear()
        self.whnf_core_cheap_v.clear()
        self.type_v.clear()
        self.rule_v.clear()
        self.failure.clear()
        self.equal.clear()
        self.stack.clear()
        self.depth = 0

    def size(self) -> Int:
        return len(self.kind)

    @always_inline
    def k(self, v: UInt32) -> UInt8:
        return self.kind[Int(v)]

    @always_inline
    def ga(self, v: UInt32) -> UInt32:
        return self.a[Int(v)]

    @always_inline
    def gb(self, v: UInt32) -> UInt32:
        return self.b[Int(v)]

    def _new(mut self, k: UInt8, a: UInt32, b: UInt32, open: Bool) -> UInt32:
        var id = UInt32(len(self.kind))
        self.kind.append(k)
        self.a.append(a)
        self.b.append(b)
        self.open.append(open)
        return id

    @always_inline
    def is_open(self, v: UInt32) -> Bool:
        return self.open[Int(v)]

    def atom(mut self, e: UInt32, open: Bool = False) -> UInt32:
        """The atom for expression `e`; `open` if `e` is a free variable."""
        var hit = self.atoms.get(e)
        if hit != EMPTY32:
            return hit
        var v = self._new(V_ATOM, e, 0, open)
        self.atoms.put(e, v)
        return v

    def lvl(mut self, l: UInt32) -> UInt32:
        var hit = self.lvls.get(l)
        if hit != EMPTY32:
            return hit
        var v = self._new(V_LVL, l, 0, False)
        self.lvls.put(l, v)
        return v

    def app(mut self, f: UInt32, x: UInt32) -> UInt32:
        var key = _pair(f, x)
        var hit = self.apps.get(key)
        if hit != EMPTY32:
            return hit
        var v = self._new(V_APP, f, x, self.open[Int(f)] or self.open[Int(x)])
        self.apps.put(key, v)
        return v

    def proj(mut self, e: UInt32, s: UInt32) -> UInt32:
        var key = _pair(e, s)
        var hit = self.projs.get(key)
        if hit != EMPTY32:
            return hit
        var v = self._new(V_PROJ, e, s, self.open[Int(s)])
        self.projs.put(key, v)
        return v

    def clo(mut self, e: UInt32, env: UInt32, body_open: Bool) -> UInt32:
        """The closure of binder `e` in `env`; `body_open` if `e` mentions a free variable."""
        var key = _pair(e, env)
        var hit = self.clos.get(key)
        if hit != EMPTY32:
            return hit
        var v = self._new(V_CLO, e, env, body_open or self.env_open[Int(env)])
        self.clos.put(key, v)
        return v

    def push(mut self, env: UInt32, v: UInt32) -> UInt32:
        """The environment `env` extended with `v` as de Bruijn index 0."""
        var id = UInt32(len(self.env_head))
        self.env_head.append(v)
        self.env_tail.append(env)
        self.env_open.append(self.open[Int(v)] or self.env_open[Int(env)])
        return id
