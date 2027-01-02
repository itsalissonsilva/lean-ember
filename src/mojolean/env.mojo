"""The environment: checked constants, indexed by name id."""

from mojolean.store import NONE
from mojolean.hashmap import EMPTY32, U32Map, U64Map

comptime REMOVED: UInt32 = 0xFFFFFFFE  # marker for removed names (EMPTY32 = absent)


enum DeclKind(Equatable, TrivialRegisterPassable):
    case AXIOM
    case DEFN
    case THM
    case OPAQUE
    case QUOT
    case INDUCT
    case CTOR
    case REC


enum HintKind(Equatable, TrivialRegisterPassable):
    case OPAQUE
    case ABBREV
    case REGULAR


enum QuotKind(Equatable, TrivialRegisterPassable):
    case TYPE
    case CTOR
    case LIFT
    case IND


enum Safety(Equatable, TrivialRegisterPassable):
    case SAFE
    case UNSAFE
    case PARTIAL


enum ProofKind(Equatable, TrivialRegisterPassable):
    case NOT_KNOWN
    case NEVER
    case MAYBE


struct ConstInfo(Copyable, Movable):
    var kind: DeclKind
    var name: UInt32
    var lparams: List[UInt32]
    var params: UInt32  # their number in `Env.param_lists`
    var type: UInt32
    var value: UInt32
    var hint_kind: HintKind
    var hint_height: UInt32
    var unfold_first: Bool
    var match_size: Int  # see `match_size` in loader.mojo
    # `casesOn` definitions (`find_cases_on`): the recursor, or -1, the number of parameters, and
    # which of them are the major premise and the minor premises
    var cases_rec: Int
    var cases_arity: Int
    var cases_major: Int
    var cases_minors: List[Int]
    # definitions whose body builds a structure or takes one field of a parameter (`find_fields`):
    # their number of parameters, or -1
    var makes_arity: Int
    var field_arity: Int
    var proofs: ProofKind  # whether its applications may be proofs
    var proof_args: UInt64  # bit i: argument i is a proof, if `proof_args_known`
    var proof_args_known: Bool
    var safety: Safety
    # inductive types
    var num_params: Int
    var num_indices: Int
    var all: List[UInt32]
    var ctors: List[UInt32]
    var is_rec: Bool
    var is_reflexive: Bool
    var is_impredicative: Bool
    var has_large_elim: Bool
    var has_projections: Bool
    var has_eta: Bool
    var num_nested: Int
    # constructors
    var induct: UInt32
    var cidx: Int
    var num_fields: Int
    # recursors
    var num_motives: Int
    var num_minors: Int
    var rule_ctor: List[UInt32]
    var rule_nfields: List[Int]
    var rule_rhs: List[UInt32]
    var k: Bool

    def __init__(out self, kind: DeclKind, name: UInt32, var lparams: List[UInt32], type: UInt32):
        self.kind = kind
        self.name = name
        self.lparams = lparams^
        self.params = 0
        self.type = type
        self.value = NONE
        self.hint_kind = .OPAQUE
        self.hint_height = 0
        self.unfold_first = False
        self.match_size = 0
        self.cases_rec = -1
        self.cases_arity = 0
        self.cases_major = 0
        self.cases_minors = List[Int]()
        self.makes_arity = -1
        self.field_arity = -1
        self.proofs = .NOT_KNOWN
        self.proof_args = 0
        self.proof_args_known = False
        self.safety = .SAFE
        self.num_params = 0
        self.num_indices = 0
        self.all = List[UInt32]()
        self.ctors = List[UInt32]()
        self.is_rec = False
        self.is_reflexive = False
        self.is_impredicative = False
        self.has_large_elim = False
        self.has_projections = False
        self.has_eta = False
        self.num_nested = 0
        self.induct = 0
        self.cidx = 0
        self.num_fields = 0
        self.num_motives = 0
        self.num_minors = 0
        self.rule_ctor = List[UInt32]()
        self.rule_nfields = List[Int]()
        self.rule_rhs = List[UInt32]()
        self.k = False

    def is_unsafe(self) -> Bool:
        return self.safety == .UNSAFE

    def has_delta(self) -> Bool:
        """Definitions and theorems unfold; opaques, axioms and the rest do not."""
        return (self.kind == .DEFN or self.kind == .THM) and self.value != NONE

    @always_inline
    def first_index_idx(self) -> Int:
        """The position of a recursor's first index, after its parameters, motives and minor premises."""
        return self.num_params + self.num_motives + self.num_minors

    @always_inline
    def major_idx(self) -> Int:
        """The position of a recursor's major premise."""
        return self.first_index_idx() + self.num_indices

    @always_inline
    def rule_for(self, ctor: UInt32) -> Int:
        """The position of a recursor's rule for the constructor `ctor`, or -1."""
        for i in range(len(self.rule_ctor)):
            if self.rule_ctor[i] == ctor:
                return i
        return -1


comptime NO_LIMIT = Int(1) << 62


struct Env(Movable):
    var consts: List[ConstInfo]
    var by_name: U32Map
    var param_lists: List[List[UInt32]]  # of universe parameters; empty if only a prefix of others
    var param_ids: U64Map  # (number of a list, one more name) -> number of the longer list
    var quot_added: Int  # quotient constants added so far, in the order of `QuotKind`
    var quot_init: Bool  # all four are present, so `Quot.lift` and `Quot.ind` reduce
    # Constants at this index or later are invisible: a queued declaration, checked after
    # later ones are read, sees only the declarations before it (docs/PARALLEL.md).
    var limit: Int

    def __init__(out self):
        self.consts = List[ConstInfo]()
        self.by_name = U32Map()
        self.param_lists = [List[UInt32]()]
        self.param_ids = U64Map()
        self.quot_added = 0
        self.quot_init = False
        self.limit = NO_LIMIT

    def find(self, name: UInt32) -> Int:
        """Index of the constant named `name`, or -1 if there is none before `limit`."""
        var r = self.by_name.get(name)
        if r >= REMOVED or Int(r) >= self.limit:
            return -1
        return Int(r)

    def contains(self, name: UInt32) -> Bool:
        return self.find(name) >= 0

    def add(mut self, var ci: ConstInfo):
        var name = ci.name
        self.by_name.put(name, UInt32(len(self.consts)))
        ci.params = self._params(ci.lparams)
        self.consts.append(ci^)

    def _params(mut self, names: List[UInt32]) -> UInt32:
        """The number of a list of universe parameters. Constants with the same list share it."""
        var id: UInt32 = 0
        for i in range(len(names)):
            var key = UInt64(id) << 32 | UInt64(names[i])
            var next = self.param_ids.get(key)
            if next == EMPTY32:
                next = UInt32(len(self.param_lists))
                self.param_lists.append(List[UInt32]())
                self.param_ids.put(key, next)
            id = next
        if len(self.param_lists[Int(id)]) != len(names):
            self.param_lists[Int(id)] = names.copy()
        return id

    def param_set(mut self, names: List[UInt32]) -> UInt32:
        """A number for a set of universe parameters: that of their list in order of ids. 0 is the empty one."""
        var ordered = names.copy()
        sort(ordered)
        return self._params(ordered)

    def size(self) -> Int:
        return len(self.consts)

    def truncate(mut self, n: Int):
        """Drop the constants from index `n` on (a declaration being rolled back). Their names
        are unique, since `check_name` rejects duplicates, so they become unknown again."""
        while len(self.consts) > n:
            self.by_name.put(self.consts[len(self.consts) - 1].name, REMOVED)
            _ = self.consts.pop()

    def remove(mut self, name: UInt32):
        """Forget a constant (used to drop auxiliary nested-inductive types)."""
        self.by_name.put(name, REMOVED)
