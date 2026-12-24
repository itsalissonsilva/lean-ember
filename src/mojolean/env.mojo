"""The environment: checked constants, indexed by name id."""

from mojolean.store import NONE
from mojolean.hashmap import U32Map

comptime REMOVED: UInt32 = 0xFFFFFFFE  # marker for removed names (EMPTY32 = absent)

comptime C_AXIOM: UInt8 = 0
comptime C_DEFN: UInt8 = 1
comptime C_THM: UInt8 = 2
comptime C_OPAQUE: UInt8 = 3
comptime C_QUOT: UInt8 = 4
comptime C_INDUCT: UInt8 = 5
comptime C_CTOR: UInt8 = 6
comptime C_REC: UInt8 = 7

comptime H_OPAQUE: UInt8 = 0
comptime H_ABBREV: UInt8 = 1
comptime H_REGULAR: UInt8 = 2

comptime Q_TYPE: UInt8 = 0
comptime Q_CTOR: UInt8 = 1
comptime Q_LIFT: UInt8 = 2
comptime Q_IND: UInt8 = 3

comptime SAFE: UInt8 = 0
comptime UNSAFE: UInt8 = 1
comptime PARTIAL: UInt8 = 2


struct ConstInfo(Copyable, Movable):
    var kind: UInt8
    var name: UInt32
    var lparams: List[UInt32]
    var type: UInt32
    var value: UInt32
    var hint_kind: UInt8
    var hint_height: UInt32
    var unfold_first: Bool
    # the parameter a definition matches on first (`matched_parameter`), or -1
    var matches_on: Int
    # `casesOn` definitions (`find_cases_on`): the recursor, or -1, the number of parameters, and
    # which of them are the major premise and the minor premises
    var cases_rec: Int
    var cases_arity: Int
    var cases_major: Int
    var cases_minors: List[Int]
    var safety: UInt8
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
    # quotients
    var quot_kind: UInt8

    def __init__(out self, kind: UInt8, name: UInt32, var lparams: List[UInt32], type: UInt32):
        self.kind = kind
        self.name = name
        self.lparams = lparams^
        self.type = type
        self.value = NONE
        self.hint_kind = H_OPAQUE
        self.hint_height = 0
        self.unfold_first = False
        self.matches_on = -1
        self.cases_rec = -1
        self.cases_arity = 0
        self.cases_major = 0
        self.cases_minors = List[Int]()
        self.safety = SAFE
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
        self.quot_kind = Q_TYPE

    def is_unsafe(self) -> Bool:
        return self.safety == UNSAFE

    def has_delta(self) -> Bool:
        """Definitions and theorems unfold; opaques, axioms and the rest do not."""
        return (self.kind == C_DEFN or self.kind == C_THM) and self.value != NONE


comptime NO_LIMIT = Int(1) << 62


struct Env(Movable):
    var consts: List[ConstInfo]
    var by_name: U32Map
    var quot_added: Int  # quotient constants added so far, in the order of the `Q_*` kinds
    var quot_init: Bool  # all four are present, so `Quot.lift` and `Quot.ind` reduce
    # Constants at this index or later are invisible: a queued declaration, checked after
    # later ones are read, sees only the declarations before it (docs/PARALLEL.md).
    var limit: Int

    def __init__(out self):
        self.consts = List[ConstInfo]()
        self.by_name = U32Map()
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
        self.consts.append(ci^)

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
