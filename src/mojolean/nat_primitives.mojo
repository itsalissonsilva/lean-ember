"""Validate the declarations that the native Nat reducer depends on."""

from std.collections import Dict, List
from mojolean.env import ConstInfo, Env
from mojolean.inductive import IndSpec
from mojolean.kernel import Kernel
from mojolean.tc import is_nat_bin_op, reject


def is_nat_type_name(k: Kernel, name: UInt32) -> Bool:
    return name == k.n_Nat or name == k.n_Nat_zero or name == k.n_Nat_succ


def check_nat_inductives(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], is_unsafe: Bool
) raises -> Bool:
    var declares_nat = False
    for i in range(len(types)):
        var name = types[i].name
        if name == k.n_Nat:
            var one = k.levels.succ(0)
            var nat_sort = k.mk_sort(one)
            var succ_type = k.exprs.pi(k.e_nat, k.e_nat)
            if (
                is_unsafe or len(types) != 1 or len(lparams) != 0
                or types[i].num_params != 0 or types[i].type != nat_sort
                or len(types[i].ctor_names) != 2
                or types[i].ctor_names[0] != k.n_Nat_zero or types[i].ctor_types[0] != k.e_nat
                or types[i].ctor_names[1] != k.n_Nat_succ or types[i].ctor_types[1] != succ_type
            ):
                reject("invalid primitive inductive Nat")
            declares_nat = True
        else:
            if is_nat_type_name(k, name) or is_nat_bin_op(k, name):
                reject(t"invalid declaration for Nat primitive {k.name_str(name)}")
            for ctor in types[i].ctor_names:
                if is_nat_type_name(k, ctor) or is_nat_bin_op(k, ctor):
                    reject(t"invalid constructor for Nat primitive {k.name_str(ctor)}")
    return declares_nat


def _same_ids(a: List[UInt32], b: List[UInt32]) -> Bool:
    if len(a) != len(b):
        return False
    for i in range(len(a)):
        if a[i] != b[i]:
            return False
    return True


def _matches(expected: ConstInfo, actual: ConstInfo, lean_438_rules: Bool) -> Bool:
    if expected.kind != actual.kind or expected.safety != actual.safety:
        return False
    # Recursors are derived from the matched inductive block, not imported.
    if expected.kind != .REC and (expected.type != actual.type or not _same_ids(expected.lparams, actual.lparams)):
        return False
    match expected.kind:
        case .DEFN:
            return expected.value == actual.value
        case .INDUCT:
            return (
                expected.num_params == actual.num_params
                and _same_ids(expected.all, actual.all) and _same_ids(expected.ctors, actual.ctors)
                and (
                    not lean_438_rules or (
                        expected.is_impredicative == actual.is_impredicative
                        and expected.has_large_elim == actual.has_large_elim
                        and expected.has_projections == actual.has_projections
                        and expected.has_eta == actual.has_eta
                        and expected.k == actual.k
                    )
                )
            )
        case .CTOR | .REC:
            return expected.induct == actual.induct
        case .AXIOM | .THM | .OPAQUE | .QUOT:
            return True


struct NatReference(Movable):
    var env: Env
    var requires: Dict[UInt32, List[UInt32]]
    var lean_438_rules: Bool

    def __init__(out self):
        self.env = Env()
        self.requires = Dict[UInt32, List[UInt32]]()
        self.lean_438_rules = False

    def matches(self, k: Kernel, ci: ConstInfo) -> Bool:
        """Whether `ci` and every declaration it requires are the reference ones, so that the
        native reducer computes what the definition does. A primitive that differs from every
        reference (an unsupported Lean release, or a modified definition) is not reduced natively:
        it is checked and unfolded like any other definition."""
        var expected = self.env.find(ci.name)
        if not k.nat_validated or self.lean_438_rules != k.lean_438_rules or expected < 0:
            return False
        if not _matches(self.env.consts[expected], ci, self.lean_438_rules):
            return False
        var deps = self.requires.get(ci.name)
        if not deps:
            return False
        for name in deps.value():
            var reference = self.env.find(name)
            var actual = k.env.find(name)
            if reference < 0 or actual < 0 or not _matches(self.env.consts[reference], k.env.consts[actual], self.lean_438_rules):
                return False
        return True


def matches_any(references: List[NatReference], k: Kernel, ci: ConstInfo) -> Bool:
    """Whether `ci` and its dependencies match the reference of one supported Lean release."""
    for i in range(len(references)):
        if references[i].matches(k, ci):
            return True
    return False
