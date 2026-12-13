"""Check the `Bool`, `Char.ofNat` and `String.ofList` primitives, as Lean4Lean does
(`Primitive.lean`: `checkInductive`, `checkCharOfNat`, `checkStringOfList`).

The kernel relies on their shapes: native `Nat.beq`/`Nat.ble` reduce to `Bool.true`/`Bool.false`,
and a string literal is typed `String` and expands to `String.ofList [Char.ofNat c, ...]`. The
names are reserved: an export may declare them only in the checked form, so a literal is never a
term of a type it does not denote (for example an empty `Prop` named `String`)."""

from std.collections import List
from mojolean.env import ConstInfo
from mojolean.inductive import IndSpec
from mojolean.kernel import Kernel
from mojolean.tc import reject, infer, ensure_sort, is_def_eq


def is_bool_name(k: Kernel, name: UInt32) -> Bool:
    return name == k.n_Bool or name == k.n_Bool_false or name == k.n_Bool_true


def is_string_primitive(k: Kernel, name: UInt32) -> Bool:
    return name == k.n_Char_ofNat or name == k.n_String_ofList


def check_reserved_name(k: Kernel, name: UInt32, definition: Bool) raises:
    """A declaration that is not an inductive block may not take a `Bool` name, and only a
    definition may take a string primitive's name."""
    if is_bool_name(k, name) or (not definition and is_string_primitive(k, name)):
        reject("invalid declaration for primitive " + k.name_str(name))


def check_bool_inductives(
    mut k: Kernel, types: List[IndSpec], lparams: List[UInt32], is_unsafe: Bool
) raises:
    for i in range(len(types)):
        var name = types[i].name
        if name == k.n_Bool:
            var bool_e = k.mk_const(k.n_Bool, List[UInt32]())
            if (
                is_unsafe or len(types) != 1 or len(lparams) != 0
                or types[i].num_params != 0 or types[i].type != k.mk_sort(k.levels.succ(0))
                or len(types[i].ctor_names) != 2
                or types[i].ctor_names[0] != k.n_Bool_false or types[i].ctor_types[0] != bool_e
                or types[i].ctor_names[1] != k.n_Bool_true or types[i].ctor_types[1] != bool_e
            ):
                reject("invalid primitive inductive Bool")
        else:
            if is_bool_name(k, name) or is_string_primitive(k, name):
                reject("invalid declaration for primitive " + k.name_str(name))
            for ctor in types[i].ctor_names:
                if is_bool_name(k, ctor) or is_string_primitive(k, ctor):
                    reject("invalid constructor for primitive " + k.name_str(ctor))


def check_string_primitive(mut k: Kernel, ci: ConstInfo) raises:
    """`Char.ofNat : Nat → Char` and `String.ofList : List Char → String`, with `Char`,
    `List Char`, `List.nil.{0} Char` and `List.cons.{0} Char` well typed. Runs on a safe
    definition (the loader rejects others) after its type and value were checked, in the same
    context. Lean4Lean also requires `Nat` for `Char.ofNat`: here the type `Nat → Char` was
    checked, and `Nat` can only be declared as the validated inductive."""
    if len(ci.lparams) != 0:
        reject("primitive with universe parameters: " + k.name_str(ci.name))
    var none = List[UInt32]()
    var char_e = k.mk_const(k.n_Char, none)
    if ci.name == k.n_Char_ofNat:
        _ = ensure_sort(k, infer(k, char_e, False), char_e)
        if ci.type != k.exprs.pi(k.e_nat, char_e):
            reject("Char.ofNat must have type Nat → Char")
        return
    var lz = List[UInt32]()
    lz.append(0)
    var list_char = k.exprs.app(k.mk_const(k.n_List, lz), char_e)
    _ = ensure_sort(k, infer(k, list_char, False), list_char)
    _ = ensure_sort(k, infer(k, char_e, False), char_e)
    var nil = k.exprs.app(k.mk_const(k.n_List_nil, lz), char_e)
    if not is_def_eq(k, infer(k, nil, False), list_char):
        reject("List.nil.{0} Char must have type List Char")
    var cons = k.exprs.app(k.mk_const(k.n_List_cons, lz), char_e)
    var cons_type = k.exprs.pi(char_e, k.exprs.pi(list_char, list_char))
    if not is_def_eq(k, infer(k, cons, False), cons_type):
        reject("List.cons.{0} Char must have type Char → List Char → List Char")
    if ci.type != k.exprs.pi(list_char, k.mk_const(k.n_String, none)):
        reject("String.ofList must have type List Char → String")
