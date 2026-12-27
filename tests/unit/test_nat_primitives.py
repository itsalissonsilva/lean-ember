#!/usr/bin/env python3
"""Exercise native Nat validation through the NDJSON checker interface."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(command, directory, label, rows, code=0, diagnostic="accepted"):
    path = directory / f"{label}.ndjson"
    with path.open("w", encoding="utf-8") as out:
        for row in rows:
            out.write(json.dumps(row, ensure_ascii=False) + "\n")
    result = subprocess.run([*command, path], capture_output=True, text=True, timeout=30)
    if result.returncode != code or diagnostic not in result.stdout:
        raise AssertionError(f"{label}: exit {result.returncode}\n{result.stdout}{result.stderr}")


def main(command, prelude):
    rows = []
    names = {0: ()}
    native = {}
    next_expr = 0
    next_name = 1
    with prelude.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if "in" in row:
                node = row.get("str", row.get("num"))
                names[row["in"]] = (*names[node["pre"]], node.get("str", node.get("i")))
            if "ie" in row:
                next_expr = max(next_expr, row["ie"] + 1)
            if "in" in row:
                next_name = max(next_name, row["in"] + 1)
            if "il" in row and row.get("succ") == 0:
                level_one = row["il"]
            if "inductive" in row:
                for decl in row["inductive"]["types"]:
                    if names[decl["name"]] == ("Nat",):
                        nat, nat_decl = decl["name"], len(rows)
                    if names[decl["name"]] == ("Eq",):
                        eq, eq_refl = decl["name"], decl["ctors"][0]
            if "def" in row:
                name = names[row["def"]["name"]]
                if name in (("Nat", "add"), ("Nat", "pred"), ("Nat", "sub"), ("Nat", "pow")):
                    native[name[-1]] = len(rows)
            rows.append(row)
            if "sub" in native and "pow" in native:
                break

    # Nat's constant expression can appear before the declaration that introduces it.
    nat_type = next(row["ie"] for row in rows[:nat_decl] if row.get("const") == {"name": nat, "us": []})
    add_index, pred_index = native["add"], native["pred"]
    add, pred = rows[add_index]["def"], rows[pred_index]["def"]
    nat_export = rows[nat_decl]["inductive"]
    nat_axiom = {"axiom": {key: nat_export["types"][0][key] for key in ("name", "type", "levelParams", "isUnsafe")}}
    add_axiom = {"axiom": {**{key: add[key] for key in ("name", "type", "levelParams")}, "isUnsafe": False}}
    variable = {"ie": next_expr, "bvar": 0}
    identity = {"ie": next_expr + 1, "lam": {"type": nat_type, "body": next_expr}}
    constant = {"ie": next_expr + 2, "lam": {"type": nat_type, "body": next_expr + 1}}

    def rfl_theorem(op, a, b, value):
        """Prove `op a b = value` by reflexivity. With None, compare the application to itself."""
        e = next_expr + 3
        out = [{"in": next_name, "str": {"pre": 0, "str": "natTest"}}]
        def node(kind, body):
            nonlocal e
            out.append({"ie": e, kind: body})
            e += 1
            return e - 1
        lhs = node("app", {"fn": node("app", {"fn": node("const", {"name": op, "us": []}),
                                              "arg": node("natVal", str(a))}),
                           "arg": node("natVal", str(b))})
        rhs = lhs if value is None else node("natVal", str(value))
        eq_c = node("const", {"name": eq, "us": [level_one]})
        ty = node("app", {"fn": node("app", {"fn": node("app", {"fn": eq_c, "arg": nat_type}), "arg": lhs}), "arg": rhs})
        refl = node("app", {"fn": node("app", {"fn": node("const", {"name": eq_refl, "us": [level_one]}), "arg": nat_type}),
                            "arg": rhs})
        out.append({"thm": {"name": next_name, "levelParams": [], "type": ty, "value": refl, "all": [next_name]}})
        return out

    add_name, sub_name = add["name"], rows[native["sub"]]["def"]["name"]
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        run(command, directory, "standard-prelude", [*rows, *rfl_theorem(add_name, 1, 2, 3)])
        # Only native reduction gets this far: unfolding would run out of fuel and decline.
        run(command, directory, "standard-prelude-native", [*rows, *rfl_theorem(add_name, 2**80, 2**80, 2**81)])
        # Lean checks the exponent only when reducing the power. Base 1 keeps the boundary case small.
        power = rows[native["pow"]]["def"]["name"]
        run(command, directory, "pow-max", [*rows, *rfl_theorem(power, 1, 2**32 - 1, 1)])
        run(command, directory, "pow-overflow", [*rows, *rfl_theorem(power, 1, 2**32, 1)],
            1, "Nat.pow exponent does not fit in 32 bits")
        run(command, directory, "pow-huge", [*rows, *rfl_theorem(power, 2, 2**64, 0)],
            1, "Nat.pow exponent does not fit in 32 bits")
        run(command, directory, "pow-unreduced", [*rows, *rfl_theorem(power, 2, 2**64, None)])
        run(command, directory, "nat-axiom", [*rows[:nat_decl], nat_axiom], 1, "invalid declaration for Nat primitive Nat")
        altered_nat = {**nat_export, "types": [{**nat_export["types"][0], "ctors": nat_export["types"][0]["ctors"][::-1]}]}
        run(command, directory, "nat-constructors", [*rows[:nat_decl], {"inductive": altered_nat}], 1, "invalid primitive inductive Nat")
        run(command, directory, "nat-add-axiom", [*rows[:add_index], add_axiom], 1, "invalid declaration for Nat primitive Nat.add")
        # A primitive that differs from the reference is checked and unfolded, never reduced
        # natively: with `Nat.add x y := y`, `Nat.add 1 2` is 2, not 3.
        modified_add = {"def": {**add, "value": next_expr + 2}}
        altered = [*rows[:add_index], variable, identity, constant, modified_add]
        run(command, directory, "nat-add-body", [*altered, *rfl_theorem(add_name, 1, 2, 2)])
        run(command, directory, "nat-add-body-native", [*altered, *rfl_theorem(add_name, 1, 2, 3)], 1, "rejected: natTest")
        # The same holds when only a dependency differs: with `Nat.pred x := x`, `Nat.sub 3 1` is 3.
        modified_pred = {"def": {**pred, "value": next_expr + 1}}
        altered = [*rows[:pred_index], variable, identity, modified_pred, *rows[pred_index + 1:]]
        run(command, directory, "nat-sub-helper", [*altered, *rfl_theorem(sub_name, 3, 1, 3)])
        run(command, directory, "nat-sub-helper-native", [*altered, *rfl_theorem(sub_name, 3, 1, 2)], 1, "rejected: natTest")
    print("Nat primitive validation: 13 cases passed")


if __name__ == "__main__":
    main([sys.argv[1], *sys.argv[3:]], Path(sys.argv[2]))
