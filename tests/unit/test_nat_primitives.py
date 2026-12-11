#!/usr/bin/env python3
"""Exercise native Nat validation through the NDJSON checker interface."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(checker, directory, label, rows, code=0, diagnostic="accepted"):
    path = directory / f"{label}.ndjson"
    with path.open("w", encoding="utf-8") as out:
        for row in rows:
            out.write(json.dumps(row, ensure_ascii=False) + "\n")
    result = subprocess.run([checker, path], capture_output=True, text=True, timeout=30)
    if result.returncode != code or diagnostic not in result.stdout:
        raise AssertionError(f"{label}: exit {result.returncode}\n{result.stdout}{result.stderr}")


def main(checker, prelude):
    rows = []
    names = {0: ()}
    native = {}
    next_expr = 0
    with prelude.open(encoding="utf-8") as source:
        for line in source:
            row = json.loads(line)
            if "in" in row:
                node = row.get("str", row.get("num"))
                names[row["in"]] = (*names[node["pre"]], node.get("str", node.get("i")))
            if "ie" in row:
                next_expr = max(next_expr, row["ie"] + 1)
            if "inductive" in row:
                for decl in row["inductive"]["types"]:
                    if names[decl["name"]] == ("Nat",):
                        nat, nat_decl = decl["name"], len(rows)
            if "def" in row:
                name = names[row["def"]["name"]]
                if name in (("Nat", "add"), ("Nat", "pred"), ("Nat", "sub")):
                    native[name[-1]] = len(rows)
            rows.append(row)
            if "sub" in native:
                break

    # Nat's constant expression can appear before the declaration that introduces it.
    nat_type = next(row["ie"] for row in rows[:nat_decl] if row.get("const") == {"name": nat, "us": []})
    add_index, pred_index = native["add"], native["pred"]
    add, pred = rows[add_index]["def"], rows[pred_index]["def"]
    nat_export = rows[nat_decl]["inductive"]
    nat_axiom = {"axiom": {key: nat_export["types"][0][key] for key in ("name", "type", "levelParams", "isUnsafe")}}
    add_axiom = {"axiom": {key: add[key] for key in ("name", "type", "levelParams")}}
    variable = {"ie": next_expr, "bvar": 0}
    identity = {"ie": next_expr + 1, "lam": {"type": nat_type, "body": next_expr}}
    constant = {"ie": next_expr + 2, "lam": {"type": nat_type, "body": next_expr + 1}}

    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        run(checker, directory, "standard-prelude", rows)
        run(checker, directory, "nat-axiom", [*rows[:nat_decl], nat_axiom], 1, "invalid declaration for Nat primitive Nat")
        altered_nat = {**nat_export, "types": [{**nat_export["types"][0], "ctors": nat_export["types"][0]["ctors"][::-1]}]}
        run(checker, directory, "nat-constructors", [*rows[:nat_decl], {"inductive": altered_nat}], 1, "invalid primitive inductive Nat")
        run(checker, directory, "nat-add-axiom", [*rows[:add_index], add_axiom], 1, "invalid declaration for Nat primitive Nat.add")
        modified_add = {"def": {**add, "value": next_expr + 2}}
        run(checker, directory, "nat-add-body", [*rows[:add_index], variable, identity, constant, modified_add],
            1, "invalid definition for Nat primitive Nat.add")
        modified_pred = {"def": {**pred, "value": next_expr + 1}}
        run(checker, directory, "nat-sub-helper", [*rows[:pred_index], variable, identity, modified_pred, *rows[pred_index + 1:]],
            1, "invalid dependency Nat.pred for Nat primitive Nat.sub")
    print("Nat primitive validation: 6 cases passed")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]))
