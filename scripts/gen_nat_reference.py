#!/usr/bin/env python3
"""Emit structural Nat primitive references from trusted Lean Init exports, one per Lean release."""

import argparse
import json
from pathlib import Path


OPERATIONS = {
    f"Nat.{op}" for op in (
        "add", "sub", "mul", "div", "mod", "gcd", "beq", "ble", "pow",
        "land", "lor", "xor", "shiftLeft", "shiftRight",
    )
}


class Reference:
    def __init__(self, path):
        self.records = {"in": {}, "il": {}, "ie": {}}
        self.indices = {"in": {0: 0}, "il": {0: 0}, "ie": {}}
        self.next_index = {"in": 1, "il": 1, "ie": 0}
        self.names = {0: ""}
        self.declarations = {}
        self.dependencies = {}
        self.rows = []
        self.release = None
        roots = {}
        with path.open(encoding="utf-8") as source:
            for line in source:
                row = json.loads(line)
                if "meta" in row:
                    self.release = row["meta"]["lean"]
                elif "in" in row:
                    node = row.get("str", row.get("num"))
                    parent = self.names[node["pre"]]
                    part = str(node.get("str", node.get("i")))
                    self.names[row["in"]] = f"{parent}.{part}" if parent else part
                    self.records["in"][row["in"]] = row
                elif "il" in row or "ie" in row:
                    key = "il" if "il" in row else "ie"
                    self.records[key][row[key]] = row
                elif "inductive" in row:
                    block = row["inductive"]
                    group = [d["name"] for category in ("types", "ctors", "recs") for d in block[category]]
                    for category, kind in (("types", "ind"), ("ctors", "ctor"), ("recs", "rec")):
                        for decl in block[category]:
                            self.declarations[decl["name"]] = (kind, decl, group)
                else:
                    kind, decl = next(iter(row.items()))
                    name = decl["name"]
                    self.declarations[name] = (kind, decl, [])
                    if kind == "def" and self.names[name] in OPERATIONS:
                        roots[self.names[name]] = name
                        if roots.keys() == OPERATIONS:
                            break
        if roots.keys() != OPERATIONS or self.release is None:
            raise ValueError(f"Missing Lean metadata or Nat operations {OPERATIONS - roots.keys()}")
        self.roots = [roots[op] for op in sorted(roots)]

    def record(self, key, index):
        indices = self.indices[key]
        if index in indices:
            return indices[index]
        row = self.records[key][index]
        tag, value = next((tag, value) for tag, value in row.items() if tag != key)
        if key == "in":
            value = {**value, "pre": self.record("in", value["pre"])}
        elif key == "il":
            if tag == "param":
                value = self.record("in", value)
            elif tag == "succ":
                value = self.record("il", value)
            else:
                value = [self.record("il", level) for level in value]
        else:
            deps = set()
            if tag == "sort":
                value = self.record("il", value)
            elif tag == "const":
                deps.add(value["name"])
                value = {"name": self.record("in", value["name"]), "us": [self.record("il", u) for u in value["us"]]}
            elif tag == "mdata":
                child = value["expr"]
                indices[index] = self.record("ie", child)
                self.dependencies[index] = self.dependencies[child]
                return indices[index]
            elif tag in ("app", "lam", "forallE", "letE", "proj"):
                fields = {"app": ("fn", "arg"), "lam": ("type", "body"), "forallE": ("type", "body"),
                          "letE": ("type", "value", "body"), "proj": ("struct",)}[tag]
                original = value
                value = {field: self.record("ie", original[field]) for field in fields}
                for field in fields:
                    deps.update(self.dependencies[original[field]])
                if tag == "proj":
                    deps.add(original["typeName"])
                    value.update(typeName=self.record("in", original["typeName"]), idx=original["idx"])
            elif tag not in ("bvar", "natVal"):
                raise ValueError(f"Unknown expression {tag}")
            self.dependencies[index] = deps
        new_index = self.next_index[key]
        self.next_index[key] += 1
        indices[index] = new_index
        self.rows.append({key: new_index, tag: value})
        return new_index

    def emit(self):
        references = {}

        def collect(name, seen):
            if name in seen:
                return
            seen.add(name)
            kind, decl, group = self.declarations[name]
            if name not in references:
                ref = {"name": self.record("in", name), "kind": kind}
                ref["type"] = self.record("ie", decl["type"])
                ref["levelParams"] = [self.record("in", n) for n in decl["levelParams"]]
                ref["unsafe"] = decl.get("isUnsafe", False) or decl.get("safety", "safe") != "safe"
                if kind == "def":
                    ref["value"] = self.record("ie", decl["value"])
                elif kind == "ind":
                    for key in ("ctors", "all"):
                        ref[key] = [self.record("in", n) for n in decl[key]]
                    ref["numParams"] = decl["numParams"]
                    for key in ("isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"):
                        if key in decl:
                            ref[key] = decl[key]
                elif kind in ("ctor", "rec"):
                    owner = decl["induct"] if kind == "ctor" else decl["all"][0]
                    ref["induct"] = self.record("in", owner)
                elif kind not in ("thm", "axiom", "opaque"):
                    raise ValueError(f"Unsupported reference declaration kind {kind}")
                references[name] = ref
            # Proof bodies are interchangeable by proof irrelevance. Recursor reduction
            # rules are derived by the kernel from the already matched inductive block.
            edges = set(group) | self.dependencies[decl["type"]]
            if kind == "def":
                edges.update(self.dependencies[decl["value"]])
            for dep in sorted(edges):
                collect(dep, seen)

        for root in self.roots:
            closure = set()
            collect(root, closure)
            references[root]["requires"] = [references[dep]["name"] for dep in sorted(closure - {root})]
        self.rows.extend({"reference": ref} for ref in references.values())
        return "\n".join(json.dumps(row, ensure_ascii=False, separators=(",", ":")) for row in self.rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path, nargs="+")
    args = parser.parse_args()
    references = [Reference(path) for path in args.exports]
    print("# Generated by scripts/gen_nat_reference.py, one reference per Lean release:")
    for reference in references:
        print(f'# Lean {reference.release["version"]}, commit {reference.release["githash"]}')
    print("def nat_references() -> List[String]:")
    print("    var references = List[String]()")
    for reference in references:
        data = reference.emit().replace("\\", "\\\\")
        assert '"""' not in data, "the reference must fit in a triple-quoted Mojo string"
        print(f'    references.append(String("""{data}\n"""))')
    print("    return references^")


if __name__ == "__main__":
    main()
