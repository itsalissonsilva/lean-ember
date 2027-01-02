#!/usr/bin/env python3
"""Check NDJSON framing and diagnostics through the checker CLI."""

import json
import re
import resource
import signal
import subprocess
import sys
import time
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "extra"))
from gen import META, META_438, Export  # noqa: E402


BUFFER_SIZE = 1 << 20  # The reader's initial window in src/main.mojo.
NAME = '{"in":1,"str":{"pre":0,"str":"cafÃ©"}}'.encode()
GOOD = (
    NAME,
    b'{"ie":0,"sort":0}',
    b'{"bvar":0,"ie":1}',
    b'{"forallE":{"type":0,"body":1},"ie":2}',
    b'{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}',
)
BAD = (
    NAME,
    b'{"ie":0,"sort":0}',
    b'{"il":1,"succ":0}',
    b'{"ie":1,"sort":1}',
    b'{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}',
)

# The same with a name too long for a worker process to pass its message back (64 KiB): the
# parent checks the declaration again to report it.
LONG = b"b" * 70000
FORWARD_LONG = tuple(r.replace(b'"str":"b"', b'"str":"' + LONG + b'"') for r in (
    NAME,
    b'{"in":2,"str":{"pre":0,"str":"b"}}',
    b'{"ie":0,"sort":0}',
    b'{"ie":1,"const":{"name":2,"us":[]}}',
    b'{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}',
    b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}',
))

# `cafÃ©` is defined as `b` before the axiom `b`, so `b` is unknown where `cafÃ©` is checked,
# though the checker reads the axiom first (docs/PARALLEL.md).
FORWARD = (
    NAME,
    b'{"in":2,"str":{"pre":0,"str":"b"}}',
    b'{"ie":0,"sort":0}',
    b'{"ie":1,"const":{"name":2,"us":[]}}',
    b'{"def":{"hints":"abbrev","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}',
    b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}',
)

# `d : Type := (fun x => x x) (fun x => x x)` fails to check, and the inductive after it,
# read while `d` waits to be checked, reduces `d` without end: the reader's step bound
# stops it and `d` is checked first, as when declarations were checked on reading.
OMEGA = (Path(__file__).parent / "data" / "omega-before-inductive.ndjson").read_bytes()

# The same `d`, then `e : d := fun x => x`, whose check unfolds `d` without end. A worker
# process (--jobs) may start `e` before `d` fails; it is stopped once `d`'s failure is final.
# CI's checked build delays recording a failure (-D FAILURE_DELAY_US), so `e` is started.
OMEGA_UNFOLD = (Path(__file__).parent / "data" / "omega-then-unfold.ndjson").read_bytes()



def endless(where):
    """`d : Prop := Prop` fails, and an unsafe inductive after it takes endless steps. The recursor of
    that last inductive is not the right one: nothing should get as far as comparing it."""
    e = Export(META if where == "nested" else META_438)
    names = {s: e.name(*s.split(".")) for s in "b u d A T x y P p Q I I.mk I.rec S S.mk S.rec".split()}
    prop, type_, v = e.sort(0), e.sort(e.lnum(1)), e.bvar
    flags = {"isUnsafe": True, "levelParams": []}

    def c(s):
        return e.const(names[s])

    def arrow(*types):
        *domains, body = types
        for dom in reversed(domains):
            body = e.pi(names["b"], dom, body)
        return body

    def fun(*types):
        *domains, body = types
        for dom in reversed(domains):
            body = e.lam(names["b"], dom, body)
        return body

    def define(s, value):
        e.rows.append({"def": {"all": [names[s]], "hints": "abbrev", "levelParams": [], "name": names[s],
                               "safety": "unsafe", "type": type_, "value": value}})

    def inductive(s, type_, field, rec=type_, rules=(), params=0, eta=True, is_rec=False, rec_levels=()):
        """`s`, with one constructor of type `field`."""
        ind, mk, counts = names[s], names[s + ".mk"], {"numIndices": 0, "numParams": params}
        new = {} if where == "nested" else {"hasEta": eta, "hasLargeElim": False, "hasProjections": eta,
                                            "isImpredicative": False}
        e.rows.append({"inductive": {
            "ctors": [{**flags, "cidx": 0, "induct": ind, "name": mk, "numFields": 1, "numParams": params,
                       "type": field}],
            "recs": [{**flags, **counts, "all": [ind], "k": False, "levelParams": list(rec_levels),
                      "name": names[s + ".rec"], "numMinors": 1, "numMotives": 1, "rules": list(rules), "type": rec}],
            "types": [{**flags, **counts, **new, "all": [ind], "ctors": [mk], "isK": False, "isRec": is_rec,
                       "isReflexive": False, "name": ind, "numNested": 0, "type": type_}]}})

    e.defn(names["d"], prop, prop)
    e.axiom(names["A"], type_)
    if where == "nested":  # S a | mk : S (S a) → S a, then I | mk : S I → I
        s, motive_sort = (lambda a: e.app(c("S"), a)), e.sort(e.lparam(names["u"]))
        motive = arrow(s(v(0)), motive_sort)
        minor = arrow(s(s(v(1))), e.app(v(1), e.app(c("S.mk"), v(2), v(0))))
        rule = {"ctor": names["S.mk"], "nfields": 1,
                "rhs": fun(type_, motive, minor, s(s(v(2))), e.app(v(1), v(0)))}
        inductive("S", arrow(type_, type_), arrow(type_, s(s(v(0))), s(v(1))),
                  arrow(type_, motive, minor, s(v(2)), e.app(v(2), v(0))), [rule], params=1, is_rec=True,
                  rec_levels=[names["u"]])
        inductive("I", type_, arrow(s(c("I")), c("I")))
        return e.data()
    if where == "structure":  # T := S, then S | mk : T → S
        define("T", c("S"))
        inductive("S", type_, arrow(c("T"), c("S")), arrow(
            arrow(c("S"), prop), arrow(c("T"), e.app(v(1), v(0)), e.app(v(2), e.app(c("S.mk"), v(1)))),
            c("S"), e.app(v(2), v(0))))
    else:
        define("T", arrow(c("A"), c("T")))
    # a field of type `Q p` compares `x` and `y : T`
    for s, of in (("x", c("T")), ("y", c("T")), ("P", arrow(c("T"), type_)), ("p", e.app(c("P"), c("x"))),
                  ("Q", arrow(e.app(c("P"), c("y")), type_))):
        e.rows.append({"axiom": {**flags, "name": names[s], "type": of}})
    field = {"field": c("T"), "type": c("A")}.get(where, e.app(c("Q"), c("p")))
    inductive("I", c("T") if where == "type" else type_, arrow(field, c("I")))
    return e.data()


# Hundreds of good definitions around a failure, so that with worker processes (CI's checked
# build starts them on 64 declarations) the failure is in a batch checked while the reader
# goes on: then a duplicate name, read while that batch runs; or `d` above, then an
# inductive, whose check may unfold it, read after batches have started.
FAIL_THEN_DUPLICATE = (Path(__file__).parent / "data" / "fail-then-duplicate.ndjson").read_bytes()
OMEGA_BATCHES = (Path(__file__).parent / "data" / "omega-then-inductive-batches.ndjson").read_bytes()


# After other records, it lets `usual_records` (loader.mojo) read them: a record within 128 bytes
# of the end is left to the general decoder.
PADDING = b'\n{"in":2,"str":{"pre":0,"str":"' + b"p" * 128 + b'"}}'

# A record of each decoder with a member that it does not use.
UNUSED = {"general": b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0,"unused":%b}}',
          "fast": b'{"in":2,"str":{"pre":0,"str":"x","unused":%b}}'}
VALUES = (b"true", b"false", b"null", b"0", b"-0", b"007", b"-1.50", b"0.5e3", b"1E-5", b"2e+10", b"[ ]", b"[1,null]")
MALFORMED = (b"", b"t", b"trux", b"truee", b"fxxxx", b"nul", b"x", b"-", b"+1", b"--1", b"1-2", b".5", b"1.", b"1.e3",
             b"1e", b"1e+", b"1.2.3", b"[1,]", b"[,1]")

# A record of each kind but declarations: its index, and the members of its body if it has any.
RECORDS = {
    "str": ("in", {"pre": 0, "str": "x"}), "num": ("in", {"pre": 0, "i": 0}),
    "succ": ("il", 0), "max": ("il", [0, 0]), "imax": ("il", [0, 0]), "param": ("il", 1),
    "bvar": ("ie", 0), "sort": ("ie", 0), "const": ("ie", {"name": 1, "us": []}), "app": ("ie", {"fn": 0, "arg": 0}),
    "lam": ("ie", {"type": 0, "body": 0}), "forallE": ("ie", {"type": 0, "body": 0}),
    "letE": ("ie", {"type": 0, "value": 0, "body": 0}), "proj": ("ie", {"typeName": 1, "idx": 0, "struct": 0}),
    "natVal": ("ie", "0"), "strVal": ("ie", ""), "mdata": ("ie", {"expr": 0}),
}
MISSING = {"str": (3, "expected string in export"), "i": (3, "expected integer in export"),
           "us": (3, "expected array in export")}  # else a bad reference
AXIOM = {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}
FALSE_THEOREM = ("thm", {"levelParams": [], "name": 1, "type": 0, "value": 0})


def obj(*members):
    """A JSON object, whose members may be repeated."""
    return "{%s}" % ",".join(f"{json.dumps(k)}:{v if isinstance(v, str) else json.dumps(v)}" for k, v in members)


def ambiguous_records():
    """Records that another reader could take for something else: (name, record, exit code, diagnostic)."""
    for kind, (index, body) in RECORDS.items():
        record = ((index, 5), (kind, body if not isinstance(body, str) else json.dumps(body)))
        yield f"{kind} and a theorem", obj(*record, FALSE_THEOREM), 1, "more than one body"
        yield f"{kind} after a theorem", obj(FALSE_THEOREM, *record), 1, "more than one body"
        yield f"{kind} twice", obj(*record, record[1]), 1, "more than one body"
        other = {"in": "il", "il": "in", "ie": "in"}[index]
        yield f"{kind} with another index", obj((other, 5), record[1]), 3, "expected integer in export"
        for member in body if isinstance(body, dict) else ():
            members = [(k, json.dumps(v)) for k, v in body.items()]
            twice = obj(*members, (member, json.dumps(body[member])))
            yield f"{kind} with two {member}", obj(record[0], (kind, twice)), 1, "repeated member"
            rest = obj(*((k if k != member else "unused", v) for k, v in members))
            yield f"{kind} without {member}", obj(record[0], (kind, rest)), *MISSING.get(member, (1, "REJECT: "))
    for kind in ("axiom", "def", "opaque", "quot", "inductive", "meta", "byteArrayVal"):
        yield f"{kind} and a theorem", obj((kind, {}), FALSE_THEOREM), 1, "more than one body"
    for member, value in AXIOM.items():
        yield f"axiom with two {member}", obj(("axiom", obj(*AXIOM.items(), (member, value)))), 1, "repeated member"
    for escaped in (r'{"ie":5,"sort":0,"\u0074hm":0}', r'{"axiom":{"name":1,"type":0,"typ\u0065":0}}'):
        yield f"escape in {escaped}", escaped, 2, "escape in the name of a member"
    for unused in ("", '"unused":0,'):
        record = r'{"ie":5,%s"mdata":{"data":{"\n":0,"\n":0},"expr":0}}' % unused
        yield f"escape in {record}", record, 0, "accepted"


# The members of a declaration that the checker reads, and what it says if one is missing.
INTEGER, STRING, ARRAY = (3, "expected integer"), (3, "expected string"), (3, "expected array")
FLAG = (1, "missing or invalid flag")
HEADER = {"name": INTEGER, "levelParams": ARRAY, "type": INTEGER}
FIELDS = {
    "axiom": {**HEADER, "isUnsafe": FLAG}, "thm": {**HEADER, "value": INTEGER},
    "def": {**HEADER, "value": INTEGER, "safety": STRING, "hints": STRING},
    "opaque": {**HEADER, "value": INTEGER, "isUnsafe": FLAG}, "quot": {**HEADER, "kind": STRING},
    "inductive": {"types": ARRAY, "ctors": ARRAY, "recs": ARRAY},
    "types": {**HEADER, "numParams": INTEGER, "numIndices": INTEGER, "numNested": INTEGER, "ctors": ARRAY,
              "isRec": FLAG, "isReflexive": FLAG, "isUnsafe": FLAG},
    "ctors": {**HEADER, "induct": INTEGER, "cidx": INTEGER, "numParams": INTEGER, "numFields": INTEGER},
    "recs": {**HEADER, "numParams": INTEGER, "numIndices": INTEGER, "numMotives": INTEGER, "numMinors": INTEGER,
             "k": FLAG, "rules": ARRAY},
    "rules": {"ctor": INTEGER, "nfields": INTEGER, "rhs": INTEGER},
}


def incomplete_declarations():
    """Declarations with a member missing: (name, export, exit code, diagnostic)."""
    small = [line.decode() for line in GOOD[:2]]
    quot = (Path(__file__).parents[1] / "extra" / "good" / "quot-kind.ndjson").read_text().splitlines()
    good = {"levelParams": [], "name": 1, "type": 0, "value": 0, "isUnsafe": False, "safety": "safe", "hints": "opaque"}
    for kind, fields in FIELDS.items():
        if kind in ("axiom", "thm", "def", "opaque"):
            before, record = small, json.dumps({kind: {field: good[field] for field in fields}})
        else:
            start = '{"quot"' if kind == "quot" else '{"inductive"'
            at = next(i for i, line in enumerate(quot) if line.startswith(start))
            before, record = quot[:at], quot[at]
        for field, (code, diagnostic) in fields.items():
            changed = json.loads(record)
            body = changed.get(kind)
            if body is None:
                parts = changed["inductive"]["recs"][0] if kind == "rules" else changed["inductive"]
                body = parts[kind][0]
            del body[field]
            yield f"{kind} without {field}", "\n".join((*before, json.dumps(changed))).encode(), code, diagnostic


def unlimited_stack():
    """Run the checker with the stack limit the Arena uses (`ulimit -s unlimited`, or the hard
    limit): a check that recurses without end then keeps running instead of overflowing."""
    resource.setrlimit(resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)


def metadata(size):
    prefix = b'{"meta":{"padding":"'
    suffix = b'"}}\n'
    return prefix + b"x" * (size - len(prefix) - len(suffix)) + suffix


def compare(run, files):
    """Both decoders must read the same from each file. Returns the exit code and the output of each."""
    def outcome(data):
        result = run(data)
        return result.returncode, re.sub(r" in \d+ ms.*ms\)", "", result.stdout)

    outcomes = []
    for data in files:
        # Before a space, no layout is the usual one
        general, fast = outcome(data.replace(b"\n", b" \n")), outcome(data + PADDING)
        if general != fast:
            raise AssertionError(f"decoders disagree: {general} and {fast} on {data}")
        outcomes.append(fast)
    return outcomes


def compare_names(run):
    """Compare the decoders on names with strings around the lengths that the reader takes at once,
    and with other bytes in place of one of a name, but its newline. The diagnostic has the name."""
    def export(record):
        return record + b"\n" + b"\n".join(BAD[1:]).replace(b'"name":1', b'"name":3')

    first = b'{"in":1,"str":{"pre":0,"str":"abcdefghi"}}\n{"in":2,"num":{"i":123456789,"pre":1}}\n'
    texts = ["x" * n for n in (0, 1, 7, 8, 9, 63, 64, 65)]
    files = [export(first + b'{"in":3,"str":{"pre":2,"str":"%s"}}' % text.encode()) for text in texts]
    for text, outcome in zip(texts, compare(run, files)):
        if f"rejected: abcdefghi.123456789.{text} (line 7)" not in outcome[1]:
            raise AssertionError(f"wrong name: {outcome}")
    data = export(first + b'{"in":3,"str":{"pre":2,"str":"x"}}')
    compare(run, [data[:i] + byte + data[i + 1:] for i in range(len(first)) if data[i] != 10
                  for byte in (b"\xbb", b":", b'"', b"\\", b"\x1f", b" ", b"\x7f", b"\xc3\xa9", b"5", b"11")])


def compare_decoders(run, usual):
    """Both decoders must read the same from a file whose expressions have ids of 1 to 11 digits,
    and from one with any byte of an application or a binder, but its newline, changed. `usual`
    has ids 0 to 4."""
    def shifted(by):
        return re.sub(rb'("(?:ie|fn|arg|body|type|value)":)(\d+)', lambda m: b"%s%d" % (m[1], int(m[2]) + by), usual)

    files = [shifted(10**digits - 2) for digits in range(1, 11)]
    for data, outcome in zip(files, compare(run, files)):
        if outcome[0] != 0:
            raise AssertionError(f"rejected: {data}")
    data = files[7]  # ids of 8 and 9 digits
    files = []
    for record in re.finditer(rb'.*"(?:app|lam|forallE)".*\n', data):
        for i in range(record.start(), record.end() - 1):
            for byte in (b"\xbb", b":") if data[i:i + 1].isdigit() else (b"\xbb",):
                files.append(data[:i] + byte + data[i + 1:])
    compare(run, files)


def main(checker, options):
    """Run every case with `options` (such as `--jobs 4`) before the case's own arguments."""
    checker = Path(checker).resolve()
    split_utf8 = metadata(BUFFER_SIZE - 1 - NAME.index(b"\xc3"))
    good = b"\n".join(GOOD)
    # Apply the identity on Prop to the proposition in GOOD. Changing the
    # argument order would attempt to use a proposition as a function.
    before = b"\n".join((*GOOD[:-1], b'{"ie":3,"lam":{"type":0,"body":1}}')) + b"\n"
    app = b'{"app":{"arg":2,"fn":3},"ie":4}'
    after = b"\n" + GOOD[-1].replace(b'"value":2', b'"value":4')
    # The layouts leanexport writes for binders, which the reader matches whole.
    pi = b'{"forallE":{"binderInfo":"default","body":1,"name":0,"type":0},"ie":2}'
    lam = b'{"ie":3,"lam":{"binderInfo":"instImplicit","body":1,"name":0,"type":0}}'
    binders = b"\n".join((*GOOD[:3], pi, lam, app)) + after
    # Pairs of names whose hashes in `NameTable` are equal: a function that compares less joins one
    names = [b'"num":{"i":%d,"pre":0}' % n for n in (44125, 96060, 1522936473933477521)]
    names += (b'"str":{"pre":0,"str":"%b"}' % text for text in (b"", b"FG9H3gY"))
    names.append(b'"num":{"i":0,"pre":0}')
    collisions = b'{"ie":0,"sort":0}\n' + b"".join(b'{"in":%d,%b}\n' % (i, name) for i, name in enumerate(names, 3))
    axioms = b"".join(b'{"axiom":{"isUnsafe":false,"levelParams":[],"name":%d,"type":0}}\n' % i for i in range(3, 9))
    cases = (
        ("equal hashes", collisions + axioms, 0, "accepted 6 declarations"),
        ("equal hashes, name twice", collisions + b'{"in":9,%b}\n' % names[1] + axioms.replace(b'"name":3', b'"name":9'),
         1, "already declared: 96060"),
        ("empty", b"", 0, "accepted 0 declarations"),
        ("blank and CRLF", b"\n" + b"\r\n".join(GOOD), 0, "accepted 1 declarations"),
        ("newline at boundary", metadata(BUFFER_SIZE) + good, 0, "accepted 1 declarations"),
        ("UTF-8 split", split_utf8 + good, 0, "accepted 1 declarations"),
        ("large record", metadata(3 * BUFFER_SIZE + 1) + good, 0, "accepted 1 declarations"),
        ("application", before + app + after, 0, "accepted 1 declarations"),
        ("application split", metadata(BUFFER_SIZE - len(before) - 16) + before + app + after,
         0, "accepted 1 declarations"),
        ("application with an index seen before the ones in between",
         b'{"ie":0,"sort":0}\n{"ie":2,"sort":0}\n' + b"".join(b'{"app":{"arg":0,"fn":0},"ie":%d}\n' % i for i in (1, 2))
         + PADDING[1:], 1, "duplicate expression index #2"),
        ("application reordered", before + b'{"ie":4,"app":{"fn":3,"arg":2}}' + after,
         0, "accepted 1 declarations"),
        ("application extra key", before + app[:-1] + b',"other":true}' + after,
         0, "accepted 1 declarations"),
        ("application duplicate", before + app + b"\n" + app, 1, "duplicate expression index #4"),
        ("application multiple indices", before + app[:-1] + b',"ie":5}', 1, "multiple indices"),
        ("application missing argument", before + app.replace(b'"arg":2', b'"arg":9'),
         1, "reference to undefined expression #9"),
        ("application missing function", before + app.replace(b'"fn":3', b'"fn":9') + PADDING,
         1, "reference to undefined expression #9"),
        ("application missing both", before + app.replace(b'"arg":2,"fn":3', b'"arg":9,"fn":8'),
         1, "reference to undefined expression #8"),
        ("application without an argument", before + b'{"ie":4,"app":{"fn":0}}', 1,
         "reference to undefined expression #-1"),
        ("application overflow", before + app.replace(b'"fn":3', b'"fn":18446744073709551616'),
         1, "export integer exceeds the unsigned 64-bit range"),
        ("binders", binders, 0, "accepted 1 declarations"),
        ("binders split", metadata(BUFFER_SIZE - binders.index(pi) - 40) + binders, 0, "accepted 1 declarations"),
        # After the last record, the buffer still holds newlines from the read before
        ("binder at the end", b"\n" * BUFFER_SIZE + b"\n".join((*GOOD[1:3], pi)), 0, "accepted 0 declarations"),
        ("binder with unused fields of other kinds", binders.replace(b'"name":0,"type"', b'"name":-1,"type"')
         .replace(b'"default"', b'"defaults"').replace(b'"instImplicit"', b"null"), 0, "accepted 1 declarations"),
        ("binder with swapped operands", binders.replace(b'"body":1,"name":0,"type":0},"ie"',
         b'"body":0,"name":0,"type":1},"ie"'), 1, "loose bound variable"),
        ("binder missing body", binders.replace(b'"body":1', b'"body":9'), 1, "reference to undefined expression #9"),
        ("binder missing both", binders.replace(b'"body":1,"name":0,"type":0},"ie"',
         b'"body":9,"name":0,"type":8},"ie"'), 1, "reference to undefined expression #8"),
        ("binder duplicate", binders.replace(b'"ie":3,"lam"', b'"ie":2,"lam"'), 1, "duplicate expression index #2"),
        ("binder overflow", binders.replace(b'"type":0},"ie"', b'"type":18446744073709551616},"ie"'),
         1, "export integer exceeds the unsigned 64-bit range"),
        ("largest unsigned index", binders.replace(b'"type":0},"ie"', b'"type":18446744073709551615},"ie"'),
         1, "export integer exceeds the signed 64-bit range"),
        ("largest signed index", binders.replace(b'"type":0},"ie"', b'"type":9223372036854775807},"ie"'),
         1, "reference to undefined expression #9223372036854775807"),
        ("leading zeros", binders.replace(b'"type":0},"ie"', b'"type":' + b"0" * 30 + b'},"ie"'),
         0, "accepted 1 declarations"),
        ("rejection line", split_utf8 + b"\n".join(BAD[:-1]) + b"\n\n" + BAD[-1],
         1, "rejected: cafÃ© (line 7): REJECT: declaration type mismatch"),
        ("truncated levels", metadata(BUFFER_SIZE) + b'{"ie":0,"const":{"name":0,"us":[',
         3, "(line 2): expected integer in export"),
        ("truncated skipped value", metadata(BUFFER_SIZE) + b'{"in":1,"str":{"pre":0,"nested":[',
         3, "(line 2): expected JSON value"),
        ("truncated Unicode escape", metadata(BUFFER_SIZE) + rb'{"in":1,"str":{"pre":0,"str":"\u12"}}',
         3, "(line 2): incomplete Unicode escape in JSON string"),
        ("duplicate name", NAME + b"\n" + NAME, 1, "duplicate name index #1"),
        ("duplicate level", b'{"il":1,"succ":0}\n{"il":1,"succ":0}', 1, "duplicate level index #1"),
        ("duplicate expression", b'{"ie":0,"sort":0}\n{"extra":true,"ie":0,"sort":0}',
         1, "duplicate expression index #0"),
        ("ambiguous index", b'{"ie":0,"ie":1,"sort":0}', 1, "multiple indices in one export record"),
        ("name twice", (NAME + b"\n" + NAME).replace("Ã©".encode(), b"e"), 1, "duplicate name index #1"),
        ("name without its parent", b'{"in":1,"str":{"pre":9,"str":"x"}}', 1, "reference to undefined name #9"),
        ("reserved name zero", b'{"in":0,"str":{"pre":0,"str":"x"}}', 1, "duplicate name index #0"),
        ("negative index", b'{"ie":-1,"sort":0}', 1, "expected a nonnegative integer"),
        ("index overflow", b'{"ie":18446744073709551616,"sort":0}',
         1, "export integer exceeds the unsigned 64-bit range"),
        ("reference overflow", b'{"extra":true,"ie":0,"sort":18446744073709551616}',
         1, "export integer exceeds the unsigned 64-bit range"),
        ("bound variable limit", b'{"ie":0,"bvar":4294967295}', 1, "bound variable index exceeds"),
        ("slow bound variable limit", b'{"extra":true,"ie":0,"bvar":4294967296}',
         1, "bound variable index exceeds"),
        ("sparse table", good.replace(b'"in":1', b'"in":10000000000')
         .replace(b'"name":1', b'"name":10000000000'), 0, "accepted 1 declarations"),
        ("uint64 numeric name", b'{"in":1,"num":{"pre":0,"i":18446744073709551615}}\n' + b"\n".join(GOOD[1:]),
         0, "accepted 1 declarations"),
        ("decline location", b'{"meta":{"format":{"version":"2.0.0"}}}', 2, "(line 1): DECLINE:"),
        ("record after a declaration", good + b'\n{"ie":0,"sort":0}',
         1, "(line 6): REJECT: duplicate expression index #0"),
        ("failure before a record error", b"\n".join(BAD) + b'\n{"ie":0,"sort":0}',
         1, "rejected: cafÃ© (line 5): REJECT: declaration type mismatch"),
        ("forward reference", b"\n".join(FORWARD), 1, "rejected: cafÃ© (line 5): REJECT: unknown constant"),
        ("long diagnostic", b"\n".join(FORWARD_LONG), 1,
         "rejected: cafÃ© (line 5): REJECT: unknown constant '" + LONG.decode() + "'\n"),
        ("non-terminating body before an inductive", OMEGA, 1, "rejected: d (line 15): REJECT: function expected"),
        ("non-terminating check after a failure", OMEGA_UNFOLD, 1, "rejected: d (line 12): REJECT: function expected"),
        *((f"endless {where} after a failure", endless(where), 1, "rejected: d (line 21): REJECT: declaration type")
          for where in ("field", "type", "comparison", "structure", "nested")),
        ("failure in a batch, then a read error", FAIL_THEN_DUPLICATE, 1,
         "rejected: bad (line 220): REJECT: declaration type mismatch: value has type Sort 1 but is declared as Sort 0"),
        ("non-terminating body, then an inductive after batches", OMEGA_BATCHES, 1,
         "rejected: d (line 220): REJECT: function expected"),
        ("backward reference", b"\n".join(FORWARD[:4] + FORWARD[5:] + FORWARD[4:5]), 0, "accepted 2 declarations"),
        ("malformed flag", b"\n".join((*GOOD[:2], (UNUSED["general"] % b"0").replace(b"false", b"fxxxx"))),
         3, "malformed JSON"),
        *((f"unused {value}, {decoder}", b"\n".join((*GOOD[:2], record % value)), 0, "accepted")
          for value in VALUES for decoder, record in UNUSED.items()),
        *((f"malformed {value}, {decoder}", b"\n".join((*GOOD[:2], record % value)), 3, "(line 3): malformed JSON")
          for value in MALFORMED for decoder, record in UNUSED.items()),
        ("two records in a line", b"\n".join(BAD[:3]) + b"\n" + BAD[3] + BAD[4], 3, "(line 4): trailing characters"),
        ("bytes after a declaration", good + b"x", 3, "(line 5): trailing characters"),
        ("one level operand", b'{"il":1,"max":[0]}', 1, "expected two operands"),
        ("three level operands", b'{"il":1,"imax":[0,0,0]}', 1, "expected two operands"),
        ("level operands without an end", b'{"il":1,"max":[0,0,}', 3, "malformed JSON"),
        ("level operands with two ends", b'{"il":1,"max":[0]0]}', 3, "malformed JSON"),
        *((name, b"\n".join((*GOOD[:2], record.encode())), code, diagnostic)
          for name, record, code, diagnostic in ambiguous_records()),
        ("record without a body", good + b'\n{"other":0}', 2, "unknown declaration record"),
        ("expression without an index", good + b'\n{"sort":0}', 2, "unknown declaration record"),
        ("theorem with an index", good + b'\n{"ie":3,"thm":{"levelParams":[],"name":1,"type":0,"value":0}}',
         2, "unknown expression record"),
        ("unknown safety", b"\n".join(GOOD).replace(b'"safe"', b'"other"'), 3, "unknown safety in export: other"),
        ("unknown hints", b"\n".join(GOOD).replace(b'"abbrev"', b'"other"'), 3, "unknown hints in export: other"),
        ("escaped hints", b"\n".join(GOOD).replace(b'"abbrev"', rb'"\u0061bbrev"'), 0, "accepted 1 declarations"),
        ("null levels", b"\n".join(GOOD).replace(b"[]", b"null"), *ARRAY),
        ("null flag", b"\n".join((*GOOD[:2], b'{"axiom":{"isUnsafe":null,"levelParams":[],"name":1,"type":0}}')),
         *FLAG),
    )
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.ndjson"

        def run(data):
            path.write_bytes(data)
            return subprocess.run(
                [checker, *options, path], capture_output=True, text=True, encoding="utf-8", timeout=30,
                preexec_fn=unlimited_stack,
            )

        padded = [(name + ", padded", data + PADDING, code, diagnostic) for name, data, code, diagnostic in cases
                  if b'"app"' in data or b'"binderInfo"' in data or name.startswith(("equal hashes", "name ", "reserved"))]
        cases = (*cases, *padded, *incomplete_declarations())
        for name, data, code, diagnostic in cases:
            start = time.monotonic()
            result = run(data)
            if result.returncode != code or diagnostic not in result.stdout:
                raise AssertionError(f"{name}: exit {result.returncode}\n{result.stdout}{result.stderr}")
            # Without the early stop, the worker checking `e` runs until it runs out of memory.
            if data is OMEGA_UNFOLD and time.monotonic() - start > 3:
                raise AssertionError(f"{name}: took {time.monotonic() - start:.1f} s")
        if not options:
            compare_decoders(run, binders.replace(b'"default"', b'"strictImplicit"'))
            compare_names(run)
        # A checker started with SIGCHLD ignored (which `exec` keeps) must still wait for its
        # worker processes, instead of having them reaped out of its sight.
        path.write_bytes(FAIL_THEN_DUPLICATE)
        result = subprocess.run(
            [checker, *options, path], capture_output=True, text=True, encoding="utf-8", timeout=30,
            preexec_fn=lambda: (unlimited_stack(), signal.signal(signal.SIGCHLD, signal.SIG_IGN)),
        )
        if result.returncode != 1 or "rejected: bad (line 220)" not in result.stdout:
            raise AssertionError(f"SIGCHLD ignored: exit {result.returncode}\n{result.stdout}{result.stderr}")
        path.write_bytes(good)
        cli_cases = (
            (["--help"], 0, "usage: mojolean"),
            ([], 3, "expected an input NDJSON file"),
            (["--unknown"], 3, "unknown option --unknown"),
            ([path, path], 3, "expected one input file"),
            ([Path(tmp) / "missing.ndjson"], 3, "missing.ndjson"),
            (["--stats", path], 0, "accepted 1 declarations"),
            (["--", "-example.ndjson"], 0, "accepted 1 declarations"),
            (["--jobs", "3", path], 0, "accepted 1 declarations")
            if sys.platform == "linux" else (["--jobs", "3", path], 3, "--jobs above 1 needs Linux"),
            (["--jobs", "0", path], 3, "--jobs expects a number from 1 to 256, got 0"),
            (["--jobs", "257", path], 3, "--jobs expects a number from 1 to 256, got 257"),
            (["--jobs", "x", path], 3, "--jobs expects a number from 1 to 256, got x"),
            (["--jobs"], 3, "--jobs expects a number"),
        )
        (Path(tmp) / "-example.ndjson").write_bytes(good)
        for args, code, diagnostic in cli_cases:
            result = subprocess.run(
                [checker, *options, *args], cwd=tmp, capture_output=True, text=True, encoding="utf-8", timeout=30,
            )
            output = result.stdout + result.stderr
            if result.returncode != code or diagnostic not in output:
                raise AssertionError(f"{args}: exit {result.returncode}\n{output}")
    print(f"Streaming input{' with ' + ' '.join(options) if options else ''}: {len(cases)} cases passed")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
