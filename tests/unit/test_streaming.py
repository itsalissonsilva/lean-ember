#!/usr/bin/env python3
"""Check NDJSON framing and diagnostics through the checker CLI."""

import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


BUFFER_SIZE = 1 << 20  # The reader's initial window in src/main.mojo.
NAME = '{"in":1,"str":{"pre":0,"str":"café"}}'.encode()
GOOD = (
    NAME,
    b'{"ie":0,"sort":0}',
    b'{"bvar":0,"ie":1}',
    b'{"forallE":{"type":0,"body":1},"ie":2}',
    b'{"def":{"levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}',
)
BAD = (
    NAME,
    b'{"ie":0,"sort":0}',
    b'{"il":1,"succ":0}',
    b'{"ie":1,"sort":1}',
    b'{"def":{"levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}',
)


def metadata(size):
    prefix = b'{"meta":{"padding":"'
    suffix = b'"}}\n'
    return prefix + b"x" * (size - len(prefix) - len(suffix)) + suffix


def main(checker):
    split_utf8 = metadata(BUFFER_SIZE - 1 - NAME.index(b"\xc3"))
    good = b"\n".join(GOOD)
    cases = (
        ("empty", b"", 0, "accepted 0 declarations"),
        ("blank and CRLF", b"\n" + b"\r\n".join(GOOD), 0, "accepted 1 declarations"),
        ("newline at boundary", metadata(BUFFER_SIZE) + good, 0, "accepted 1 declarations"),
        ("UTF-8 split", split_utf8 + good, 0, "accepted 1 declarations"),
        ("large record", metadata(3 * BUFFER_SIZE + 1) + good, 0, "accepted 1 declarations"),
        ("rejection line", split_utf8 + b"\n".join(BAD[:-1]) + b"\n\n" + BAD[-1],
         1, "rejected: café (line 7): REJECT: declaration type mismatch"),
        ("truncated levels", metadata(BUFFER_SIZE) + b'{"ie":0,"const":{"name":0,"us":[',
         3, "(line 2): expected integer in export"),
        ("truncated skipped value", metadata(BUFFER_SIZE) + b'{"in":1,"str":{"pre":0,"nested":[',
         3, "(line 2): expected JSON value"),
        ("truncated Unicode escape", metadata(BUFFER_SIZE) + rb'{"in":1,"str":{"pre":0,"str":"\u12"}}',
         3, "(line 2): incomplete Unicode escape in JSON string"),
    )
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input.ndjson"
        for name, data, code, diagnostic in cases:
            path.write_bytes(data)
            result = subprocess.run([checker, path], capture_output=True, text=True, encoding="utf-8", timeout=30)
            if result.returncode != code or diagnostic not in result.stdout:
                raise AssertionError(f"{name}: exit {result.returncode}\n{result.stdout}{result.stderr}")
    print(f"Streaming input: {len(cases)} cases passed")


if __name__ == "__main__":
    main(sys.argv[1])
