#!/usr/bin/env python3
"""The steps that the fast engine counts must not use up a later declaration's limit.

`0 <<< n` in the Arena test nat-shift-huge is 0, but counts as more steps than any limit."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

COPIES = 100  # each one could double the count, and NO_LIMIT is 2^62


def main(checker, export):
    rows = [json.loads(line) for line in Path(export).read_text(encoding="utf-8").splitlines()]
    names = {row["in"]: row["str"]["str"] for row in rows if "str" in row}
    source = next(row["thm"] for row in rows if "thm" in row and names.get(row["thm"]["name"]) == "natShiftLeftZeroHuge")
    name = max(row["in"] for row in rows if "in" in row) + 1

    def theorem(i, value):
        return [{"in": name + i, "str": {"pre": 0, "str": f"copy{i}"}},
                {"thm": {**source, "all": [name + i], "name": name + i, "value": value}}]

    for i in range(COPIES):
        rows += theorem(i, source["value"])
    with TemporaryDirectory() as tmp:
        for value, code in ((source["value"], 0), (source["type"], 1)):
            path = Path(tmp) / f"{code}.ndjson"
            path.write_text("".join(json.dumps(row) + "\n" for row in rows + theorem(COPIES, value)), encoding="utf-8")
            for engine in ("base", "fast", "both"):
                r = subprocess.run([checker, "--engine", engine, path], capture_output=True, text=True, timeout=60)
                if r.returncode != code:
                    sys.exit(f"--engine {engine}: exit {r.returncode}, not {code}\n{r.stdout}{r.stderr}")
    print("Fast engine step count: 6 cases passed")


if __name__ == "__main__":
    main(*sys.argv[1:])
