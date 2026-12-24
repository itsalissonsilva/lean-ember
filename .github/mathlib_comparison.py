"""Compare the Arena checkers on the same full Mathlib export on one Linux runner."""
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

ROOT = Path(os.environ["RUNNER_TEMP"])
OUT = ROOT / "report"
EXPORT = ROOT / "mathlib.ndjson"
NAMES = ("submitted", "candidate", "lojok")


def counter():
    candidates = [shutil.which("perf"), *Path("/usr/lib/linux-tools").glob("*/perf")]
    for perf in filter(None, candidates):
        for event in ("instructions", "instructions:u"):
            args = [str(perf), "stat", "-x,", "-e", event]
            probe = subprocess.run([*args, "--", "true"], capture_output=True, text=True)
            with (OUT / "counter-probe.log").open("a") as log:
                print(perf, event, probe.returncode, probe.stderr, file=log)
            if probe.returncode == 0 and read_count(probe.stderr):
                return args
    return []


def read_count(text):
    for line in text.splitlines():
        cols = line.split(",")
        if len(cols) >= 5 and cols[0].isdigit() and cols[2].startswith("instructions"):
            if cols[4].replace(".", "", 1).isdigit() and float(cols[4]) >= 99.99:
                return int(cols[0])
    return None


def measure(name):
    work = ROOT / name
    cmd = ["./build/mojolean", str(EXPORT)]
    env = dict(os.environ, LC_ALL="C")
    if name == "lojok":
        cmd = ["build/lojok", "-j", "1", str(EXPORT)]
        env["MODULAR_THREAD_BUSY_WAIT_US"] = "0"
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    args = counter()
    stats = OUT / f"{name}.csv"
    if args:
        cmd = [*args, "-o", str(stats), "--", *cmd]
    usage = OUT / f"{name}.time"
    log = OUT / f"{name}.log"
    cmd = ["/usr/bin/time", "-f", "%e %U %S %M", "-o", str(usage),
           "timeout", "-k", "15s", os.environ["LIMIT"] + "s", *cmd]
    print(name, os.environ[name.upper()], cmd)
    # Read the same bytes before each timed process to reduce cold-cache effects.
    subprocess.run(["cat", EXPORT], stdout=subprocess.DEVNULL, check=True)
    with log.open("wb") as handle:
        start = time.monotonic()
        with subprocess.Popen(cmd, cwd=work, env=env, stdout=handle, stderr=subprocess.STDOUT) as process:
            while True:
                try:
                    code = process.wait(timeout=60)
                    break
                except subprocess.TimeoutExpired:
                    print(f"{name} running for {time.monotonic() - start:.0f} s")
    wall, user, system, rss = usage.read_text().splitlines()[-1].split()
    count = read_count(stats.read_text()) if stats.exists() else None
    verdict = {0: "accepted", 1: "rejected", 2: "declined", 124: "timeout"}.get(code, "error")
    result = dict(name=name, revision=os.environ[name.upper()], exit=code, verdict=verdict,
                  wall=float(wall), user=float(user), system=float(system), rss_kib=int(rss),
                  instructions=count, event=args[-1] if count else None)
    (OUT / f"{name}.json").write_text(json.dumps(result, indent=2) + "\n")
    print(log.read_text(errors="replace")[-2000:])
    print(f"::notice title=Mathlib {name}::{json.dumps(result)}")
    return code


def report():
    lines = ["## Mathlib on Lean 4.38.0-rc1", "",
             f"SHA-256 `{os.environ['EXPORT_HASH']}`", "",
             "| Checker | Revision | Verdict | Wall (s) | CPU (s) | Peak RSS (MiB) | Instructions |",
             "| --- | --- | --- | ---: | ---: | ---: | ---: |"]
    results = {}
    for name in NAMES:
        file = OUT / f"{name}.json"
        rev = os.environ[name.upper()][:8]
        if not file.exists():
            lines.append(f"| {name} | {rev} | missing | | | | |")
            continue
        data = json.loads(file.read_text())
        count = f"{data['instructions']:,} ({data['event']})" if data["instructions"] else "unavailable"
        lines.append(f"| {name} | {rev} | {data['verdict']} | {data['wall']:.2f} | "
                     f"{data['user'] + data['system']:.2f} | {data['rss_kib']/1024:.1f} | {count} |")
        if data["exit"] == 0:
            results[name] = data
    lines.append("")
    if (OUT / "lojok-mode.txt").exists():
        lines.append("Lojok build mode was " + (OUT / "lojok-mode.txt").read_text().strip() + ".")
    if "candidate" in results:
        rc = results["candidate"]
        for other in ("submitted", "lojok"):
            if other in results:
                base = results[other]
                lines.append("")
                for key in ("wall", "rss_kib", "instructions"):
                    if not base[key] or not rc[key]:
                        continue
                    if key == "instructions" and rc["event"] != base["event"]:
                        continue
                    lines.append(f"* Candidate {key} relative to {other} changed by "
                                 f"{100 * (rc[key] / base[key] - 1):+.2f}%.")
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
        print(*lines, sep="\n", file=summary)
    print(*lines, sep="\n")
    return int(len(results) != len(NAMES))


if __name__ == "__main__":
    action = sys.argv[1]
    if action not in (*NAMES, "report"):
        raise SystemExit("unknown checker")
    raise SystemExit(report() if action == "report" else measure(action))
