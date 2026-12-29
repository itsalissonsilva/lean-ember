"""prof.py FILE: where the time of the declarations goes (lines printed by the profiling build)."""
import sys, collections
rows = []
for l in open(sys.argv[1], errors="replace"):
    if l.startswith("@\t"):
        _, k, ok, a, f, s, v, name = l.rstrip("\n").split("\t", 7)
        rows.append((int(a), int(f), int(s), int(v), k, ok, name))
tot = sum(r[0] for r in rows)
print(len(rows), "declarations", round(tot/1e9, 1), "s, inside the fast engine", round(sum(r[1] for r in rows)/1e9, 1), "s")
for k in "TDOA":
    x = [r for r in rows if r[4] == k]; print(" kind", k, len(x), round(sum(r[0] for r in x)/1e9, 1), "s")
bad = [r for r in rows if r[5] == "0"]
print("fallback to base:", len(bad), "decls, fast part", round(sum(r[1] for r in bad)/1e9, 2), "s, base part", round(sum(r[0]-r[1] for r in bad)/1e9, 2), "s")
s = sorted(rows, reverse=True); c = 0; i = 0
for n in (10, 100, 1000, 10000, 50000, 100000, 200000, 400000):
    if n <= len(s): print(f" top {n}: {sum(r[0] for r in s[:n])/tot:.1%}  (from {s[n-1][0]/1e6:.2f} ms)")
print("new sessions (values dropped):", sum(b[3] < a[3] for a, b in zip(rows, rows[1:])))
st = sum(r[2] for r in rows); print("ns per step", round(sum(r[1] for r in rows)/max(st, 1), 1), "steps", st)
m = collections.Counter()
for r in rows: m[r[6].split(".")[0]] += r[0]
print("by first name:", ", ".join(f"{a} {b/tot:.1%}" for a, b in m.most_common(15)))
suf = collections.Counter(); sn = collections.Counter()
import re
for r in rows:
    n = re.sub(r"\d+", "#", r[6].split(".")[-1]); suf[n] += r[0]; sn[n] += 1
print("by last name:", ", ".join(f"{a} {b/tot:.1%} ({sn[a]})" for a, b in suf.most_common(20)))
print("slowest:"); [print(f"  {r[0]/1e6:9.1f} ms fast {r[1]/1e6:9.1f} steps {r[2]:9} {r[4]} ok={r[5]} {r[6][:110]}") for r in s[:60]]
print("slowest fallbacks:"); [print(f"  {r[0]/1e6:9.1f} ms fast {r[1]/1e6:9.1f} {r[4]} {r[6][:110]}") for r in sorted(bad, reverse=True)[:25]]
