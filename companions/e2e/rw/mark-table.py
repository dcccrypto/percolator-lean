#!/usr/bin/env python3
"""mark-table.py NAME=DIR .. [--new NAME] [--only IDS] [-j N] [--out FILE] [--cache DIR]: every scene of mark-table.ts on several sets of program files, side by side.

--new: this set is judged against the BEST of the others in each cell. The bounds were written down before the first run of the file that they judge (DESIGN-c43.md):
  wrong  at most 0.3 points more with a crank at least every 9 slots, else 1.7        long, short  at most 1.7 % of the position worse, and not closed by op 22 where the best is not
  pool   at most 1 point of its money worse                                          buf          0 where the best pays 0 (keeper150 and less), else 1.7 % of a position of $6,000 more
  far    at most 1.7 points more with a crank every 33 slots or less (steady.*); the others are listed as COST
  fuzz.* nothing at all away from the agreed price, and at most 1.75 % in the silence after one agreement
The scenes change.* start with the relay of FROM_DIR (c40).  A file without op 8 of the relay (before c40) gets NO_CONTROL=1: name it NAME-old=DIR. CORE_SO, CORE_DIR as for run.sh."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
here = Path(__file__).resolve().parent; comp = here.parents[1]
a = sys.argv[1:]; opt = {}
for k in ("--new", "--only", "-j", "--out", "--cache"):
    if k in a: i = a.index(k); opt[k] = a[i + 1]; del a[i:i + 2]
files = [x.split("=", 1) for x in a]; new = opt.get("--new")
def env(name, d): return {**os.environ, "OURS_DIR": d, "RISK_SO": f"{d}/risk_controller.so", "LTV_SO": f"{d}/long_tail_vault.so", "RELAY_SO": f"{d}/feed_relay.so", **({"NO_CONTROL": "1"} if name.endswith("-old") else {})}
def sh(name, d, extra): return subprocess.run(["bash", str(here / "run.sh"), "mark-table"], cwd=comp, env={**env(name, d), **extra}, capture_output=True, text=True).stdout
ids = [l for l in sh(*files[0], {"LIST": "1"}).splitlines() if re.match(r"^[a-z0-9.\-]+$", l)]
if "--only" in opt: ids = [i for i in ids if any(i.startswith(o) for o in opt["--only"].split(","))]
def one(job):
    (name, d), i = job; kept = Path(opt["--cache"]) / f"{name}.{i}" if "--cache" in opt else None
    if kept and kept.exists(): return name, i, kept.read_text()
    out = sh(name, d, {"ONLY": i + "$"}); r = next((l for l in out.splitlines() if l.startswith(f"ROW {i} |")), f"ROW {i} | CRASH no row")
    if kept: kept.write_text(r)
    return name, i, r
jobs = [(f, i) for i in ids for f in files]; rows = {}
with ThreadPoolExecutor(int(opt.get("-j", 6))) as ex:
    for name, i, r in ex.map(one, jobs): rows[name, i] = r
def cell(r):
    if "CRASH" in r: return None
    c = {}
    for part in r.split(" | ")[1:]:
        m = re.match(r"^(wrong|long|short|att|pool|buf|far|top) (-?[\d.]+)(x?)$", part)
        if m: c[m[1]] = float(m[2]); c[m[1] + "x"] = bool(m[3])
    c["ok"] = "conserved true" in r; return c
lines, bad, cost = [], [], []
def show(v, k): return "-" if v is None else "CRASH" if v == "c" else f"{v[k]:.1f}{'x' if v.get(k + 'x') else ''}" if k in v else "-"
cols = ["wrong", "long", "short", "pool", "buf", "far"]; names = [n for n, _ in files]
lines.append("scene | " + " | ".join(f"{k}: {' / '.join(names)}" for k in cols))
for i in ids:
    C = {n: cell(rows[n, i]) for n in names}
    lines.append(f"{i} | " + " | ".join(" / ".join(show(C[n] or "c", k) if C[n] else "CRASH" for n in names) for k in cols))
    if not new: continue
    x, o = C[new], [C[n] for n in names if n != new and C[n]]
    if x is None or not x["ok"]: bad.append(f"{i}: crash or money lost: {rows[new, i][:200]}"); continue
    m = re.search(r"crank(\d+)", i); gap = int(m[1]) if m else 150 if "no-crank" in i or "pause" in i or "dark" in i else 2; m = re.search(r"keeper(\d+)", i); keep = int(m[1]) if m else 13
    def over(k, best, lim, to=bad): 
        if x[k] > best + lim + 0.05: to.append(f"{i}: {k} {x[k]:.2f}, best {best:.2f}, bound +{lim}")
    over("wrong", min(c["wrong"] for c in o), 0.3 if gap <= 9 else 1.7); over("pool", min(c["pool"] for c in o), 1.0)
    b = min(c["buf"] for c in o); over("buf", b, 0 if b <= 0 and keep <= 150 else 102)
    for k in ("long", "short"):
        if k not in x: continue
        best = max(c[k] for c in o)
        if x[k] < best - 1.75: bad.append(f"{i}: {k} {x[k]:.1f} %, best {best:.1f}")
        if x[k + "x"] and not all(c[k + "x"] for c in o): bad.append(f"{i}: {k} closed by op 22, not in every other file")
    if i.startswith("fuzz") and (x["wrong"] > 0 or x["top"] > 1.75): bad.append(f"{i}: {rows[new, i]}")
    if i.startswith("steady"):
        f = min(abs(c["far"]) for c in o)
        if abs(x["far"]) > f + 1.75: (bad if gap <= 33 else cost).append(f"{i}: the mark is {abs(x['far']):.1f} % behind, best {f:.1f}")
txt = "\n".join(lines) + "\n"
if new: txt += f"\nJudged: {new}. {len(ids)} scenes, {len(bad)} cells over their bound, {len(cost)} listed as the cost of the rule\n" + "\n".join(["OVER " + b for b in bad] + ["COST " + c for c in cost]) + "\n"
Path(opt.get("--out", "/dev/stdout")).write_text(txt); sys.exit(bool(bad))
