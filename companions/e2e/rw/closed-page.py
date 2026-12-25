#!/usr/bin/env python3
"""Runs the scripts behind docs/closed-dex.md side by side and checks that each number of the page comes out.
closed-page.py [N at a time]; CORE_SO, RISK_SO, ... as for run.sh. Exit 1 if a number is missing or the page does not name it."""
import os, re, subprocess, sys, pathlib
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
page = (here / "../../docs/closed-dex.md").read_text()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
# script, extra environment, [(what must be printed, what the page says)]
RUNS = [
    ("closed-dex", {}, [("closed-dex: 36 ok / 0 failed", None)]),
    ("closed-pushed", {"SOFT": "1"}, [("DRAIN = 16.35%", "16.35 %"), ("(16.9 % lost)", "16.9 %")]),
    ("closed-buffer", {"QS": "20"}, [("bounced 15: opening cost 44.00, buffer paid 8.95", "$8.95")]),
    ("closed-buffer", {"QS": "80"}, [("bounced 15: opening cost 272.00, buffer paid 35.81", "$35.81"), ("net of the person -236.19", None)]),
    ("closed-buffer", {"QS": "20", "POOL": "10000"}, [("bounced 15: opening cost 84.00, buffer paid 8.95", "$84")]),
    ("closed-rings", {}, [("ring only, no keeper: op 12 at $46.62; op22 0; market ACTIVE; buffer $5000.00 -> $4998.62", "$1.38"),
                          ("keeper every 8th price: nobody went broke", "every 8th price"),
                          ("small ring and dust, no keeper: op 12 at $44.79; op22 0; market RESOLVED", None), ("ring in $94.00 out $93.04", "$94"),
                          ("4e ring, dust and others, no keeper: op 12 at $46.62; op22 0; market ACTIVE", "about $10 each")]),
    ("closed-stopped", {}, [("stopped: 0 failed", "after a fall of 65 %")]),
    ("closed-feed", {}, [("pool holds the other side: closed by op 22 (margin) at $63.45; buffer $1000.00 -> $1000.00", None),
                         ("seat against seat: closed by op 22 (margin) at $60.29; buffer $1000.00 -> $999.80", "$0.20")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "6.15"}, [("0 over 6.15 %", "at most 6.1 %")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "6.15"}, [("0 over 6.15 %", "at most 6.1 %")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 26", "26 % at 100 times")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 97.7 %", "98 % at 300 times")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "2", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 52", "52 % at 100 times")]),
]
def one(job):
    name, env, want = job
    r = subprocess.run([str(here / "run.sh"), name], cwd=here / "../..", env={**os.environ, "CLOSED": "1", **env}, capture_output=True, text=True)
    out = r.stderr + r.stdout; miss = [w for w, _ in want if w not in out] + [f"page: {p}" for _, p in want if p and p not in page]
    if r.returncode: miss.append(f"exit {r.returncode}")
    last = [l for l in out.splitlines() if l.strip()][-1:] or [""]
    return f"{'ok  ' if not miss else 'FAIL'} {name} {' '.join(f'{k}={v}' for k, v in env.items())}: {miss or last[0][:220]}", bool(miss)
with ThreadPoolExecutor(N) as ex: res = list(ex.map(one, RUNS))
for line, _ in res: print(line)
bad = sum(b for _, b in res); print(f"closed page: {len(res) - bad} of {len(res)} runs give the numbers of the page"); sys.exit(bool(bad))
