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
    ("closed-dex", {}, [("closed-dex: 39 ok / 0 failed", None)]),
    ("closed-pushed", {"SOFT": "1"}, [("DRAIN = 16.71%", "16.71 %"), ("(16.9 % lost)", "16.9 %")]),
    ("closed-turn", {}, [("(17.29 % lost)", "17.3 %"), ("closed-turn: worst 17.7 %", "17.7 %"), ("the person 8876.54", "$8,900")]),
    ("closed-late", {}, [("late 196: closed at 79.77 with 5.41 left; buffer paid 0.00", "196 slots"), ("late 210: closed at 79.05 with 0.00 left; buffer paid 8.95", "210 slots")]),
    ("closed-late", {"SIDE": "short"}, [("short late 168: closed at 119.63 with 17.49 left; buffer paid 0.00", "168 slots"), ("short late 182: closed at 120.70 with 0.00 left; buffer paid 4.04", "$4.04")]),
    ("closed-swing", {"LATES": "3"}, [("SWING x100 late 27", "2c"), ("lost 22.1 %", "22.1 % at 100 times"), ("lost 24.0 %", "24 % at 300"), ("lost 25.9 %", "25.9 % at 1,000")]),
    ("closed-swing", {"LATES": "3", "RUNS": "3000,6000"}, [("lost 27.7 %", "27.7 % at 3,000 times"), ("lost 28.8 %", "28.8 % at 6,000")]),
    ("closed-swing", {"LATES": "0"}, [("lost 19.9 %", "19.9 %, 21 % and 22.3 % with one on time"), ("lost 21.0 %", None), ("lost 22.3 %", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "100,300"}, [("lost 24.1 %", "24.1 % at 100 times"), ("lost 27.0 %", "27.0 % at 300"), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "100,300"}, [("lost 25.1 %", "25.1 %, 27.7 % and 30.4 % with one that comes once in 27 slots"), ("lost 27.7 %", None), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "1000"}, [("lost 30.4 %", None), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "1000"}, [("lost 29.8 %", "29.8 % at 1,000 with a keeper on time"), ("refused 0;", None)]),
    ("closed-buffer", {"QS": "20"}, [("bounced 4: opening cost 44.00, buffer paid 0.00", "The buffer paid nothing"), ("net of the person -52.81, closed at 88.11, position left false, active true", None)]),
    ("closed-buffer", {"QS": "80"}, [("bounced 4: opening cost 272.00, buffer paid 0.00", None), ("net of the person -307.24", "lost money")]),
    ("closed-buffer", {"QS": "2", "DUST": "1", "BUF": "5000"}, [("bounced 4: opening cost 4.40, buffer paid 0.00, pool 0.69, net of the person -5.28, closed at 88.11, position left false, active true", "a nearly empty market went on")]),
    ("closed-onepool", {}, [("closed-onepool: 0 failed", "One pool for each market")]),
    ("closed-dead", {}, [("another long is there: op 22 works; short side: 1000000 contracts, 21000000 units; active; the pool's owner takes money out refused 1036; a new short works; a new long works", "new positions go on"),
                         ("a new short refused ArithmeticOverflow; a new long refused ArithmeticOverflow; the short's owner takes money out works; op 13 by a stranger works; op 6 by a stranger works; then the pool's owner takes money out works; a new long works", "the market takes no new position, long or short")]),
    ("closed-dead12", {}, [("op 13 for winner 1 works; new long after it refused ArithmeticOverflow; op 13 for winner 2 works; new long after it works", "for each of these seats"), ("op 6 for the BROKE seat", "Op 6 for it")]),
    ("closed-rings", {}, [("ring only, no keeper: op 12 at $46.62; op22 0; market ACTIVE; buffer $5000.00 -> $4998.62", "$1.38"),
                          ("keeper every 8th price: nobody went broke", "every 8th price"),
                          ("small ring and dust, no keeper: op 12 at $44.79; op22 0; market RESOLVED", None), ("ring in $94.00 out $93.04", "$94"),
                          ("4e ring, dust and others, no keeper: op 12 at $46.62; op22 0; market ACTIVE", "about $10 each")]),
    ("closed-silent", {}, [("19 contracts, long margin 21 %, nobody calls until mark $5.00: op 12 lands; buffer $5000.00 -> $3584.48; status 0; ring put in $2420.60; long holds $0.00, short holds $3836.12", "$2,421 in them got $3,836"), ("5 contracts, long margin 54 %, nobody calls until mark $5.00: op 12 lands; buffer $5000.00 -> $4790.49", "$1,416")]),
    ("closed-posted", {}, [("op 14 refused 105", "(Op 14: 105"), ("maxStaleness 4500;", "4,500 slots"), ("after: status 0, oiLong 5000000 oiShort 5000000", "nobody can start the wind-down")]),
    ("closed-stopped", {}, [("stopped: 0 failed", "after a fall of 65 %")]),
    ("closed-feed", {}, [("pool holds the other side: closed by op 22 (margin) at $63.45; buffer $1000.00 -> $1000.00", None),
                         ("seat against seat: closed by op 22 (margin) at $60.29; buffer $1000.00 -> $999.80", "$0.20")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "6.15"}, [("0 over 6.15 %", "at most 6.1 %")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "6.15"}, [("0 over 6.15 %", "at most 6.1 %")]),
    ("orders-sides", {"LATES": "3", "SEATS": "5", "BOUND": "6.15"}, [("worst 6.1 %, 0 over 6.15 %", "at most 6.1 %")]),
    ("orders-sides", {"LATES": "3", "SEATS": "7", "BOUND": "8.45"}, [("worst 8.4 %, 0 over 8.45 %", "8.4 % with 7")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "PART": "40", "BOUND": "10.35"}, [("worst 10.3 %, 0 over 10.35 %", "10.3 % with a keeper on time")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "3", "SEATS": "1", "PART": "40", "BOUND": "14.55"}, [("worst 14.5 %, 0 over 14.55 %", "in 40 small parts 14.5 %")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 26", "26 % at 100 times")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 97.7 %", "98 % at 300 times")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "2", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 52", "52 % at 100 times")]),
]
def one(job):
    name, env, want = job
    r = subprocess.run([str(here / "run.sh"), name], cwd=here / "../..", env={**os.environ, **env}, capture_output=True, text=True)
    out = r.stderr + r.stdout; miss = [w for w, _ in want if w not in out] + [f"page: {p}" for _, p in want if p and p not in page]
    if r.returncode: miss.append(f"exit {r.returncode}")
    last = [l for l in out.splitlines() if l.strip()][-1:] or [""]
    return f"{'ok  ' if not miss else 'FAIL'} {name} {' '.join(f'{k}={v}' for k, v in env.items())}: {miss or last[0][:220]}", bool(miss)
with ThreadPoolExecutor(N) as ex: res = list(ex.map(one, RUNS))
for line, _ in res: print(line)
bad = sum(b for _, b in res); print(f"closed page: {len(res) - bad} of {len(res)} runs give the numbers of the page"); sys.exit(bool(bad))
