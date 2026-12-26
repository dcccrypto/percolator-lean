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
    ("closed-pushed", {"SOFT": "1"}, [("DRAIN = 16.03%", "16.03 %"), ("(16.5 % lost)", "16.5 %")]),
    ("closed-turn", {}, [("(16.75 % lost)", "16.8 %"), ("closed-turn: worst 17.1 %", "17.1 %"), ("the person 8588.31", "$8,600")]),
    ("closed-late", {}, [("late 196: closed at 79.77 with 5.41 left; buffer paid 0.00", "196 slots"), ("late 210: closed at 79.05 with 0.00 left; buffer paid 8.95", "210 slots")]),
    ("closed-late", {"SIDE": "short"}, [("short late 168: closed at 119.63 with 17.49 left; buffer paid 0.00", "168 slots"), ("short late 182: closed at 120.70 with 0.00 left; buffer paid 4.04", "$4.04")]),
    ("closed-swing", {"LATES": "3"}, [("SWING x100 late 27", "2c"), ("lost 18.9 %", "18.9 % at 100 times"), ("lost 19.7 %", "19.7 % at 300"), ("lost 20.6 %", "20.6 % at 1,000")]),
    ("closed-swing", {"LATES": "3", "RUNS": "3000,6000"}, [("lost 21.4 %", "21.4 % at 3,000 times"), ("lost 21.9 %", "21.9 % at 6,000")]),
    ("closed-swing", {"LATES": "0"}, [("lost 16.9 %", "16.9 %, 16.9 % and 17.0 % with one on time"), ("lost 17.0 %", None)]),
    ("closed-swing", {"LATES": "5", "RUNS": "100,1000"}, [("lost 20.9 %", "every 45 slots 20.9 % at 100 times and 24.0 % at 1,000"), ("lost 24.0 %", None)]),
    ("closed-swing", {"LATES": "8", "RUNS": "100,1000"}, [("lost 22.2 %", "every 72 slots 22.2 % and 26.7 %"), ("lost 26.7 %", None)]),
    ("closed-swing", {"LATES": "8", "AGE": "62", "RUNS": "100"}, [("lost 23.5 %", "23.5 % at 100 times with one that comes once in 72"), ("refused 0;", None)]),
    ("closed-looks", {"EVERY": "1"}, [("the pool lost at most 17.0 %, still open 0", "17.0 % in all with a look in every slot")]),
    ("closed-looks", {"EVERY": "10"}, [("the pool lost at most 18.5 %, still open 0", "18.5 % every 10 slots")]),
    ("closed-looks", {"EVERY": "25,40,50,60,75"}, [("the pool lost at most 20.2 %, still open 0", "20.2 % every 25 to 75 slots, evenly or at random")]),
    ("closed-looks", {"EVERY": "75", "LEAST": "5", "SEEDS": "1,2,3,4"}, [("the pool lost at most 20.2 %, still open 0", None)]),
    ("closed-looks", {"EVERY": "10,25", "DEAD": "250"}, [("the pool lost at most 24.2 %, still open 0", "24.2 % if the keeper is away once for 250 slots")]),
    ("closed-looks", {"EVERY": "76,90", "MODES": "old"}, [("STILL OPEN after 1500 slots; pool lost 66.0 %", "every 76 or 90 slots 66 % and 58 % after 1,500 slots"), ("pool lost 58.2 %", None)]),
    ("closed-moment", {}, [("jump -10 % later: mark 186.29, closed (op 16 ok); pool lost 16.5 -> 13.3 %", "misses 3.2 % of its money"), ("jump 30 % now: mark 186.29, closed (op 21 ok op 16 ok); pool lost 16.5 -> 16.5 %; the owner won 8254.55", "2.5 % less gain"), ("jump 30 % later: mark 186.29, closed (op 16 ok); pool lost 16.5 -> 17.0 %; the owner won 8461.46", None)]),
    ("closed-moment", {"SIDES": "2.65", "FALL": "30"}, [("now: mark 301.15, closed (op 21 ok op 16 ok); pool lost -0.7 -> -1.7 %", "5.6 % and 8.0 % at 3 and 4.5 times the price"), ("later: mark 301.15, closed (op 16 ok); pool lost -0.7 -> -7.3 %", None)]),
    ("closed-moment", {"SIDES": "3.8", "FALL": "30"}, [("now: mark 450.71, closed (op 21 ok op 16 ok); pool lost -0.7 -> -2.7 %", None), ("later: mark 450.71, closed (op 16 ok); pool lost -0.7 -> -10.7 %", None)]),
    ("closed-moment", {"SIDES": "2.65", "STILL": "15", "LAG": "1", "FALL": "-30"}, [("the owner won 16021.46", "up to 9.5 % less gain"), ("the owner won 17708.65", None)]),
    ("closed-moment", {"DIP": "11", "FALL": "0"}, [("now: mark 186.29, closed (op 21 ok op 16 ok); pool lost 16.5 -> 12.9 %; the owner won 6450.82", "won $6,451 in place of $8,072"), ("the owner won 8071.71", None)]),
    ("closed-chase", {"KEEPS": "1,5,15", "RUN": "100", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("keeper every 5 x100 PB=0.15 REGROW=0.42", "with a look every 5 slots the pool lost 20.5 % at 100 times and 22.7 % at 1,000"), ("LOST=18.71%", None), ("LOST=20.46%", None), ("LOST=25.85%", "every 15 slots 25.9 % and 31.9 %")]),
    ("closed-chase", {"KEEPS": "1,5,15", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.42"}, [("LOST=19.92%", "18.7 % and 19.9 % in every slot"), ("LOST=22.71%", None), ("LOST=31.94%", None)]),
    ("closed-chase", {"KEEPS": "25,50,75", "RUN": "100", "PA": "0.12", "PB": "0.12", "REGROW": "0.42"}, [("LOST=31.08%", "every 50 slots 31.1 % and 38.6 %"), ("LOST=30.80%", None), ("LOST=30.33%", None)]),
    ("closed-chase", {"KEEPS": "25,50,75", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.39"}, [("LOST=38.61%", None), ("LOST=37.87%", None), ("LOST=37.69%", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "100,300"}, [("lost 17.1 %", "17.1 % at 100 times"), ("lost 17.3 %", "17.3 % at 300"), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "100,300"}, [("lost 20.1 %", "20.1 %, 21.2 % and 22.2 % with one that comes once in 27 slots"), ("lost 21.2 %", None), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "1000"}, [("lost 22.2 %", None), ("refused 0;", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "1000"}, [("lost 17.5 %", "17.5 % at 1,000 with a keeper on time"), ("refused 0;", None)]),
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
    ("orders-sides", {"RUNS_": "100000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "5.25"}, [("0 over 5.25 %", "at most 5.2 %")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "5.25"}, [("0 over 5.25 %", "at most 5.2 %")]),
    ("orders-sides", {"LATES": "3", "SEATS": "5", "BOUND": "5.25"}, [("worst 5.2 %, 0 over 5.25 %", "at most 5.2 %")]),
    ("orders-sides", {"LATES": "3", "SEATS": "7", "BOUND": "7.55"}, [("worst 7.5 %, 0 over 7.55 %", "7.5 % with 7")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "PART": "40", "BOUND": "9.75"}, [("worst 9.7 %, 0 over 9.75 %", "9.7 % with a keeper on time")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "3", "SEATS": "1", "PART": "40", "BOUND": "13.75"}, [("worst 13.7 %, 0 over 13.75 %", "in 40 small parts 13.7 %")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "2", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 56.5 %", "56 % and 86 % at 300 times")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 6.8 %", "6.8 % on time")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "3", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 86.1 %", None)]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "2,5", "KEEPER": "pairs", "BOUND": "100"}, [("the pool lost 12.0 %", None), ("the pool lost 16.9 %", None)]),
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
