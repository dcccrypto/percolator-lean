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
    ("closed-pushed", {"SOFT": "1"}, [("DRAIN = 16.15%", "the pool lost 16.2 %"), ("(16.6 % lost)", "16.6 %")]),
    ("closed-turn", {}, [("closed-turn: worst 16.9 %", "the pool lost 16.9 %, with a keeper on time and with one 27 slots late"), ("the person 8450.47", "$8,450")]),
    ("closed-late", {}, [("late 196: closed at 79.77 with 5.41 left; buffer paid 0.00", "196 slots"), ("late 210: closed at 79.05 with 0.00 left; buffer paid 8.95", "210 slots")]),
    ("closed-late", {"SIDE": "short"}, [("short late 168: closed at 119.63 with 17.49 left; buffer paid 0.00", "168 slots"), ("short late 182: closed at 120.70 with 0.00 left; buffer paid 4.04", "$4.04")]),
    ("closed-swing", {"LATES": "3"}, [("SWING x100 late 27", "2c"), ("lost 16.9 %", "16.9 % at 100 times, 17.0 % at 300 and 17.2 % at 1,000 with a keeper 27 slots late"), ("lost 17.0 %", None), ("lost 17.2 %", None)]),
    ("closed-swing", {"LATES": "3", "RUNS": "3000,6000"}, [("lost 17.3 %", "17.3 % at 3,000 and at 6,000 times")]),
    ("closed-swing", {"LATES": "0"}, [("lost 16.9 %", None), ("lost 17.1 %", "17.1 % at 1,000 with one on time")]),
    ("closed-swing", {"LATES": "5", "RUNS": "100,1000"}, [("lost 17.0 %", None), ("lost 17.2 %", "17.2 % with one that looks every 45 or 72 slots")]),
    ("closed-swing", {"LATES": "8", "RUNS": "100,1000"}, [("lost 17.0 %", None), ("lost 17.2 %", None)]),
    ("closed-swing", {"LATES": "8", "AGE": "62", "RUNS": "100"}, [("lost 17.0 %", "17.0 % at 100 times with one that comes once in 72"), ("refused 0, asked in a wait ", None)]),
    ("closed-looks", {"EVERY": "1"}, [("the pool lost at most 16.4 %, still open 0", "the pool lost 16.4 % in all, however the keeper looks")]),
    ("closed-looks", {"EVERY": "10"}, [("the pool lost at most 16.4 %, still open 0", None)]),
    ("closed-looks", {"EVERY": "25,40,50,60,75"}, [("the pool lost at most 16.4 %, still open 0", "every 10 to 75")]),
    ("closed-looks", {"EVERY": "75", "LEAST": "5", "SEEDS": "1,2,3,4"}, [("the pool lost at most 16.4 %, still open 0", "at random")]),
    ("closed-looks", {"EVERY": "10,25", "DEAD": "250"}, [("the pool lost at most 16.4 %, still open 0", "away once for 250 slots")]),
    ("closed-looks", {"EVERY": "76,90", "MODES": "old"}, [("STILL OPEN after 1500 slots; pool lost 16.4 %", "the seat is still open after 1,500 slots"), ("the pool lost at most 16.4 %, still open 2", None)]),
    ("closed-moment", {}, [("jump -10 % later: mark 185.60, closed (op 16 ok); pool lost 16.4 -> 12.8 %", "misses 3.6 and 4.2 % of its money"), ("jump -30 % later: mark 185.60, closed (op 16 ok); pool lost 16.4 -> 12.2 %", None),
                           ("jump 30 % now: mark 185.60, closed (op 21 ok op 16 ok); pool lost 16.4 -> 16.4 %; the owner won 8186.77", "nobody gains or loses by it"), ("jump 30 % later: mark 185.60, closed (op 16 ok); pool lost 16.4 -> 16.4 %; the owner won 8186.77", None)]),
    ("closed-moment", {"SIDES": "2.65", "FALL": "30"}, [("now: mark 279.28, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %", "7.4 % and 10.6 % at 2.8 and 4 times the price"), ("later: mark 279.28, closed (op 16 ok); pool lost -0.7 -> -8.1 %", None)]),
    ("closed-moment", {"SIDES": "3.8", "FALL": "30"}, [("now: mark 399.66, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %", None), ("later: mark 399.66, closed (op 16 ok); pool lost -0.7 -> -11.3 %", None)]),
    ("closed-moment", {"SIDES": "2.65", "STILL": "15", "LAG": "1", "FALL": "-30"}, [("now: mark 265.54, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %; the owner won 16021.46", None), ("later: mark 265.54, closed (op 16 ok); pool lost -0.7 -> -0.7 %; the owner won 16021.46", None)]),
    ("closed-moment", {"DIP": "11", "FALL": "0"}, [("now: mark 185.60, closed (op 21 ok op 16 ok); pool lost 16.4 -> 12.7 %; the owner won 6346.08", "won $6,346 in place of $8,163"), ("the owner won 8162.52", None)]),
    ("closed-chase", {"KEEPS": "1,5,15", "RUN": "100", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("keeper every 5 x100 PB=0.15 REGROW=0.42", "**17.0 % at 100 times, 17.2 to 17.3 % at 1,000**"), ("LOST=17.01%", None), ("LOST=16.99%", None), ("LOST=16.97%", None)]),
    ("closed-chase", {"KEEPS": "1,5,15", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.42"}, [("LOST=17.16%", None), ("LOST=17.18%", None)]),
    ("closed-chase", {"KEEPS": "25,50,75", "RUN": "100", "PA": "0.12", "PB": "0.12", "REGROW": "0.42"}, [("LOST=16.98%", None), ("LOST=17.00%", None), ("LOST=17.01%", None)]),
    ("closed-chase", {"KEEPS": "25,50,75", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.39"}, [("LOST=17.21%", None), ("LOST=17.22%", None), ("LOST=17.27%", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "100,300"}, [("lost 16.9 %", "the pool lost 16.9 % at 100 times, 17.0 % at 300 and 17.1 % at 1,000 with a keeper on time"), ("lost 17.0 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "100,300"}, [("lost 16.9 %", None), ("lost 17.0 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "1000"}, [("lost 17.2 %", "17.2 % at 1,000 with one that comes once in 27 slots"), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "1000"}, [("lost 17.1 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-buffer", {"QS": "20"}, [("bounced 4: opening cost 44.00, buffer paid 0.00", "The buffer paid nothing"), ("net of the person -52.81, closed at 88.11, position left false, active true", None)]),
    ("closed-buffer", {"QS": "80"}, [("bounced 4: opening cost 272.00, buffer paid 0.00", None), ("net of the person -307.24", "lost money")]),
    ("closed-buffer", {"QS": "2", "DUST": "1", "BUF": "5000"}, [("bounced 4: opening cost 4.40, buffer paid 0.00, pool 0.69, net of the person -5.28, closed at 88.11, position left false, active true", "a nearly empty market went on")]),
    ("closed-onepool", {}, [("closed-onepool: 0 failed", "One pool for each market")]),
    ("closed-dead", {}, [("another long is there: op 22 works; short side: 1000000 contracts, 21000000 units; active; the pool's owner takes money out refused 1036; a new short works; a new long works", "new positions go on"),
                         ("a new short refused ArithmeticOverflow; a new long refused ArithmeticOverflow; the short's owner takes money out works; op 13 by a stranger works; op 6 by a stranger works; then the pool's owner takes money out works; a new long works", "the market takes no new position, long or short")]),
    ("closed-dead12", {}, [("op 13 for winner 1 works; new long after it refused ArithmeticOverflow; op 13 for winner 2 works; new long after it works", "for each of these seats"), ("op 6 for the BROKE seat", "Op 6 for it")]),
    ("closed-rings", {}, [("ring only, no keeper: op 12 at $46.78; op22 0; market ACTIVE; buffer $5000.00 -> $4999.38", "$0.62"),
                          ("keeper every 8th price: nobody went broke", "every 8th price"),
                          ("small ring and dust, no keeper: op 12 at $44.93; op22 0; market RESOLVED", None), ("ring in $94.00 out $92.97", "$94"),
                          ("4e ring, dust and others, no keeper: op 12 at $46.78; op22 0; market ACTIVE", "about $10 each")]),
    ("closed-silent", {}, [("19 contracts, long margin 21 %, nobody calls until mark $4.97: op 12 lands; buffer $5000.00 -> $3584.02; status 0; ring put in $2420.60; long holds $0.00, short holds $3836.58", "$2,421 in them got $3,837"), ("5 contracts, long margin 54 %, nobody calls until mark $4.97: op 12 lands; buffer $5000.00 -> $4790.37", "$1,416")]),
    ("closed-posted", {}, [("op 14 refused 105", "(Op 14: 105"), ("maxStaleness 4500;", "4,500 slots"), ("after: status 0, oiLong 5000000 oiShort 5000000", "nobody can start the wind-down")]),
    ("closed-stopped", {}, [("stopped: 0 failed", "after a fall of 65 %")]),
    ("closed-feed", {}, [("pool holds the other side: closed by op 22 (margin) at $63.45; buffer $1000.00 -> $1000.00", None),
                         ("seat against seat: closed by op 22 (margin) at $60.29; buffer $1000.00 -> $999.80", "$0.20")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "2.25"}, [("worst 2.2 %, 0 over 2.25 %", "at most 2.2 % with 1 or 2 seats")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "2.25"}, [("worst 2.2 %, 0 over 2.25 %", None)]),
    ("orders-sides", {"LATES": "3", "SEATS": "5", "BOUND": "7.05"}, [("worst 7.0 %, 0 over 7.05 %", "7.0 % with 5")]),
    ("orders-sides", {"LATES": "3", "SEATS": "7", "BOUND": "8.45"}, [("worst 8.4 %, 0 over 8.45 %", "8.4 % with 7")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "PART": "40", "BOUND": "12.85"}, [("worst 12.8 %, 0 over 12.85 %", "12.8 % with a keeper on time")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "3", "SEATS": "1", "PART": "40", "BOUND": "14.55"}, [("worst 14.5 %, 0 over 14.55 %", "14.5 % with one 27 slots late")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,2,3", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("worst 8.2 %", "leaves out Op 23, 8.2 %")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "2,5", "KEEPER": "pairs", "BOUND": "100"}, [("the pool lost 13.6 %", None), ("the pool lost 16.9 %", None)]),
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
