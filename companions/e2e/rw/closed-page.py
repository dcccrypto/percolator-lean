#!/usr/bin/env python3
"""Runs the scripts behind docs/closed-dex.md side by side and checks that each number of the page comes out.
closed-page.py [N at a time] [K/M: only the K-th of M parts]; OUT: a directory for what each run printed; CORE_SO, RISK_SO, ... as for run.sh. Exit 1 if a number is missing or the page does not name it."""
import json, os, re, subprocess, sys, pathlib, time
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent
page = (here / "../../docs/closed-dex.md").read_text()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4
# script, extra environment, [(what must be printed, what the page says)]
RUNS = [
    ("closed-dex", {}, [("closed-dex: 39 ok / 0 failed", None)]),
    ("closed-pushed", {"SOFT": "1"}, [("DRAIN = 16.21%", "the pool lost 16.2 %"), ("(16.5 % lost)", "the pool lost 16.5 %")]),
    ("closed-turn", {}, [("closed-turn: worst 16.8 %", "the pool lost 16.8 %, with a keeper on time and with one 27 slots late"), ("the person 8393.57", "$8,394")]),
    ("closed-late", {}, [("late 196: closed at 79.85 with 7.02 left; buffer paid 0.00", "196 slots"), ("late 210: closed at 79.13 with 0.00 left; buffer paid 7.36", "210 slots")]),
    ("closed-late", {"SIDE": "short"}, [("short late 168: closed at 119.51 with 19.86 left; buffer paid 0.00", "168 slots"), ("short late 182: closed at 120.58 with 0.00 left; buffer paid 1.65", "$1.65")]),
    ("closed-swing", {"LATES": "3"}, [("SWING x100 late 27", "2c"), ("lost 17.0 %", "17.0 % at 100 times, 17.1 % at 300 and 17.2 % at 1,000 with a keeper 27 slots late"), ("lost 17.1 %", None), ("lost 17.2 %", None)]),
    ("closed-swing", {"LATES": "3", "RUNS": "3000,6000"}, [("lost 17.3 %", "17.3 % at 3,000 and 17.4 % at 6,000 times"), ("lost 17.4 %", None)]),
    ("closed-swing", {"LATES": "0"}, [("lost 17.0 %", None), ("lost 17.1 %", "17.1 % at 1,000 with one on time")]),
    ("closed-swing", {"LATES": "5", "RUNS": "100,1000"}, [("lost 17.0 %", None), ("lost 17.3 %", "17.3 % with one that looks every 45 or 72 slots")]),
    ("closed-swing", {"LATES": "8", "RUNS": "100,1000"}, [("lost 17.1 %", None), ("lost 17.3 %", None)]),
    ("closed-swing", {"LATES": "8", "AGE": "62", "RUNS": "100"}, [("lost 17.7 %", "at 100 times 17.7 % with one that comes once in 72 slots"), ("refused 0, asked in a wait ", None)]),
    ("closed-looks", {"EVERY": "1"}, [("the pool lost at most 16.4 %, still open 0", "the pool lost 16.4 % in all, however the keeper looks")]),
    ("closed-looks", {"EVERY": "10"}, [("the pool lost at most 16.4 %, still open 0", None)]),
    ("closed-looks", {"EVERY": "25,40,50,60,75"}, [("the pool lost at most 16.4 %, still open 0", "every 10 to 75")]),
    ("closed-looks", {"EVERY": "75", "LEAST": "5", "SEEDS": "1,2,3,4"}, [("the pool lost at most 16.4 %, still open 0", "at random")]),
    ("closed-looks", {"EVERY": "10,25", "DEAD": "250"}, [("the pool lost at most 16.7 %, still open 0", "away once for 250 slots (60 s) 16.7 %")]),
    ("closed-looks", {"EVERY": "76,90", "MODES": "old"}, [("STILL OPEN after 1500 slots; pool lost 16.7 %", "the seat is still open after 1,500 slots"), ("the pool lost at most 16.7 %, still open 2", None)]),
    ("closed-moment", {}, [("jump -10 % later: mark 186.29, closed (op 16 ok); pool lost 16.5 -> 12.9 %", "misses 3.6 and 4.0 % of its money"), ("jump -30 % later: mark 186.29, closed (op 16 ok); pool lost 16.5 -> 12.5 %", None),
                           ("jump 30 % now: mark 186.29, closed (op 21 ok op 16 ok); pool lost 16.5 -> 16.5 %; the owner won 8254.56", "nobody gains or loses by it"), ("jump 30 % later: mark 186.29, closed (op 16 ok); pool lost 16.5 -> 16.5 %; the owner won 8254.56", None)]),
    ("closed-moment", {"SIDES": "2.65", "FALL": "30"}, [("now: mark 267.56, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %", "6.0 % and 8.6 % at 2.7 and 3.8 times the price"), ("later: mark 267.56, closed (op 16 ok); pool lost -0.7 -> -6.7 %", None)]),
    ("closed-moment", {"SIDES": "3.8", "FALL": "30"}, [("now: mark 382.89, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %", None), ("later: mark 382.89, closed (op 16 ok); pool lost -0.7 -> -9.3 %", None)]),
    ("closed-moment", {"SIDES": "2.65", "STILL": "15", "LAG": "1", "FALL": "-30"}, [("now: mark 265.54, closed (op 21 ok op 16 ok); pool lost -0.7 -> -0.7 %; the owner won 16021.46", None), ("later: mark 265.54, closed (op 16 ok); pool lost -0.7 -> -0.7 %; the owner won 16021.46", None)]),
    ("closed-moment", {"DIP": "11", "FALL": "0"}, [("now: mark 186.29, closed (op 21 ok op 16 ok); pool lost 16.5 -> 12.9 %; the owner won 6407.01", "won $6,407 in place of $8,230"), ("the owner won 8230.22", None)]),
    ("closed-swing", {"LATES": "33", "AGE": "62", "RUNS": "100"}, [("lost 18.4 %", "18.4 % with one that comes once in 297")]),
    ("closed-chase", {"KEEPS": "1,5,15,25,50", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=17.00%", "17.0 to 17.4 % at 100 times"), ("LOST=17.32%", None)]),
    ("closed-chase", {"KEEPS": "75", "PA": "0.12", "PB": "0.12", "REGROW": "0.42"}, [("LOST=17.37%", None)]),
    ("closed-chase", {"KEEPS": "5,25", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.42"}, [("LOST=17.18%", "17.2 to 17.4 % at 1,000")]),
    ("closed-chase", {"KEEPS": "75", "RUN": "1000", "PA": "0.1", "PB": "0.12", "REGROW": "0.42"}, [("LOST=17.29%", None)]),
    ("closed-chase", {"KEEPS": "50", "GAP": "150", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=18.13%", "with an agreement every 150 slots 18.1 and 18.8 %")]),
    ("closed-chase", {"KEEPS": "50", "GAP": "150", "RUN": "1000", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=18.80%", None)]),
    ("closed-chase", {"KEEPS": "5", "GAP": "600", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=21.01%", "every 600 slots **21.0 and 23.5 %")]),
    ("closed-chase", {"KEEPS": "5", "GAP": "600", "RUN": "1000", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=23.50%", None)]),
    ("closed-chase", {"KEEPS": "50", "GAP": "2000", "PA": "0.1", "PB": "0.15", "REGROW": "0.42"}, [("LOST=28.33%", "every 2,000 slots **28.3 % at 100 times")]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "100"}, [("lost 17.7 %", "the pool lost 17.7 % at 100 times, 18.0 % at 300 and 18.4 % at 1,000 with a keeper on time"), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "300"}, [("lost 18.0 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "100,300"}, [("lost 17.7 %", "17.7, 18.1 and 18.5 % with one 27 slots late"), ("lost 18.1 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "3", "AGE": "62", "RUNS": "1000"}, [("lost 18.5 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-swing", {"LATES": "0", "AGE": "62", "RUNS": "1000"}, [("lost 18.4 %", None), ("refused 0, asked in a wait ", None)]),
    ("closed-crumbs", {"KEEP": "0", "TOP": "12", "LEGS": "16", "MOVE": "0.6", "BPS": "1", "MOST": "17"}, [("END keep nobody bps 1: lost 16.82 %", "if nobody ever looks 16.8 % after an hour")]),
    ("closed-crumbs", {"KEEP": "50", "STEP": "0.03", "TOP": "60", "LEGS": "40", "BPS": "49", "MOST": "17"}, [("END keep 50 bps 49: lost 16.23 %", "16.2 % with a look every 50 slots")]),
    ("closed-crumbs", {"KEEP": "300", "STRICT": "0", "TOP": "30", "LEGS": "30", "BPS": "49", "MOST": "17.5"}, [("END keep 300 bps 49: lost 17.39 %", "17.4 % with one every 300")]),
    ("closed-atoms", {"OVER": "0.03", "POOLS": "1", "SEATS": "25", "HOURS": "0.2", "STEP": "15", "TURN": "800"}, [("the mark at most 1.7 % from the price", "stays at most 1.7 % behind the price"), ("right after a stand 0.90 %, over 1.81 %: 0", "No mark goes more than 0.9 % in a slot when it is free again"), ("pools 0.00 of", "the pools lose nothing by it")]),
    ("closed-dust", {"HOURS": "0.2"}, [("the mark stood 75 of 3000 slots (longest 5), at most 0.5 % behind", None)]),
    ("closed-far", {"DIES": "12,50"}, [("a side at most 1.00 times the pool's money", "no side is worth more than the pool's money"), ("closed-far: the buffer paid at most 0.00", "the buffer pays nothing")]),
    ("closed-buffer", {"QS": "20"}, [("bounced 4: opening cost 44.00, buffer paid 0.00", "The buffer paid nothing"), ("net of the person -52.82, closed at 88.20, position left false, active true", None)]),
    ("closed-buffer", {"QS": "80"}, [("bounced 4: opening cost 272.00, buffer paid 0.00", None), ("net of the person -307.28", "lost money")]),
    ("closed-buffer", {"QS": "2", "DUST": "1", "BUF": "5000"}, [("bounced 4: opening cost 4.40, buffer paid 0.00, pool 0.69, net of the person -5.28, closed at 88.20, position left false, active true", "a nearly empty market went on")]),
    ("closed-onepool", {}, [("closed-onepool: 0 failed", "One pool for each market")]),
    ("closed-dead", {}, [("another long is there: op 22 works; short side: 1000000 contracts, 21000000 units; active; the pool's owner takes money out refused 1036; a new short works; a new long works", "new positions go on"),
                         ("a new short refused ArithmeticOverflow; a new long refused ArithmeticOverflow; the short's owner takes money out works; op 13 by a stranger works; op 6 by a stranger works; then the pool's owner takes money out works; a new long works", "the market takes no new position, long or short")]),
    ("closed-dead12", {}, [("op 13 for winner 1 works; new long after it refused ArithmeticOverflow; op 13 for winner 2 works; new long after it works", "for each of these seats"), ("op 6 for the BROKE seat", "Op 6 for it")]),
    ("closed-rings", {}, [("ring only, no keeper: op 12 at $46.62; op22 0; market ACTIVE; buffer $5000.00 -> $4998.62", "$1.38"),
                          ("keeper every 8th price: nobody went broke", "every 8th price"),
                          ("small ring and dust, no keeper: op 12 at $44.79; op22 0; market RESOLVED", None), ("ring in $94.00 out $93.04", "$94"),
                          ("4e ring, dust and others, no keeper: op 12 at $46.62; op22 0; market ACTIVE", "about $10 each")]),
    ("closed-silent", {}, [("19 contracts, long margin 21 %, nobody calls until mark $5.00: op 12 lands; buffer $5000.00 -> $3584.47; status 0; ring put in $2420.60; long holds $0.00, short holds $3836.13", "$2,421 in them got $3,836"), ("5 contracts, long margin 54 %, nobody calls until mark $5.00: op 12 lands; buffer $5000.00 -> $4790.49", "$1,416")]),
    ("closed-posted", {}, [("op 14 refused 105", "(Op 14: 105"), ("maxStaleness 4500;", "4,500 slots"), ("after: status 0, oiLong 5000000 oiShort 5000000", "nobody can start the wind-down")]),
    ("closed-stopped", {}, [("stopped: 0 failed", "after a fall of 65 %")]),
    ("closed-feed", {}, [("pool holds the other side: closed by op 22 (margin) at $63.45; buffer $1000.00 -> $1000.00", None),
                         ("seat against seat: closed by op 22 (margin) at $60.29; buffer $1000.00 -> $999.80", "$0.20")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "0.55"}, [("worst 0.1 %, 0 over 0.55 %", None)]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,3", "SEATS": "1,2", "BOUND": "0.55"}, [("worst 0.5 %, 0 over 0.55 %", "at most 0.5 % with 1 or 2 seats")]),
    ("orders-sides", {"LATES": "3", "SEATS": "5", "BOUND": "11.55"}, [("worst 11.5 %, 0 over 11.55 %", "11.5 % with 5")]),
    ("orders-sides", {"LATES": "3", "SEATS": "7", "BOUND": "7.15"}, [("worst 7.1 %, 0 over 7.15 %", "7.1 % with 7")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "1", "PART": "40", "BOUND": "9.75"}, [("worst 9.7 %, 0 over 9.75 %", "9.7 % with a keeper on time")]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "3", "SEATS": "1", "PART": "40", "BOUND": "16.95"}, [("worst 16.9 %, 0 over 16.95 %", "16.9 % with one 27 slots late")]),
    ("orders-sides", {"RUNS_": "300000", "LATES": "0,2,3", "SEATS": "1", "KEEPER": "no23", "BOUND": "100"}, [("the pool lost 6.8 %", "leaves out Op 23, 6.8 to 7.4 %"), ("worst 7.4 %", None)]),
    ("orders-sides", {"RUNS_": "100000", "LATES": "0", "SEATS": "2,5", "KEEPER": "pairs", "BOUND": "100"}, [("the pool lost 13.7 %", None), ("the pool lost 0.0 %", None)]),
]
def key(job): return " ".join([job[0], *(f"{k}={v}" for k, v in job[1].items())])
# Every run is in exactly one of the M parts (CI runs the parts side by side, seconds in ci-seconds.json are of a CI run). A run of more than
# LONG seconds has a part to itself, so that nothing shares its cores; the others, the longest first, go into the part of the rest with the least
# so far; a run that is not in the table goes round the parts of the rest.
LONG = 450
SECONDS = json.loads((here / "ci-seconds.json").read_text())["page"]
if len(sys.argv) > 2:
    k, m = map(int, sys.argv[2].split("/")); order = sorted(SECONDS.items(), key=lambda x: (-x[1], x[0]))
    alone = [name for name, s in order if s > LONG and name in {key(j) for j in RUNS}]
    if m <= len(alone): sys.exit(f"closed-page: {m} parts, and {len(alone)} runs need one each")
    part, load, unlisted = {name: i for i, name in enumerate(alone)}, [0] * (m - len(alone)), 0
    for name, s in order:
        if name not in part: i = load.index(min(load)); part[name] = len(alone) + i; load[i] += s
    mine = []
    for job in RUNS:
        p = part.get(key(job))
        if p is None: p, unlisted = len(alone) + unlisted % len(load), unlisted + 1
        if p == k - 1: mine.append(job)
    RUNS = mine
def one(job):
    name, env, want = job
    began = time.monotonic()
    r = subprocess.run([str(here / "run.sh"), name], cwd=here / "../..", env={**os.environ, **env}, capture_output=True, text=True)
    out = r.stderr + r.stdout; miss = (["PLANTED FAULT"] if key(job) in os.environ.get("PLANT_PAGE", "").split("|") else []) + [w for w, _ in want if w not in out] + [f"page: {p}" for _, p in want if p and p not in page]
    if "OUT" in os.environ: pathlib.Path(os.environ["OUT"], "page-" + "-".join([name, *(k + v for k, v in env.items())]) + ".log").write_text(out)
    if r.returncode: miss.append(f"exit {r.returncode}")
    print(f"RUN {name} {' '.join(f'{k}={v}' for k, v in env.items())} {time.monotonic() - began:.0f} s", flush=True)
    last = [l for l in out.splitlines() if l.strip()][-1:] or [""]
    return f"{'ok  ' if not miss else 'FAIL'} {name} {' '.join(f'{k}={v}' for k, v in env.items())}: {miss or last[0][:220]}", bool(miss)
with ThreadPoolExecutor(N) as ex:   # the longest run is started first; the lines come out in the order of the table above
    started = {key(j): ex.submit(one, j) for j in sorted(RUNS, key=lambda j: -SECONDS.get(key(j), 0))}
    res = [started[key(j)].result() for j in RUNS]
for line, _ in res: print(line)
bad = sum(b for _, b in res); print(f"closed page: {len(res) - bad} of {len(res)} runs give the numbers of the page"); sys.exit(bool(bad))
