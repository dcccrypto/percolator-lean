"""Replays real opens and closes (GMX small markets, hourly prices) on a vault of $50,000 under each variant. Windows of 30 days, each from an empty vault.
Sizes as they were, times `scale`. A seat brings 30 % of its position as money. What does not fit is not opened (the trader is told "full")."""
import sys, glob, os, json, bisect, heapq
from vault import *
SL = 0.4   # seconds a slot
def idle(v, secs):
    n = max(0, secs) / SL; v.slot += n; v.loss = max(0.0, v.loss - v.E / 10 * n / DAY)
def load(f, days=180):
    d = json.load(open(f)); sym = os.path.basename(f).split("_")[0]
    c = json.load(open(f"../data/candles_{sym}.json")); c = [(x[0], x[4]) for x in c]; t0 = max(c[0][0], d[-1][0] - days * 86400)
    return [x for x in d if x[0] >= t0], [x for x in c if x[0] >= t0 - 3600]
def replay(r, d, c, scale=1.0, wait=0, E=50_000.0, start=0.0):
    """one window; wait: a crossed order waits so many seconds for an opposite before it goes to the vault"""
    p0 = c[0][1]; v = Vault(r, E); seats = {}; ev = []
    for x in d: ev.append((x[0], 1, x))
    for t, p in c: ev.append((t + 3600, 0, p / p0))
    ev.sort(key=lambda e: (e[0], e[1])); m = dict(ask=0., open=0., paid=0., full=0, n=0, bal=0., cross=0., room=0., roomn=0, rec=0., first=0, dd=0.0); peak = E; now = ev[0][0]; q = []
    def seat(w, s):
        if (w, s) not in seats: seats[w, s] = Seat(w); v.seats.append(seats[w, s])
        return seats[w, s]
    def vault_open(w, s, money):
        if money < 1: return
        x = seat(w, s); paid = x.paid; hold = max(0.0, v.pos() * s) * v.P
        got = v.open(x, s, money); x.cash += got * 0.3; m["open"] += got; m["paid"] += x.paid - paid; m["bal"] += min(got, hold); m["full"] += got < 0.9 * money
    def flush(t):
        while q and q[0][0] + wait <= t: o = q.pop(0); vault_open(o[1], o[2], o[3])
    for t, kind, x in ev:
        flush(t); idle(v, t - now); now = max(now, t)
        if kind == 0:
            k = 0
            while abs(v.P / x - 1) > 1e-9 and k < 400:
                before = v.nrec
                v.move(x); k += 1
            v.src = v.P
            peak = max(peak, v.E); m["dd"] = max(m["dd"], 1 - v.E / peak)
            for key in [a for a, z in seats.items() if z.q == 0]: v.seats.remove(seats.pop(key))
            m["room"] += min(v.room(1), v.room(-1)) + max(v.room(1), v.room(-1)); m["roomn"] += 2; m["big"] = m.get("big", 0) + max(v.room(1), v.room(-1))
            continue
        s = 1 if x[3] else -1
        if x[1] == "increase":
            money = x[4] * scale
            if money < 1: continue
            m["ask"] += money; m["n"] += 1
            if r.direct is not None:
                for o in q:
                    if o[2] == -s and o[1] != x[2] and money > 1:
                        a, b = seat(x[2], s), seat(o[1], -s); pa = a.paid + b.paid
                        g = v.cross(*((a, b) if s > 0 else (b, a)), min(money, o[3])); a.cash += .3 * g; b.cash += .3 * g
                        money -= g; o[3] -= g; m["cross"] += 2 * g; m["open"] += 2 * g; m["paid"] += a.paid + b.paid - pa
                q[:] = [o for o in q if o[3] >= 1]
                if money >= 1: q.append([t, x[2], s, money])
            else: vault_open(x[2], s, money)
            v.keeper()
            continue
        frac = x[5] / max(1, x[5] + x[6])
        for o in q:                                   # he closes what still waits: that order is taken back
            if o[1] == x[2] and o[2] == s: o[3] *= 1 - min(1.0, frac)
        q[:] = [o for o in q if o[3] >= 1]
        if (x[2], s) in seats:
            z = seats[x[2], s]; pass
            v.close(z, abs(z.q) * min(1.0, frac)); v.keeper()
    m.update(E=v.E, spread=v.spread_in, fees=v.fees_in, low=v.low, n21=v.n21, n22=v.n22, n23=v.n23, nrec=v.nrec, rec=v.recalled, buf=v.buffer_paid)
    return m
VAR = [("A  today", Rules("A"), 0), ("B1 balancing orders pay 0.3 %", Rules("B1", spread_bal=.003), 0), ("B2 and room by net, 1.5 x", Rules("B2", spread_bal=.003, net=True, gross=1.5), 0),
       ("C1 crossed if both within 3 s", Rules("C1", direct=.001), 3), ("C1 everybody waits 10 minutes", Rules("C1", direct=.001), 600), ("D  B2 and C1 (3 s)", Rules("D", spread_bal=.003, net=True, gross=1.5, direct=.001, direct_gross=1.5), 3),
       ("E  room by net 2 x, recalled", Rules("E", spread_bal=.003, net=True, gross=2.0, recall=True), 0), ("E0 the same, spread as today", Rules("E0", net=True, gross=2.0, recall=True), 0)]
if __name__ == "__main__":
    scale = float(sys.argv[1]); part = sys.argv[2]; lo, hi = [float(z) for z in sys.argv[3].split("-")]; W = []
    for f in sorted(glob.glob(f"../data/{part}/*.json")):
        d, c = load(f); op = [x for x in d if x[1] == "increase"]; days = (c[-1][0] - c[0][0]) / 86400
        if len(op) < 60 or not lo <= len({(x[2], x[0] // 86400) for x in op}) / days < hi: continue
        for k in range(int(days // 30)):
            a, b = c[0][0] + k * 30 * 86400, c[0][0] + (k + 1) * 30 * 86400; W.append((os.path.basename(f)[:-5], [x for x in d if a <= x[0] < b], [x for x in c if a <= x[0] < b]))
    W = [w for w in W if len(w[1]) > 10 and len(w[2]) > 600]
    print(f"{part}, traders a day {sys.argv[3]}, sizes x{scale}: {len({w[0] for w in W})} markets, {len(W)} months; openings a month {sum(sum(x[1]=='increase' for x in w[1]) for w in W)/len(W):.0f}")
    print(f"{'':34s}{'cost':>7s}{'filled':>8s}{'larger':>8s}{'netted':>8s}{'crossed':>8s} |{'spread':>8s}{'+fees48':>8s}{'trades':>8s}{'vault':>8s}{'s.e.':>6s} |{'worst':>7s}{'5 %':>7s} |{'closed by rule: 21':>19s}{'23':>5s}{'22':>6s}{'recall':>8s}")
    base = None
    for name, r, wait in VAR:
        R = [replay(r, d, c, scale, wait) for _, d, c in W]; n = len(R); S = lambda k: sum(x[k] for x in R); op = S("open") or 1
        res = [(x["E"] + .48 * x["fees"]) / 50000 - 1 for x in R]; mean = sum(res) / n; se = (sum((z - mean) ** 2 for z in res) / n / n) ** .5; u = sorted(res)
        trade = [(x["E"] - 50000 - x["spread"]) / 500 for x in R]
        print(f"{name:34s}{S('paid')/op:7.2%}{op/S('ask'):8.0%}{S('big')/(S('roomn')/2):8.0f}{S('bal')/op:8.0%}{S('cross')/op:8.1%} |{S('spread')/n/500:7.1f}%{S('fees')*.48/n/500:7.1f}%{sum(trade)/n:7.1f}%{mean:8.1%}{se:6.1%} |{u[0]:7.0%}{u[int(.05*n)]:7.0%} |{S('n21'):19d}{S('n23'):5d}{S('n22'):6d}{S('rec')/op:8.1%}")
