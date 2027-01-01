"""A market that grows up (Khubair, 1 Jan 05:33Z): the creator's vault first, traders against each other when there is enough going on, the vault alone again when it dries up.
Real opens and closes of small GMX markets on a vault of $50,000, as in flow.py. Ways:
  A      today: what does not fit is refused
  L      A with a waiting line: who does not fit may wait; he gets the room that somebody else leaves, at the price of then. Needs no new program
  G      the book opens by itself when a side of the vault is full: who waits there is matched with the next trader of the other side, both at the next price, `f` each to the vault; or takes the place of
         one who leaves. What is matched above the vault's room is called back when its partner leaves and nobody waits
  M      a book that opens by a count (GATE traders a day over the last week, both sides at least a fifth): everybody crosses there first, half of the people wait up to an hour for it; then the vault. Same call-back
phi: the share of people who wait at all; T: how long."""
import sys, glob, os
from flow import *
import multiprocessing as mp
def waits(w, phi): return (w * 2654435761 % 2 ** 32) / 2 ** 32 < phi
def run(mode, d, c, scale, T, phi, f, gate=0, E=50_000.0):
    r = Rules(mode, direct=f, direct_gross=2.0, recall=mode in "GM") if mode[0] != "E" else Rules(mode, direct=f, direct_gross=2.0, net=True, gross=2.0, recall=True, refund=True, spread_bal=dict(E=None, Es=.006, EG=None)[mode]); book = "G" if mode == "EG" else mode
    v = Vault(r, E); seats, line = {}, []; p0 = c[0][1]
    ev = sorted([(x[0], 1, i, x) for i, x in enumerate(d)] + [(t + 3600, 0, 0, p / p0) for t, p in c], key=lambda e: e[:3]); now = ev[0][0]; m = dict(ask=0., open=0., paid=0., match=0., hand=0., vault=0., wait=0., full=0., hrs=0, on=0, dd=0.); peak = E; days = []
    def seat(w, s):
        if (w, s) not in seats: seats[w, s] = Seat(w); v.seats.append(seats[w, s])
        return seats[w, s]
    def byvault(w, s, money):
        if money < 1: return 0
        x = seat(w, s); p = x.paid; g = v.open(x, s, money); x.cash += .3 * g; m["open"] += g; m["vault"] += g; m["paid"] += x.paid - p; return g
    def match(w, s, money):
        """the newcomer meets those who wait on the other side"""
        for o in line:
            if o[2] == -s and o[1] != w and money > 1 and o[3] > 1:
                a, b = seat(w, s), seat(o[1], -s); p = a.paid + b.paid; g = v.cross(*((a, b) if s > 0 else (b, a)), min(money, o[3]))
                a.cash += .3 * g; b.cash += .3 * g; money -= g; o[3] -= g; m["match"] += 2 * g; m["open"] += 2 * g; m["paid"] += a.paid + b.paid - p
        return money
    def serve():
        """room that came back goes to the line, first come first served"""
        for o in line:
            if mode != "M" or o[4]:
                if o[3] > 1: o[3] -= byvault(o[1], o[2], o[3])
        line[:] = [o for o in line if o[3] > 1]
    def book_on(t):
        if mode != "M": return book == "G"
        w = [x for x in days if x[0] > t - 7 * 86400]; n = len({(x[1], x[0] // 86400) for x in w}) / 7; l = sum(x[3] for x in w if x[2] > 0); a = sum(x[3] for x in w) or 1
        return n >= gate and .2 <= l / a <= .8
    on = book == "G"
    for t, kind, _, x in ev:
        for o in [o for o in line if o[0] + T <= t]:
            line.remove(o)
            if mode == "M" and not o[4]: byvault(o[1], o[2], o[3])     # he waited for a partner; now the vault
        idle(v, t - now); now = max(now, t)
        if kind == 0:
            k = 0
            while abs(v.P / x - 1) > 1e-9 and k < 400: v.move(x); k += 1
            v.src = v.P; peak = max(peak, v.E); m["dd"] = max(m["dd"], 1 - v.E / peak); serve(); m["hrs"] += 1; on = book_on(t); m["on"] += on
            a_, b_ = v.side(1), v.side(-1); m["both"] = m.get("both", 0) + min(a_, b_) * v.P; m["oi"] = m.get("oi", 0) + max(a_, b_) * v.P; m["net"] = m.get("net", 0) + abs(a_ - b_) * v.P / v.E
            n = v.room0(); m["full"] += min(v.room(1), v.room(-1)) < .1 * n
            for key in [a for a, z in seats.items() if z.q == 0]: v.seats.remove(seats.pop(key))
            continue
        s = 1 if x[3] else -1; w = x[2]
        if x[1] == "increase":
            money = x[4] * scale
            if money < 1: continue
            m["ask"] += money; days.append((t, w, s, money))
            if book in "GM" and on: money = match(w, s, money)
            if mode == "M" and on and waits(w, .5): line.append([t, w, s, money, False]); continue
            money -= byvault(w, s, money)
            if mode not in ("A", "E", "Es") and money > 1 and waits(w, phi): line.append([t, w, s, money, True]); m["wait"] += money
        else:
            frac = min(1.0, x[5] / max(1, x[5] + x[6]))
            for o in line:
                if o[1] == w and o[2] == s: o[3] *= 1 - frac
            if (w, s) not in seats: continue
            z = seats[w, s]; q = abs(z.q) * frac
            if book in "GM" and on:                       # somebody who waits on the same side takes his place: the vault holds what it held
                for o in line:
                    g = min(q * v.P, o[3])
                    if o[2] == s and o[1] != w and g > 1 and v.side(s) * v.P > v.room0() * .999:
                        y = seat(o[1], s); dq = g / v.P; z.q -= s * dq; y.q += s * dq; c_ = (f + .001) * g; y.cash += .3 * g - c_; y.paid += c_; v.E += f * g; v.spread_in += f * g; v.fees_in += .001 * g
                        q -= dq; o[3] -= g; m["hand"] += g; m["open"] += g; m["paid"] += c_
            v.close(z, q); serve(); v.keeper()
    m.update(E=v.E, spread=v.spread_in, fees=v.fees_in, rec=v.recalled, buf=v.buffer_paid, n22=v.n22); return m
def windows(part, lo, hi):
    W = []
    for f in sorted(glob.glob(f"../data/{part}/*.json")):
        d, c = load(f); days = (c[-1][0] - c[0][0]) / 86400
        for k in range(int(days // 30)):
            a, b = c[0][0] + k * 30 * 86400, c[0][0] + (k + 1) * 30 * 86400; x = [y for y in d if a <= y[0] < b]; n = len({(y[2], y[0] // 86400) for y in x if y[1] == "increase"}) / 30
            if lo <= n < hi and len(x) > 10: W.append((x, [y for y in c if a <= y[0] < b]))
    return W
WAYS = [("A  today", "A", 0, 0, .003, 0), ("E  room grows with the other side, spread as today", "E", 0, 0, .003, 0), ("E  the same, who balances pays 0.6 %", "Es", 0, 0, .003, 0), ("E+G and a book when even that is full (1 day)", "EG", 86400, .33, .003, 0), ("L  waiting line: a third of the people, 1 hour", "L", 3600, .33, .003, 0), ("L  waiting line: a third, 1 day", "L", 86400, .33, .003, 0),
        ("G  book when full: a third, 1 hour, 0.3 % each", "G", 3600, .33, .003, 0), ("G  a third, 1 day, 0.3 %", "G", 86400, .33, .003, 0), 
        ("M  book from 5 traders a day, 0.3 %", "M", 3600, .33, .003, 5), ("M  book from 2 traders a day, 0.3 %", "M", 3600, .33, .003, 2)]
def job(a): i, part, lo, hi, scale = a; n, mode, T, phi, f, g = WAYS[i]; return [run(mode, d, c, scale, T, phi, f, g) for d, c in windows(part, lo, hi)]
if __name__ == "__main__":
    J = [("gmx", 0, 1.5), ("gmx", 1.5, 5), ("gmx", 5, 15), ("busy", 15, 99)]; scale = float(sys.argv[1]) if len(sys.argv) > 1 else .25
    with mp.Pool(3) as p: R = p.map(job, [(i, *j, scale) for j in J for i in range(len(WAYS))], chunksize=1)
    for k, j in enumerate(J):
        X = R[k * len(WAYS):(k + 1) * len(WAYS)]; n = len(X[0])
        if not n: continue
        print(f"\n{j[1]:g} to {j[2]:g} traders a day ({n} months), sizes x{scale:g}: a side of the vault is full {sum(x['full'] for x in X[0]) / sum(x['hrs'] for x in X[0]):.0%} of the time\n{'':50s} filled   cost | vault   match  place | creator: spread  all in | called back | worst month | trader against trader | vault's own position")
        for (name, *_), Y in zip(WAYS, X):
            S = lambda k: sum(y[k] for y in Y); op = S("open") or 1; res = sorted((y["E"] + .48 * y["fees"]) / 500 - 100 for y in Y)
            print(f"{name:50s}{op / S('ask'):6.0%}{S('paid') / op:7.2%} |{S('vault') / op:6.0%}{S('match') / op:7.1%}{S('hand') / op:7.1%} |{S('spread') / n / 500:14.1f}%{sum(res) / n:8.1f}% |{S('rec') / op:10.1%}  |{res[0]:9.1f} %  |{S('both') / max(1, S('oi')):12.0%}{S('net') / S('hrs'):20.1%}")
