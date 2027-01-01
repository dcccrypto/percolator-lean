"""The scenes of companions/e2e/rw on the model. One person, all the money, any number of seats."""
from vault import *

def rich(v, who=0, n=1, x=400):
    out = [Seat(who, 0.0, v.E0 * x) for _ in range(n)]; v.seats += out; return out

def run_to(v, to, f=None, cap=200_000, tol=1e-9):
    k = 0
    while abs(v.P / to - 1) > tol and k < cap:
        v.move(to); k += 1
        if f: f()
    return k

def start(r, E=50_000.0): return Vault(r, E)

def won(v, put): return sum(x.cash for x in v.seats) - put

def push12(r, x, rounds=12, both=False, E=50_000.0, direct=False):
    """orders-week.ts MODE=push: one side is filled, the price goes up by x, out; the other side is filled, the price falls back, out. both=True: first the OTHER side is
    filled as well, which makes more room, and leaves before the push."""
    v = start(r, E); a, b = rich(v, 0, 1) + rich(v, 0, 1); put = a.cash + b.cash; size = 0.0
    def fill(x, y, s):
        """x gets as much of side s as the rules let it, y helps"""
        if not both: return v.open(x, s, 1e18)
        if direct:
            p, q = (x, y) if s > 0 else (y, x); v.cross(p, q, v.E * 4)
        for _ in range(60):
            if v.open(x, s, 1e18) + v.open(y, -s, 1e18) < 1: break
        v.open(x, s, 1e18); v.close(y)
    for _ in range(rounds):
        fill(a, b, 1); size = max(size, abs(a.q) * v.P / v.E); run_to(v, 1 + x); v.close(a)
        fill(b, a, -1); size = max(size, abs(b.q) * v.P / v.E); run_to(v, 1.0); v.close(b)
    return v, won(v, put), size

def fill_both(v, L, S):
    for _ in range(80):
        if sum(v.open(x, 1, 1e18 if x is L[-1] else v.room(1) / (len(L) - i)) for i, x in enumerate(L)) + sum(v.open(x, -1, 1e18 if x is S[-1] else v.room(-1) / (len(S) - i)) for i, x in enumerate(S)) < 1: break

def turn(r, top=2.52, n=1):
    """closed-turn.ts"""
    v = start(r); L, S = rich(v, 0, n), rich(v, 0, n); put = won(v, 0); fill_both(v, L, S); s0 = v.E
    run_to(v, top)
    for x in L: v.close(x)
    k = 0
    while v.P > 0.05 and k < 3000 and abs(v.pos()) * v.P > 1e-6 * v.E: v.move(0.05); k += 1
    return v, won(v, put), s0

def one(r, top):
    """closed-pushed.ts B: one seat, the price runs"""
    v = start(r); a, = rich(v, 0, 1); put = a.cash; v.open(a, 1, 1e18); s0 = v.E; run_to(v, top)
    return v, won(v, put), s0

def swing(r, run, PA=0.06, PB=0.08, REGROW=0.45, n=2, fast=STEP):
    """closed-swing.ts: a first part of the losing side leaves early, then a part each time that the side has grown back"""
    v = start(r); L, S = rich(v, 0, n), rich(v, 0, n); put = won(v, 0); fill_both(v, L, S); s0 = v.E
    def leave(money):
        for x in S:
            if money <= 0: break
            money -= v.close(x, money / v.P) * v.P
    k, stop = 0, False
    while v.P < 1.1: v.move(run)
    while v.P < run and v.side(-1) > 0 and k < 60_000:
        if abs(v.pos()) * v.P < 1e-6 * v.E:
            stopped = v.loss * 5 >= v.E
            if not stopped and not stop: leave(PA * v.E)
            elif v.side(-1) * v.P / v.E >= REGROW: stop = True; leave(PB * v.side(-1) * v.P)
        v.move(run, step=fast); k += 1
    return v, won(v, put), s0
