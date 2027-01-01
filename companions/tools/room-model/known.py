"""The attacks of docs/closed-dex.md on every variant. First a fill of both sides to SIZE of the pool each (his choice), then the scene. Lost by the pool at the lowest, %."""
from push import *
import scenes
def sides(r, size, n=2):
    v = start(r); L, S = rich(v, 0, n), rich(v, 0, n); put = won(v, 0)
    if r.direct is not None:
        for a, b in zip(L, S): v.cross(a, b, size * v.E / n)
    for _ in range(80):
        t = 0
        for xs, s in ((L, 1), (S, -1)):
            for x in xs: t += v.open(x, s, max(0.0, size * v.E / n - abs(x.q) * v.P))
        if t < 1: break
    return v, L, S, put, v.E
def a_turn(r, size, top):
    v, L, S, put, s0 = sides(r, size, 1); run_to(v, top)
    for x in L: v.close(x)
    k = 0
    while v.P > top / 50 and k < 3000 and abs(v.pos()) * v.P > 1e-6 * v.E: v.move(top / 50); k += 1
    return (1 - v.low / s0) * 100, won(v, put) / s0 * 100
def a_swing(r, size, run, PA, PB, RE):
    v, L, S, put, s0 = sides(r, size); k = 0; stop = False
    def leave(m):
        for x in S:
            if m <= 0: break
            m -= v.close(x, m / v.P) * v.P
    while v.P < run and v.side(-1) > 0 and k < 4000:
        if abs(v.pos()) * v.P < 1e-6 * v.E:
            if not v.loss * 5 >= v.E and not stop: leave(PA * v.E)
            elif v.side(-1) * v.P / v.E >= RE: stop = True; leave(PB * v.side(-1) * v.P)
        v.move(run); k += 1
    return (1 - v.low / s0) * 100, won(v, put) / s0 * 100
def a_top(r, size, run, parts):
    """orders-sides.ts: the price runs, then the losing side leaves in parts while it goes on"""
    v, L, S, put, s0 = sides(r, size); run_to(v, run)
    for _ in range(parts * 2):
        for x in S: v.close(x, abs(x.q) / 3 if parts > 1 else None)
        for _ in range(6): v.move(v.P * 1.08)
    return (1 - v.low / s0) * 100, won(v, put) / s0 * 100
if __name__ == "__main__":
    Z = (.2, .3, .4, .49, 1.0)
    print(f"{'':62s}{'turn (2b)':>16s}{'swing (2c)':>16s}{'top (2a)':>16s}   lost / won, % of the pool, best of the settings tried")
    for name, r in V:
        zs = [z for z in Z if z <= .2 or r.net or r.direct_gross is None or r.direct_gross > 1]
        T = max((a_turn(r, z, t) for z in zs for t in (1.2, 1.5, 2.0, 2.5, 4)), key=lambda t: t[1])
        W = max((a_swing(r, z, u, pa, pb, re) for z in zs for u in (10, 100) for pa in (.06, .16, .3) for pb in (.08, .3) for re in (.3, .45)), key=lambda t: t[1])
        O = max((a_top(r, z, u, p) for z in zs for u in (2, 10, 100) for p in (1, 10)), key=lambda t: t[1])
        print(f"{name:62s}" + "".join(f"{a[0]:7.1f} /{a[1]:6.1f} " for a in (T, W, O)))
