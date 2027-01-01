"""The first number: what does a push of the price pay in each variant? One person, all the money, and the size of his position is his choice (SIZES: share of the pool).
Lost by the pool / won by the person after spread and fees, % of the pool's money at the start."""
from scenes import *
V = [("A  today", Rules("A")),
     ("B1 smaller spread for balancing orders (0.3 %), room as today", Rules("B1", spread_bal=.003)),
     ("B2 room by net, a side up to 1.5 x today's", Rules("B2", spread_bal=.003, net=True, gross=1.5)),
     ("B3 room by net, a side up to 2.5 x (half the pool)", Rules("B3", spread_bal=.003, net=True, gross=2.5)),
     ("C1 crossed at 0.1 % each, counted in today's room", Rules("C1", direct=.001)),
     ("C2 crossed at 0.1 % each, outside the room", Rules("C2", direct=.001, direct_gross=None)),
     ("D  B2 and C1 together", Rules("D", spread_bal=.003, net=True, gross=1.5, direct=.001, direct_gross=1.5)),
     ("E  room by net 2 x, what the leaver lent is called back", Rules("E", spread_bal=.003, net=True, gross=2.0, recall=True)),
     ("E0 the same, spread as today, and given back on what is called", Rules("E0", net=True, gross=2.0, recall=True, refund=True))]
SIZES = (.05, .10, .15, .20, .25, .30, .35, .40, .45, .49, .60, 1.0)
P = (.03, .10, .25, .35, .50, 1.0)

def fill(v, x, y, s, size, way):
    """x ends with up to `size` of the pool on side s. way 0: alone; 1: y makes room on the other side, and leaves; 2: the two are crossed, and y leaves"""
    want = lambda z, side: max(0.0, size * v.E - z.q * side * v.P)
    if way == 2: v.cross(*((x, y) if s > 0 else (y, x)), want(x, s))
    if way == 1:
        for _ in range(60):
            if v.open(x, s, want(x, s)) + v.open(y, -s, want(y, -s)) < 1: break
    v.open(x, s, want(x, s)); v.close(y)

def attack(r, x, rounds, size, way, E=50_000.0, down=True):
    v = start(r, E); a, b = rich(v, 0, 1) + rich(v, 0, 1); put = a.cash + b.cash; big = 0
    for _ in range(rounds):
        for to, s, p, q in ((1 + x, 1, a, b), (1.0, -1, b, a)):
            fill(v, p, q, s, size, way); big = max(big, abs(p.q) * v.P / v.E); run_to(v, to); v.close(p); v.close(q)
            if rounds == 1: break
    return (1 - v.E / v.E0) * 100, won(v, put) / v.E0 * 100, size, way, big

def best(r, x, rounds):
    ways = [0] + ([1] if r.net or r.spread_bal is not None else []) + ([2] if r.direct is not None else [])
    return max((attack(r, x, rounds, z, w) for z in SIZES for w in ways), key=lambda t: t[1])

if __name__ == "__main__":
    for rounds in (1, 12):
        print(f"\n{'ONE push, out at the top' if rounds == 1 else 'TWELVE pushes up and back'}\n" + " " * 62 + "".join(f"{x:>+14.0%}" for x in P))
        for name, r in V:
            o = [best(r, x, rounds) for x in P]
            print(f"{name:62s}" + "".join(f"{a[0]:6.1f} /{a[1]:6.1f}" for a in o) + "   naked up to " + ", ".join(f"{a[4]:.2f}" for a in o))
