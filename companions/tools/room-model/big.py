"""F: a market that has outgrown the vault. As E, but a side may be worth G times today's room, and what a leaver leaves uncovered is called back in the same transaction, so the vault never holds more than today's room.
1 what a push pays (push.py's attacker); 2 what real busy flow gets. Args: what (push|flow), scale, lo, hi, part"""
import sys, multiprocessing as mp
import push, grow
from vault import Rules
def F(g, now=True): return Rules(f"F{g}", net=True, gross=g, recall=True, refund=True, at_once=now, line=None if g <= 2 else .25 * g)
R = [("A  today", Rules("A")), ("E  2 x", F(2, False)), ("F  2 x, at once", F(2)), ("F  5 x", F(5)), ("F  10 x", F(10)), ("F  25 x", F(25)), ("F  5 x, called back by the keeper", F(5, False)), ("F  10 x, called back by the keeper", F(10, False)),
     ("F  4 x by the keeper, lines at 1 (= file four)", Rules("F4", net=True, gross=4, recall=True, refund=True, line=1.0, hold=1.0))]
push.SIZES = (.1, .15, .2, .3, .39, .49, .7, .95, 1.5, 1.9, 4.9)
def one(a): i, x, n = a; return push.best(R[i][1], x, n)
def flow(a):
    i, part, lo, hi, scale = a; grow.Rules = lambda *b, **k: R[i][1]; return [grow.run("E", d, c, scale, 0, 0, .003) for d, c in grow.windows(part, lo, hi)]
if __name__ == "__main__":
    with mp.Pool(3) as p:
        if sys.argv[1] == "push":
            J = [(i, x, n) for i in range(len(R)) for n in (1, 12) for x in (.03, .1, .25, .5)]; o = dict(zip(J, p.map(one, J, 1))); print("won by one person, % of the vault, at +3, +10, +25, +50 %: one push | twelve")
            for i, (n, _) in enumerate(R): print(f"{n:38s}" + " ".join(f"{o[i, x, 1][1]:5.1f}" for x in (.03, .1, .25, .5)) + "  | " + " ".join(f"{o[i, x, 12][1]:5.1f}" for x in (.03, .1, .25, .5)))
        else:
            sc, lo, hi, part = float(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]), sys.argv[5]; o = p.map(flow, [(i, part, lo, hi, sc) for i in range(len(R))], 1); print(f"{lo:g} to {hi:g} traders a day, {len(o[0])} months, sizes x{sc:g}")
            for (n, _), ms in zip(R, o):
                S = lambda k: sum(m[k] for m in ms); print(f"{n:38s} filled {S('open')/S('ask'):4.0%}  cost {S('paid')/max(1,S('open')):.2%}  called back {S('rec')/max(1,S('open')):5.1%}  creator {sum(m['E']/5e4-1 for m in ms)/len(ms):6.1%} a month, worst {min(m['E']/5e4-1 for m in ms):6.1%}  buffer paid {S('buf'):.0f}")
