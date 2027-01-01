"""Variant A of the model against what was measured on the real programs (docs/pool-orders.md, docs/closed-dex.md)."""
from scenes import *
A = Rules(); bad = 0
def row(name, real, got, tol):
    global bad; ok = abs(real - got) <= tol; bad += not ok
    print(f"{'ok  ' if ok else 'OFF '} {name:58s} programs {real:6.1f} %   model {got:6.1f} %")
for x, left in ((.10, 46218), (.25, 45657), (.50, 45362), (1.0, 41746)):
    v, w, s = push12(A, x); row(f"price up {x:.0%} and back, 12 times", 100 - left / 500, 100 - v.E / v.E0 * 100, 1.5)
for x, real in ((.10, 2), (.50, 10), (100, 17)):
    v, w, s0 = one(A, 1 + x); row(f"one full side, price +{x:.0%}", real, (1 - v.low / s0) * 100, 1.0)
v, w, s0 = one(A, 15); row("one seat, price to 15 times", 16.5, (1 - v.low / s0) * 100, 1.0)
v, w, s0 = turn(A); row("both sides, x2.5, winners leave, price falls", 16.8, (1 - v.low / s0) * 100, 1.0)
for run, real in ((100, 17.0), (300, 17.1), (1000, 17.1)):
    v, w, s0 = swing(A, run); row(f"both sides, losers leave in parts, x{run}", real, (1 - v.low / s0) * 100, 1.0)
print("calibration:", "ALL WITHIN LIMITS" if not bad else f"{bad} off")
