#!/usr/bin/env python3
"""mutants.py list | mutants.py apply NAME: takes one rule out of Companions/PoolTaken.lean. Each must break the row of e2e/rw/look-doors.ts beside it, or that row proves nothing."""
import sys
P = "Companions/PoolTaken.lean"
M = {
 "live-mark": ("crank-up", "  let px ← takenPx s q\n  if px == 0", "  storeU64 s TkOff.mark (← loadU64 mData MktOff.markPrice)\n  let px ← takenPx s q\n  if px == 0"),
 "no-room": ("room-is-kept-for-the-first", "  storeU64 cData w (← checkedAdd64 (← loadU64 cData w) opens)\n", ""),
 "opens-later": ("then-the-sale-opens-nothing", "if opens == 0 then 2 else 4", "if opens == 0 then 0 else 4"),
 "money-leaves": ("money-out", "  SolanaM.require ((← takenOpen s now) == 0) OErr.busy\n\n", "\n"),
 "any-slot": ("not-with-two-slots-later", "  SolanaM.require (seen == t + TAKE_PRICE) OErr.expired\n", "  SolanaM.require (t < seen) OErr.expired\n"),
}
if sys.argv[1] == "list":
    for k, v in M.items(): print(k, v[0])
else:
    s = open(P).read(); _, a, b = M[sys.argv[2]]
    if s.count(a) != 1: sys.exit(f"{sys.argv[2]}: {s.count(a)} places")
    open(P, "w").write(s.replace(a, b))
