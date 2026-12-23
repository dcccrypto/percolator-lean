"""mutants.py list | apply ID DIR : one-line mutants of the step change (exact text, must match once)."""
import sys, json
S = "Percolator/Core/SimpleOps.lean"; A = "Percolator/OracleAdapter.lean"
M = {
 'H1': (S, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN\n    let maxAllowed ← mulDiv64 oldPrice rawMaxMove moveDen', 'BPS_DEN\n    let maxAllowed ← mulDiv64 oldPrice (if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove) moveDen', 'Core halves whole bps again (the defect)'),
 'H2': (S, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'BPS_DEN', 'Core: no half step'),
 'H3': (S, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 3 * BPS_DEN else BPS_DEN', 'Core: a third of the step'),
 'H4': (S, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'if curSlot == lastSlot + 1 && rawMaxMove > 0 then 2 * BPS_DEN else BPS_DEN', 'Core: 1 bps halved too'),
 'H5': (S, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'if curSlot == lastSlot + 2 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'Core: half step two slots later'),
 'H6': (S, 'SolanaM.require (diff <= maxAllowed) PErr.oracleClamp', 'SolanaM.require (diff <= maxAllowed + 1) PErr.oracleClamp', 'Core: one atom over the step allowed'),
 'B1': (A, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN\n  let maxAllowed ← mulDiv64 oldP rawMaxMove moveDen', 'BPS_DEN\n  let maxAllowed ← mulDiv64 oldP (if curSlot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove) moveDen', 'adapter halves whole bps again (the defect)'),
 'B2': (A, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'BPS_DEN', 'adapter: no half step'),
 'B3': (A, 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN', 'if curSlot == lastSlot + 1 && rawMaxMove > 1 then 3 * BPS_DEN else BPS_DEN', 'adapter: a third of the step'),
 'B4': (A, 'SolanaM.require (feedPrice == oldP || maxAllowed != 0 || !refusesStuck oldP rawMaxMove maxStale) PErr.oracleClamp', 'SolanaM.require (feedPrice == oldP || maxAllowed == maxAllowed || !refusesStuck oldP rawMaxMove maxStale) PErr.oracleClamp', 'adapter: a crank without room renews the slot (the stuck mark)'),
 'B5': (A, 'SolanaM.require (feedPrice == oldP || maxAllowed != 0 || !refusesStuck oldP rawMaxMove maxStale) PErr.oracleClamp', 'SolanaM.require (maxAllowed != 0 || !refusesStuck oldP rawMaxMove maxStale) PErr.oracleClamp', 'adapter: an unchanged price is refused when there is no room'),
 "B6": (A, "let maxAllowed ← mulDiv64 oldP rawMaxMove moveDen", "let maxAllowed ← mulDiv64 oldP rawMaxMove (2 * moveDen)", "adapter: half the allowed step everywhere (council #406 F5)"),
 "S1": (A, "maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN", "maxStale >= 2", "adapter: every frozen mark is refused (council #405 F1)"),
 "S2": (A, "maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN", "(oldP + 1) * rawMaxMove >= BPS_DEN", "adapter: refused also with maxStaleness 1"),
 "S3": (A, "maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN", "maxStale >= 2 && oldP * rawMaxMove >= BPS_DEN", "adapter: the first frozen price is confirmed (the stuck mark)"),
 "S4": (A, "maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN", "maxStale >= 2 && (oldP + 1) * rawMaxMove > BPS_DEN", "adapter: exact boundary lost"),
 "S5": (A, "maxStale >= 2 && (oldP + 1) * rawMaxMove >= BPS_DEN", "maxStale >= 2 && (oldP + 2) * rawMaxMove >= BPS_DEN", "adapter: two frozen prices refused"),
 "S6": (A, "isEmpty (← loadU64 mData MktOff.maxStaleness)", "isEmpty", "adapter: staleness limit not read"),
}
def line(d, i):
    f, a, b, _ = M[i]; s = open(f"{d}/{f}", encoding="utf-8").read(); assert s.count(a) == 1, (i, s.count(a)); return s, s[:s.index(a)].count("\n") + 1
if sys.argv[1] == "list": print(json.dumps(list(M)))
elif sys.argv[1] == "check":
    for i in M: print(i, f"{M[i][0]}:{line(sys.argv[2], i)[1]}", M[i][3], sep="\t")
else:
    i, d = sys.argv[2:4]; f, a, b, w = M[i]; s, n = line(d, i); open(f"{d}/{f}", "w", encoding="utf-8").write(s.replace(a, b)); print(f"{i} {f}:{n} {w}")
