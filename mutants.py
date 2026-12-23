"""mutants.py list | apply ID DIR : one-line mutants of the step change (exact text, must match once)."""
import sys, json
S = "Percolator/Core/SimpleOps.lean"; A = "Percolator/OracleAdapter.lean"
M = {
 'M1': (A, 'if slots == 0 || dt == 0 then return size', 'if slots == slots then return size', 'premium decay ignored'),
 'M2': (A, 'mulDiv64 size (2 * slots - dt) (2 * slots)', 'mulDiv64 size (slots - dt) slots', 'premium at the end of the wait, not its average'),
 'M3': (A, 'if avg > dead then avg - dead else 0', 'avg', 'deadband ignored'),
 'M4': (A, 'let raw  := if above then mag + base else', 'let raw  := if above then mag else', 'base rate ignored above the mark'),
 'M5': (A, 'if above || base >= mag then 0 else 1', 'if above then 0 else 1', 'base rate does not flip the payer'),
 'M6': (A, 'if above || base >= mag then 0 else 1', 'if above || base >= mag then 1 else 0', 'wrong payer'),
 'M7': (A, 'if raw < cap then raw else cap', 'raw', 'no cap per 8 h'),
 'M8': (A, 'let halfK ← checkedMul64 (if funds then maxAllowed / 2 else 0) K_SCALE', 'let halfK ← checkedMul64 (if funds then maxAllowed else 0) K_SCALE', 'funding may take the whole step'),
 'M9': (A, 'fundBps != 0 && maxAllowed >= 2', 'maxAllowed >= 2', 'the off switch is ignored'),
 'M10': (A, 'maxAllowed - (fundK + (K_SCALE - 1)) / K_SCALE', 'maxAllowed - fundK / K_SCALE', 'room rounded up'),
 'M11': (A, 'let room := maxAllowed - (fundK + (K_SCALE - 1)) / K_SCALE', 'let room := maxAllowed', 'price step ignores the funding'),
 'M12': (A, 'let funds := !isEmpty && cfg != 0', 'let funds := cfg != 0', 'empty market charged'),
 'M13': (A, 'let stored := if prem == 0 then PREM_ZERO else prem', 'let stored := prem', 'a zero premium word read as a large negative premium'),
 'M14': (A, 'else (if oldP - feedPrice < room then feedPrice else oldP - room)', 'else feedPrice', 'falling price does not leave room'),
 'M15': (A, 'let dt := if curSlot > lastSlot then curSlot - lastSlot else 0\n  let halfK', 'let dt : UInt64 := if curSlot > lastSlot then 1 else 0\n  let halfK', 'one slot charged for the whole wait'),
 'M16': (A, 'if funds then maxAllowed / 2 else 0', 'if funds && feedPrice != oldP then maxAllowed / 2 else 0', 'nothing charged at an unchanged price (the defect)'),
 'M17': (A, 'crankStepAndFunding oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem curSlot', 'crankStepAndFunding oldP feedPrice rawMaxMove rawFundBps mktFundCfg (if feedPrice >= oldP then PREM_ZERO + 500 else PREM_ZERO - 500) curSlot', 'the last tick chooses the payer (the defect)'),
 'M18': (A, 'let dt := if dt0 < SLOTS_PER_8H * 10 then dt0 else SLOTS_PER_8H * 10', 'let dt := dt0', 'no limit on the wait'),
}
def line(d, i):
    f, a, b, _ = M[i]; s = open(f"{d}/{f}", encoding="utf-8").read(); assert s.count(a) == 1, (i, s.count(a)); return s, s[:s.index(a)].count("\n") + 1
if sys.argv[1] == "list": print(json.dumps(list(M)))
elif sys.argv[1] == "check":
    for i in M: print(i, f"{M[i][0]}:{line(sys.argv[2], i)[1]}", M[i][3], sep="\t")
else:
    i, d = sys.argv[2:4]; f, a, b, w = M[i]; s, n = line(d, i); open(f"{d}/{f}", "w", encoding="utf-8").write(s.replace(a, b)); print(f"{i} {f}:{n} {w}")
