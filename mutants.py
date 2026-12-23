"""mutants.py list | apply ID DIR : one-line mutants of the funding change (exact text, must match once)."""
import sys, json
S = "Percolator/Core/SimpleOps.lean"; A = "Percolator/OracleAdapter.lean"
M = {
 "C1": (S, "let fundK    ← loadU64 ix.ptr 10", "let fundRaw ← loadU64 ix.ptr 10; let fundK := fundRaw / 10_000 * 10_000", "Core rounds funding to whole price atoms again"),
 "C2": (S, "else mulDiv64 oldPrice (maxFundE6 * dtCap) FUND_DEN_K", "else mulDiv64 oldPrice (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)", "Core rate cap still in price atoms"),
 "C3": (S, "fundSign <= 1 && fundK <= fundCap", "fundSign <= 1 && fundK <= remBudget", "Core rate cap dropped"),
 "C4": (S, "let remBudget := maxAllowedK - diffK", "let remBudget := maxAllowedK", "Core clamp no longer counts the price move"),
 "C5": (S, "let diffK ← checkedMul64 diff K_SCALE", "let diffK ← checkedMul64 diff 1", "price move not scaled to K units"),
 "C6": (S, "(true, diffK + fundK)", "(true, diffK)", "price up, shorts pay: funding dropped"),
 "C7": (S, "(false, diffK + fundK)", "(false, diffK)", "price down, longs pay: funding dropped"),
 "C8": (S, "else (false, fundK - diffK)", "else (true, fundK - diffK)", "price up, longs pay more than the move: direction wrong"),
 "C9": (S, "(true, diffK - fundK)", "(true, diffK)", "price up, longs pay less than the move: funding dropped"),
 "C10": (S, "(false, diffK - fundK)", "(false, diffK)", "price down, shorts pay less than the move: funding dropped"),
 "C11": (S, "else (true, fundK - diffK)", "else (false, fundK - diffK)", "price down, shorts pay more than the move: direction wrong"),
 "C12": (S, "(fundSign != 0, fundK)", "(fundSign == 0, fundK)", "flat price: direction wrong"),
 "C13": (S, "let maxAllowedK ← checkedMul64 maxAllowed K_SCALE", "let maxAllowedK ← checkedMul64 maxAllowed (K_SCALE * 2)", "largest move doubled for funding"),
 "A1": (A, "let rawF ← mulDiv64 oldP (fundBps * K_SCALE) BPS_DEN", "let rawF ← mulDiv64 oldP fundBps BPS_DEN", "adapter still sends price atoms"),
 "A2": (A, "else mulDiv64 oldP (maxFundE6 * dtCap) FUND_DEN_K", "else mulDiv64 oldP (maxFundE6 * dtCap) (POS_SCALE * SLOTS_PER_8H)", "adapter rate cap still in price atoms"),
 "A3": (A, "let remBudgetK ← checkedMul64 remBudget K_SCALE", "let remBudgetK ← checkedMul64 remBudget 1", "adapter remaining room still in price atoms"),
 "A4": (A, "let fundCap := if maxFundDelta < remBudgetK then maxFundDelta else remBudgetK", "let fundCap := if maxFundDelta < remBudgetK then maxFundDelta else maxFundDelta", "adapter ignores the remaining room"),
 "A5": (A, "let sign : UInt8 := if oldP > feedPrice then 0 else 1", "let sign : UInt8 := if oldP > feedPrice then 1 else 0", "adapter direction wrong"),
}
def line(d, i):
    f, a, b, _ = M[i]; s = open(f"{d}/{f}", encoding="utf-8").read(); assert s.count(a) == 1, (i, s.count(a)); return s, s[:s.index(a)].count("\n") + 1
if sys.argv[1] == "list": print(json.dumps(list(M)))
elif sys.argv[1] == "check":
    for i in M: print(i, f"{M[i][0]}:{line(sys.argv[2], i)[1]}", M[i][3], sep="\t")
else:
    i, d = sys.argv[2:4]; f, a, b, w = M[i]; s, n = line(d, i); open(f"{d}/{f}", "w", encoding="utf-8").write(s.replace(a, b)); print(f"{i} {f}:{n} {w}")
