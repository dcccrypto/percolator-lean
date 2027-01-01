"""One guard of the end of a market taken out of Launcher.lean, by name: `python3 mutants-end.py M1`. The row of marketend.ts that has to go red: the workflow."""
import sys
W = '  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch\n'
R = '  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.badSplitPda\n'
S = '  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_RESOLVED) LErr.notEnded\n'
B = '  checkBufPool pool mkt cData mData\n'
P = '  SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == 0) LErr.payFirst\n'
M = {
 'M1': ('  let keeps ← loadU8 cData CfgOff.keepsAtEnd\n', '  let keeps : UInt8 := 0\n'),
 'M2': ('  keepAsked ix.ptr ix.len kAmt\n', ''),
 'M3': ('  if len != InitIx.sizeKeeps then return 0\n  SolanaM.require ((← loadU64 ixPtr InitIx.keepsAtEnd) == 1) LErr.badParams\n  return 1\n', '  return 1\n'),
 'M4': (W + R + S, R + S),
 'M5': (P, ''),
 'M6': (S, ''),
 'M7': (B + P, P),
 'M8': ('    else requireKeyEq keyPtr (rData + RecOff.keptAt) LErr.badDestination\n', ''),
 'M9': ('  requireKeyEq (AccountView.keyPtr keptTok) (AccountView.dataPtr mrec + RecOff.keptAt) LErr.badDestination\n', ''),
 'M10': (R + S, S),
 'M11': ('  if (← loadU8 mData MktOff.status) != STATUS_RESOLVED then return 0\n', ''),
 'M12': ('  if !(← namesClock mData) then return 0\n', ''),
}
p = 'Companions/Launcher.lean'
s = open(p).read()
old, new = M[sys.argv[1]]
assert s.count(old) == 1, (sys.argv[1], s.count(old))
if '--line' in sys.argv:
    # the line of the first thing taken out, for mutants.tsv
    keep = 0
    while keep < len(old) and keep < len(new) and old[keep] == new[keep]: keep += 1
    print(sys.argv[1], s[:s.index(old) + keep].count('\n') + 1)
else:
    open(p, 'w').write(s.replace(old, new))
