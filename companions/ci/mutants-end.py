"""One guard of the end of a market taken out of Launcher.lean, by name: `python3 mutants-end.py M1`. `row`: the row of marketend.ts that has to go red."""
import sys
A = '  verifyBufPoolPda (rData + RecOff.market) (← loadU64 cData CfgOff.bufCooldown) (← loadU64 cData CfgOff.bufDelay)\n    (← loadU8 pData PoolOff.bump) (cData + CfgOff.insModuleProg) (AccountView.keyPtr pool)\n'
M = {
 'M1': (A, '  return ()\n'),
 'M2': ('  keepAsked ix.ptr ix.len kAmt\n', ''),
 'M3': ('  if len != InitIx.sizeKeeps then return 0\n  SolanaM.require ((← loadU64 ixPtr InitIx.keepsAtEnd) == 1) LErr.badParams\n  return 1\n', '  return 1\n'),
 'M4': ('  if (← loadU64 mData MktOff.marketId) != (← loadU64 rData RecOff.marketId) then return 0\n  return 1\n', '  return 1\n'),
 'M5': ('    SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == 0) LErr.payFirst\n', ''),
 'M6': ('    SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_RESOLVED) LErr.notEnded\n', ''),
 'M7': ('    SolanaM.require (shares == 0) LErr.mktMismatch\n', ''),
 'M8': ('    else requireKeyEq keyPtr (rData + RecOff.keptAt) LErr.badDestination\n', ''),
 'M9': ('  requireKeyEq (AccountView.keyPtr keptTok) (AccountView.dataPtr mrec + RecOff.keptAt) LErr.badDestination\n', ''),
 'M10': ('    requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.badSplitPda\n', ''),
 'M11': ('  if (← loadU8 mData MktOff.status) != STATUS_RESOLVED then return 0\n  return bAmt\n', '  return bAmt\n'),
 'M12': ('  if !(← pubkeyEq (mData + MktOff.dex) (cData + CfgOff.dex)) then return 0\n', ''),
}
old, new = M[sys.argv[1]]
p = 'Companions/Launcher.lean'
s = open(p).read()
assert s.count(old) == 1, (sys.argv[1], s.count(old))
open(p, 'w').write(s.replace(old, new))
