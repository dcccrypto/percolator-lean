#!/bin/bash
# Test-only one-check mutants of BufferTranche v5 (lane lean-buffertranche-fix5, council lean-buffertranche-r4): each removes or
# weakens ONE check, so the named row must go RED (local simnet only, never deployed). m = btranche-e2e.ts, f3 = findings3, f4 = findings4.
#  Bt5NoLock       JuniorWithdraw ignores the gate with real stakers (no 1088)   -> m K2.*, f3 r1-1 / r2-1R2, f4 r4-2.locked-with-staker
#  Bt5NoLegs       the gate reads only open interest                            -> m K2.* (a dead leg can still be charged)
#  Bt5WdFinal      the gate treats WINDDOWN as final                            -> f3 v4W.junior-locked-in-winddown
#  Bt5NoCushion    a flat-market junior release may break the cushion           -> f4 r4-5.cut-keeps-cushion
#  Bt5InitStrict   Init accepts exitMode 1 again                                -> f4 r4-1.strict-init-refused
#  Bt5StrictGate   CompleteExit refuses while the market is OPEN (the v4 veto)  -> f4 r4-1.exit-with-griefer-leg
#  Bt5NoNotice     a flat-market release with stakers needs no notice           -> f4 r4-5.instant-cut-refused
#  Bt5NoFree       the junior stays locked while OPEN even with no real staker  -> f4 r4-2.free-without-staker
#  Bt5NoKept       senior deposits check the cushion against jv, not juniorKept -> f4 r4-5.deposit-vs-kept
#  Bt5NoMinJunior  DepositSenior ignores minJunior                              -> f4 r4-5.min-junior
#  Bt5JcFloor      the jclaim cut rounds down again (v4)                        -> f4 r4-7.jclaim-ceil
#  Bt5NoDeadSweep  the dead shares' value stays stranded at FINAL               -> f4 r4-7.dead-shares-to-junior
#  Bt5NoExpiry     a matured ticket never expires                               -> f3 r1-2.held-senior-ticket-cannot-fire
#  Bt5NoDeficit    senior deposits accepted during a senior deficit             -> f3 r1-3.newcomer-cannot-capture-restoration
#  Bt5NoProgPin    Init does not check imProg / launcherProg against pins       -> f3 r1-4.cfg-over-fake-im-and-launcher-refused
#  Bt5NoCanon      InitPins takes any bump                                      -> f3 r1-4.pins-singleton
#  Bt5NoClaimCap   the exit cap is the value at request (v2)                    -> f3 r1-3.restoration-while-pending-reaches-leaver
# Usage: ./make-variants-btranche-v5.sh [names...]   (build/btranche5_<name>.so, logs/elf-btranche-variants-v5.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt5NoLock', [("    SolanaM.require ((← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES) BErr.juniorLocked\n","    pure ()  -- (mutant: junior gate not checked)\n")])
variant('Bt5NoLegs', [("      (← loadU64 mData MktOff.rawBasisLong) (← loadU64 mData MktOff.rawBasisShort) (← loadU64 mData MktOff.activeLegs)\n","      0 0 0\n")])
variant('Bt5WdFinal', [("    return gateCode true (← loadU8 mData MktOff.status) (← loadU64 mData MktOff.oiLong)","    let st0 ← loadU8 mData MktOff.status\n    return gateCode true (if st0 == STATUS_WINDDOWN then STATUS_RESOLVED else st0) (← loadU64 mData MktOff.oiLong)")])
variant('Bt5NoCushion', [("    requireRatio jv' (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.juniorMinBps)\n  -- the announced amount","    pure ()  -- (mutant: cushion not kept)\n  -- the announced amount")])
variant('Bt5InitStrict', [("  SolanaM.require (exitMode == 0) BErr.badParams\n","  SolanaM.require (exitMode <= 1) BErr.badParams\n"),
  ("  storeU64 cData CfgOff.exitMode 0\n","  storeU64 cData CfgOff.exitMode (← loadU64 ix.ptr 32)\n")])
variant('Bt5StrictGate', [("  let accs ← stackAlloc 112\n  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec\n  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint\n  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg\n  storeU64 accs 96 destTok\n  storeU64 accs 104 owner\n  checkIm accs progId\n  checkRecv rec_ cfg progId\n",
  "  SolanaM.require ((← marketGate pool mkt) != GATE_OPEN) BErr.seniorLocked  -- (mutant: the v4 strict gate on every cfg)\n  let accs ← stackAlloc 112\n  storeU64 accs 0 cfg;       storeU64 accs 8 staging;   storeU64 accs 16 tranchePda; storeU64 accs 24 imRec\n  storeU64 accs 32 pool;     storeU64 accs 40 dex;      storeU64 accs 48 mkt;        storeU64 accs 56 mint\n  storeU64 accs 64 dexVault; storeU64 accs 72 tokProg;  storeU64 accs 80 imProg;     storeU64 accs 88 percProg\n  storeU64 accs 96 destTok\n  storeU64 accs 104 owner\n  checkIm accs progId\n  checkRecv rec_ cfg progId\n")])
variant('Bt5NoNotice', [("    SolanaM.require (amount <= jp && (← getSlot) >= (← loadU64 cData CfgOff.jUnlock)) BErr.noticeRequired\n","    pure ()  -- (mutant: no notice needed)\n")])
variant('Bt5NoFree', [("  if gate == GATE_OPEN then\n    SolanaM.require ((← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES) BErr.juniorLocked\n","  SolanaM.require (gate != GATE_OPEN) BErr.juniorLocked  -- (mutant: v4 lock even with no real staker)\n")])
variant('Bt5NoKept', [("  let jkeep ← juniorKept cData\n","  let jkeep ← loadU64 cData CfgOff.jv  -- (mutant: announced release ignored)\n")])
variant('Bt5NoMinJunior', [("    SolanaM.require (jkeep >= (← loadU64 ix.ptr 17)) BErr.juniorBelowMin\n","    pure ()  -- (mutant: minJunior ignored)\n")])
variant('Bt5JcFloor', [("  let jcOut ← mulDiv64Ceil amount jclaim jv\n","  let jcOut ← mulDiv64 amount jclaim jv\n")])
variant('Bt5NoDeadSweep', [("  if gate == GATE_FINAL && !real then\n","  if false then  -- (mutant: dead shares' value stays stranded)\n")])
variant('Bt5NoExpiry', [("  requireTicketLive cData (← loadU64 rData RecOff.unlock)\n","  SolanaM.require ((← getSlot) >= (← loadU64 rData RecOff.unlock)) BErr.timerActive\n")])
variant('Bt5NoDeficit', [("      SolanaM.require (claim <= sv) BErr.deficitOpen\n","      -- (mutant: deficit not checked)\n")])
variant('Bt5NoProgPin', [("  requireKeyEq (d + PinsOff.imProg) (AccountView.keyPtr imProg) BErr.progMismatch\n  requireKeyEq (d + PinsOff.launcherProg) (AccountView.keyPtr lProg) BErr.progMismatch\n","  -- (mutant: IM / launcher not pinned)\n")])
variant('Bt5NoCanon', [("  SolanaM.require (bump == (← requireCanonicalPins pins progId)) BErr.badPins\n","  -- (mutant: any bump)\n"),
  ("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n  let _ ← requireCanonicalPins pins progId\n","  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n")])
variant('Bt5NoClaimCap', [("  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.claim) ss\n","  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.sv) ss\n")])
PY
ALL="Bt5NoLock Bt5NoLegs Bt5WdFinal Bt5NoCushion Bt5InitStrict Bt5StrictGate Bt5NoNotice Bt5NoFree Bt5NoKept Bt5NoMinJunior Bt5JcFloor Bt5NoDeadSweep Bt5NoExpiry Bt5NoDeficit Bt5NoProgPin Bt5NoCanon Bt5NoClaimCap"
: > logs/elf-btranche-variants-v5.log
for v in ${@:-$ALL}; do
  n=btranche5_$(echo ${v#Bt5} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|sha|^[0-9a-f]{64}" >> logs/elf-btranche-variants-v5.log
done
grep -c "refinement   : CERTIFIED" logs/elf-btranche-variants-v5.log
for v in ${@:-$ALL}; do shasum -a 256 build/btranche5_$(echo ${v#Bt5} | tr A-Z a-z).so; done
