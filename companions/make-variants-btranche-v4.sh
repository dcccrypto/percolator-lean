#!/bin/bash
# Test-only one-check mutants of BufferTranche v4 (lane lean-buffertranche-design): each removes ONE check, so the named row must go
# RED (local simnet only, never deployed elsewhere). Row ids: m = btranche-e2e.ts, f3 = btranche-findings3-e2e.ts.
#  Bt4NoLock        JuniorWithdraw ignores the gate (no 1088)                -> m K2.junior-withdraw-open-refused; f3 r1-1, r2-1*, r3-1, v4W
#  Bt4NoLegs        the gate reads only open interest (not raw basis / legs) -> m K2.* (a dead leg with oi 0 can still be charged)
#  Bt4WdFinal       the gate treats WINDDOWN as final                        -> f3 v4W.junior-locked-in-winddown
#  Bt4NoCushion     a flat-market junior withdrawal may break the cushion    -> m K4.junior-withdraw-breaks-cushion
#  Bt4NoStrict      strict cfgs complete staker exits on an open market      -> f3 r2-1A.strict-refused-1089, r3-1.fresh-senior-*
#  Bt4NoExpiry      a matured ticket never expires                           -> f3 r1-2.held-senior-ticket-cannot-fire; m X4.held-ticket-expired
#  Bt4NoDeficit     senior deposits accepted during a senior deficit         -> f3 r1-3.newcomer-cannot-capture-restoration; m L5.*
#  Bt4NoProgPin     Init does not check imProg / launcherProg against pins   -> f3 r1-4.cfg-over-fake-im-and-launcher-refused
#  Bt4NoCanon       InitPins takes any bump                                  -> f3 r1-4.pins-singleton
#  Bt4NoClaimCap    the exit cap is the value at request (v2)                -> f3 r1-3.restoration-while-pending-reaches-leaver
# Usage: ./make-variants-btranche-v4.sh [names...]   (build/btranche4_<name>.so, logs/elf-btranche-variants-v4.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt4NoLock', [("  SolanaM.require (gate != GATE_OPEN) BErr.juniorLocked\n","  -- (mutant: junior gate not checked)\n")])
variant('Bt4NoLegs', [("      (← loadU64 mData MktOff.rawBasisLong) (← loadU64 mData MktOff.rawBasisShort) (← loadU64 mData MktOff.activeLegs)\n","      0 0 0\n")])
variant('Bt4WdFinal', [("    return gateCode true (← loadU8 mData MktOff.status) (← loadU64 mData MktOff.oiLong)","    let st0 ← loadU8 mData MktOff.status\n    return gateCode true (if st0 == STATUS_WINDDOWN then STATUS_RESOLVED else st0) (← loadU64 mData MktOff.oiLong)")])
variant('Bt4NoCushion', [("    requireRatio jv' (← loadU64 cData CfgOff.sv) (← loadU64 cData CfgOff.juniorMinBps)\n","    pure ()  -- (mutant: cushion not kept)\n")])
variant('Bt4NoStrict', [("    SolanaM.require ((← marketGate pool mkt) != GATE_OPEN) BErr.seniorLocked\n","    pure ()  -- (mutant: strict mode ignored)\n")])
variant('Bt4NoExpiry', [("  requireTicketLive cData (← loadU64 rData RecOff.unlock)\n","  SolanaM.require ((← getSlot) >= (← loadU64 rData RecOff.unlock)) BErr.timerActive\n")])
variant('Bt4NoDeficit', [("      SolanaM.require (claim <= sv) BErr.deficitOpen\n","      -- (mutant: deficit not checked)\n")])
variant('Bt4NoProgPin', [("  requireKeyEq (d + PinsOff.imProg) (AccountView.keyPtr imProg) BErr.progMismatch\n  requireKeyEq (d + PinsOff.launcherProg) (AccountView.keyPtr lProg) BErr.progMismatch\n","  -- (mutant: IM / launcher not pinned)\n")])
variant('Bt4NoCanon', [("  SolanaM.require (bump == (← requireCanonicalPins pins progId)) BErr.badPins\n","  -- (mutant: any bump)\n"),
  ("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n  let _ ← requireCanonicalPins pins progId\n","  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n")])
variant('Bt4NoClaimCap', [("  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.claim) ss\n","  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.sv) ss\n")])
PY
ALL="Bt4NoLock Bt4NoLegs Bt4WdFinal Bt4NoCushion Bt4NoStrict Bt4NoExpiry Bt4NoDeficit Bt4NoProgPin Bt4NoCanon Bt4NoClaimCap"
: > logs/elf-btranche-variants-v4.log
for v in ${@:-$ALL}; do
  n=btranche4_$(echo ${v#Bt4} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|sha|^[0-9a-f]{64}" >> logs/elf-btranche-variants-v4.log
done
grep -c "refinement   : CERTIFIED" logs/elf-btranche-variants-v4.log
for v in ${@:-$ALL}; do shasum -a 256 build/btranche4_$(echo ${v#Bt4} | tr A-Z a-z).so; done
