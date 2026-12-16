#!/bin/bash
# Test-only one-check mutants of the v3 checks (council lean-buffertranche-r2 fixes) in Companions/BufferTranche.lean: each removes ONE
# check, so the matching btranche-findings2-e2e.ts row must go RED (local simnet only, never deployed elsewhere).
#  Bt3NoNet       CompleteExit pays on the gross senior value              -> A.fresh-senior-ticket-pays-net-of-pending-loss, S4
#  Bt3NoJrNet     JuniorRequest checks amount/cushion on gross values        -> A.fresh-junior-ticket-takes-nothing, R2.*
#  Bt3NoJcNet     JuniorComplete pays and checks the cushion on gross values -> J.held-junior-ticket-after-loss-*
#  Bt3NoCount     the sweep need not hold all Market.activeLegs              -> S1.incomplete-sweep-refused
#  Bt3NoOwner     a sweep account need not be owned by the pinned Core       -> S2b.forged-portfolio-substituted-refused
#  Bt3NoLossPend  senior deposits taken while the pending loss reaches seniors -> S3.deposit-under-pending-senior-loss-refused
#  Bt3NoOracle    exits complete on a stale oracle                           -> T1.stale-oracle-complete-refused
#  Bt3NoCanon     InitPins takes any bump                                    -> B.second-pins-by-authority-refused
#  Bt3NoJFill     a junior deposit does not fill the junior deficit          -> P.*
#  Bt3NoClaimCap  the exit cap is the value at request (v2)                  -> C4.restoration-while-pending-reaches-leaver
#  Bt3NoDeficit   senior deposits accepted during a senior deficit           -> D.deposit-refused-by-deficit-rule-exactly
# Usage: ./make-variants-btranche-v3.sh [names...]   (build/btranche3_<name>.so, logs/elf-btranche-variants-v3.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt3NoNet', [("  let live ← mulDiv64 x svN ss\n","  let live ← mulDiv64 x (sv + 0 * svN) ss\n")])
variant('Bt3NoJrNet', [("  SolanaM.require (amount <= jvN) BErr.insufficient\n  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then\n    requireRatio (jvN - amount) svN (← loadU64 cData CfgOff.juniorMinBps)",
  "  let jvG ← loadU64 cData CfgOff.jv\n  SolanaM.require (amount <= jvG + 0 * jvN) BErr.insufficient\n  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then\n    requireRatio (jvG - amount) ((← loadU64 cData CfgOff.sv) + 0 * svN) (← loadU64 cData CfgOff.juniorMinBps)")])
variant('Bt3NoJcNet', [("  let outVal := if pend <= jvN then pend else jvN\n  let jv' := jv - outVal\n  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then\n    requireRatio (jvN - outVal) svN (← loadU64 cData CfgOff.juniorMinBps)",
  "  let outVal := if pend <= jv + 0 * jvN then pend else jv\n  let jv' := jv - outVal\n  if (← loadU64 cData CfgOff.seniorShares) > DEAD_SHARES then\n    requireRatio (jv - outVal) ((← loadU64 cData CfgOff.sv) + 0 * svN) (← loadU64 cData CfgOff.juniorMinBps)")])
variant('Bt3NoCount', [("  SolanaM.require ((← loadU64 ctx 0) == (← loadU64 mData MktOff.activeLegs)) BErr.sweepIncomplete\n","  -- (mutant: sweep count not checked)\n")])
variant('Bt3NoOwner', [("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cur) (cData + CfgOff.percProg)) BErr.badPortfolio\n","  -- (mutant: sweep owner not checked)\n")])
variant('Bt3NoLossPend', [("  SolanaM.require (svN == sv') BErr.lossPending\n","  -- (mutant: pending loss not checked)\n")])
variant('Bt3NoOracle', [("    SolanaM.require (age <= (← loadU64 mData MktOff.maxStaleness)) BErr.staleOracle\n","    SolanaM.require (age + 0 <= age + (← loadU64 mData MktOff.maxStaleness)) BErr.staleOracle\n")])
variant('Bt3NoCanon', [("  SolanaM.require (bump == (← requireCanonicalPins pins progId)) BErr.badPins\n","  -- (mutant: any bump)\n"),
  ("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n  let _ ← requireCanonicalPins pins progId\n","  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pins) progId) BErr.badPins\n")])
variant('Bt3NoJFill', [("  storeU64 cData CfgOff.jclaim (if jc >= jv' then jc else jv')\n","  storeU64 cData CfgOff.jclaim (← checkedAdd64 jc credit)\n")])
variant('Bt3NoClaimCap', [("  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.claim) ss\n","  let cap ← mulDiv64 shares (← loadU64 cData CfgOff.sv) ss\n")])
variant('Bt3NoDeficit', [("      SolanaM.require (claim <= sv) BErr.deficitOpen\n","      -- (mutant: deficit not checked)\n")])
PY
ALL="Bt3NoNet Bt3NoJrNet Bt3NoJcNet Bt3NoCount Bt3NoOwner Bt3NoLossPend Bt3NoOracle Bt3NoCanon Bt3NoJFill Bt3NoClaimCap Bt3NoDeficit"
: > logs/elf-btranche-variants-v3.log
for v in ${@:-$ALL}; do
  n=btranche3_$(echo ${v#Bt3} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|sha|^[0-9a-f]{64}" >> logs/elf-btranche-variants-v3.log
done
grep -c "refinement   : CERTIFIED" logs/elf-btranche-variants-v3.log
for v in ${@:-$ALL}; do shasum -a 256 build/btranche3_$(echo ${v#Bt3} | tr A-Z a-z).so; done
