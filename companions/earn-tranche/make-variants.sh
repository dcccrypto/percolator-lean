#!/bin/bash
# Test-only one-check mutants of Companions/EarnTranche.lean (v2) for fail-first (RED) evidence; never deployed outside
# the local simnet. Each removes ONE check / rule; the row it must turn RED is named.
#  stub         = RequestExit not dispatched (op 3 -> invalidInstruction): every exit row (main e2e C0, X*) RED
#  nocover      = no junior-cover check on senior deposits: main D0 / D3 RED
#  nodelay      = CompleteExit without the batch unlock check: main X3 / findings F2.complete-before-unlock RED (PV's 514)
#  badwaterfall = junior value = whole NAV at RequestExit: main X0 (junior exit at value 0) RED
#  noimpaired   = deposits accepted while NAV < claim: main W4 RED
#  fullbump     = v1 bump (bps of the WHOLE gain, dead shares count as holders): main E1 / findings F4 RED
#  nogate       = no deposit gate near the batch unlock: findings F2.deposit-at-maturity-refused RED (council #2)
#  exactsupply  = v1 exact supply check (supply == ledger): findings F1 RED (council #1)
#  nopins       = InitTranche without the pins check: main S0.init-before-pins / findings F6 RED (council #6)
#  noeligible   = CompleteExit without the batch-eligibility check: findings F2.late-ticket-not-eligible RED (council #5)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
rm -f Companions/Variants/*.lean
python3 - <<'PY'
src=open('Companions/EarnTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.EarnTranche',f'namespace Companions.Variants.{name}').replace('end Companions.EarnTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:70], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Stub', [("  else if op == 3 then handleRequestExit input\n", "  -- (stub: RequestExit not implemented)\n")])
variant('NoCover', [("    SolanaM.require (vjFree >= need) TErr.coverViolated\n    pure m\n", "    pure m -- (mutant: junior cover check removed)\n")])
variant('NoDelay', [("  SolanaM.require (slot >= (← loadU64 cData CfgOff.batchUnlock)) TErr.delayActive\n", "  -- (mutant: batch unlock check removed)\n")])
variant('BadWaterfall', [("  let vj := navPre - vs\n  let sx :=", "  let vj := navPre -- (mutant: junior = whole NAV)\n  let sx :=")])
variant('NoImpaired', [("  SolanaM.require (navPre >= claim) TErr.impaired\n", "")])
variant('FullBump', [("  let bump  ← if ss <= sd || hw == 0 || gain == 0 then pure 0 else do\n    let pr ← mulDiv64 gain claim hw\n    mulDiv64 pr bps BPS_DEN\n",
                      "  let bump  ← if ss == 0 then pure 0 else mulDiv64 gain bps BPS_DEN -- (mutant: v1 bump)\n")])
variant('NoGate', [("    SolanaM.require ((← checkedAdd64 slot lockup) < (← loadU64 cData CfgOff.batchUnlock)) TErr.depositWindow\n", "    let _ := lockup -- (mutant: deposit gate removed)\n")])
variant('ExactSupply', [("  SolanaM.require (live <= (← loadU64 cData sharesOff)) TErr.supplyMismatch\n", "  SolanaM.require (live == (← loadU64 cData sharesOff) || (← loadU64 cData sharesOff) == 0) TErr.supplyMismatch -- (mutant: v1 exact supply)\n")])
variant('NoPins', [("  checkPins pins percProg pvProg progId\n", "  -- (mutant: pins check removed)\n")])
variant('NoEligible', [("  SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.batchLaunchSeq)) TErr.notEligible\n", "  -- (mutant: eligibility check removed)\n")])
PY
for v in ${@:-Stub NoCover NoDelay BadWaterfall NoImpaired FullBump NoGate ExactSupply NoPins NoEligible}; do
  lake build Companions.Variants.$v 2>&1 | grep -E "error" -A6 || true
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/tranche_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "refinement|error|violation" || true
done
shasum -a 256 build/*.so
