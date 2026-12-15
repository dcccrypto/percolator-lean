#!/bin/bash
# Test-only one-check mutants of Companions/EarnTranche.lean (v4) for fail-first (RED) evidence; never deployed outside
# the local simnet. Each removes ONE check / rule; the row it must turn RED is named.
#  stub         = RequestExit not dispatched (op 3 -> invalidInstruction): every exit row (main e2e C0, X*) RED
#  nocover      = no junior-cover check on senior deposits: main D0 / D3 RED
#  nodelay      = CompleteExit without the batch unlock check: main X3 / findings F2.complete-before-unlock RED (PV's 514)
#  badwaterfall = junior value = whole NAV at RequestExit: main X0 (junior exit at value 0) RED
#  noimpaired   = deposits accepted while NAV < claim: main W4 RED
#  fullbump     = v1 bump (bps of the WHOLE gain, dead + pending shares count as holders): main E1 / findings F4 RED
#  nogate       = no deposit gate near the batch unlock: findings F2.deposit-at-maturity-refused RED (council #2)
#  exactsupply  = v1 exact supply check (supply == ledger): findings F1 RED (council #1)
#  nopins       = InitTranche without the pins check: main S0.init-before-pins / findings F6 RED (council #6)
#  noeligible   = CompleteExit without the batch-eligibility check: findings F2.late-ticket-not-eligible RED (council #5)
# r2 (council lean-earn-r2) mutants, rows in e2e/tranche-r2-e2e.ts:
#  liveburn     = v2 burn sized at the LIVE price, no paid>=target check: G1/G2/B1 paid-in-full RED (r2 veto #1)
#  pendbump     = v2 bump guard: pending ticket shares count as free seniors: B1.no-bump-all-ticketed, B2 RED (r2 #2)
#  nosnapcap    = ticket target not capped at the batch-launch class share: L2.upside-frozen-at-launch RED (r2 #1)
#  fullqueue    = v2 batch request = whole receipt - 1: Q1.batch-request-sized-to-tickets RED (r2 #3)
#  nopartialsig = partial CompleteExit without the owner signature: P1.partial-needs-owner RED (r2 #5)
# r3 (council lean-earn-r3) mutants, rows in e2e/tranche-r3-e2e.ts (and tranche-gate-e2e.ts for nopartial):
#  nocancelburn   = senior cancel re-mints all `s` shares (v3): C1.free-senior-keeps-full-bump, C1.canceller-not-above-claim RED (r3 #1)
#  nosig          = CompleteExit never needs the owner signature: L3.outsider-cannot-settle-below-claim, P1.partial-needs-owner RED (r3 #2)
#  nozero         = a 0 target is paid (and the ticket closed) for 0: W.zero-target-not-closed-by-* RED (r3 #2)
#  qfull          = the batch request is sized from the sum of the claims (v3): W.batch-request-sized-to-live-value RED (r3 #3)
#  nopartialguard = a partial that would burn every share closes the ticket short (v3): U1.partial-never-closes-ticket-short RED (r3 #7)
#  nopartial      = maxPay ignored (no partial completion): gate row GT.owner-partial RED (r3 #4)
#  deltacharge  = senior class charged the PV delta (incl. forfeit), not the target: G1.class-charged-target, G1.stayer-not-diluted RED (r2 #1)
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
variant('FullBump', [("  let bump  ← bumpU gain hw claim bps ss sd pend\n",
                      "  let bump  ← if ss == 0 then pure 0 else mulDiv64 gain bps BPS_DEN -- (mutant: v1 bump)\n")])
variant('NoGate', [("    SolanaM.require ((← checkedAdd64 slot lockup) < (← loadU64 cData CfgOff.batchUnlock)) TErr.depositWindow\n", "    let _ := lockup -- (mutant: deposit gate removed)\n")])
variant('ExactSupply', [("  SolanaM.require (live <= (← loadU64 cData sharesOff)) TErr.supplyMismatch\n", "  SolanaM.require (live == (← loadU64 cData sharesOff) || (← loadU64 cData sharesOff) == 0) TErr.supplyMismatch -- (mutant: v1 exact supply)\n")])
variant('NoPins', [("  checkPins pins percProg pvProg progId\n", "  -- (mutant: pins check removed)\n")])
variant('LiveBurn', [("burnU snap pay totSh cap pend exitCap", "burnU false pay totSh cap pend exitCap"),
                      ("  SolanaM.require (paid >= pay && paid <= pay + slack1 + slack2) TErr.navMismatch\n", "  SolanaM.require (paid <= pay + slack1 + slack2) TErr.navMismatch -- (mutant: v2 live burn)\n")])
variant('PendBump', [("  let bump  ← bumpU gain hw claim bps ss sd pend\n", "  let bump  ← bumpU gain hw claim bps ss sd 0 -- (mutant: pending counts as free)\n")])
variant('NoSnapCap', [("  let target ← targetU q s sx vx sS sV\n", "  let target ← targetU q s sx vx sx vx -- (mutant: no launch cap)\n")])
variant('FullQueue', [("  let req ← batchReqU qLive totSh cap open_ recSh\n", "  let req := recSh - 1 -- (mutant: v2 whole-receipt request)\n")])
variant('NoPartialSig', [("  if needsOwnerU q target maxPay then SolanaM.require", "  if target < q then SolanaM.require")])
variant('DeltaCharge', [("  if cls == 0 then storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim pay)\n", "  if cls == 0 then storeU64 cData CfgOff.seniorClaim (← checkedSub64 claim delta) -- (mutant: charge delta)\n")])
variant('NoCancelBurn', [("      let m ← cancelMintU s q sx (← loadU64 cData CfgOff.seniorClaim)\n", "      let m := s -- (mutant: v3 1:1 re-mint)\n")])
variant('NoSig', [("  if needsOwnerU q target maxPay then SolanaM.require", "  if false then SolanaM.require")])
variant('NoZero', [("  SolanaM.require (pay > 0) TErr.exitTooSmall\n", "  -- (mutant: a 0 target is paid)\n")])
variant('QFull', [("  let req ← batchReqU qLive totSh cap open_ recSh\n", "  let req ← batchReqU (← loadU64 cData CfgOff.openClaim) totSh cap open_ recSh -- (mutant: v3 sizing from the claims)\n")])
variant('NoPartialGuard', [("  SolanaM.require (!part || used < s) TErr.badParams\n", "  let used := if used < s then used else s -- (mutant: v3 partial may burn every share)\n")])
variant('NoPartial', [("  let part := maxPay > 0 && maxPay < target\n", "  let part := false -- (mutant: maxPay ignored)\n")])
variant('NoEligible', [("  SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.batchLaunchSeq)) TErr.notEligible\n", "  -- (mutant: eligibility check removed)\n")])
PY
for v in ${@:-Stub NoCover NoDelay BadWaterfall NoImpaired FullBump NoGate ExactSupply NoPins NoEligible LiveBurn PendBump NoSnapCap FullQueue NoPartialSig DeltaCharge NoCancelBurn NoSig NoZero QFull NoPartialGuard NoPartial}; do
  lake build Companions.Variants.$v 2>&1 | grep -E "error" -A6 || true
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/tranche_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "refinement|error|violation" || true
done
shasum -a 256 build/*.so
