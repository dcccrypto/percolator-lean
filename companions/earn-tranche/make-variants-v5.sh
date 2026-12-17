#!/bin/bash
# Test-only one-check mutants of Companions/EarnTranche.lean (v5, lane lean-earn-fix4) for fail-first (RED) evidence; never
# deployed outside the local simnet. Each removes or changes ONE check / rule; the row it must turn RED is named.
# Kept from v4 (rows in e2e/tranche-e2e.ts, tranche-findings-e2e.ts):
#  stub         = RequestExit not dispatched: main C0 / X*, r4 K1 RED
#  nocover      = no junior-cover check on senior deposits: main D0 / D3 RED
#  nodelay      = CompleteExit without the batch unlock check: main X3 / findings F2.complete-before-unlock RED
#  badwaterfall = junior exit value = whole NAV at RequestExit: r4 M1.junior-request-no-transfer RED
#  noimpaired   = deposits / cancels accepted while NAV < claim: r4 K2b.impaired-cancel-refused-1006 RED
#  fullbump     = v1 bump (bps of the WHOLE gain): main E1 / findings F4 RED
#  nogate       = no deposit gate near the batch unlock: findings F2.deposit-at-maturity-refused RED
#  exactsupply  = v1 exact supply check: findings F1 RED
#  nopins       = InitTranche without the pins check: findings F6 RED
#  noeligible   = CompleteExit without the batch-eligibility check: findings F2.late-ticket-not-eligible RED
# v5 (council lean-earn-r4), rows in e2e/tranche-r4-e2e.ts (and the property e2e tranche-prop-e2e.ts):
#  inclass      = the tickets' PV shares counted in the class NAV (v4, r4 #3): r4 J / M / K no-transfer rows RED
#  nowindow     = LaunchBatch at any slot (r4 #4): r4 G1b.launch-outside-window-refused-1107 RED
#  cancelqueued = CancelExit of a ticket queued in the open batch: r4 N1b.cancel-queued-refused-1108 RED
#  strangerpays = anyone may complete any ticket (r4 #5 / r3 #2): r4 S1b / Z3b RED
#  fullqueue    = LaunchBatch queues the whole receipt - 1 (r2 #3): r4 G2b.batch-queues-only-ticket-shares RED
#  claimprice   = a senior request priced at the claim C even while impaired (loss path, R6): r4 K1 RED
#  strangerlow  = a stranger may complete at a snapshot below the request value (v5a, r3 #2): r4 L4b RED
#  nosynccancel = CancelExit without the Sync first (r4 #5): r4 Y3.cancel-after-unsynced-gain-no-transfer RED
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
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
variant('NoCover', [("    SolanaM.require (vj >= need) TErr.coverViolated\n", "    -- (mutant: junior cover check removed)\n")])
variant('NoDelay', [("  SolanaM.require (slot >= (← loadU64 cData CfgOff.batchUnlock)) TErr.delayActive\n", "  -- (mutant: batch unlock check removed)\n")])
variant('BadWaterfall', [("  let vj := navPre - vs\n", "  let vj := navPre -- (mutant: junior = whole NAV)\n")])
variant('NoImpaired', [("  SolanaM.require (navPre >= claim) TErr.impaired\n", "  -- (mutant: impaired check removed)\n")])
variant('FullBump', [("  let bump  ← bumpU gain hw claim bps ss sd 0\n",
                      "  let bump  ← if ss == 0 then pure 0 else mulDiv64 gain bps BPS_DEN -- (mutant: v1 bump)\n")])
variant('NoGate', [("    SolanaM.require ((← checkedAdd64 slot lockup) < (← loadU64 cData CfgOff.batchUnlock)) TErr.depositWindow\n", "    let _ := lockup -- (mutant: deposit gate removed)\n")])
variant('ExactSupply', [("  SolanaM.require (live <= (← loadU64 cData sharesOff)) TErr.supplyMismatch\n", "  SolanaM.require (live == (← loadU64 cData sharesOff) || (← loadU64 cData sharesOff) == 0) TErr.supplyMismatch -- (mutant: v1 exact supply)\n")])
variant('NoPins', [("  checkPins pins percProg pvProg progId\n", "  -- (mutant: pins check removed)\n")])
variant('NoEligible', [("  SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.batchLaunchSeq)) TErr.notEligible\n", "  -- (mutant: eligibility check removed)\n")])
variant('InClass', [("    navU recSh (← loadU64 cData CfgOff.tktPv) cap totSh\n", "    navU recSh 0 cap totSh -- (mutant: ticket PV shares in the class NAV)\n")])
variant('NoWindow', [("  SolanaM.require (every > 0 && slot % every < (← loadU64 cData CfgOff.launchWindow)) TErr.launchWindow\n", "  let _ := every -- (mutant: launch at any slot)\n")])
variant('CancelQueued', [("    SolanaM.require ((← loadU64 t TktOff.ticketNo) > (← loadU64 cData CfgOff.batchLaunchSeq)) TErr.notCancelable\n", "    pure () -- (mutant: cancel while queued)\n")])
variant('StrangerPays', [("  if !(strangerMayPayU snap live capLim x b reqV) then\n", "  if false then -- (mutant: anyone completes)\n")])
variant('StrangerLow', [("  if !(strangerMayPayU snap live capLim x b reqV) then\n", "  if !(strangerMayPayU snap live capLim x b 0) then -- (mutant: v5a, no request-value floor)\n")])
variant('FullQueue', [("  let req := if tkt < recSh then tkt else recSh - 1\n", "  let req := recSh - 1 -- (mutant: whole receipt queued)\n")])
variant('ClaimPrice', [("  let vs := if navPre < claim1 then navPre else claim1\n", "  let vs := claim1 -- (mutant: senior exit at the claim)\n")])
variant('NoSyncCancel', [("  syncCfg cData navPre\n  let b ← loadU64 t TktOff.pvShares\n", "  let b ← loadU64 t TktOff.pvShares -- (mutant: no Sync before the cancel)\n")])
PY
for v in ${@:-Stub NoCover NoDelay BadWaterfall NoImpaired FullBump NoGate ExactSupply NoPins NoEligible InClass NoWindow CancelQueued StrangerPays StrangerLow FullQueue ClaimPrice NoSyncCancel}; do
  lake build Companions.Variants.$v 2>&1 | grep -E "error" -A6 || true
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/tranche_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "refinement|error|violation" || true
done
shasum -a 256 build/tranche_*.so
