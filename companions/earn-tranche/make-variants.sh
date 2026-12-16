#!/bin/bash
# Test-only one-check mutants of the HEAD Companions/EarnTranche.lean (v6e, lane lean-earn-fix6; v6 lane lean-earn-fix5, council r5 G5):
# every guard the v6 handlers rely on, each removed or weakened ONE at a time; the row it must turn RED is named (rows in
# e2e/tranche-r5-e2e.ts unless another file is given). Never deployed outside the local simnet. ELFs: build/t6_<name>.so.
# The v5 set (built from the r5-reviewed source) is make-variants-v5.sh; its .so files stay as the r5 evidence.
# "UNREACH" mutants remove a guard that honest PV / a kernel theorem makes unreachable; they are built and run anyway and
# reported as surviving-by-construction with the reason (they are fail-closed assertions, not behaviour).
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
rm -f Companions/Variants/*.lean
python3 - <<'PY'
src=open('Companions/EarnTranche.lean').read()
V={}
def variant(name, pairs):
    s=src.replace('namespace Companions.EarnTranche',f'namespace Companions.Variants.{name}').replace('end Companions.EarnTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:70], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
# --- kept guards (v4/v5 sites that survive in v6); killing rows in the ported suites (tranche-e2e / findings / r4)
variant('Stub', [("  else if op == 3 then handleRequestExit input\n", "  -- (stub: RequestExit not implemented)\n")])  # V6.X1a
variant('NoCover', [("    SolanaM.require (vj >= need) TErr.coverViolated\n", "    -- (mutant: senior-deposit junior cover removed)\n")])  # main D0/D3
variant('NoDelay', [("  SolanaM.require (slot >= (← loadU64 cData CfgOff.batchUnlock)) TErr.delayActive\n", "  -- (mutant: batch unlock check removed)\n")])  # main X3 / findings F2
variant('NoImpaired', [("  SolanaM.require (navPre >= claim) TErr.impaired\n", "  -- (mutant: impaired check removed)\n")])  # r4 K2 deposit while impaired
variant('NoGate', [("    SolanaM.require ((← checkedAdd64 slot lockup) < (← loadU64 cData CfgOff.batchUnlock)) TErr.depositWindow\n", "    let _ := lockup -- (mutant: deposit gate removed)\n")])  # findings F2
variant('ExactSupply', [("  SolanaM.require (live <= (← loadU64 cData sharesOff)) TErr.supplyMismatch\n", "  SolanaM.require (live == (← loadU64 cData sharesOff) || (← loadU64 cData sharesOff) == 0) TErr.supplyMismatch -- (mutant: v1 exact supply)\n")])  # findings F1
variant('NoPins', [("  checkPins pins percProg pvProg progId\n", "  -- (mutant: pins check removed)\n")])  # findings F6
variant('InClass', [("ancNavU snap recSh (← loadU64 cData CfgOff.tktPv) cap totSh pend ecap", "ancNavU snap recSh 0 cap totSh pend ecap -- (mutant: launched PV shares in the class NAV)")])  # V6.X1b
variant('NoWindow', [("  SolanaM.require (every > 0 && slot % every < (← loadU64 cData CfgOff.launchWindow)) TErr.launchWindow\n", "  let _ := every -- (mutant: launch at any slot)\n")])  # V6.X2a
variant('StrangerPays', [("  if !(strangerMayPayU snap live capLim) then\n", "  if false then -- (mutant: anyone completes, even in a dip)\n")])  # r4 S1b / Z3b
variant('StrangerFull', [("  if !(strangerMayPayU snap live capLim) then\n", "  if !(strangerMayPayU snap live capLim && x == b) then -- (mutant: v5, stranger only in full)\n")])  # V6.EX2
variant('ForfeitClose', [("    SolanaM.require ((← loadU64 rData PercolatorVault.PvRecOff.exitCapPayout) >= live) TErr.forfeitOpen\n", "    let _ := live -- (mutant: v6a, expiry close hands the forfeit back)\n")])  # V6.EX1
variant('ClaimPrice', [("  let vs := if nav < claim then nav else claim\n", "  let vs := claim -- (mutant: senior group launched at the claim even impaired)\n")])  # TL1 / r4 K1
variant('BadWaterfall', [("  let vj := nav - (if nav < claim then nav else claim)\n  let need ← ceilBpsU claim", "  let vj := nav -- (mutant: junior = whole NAV)\n  let need ← ceilBpsU claim")])  # V6.X1b / r4 M1
variant('FullBump', [("  let bump  ← bump6U gain hw claim bps ss sd\n", "  let bump  ← if ss == 0 then pure 0 else mulDiv64 gain bps BPS_DEN -- (mutant: v1 bump)\n")])  # V6.N8
# --- v6 sites
variant('CancelLaunched', [("  SolanaM.require (!(← isLaunched cData t)) TErr.notCancelable\n", "  -- (mutant: cancel a launched ticket)\n")])  # V6.X1c 1108
variant('CancelSameSlot', [("  SolanaM.require ((← getSlot) > (← loadU64 t TktOff.requestSlot)) TErr.notCancelable\n", "  -- (mutant: cancel in the request slot)\n")])  # TA1 1108
variant('CancelNoSkip', [("    SolanaM.require ((← loadU64 t TktOff.ticketNo) <= (← loadU64 cData CfgOff.jSkipSeq)) TErr.notCancelable\n", "    pure () -- (mutant: junior cancel without a skip)\n")])  # V6.X4b 1108
variant('NoReqCover', [("  if cls == 1 then juniorRequestCover cData tokProg n shares\n", "  -- (mutant: no junior cover at the request)\n")])  # V6.X4a 1007
variant('NoLaunchCover', [("  let fullOk := qF > 0 && tF < recSh && navF - (if navF < claim then navF else claim) >= need\n", "  let fullOk := qF > 0 && tF < recSh -- (mutant: no junior cover at the launch)\n"), ("  if l == 0 || q == 0 || tkt' >= recSh || vj2 < need then\n", "  if l == 0 || q == 0 || tkt' >= recSh then\n")])  # V6.X4c
variant('NoGroupOpen', [("  SolanaM.require ((← loadU64 cData CfgOff.grpSRemSh) == 0 && (← loadU64 cData CfgOff.grpJRemSh) == 0) TErr.groupOpen\n", "  -- (mutant: launch over an open group)\n")])  # V6.X2c 1111
variant('NoAlign', [("  SolanaM.require ((← loadU64 cData CfgOff.spotSlot) == slot) TErr.notAligned\n", "  -- (mutant: no spot-aligned sync)\n")])  # V6.X2b 1114
variant('NoPvCheck', [("      SolanaM.require (q > 0 && pend == 0 && rx >= q && sh == rx - q) TErr.pvStateMismatch\n", "      -- (mutant: any receipt deviation reconciled)\n")])  # V6.X3 1109
variant('NoReconcile', [("      SolanaM.require (q > 0 && pend == 0 && rx >= q && sh == rx - q) TErr.pvStateMismatch\n", "      SolanaM.require false TErr.pvStateMismatch -- (mutant: v5, an external settle freezes)\n")])  # V6.OP9a
variant('NoExtComplete', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 0) TErr.extSettled\n  -- the ticket: launched", "  -- (mutant: complete while settled)\n  -- the ticket: launched")])  # V6.OP9b 1110
variant('NoExtLaunch', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 0) TErr.extSettled\n  SolanaM.require ((← loadU64 cData CfgOff.grpSRemSh)", "  -- (mutant: launch while settled)\n  SolanaM.require ((← loadU64 cData CfgOff.grpSRemSh)")])  # V6.N7 1110
variant('NoExtFinal', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 2) TErr.extNotFinal\n", "  -- (mutant: claim before final)\n")])  # V6.OP9c 1112
variant('NoExtClaim', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) != 0) TErr.notExt\n  let slot ← getSlot\n", "  -- (mutant: claim with no settle)\n  let slot ← getSlot\n")])  # V6.N6 1113
variant('NoExtSweep', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 1) TErr.notExt\n  let amt ← tokAmount srcTok\n", "  -- (mutant: sweep with no settle)\n  let amt ← tokAmount srcTok\n")])  # V6.N5 1113
variant('NoMatLaunched', [("  SolanaM.require ((← loadU8 t TktOff.state) == 0) TErr.notEligible\n  SolanaM.require (← isLaunched cData t) TErr.notEligible\n  materialize cData t\n", "  SolanaM.require ((← loadU8 t TktOff.state) == 0) TErr.notEligible\n  materialize cData t -- (mutant: materialize unlaunched)\n")])  # V6.N3 1101
variant('NoMatState', [("  SolanaM.require ((← loadU8 t TktOff.state) == 0) TErr.notEligible\n  SolanaM.require (← isLaunched cData t) TErr.notEligible\n  materialize cData t\n", "  SolanaM.require (← isLaunched cData t) TErr.notEligible\n  materialize cData t -- (mutant: materialize twice)\n")])  # V6.X2e 1101
variant('NoEmptyRefuse', [("    SolanaM.require ((← loadU64 cData CfgOff.pendJ) > 0) TErr.noTickets\n", "    -- (mutant: an empty launch lands)\n")])  # V6.OP9f 1105
variant('InitWindowEq', [("  SolanaM.require (lWindow >= 1 && lWindow < lEvery) TErr.badParams\n", "  SolanaM.require (lWindow >= 1 && lWindow <= lEvery) TErr.badParams -- (mutant: r5 LOW back)\n")])  # V6.N1 1005
variant('InitCashAuth', [("  SolanaM.require ((← loadU8 cd 72) == 0 && (← loadU8 cd 109) == 0 && (← loadU8 cd 129) == 0) TErr.badDestination\n", "  let _ := cd -- (mutant: cash account authorities unchecked)\n")])  # V6.N2 1013
variant('BumpDead', [("  let bump  ← bump6U gain hw claim bps ss sd\n", "  let bump  ← bump6U gain hw claim bps ss 0 -- (mutant: bump with only dead seniors)\n")])  # V6.N9
variant('BumpTwice', [("  let bump  ← bump6U gain hw claim bps ss sd\n", "  let bump  ← bump6U (← mulDiv64 gain (ss - sd) ss) hw claim bps ss sd -- (mutant: v5, dead shares counted twice)\n")])  # V6.N8
variant('SweepFinal', [("  SolanaM.require ((← loadU64 cData CfgOff.extActive) == 1) TErr.notExt\n", "  SolanaM.require ((← loadU64 cData CfgOff.extActive) != 0) TErr.notExt -- (mutant: v6a, sweep after final)\n")])  # V6.OP9g2
variant('DeadlineShort', [("      (← loadU64 cData CfgOff.exitWindow)\n", "      0 -- (mutant: v6a, window = withdrawDelay)\n")])  # V6.OP9g1
variant('NoAncNav', [("ancNavU snap recSh (← loadU64 cData CfgOff.tktPv) cap totSh pend ecap", "ancNavU snap recSh (← loadU64 cData CfgOff.tktPv) cap totSh 0 ecap -- (mutant: v5 NAV, queue not anticipated)")])  # D3a
variant('NoAPay', [("  let aPay := if aEff < amount then aEff else amount\n", "  let aPay := aEff -- (mutant: mint on the whole NAV gain)\n")])  # D3a
variant('NoEscrowPend', [("  let live ← checkedAdd64 (← checkedAdd64 (← checkedAdd64 supply (← loadU64 cData deadOff)) (← loadU64 cData pendOff)) back\n", "  let live ← checkedAdd64 (← checkedAdd64 supply (← loadU64 cData deadOff)) back -- (mutant: escrow not counted)\n")])  # TL1 / V6.X1b
variant('PartialDust', [("  SolanaM.require (x == b || (← mulDiv64 (b - x) cap totSh) > 0) TErr.exitTooSmall\n", "  -- (mutant: partial may leave dust)\n")])  # r2 partial-dust row
variant('NoJPartial', [("  let l ← if fullOk then pure p else if vj > need then mulDiv64 (vj - need) sj vj else pure 0\n", "  let l ← if fullOk then pure p else pure 0 -- (mutant: v6a, all-or-nothing junior group)\n")])  # V6.X5a
variant('DepCoverNoPend', [("    let vj ← if pj > 0 && pj < sj then pure (vj0 - (← mulDiv64 pj vj0 sj)) else pure vj0\n", "    let vj ← pure vj0 -- (mutant: v6a, escrowed juniors ignored)\n")])  # V6.J1a
variant('NoBackCheck', [("  -- v6b: a partially launched junior ticket is materialised by op 11 first (its rest is minted back there)\n  SolanaM.require ((← loadU64 t TktOff.back) == 0) TErr.groupOpen\n  let b ← loadU64 t TktOff.pvShares\n", "  let b ← loadU64 t TktOff.pvShares -- (mutant: complete leaves the rest unminted)\n")])  # V6.X5e
variant('NoBackMint', [("    storeU64 cData CfgOff.jBack (← checkedSub64 (← loadU64 cData CfgOff.jBack) back)\n    storeU64 t TktOff.back 0\n    tokenMintToSigned tokProg shareMint ownerTok pda back TAG_ETRN (AccountView.keyPtr cfg) (← loadU8 cData CfgOff.pdaBump)\n", "    storeU64 t TktOff.back 0 -- (mutant: the rest is not minted back)\n")])  # V6.X5b
variant('NoDustBurn', [("  SolanaM.require (completeGateU snap live capLim (x == b)) TErr.exitTooSmall\n", "  SolanaM.require (expected > 0) TErr.exitTooSmall -- (mutant: v6c gate, dust freezes the batch)\n")])  # V6.DF
# --- v6e (lane lean-earn-fix6, council r6 #1): the posPnl gate, killed on the leg bed (e2e/tranche-r6-e2e.ts)
variant('UPosPnl', [('    SolanaM.require (posGateU sym (snapPv && healthy) slot (← loadU64 cData CfgOff.launchEvery)\n      (← loadU64 cData CfgOff.launchWindow)) TErr.notAligned\n', "    let _ := (sym, snapPv, healthy) -- (mutant: posPnl gate removed)\n")])  # LP1b / LP2a
variant('PosNoSnap', [("posGateU sym (snapPv && healthy) slot", "posGateU sym healthy slot")])  # LP2a (R5-gain back at PV delay 0)
variant('PosAnySlot', [('    SolanaM.require (posGateU sym (snapPv && healthy) slot (← loadU64 cData CfgOff.launchEvery)\n      (← loadU64 cData CfgOff.launchWindow)) TErr.notAligned\n', "    SolanaM.require (sym || (snapPv && healthy)) TErr.notAligned -- (mutant: exception in every window slot)\n")])  # LP1b
variant('PosNoHealthy', [("posGateU sym (snapPv && healthy) slot", "posGateU sym snapPv slot")])  # LP3a (impaired-looking seniors)
variant('PosNoRecheck', [("    SolanaM.require (nav0 >= (← loadU64 cData CfgOff.seniorClaim)) TErr.notAligned\n", "    pure () -- (mutant: no same-slot re-check)\n")])  # LP3b
# --- UNREACH: fail-closed assertions behind a theorem or PV's exact arithmetic (reason in RESULT.md)
variant('UNavDrop', [("  SolanaM.require (navEnd <= nav0 && nav0 - navEnd <= (← checkedAdd64 vS vJ)) TErr.navMismatch\n", "  -- (mutant)\n")])
variant('ULastShare', [("  SolanaM.require (tkt < recSh) TErr.lastPvShare\n", "  -- (mutant)\n")])
variant('UPvQueued', [("  SolanaM.require ((← loadU64 cData CfgOff.pvQueued) == tkt) TErr.pvStateMismatch\n", "  -- (mutant)\n")])
variant('UQueueShort', [("  SolanaM.require (pend > 0 && x <= pend) TErr.queueShort\n", "  -- (mutant)\n")])
variant('UPaidEq', [("  SolanaM.require (paid == expected) TErr.navMismatch\n", "  -- (mutant)\n")])
variant('UCompleteMono', [("  SolanaM.require (navPost >= navPre) TErr.navMismatch\n", "  -- (mutant)\n")])
variant('UDepositMono', [("  SolanaM.require (navPost > navPre) TErr.navMismatch\n", "  -- (mutant)\n")])
variant('UClaimRem', [("  SolanaM.require (x <= remSh) TErr.ticketMismatch\n", "  -- (mutant)\n")])
PY
ALL=$(ls Companions/Variants/*.lean | xargs -n1 basename | sed 's/\.lean$//')
V=${@:-$ALL}
lake build $(for v in $V; do printf "Companions.Variants.%s " $v; done) 2>&1 | grep -E "^error|error:" -A6 || true
for v in $V; do
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/t6_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "refinement|error|violation" || true
done
shasum -a 256 build/t6_*.so
