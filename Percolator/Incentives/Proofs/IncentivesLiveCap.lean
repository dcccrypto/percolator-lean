import Percolator.Incentives.Proofs.IncentivesAdmin
import Percolator.Incentives.Abi.Incentives

/-!
# Percolator.Incentives.Proofs.IncentivesLiveCap

Live-chain universal `GlobalIssuanceCap` proof and concrete 2-target live-chain `*NV` witness
(`GlobalIssuanceCapNV`) with real SHA-256/Ed25519 off-curve PDAs.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs

theorem globalIssuanceCap_proved : GlobalIssuanceCap := by
  intro c pid cfgKey epoch pools cfg base bps budget _ _ _ hSum hResLe hPools
  have hBaseLe : base ≤ cfg.terminalEpochMint.toNat := Nat.min_le_left _ _
  have hRes10 : (pools.map fun tp => tgtBound (tgtOf c tp.1)).sum ≤ 10_000 := Nat.le_trans hSum hResLe
  let targets := pools.map fun tp => tgtOf c tp.1
  have hTgtSum : (targets.map tgtBound).sum ≤ 10_000 := by
    simpa only [targets, List.map_map, Function.comp_def] using hRes10
  have hCapBndSum : (pools.map fun tp => base * tgtBound (tgtOf c tp.1) / 10_000).sum ≤ base := by
    have h1 := incentives_global_epoch_cap_conserved cfg.initEpochMint.toNat cfg.rampStep.toNat
      cfg.terminalEpochMint.toNat 10_000 epoch.toNat (targets.map tgtBound) hTgtSum (Nat.le_refl _)
    have hBudBase : base * 10_000 / 10_000 = base := Nat.mul_div_cancel base (by decide)
    simpa [targets, List.map_map, Function.comp_def, targetEpochCapNat, effectiveEpochMintNat,
      baseEpochMintNat, incBaseMint, base, hBudBase] using h1.1
  have hCapLeBase : (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ base :=
    Nat.le_trans (Kit.sum_map_le pools fun tp htp => (hPools tp htp).2.2.2.2.2.2.2.2.2.2.1) hCapBndSum
  have hMintLeCap : (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤
      (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum :=
    Kit.sum_map_le pools fun tp htp => (hPools tp htp).2.2.2.2.2.2.2.2.2.2.2
  have hMintLeBase : (pools.map fun tp => (poolOf c tp.2).totalMinted.toNat).sum ≤ base :=
    Nat.le_trans hMintLeCap hCapLeBase
  refine ⟨hCapLeBase, hBaseLe, hMintLeBase, Nat.le_trans hMintLeBase hBaseLe, fun hBps hSnap => ?_⟩
  have hBps10 : bps.toNat ≤ 10_000 := hBps
  have hBudLe : budget ≤ base := Kit.mul_bps_div_le hBps10
  have hEffLe : (targets.map fun t =>
      (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat).sum ≤ 10_000 :=
    Nat.le_trans (incentives_effective_weights_le_reserve targets epoch) hTgtSum
  have hCapFormulaSum : (pools.map fun tp =>
      budget * (effValue (tgtOf c tp.1).activeWeight (tgtOf c tp.1).pendingWeight
        (tgtOf c tp.1).pendingActivateEpoch epoch).toNat / 10_000).sum ≤ budget := by
    have h1 := incentives_global_epoch_cap_conserved cfg.initEpochMint.toNat cfg.rampStep.toNat
      cfg.terminalEpochMint.toNat bps.toNat epoch.toNat
      (targets.map fun t => (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch).toNat)
      hEffLe hBps10
    simpa [targets, List.map_map, Function.comp_def, targetEpochCapNat, effectiveEpochMintNat,
      baseEpochMintNat, incBaseMint, budget, base] using h1.1
  have hCapLeBud : (pools.map fun tp => (poolOf c tp.2).epochMintCap.toNat).sum ≤ budget :=
    Nat.le_trans (Kit.sum_map_le pools hSnap) hCapFormulaSum
  exact ⟨hCapLeBud, hBudLe, Nat.le_trans hMintLeCap hCapLeBud⟩

/-! ### Live 2-Target Chain Fixture & Non-Vacuity Witness (`GlobalIssuanceCapNV`) -/

private abbrev incVaultKey2 : Pubkey := ⟨213, 0, 0, 0⟩
private abbrev incTargetKey2 : Pubkey :=
  ⟨18420549799958814560, 16766492792346136177, 13673944962465025418, 14223400284670368459⟩
private abbrev incPoolKey2 : Pubkey :=
  ⟨15763705388232922200, 7156108792711241273, 10661453875050057947, 11172038055016588947⟩

private def mkTarget2Acct (actW pendW pendEp : UInt64) : ChainAcct :=
  ⟨incTargetKey2, incPid, 1_000_000,
    patchFieldList IncentiveTarget.size.toNat
      [ (0, u32ToLeBytes INC_TARGET_MAGIC), (4, [0]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incVaultKey2),
        (72, pubkeyToBytes incVaultProgKey), (104, u64ToLeBytes actW),
        (112, u64ToLeBytes pendW), (120, u64ToLeBytes pendEp) ],
    false⟩

private def mkPool2Acct (epoch cap totalScore totalMinted : UInt64) : ChainAcct :=
  ⟨incPoolKey2, incPid, 1_000_000,
    patchFieldList EpochPool.size.toNat
      [ (0, u32ToLeBytes INC_POOL_MAGIC), (8, pubkeyToBytes incCfgKey),
        (40, u64ToLeBytes epoch), (48, u64ToLeBytes cap),
        (56, u64ToLeBytes totalScore), (64, u64ToLeBytes totalMinted),
        (72, pubkeyToBytes incTargetKey2) ],
    false⟩

private def cfgLiveCap : ChainAcct :=
  mkCfgAcct 1_000 100 10_000 10 100 2 16 10_000 0 0 2 0 8_000

private def cLiveCap : Chain := WitnessAuto.mkChain 115
  [ cfgLiveCap,
    mkTargetAcct 5_000 0 0, mkPoolAcct 0 500 1_000 300,
    mkTarget2Acct 3_000 0 0, mkPool2Acct 0 300 1_000 250 ]

private def liveCapPools : List (Pubkey × Pubkey) :=
  [(incTargetKey, incPoolKey), (incTargetKey2, incPoolKey2)]

private theorem liveCap_pda_t1 :
    tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes incVaultKey)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incTargetKey, 255) := by
  decide +kernel

private theorem liveCap_pda_p1 :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes incTargetKey ++ u64ToLeBytes 0)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incPoolKey, 255) := by
  decide +kernel

private theorem liveCap_pda_t2 :
    tryFindPda (u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes incCfgKey ++ pubkeyToBytes incVaultKey2)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incTargetKey2, 254) := by
  decide +kernel

private theorem liveCap_pda_p2 :
    tryFindPda (u32ToLeBytes TAG_INC_POOL ++ pubkeyToBytes incTargetKey2 ++ u64ToLeBytes 0)
      (pubkeyToBytes incPid) = some (pubkeyToBytes incPoolKey2, 253) := by
  decide +kernel

theorem globalIssuanceCap_nv_proved : GlobalIssuanceCapNV := by
  refine ⟨cLiveCap, incPid, incCfgKey, 0, liveCapPools,
    by decide, by decide, by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro tp htp
  simp only [liveCapPools, List.mem_cons, List.not_mem_nil, or_false] at htp
  rcases htp with rfl | rfl
  · have hTk : (tgtOf cLiveCap incTargetKey).targetKey = incVaultKey := by decide +kernel
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      hTk ▸ isCanonicalIncPda_of_tryFind liveCap_pda_t1,
      isCanonicalIncPda_of_tryFind liveCap_pda_p1,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have hTk : (tgtOf cLiveCap incTargetKey2).targetKey = incVaultKey2 := by decide +kernel
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      hTk ▸ isCanonicalIncPda_of_tryFind liveCap_pda_t2,
      isCanonicalIncPda_of_tryFind liveCap_pda_p2,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### Dedicated Op 4 Kind-0 (`AddTarget`) Non-Vacuity Witness -/

private def cOp4Kind0 : Chain := WitnessAuto.mkChain 105
  [ cfgStd, mkGovPropAcct 1 0 0 9 3_000 105,
    mkFreshAcct incAppliedKey incPid AppliedProposal.size.toNat,
    mkFreshAcct incTargetKey incPid IncentiveTarget.size.toNat ]

private theorem op4_kind0_of_ok {c : Chain} {pid cfg prop applied target : Pubkey}
    (hS : LocalTxSetup c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] ⟨#[4]⟩ pid)
    (hLive : IncLive c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩])
    (hK0 : (propOf c prop).actionKind = 0)
    (hRun : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] ⟨#[4]⟩ pid) with
      | .ok () post =>
        ((commitTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] post).accts applied).isSome &&
        ((commitTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] post).accts target).isSome
      | .err _ _ => false) = true) :
    Op4ApplyGovProposalKind0NV := by
  let ms : List TxAccMeta := [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩]
  have hOkPair : incOk c pid ms [] ⟨#[4]⟩ = true ∧
      (((runInc c pid ms [] ⟨#[4]⟩).accts applied).isSome &&
       ((runInc c pid ms [] ⟨#[4]⟩).accts target).isSome) = true := by
    unfold incOk runInc executeChainTxn
    dsimp only
    cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms [] ⟨#[4]⟩ pid) with
    | err _ _ => simp [ms, hd] at hRun
    | ok u post =>
      cases u
      simp only [ms, hd] at hRun
      exact ⟨rfl, hRun⟩
  have hSpec := op4_applyGovProposal_proved.1 c pid ⟨cfg, true⟩ ⟨prop, false⟩
    ⟨applied, true⟩ ⟨target, true⟩ [] [] ⟨#[4]⟩ hS hLive (by decide) rfl hOkPair.1
  obtain ⟨_, _, _, _, _, _, hDel, _, _, _, _, hAppPda, hApp1, _, _, _, _, hK0Fn, _, _, _⟩ := hSpec
  obtain ⟨_, hTgtPda, hTgtCfg, hTgtTk, hTgtRP, _, hTgtPW, hTgtAct, _⟩ := hK0Fn hK0
  have hCheck := hOkPair.2
  cases ha : (runInc c pid ms [] ⟨#[4]⟩).accts applied with
  | none => simp [ha] at hCheck
  | some a' =>
    cases ht : (runInc c pid ms [] ⟨#[4]⟩).accts target with
    | none => simp [ha, ht] at hCheck
    | some t' =>
      have hAppEq : appOf (runInc c pid ms [] ⟨#[4]⟩) applied = AppliedProposal.readBytes a'.data := by
        simp [appOf, Chain.acctOrEmpty, ha]
      have hTgtEq : tgtOf (runInc c pid ms [] ⟨#[4]⟩) target = IncentiveTarget.readBytes t'.data := by
        simp [tgtOf, Chain.acctOrEmpty, ht]
      have hActPos : 0 < (IncentiveTarget.readBytes t'.data).pendingActivateEpoch.toNat := by
        have hA : (tgtOf (runInc c pid ms [] ⟨#[4]⟩) target).pendingActivateEpoch.toNat =
            (c.slot.toNat - (cfgOf c cfg).genesisSlot.toNat) / (cfgOf c cfg).epochLenSlots.toNat +
            (cfgOf c cfg).activationDelayEpochs.toNat := hTgtAct
        have hD : 1 ≤ (cfgOf c cfg).activationDelayEpochs.toNat := hDel
        rw [← hTgtEq, hA]
        exact Nat.add_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
      exact ⟨c, pid, cfg, prop, applied, target, a', t', hS, hLive, hK0, hOkPair.1, ha, ht,
        hAppEq ▸ hApp1, hAppPda, hTgtPda, hTgtEq ▸ hTgtCfg, hTgtEq ▸ hTgtTk,
        hTgtEq ▸ hTgtRP, hTgtEq ▸ hTgtPW, hActPos⟩

private theorem live_of_list (slot : UInt64) (accts : List ChainAcct) (ms : List TxAccMeta)
    (hPos : ∀ a ∈ accts, a.lamports ≠ 0) :
    IncLive (WitnessAuto.mkChain slot accts) ms := by
  intro k _ a ha
  unfold WitnessAuto.mkChain at ha
  induction accts with
  | nil => simp at ha
  | cons hd tl ih =>
    simp only [List.find?_cons] at ha
    split at ha
    · cases ha
      exact hPos a List.mem_cons_self
    · exact ih (fun x hx => hPos x (List.mem_cons_of_mem hd hx)) ha

theorem op4_kind0_nv_proved : Op4ApplyGovProposalKind0NV :=
  op4_kind0_of_ok (c := cOp4Kind0) (pid := incPid) (cfg := incCfgKey) (prop := incPropKey)
    (applied := incAppliedKey) (target := incTargetKey)
    ⟨by decide +kernel, by decide, by decide, by decide⟩
    (live_of_list _ _ _ (by decide))
    (by decide +kernel)
    (by decide +kernel)

end Percolator.Incentives.Proofs
