import Percolator.Incentives.Proofs.IncentivesClose
import Percolator.Incentives.Abi.Incentives

/-!
# Percolator.Incentives.Proofs.IncentivesAdminArmsNV

Dedicated opaque-eval concrete non-vacuity witnesses (`*NV`) for:
- `Op4ApplyGovProposalKind1NV` (`SetTargetWeight`, `actionKind = 1`)
- `Op8VetoPendingKind0NV` (veto pending `AddTarget`, `actionKind = 0`)
- `Op8VetoPendingKind1NV` (veto pending `SetTargetWeight`, `actionKind = 1`)
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi

private theorem arms_live_of_list (slot : UInt64) (accts : List ChainAcct) (ms : List TxAccMeta)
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

private def mkGovPropWithTarget (passed actionKind targetKind : UInt8)
    (propId newVal votingEnd : UInt64) (tgtKey : Pubkey) : ChainAcct :=
  ⟨incPropKey, incGovProgKey, 1_000_000,
    patchFieldList GovProposal.size.toNat
      [ (0, u32ToLeBytes GOV_PROP_MAGIC), (4, [passed, actionKind, targetKind]),
        (8, pubkeyToBytes incGovRealmKey), (40, u64ToLeBytes propId),
        (48, pubkeyToBytes tgtKey), (80, pubkeyToBytes incVaultProgKey),
        (112, u64ToLeBytes newVal), (120, u64ToLeBytes votingEnd) ],
    false⟩

private def mkTargetWithProp (actW pendW pendEp pendPropId : UInt64) : ChainAcct :=
  ⟨incTargetKey, incPid, 1_000_000,
    patchFieldList IncentiveTarget.size.toNat
      [ (0, u32ToLeBytes INC_TARGET_MAGIC), (4, [0]),
        (8, pubkeyToBytes incCfgKey), (40, pubkeyToBytes incVaultKey),
        (72, pubkeyToBytes incVaultProgKey), (104, u64ToLeBytes actW),
        (112, u64ToLeBytes pendW), (120, u64ToLeBytes pendEp),
        (136, u64ToLeBytes pendPropId) ],
    false⟩

/-! ### 1. Op 4 Kind 1 (`SetTargetWeight`) NV Witness -/

private def cOp4Kind1 : Chain := WitnessAuto.mkChain 105
  [ cfgStd, mkGovPropWithTarget 1 1 0 11 4_000 105 incTargetKey,
    mkFreshAcct incAppliedKey incPid AppliedProposal.size.toNat,
    mkTargetAcct 5_000 0 0 ]

private theorem op4_kind1_of_ok {c : Chain} {pid cfg prop applied target : Pubkey}
    (hS : LocalTxSetup c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] ⟨#[4]⟩ pid)
    (hLive : IncLive c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩])
    (hK1 : (propOf c prop).actionKind = 1)
    (hRun : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] ⟨#[4]⟩ pid) with
      | .ok () post =>
        ((commitTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] post).accts applied).isSome &&
        ((commitTx c [⟨cfg, true⟩, ⟨prop, false⟩, ⟨applied, true⟩, ⟨target, true⟩] [] post).accts target).isSome
      | .err _ _ => false) = true) :
    Op4ApplyGovProposalKind1NV := by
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
  obtain ⟨hCfgOwn, _, _, _, _, _, hDel, _, _, _, _, hAppPda, hApp1, _, _, _, _, _, hK1Fn, _, _⟩ := hSpec
  obtain ⟨hTgtOwn, hTgtCfg, hTgtKey, _, hTgtPW, hTgtAct, _⟩ := hK1Fn hK1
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
      exact ⟨c, pid, cfg, prop, applied, target, a', t', hS, hLive, hK1,
        hCfgOwn, hTgtOwn, hTgtCfg, hTgtKey, hOkPair.1, ha, ht,
        hAppEq ▸ hApp1, hAppPda, hTgtEq ▸ hTgtPW, hActPos⟩

theorem op4_kind1_nv_proved : Op4ApplyGovProposalKind1NV :=
  op4_kind1_of_ok (c := cOp4Kind1) (pid := incPid) (cfg := incCfgKey) (prop := incPropKey)
    (applied := incAppliedKey) (target := incTargetKey)
    ⟨by decide +kernel, by decide, by decide, by decide⟩
    (arms_live_of_list _ _ _ (by decide))
    (by decide +kernel)
    (by decide +kernel)

/-! ### 2. Op 8 Kind 0 (Veto `AddTarget`) & Kind 1 (Veto `SetTargetWeight`) NV Witnesses -/

private def cOp8Kind0 : Chain := WitnessAuto.mkChain 105
  [ cfgStd, mkGovPropWithTarget 2 0 0 12 5_000 105 incVaultKey,
    mkTargetWithProp 0 5_000 2 12 ]

private theorem op8_kind0_of_ok {c : Chain} {pid cfg origProp target : Pubkey}
    (hS : LocalTxSetup c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] ⟨#[8]⟩ pid)
    (hLive : IncLive c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩])
    (hK0 : (propOf c origProp).actionKind = 0)
    (hPendPos : 0 < (tgtOf c target).pendingActivateEpoch.toNat)
    (hRun : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] ⟨#[8]⟩ pid) with
      | .ok () post =>
        ((commitTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] post).accts cfg).isSome &&
        ((commitTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] post).accts target).isSome
      | .err _ _ => false) = true) :
    Op8VetoPendingKind0NV := by
  let ms : List TxAccMeta := [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩]
  have hOkPair : incOk c pid ms [] ⟨#[8]⟩ = true ∧
      (((runInc c pid ms [] ⟨#[8]⟩).accts cfg).isSome &&
       ((runInc c pid ms [] ⟨#[8]⟩).accts target).isSome) = true := by
    unfold incOk runInc executeChainTxn
    dsimp only
    cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms [] ⟨#[8]⟩ pid) with
    | err _ _ => simp [ms, hd] at hRun
    | ok u post =>
      cases u
      simp only [ms, hd] at hRun
      exact ⟨rfl, hRun⟩
  have hSpec := op8_vetoPendingActivation_proved.1 c pid ⟨cfg, true⟩ ⟨origProp, false⟩
    ⟨target, true⟩ [] [] ⟨#[8]⟩ hS hLive (by decide) rfl hOkPair.1
  obtain ⟨hCfgOwn, _, _, _, _, _, _, _, _, _, hK0Fn, _, _⟩ := hSpec
  obtain ⟨hTgtOwn, hTgtCfg, hTgtPda, _, _, _, _, hCnt, hMag0, _, hPa0, _⟩ := hK0Fn hK0
  have hCheck := hOkPair.2
  cases hc : (runInc c pid ms [] ⟨#[8]⟩).accts cfg with
  | none => simp [hc] at hCheck
  | some c' =>
    cases ht : (runInc c pid ms [] ⟨#[8]⟩).accts target with
    | none => simp [hc, ht] at hCheck
    | some t' =>
      have hCfgEq : cfgOf (runInc c pid ms [] ⟨#[8]⟩) cfg = IncentiveConfig.readBytes c'.data := by
        simp [cfgOf, Chain.acctOrEmpty, hc]
      have hTgtEq : tgtOf (runInc c pid ms [] ⟨#[8]⟩) target = IncentiveTarget.readBytes t'.data := by
        simp [tgtOf, Chain.acctOrEmpty, ht]
      exact ⟨c, pid, cfg, origProp, target, c', t', hS, hLive, hK0,
        hCfgOwn, hTgtOwn, hTgtCfg, hTgtPda, hPendPos, hOkPair.1, hc, ht,
        hCfgEq ▸ hCnt, hTgtEq ▸ hMag0, hTgtEq ▸ hPa0⟩

theorem op8_kind0_nv_proved : Op8VetoPendingKind0NV :=
  op8_kind0_of_ok (c := cOp8Kind0) (pid := incPid) (cfg := incCfgKey) (origProp := incPropKey)
    (target := incTargetKey)
    ⟨by decide +kernel, by decide, by decide, by decide⟩
    (arms_live_of_list _ _ _ (by decide))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

private def cOp8Kind1 : Chain := WitnessAuto.mkChain 105
  [ cfgStd, mkGovPropWithTarget 2 1 0 13 5_000 105 incTargetKey,
    mkTargetWithProp 2_000 5_000 2 13 ]

private theorem op8_kind1_of_ok {c : Chain} {pid cfg origProp target : Pubkey}
    (hS : LocalTxSetup c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] ⟨#[8]⟩ pid)
    (hLive : IncLive c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩])
    (hK1 : (propOf c origProp).actionKind = 1)
    (hPendPos : 0 < (tgtOf c target).pendingActivateEpoch.toNat)
    (hRun : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO
        (serializeTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] ⟨#[8]⟩ pid) with
      | .ok () post =>
        ((commitTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] post).accts cfg).isSome &&
        ((commitTx c [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩] [] post).accts target).isSome
      | .err _ _ => false) = true) :
    Op8VetoPendingKind1NV := by
  let ms : List TxAccMeta := [⟨cfg, true⟩, ⟨origProp, false⟩, ⟨target, true⟩]
  have hOkPair : incOk c pid ms [] ⟨#[8]⟩ = true ∧
      (((runInc c pid ms [] ⟨#[8]⟩).accts cfg).isSome &&
       ((runInc c pid ms [] ⟨#[8]⟩).accts target).isSome) = true := by
    unfold incOk runInc executeChainTxn
    dsimp only
    cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms [] ⟨#[8]⟩ pid) with
    | err _ _ => simp [ms, hd] at hRun
    | ok u post =>
      cases u
      simp only [ms, hd] at hRun
      exact ⟨rfl, hRun⟩
  have hSpec := op8_vetoPendingActivation_proved.1 c pid ⟨cfg, true⟩ ⟨origProp, false⟩
    ⟨target, true⟩ [] [] ⟨#[8]⟩ hS hLive (by decide) rfl hOkPair.1
  obtain ⟨hCfgOwn, _, _, _, _, _, _, _, _, _, _, hK1Fn, _⟩ := hSpec
  obtain ⟨hTgtOwn, hTgtCfg, hTgtKey, _, _, hPw0, hPa0, _, _, hBnd', hResEq⟩ := hK1Fn hK1
  have hCheck := hOkPair.2
  cases hc : (runInc c pid ms [] ⟨#[8]⟩).accts cfg with
  | none => simp [hc] at hCheck
  | some c' =>
    cases ht : (runInc c pid ms [] ⟨#[8]⟩).accts target with
    | none => simp [hc, ht] at hCheck
    | some t' =>
      have hCfgEq : cfgOf (runInc c pid ms [] ⟨#[8]⟩) cfg = IncentiveConfig.readBytes c'.data := by
        simp [cfgOf, Chain.acctOrEmpty, hc]
      have hTgtEq : tgtOf (runInc c pid ms [] ⟨#[8]⟩) target = IncentiveTarget.readBytes t'.data := by
        simp [tgtOf, Chain.acctOrEmpty, ht]
      rw [hBnd'] at hResEq
      exact ⟨c, pid, cfg, origProp, target, c', t', hS, hLive, hK1,
        hCfgOwn, hTgtOwn, hTgtCfg, hTgtKey, hPendPos, hOkPair.1, hc, ht,
        hTgtEq ▸ hPw0, hTgtEq ▸ hPa0, hCfgEq ▸ hResEq⟩

theorem op8_kind1_nv_proved : Op8VetoPendingKind1NV :=
  op8_kind1_of_ok (c := cOp8Kind1) (pid := incPid) (cfg := incCfgKey) (origProp := incPropKey)
    (target := incTargetKey)
    ⟨by decide +kernel, by decide, by decide, by decide⟩
    (arms_live_of_list _ _ _ (by decide))
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

end Percolator.Incentives.Proofs
