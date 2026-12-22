import Percolator.Incentives.Proofs.IncentivesClose
import Percolator.Incentives.Proofs.IncentivesLiveCap
import Percolator.Incentives.Proofs.IncentivesAdminArmsNV
import Percolator.Incentives.Abi.Incentives

/-!
# Percolator.Incentives.Proofs.IncentivesAdminNV

Fast single-evaluation `decide +kernel` non-vacuity witnesses (`*NV`) for all 7 Half 1 promises
(`Op0`, `Op1`, `Op4`, `Op6`, `Op7`, `Op8`, `Unknown`) and `incentives_admin_complete`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractIncentivesSpecs

theorem mk_agaveTxBounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hSz : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hCnt : ms.length ≤ MAX_TX_ACCOUNTS) (hPkt : ix.size ≤ PACKET_DATA_SIZE) :
    AgaveTxBounds c ms sg ix :=
  TxBuilderAuto.agaveTxBounds_of_slot_sizes hCnt hPkt hSz

theorem mk_localTxSetup {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (hSz : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH)
    (hCnt : ms.length ≤ MAX_TX_ACCOUNTS) (hPkt : ix.size ≤ PACKET_DATA_SIZE)
    (hNodup : (ms.map TxAccMeta.key).Nodup) :
    LocalTxSetup c ms sg ix pid :=
  ⟨hSz, hCnt, hPkt, hNodup⟩

theorem live_of_mkChain (slot : UInt64) (accts : List ChainAcct) (ms : List TxAccMeta)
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

theorem rejects_of_incOk_false {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hBad : incOk c pid ms sg ix = false) :
    incRejects c pid ms sg ix := by
  refine ⟨hBad, ?_⟩
  unfold runInc executeChainTxn
  dsimp only
  cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u post =>
    cases u
    simp [incOk, Contract.succeeded, hd] at hBad
  | err _ _ => rfl

/-- Single-run helper: evaluates `dispatch` ONCE to prove BOTH `incOk = true` and `pred (runInc ...)`. -/
theorem runInc_eval_once {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pred : Chain → Bool}
    (h : (match Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
      | .ok () post => pred (commitTx c ms sg post)
      | .err _ _ => false) = true) :
    incOk c pid ms sg ix = true ∧ pred (runInc c pid ms sg ix) = true := by
  unfold incOk runInc executeChainTxn
  dsimp only
  cases hd : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => simp [hd] at h
  | ok u post =>
    cases u
    simp only [hd] at h
    exact ⟨rfl, h⟩

theorem op0_nv_proved : Op0InitIncentivesNV := by
  have h1 := runInc_eval_once (c := cOp0) (pid := incPid) (ms := msOp0) (sg := [incCfgKey])
    (ix := ixOp0)
    (pred := fun c' => match c'.accts incCfgKey with
      | some cfg' => (IncentiveConfig.readBytes cfg'.data).magic == INC_CFG_MAGIC &&
          (IncentiveConfig.readBytes cfg'.data).mint == incMintKey
      | none => false)
    (by decide +kernel)
  have hBad : incOk cOp0 incPid msOp0 [] ixOp0 = false := by decide +kernel
  have hS1 : LocalTxSetup cOp0 msOp0 [incCfgKey] ixOp0 incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cOp0 msOp0 [] ixOp0 incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hCheck := h1.2
  cases hEq : (runInc cOp0 incPid msOp0 [incCfgKey] ixOp0).accts incCfgKey with
  | none => simp [hEq] at hCheck
  | some cfg' =>
    simp only [hEq, Bool.and_eq_true, beq_iff_eq] at hCheck
    exact ⟨cOp0, incPid, incCfgKey, incMintKey, ixOp0, cfg', hS1, hS2,
      live_of_mkChain _ _ _ (by decide), rfl, rfl, h1.1, hEq, hCheck.1, hCheck.2,
      rejects_of_incOk_false hBad⟩

theorem op1_nv_proved : Op1InitEpochPoolNV := by
  let cBad : Chain := { cOp1 with slot := 115 }
  have h1 := runInc_eval_once (c := cOp1) (pid := incPid) (ms := msOp1) (sg := []) (ix := ixOp1 0)
    (pred := fun c' => match c'.accts incPoolKey with
      | some p' => (EpochPool.readBytes p'.data).magic == INC_POOL_MAGIC &&
          decide (0 < (EpochPool.readBytes p'.data).epochMintCap.toNat)
      | none => false)
    (by decide +kernel)
  have hBad : incOk cBad incPid msOp1 [] (ixOp1 0) = false := by decide +kernel
  have hS1 : LocalTxSetup cOp1 msOp1 [] (ixOp1 0) incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cBad msOp1 [] (ixOp1 0) incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hCheck := h1.2
  cases hEq : (runInc cOp1 incPid msOp1 [] (ixOp1 0)).accts incPoolKey with
  | none => simp [hEq] at hCheck
  | some p' =>
    simp only [hEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCheck
    exact ⟨cOp1, cBad, incPid, incCfgKey, incTargetKey, incPoolKey, ixOp1 0, p', hS1, hS2,
      live_of_mkChain _ _ _ (by decide), by decide, rfl,
      h1.1, hEq, hCheck.1, hCheck.2, by decide +kernel, by decide +kernel, by decide +kernel,
      rejects_of_incOk_false hBad⟩

theorem op4_nv_proved : Op4ApplyGovProposalNV := by
  have h1 := runInc_eval_once (c := cOp4Good) (pid := incPid) (ms := msOp4) (sg := []) (ix := ⟨#[4]⟩)
    (pred := fun c' => match c'.accts incAppliedKey, c'.accts incCfgKey with
      | some a', some cfg' => (AppliedProposal.readBytes a'.data).applied == 1 &&
          decide (0 < (IncentiveConfig.readBytes cfg'.data).pendingMintActivateEpoch.toNat)
      | _, _ => false)
    (by decide +kernel)
  have hBad : incOk cOp4Veto incPid msOp4 [] ⟨#[4]⟩ = false := by decide +kernel
  have hS1 : LocalTxSetup cOp4Good msOp4 [] ⟨#[4]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cOp4Veto msOp4 [] ⟨#[4]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hCheck := h1.2
  cases ha : (runInc cOp4Good incPid msOp4 [] ⟨#[4]⟩).accts incAppliedKey with
  | none => simp [ha] at hCheck
  | some a' =>
    cases hc : (runInc cOp4Good incPid msOp4 [] ⟨#[4]⟩).accts incCfgKey with
    | none => simp [ha, hc] at hCheck
    | some c' =>
      simp only [ha, hc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCheck
      exact ⟨cOp4Good, cOp4Veto, incPid, incCfgKey, incPropKey, incAppliedKey, incTargetKey, a', c',
        hS1, hS2, live_of_mkChain _ _ _ (by decide), h1.1, ha, hc, hCheck.1, hCheck.2,
        by decide +kernel, rejects_of_incOk_false hBad⟩

theorem op6_nv_proved : Op6CloseReceiptCheckpointNV := by
  have h1 := runInc_eval_once (c := cOp6) (pid := incPid) (ms := msOp6) (sg := [incOwnerKey])
    (ix := ⟨#[6, 0]⟩)
    (pred := fun c' => (c'.accts incChkKey).isNone &&
      match c'.accts incDestKey with
      | some d' => d'.lamports.toNat == 1_500_000
      | none => false)
    (by decide +kernel)
  have hBadSg : incOk cOp6 incPid msOp6 [] ⟨#[6, 0]⟩ = false := by decide +kernel
  have hBadAl : incOk cOp6 incPid msOp6Alias [incOwnerKey] ⟨#[6, 0]⟩ = false := by decide +kernel
  have hS1 : LocalTxSetup cOp6 msOp6 [incOwnerKey] ⟨#[6, 0]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cOp6 msOp6 [] ⟨#[6, 0]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hBAl : AgaveTxBounds cOp6 msOp6Alias [incOwnerKey] ⟨#[6, 0]⟩ :=
    mk_agaveTxBounds (by decide +kernel) (by decide) (by decide)
  have hCheck := h1.2
  cases hk : (runInc cOp6 incPid msOp6 [incOwnerKey] ⟨#[6, 0]⟩).accts incChkKey with
  | some _ => simp [hk] at hCheck
  | none =>
    cases hd : (runInc cOp6 incPid msOp6 [incOwnerKey] ⟨#[6, 0]⟩).accts incDestKey with
    | none => simp [hk, hd] at hCheck
    | some d' =>
      simp only [hk, hd, Option.isNone_none, Bool.true_and, beq_iff_eq] at hCheck
      have hk0 : cOp6.accts incChkKey = some (mkChkAcct 1 0 110 500) := rfl
      have hd0 : cOp6.accts incDestKey =
          some ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩ := rfl
      have hLam : d'.lamports.toNat =
          (⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩ : ChainAcct).lamports.toNat +
          (mkChkAcct 1 0 110 500).lamports.toNat := by
        rw [hCheck]
        decide
      exact ⟨cOp6, incPid, incCfgKey, incChkKey, incOwnerKey, incDestKey,
        mkChkAcct 1 0 110 500, ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩, d',
        hS1, hS2, hBAl, live_of_mkChain _ _ _ (by decide), hk0, hd0, by decide, h1.1, hk, hd,
        hLam, rejects_of_incOk_false hBadSg, rejects_of_incOk_false hBadAl⟩

theorem op7_nv_proved : Op7CloseAppliedProposalNV := by
  have h1 := runInc_eval_once (c := cOp7Good) (pid := incPid) (ms := msOp7) (sg := []) (ix := ⟨#[7]⟩)
    (pred := fun c' => (c'.accts incAppliedKey).isNone &&
      match c'.accts incDestKey with
      | some d' => d'.lamports.toNat == 1_500_000
      | none => false)
    (by decide +kernel)
  have hBadE : incOk cOp7Early incPid msOp7 [] ⟨#[7]⟩ = false := by decide +kernel
  have hBadAl : incOk cOp7Good incPid msOp7Alias [] ⟨#[7]⟩ = false := by decide +kernel
  have hS1 : LocalTxSetup cOp7Good msOp7 [] ⟨#[7]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cOp7Early msOp7 [] ⟨#[7]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hBAl : AgaveTxBounds cOp7Good msOp7Alias [] ⟨#[7]⟩ :=
    mk_agaveTxBounds (by decide +kernel) (by decide) (by decide)
  have hCheck := h1.2
  cases ha : (runInc cOp7Good incPid msOp7 [] ⟨#[7]⟩).accts incAppliedKey with
  | some _ => simp [ha] at hCheck
  | none =>
    cases hd : (runInc cOp7Good incPid msOp7 [] ⟨#[7]⟩).accts incDestKey with
    | none => simp [ha, hd] at hCheck
    | some d' =>
      simp only [ha, hd, Option.isNone_none, Bool.true_and, beq_iff_eq] at hCheck
      have ha0 : cOp7Good.accts incAppliedKey = some (mkAppliedAcct 1 7) := rfl
      have hd0 : cOp7Good.accts incDestKey =
          some ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩ := rfl
      have hLam : d'.lamports.toNat =
          (⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩ : ChainAcct).lamports.toNat +
          (mkAppliedAcct 1 7).lamports.toNat := by
        rw [hCheck]
        decide
      exact ⟨cOp7Good, cOp7Early, incPid, incCfgKey, incPropKey, incAppliedKey, incDestKey,
        mkAppliedAcct 1 7, ⟨incDestKey, systemProgId, 500_000, ByteArray.empty, false⟩, d',
        hS1, hS2, hBAl, live_of_mkChain _ _ _ (by decide), ha0, hd0, by decide, h1.1, ha, hd,
        hLam, by decide +kernel, rejects_of_incOk_false hBadE, rejects_of_incOk_false hBadAl⟩

theorem op8_nv_proved : Op8VetoPendingActivationNV := by
  have h1 := runInc_eval_once (c := cOp8Good) (pid := incPid) (ms := msOp8) (sg := []) (ix := ⟨#[8]⟩)
    (pred := fun c' => match c'.accts incCfgKey with
      | some cfg' => (IncentiveConfig.readBytes cfg'.data).pendingMintActivateEpoch == 0 &&
          (IncentiveConfig.readBytes cfg'.data).pendingMintBps == 0
      | none => false)
    (by decide +kernel)
  have hBad : incOk cOp8Bad incPid msOp8 [] ⟨#[8]⟩ = false := by decide +kernel
  have hS1 : LocalTxSetup cOp8Good msOp8 [] ⟨#[8]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hS2 : LocalTxSetup cOp8Bad msOp8 [] ⟨#[8]⟩ incPid :=
    mk_localTxSetup (by decide +kernel) (by decide) (by decide) (by decide)
  have hCheck := h1.2
  cases hc : (runInc cOp8Good incPid msOp8 [] ⟨#[8]⟩).accts incCfgKey with
  | none => simp [hc] at hCheck
  | some c' =>
    simp only [hc, Bool.and_eq_true, beq_iff_eq] at hCheck
    exact ⟨cOp8Good, cOp8Bad, incPid, incCfgKey, incPropKey, incTargetKey, c', hS1, hS2,
      live_of_mkChain _ _ _ (by decide), by decide +kernel, h1.1, hc, hCheck.1, hCheck.2,
      by decide +kernel, rejects_of_incOk_false hBad⟩

theorem unknown_nv_proved : UnknownOpcodeRejectsNV := by
  have hB9 : AgaveTxBounds cOp0 msOp0 [] ⟨#[9]⟩ :=
    mk_agaveTxBounds (by decide +kernel) (by decide) (by decide)
  have hB0 : AgaveTxBounds cOp0 msOp0 [] ⟨#[]⟩ :=
    mk_agaveTxBounds (by decide +kernel) (by decide) (by decide)
  exact ⟨cOp0, incPid, msOp0, hB9, hB0,
    unknownOpcodeRejects_proved cOp0 incPid msOp0 [] ⟨#[9]⟩ hB9 (Or.inr (by decide)),
    unknownOpcodeRejects_proved cOp0 incPid msOp0 [] ⟨#[]⟩ hB0 (Or.inl rfl)⟩

theorem incentives_admin_complete : IncentivesAdminPromises := by
  unfold IncentivesAdminPromises
  exact ⟨op0_initIncentives_proved, op0_nv_proved, op1_initEpochPool_proved, op1_nv_proved,
    op4_applyGovProposal_proved, op4_nv_proved, op4_kind0_nv_proved, op4_kind1_nv_proved,
    op6_closeReceiptCheckpoint_proved, op6_nv_proved,
    op7_closeAppliedProposal_proved, op7_nv_proved,
    op8_vetoPendingActivation_proved, op8_nv_proved, op8_kind0_nv_proved, op8_kind1_nv_proved,
    globalIssuanceCap_proved, globalIssuanceCap_nv_proved,
    unknownOpcodeRejects_proved, unknown_nv_proved⟩

end Percolator.Incentives.Proofs
