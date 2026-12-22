import Percolator.Vault.Proofs.VaultWitness248
import Percolator.Vault.Proofs.Vault
import Percolator.Verify.PromiseCoreCranksFwd

/-!
# Percolator.Vault.Proofs.VaultWitnessOpen

Half 2a open-portfolio & delayed-exit non-vacuity witnesses (`#248` complete closure +
remaining paired Op 2 / Op 3 / Op 9 NV witnesses):
- `maturedQueuedExitFlatNV_proved : MaturedQueuedExitFlatNV`
- `delayedExitOpenLegWithRefreshNV_proved : DelayedExitOpenLegWithRefreshNV`
- `withdrawVaultSafetyAndExitGateNV_proved : WithdrawVaultSafetyAndExitGateNV`
- `settleMaturedWithdrawGuardNV_proved : SettleMaturedWithdrawGuardNV`
- `settleMaturedWithdrawRejectsPrematureOrSpoofedNV_proved : SettleMaturedWithdrawRejectsPrematureOrSpoofedNV`
- `depositVaultSafetyAndAuthNV_proved : DepositVaultSafetyAndAuthNV`
- `depositVaultRejectsUnsignedOrZeroNV_proved : DepositVaultRejectsUnsignedOrZeroNV`
- `vaultCpi2a_complete : VaultCpi2aPromises`
-/
namespace Percolator.Vault.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExecAuto
open LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.StrictInput
open LeanSVM.Verify.CalleeLinkDepth LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxForward
open LeanSVM.Verify.ExitViewAuto (Funded)
open scoped LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.PercolatorVault Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Vault.Audit Percolator.Vault.CrossAudit Percolator.Vault.Proofs.Witness248
open Percolator.Verify
open Percolator.Verify.PromiseVaultPayFwd
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Verify.PromiseLinkedCoreCpi
open Percolator.Verify.PromiseInsBufWithdrawFwd
open Percolator.Verify.PromiseCoreDebitFwd
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.PromiseCoreCranksFwd
open scoped Percolator.Verify.PromiseCoreCranksFwd
open Percolator.Verify.TypedChainComposition (route)

/-! ### 1. Exact Post-State Bridges for Op 5 (`RequestWithdrawVault`) & Core Op 10 (`RefreshLeg`) -/

theorem patch_byte_lt {ba : ByteArray} {off k : Nat} {bs : List UInt8}
    (hk : k < ba.size) (hLt : k < off) :
    byteArrayRead (patch ba off bs) k = byteArrayRead ba k := by
  rw [patch_byte hk, ite_eq_right (fun h => absurd h (Nat.not_le_of_lt hLt)),
    byteArrayRead, dite_eq_left hk]

theorem patch_u32_lt {ba : ByteArray} {off k : Nat} {bs : List UInt8}
    (hk : k + 4 ≤ ba.size) (hLt : k + 4 ≤ off) :
    byteArrayReadU32 (patch ba off bs) k = byteArrayReadU32 ba k := by
  unfold byteArrayReadU32
  rw [patch_byte_lt (by omega) (by omega), patch_byte_lt (by omega) (by omega),
    patch_byte_lt (by omega) (by omega), patch_byte_lt (by omega) (by omega)]

theorem patch_u64_lt {ba : ByteArray} {off k : Nat} {bs : List UInt8}
    (hk : k + 8 ≤ ba.size) (hLt : k + 8 ≤ off) :
    byteArrayReadU64 (patch ba off bs) k = byteArrayReadU64 ba k := by
  unfold byteArrayReadU64
  rw [patch_u32_lt (by omega) (by omega), patch_u32_lt (by omega) (by omega)]

theorem patch_pubkey_lt {ba : ByteArray} {off k : Nat} {bs : List UInt8}
    (hk : k + 32 ≤ ba.size) (hLt : k + 32 ≤ off) :
    byteArrayReadPubkey (patch ba off bs) k = byteArrayReadPubkey ba k := by
  unfold byteArrayReadPubkey
  rw [patch_u64_lt (by omega) (by omega), patch_u64_lt (by omega) (by omega),
    patch_u64_lt (by omega) (by omega), patch_u64_lt (by omega) (by omega)]

private def parseVault5RawLocal (input : Ptr) :
    SolanaM (UInt64 × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr) := do
  let (n, a0, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let a1 ← AccountView.nextCursor a0
  let a2 ← AccountView.nextCursor a1
  let a3 ← AccountView.nextCursor a2
  let a4 ← AccountView.nextCursor a3
  PercolatorVault.requireNonDup a0
  PercolatorVault.requireNonDup a1
  PercolatorVault.requireNonDup a2
  PercolatorVault.requireNonDup a3
  PercolatorVault.requireNonDup a4
  pure (n, a0, a1, a2, a3, a4, ix, progId)

private theorem parseVault5RawLocal_ok {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (h5 : 5 ≤ ms.length) :
    parseVault5RawLocal ACC_MEM_LO S.slots.sPre =
      .ok (UInt64.ofNat ms.length, S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2,
        S.slots.slotPtr 3, S.slots.slotPtr 4, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
        S.slots.sPre := by
  have hv := S.slots.validInput
  have h5s : 5 ≤ S.slots.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using h5
  have g5 : decide (UInt64.ofNat S.slots.specs.length ≥ 5) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr
      (((UInt64.toNat_ofNat' ..).trans (Nat.mod_eq_of_lt hv.lenLt64)).symm ▸ h5s))
  have nc (j : Nat) (hj : j < 4) :
      AccountView.nextCursor (S.slots.slotPtr j) S.slots.sPre = .ok (S.slots.slotPtr (j + 1)) S.slots.sPre :=
    hv.nextCursor_at (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hj) h5s)
  have nd (j : Nat) (hj : j < 5) :
      PercolatorVault.requireNonDup (S.slots.slotPtr j) S.slots.sPre = .ok () S.slots.sPre := by
    unfold PercolatorVault.requireNonDup
    have hM := (S.facts j (by omega)).marker
    simp [Bind.bind, SolanaM.bind, rawLoadU8, SvmState.readU8, hM,
      SolanaM.require, ABI.nonDupMarker, SolanaM.pure]
  unfold parseVault5RawLocal
  have hLenEq : S.slots.specs.length = ms.length := by simp [TxSlotBundle.specs, txAccSpecs_length]
  rw [CheckedDispatch.bind_ok hv.parseIxOnly_valid]
  dsimp only
  rw [CheckedDispatch.bind_ok ((require_ok_iff _ _ () _ _).mpr ⟨g5, rfl⟩)]
  exact (CheckedDispatch.bind_ok (nc 0 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 1 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 2 (by decide))).trans
    ((CheckedDispatch.bind_ok (nc 3 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 0 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 1 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 2 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 3 (by decide))).trans
    ((CheckedDispatch.bind_ok (nd 4 (by decide))).trans (by
      rw [hLenEq]
      rfl)))))))))

private theorem localStep_lamports {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)} {t : SvmState}
    (p : LocalStepPost P pid prog S dirty t) (i : Fin ms.length)
    (hw : metaIsWritable ms (S.slots.key i) = true) :
    ((commitTx c ms sg t).acctOrEmpty (S.slots.key i)).lamports = (S.slots.acct i).lamports := by
  have hRb := p.readback hw
  have hHdr := S.slots.hdr_unchanged_of_inDirtyDataSlots p.frame (S.writableSlot hw).1
  have hLamMem : t.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) =
      S.slots.sPre.readU64 (S.slots.slotPtr i.val + ABI.accLamportsOffset) := by
    have hSp := PromiseVaultDelayedExitFwd.hdrSpan (S.facts i.val i.isLt)
    have hByte (k : UInt64) (hk : k.toNat < 8) :
        t.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + k) =
        S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + k) := by
      refine (hHdr _ ?_).symm
      have hFn := hSp.field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)
      have hK : (S.slots.slotPtr i.val + ABI.accLamportsOffset + k).toNat =
          (S.slots.slotPtr i.val).toNat + ABI.accLamportsOffset.toNat + k.toNat := by
        have h1 : (S.slots.slotPtr i.val + ABI.accLamportsOffset).toNat =
            (S.slots.slotPtr i.val).toNat + ABI.accLamportsOffset.toNat := hFn.1
        have hLt : (S.slots.slotPtr i.val + ABI.accLamportsOffset).toNat + k.toNat < 2 ^ 64 := by
          have := hFn.2.1
          omega
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hLt, h1]
      exact ⟨by omega, by
        change (S.slots.slotPtr i.val + ABI.accLamportsOffset + k).toNat <
          (S.slots.slotPtr i.val).toNat + 88
        have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
        omega⟩
    unfold SvmState.readU64 SvmState.readU32
    have hb0 : t.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset) =
        S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset) := by
      simpa only [u64_add_0] using hByte 0 (by decide)
    have hb1 := hByte 1 (by decide)
    have hb2 := hByte 2 (by decide)
    have hb3 := hByte 3 (by decide)
    have hb4 := hByte 4 (by decide)
    have hb5 : t.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 1) =
        S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 1) := by
      rw [UInt64.add_assoc]
      exact hByte 5 (by decide)
    have hb6 : t.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 2) =
        S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 2) := by
      rw [UInt64.add_assoc]
      exact hByte 6 (by decide)
    have hb7 : t.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 3) =
        S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accLamportsOffset + 4 + 3) := by
      rw [UInt64.add_assoc]
      exact hByte 7 (by decide)
    rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  exact hRb.lamports_eq_read.trans (hLamMem.trans (S.facts i.val i.isLt).lamports)

theorem op5_request_exact
    {c : Chain} {vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
    {ix : ByteArray} {pid : Pubkey} {pnl : UInt64}
    (S : LocalTxSetup c (exitMetas vault receipt owner false
      (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) [owner] ix pid)
    (funded : Funded c (exitMetas vault receipt owner false
      (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)))
    (hLedger : LedgerFunds c)
    (R : Bound pid vault receipt owner c) (N : Pinned vault pfl perc c)
    (F : PortfolioReady c (exitMetas vault receipt owner false
      (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)) pfl perc pnl)
    (navFit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64)
    (tag : byteArrayRead ix 0 = 5) (len : 9 ≤ ix.size)
    (pos : 0 < ixReq ix) (le : ixReq ix ≤ (recOf c receipt).shares)
    (tot : (recOf c receipt).shares ≤ (vaultOf c vault).totalShares)
    (dead : DEAD_PV_SHARES ≤ (vaultOf c vault).totalShares - ixReq ix)
    (idle : (recOf c receipt).pending = 0)
    (due : c.slot.toNat + (vaultOf c vault).delay.toNat < 2 ^ 64)
    (fitPend : (vaultOf c vault).totalPending.toNat + (ixReq ix).toNat < 2 ^ 64) :
    let RM := exitMetas vault receipt owner false
      (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
    let cReq := runVault c pid RM [owner] ix
    vaultOk c pid RM [owner] ix = true ∧
    cReq.slot = c.slot ∧ cReq.unixTimestamp = c.unixTimestamp ∧
    recOf cReq receipt = requested c vault pfl ix (recOf c receipt) ∧
    vaultOf cReq vault = { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } ∧
    (cReq.acctOrEmpty vault).data =
      patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat
        (u64ToLeBytes ((vaultOf c vault).totalPending + ixReq ix)) ∧
    (∀ k, k ≠ vault → k ≠ receipt → cReq.accts k = c.accts k) ∧
    (∀ k, (cReq.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (cReq.acctOrEmpty k).executable = (c.acctOrEmpty k).executable ∧
      (cReq.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size) ∧
    LedgerFunds cReq := by
  let RM := exitMetas vault receipt owner false
    (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)
  have h5 : 5 ≤ RM.length := by simp [RM, exitMetas]
  have h5' : 5 ≤ (exitMetas vault receipt owner false
      (TxAccMeta.mk pfl false :: TxAccMeta.mk perc false :: mkts)).length := h5
  have vNeR : vault ≠ receipt :=
    S.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne Nat.zero_ne_one)
  obtain ⟨t, step, hRecT, hVaultT⟩ :=
    vault_request_withdraw_exists (P := wPolicy) S (wPolicy_signed [owner]) funded R N F
      navFit tag len pos le tot dead idle due fitPend
  have hOk : vaultOk c pid RM [owner] ix = true := by
    change Contract.succeeded (PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre) = true
    rw [step.run]
    rfl
  have hExec : runVault c pid RM [owner] ix = commitTx c RM [owner] t := step.exec
  have hRec : recOf (runVault c pid RM [owner] ix) receipt = requested c vault pfl ix (recOf c receipt) :=
    hExec ▸ hRecT
  have hVault : vaultOf (runVault c pid RM [owner] ix) vault =
      { vaultOf c vault with totalPending := (vaultOf c vault).totalPending + ixReq ix } :=
    hExec ▸ hVaultT
  have hLenPos : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) len
  have hOp : CheckedDispatch.OpcodeInput 5 ACC_MEM_LO S.slots.sPre :=
    ⟨_, _, _, _, TxBuilderAuto.parseIxOnly_ok S.slots, S.ixLen ▸ hLenPos,
      (u64_add_0 _ ▸ S.ixByte 0 hLenPos).trans tag⟩
  have hRoute : PercolatorVault.dispatch ACC_MEM_LO S.slots.sPre =
      PercolatorVault.requestAction.run
        (requestClock (UInt64.ofNat RM.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        (Query.cursor S requestIndex) S.slots.sPre := by
    refine (Percolator.Verify.TypedCertifiedPercolatorVault.dispatch_eq_of_opcode hOp).trans ?_
    change handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre = _
    have hEq : handleRequestWithdrawVault ACC_MEM_LO S.slots.sPre =
        (parseVault5RawLocal ACC_MEM_LO >>= fun (n, v, r, o, p, q, ix0, pid0) =>
          PercolatorVault.requestAction.run (requestClock n v p q)
            ⟨fun i : RequestPos => match i with
              | .vault => v | .receipt => r | .owner => o | .vaultPfl => p | .percProg => q, ix0, pid0⟩)
          S.slots.sPre := by
      simp only [handleRequestWithdrawVault, parseVault5RawLocal, bind_assoc, pure_bind]
      rfl
    rw [hEq, CheckedDispatch.bind_ok (parseVault5RawLocal_ok S h5)]
    exact congrArg (fun cur => PercolatorVault.requestAction.run
        (requestClock (UInt64.ofNat RM.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
        cur S.slots.sPre) (by
      congr 1
      funext i
      cases i
      all_goals rfl)
  have clockExec : TxForward.TxExecution (fun _ => False)
      (requestClock (UInt64.ofNat RM.length) (S.slots.slotPtr 0) (S.slots.slotPtr 3) (S.slots.slotPtr 4))
      S.slots.sPre fun r _ => r = c.slot := by
    have ck := (fwd_clock_of PercolatorVault.getClockSlot)
      S.slots.sPre (S.room (by decide)) (stack_aligned S)
    have room64 : StackRoom S.slots.sPre 264 := S.room (by decide)
    unfold requestClock
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [ck.1]
    have hmem := ck.1.mem
    simp only [← Percolator.Verify.TypedEwmaAndOcoSpecs.ite_bind_solana]
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_mktStart S (i := 4) (by omega) hmem (UInt64.ofNat RM.length - 5)]
    refine fwd_ctx room64 ck.2 fun m s5 fS top ctx room5 => ?_
    have acc5 := hmem.trans_same fS
    show TxForward.TxExecution _ _ _ _
    svm_fwd_step using [fwd_nav S (iv := 0) (ip := 3) (iq := 4) (by omega) (by omega) (by omega)
      rfl rfl rfl N (Nat.le_of_eq R.vSize.symm) (reqFresh_of_ready S h5 N.size F) navFit acc5 top ctx room5]
    exact ⟨c.slot, _, TxForward.fwd_pure _ c.slot, rfl⟩
  obtain ⟨_, wClk, time, rfl⟩ := clockExec
  have ver := PercolatorVault.requestAction.verify requestWithdrawVault_safe requestWithdrawVault_bounded
    S requestIndex STACK_MEM_HI c.slot time hRoute
  have hRef := Contract.refines (prog := PercolatorVault.dispatch) (ix := ix) ver.valid
  have hAccts : (runVault c pid RM [owner] ix).accts =
      (PercolatorVault.requestAction.model (Query.inputs c RM [owner] ix pid requestIndex) c.slot).commit
        ⟨pid, RM, [owner]⟩ c := by
    have h2 := hRef.2
    change (runVault c pid RM [owner] ix).accts =
      if vaultOk c pid RM [owner] ix = true then
        (PercolatorVault.requestAction.model (Query.inputs c RM [owner] ix pid requestIndex) c.slot).commit
          ⟨pid, RM, [owner]⟩ c
      else c.accts at h2
    rw [hOk] at h2
    exact h2
  have hEvalEx : ∃ fs1 fs2,
      PercolatorVault.requestAction.eval (Query.inputs c RM [owner] ix pid requestIndex) c.slot =
        .ok (fs1, fs2) ∧
      fs1 = [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)] := by
    have hEn : (PercolatorVault.requestAction.model (Query.inputs c RM [owner] ix pid requestIndex) c.slot).Enabled
        (fun _ _ => False) ⟨pid, RM, [owner]⟩ c.acctOrEmpty := hRef.1.mp hOk
    obtain ⟨⟨fs1, fs2⟩, hEv⟩ := (PercolatorVault.requestAction.enabled requestWithdrawVault_safe
      requestIndex c.slot).mp hEn
    obtain ⟨_, v, hQ, res, hC, hFs1, _⟩ := (Query.Update2.eval_ok ..).mp hEv
    svm_query_ok [PercolatorVault.requestAction, requestQuery] at hQ
    obtain ⟨_, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _, _, hV⟩ := hQ
    subst hV
    simp only [PercolatorVault.requestAction, requestCompute, requestComputeSpec,
      Query.inputs, requestIndex, exitMetas,
      Query.Scalar.eval_ok_bind, Query.Scalar.eval_ok_ite, Query.Scalar.eval_ok_pure,
      Query.Scalar.add] at hC
    obtain ⟨_, _, _, _, _, _, newPend, hPendAdd, hRes⟩ := hC
    have hNewPend : newPend = (vaultOf c vault).totalPending + ixReq ix := by
      dsimp only [List.getElem_cons_zero] at hPendAdd
      split at hPendAdd
      · exact (Except.ok.inj hPendAdd).symm
      · cases hPendAdd
    cases hRes
    rw [← hNewPend]
    exact ⟨fs1, fs2, hEv, hFs1.symm⟩
  obtain ⟨fs1, fs2, hEv, hFs1⟩ := hEvalEx
  have hMod : PercolatorVault.requestAction.model (Query.inputs c RM [owner] ix pid requestIndex) c.slot =
      (Contract.words vault [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)]).seq
        (Contract.words receipt fs2) := by
    unfold Query.Update2.model Query.Update2.contract
    rw [hEv, hFs1]
    rfl
  rw [hMod] at hAccts
  have hFrameK (k : Pubkey) (hNeV : k ≠ vault) (hNeR : k ≠ receipt) :
      (runVault c pid RM [owner] ix).accts k = c.accts k := by
    rw [congrFun hAccts k]
    unfold Contract.commit
    have hApp : ((Contract.words vault
        [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)]).seq
        (Contract.words receipt fs2)).apply c.acctOrEmpty k = c.acctOrEmpty k := by
      have hWordsNe (k0 : Pubkey) (fs : Contract.Words) (db : AccountDb) (hNe : k ≠ k0) :
          (Contract.words k0 fs).apply db k = db k := by
        induction fs generalizing db with
        | nil => rfl
        | cons f rest ih =>
          change (Contract.words k0 rest).apply
            ((Contract.store k0 f.1.toNat (u64ToLeBytes f.2)).apply db) k = db k
          rw [ih]
          simp [Contract.apply, hNe]
      change (Contract.words receipt fs2).apply
        ((Contract.words vault
          [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)]).apply
          c.acctOrEmpty) k = c.acctOrEmpty k
      rw [hWordsNe receipt fs2 _ hNeR, hWordsNe vault _ _ hNeV]
    rw [hApp]
    by_cases hWr : metaIsWritable RM k = true
    · simp only [hWr, ↓reduceIte]
      cases hLk : c.accts k with
      | none => simp [Chain.acctOrEmpty, hLk]
      | some a =>
        have hLam : a.lamports ≠ 0 := hLedger.1 k a hLk
        simp [Chain.acctOrEmpty, hLk, hLam]
    · simp only [hWr, Bool.false_eq_true, ↓reduceIte]
  have hVData : ((runVault c pid RM [owner] ix).acctOrEmpty vault).data =
      patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat
        (u64ToLeBytes ((vaultOf c vault).totalPending + ixReq ix)) := by
    have hWrV : metaIsWritable RM vault = true := S.metaWritable ⟨0, by omega⟩ rfl
    have hLamV : (c.acctOrEmpty vault).lamports ≠ 0 := funded ⟨0, by omega⟩ hWrV
    have hAppV : ((Contract.words vault
        [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)]).seq
        (Contract.words receipt fs2)).apply c.acctOrEmpty vault =
        { c.acctOrEmpty vault with
          data := patch (c.acctOrEmpty vault).data PvOff.totalPendingShares.toNat
            (u64ToLeBytes ((vaultOf c vault).totalPending + ixReq ix)) } := by
      have hWordsNe (fs : Contract.Words) (db : AccountDb) :
          (Contract.words receipt fs).apply db vault = db vault := by
        induction fs generalizing db with
        | nil => rfl
        | cons f rest ih =>
          change (Contract.words receipt rest).apply
            ((Contract.store receipt f.1.toNat (u64ToLeBytes f.2)).apply db) vault = db vault
          rw [ih]
          simp [Contract.apply, vNeR]
      change (Contract.words receipt fs2).apply
        ((Contract.words vault
          [(PvOff.totalPendingShares, (vaultOf c vault).totalPending + ixReq ix)]).apply
          c.acctOrEmpty) vault = _
      rw [hWordsNe fs2]
      simp [Contract.words, Contract.apply]
    unfold Chain.acctOrEmpty
    rw [congrFun hAccts vault]
    unfold Contract.commit
    rw [hWrV, hAppV]
    simp [hLamV]
    rfl
  have hShape (k : Pubkey) :
      ((runVault c pid RM [owner] ix).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      ((runVault c pid RM [owner] ix).acctOrEmpty k).executable = (c.acctOrEmpty k).executable ∧
      ((runVault c pid RM [owner] ix).acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size := by
    have hs := step.shape k
    rw [hExec]
    exact ⟨hs.owner, hs.executable, hs.size⟩
  have hPostLedger : LedgerFunds (runVault c pid RM [owner] ix) := by
    refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
    · by_cases hV : k = vault
      · have hEq : a = (runVault c pid RM [owner] ix).acctOrEmpty vault := by
          rw [hV] at ha
          simp [Chain.acctOrEmpty, ha]
        have hLam : a.lamports = (S.slots.acct ⟨0, by omega⟩).lamports := by
          rw [hEq, hExec]
          exact localStep_lamports step.toLocalStepPost ⟨0, by omega⟩
            (S.metaWritable ⟨0, by omega⟩ rfl)
        rw [hLam]
        exact funded ⟨0, by omega⟩ (S.metaWritable ⟨0, by omega⟩ rfl)
      · by_cases hR : k = receipt
        · have hEq : a = (runVault c pid RM [owner] ix).acctOrEmpty receipt := by
            rw [hR] at ha
            simp [Chain.acctOrEmpty, ha]
          have hLam : a.lamports = (S.slots.acct ⟨1, by omega⟩).lamports := by
            rw [hEq, hExec]
            exact localStep_lamports step.toLocalStepPost ⟨1, by omega⟩
              (S.metaWritable ⟨1, by omega⟩ rfl)
          rw [hLam]
          exact funded ⟨1, by omega⟩ (S.metaWritable ⟨1, by omega⟩ rfl)
        · rw [hFrameK k hV hR] at ha
          exact hLedger.1 k a ha
    · by_cases hV : k = vault
      · have hEq : a = (runVault c pid RM [owner] ix).acctOrEmpty vault := by
          rw [hV] at ha
          simp [Chain.acctOrEmpty, ha]
        have hSz : a.data.size = PvVault.size.toNat := by
          rw [hEq, (hShape vault).2.2, R.vSize]
        exact absurd (hSz.symm.trans hNat.2.1) (by decide)
      · by_cases hR : k = receipt
        · have hEq : a = (runVault c pid RM [owner] ix).acctOrEmpty receipt := by
            rw [hR] at ha
            simp [Chain.acctOrEmpty, ha]
          have hSz : a.data.size = PvRec.size.toNat := by
            rw [hEq, (hShape receipt).2.2, R.rSize]
          exact absurd (hSz.symm.trans hNat.2.1) (by decide)
        · rw [hFrameK k hV hR] at ha
          exact hLedger.2 k a ha hNat
  have hSlotEq : (runVault c pid RM [owner] ix).slot = c.slot := by
    rw [hExec]
    rfl
  have hTsEq : (runVault c pid RM [owner] ix).unixTimestamp = c.unixTimestamp := by
    rw [hExec]
    rfl
  exact ⟨hOk, hSlotEq, hTsEq, hRec, hVault, hVData, hFrameK, hShape, hPostLedger⟩

private theorem crankClockLegLocal {β : Type} {ch : Chain} {dex mkt pfl : Pubkey}
    {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    {i : UInt64} (wd : Wired S i)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx S.slots.sPre S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.dataPtr (S.slots.slotPtr 2))
      (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) i) D M H L)
    (hit : LegMatch S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 2)) M.marketId i)
    (first : ∀ j : UInt64, j.toNat < i.toNat →
      ¬ LegMatch S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 2)) M.marketId j)
    (hi : i.toNat < 8) (lk : L.market = mkt) (room : StackRoom S.slots.sPre 256)
    (cont : UInt64 → UInt64 → SolanaM β) :
    ∃ t1, Ctx S.slots.sPre t1 (AccountView.dataPtr (S.slots.slotPtr 0))
      (AccountView.dataPtr (S.slots.slotPtr 1)) (AccountView.dataPtr (S.slots.slotPtr 2))
      (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) i) D M H L ∧ StackRoom t1 216 ∧
      (Percolator.Core.Kernels.getClockSlot >>= fun cur =>
        Market.get_marketId (AccountView.dataPtr (S.slots.slotPtr 1)) >>= fun mid =>
        findLegLoop (AccountView.dataPtr (S.slots.slotPtr 2)) mid 0 >>= fun s =>
        SolanaM.require (s < MAX_LEGS) PErr.legNotFound >>= fun _ =>
        Leg.require_market (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) s)
          (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.marketMismatch >>=
        fun _ => cont cur s) S.slots.sPre = cont S.slots.sPre.slot i t1 := by
  obtain ⟨_, t1, cert, eqC, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) (stack_aligned S)
  have c1 := c.stackOnly (wd.pf.leg hi) cert.mem
  have kT : readPubkey t1 (AccountView.keyPtr (ptr S 1)) = mkt :=
    (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt wd.key.1.2) cert.mem fun x hx h => h.elim
      (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans wd.key.1.1 hx.1) lt)) id).trans wd.key.2
  have hClk : ∀ {γ : Type} (f : UInt64 → SolanaM γ),
      (Percolator.Core.Kernels.getClockSlot >>= f) S.slots.sPre = f S.slots.sPre.slot t1 :=
    fun _ => eqC ▸ bindRun (clock_eq cert.run)
  refine ⟨t1, c1, room_sub40 room sp1, ?_⟩
  rw [hClk, bindRun (rfl : Market.get_marketId (AccountView.dataPtr (S.slots.slotPtr 1)) t1 = .ok _ t1),
    show t1.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + Market.marketIdOff) = M.marketId from
      congrArg Market.marketId c1.rm,
    bindRun (findLegLoop_fwd _ _ i _ hi ((legMatch_stack wd.pf cert.mem _ hi).mpr hit) fun j hj h =>
      first j hj ((legMatch_stack wd.pf cert.mem _ (by omega)).mp h)),
    bindRun (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hi))),
    bindRun ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c1.rl).trans (lk.trans kT.symm), rfl⟩)]

/-- Op 10 (`RefreshLeg`) forward with preservation of ALL other leg slots `j ≠ i` and ALL
    non-crank accounts `k ∉ {dex, mkt, pfl}` directly on REAL `Percolator.Core.dispatch`. -/
theorem op10_refreshLeg_with_rest
    {ch : Chain} {dex mkt pfl : Pubkey} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {i : UInt64}
    (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (funded : Funded ch (crankMetas dex mkt pfl))
    (hLedger : LedgerFunds ch)
    (tag : ix.size = 1 ∧ byteArrayRead ix 0 = IxOp.refreshLeg)
    (w : CrankWire ch pid dex mkt pfl i)
    (status : (mktOf ch mkt).status = STATUS_ACTIVE ∨ (mktOf ch mkt).status = STATUS_WINDDOWN)
    (fit : SyncFits (legOf ch pfl i.toNat) (mktOf ch mkt) (hdrOf ch pfl))
    (settled : (legOf ch pfl i.toNat).posPnl = 0 ∧
      ((legOf ch pfl i.toNat).side ≠ SIDE_FLAT → 0 < (legOf ch pfl i.toNat).rawBasis.toNat →
        (legOf ch pfl i.toNat).entryK = kSideOf (mktOf ch mkt) (legOf ch pfl i.toNat).side)) :
    let ch2 := runCore ch pid (crankMetas dex mkt pfl) signers ix
    coreOk ch pid (crankMetas dex mkt pfl) signers ix = true ∧
    ch2.slot = ch.slot ∧ ch2.unixTimestamp = ch.unixTimestamp ∧
    ∃ nM nI,
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Landed ch2 dex mkt pfl i (dexOf ch dex) (mktOf ch mkt)
        (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
        (released (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → legOf ch2 pfl j.toNat = legOf ch pfl j.toNat) ∧
      (∀ k, k ≠ dex → k ≠ mkt → k ≠ pfl → ch2.accts k = ch.accts k) ∧
      (∀ k, (ch2.acctOrEmpty k).owner = (ch.acctOrEmpty k).owner ∧
        (ch2.acctOrEmpty k).executable = (ch.acctOrEmpty k).executable ∧
        (ch2.acctOrEmpty k).data.size = (ch.acctOrEmpty k).data.size) ∧
      LedgerFunds ch2 := by
  have wd := wire S w
  have hi := w.slot
  suffices h : ∃ b t, handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ nM nI,
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t (dexOf ch dex) (mktOf ch mkt)
        (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
        (released (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i →
        Leg.read t (legPtrAt (dat S 2) j) = Leg.read S.slots.sPre (legPtrAt (dat S 2) j)) by
    obtain ⟨⟨⟩, t, run, nM, nI, hM, hI, q, hOther⟩ := h
    have e := q.exit S funded (wPolicy_signed signers) hi wd (tag.1 ▸ Nat.one_pos)
      ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans
        ((Percolator.Verify.TypedRefreshDslBridge.handleRefreshLegDsl_iff_old
          S.bounds (tag.1 ▸ Nat.le_refl 1) rfl rfl).mpr run))
    have hOk : coreOk ch pid (crankMetas dex mkt pfl) signers ix = true := by
      change Contract.succeeded (Core.dispatch ACC_MEM_LO S.slots.sPre) = true
      rw [e.1.run]
      rfl
    have hExec : runCore ch pid (crankMetas dex mkt pfl) signers ix =
        commitTx ch (crankMetas dex mkt pfl) signers t := e.1.exec
    have hOtherLegs (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ i) :
        legOf (runCore ch pid (crankMetas dex mkt pfl) signers ix) pfl j.toNat = legOf ch pfl j.toNat := by
      rw [hExec]
      obtain ⟨_, l3, r3⟩ := e.1.readArray (S.metaWritable ⟨2, by simp [crankMetas]⟩ rfl) pfl legLayout
        (svm_codec Leg)
        (Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) wd.fit.2.2) (by decide)
      have hPostJ := (congrArg (legLayout.readBytes (svm_codec Leg) · j.toNat)
        (congrArg ChainAcct.data (acctOrEmpty_of_lookup l3))).trans
        ((r3 j.toNat hj).trans ((congrArg (Leg.read t) (legLayout_ptr _ j)).trans (hOther j hj hne)))
      have hPreJ : Leg.read S.slots.sPre (legPtrAt (dat S 2) j) = legOf ch pfl j.toNat := by
        rw [← legLayout_ptr]
        exact (S.readArray ⟨2, by simp [crankMetas]⟩ legLayout (svm_codec Leg)
          (Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) wd.fit.2.2)
          (by decide) hj).trans
          (congrArg (legLayout.readBytes (svm_codec Leg) · j.toNat)
            (congrArg ChainAcct.data (S.acct_eq ⟨2, by simp [crankMetas]⟩ pfl)))
      exact hPostJ.trans hPreJ
    have hFrameK (k : Pubkey) (h0 : k ≠ dex) (h1 : k ≠ mkt) (h2 : k ≠ pfl) :
        (runCore ch pid (crankMetas dex mkt pfl) signers ix).accts k = ch.accts k := by
      rw [hExec]
      exact e.1.lookup (by simp [crankMetas, h0, h1, h2])
    have hShape (k : Pubkey) :
        ((runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty k).owner = (ch.acctOrEmpty k).owner ∧
        ((runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty k).executable =
          (ch.acctOrEmpty k).executable ∧
        ((runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty k).data.size =
          (ch.acctOrEmpty k).data.size := by
      rw [hExec]
      have hs := e.1.shape k
      exact ⟨hs.owner, hs.executable, hs.size⟩
    have hPostLedger : LedgerFunds (runCore ch pid (crankMetas dex mkt pfl) signers ix) := by
      refine ⟨fun k a ha => ?_, fun k a ha hNat => ?_⟩
      · by_cases h0 : k = dex
        · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty dex := by
            rw [h0] at ha
            simp [Chain.acctOrEmpty, ha]
          have hLam : a.lamports = (S.slots.acct ⟨0, by simp [crankMetas]⟩).lamports := by
            rw [hEq, hExec]
            exact localStep_lamports e.1.toLocalStepPost ⟨0, by simp [crankMetas]⟩
              (S.metaWritable ⟨0, by simp [crankMetas]⟩ rfl)
          rw [hLam]
          exact funded ⟨0, by simp [crankMetas]⟩ (S.metaWritable ⟨0, by simp [crankMetas]⟩ rfl)
        · by_cases h1 : k = mkt
          · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty mkt := by
              rw [h1] at ha
              simp [Chain.acctOrEmpty, ha]
            have hLam : a.lamports = (S.slots.acct ⟨1, by simp [crankMetas]⟩).lamports := by
              rw [hEq, hExec]
              exact localStep_lamports e.1.toLocalStepPost ⟨1, by simp [crankMetas]⟩
                (S.metaWritable ⟨1, by simp [crankMetas]⟩ rfl)
            rw [hLam]
            exact funded ⟨1, by simp [crankMetas]⟩ (S.metaWritable ⟨1, by simp [crankMetas]⟩ rfl)
          · by_cases h2 : k = pfl
            · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty pfl := by
                rw [h2] at ha
                simp [Chain.acctOrEmpty, ha]
              have hLam : a.lamports = (S.slots.acct ⟨2, by simp [crankMetas]⟩).lamports := by
                rw [hEq, hExec]
                exact localStep_lamports e.1.toLocalStepPost ⟨2, by simp [crankMetas]⟩
                  (S.metaWritable ⟨2, by simp [crankMetas]⟩ rfl)
              rw [hLam]
              exact funded ⟨2, by simp [crankMetas]⟩ (S.metaWritable ⟨2, by simp [crankMetas]⟩ rfl)
            · rw [hFrameK k h0 h1 h2] at ha
              exact hLedger.1 k a ha
      · by_cases h0 : k = dex
        · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty dex := by
            rw [h0] at ha
            simp [Chain.acctOrEmpty, ha]
          have hSz : a.data.size = Dex.size.toNat := by rw [hEq, (hShape dex).2.2, w.size.1]
          exact absurd (hSz.symm.trans hNat.2.1) (by decide)
        · by_cases h1 : k = mkt
          · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty mkt := by
              rw [h1] at ha
              simp [Chain.acctOrEmpty, ha]
            have hSz : a.data.size = Market.size.toNat := by rw [hEq, (hShape mkt).2.2, w.size.2.1]
            exact absurd (hSz.symm.trans hNat.2.1) (by decide)
          · by_cases h2 : k = pfl
            · have hEq : a = (runCore ch pid (crankMetas dex mkt pfl) signers ix).acctOrEmpty pfl := by
                rw [h2] at ha
                simp [Chain.acctOrEmpty, ha]
              have hSz : a.data.size = PflOff.size.toNat := by rw [hEq, (hShape pfl).2.2, w.size.2.2]
              exact absurd (hSz.symm.trans hNat.2.1) (by decide)
            · rw [hFrameK k h0 h1 h2] at ha
              exact hLedger.2 k a ha hNat
    exact ⟨hOk, hExec ▸ rfl, hExec ▸ rfl, nM, nI, hM, hI, hExec ▸ e.2, hOtherLegs, hFrameK, hShape, hPostLedger⟩
  have c := wd.ctx
  have room := S.room (k := 256) (by decide)
  obtain ⟨v, sp0⟩ : ∃ v, S.slots.sPre.stackSp = v := ⟨_, rfl⟩
  unfold handleRefreshLeg
  simp only [wd.up, wd.chk, wd.rq1, wd.rq2]
  kt
  ktr (by simpa using status)
  obtain ⟨t1, c, room, eq⟩ := crankClockLegLocal S wd c wd.hit wd.first hi w.link.2.2 room _
  rw [eq, ite_eq_right fun h => absurd (UInt64.le_iff_toNat_le.mp h) (by simp [S.ixLen, tag.1])]
  refine ExecOk.bind_of_eq rfl ?_
  rw [ite_eq_right (by decide)]
  refine ExecOk.bind_of_eq (require_succeeds _ _ _ (by decide)) ?_
  obtain ⟨t2, run2, nM, nI, -, hM, hI, c2, -⟩ :=
    settleAndRefreshLeg_fwd wd.pf hi _ false c (room.mono (by omega)) fit settled.2 settled.1
  refine ExecOk.bind_of_eq run2 ?_
  obtain ⟨t3, run3, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi t2
  refine ⟨(), t3, run3, nM, nI, hM, hI, (Post.ofCtx wd.pf hi c2).release wd.pf hi rel, ?_⟩
  intro j hj hne
  have hRelJ : Leg.read t3 (legPtrAt (dat S 2) j) = Leg.read t2 (legPtrAt (dat S 2) j) :=
    Leg.read_eq_of_memStackOr (wd.pf.leg hj).vl
      (fun x hx => rel.memory x fun k => hx (.inr k))
      (fun x h1 h2 => not_inSpan_of_spansDisjoint (legs_disj wd.pf hj hi hne) h2 h1)
  exact hRelJ.trans (c2.other_leg wd.pf hi hj hne.symm)

/-! ### 2. Issue `#248(b)` Matured Queued Exit on Flat Vault (`delay = 10 > 0`, `Or.inr` branch) -/

theorem requestWithdrawIx_size (req : UInt64) : (requestWithdrawIx req).size = 9 := rfl
theorem requestWithdrawIx_tag (req : UInt64) : byteArrayRead (requestWithdrawIx req) 0 = 5 := rfl
theorem requestWithdrawIx_req100k : ixReq (requestWithdrawIx 100000) = 100000 := by decide

private theorem flatReq_localSetup :
    LocalTxSetup (mkFlatChain 1000000 10 32)
      (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid) wSg
      (requestWithdrawIx 100000) wPid := by
  refine ⟨fun m0 hm => ?_, by decide, by decide, by decide⟩
  simp only [requestWithdrawMetas, List.map_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · rw [flat_A0, mkBytes_size]
    decide
  · rw [flat_A1, mkBytes_size]
    decide
  · rw [flat_A2]
    decide
  · rw [flat_A5, mkBytes_size]
    decide
  · rw [flat_A10]
    decide

private theorem flatReq_funded :
    Funded (mkFlatChain 1000000 10 32) (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid) := by
  intro i hi
  have hFin : ∀ x : Fin 5,
      metaIsWritable (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid)
        ((requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid)[x.val]'x.isLt).key = true →
      ((mkFlatChain 1000000 10 32).acctOrEmpty
        ((requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid)[x.val]'x.isLt).key).lamports ≠ 0 := by
    intro x hx
    match x with
    | ⟨0, _⟩ =>
      change (mkVaultA 10).lamports ≠ 0
      decide
    | ⟨1, _⟩ =>
      change wRecA.lamports ≠ 0
      decide
    | ⟨2, _⟩ =>
      have hF : metaIsWritable (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid) wOwnPk = false := by
        decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
    | ⟨3, _⟩ =>
      have hF : metaIsWritable (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid) wPflPk = false := by
        decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
    | ⟨4, _⟩ =>
      have hF : metaIsWritable (requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid) wCorePid = false := by
        decide
      exact absurd (hF ▸ hx) Bool.false_ne_true
  exact hFin i hi

private theorem flat_legSum_zero (cap : UInt64) (hCap : cap = 1000000 ∨ cap = 0) :
    TypedChainComposition.legSum Leg.posPnl (mkFlatPflA cap) = 0 := by
  have hZero : ∀ i < 8, (TypedChainComposition.legOf (mkFlatPflA cap) i).active = 0 :=
    mkFlatPfl_idle cap hCap
  have hRng : List.range MAX_LEGS.toNat = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  unfold TypedChainComposition.legSum
  rw [hRng]
  simp [hZero 0 (by omega), hZero 1 (by omega), hZero 2 (by omega), hZero 3 (by omega),
    hZero 4 (by omega), hZero 5 (by omega), hZero 6 (by omega), hZero 7 (by omega)]

/-- **Issue `#248(b)` Matured Queued Exit on Flat Vault (`delay = 10 > 0`, `Or.inr` branch):**
    Op 5 `RequestWithdrawVault(100_000)` at slot 32 -> advance to slot `32 + 10 = 42` ->
    REAL Op 3 `WithdrawVault(100_000)` settling `pay = 100_000` via real Core + SPL CPI! -/
theorem maturedQueuedExitFlatNV_proved : MaturedQueuedExitFlatNV := by
  let c0 := mkFlatChain 1000000 10 32
  let reqMs := requestWithdrawMetas wVaultPk wRecPk wOwnPk wPflPk wCorePid
  let reqIx := requestWithdrawIx 100000
  have hV0 := mkVaultRead 10 (Or.inr rfl)
  have hR0 := wRecRead
  have hP0 := mkFlatPflRead 1000000 (Or.inl rfl)
  have hBound : Bound wPid wVaultPk wRecPk wOwnPk c0 :=
    { vOwner := by rw [flat_A0]
      vSize := by
        rw [flat_A0]
        exact mkBytes_size ..
      vMagic := by
        rw [vaultOf, flat_A0]
        exact hV0.1
      rOwner := by rw [flat_A1]
      rSize := by
        rw [flat_A1]
        exact mkBytes_size ..
      rMagic := by
        rw [recOf, flat_A1]
        exact hR0.1
      rVault := by
        rw [recOf, flat_A1]
        exact hR0.2.1
      rMine := by
        rw [recOf, flat_A1]
        exact hR0.2.2.1 }
  have hPin : Pinned wVaultPk wPflPk wCorePid c0 :=
    { percKey := by
        rw [vaultOf, flat_A0]
        exact hV0.2.1
      pflKey := by
        rw [vaultOf, flat_A0]
        exact hV0.2.2.1
      owner := by rw [flat_A5]
      size := by
        rw [flat_A5]
        exact mkBytes_size ..
      magic := by
        rw [pflOf, flat_A5]
        exact hP0.1
      fits := by
        rw [pflOf, flat_A5, hP0.2.2.2.2.1, hP0.2.1]
        decide }
  have hReady : PortfolioReady c0 reqMs wPflPk wCorePid 0 :=
    ⟨by
        rw [flat_A5, flat_legSum_zero 1000000 (Or.inl rfl)]
        rfl,
      fun i hi hAct _ => absurd (flat_A5 1000000 10 32 ▸ mkFlatPfl_idle 1000000 (Or.inl rfl) i hi) hAct⟩
  obtain ⟨hOkReq, hReqSlot, hReqTs, hRecReq, hVaultReq, hVDataReq, hFrameReq, hShapeReq, hLedgerReq⟩ :=
    op5_request_exact (c := c0) (mkts := []) (pnl := 0) flatReq_localSetup flatReq_funded
      (flat_funded 1000000 10 32) hBound hPin hReady
      (by
        rw [equity, pflOf, flat_A5, hP0.2.2.2.2.1, hP0.2.1]
        decide)
      (requestWithdrawIx_tag 100000) (by decide)
      (by
        rw [requestWithdrawIx_req100k]
        decide)
      (by
        rw [requestWithdrawIx_req100k, recOf, flat_A1, hR0.2.2.2.1]
        decide)
      (by
        rw [recOf, vaultOf, flat_A0, flat_A1, hR0.2.2.2.1, hV0.2.2.2.1]
        decide)
      (by
        rw [requestWithdrawIx_req100k, vaultOf, flat_A0, hV0.2.2.2.1]
        decide)
      (by
        rw [recOf, flat_A1]
        exact hR0.2.2.2.2.2.1)
      (by
        rw [vaultOf, flat_A0, hV0.2.2.2.2.1]
        decide)
      (by
        rw [requestWithdrawIx_req100k, vaultOf, flat_A0, hV0.2.2.2.2.2.1]
        decide)
  let cReq := runVault c0 wPid reqMs wSg reqIx
  have hDelay0 : (readVault (c0.acctOrEmpty wVaultPk).data).withdrawDelaySlots = 10 := by
    rw [flat_A0]
    exact hV0.2.2.2.2.1
  let c1 : Chain := { cReq with slot := c0.slot + (readVault (c0.acctOrEmpty wVaultPk).data).withdrawDelaySlots }
  have hC1Slot : c1.slot = 42 := by
    change c0.slot + (readVault (c0.acctOrEmpty wVaultPk).data).withdrawDelaySlots = 42
    rw [hDelay0]
    rfl
  have hC1Accts : c1.accts = cReq.accts := rfl
  have hC1Acct (k : Pubkey) : c1.acctOrEmpty k = cReq.acctOrEmpty k := rfl
  have hC1Other (k : Pubkey) (hV : k ≠ wVaultPk) (hR : k ≠ wRecPk) :
      c1.acctOrEmpty k = c0.acctOrEmpty k := by
    unfold Chain.acctOrEmpty
    have hEq : c1.accts k = c0.accts k := hFrameReq k hV hR
    rw [hEq]
  have hShape1 (k : Pubkey) :
      (c1.acctOrEmpty k).owner = (c0.acctOrEmpty k).owner ∧
      (c1.acctOrEmpty k).executable = (c0.acctOrEmpty k).executable ∧
      (c1.acctOrEmpty k).data.size = (c0.acctOrEmpty k).data.size := hShapeReq k
  have hVData1 : (c1.acctOrEmpty wVaultPk).data =
      patch (mkVaultA 10).data PvOff.totalPendingShares.toNat (u64ToLeBytes 100000) := by
    have hD : (c1.acctOrEmpty wVaultPk).data =
        patch (c0.acctOrEmpty wVaultPk).data PvOff.totalPendingShares.toNat
          (u64ToLeBytes ((vaultOf c0 wVaultPk).totalPending + ixReq reqIx)) := hVDataReq
    rw [hD, flat_A0, vaultOf, flat_A0, hV0.2.2.2.2.2.1, requestWithdrawIx_req100k]
    rfl
  have hV1 : vaultOf c1 wVaultPk = { vaultOf c0 wVaultPk with totalPending := 100000 } := by
    have hV' : vaultOf c1 wVaultPk =
        { vaultOf c0 wVaultPk with totalPending := (vaultOf c0 wVaultPk).totalPending + ixReq reqIx } :=
      hVaultReq
    rw [hV', vaultOf, flat_A0, hV0.2.2.2.2.2.1, requestWithdrawIx_req100k]
    rfl
  have hR1_eq : recOf c1 wRecPk = requested c0 wVaultPk wPflPk reqIx (recOf c0 wRecPk) := hRecReq
  have hR1_shares : (recOf c1 wRecPk).shares = 500000 := by
    rw [hR1_eq]
    change (recOf c0 wRecPk).shares = 500000
    rw [recOf, flat_A1]
    exact hR0.2.2.2.1
  have hR1_owner : (recOf c1 wRecPk).owner = wOwnPk := by
    rw [hR1_eq]
    change (recOf c0 wRecPk).owner = wOwnPk
    rw [recOf, flat_A1]
    exact hR0.2.2.1
  have hR1_vault : (recOf c1 wRecPk).vault = wVaultPk := by
    rw [hR1_eq]
    change (recOf c0 wRecPk).vault = wVaultPk
    rw [recOf, flat_A1]
    exact hR0.2.1
  have hR1_magic : (recOf c1 wRecPk).magic = MAGIC_PVREC := by
    rw [hR1_eq]
    change (recOf c0 wRecPk).magic = MAGIC_PVREC
    rw [recOf, flat_A1]
    exact hR0.1
  have hR1_lastDep : (recOf c1 wRecPk).lastDeposit = 0 := by
    rw [hR1_eq]
    change (recOf c0 wRecPk).lastDeposit = 0
    rw [recOf, flat_A1]
    exact hR0.2.2.2.2.1
  have hR1_pend : (recOf c1 wRecPk).pending = 100000 := by
    rw [hR1_eq]
    exact requestWithdrawIx_req100k
  have hR1_unlock : (recOf c1 wRecPk).unlock = 42 := by
    rw [hR1_eq]
    change c0.slot + (vaultOf c0 wVaultPk).delay = 42
    rw [vaultOf, flat_A0, hV0.2.2.2.2.1]
    rfl
  have hR1_exitCap : (recOf c1 wRecPk).exitCap = 100000 := by
    rw [hR1_eq]
    change UInt64.ofNat (floorMulDiv (ixReq reqIx).toNat (equity (pflOf c0 wPflPk)).toNat
      (vaultOf c0 wVaultPk).totalShares.toNat) = 100000
    rw [requestWithdrawIx_req100k, equity, pflOf, vaultOf, flat_A5, flat_A0,
      hP0.2.2.2.2.1, hP0.2.1, hV0.2.2.2.1]
    decide
  have hV1_dex : byteArrayReadPubkey (c1.acctOrEmpty wVaultPk).data PvOff.dex.toNat = wDexPk := by
    rw [hVData1, patch_pubkey_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.1
  have hV1_bump : byteArrayRead (c1.acctOrEmpty wVaultPk).data PvOff.pdaBump.toNat = 255 := by
    rw [hVData1, patch_byte_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.2.2.1
  have hV1_lockup : byteArrayReadU64 (c1.acctOrEmpty wVaultPk).data PvOff.lockupSlots.toNat = 0 := by
    rw [hVData1, patch_u64_lt (by
      rw [mkBytes_size]
      decide) (by decide)]
    exact hV0.2.2.2.2.2.2.2.2.2
  have hPref1 : Prefix 11 c1 wFlatMetas wSg (withdrawVaultIx 100000) wPid := by
    refine ⟨agaveTxBounds_of_le c1 wFlatMetas wSg (withdrawVaultIx 100000) (by decide)
      (withdrawVaultIx_le64 100000) (fun m0 hm => ?_), by decide⟩
    rw [(hShape1 m0.key).2.2]
    simp only [wFlatMetas, withdrawVaultMetas, List.map_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [flat_A0, mkBytes_size]
      decide
    · rw [flat_A1, mkBytes_size]
      decide
    · rw [flat_A2]
      decide
    · rw [flat_A3, mkBytes_size]
      decide
    · rw [flat_A4, mkBytes_size]
      decide
    · rw [flat_A5, mkBytes_size]
      decide
    · rw [flat_A6]
      decide
    · rw [flat_A7, mkBytes_size]
      decide
    · rw [flat_A8, mkBytes_size]
      decide
    · rw [flat_A9]
      decide
    · rw [flat_A10]
      decide
  have hReqW : ixReq (withdrawVaultIx 100000) = 100000 := withdrawVaultIx_req 100000 (Or.inr rfl)
  have hBase1 : VaultWithdrawBase c1 wFlatMetas wSg (withdrawVaultIx 100000) wPid flat_lenM :=
    { ixLen := by
        rw [withdrawVaultIx_size]
        decide
      signed := List.mem_cons_self
      wrVault := by
        rw [flat_K0]
        decide
      wrRec := by
        rw [flat_K1]
        decide
      wrOwner := by
        rw [flat_K2]
        decide
      vaultOwner := by rw [flat_K0, (hShape1 wVaultPk).1, flat_A0]
      vaultSize := by
        rw [flat_K0, (hShape1 wVaultPk).2.2, flat_A0]
        exact mkBytes_size ..
      vaultMagic := by
        rw [flat_K0, hV1]
        change (vaultOf c0 wVaultPk).magic = MAGIC_PVAULT
        rw [vaultOf, flat_A0]
        exact hV0.1
      vaultPerc := by
        rw [flat_K0, flat_K10, hV1]
        change (vaultOf c0 wVaultPk).percProg = wCorePid
        rw [vaultOf, flat_A0]
        exact hV0.2.1
      vaultDex := by
        rw [flat_K0, flat_K4]
        exact hV1_dex
      vaultPfl := by
        rw [flat_K0, flat_K5, hV1]
        change (vaultOf c0 wVaultPk).portfolio = wPflPk
        rw [vaultOf, flat_A0]
        exact hV0.2.2.1
      tokProg := Or.inl rfl
      recOwner := by rw [flat_K1, (hShape1 wRecPk).1, flat_A1]
      recSize := by
        rw [flat_K1, (hShape1 wRecPk).2.2, flat_A1]
        exact mkBytes_size ..
      recMagic := by
        rw [flat_K1]
        exact hR1_magic
      recVault := by
        rw [flat_K0, flat_K1]
        exact hR1_vault
      recHolder := by
        rw [flat_K1, flat_K2]
        exact hR1_owner
      lockupFit := by
        rw [flat_K0, flat_K1, hR1_lastDep, hV1_lockup]
        decide
      lockupDone := by
        rw [flat_K0, flat_K1, hR1_lastDep, hV1_lockup, hC1Slot]
        decide
      pflOwner := by rw [flat_K5, flat_K10, hC1Other wPflPk (by decide) (by decide), flat_A5]
      pflSize := by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact mkBytes_size ..
      pflMagic := by
        rw [flat_K5, pflOf, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.1
      sameSlotOk := Or.inl (by
        rw [flat_K5, pflOf, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.2.2.2.2.2)
      burnPos := by
        rw [hReqW]
        decide
      pendCover := by
        rw [flat_K0, flat_K1, hV1, hR1_pend, hReqW]
        decide
      totCover := by
        rw [flat_K0, flat_K1, hV1, hR1_shares]
        change (500000 : UInt64) ≤ (vaultOf c0 wVaultPk).totalShares
        rw [vaultOf, flat_A0, hV0.2.2.2.1]
        decide
      deadKeep := by
        rw [flat_K0, hV1, hReqW]
        change DEAD_PV_SHARES ≤ (vaultOf c0 wVaultPk).totalShares - 100000
        rw [vaultOf, flat_A0, hV0.2.2.2.1]
        decide
      capFit := by
        rw [flat_K5, pflOf, hC1Other wPflPk (by decide) (by decide), flat_A5, hP0.2.2.2.2.1, hP0.2.1]
        decide
      liveFit := by
        rw [flat_K0, flat_K5, hV1, pflOf, hC1Other wPflPk (by decide) (by decide), flat_A5,
          hP0.2.2.2.2.1, hP0.2.1, hReqW]
        change (100000 : UInt64).toNat * (1000000 + (0 : UInt64)).toNat /
          (vaultOf c0 wVaultPk).totalShares.toNat < 2 ^ 64
        rw [vaultOf, flat_A0, hV0.2.2.2.1]
        decide
      capQuotFit := by
        dsimp only
        rw [flat_K0, flat_K1, hV1, hR1_shares, hReqW, hR1_pend, hR1_exitCap]
        change (if pvNeedCap (vaultOf c0 wVaultPk).delay 500000 100000 100000 != 0
            then 100000 else (0 : UInt64)).toNat *
            (100000 : UInt64).toNat /
            (if pvNeedCap (vaultOf c0 wVaultPk).delay 500000 100000 100000 != 0 then 100000 else (1 : UInt64)).toNat <
          2 ^ 64
        rw [vaultOf, flat_A0, hV0.2.2.2.2.1]
        decide }
  have hPayEq1 : (100000 : UInt64) = vaultWithdrawPayout c1 wVaultPk wRecPk wPflPk (withdrawVaultIx 100000) := by
    unfold vaultWithdrawPayout
    rw [hV1, hR1_pend, hR1_exitCap, pflOf, hC1Other wPflPk (by decide) (by decide), flat_A5, hReqW,
      hP0.2.2.2.2.1, hP0.2.1]
    change (100000 : UInt64) = _
    rw [vaultOf, flat_A0, hV0.2.2.2.1, hV0.2.2.2.2.1]
    decide
  have hLedger1 : VaultCoreLedger (m := 0) hPref1 flat_lenM wStack wLinked 100000 :=
    { noReentry := List.not_mem_nil
      directToken := by decide
      tokenProg := rfl
      wrDest := by
        rw [flat_K3]
        decide
      wrDex := by
        rw [flat_K4]
        decide
      wrPfl := by
        rw [flat_K5]
        decide
      wrDexVault := by
        rw [flat_K8]
        decide
      authMax := by
        rw [flat_K6, hC1Other wAuthPk (by decide) (by decide), flat_A6]
        decide
      tokenMax := by
        rw [flat_K9, hC1Other splTokenProgId (by decide) (by decide), flat_A9]
        decide
      trailMax := fun k => Fin.elim0 k
      authPda := by
        rw [flat_K0, flat_K6, hV1_bump]
        exact wAuthPk_valid.1
      authCurve := by
        rw [flat_K6]
        exact wAuthPk_valid.2
      dexOwner := by rw [flat_K4, flat_K10, hC1Other wDexPk (by decide) (by decide), flat_A4]
      dexNonExec := by rw [flat_K4, hC1Other wDexPk (by decide) (by decide), flat_A4]
      dexSize := by
        rw [flat_K4, hC1Other wDexPk (by decide) (by decide), flat_A4]
        exact mkBytes_size ..
      dexMagic := by
        rw [flat_K4, hC1Other wDexPk (by decide) (by decide), flat_A4]
        exact wDexRead.1
      dexMint := by
        rw [flat_K4, flat_K7, hC1Other wDexPk (by decide) (by decide), flat_A4]
        exact wDexRead.2.2.2.1
      dexVault := by
        rw [flat_K4, flat_K8, hC1Other wDexPk (by decide) (by decide), flat_A4]
        exact wDexRead.2.2.2.2.1
      dexTotalCap := by
        rw [flat_K4, hC1Other wDexPk (by decide) (by decide), flat_A4, wDexRead.2.2.2.2.2.2]
        decide
      dexBalance := by
        rw [flat_K4, hC1Other wDexPk (by decide) (by decide), flat_A4, wDexRead.2.2.2.2.2.1]
        decide
      pflNonExec := by rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
      pflDex := by
        rw [flat_K4, flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.2.2.1
      pflOwner := by
        rw [flat_K5, flat_K6, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.2.2.2.1
      pflCapital := by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5, hP0.2.2.2.2.1]
        decide
      pflExitGate := Or.inl (by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.2.2.2.2.2)
      destOwner := by
        rw [flat_K3, flat_K2, hC1Other wDestPk (by decide) (by decide), flat_A3]
        exact mkBytes_readPubkey 32 (by decide) _ (by decide)
      transfer := by
        rw [flat_K3, flat_K4, flat_K7, flat_K8, hC1Other wDestPk (by decide) (by decide),
          hC1Other wDexPk (by decide) (by decide), hC1Other wMintPk (by decide) (by decide),
          hC1Other wDexVaultPk (by decide) (by decide), flat_A3, flat_A4, flat_A7, flat_A8]
        exact wSplTransfer (by decide)
      vaultPda := by
        rw [flat_K4, flat_K10, flat_K8, hC1Other wDexPk (by decide) (by decide), flat_A4, wDexRead.2.1]
        exact wDexVaultPk_valid.1
      vaultCurve := by
        rw [flat_K8]
        exact wDexVaultPk_valid.2
      mktCountEq := by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5, hP0.2.2.2.2.2]
        decide
      mktLimit := by decide
      collatFresh := collatFresh_of_open flat_lenM
        (by
          rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
          exact mkBytes_size ..)
        (fun i hi hAct _ => by
          rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5] at hAct
          exact absurd (mkFlatPfl_idle 1000000 (Or.inl rfl) i hi) hAct) }
  have hClk1 : VaultClockReady c1 wFlatMetas 0 flat_lenM :=
    VaultClockReady.of_idle flat_lenM
      (by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact hP0.2.2.2.2.2)
      (by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5, hP0.2.2.2.2.1, hP0.2.1]
        decide)
      (fun i => by
        rw [flat_K5, hC1Other wPflPk (by decide) (by decide), flat_A5]
        exact mkFlatPfl_idleByte 1000000 (Or.inl rfl) i)
  have hLedgerFunds1 : LedgerFunds c1 := ⟨hLedgerReq.1, hLedgerReq.2⟩
  have hSettled := poly_cpi_settled c1 wFlatMetas wSg (withdrawVaultIx 100000) wPid 0 flat_lenM
    hPref1 (withdrawVaultIx_tag 100000) hBase1
    (by
      rw [flat_K1, hReqW, hR1_shares]
      decide)
    (Or.inr ⟨by
        rw [flat_K1, hR1_pend]
        decide,
      by
        rw [flat_K1, hReqW, hR1_pend]
        decide,
      by
        rw [flat_K1, hR1_unlock, hC1Slot]
        decide⟩)
    100000 (by decide) hPayEq1
    (by
      rw [flat_K1, hReqW, hR1_shares]
      decide)
    hLedgerFunds1 hLedger1 wCfg List.mem_cons_self hClk1 (by decide)
  have hRecLive1 : (c1.acctOrEmpty wRecPk).lamports ≠ 0 := by
    cases hLk : c1.accts wRecPk with
    | none =>
      exfalso
      have hSz := (hShape1 wRecPk).2.2
      rw [Chain.acctOrEmpty, hLk, flat_A1, mkBytes_size] at hSz
      exact absurd hSz (by decide)
    | some a =>
      rw [Chain.acctOrEmpty, hLk]
      exact hLedgerFunds1.1 wRecPk a hLk
  obtain ⟨hOkW, hEffW⟩ := withdrawPayEffects_of_settled (owner := wOwnPk)
    rfl rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hRecLive1 (by decide) hLedgerFunds1
    (by
      have hSz := (hShape1 wVaultPk).2.2
      rw [flat_A0, mkBytes_size] at hSz
      exact hSz)
    (by
      have hSz := (hShape1 wRecPk).2.2
      rw [flat_A1, mkBytes_size] at hSz
      exact hSz)
    (by
      rw [hReqW]
      decide)
    (by
      rw [hReqW]
      change (100000 : UInt64) ≠ (recOf c1 wRecPk).shares
      rw [hR1_shares]
      decide)
    hSettled
  rw [hReqW] at hEffW
  exact ⟨c0, c1, wPid, wCorePid, wVaultPk, wRecPk, wOwnPk, wDestPk, wDexPk, wPflPk, wAuthPk,
    wMintPk, wDexVaultPk, splTokenProgId, 100000, 100000, 100000,
    by
      rw [hDelay0]
      decide,
    hOkReq, rfl,
    by
      rw [hC1Slot]
      decide,
    by
      change (0 : UInt64) < (recOf c1 wRecPk).pending
      rw [hR1_pend]
      decide,
    by
      change (recOf c1 wRecPk).unlock ≤ c1.slot
      rw [hR1_unlock, hC1Slot]
      decide,
    by decide, hOkW, hEffW⟩


end Percolator.Vault.Proofs
