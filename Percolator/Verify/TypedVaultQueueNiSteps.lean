import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.TypedShareLedgerVault
import Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
import Percolator.Verify.TypedVaultDepositNavPost
import Percolator.Verify.AbstractVaultWithdrawPricing
import LeanSVM.Verify.Hygiene

/-!
# Compiled `PercolatorVault.dispatch` per-step lemmas for withdraw-queue NI
-/

namespace Percolator.Verify.TypedVaultQueueNiSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultWithdraw Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedVaultDepositNoDilution Percolator.Verify.TypedVaultDepositNavPost
open Percolator.Verify.AbstractVaultWithdrawPricing Percolator.Verify.TypedQueueNiMath

/-- On-chain serialized vault realized NAV `capital + totalLockedMm` read from
`vaultPfl` on `c : Chain`. Matches `loadFreshPvNav`'s first return value. -/
def vaultCapNav (c : Chain) (vaultPfl : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.capital.toNat).toNat +
    (byteArrayReadU64 (c.acctOrEmpty vaultPfl).data PflOff.totalLockedMm.toNat).toNat

/-- Structural liveness of the vault's Core LP portfolio account. -/
def isLiveVaultPfl (percProgId : Pubkey) (c : Chain) (vaultPfl : Pubkey) : Prop :=
  ∃ a, c.accts vaultPfl = some a ∧ a.owner = percProgId ∧
    a.data.size = PflOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO

/-- Minimal non-circular structural invariant for a bootstrapped `PercolatorVault`:
live vault account, live Core LP portfolio account, and positive `totalShares`. -/
def VaultLive (vaultProgId percProgId vault vaultPfl : Pubkey) (c : Chain) : Prop :=
  isLiveVault vaultProgId c vault ∧ isLiveVaultPfl percProgId c vaultPfl ∧
    0 < vaultTotalShares c vault

/-- `loadFreshPvNav` returns `totCap = vaultNavNat s pfl` (exact `capital + totalLockedMm`
with no wrap). -/
theorem loadFreshPvNav_totCap {vData mCtx slot : UInt64} {pfl perc : AccountView}
    {mode : UInt8} {totCap navDep : UInt64} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (pflSpan : SpanValid pfl.dataPtr PflOff.size)
    (run : loadFreshPvNav vData pfl perc mCtx slot mode s = .ok (totCap, navDep) t) :
    totCap.toNat = vaultNavNat s pfl := by
  have hFr := (vault_nav_stack room hi run).1
  have hCapEq : t.readU64 (pfl.dataPtr + PflOff.capital) =
      s.readU64 (pfl.dataPtr + PflOff.capital) := by
    have hSub := pflSpan.field_noWrap (by decide : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat)
    exact hFr.readU64_preserved (by omega) (by omega) (fun _ _ h => h.elim)
  have hLockEq : t.readU64 (pfl.dataPtr + PflOff.totalLockedMm) =
      s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := by
    have hSub := pflSpan.field_noWrap
      (by decide : PflOff.totalLockedMm.toNat + 8 ≤ PflOff.size.toNat)
    exact hFr.readU64_preserved (by omega) (by omega) (fun _ _ h => h.elim)
  unfold loadFreshPvNav at run
  svm_symexec run 10
  obtain ⟨posPnl, sScan, _, hTail⟩ := (bind_ok_iff ..).mp run
  svm_symexec hTail
  have hEqT : sScan = t := hpost.symm
  subst hEqT
  unfold vaultNavNat
  rw [← hCapEq, ← hLockEq]
  have hNoWrap : (sScan.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (sScan.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 := hadd
  have hTot : totCap = sScan.readU64 (pfl.dataPtr + PflOff.capital) +
      sScan.readU64 (pfl.dataPtr + PflOff.totalLockedMm) := by
    have h1 := congrArg Prod.fst hret
    exact h1
  rw [hTot, u64_add_toNat_noWrap hNoWrap]

/-- `hwB1` enforces `0 < burn ≤ cur ≤ totSh`, `DEAD_PV_SHARES ≤ totSh - burn`,
and `payout ≤ floor(burn * cap / totSh)` (for BOTH `delay = 0` and queued
`delay > 0` via `queued_payout_le_live`). -/
theorem withdraw_b1_payout_bound
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      let burn := s.readU64 (ix.ptr + 1)
      let cur := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
      let tot := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 24 ∧
      0 < burn.toNat ∧ burn.toNat ≤ cur.toNat ∧ cur.toNat ≤ tot.toNat ∧
      DEAD_PV_SHARES.toNat ≤ tot.toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * cap.toNat / tot.toNat ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) = tot - burn ∧
      u.cpiHandler = s.cpiHandler ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn cur payout mk nm u = .ok () t := by
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1 at run
  svm_symexec run 4
  have hBurnPos : 0 < (s.readU64 (ix.ptr + 1)).toNat := UInt64.lt_iff_toNat_lt.mp hreq.1.1.1
  have hBurnCur : (s.readU64 (ix.ptr + 1)).toNat ≤
      (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.1.2
  have hCurTot : (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq.1.2
  have hBurnTot : s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) :=
    UInt64.le_trans hreq.1.1.2 hreq.1.2
  have hDead : DEAD_PV_SHARES.toNat ≤
      (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
        (s.readU64 (ix.ptr + 1)).toNat := by
    have hD := UInt64.le_iff_toNat_le.mp hreq.2
    rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hBurnTot)] at hD
    exact hD
  have ⟨live, sL, hLFr, hLSt, hLCpi, hLiveLe, hB1b⟩ : ∃ (live : UInt64) (sL : SvmState),
      SymFrame (fun _ => False) s sL ∧ MathSpecs.StackStep s sL 8 ∧
      sL.cpiHandler = s.cpiHandler ∧
      live.toNat ≤ (s.readU64 (ix.ptr + 1)).toNat * cap.toNat /
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1b a slot (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares))
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) live mk nm sL = .ok () t := by
    by_cases hCap0 : cap = 0
    · simp only [hCap0, beq_self_eq_true, ↓reduceIte] at run
      obtain ⟨lv, sL, hPure, hTail⟩ := (bind_ok_iff ..).mp run
      obtain ⟨hLv, hEqS⟩ := (pure_ok_iff ..).mp hPure
      rw [hLv, hEqS] at hTail
      exact ⟨0, s, .refl _ _, .refl _ _, rfl, Nat.zero_le _, hTail⟩
    · have hBeq : (cap == 0) = false := beq_false_of_ne hCap0
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at run
      have hRm : MathSpecs.StackRoom s 8 := ⟨by omega, hi⟩
      svm_symexec run
      exact ⟨_, _, hframe, hstack.mono (by decide), by
        rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with hE | hE
        · rw [hE]
        · rw [hE]
          rfl, Nat.le_of_eq hmulDiv_2, run⟩
  unfold Percolator.Verify.TypedVaultWithdrawExists.hwB1b at hB1b
  obtain ⟨delay, sD, hDel, hB1b⟩ := (bind_ok_iff ..).mp hB1b
  obtain ⟨hDelEq, hSDEq⟩ := (loadU64_ok_iff ..).mp hDel
  rw [hSDEq] at hB1b
  obtain ⟨payout, sP, hQ, hB1b⟩ := (bind_ok_iff ..).mp hB1b
  have hPayLe : payout.toNat ≤
      (s.readU64 (ix.ptr + 1)).toNat * cap.toNat /
        (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (queued_payout_le_live hQ)) hLiveLe
  have hRmL : MathSpecs.StackRoom sL 16 := by
    have := hLSt.1
    exact ⟨by omega, Nat.le_trans hLSt.2 hi⟩
  have hQFrame : SymFrame (fun _ => False) sL sP ∧ MathSpecs.StackStep sL sP 16 ∧
      sP.cpiHandler = sL.cpiHandler := by
    unfold pvQueuedPayout pvExitCapLimit at hQ
    svm_symexec +split hQ
    all_goals
      refine ⟨by svm_frame_close,
        by first | exact hstack.mono (by decide) | exact hpost ▸ MathSpecs.StackStep.refl _ _, ?_⟩
      first
      | exact hpost ▸ rfl
      | rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with hE | hE
        · exact hE ▸ rfl
        · exact hE ▸ rfl
  have hHiP : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
    Nat.le_trans hQFrame.2.1.2 (Nat.le_trans hLSt.2 hi)
  unfold accruePvReceipt at hB1b
  svm_symexec +split hB1b
  all_goals
    refine ⟨payout, _, ?_, ?_, hBurnPos, hBurnCur, hCurTot, hDead, hPayLe, ?_, ?_, hB1b⟩
    · have h1 : MemStackOr s sP (fun _ => False) :=
        ((hLFr.trans hQFrame.1).to_memStackOr hi).weaken (fun _ h => h.elim id id)
      refine (h1.trans_union ?_).weaken (fun _ h => h.elim False.elim id)
      svm_frame_close
    · exact ((hLSt.trans hQFrame.2.1).trans hstack).mono (by decide)
    · svm_pres_close
    · simp_all only [writeU64_cpiHandler]

/-- Op 5 (`RequestWithdrawVault`), Op 6 (`CancelWithdrawVault`), or invalid/short
`PercolatorVault.dispatch` preserves `VaultLive`, `vaultTotalShares`, and
`vaultCapNav`. -/
theorem vault_queue_dispatch_preserves {vaultProgId percProgId vault vaultPfl : Pubkey}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} (hNe : percProgId ≠ vaultProgId)
    (bounds : AgaveTxBounds c metas sg ix)
    (opKind : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨
      10 ≤ (byteArrayRead ix 0).toNat)
    (live : VaultLive vaultProgId percProgId vault vaultPfl c) :
    let c' := executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      vaultTotalShares c' vault = vaultTotalShares c vault ∧
      vaultCapNav c' vaultPfl = vaultCapNav c vaultPfl := by
  have fromEffect {c' : Chain} (ne : Nonempty (VaultQueueEffect vaultProgId c c')) :
      VaultLive vaultProgId percProgId vault vaultPfl c' ∧
        vaultTotalShares c' vault = vaultTotalShares c vault ∧
        vaultCapNav c' vaultPfl = vaultCapNav c vaultPfl := by
    obtain ⟨e⟩ := ne
    obtain ⟨vLive, pflLive, hPos⟩ := live
    obtain ⟨pa, hpa, pOwn, pSz, pMag⟩ := pflLive
    have hPflNe : ¬ (vaultPfl = e.vault ∨ vaultPfl = e.receipt) := by
      rintro (rfl | rfl)
      · exact hNe (pOwn.symm.trans (congrArg ChainAcct.owner
          (Option.some.inj (hpa.symm.trans e.oldVault)) |>.trans e.vaultOwner))
      · exact hNe (pOwn.symm.trans (congrArg ChainAcct.owner
          (Option.some.inj (hpa.symm.trans e.oldRec)) |>.trans e.recOwner))
    obtain ⟨pa', hpa', pOwn', pData', _⟩ := e.frame.present vaultPfl pa hPflNe hpa
    have hPflLive' : isLiveVaultPfl percProgId c' vaultPfl :=
      ⟨pa', hpa', pOwn'.trans pOwn, pData' ▸ pSz, pData' ▸ pMag⟩
    have hNavEq : vaultCapNav c' vaultPfl = vaultCapNav c vaultPfl := by
      unfold vaultCapNav
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hpa', AgaveAuto.acctOrEmpty_eq_of_lookup hpa, pData']
    have hVault : isLiveVault vaultProgId c' vault ∧
        vaultTotalShares c' vault = vaultTotalShares c vault := by
      by_cases hEq : vault = e.vault
      · subst hEq
        obtain ⟨va, hva, _, _, _⟩ := vLive
        have hvEq := Option.some.inj (hva.symm.trans e.oldVault)
        subst hvEq
        refine ⟨⟨e.afterVault, e.newVault, e.vaultOwnerEq.trans e.vaultOwner,
          e.vaultSizeEq.trans e.vaultSize, e.vaultMagicEq.trans e.vaultMagic⟩, ?_⟩
        unfold vaultTotalShares
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup e.newVault,
          AgaveAuto.acctOrEmpty_eq_of_lookup e.oldVault, e.totalEq]
      · obtain ⟨va, hva, vOwn, vSz, vMag⟩ := vLive
        have hVNe : ¬ (vault = e.vault ∨ vault = e.receipt) := by
          rintro (rfl | rfl)
          · exact hEq rfl
          · have hSame := Option.some.inj (hva.symm.trans e.oldRec)
            have hSzEq := (congrArg (fun x : ChainAcct => x.data.size) hSame).trans e.recSize
            exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) (vSz.symm.trans hSzEq)
        obtain ⟨va', hva', vOwn', vData', _⟩ := e.frame.present vault va hVNe hva
        refine ⟨⟨va', hva', vOwn'.trans vOwn, vData' ▸ vSz, vData' ▸ vMag⟩, ?_⟩
        unfold vaultTotalShares
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup hva', AgaveAuto.acctOrEmpty_eq_of_lookup hva, vData']
    exact ⟨⟨hVault.1, hPflLive', hVault.2.symm ▸ hPos⟩, hVault.2, hNavEq⟩
  dsimp only
  rcases opKind with h0 | h5 | h6 | h9
  · rw [vault_compiled_invalid_eq bounds (Or.inl h0)]
    exact ⟨live, rfl, rfl⟩
  · by_cases hsz : ix.size = 0
    · rw [vault_compiled_invalid_eq bounds (Or.inl hsz)]
      exact ⟨live, rfl, rfl⟩
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        c metas sg ix vaultProgId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix vaultProgId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, h5] at read
      unfold executeChainTxnWithCpi
      dsimp only
      cases run : PercolatorVault.dispatch ACC_MEM_LO
          (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
      | err _ _ => exact ⟨live, rfl, rfl⟩
      | ok res post =>
        cases res
        exact fromEffect (vault_request_commit_effect bounds (vault_dispatch_request_run parsed read run))
  · by_cases hsz : ix.size = 0
    · rw [vault_compiled_invalid_eq bounds (Or.inl hsz)]
      exact ⟨live, rfl, rfl⟩
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        c metas sg ix vaultProgId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix vaultProgId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, h6] at read
      unfold executeChainTxnWithCpi
      dsimp only
      cases run : PercolatorVault.dispatch ACC_MEM_LO
          (serializeTxWithCpi c metas sg ix vaultProgId hCpi) with
      | err _ _ => exact ⟨live, rfl, rfl⟩
      | ok res post =>
        cases res
        exact fromEffect (vault_cancel_commit_effect bounds (vault_dispatch_cancel_run parsed read run))
  · rw [vault_compiled_invalid_eq bounds (Or.inr h9)]
    exact ⟨live, rfl, rfl⟩

/-- Stack frame and pointer bounds for `PercolatorVault.getClockSlot`. -/
theorem withdraw_clk_frame {s0 uClk : SvmState} {slot : UInt64}
    (hSp : s0.stackSp = STACK_MEM_HI) (hClk : PercolatorVault.getClockSlot s0 = .ok slot uClk) :
    STACK_MEM_HI.toNat - 40 ≤ uClk.stackSp.toNat ∧ uClk.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      MemStackOr s0 uClk (fun _ => False) := by
  have hRm : 40 < s0.stackSp.toNat := by
    rw [hSp]
    change 40 < STACK_MEM_HI.toNat
    decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    exact Nat.le_refl _
  obtain ⟨_, _, hSpEq, hFr, _⟩ := DoStep.do_getSlot_ok hRm hHi
    (Percolator.Verify.TypedVaultAmmRewards.pv_getClockSlot_eq _ _ _ hClk)
  have hSub : uClk.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [hSpEq, hSp, u64_sub_toNat_noWrap (by change 40 ≤ STACK_MEM_HI.toNat
                                             decide)]
    rfl
  refine ⟨by omega, by omega, fun x hx => hFr x (fun h => hx (Or.inl h))⟩

#print axioms loadFreshPvNav_totCap
#print axioms withdraw_b1_payout_bound
#print axioms vault_queue_dispatch_preserves

end Percolator.Verify.TypedVaultQueueNiSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiSteps."
