import Percolator.Verify.AbstractVaultDustSettleGuard

/-!
Issue #194 (`handleSettleMaturedWithdrawVault`, Op 9): maturity and queue accounting of every successful
permissionless settle, composed with the payout side (`AbstractVaultDustSettleGuard.compiled_settle_payout`).

* `compiled_settle_matured_accounting`: the request exists (`pendingWithdrawShares > 0`), the clock is past
  `withdrawUnlockSlot`, the receipt lockup holds, and `totalPendingShares` is rewritten to
  `total - pending` without underflow (the WHOLE request, never a caller-chosen amount). The run then
  loads the live NAV and continues with `settleAfterNav`, whose payout is `min(live, exitCapPayout)` and
  whose final state satisfies the `/ 5` exit gate.
-/

open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedVaultAmmRewards
open Percolator.Verify.AbstractVaultDustSettleGuard

namespace Percolator.Verify.AbstractVaultDustSettleAccounting

/-- Maturity and queue accounting of Op 9 at the clock state `sC`: a present request past its unlock slot,
    the receipt lockup, and an underflow-free rewrite of `totalPendingShares` to `total - pending` (`sW`). -/
def SettleMatured (vault receipt : AccountView) (curSlot : UInt64) (sC sW : SvmState) : Prop :=
  0 < (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
  sC.readU64 (dataPtr receipt + PvRecOff.withdrawUnlockSlot) ≤ curSlot ∧
  (sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
    (sC.readU64 (dataPtr vault + PvOff.lockupSlots)).toNat ≤ curSlot.toNat ∧
  (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat ∧
  sW = sC.writeU64 (dataPtr vault + PvOff.totalPendingShares)
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares) -
      sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares))

/-- The stored `totalPendingShares` is exactly `total - pending` as natural numbers (no wraparound). -/
theorem SettleMatured.pending_decrement {vault receipt : AccountView} {curSlot : UInt64} {sC sW : SvmState}
    (h : SettleMatured vault receipt curSlot sC sW) :
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares) -
      sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat -
      (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares) -
      sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat <
    (sC.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat := by
  obtain ⟨pos, _, _, le, _⟩ := h
  have eq := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
  exact ⟨eq, by omega⟩

/-- Full accounting conclusion of a successful Op 9 run. -/
def SettleAccounting (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr) (a : SettleAccs) (curSlot : UInt64) (sC : SvmState),
    Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s ∧
    nextCursor a.vault s = .ok a.receipt s ∧ nextCursor a.receipt s = .ok a.owner s ∧
    nextCursor a.owner s = .ok a.destTok s ∧
    PercolatorVault.getClockSlot s = .ok curSlot sC ∧
    (24 ≤ sC.stackSp.toNat → ∃ (sW : SvmState), SettleMatured a.vault a.receipt curSlot sC sW ∧
      ∃ (mCtx : Ptr) (pre navOut : SvmState) (cap nav : UInt64),
        loadFreshPvNav (dataPtr a.vault) a.vaultPfl a.percProg mCtx curSlot 0 pre = .ok (cap, nav) navOut ∧
        ∃ aligned,
          pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg mCtx true navOut = .ok () aligned ∧
          (8 ≤ aligned.stackSp.toNat → SettlePayout a cap
            (sC.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)) curSlot aligned t))

private instance (vData : Ptr) (vaultPfl : AccountView) (n : UInt64) :
    SvmPeel.PureOp (pvDepositMktCount vData vaultPfl n) := by
  unfold pvDepositMktCount
  infer_instance

/-- **Op 9 accounting (Issue #194)**: every successful permissionless settle is matured, removes exactly the
    whole request from `totalPendingShares`, pays `min(live pro-rata NAV, exitCapPayout)` and ends inside
    the `/ 5` exit gate. -/
theorem compiled_settle_matured_accounting {input : Ptr} {s t : SvmState}
    (h : handleSettleMaturedWithdrawVault input s = .ok () t) : SettleAccounting input s t := by
  unfold handleSettleMaturedWithdrawVault at h
  svm_symexec +split h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, checkSplTokenOwnerPtr]
  all_goals
    obtain ⟨curSlot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
    refine ⟨n, ix, progId,
      ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩,
      curSlot, sC, hparse, hcursor, hcursor_1, hcursor_2, hClk, fun hroom1 => ?_⟩
    svm_symexec h 4
    have hLock : (sC.readU64 (dataPtr receipt + PvRecOff.lastDepositSlot)).toNat +
        (sC.readU64 (vault.dataPtr + PvOff.lockupSlots)).toNat ≤ curSlot.toNat := by
      svm_u64_arith
    svm_symexec +split h
  all_goals
    obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
    have hTail : settleAfterNav
        ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
        mCtx (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)) curSlot cap _ _ navOut =
        .ok () t := h
    have hPos : 0 < (sC.readU64 (dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat := by
      have h0 := UInt64.lt_iff_toNat_lt.mp hreq_33
      rwa [UInt64.toNat_zero] at h0
    exact ⟨_, ⟨hPos, hreq_34, hLock, hsub, hsC₁⟩, mCtx, _, navOut, cap, nav, hNav, compiled_settle_payout hTail⟩

end Percolator.Verify.AbstractVaultDustSettleAccounting

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleAccounting."
