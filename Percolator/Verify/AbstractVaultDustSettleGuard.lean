import Percolator.Verify.TypedVaultAmmRewards

/-!
Issue #194 (`handleSettleMaturedWithdrawVault`, Op 9): universal safety of the PERMISSIONLESS settlement of a
matured queued withdrawal, read off every successful compiled run.

* `compiled_settle_pays_request_owner`: the payout token account is an initialized SPL account whose `owner`
  field is `receipt.owner` and whose `mint` is the pinned `dex.quoteMint`. The `owner` account is the receipt
  owner's wallet and `dex` is the vault's pinned Dex. No signature is consulted anywhere in the handler.
* `compiled_settle_payout`: after the live NAV load, the payout side of Op 9 (`settleAfterNav`) burns the whole
  request, pays `min(live pro-rata NAV, exitCapPayout)` through the UNCONDITIONAL `pvExitCapLimit` queue gate
  and ends inside the `/ 5` exit gate (`SettleExitGate`) on the final state.
Maturity and the `totalPendingShares` decrement are in `AbstractVaultDustSettleAccounting`.
-/

open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedVaultAmmRewards

namespace Percolator.Verify.AbstractVaultDustSettleGuard

/-- The four leading accounts of Op 9 after `vault`: `receipt`, `owner`, `destTok`, `dex`. -/
def SettleAccounts (input : Ptr) (s : SvmState) (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (receipt owner destTok dex : AccountView) : Prop :=
  Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
  nextCursor vault s = .ok receipt s ∧ nextCursor receipt s = .ok owner s ∧
  nextCursor owner s = .ok destTok s ∧ nextCursor destTok s = .ok dex s

/-- Payout destination pin of Op 9: paid strictly to the request owner in the vault's collateral mint. -/
def SettlePaysOwner (s : SvmState) (vault receipt owner destTok dex : AccountView) : Prop :=
  readPubkey s (dataPtr destTok + 32) = readPubkey s (dataPtr receipt + PvRecOff.owner) ∧
  readPubkey s (dataPtr destTok) = readPubkey s (dataPtr dex + DexOff.quoteMint) ∧
  s.readU8 (dataPtr destTok + 108) = 1 ∧
  readPubkey s (dataPtr receipt + PvRecOff.owner) = readPubkey s (keyPtr owner) ∧
  readPubkey s (dataPtr receipt + PvRecOff.vault) = readPubkey s (keyPtr vault) ∧
  readPubkey s (keyPtr dex) = readPubkey s (dataPtr vault + PvOff.dex)

/-- **Op 9 pays strictly the request owner (Issue #194)**: every successful permissionless settle has
    `destTok.owner = receipt.owner`, `destTok.mint = dex.quoteMint` on the vault's pinned `dex`, an
    initialized `destTok`, and the `owner` account equal to the receipt owner (rent refund target). -/
theorem compiled_settle_pays_request_owner {input : Ptr} {s t : SvmState}
    (h : handleSettleMaturedWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (receipt owner destTok dex : AccountView),
      SettleAccounts input s n vault ix progId receipt owner destTok dex ∧
      SettlePaysOwner s vault receipt owner destTok dex := by
  unfold handleSettleMaturedWithdrawVault at h
  svm_symexec h using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, checkSplTokenOwnerPtr]
  exact ⟨n, vault, ix, progId, receipt, owner, destTok, dex, ⟨hparse, hcursor, hcursor_1, hcursor_2, hcursor_3⟩,
    hreq_29, hreq_30, hreq_28, hreq_25, hreq_24, hreq_20⟩

/-- `WithdrawVault`'s `/ 5` exit gate as enforced on the final state of Op 9 (zero-payout burns are exempt). -/
def SettleExitGate (f : Ptr) (payout : UInt64) (t : SvmState) : Prop :=
  payout = 0 ∨ t.readU64 (f + PflOff.totalIm) = 0 ∨
    t.readU64 (f + PflOff.totalIm) ≤
      (t.readU64 (f + PflOff.capital) + t.readU64 (f + PflOff.totalLockedMm)) / 5

/-- The exit gate is a pure check: it leaves the state unchanged and establishes `SettleExitGate`. -/
theorem compiled_settle_exit_gate {f : Ptr} {payout : UInt64} {sG t : SvmState}
    (h : pvRequireExitGate f payout sG = .ok () t) : t = sG ∧ SettleExitGate f payout t := by
  unfold pvRequireExitGate at h
  svm_symexec h
  subst hpost
  refine ⟨rfl, ?_⟩
  rcases hreq with (hz | hi) | hle
  · exact Or.inl hz
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hle)

/-- The eleven fixed accounts of Op 9 (same order as Op 3). -/
structure SettleAccs where
  vault : AccountView
  receipt : AccountView
  owner : AccountView
  destTok : AccountView
  dex : AccountView
  vaultPfl : AccountView
  vaultAuthPda : AccountView
  mint : AccountView
  dexVault : AccountView
  tokProg : AccountView
  percProg : AccountView

/-- Op 9 after the live NAV load: spot alignment, burn bounds, live payout, queue gate, share burn, receipt
    update, optional Core payout CPI and the exit gate. `pend` is the whole queued request. -/
def settleAfterNav (a : SettleAccs) (mCtx : Ptr) (pend curSlot cap mktStart nMkts : UInt64) : SolanaM Unit := do
  let vData := dataPtr a.vault
  let rData := dataPtr a.receipt
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx true
  let curSh ← loadU64 rData PvRecOff.shares
  let totSh ← loadU64 vData PvOff.totalShares
  SolanaM.require (pend <= curSh && curSh <= totSh && totSh - pend >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else LeanSVM.Math.mulDiv64 pend cap totSh
  let payout ← pvExitCapLimit rData pend livePayout curSlot
  accruePvReceipt rData curSlot
  storeU64 vData PvOff.totalShares (totSh - pend)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - pend) pend
  if payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  a.dex
    storeU64 accs7 8  a.vaultPfl
    storeU64 accs7 16 a.vaultAuthPda
    storeU64 accs7 24 a.destTok
    storeU64 accs7 32 a.mint
    storeU64 accs7 40 a.dexVault
    storeU64 accs7 48 a.tokProg
    let bump ← loadU8 vData PvOff.pdaBump
    cpiVaultTransfer7 a.percProg accs7 IxOp.withdrawCollateral payout (keyPtr a.vault) bump 1 mktStart nMkts
  pvRequireExitGate (dataPtr a.vaultPfl) payout

/-- Payout side of Op 9: burn bounds, live pro-rata NAV, the UNCONDITIONAL `pvExitCapLimit` queue gate run
    at state `sA` (`payout ≤ live` and `payout ≤ floor(pend * exitCapPayout / pending)`), receipt burn, and
    the final exit gate. -/
def SettlePayout (a : SettleAccs) (cap pend curSlot : UInt64) (aligned t : SvmState) : Prop :=
  ∃ (livePayout payout : UInt64) (sA sB sPre sPost sG : SvmState),
    pend ≤ aligned.readU64 (dataPtr a.receipt + PvRecOff.shares) ∧
    aligned.readU64 (dataPtr a.receipt + PvRecOff.shares) ≤
      aligned.readU64 (dataPtr a.vault + PvOff.totalShares) ∧
    DEAD_PV_SHARES ≤ aligned.readU64 (dataPtr a.vault + PvOff.totalShares) - pend ∧
    (cap = 0 → livePayout = 0) ∧
    (cap ≠ 0 → livePayout.toNat =
      pend.toNat * cap.toNat / (aligned.readU64 (dataPtr a.vault + PvOff.totalShares)).toNat) ∧
    pvExitCapLimit (dataPtr a.receipt) pend livePayout curSlot sA = .ok payout sB ∧
    (MathSpecs.StackRoom sA 8 → payout ≤ livePayout ∧
      payout.toNat ≤ pend.toNat * (sA.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat /
        (sA.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat) ∧
    pvApplyWithdrawReceipt a.receipt a.owner
      (aligned.readU64 (dataPtr a.receipt + PvRecOff.shares) - pend) pend sPre = .ok () sPost ∧
    pvRequireExitGate (dataPtr a.vaultPfl) payout sG = .ok () t ∧ t = sG ∧
    SettleExitGate (dataPtr a.vaultPfl) payout t

/-- **Op 9 payout (Issue #194)**: the settle tail burns exactly `pend`, pays at most the live pro-rata NAV and
    at most the request-time `exitCapPayout`, and its final state satisfies the `/ 5` exit gate. -/
theorem compiled_settle_payout {a : SettleAccs} {mCtx : Ptr} {pend curSlot cap mktStart nMkts : UInt64}
    {navOut t : SvmState} (h : settleAfterNav a mCtx pend curSlot cap mktStart nMkts navOut = .ok () t) :
    ∃ aligned, pvCheckDepositSpotAligned (dataPtr a.vault) a.vaultPfl a.percProg mCtx true navOut = .ok () aligned ∧
      (8 ≤ aligned.stackSp.toNat → SettlePayout a cap pend curSlot aligned t) := by
  obtain ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩ := a
  unfold settleAfterNav at h
  dsimp only at h ⊢
  obtain ⟨⟨⟩, aligned, hSpot, h⟩ := (bind_ok_iff ..).mp h
  refine ⟨aligned, hSpot, fun hroom2 => ?_⟩
  svm_symexec +split h
  all_goals
    obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
    svm_symexec h using [accruePvReceipt]
    obtain ⟨_, sPost, hApp, h⟩ := (bind_ok_iff ..).mp h
    have hG : ∃ sG, pvRequireExitGate (dataPtr vaultPfl) payout sG = .ok () t := by
      split at h
      · iterate 10 obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
        exact ⟨_, h⟩
      · exact ⟨sPost, h⟩
    obtain ⟨sG, hGate⟩ := hG
    obtain ⟨⟨burnLe, sharesLe⟩, reserve⟩ := ‹(_ ≤ _ ∧ _ ≤ _) ∧ _ - _ ≥ DEAD_PV_SHARES›
    refine ⟨_, payout, _, sB, _, sPost, sG, burnLe, sharesLe, reserve, fun hz => ?_, fun hne => ?_, hQ,
      fun room => (compiled_pv_exitCap_gate_and_cap room hQ).2.2.2, hApp, hGate,
      (compiled_settle_exit_gate hGate).1, (compiled_settle_exit_gate hGate).2⟩
  all_goals first | rfl | exact absurd hz ‹¬cap = 0› | exact absurd ‹cap = 0› hne | assumption

end Percolator.Verify.AbstractVaultDustSettleGuard

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDustSettleGuard."
