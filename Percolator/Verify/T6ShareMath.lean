/-
  Percolator.Verify.T6ShareMath
  **T6 + P11 (`lp_mint_le_prorata`, `lp_redeem_le_prorata`, `lp_roundtrip_no_profit`,
              `first_deposit_locks_donation`, `nav_ratio_trans`, `nav_ratio_pos_ins`,
              `nav_ratio_redemption_monotone`, `pv_withdraw_owner_gated`)**:

  Formal verification of LP share-pool math (delegating pure share-pool arithmetic directly
  to `LeanSVM.Verify.SharePool`) for BOTH `PercolatorVault` (`percolator_vault.so`,
  compact `PvOff = 264 B`) AND Percolator's per-market Insurance Pool (`Op 8`/`Op 9`),
  plus compiled `PercolatorVault.handleWithdrawVault` owner-gating (`pv_withdraw_owner_gated`).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.PercolatorVault

namespace Percolator.Verify.T6

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Verify.DoStep
open LeanSVM.Input
open Percolator
open Percolator.PercolatorVault
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: EXACT PRO-RATA LP SHARE-MATH THEOREMS (VIA `LeanSVM.Verify.SharePool`)
    =========================================================================== -/

/-- **T6A (`lp_mint_le_prorata` — Exact Non-Dilution on Deposit)**:
    For any existing pool (`nav > 0`) and deposit `amount`, `mintSh := (amount * totSh) / nav`
    satisfies `mintSh * nav ≤ amount * totSh` and `nav * (totSh + mintSh) ≤ (nav + amount) * totSh`. -/
theorem lp_mint_le_prorata (amount totSh nav : Nat) (hNav : 0 < nav) :
    let mintSh := (amount * totSh) / nav
    mintSh * nav ≤ amount * totSh ∧
    nav * (totSh + mintSh) ≤ (nav + amount) * totSh :=
  ⟨SharePool.sharesOf_mul_le amount totSh nav,
   match totSh with
   | 0 => by simp
   | n + 1 => SharePool.mint_nav_monotone amount (n + 1) nav (Nat.succ_pos n) hNav⟩

/-- **T6B (`lp_redeem_le_prorata` — Exact Pro-Rata Redemption Cap & Non-Dilution)**:
    For any pool (`totSh > 0`) and redemption `burnSh ≤ totSh`, `payout := (burnSh * nav) / totSh`
    satisfies `payout * totSh ≤ burnSh * nav`, `payout ≤ nav`, and `nav * (totSh - burnSh) ≤ (nav - payout) * totSh`. -/
theorem lp_redeem_le_prorata (burnSh totSh nav : Nat) (hTot : 0 < totSh) (hLe : burnSh ≤ totSh) :
    let payout := (burnSh * nav) / totSh
    payout * totSh ≤ burnSh * nav ∧
    payout ≤ nav ∧
    nav * (totSh - burnSh) ≤ (nav - payout) * totSh :=
  ⟨SharePool.redemptionOf_mul_le burnSh totSh nav,
   SharePool.redemptionOf_le_nav burnSh totSh nav hTot hLe,
   SharePool.burn_nav_monotone burnSh totSh nav hLe hTot⟩

/-- **T6C (`lp_roundtrip_no_profit` — Zero Round-Trip Rounding Arbitrage)**:
    Depositing `amount` into `(totSh, nav)` and immediately redeeming all `mintSh` shares
    always yields `payout ≤ amount`. -/
theorem lp_roundtrip_no_profit (amount totSh nav : Nat) (hTot : 0 < totSh) (hNav : 0 < nav) :
    let mintSh := (amount * totSh) / nav
    let payout := (mintSh * (nav + amount)) / (totSh + mintSh)
    payout ≤ amount :=
  SharePool.lp_roundtrip_no_profit amount totSh nav hTot hNav

/-- **T6D (`first_deposit_locks_donation` — Dead-Shares & Donation-Lock Anti-Inflation)**:
    On an empty pool with pre-existing donation `don` and initial deposit `amount > deadSh`,
    setting `newTotSh = don + amount` prevents capturing donated tokens under both
    `mintSh = amount` (Insurance Pool `Op 8`) and `mintSh = amount - deadSh` (`PercolatorVault`). -/
theorem first_deposit_locks_donation (don amount deadSh : Nat) (hAmt : deadSh < amount) :
    (amount * (don + amount)) / (don + amount) = amount ∧
    ((amount - deadSh) * (don + amount)) / (don + amount) = amount - deadSh ∧
    ((amount - deadSh) * (don + amount)) / (don + amount) ≤ amount :=
  SharePool.first_deposit_locks_donation_redemption don amount deadSh hAmt

/-! ===========================================================================
    SECTION 2: PER-SHARE NAV RATIO MONOTONICITY (P11)
    =========================================================================== -/

/-- **P11A (`nav_ratio_trans`)**: Transitivity of per-share NAV ratio when `S₁ > 0`. -/
theorem nav_ratio_trans {I₀ S₀ I₁ S₁ I₂ S₂ : Nat}
    (h01 : I₀ * S₁ ≤ I₁ * S₀) (h12 : I₁ * S₂ ≤ I₂ * S₁) (hS1 : 0 < S₁) :
    I₀ * S₂ ≤ I₂ * S₀ :=
  SharePool.nav_monotone_trans h01 h12 hS1

/-- **P11B (`nav_ratio_pos_ins`)**: Positive initial NAV + positive final shares + monotone ratio ⇒ `0 < I₁`. -/
theorem nav_ratio_pos_ins {I₀ S₀ I₁ S₁ : Nat}
    (hI0 : 0 < I₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) : 0 < I₁ :=
  SharePool.nav_monotone_pos_nav hI0 hS1 hNav

/-- **P11C (`nav_ratio_redemption_monotone`)**: Non-decreasing per-share NAV implies non-decreasing floored payout. -/
theorem nav_ratio_redemption_monotone {I₀ S₀ I₁ S₁ : Nat} (sh : Nat)
    (hS0 : 0 < S₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) :
    (sh * I₀) / S₀ ≤ (sh * I₁) / S₁ :=
  SharePool.nav_monotone_implies_redemption_monotone sh hS0 hS1 hNav

/-! ===========================================================================
    SECTION 3: COMPILED `PercolatorVault.handleWithdrawVault` AUTHORIZATION
    =========================================================================== -/

private theorem pureM_pvRequireNonDup (acc : AccountView) : PureM (PercolatorVault.requireNonDup acc) :=
  fun _ _ _ h => by
    unfold PercolatorVault.requireNonDup at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rcases do_rawReadU8_ok h1 with ⟨_, rfl⟩
    exact ((do_require_ok_iff ..).mp k1).2

private theorem pureM_isWritable (acc : AccountView) : PureM (AccountView.isWritable acc) :=
  fun _ _ _ h => by
    unfold AccountView.isWritable at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rcases do_rawReadU8_ok h1 with ⟨_, rfl⟩
    exact ((do_pure_ok_iff ..).mp k1).2

private theorem pureM_checkSplTokenProg (tokProg : AccountView) :
    PureM (PercolatorVault.checkSplTokenProg tokProg) :=
  fun _ _ _ h => by
    unfold PercolatorVault.checkSplTokenProg at h
    simp only [do_bind_ok_iff, loadU64_ok_iff, do_require_ok_iff] at h
    rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, rfl⟩
    rfl

private theorem pv_checkPvVault_ok {vault : AccountView} {progId : Ptr} {s s' : SvmState}
    (h : PercolatorVault.checkPvVault vault progId s = .ok () s') :
    accOwner s vault = readPubkey s progId ∧
    s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
    s.readU32 (AccountView.dataPtr vault + PvOff.magic) = MAGIC_PVAULT ∧ s' = s := by
  unfold PercolatorVault.checkPvVault AccountView.dataLen at h
  simp only [do_bind_ok_iff, pubkeyEq_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, do_require_ok_iff] at h
  rcases h with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hOwnB, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨hLenB, rfl⟩, _, _, ⟨rfl, rfl⟩, hMagB, rfl⟩
  exact ⟨of_decide_eq_true hOwnB, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB, rfl⟩

/-- **T6E (`pv_withdraw_owner_gated`)**:
    Directly on compiled v2 `PercolatorVault.handleWithdrawVault` (compact `PvOff.size = 264 B`,
    zero pause/strategist fields):
    EVERY succeeding vault withdrawal proves:
      - `owner` signed the transaction (`owner.isSigner ≠ 0`),
      - `vault` is owned by `progId` with `dataLen = PvOff.size (264)` and `magic = MAGIC_PVAULT`,
      - `receipt` is owned by `progId` with `dataLen = PvRecOff.size (88)` and `magic = MAGIC_PVREC`,
      - `accKey s vault = readPubkey s (receipt.dataPtr + PvRecOff.vault)`,
      - `accKey s owner = readPubkey s (receipt.dataPtr + PvRecOff.owner)`! -/
theorem pv_withdraw_owner_gated {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleWithdrawVault input s = .ok () s') :
    ∃ (n : UInt64) (vault receipt owner : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s progId ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (AccountView.dataPtr vault + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s progId ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_PVREC ∧
      accKey s vault = readPubkey s (AccountView.dataPtr receipt + PvRecOff.vault) ∧
      accKey s owner = readPubkey s (AccountView.dataPtr receipt + PvRecOff.owner) := by
  unfold PercolatorVault.handleWithdrawVault at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, vault, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor vault)] at k; rcases k with ⟨receipt, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor receipt)] at k; rcases k with ⟨owner, h3, k⟩
  repeat (rw [do_bind_pure_ok_iff (PureM.nextCursor _)] at k; rcases k with ⟨_, _, k⟩)
  repeat (rw [do_bind_pure_ok_iff (pureM_pvRequireNonDup _)] at k; rcases k with ⟨_, _, k⟩)
  -- `owner.isSigner`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hSigM, k⟩
  unfold AccountView.isSigner at hSigM
  simp only [do_bind_ok_iff, rawLoadU8_ok_iff, do_pure_ok_iff] at hSigM
  rcases hSigM with ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hSigB, k⟩
  -- writable & non-aliasing checks:
  repeat (rw [do_bind_pure_ok_iff (pureM_isWritable _)] at k; rcases k with ⟨_, _, k⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩)
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hAl, k⟩; rcases (pubkeyEq_ok_iff ..).mp hAl with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  -- `checkPvVault` + `percProg` / `dex` / `tokProg` checks:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hVlt, k⟩
  rcases pv_checkPvVault_ok hVlt with ⟨hVOwn, hVLen, hVMag, rfl⟩
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hp, k⟩
          rcases (pubkeyEq_ok_iff ..).mp hp with ⟨_, rfl⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩)
  rw [do_bind_pure_ok_iff (pureM_checkSplTokenProg _)] at k; rcases k with ⟨_, _, k⟩
  -- receipt owner, dataLen, magic, vault, owner checks:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr1, k⟩; rcases (pubkeyEq_ok_iff ..).mp hr1 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hROwnB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr2, k⟩; unfold AccountView.dataLen at hr2; rcases do_rawReadU64_ok hr2 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hRLenB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr3, k⟩; rcases do_readU32_ok hr3 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hRMagB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr4, k⟩; rcases (pubkeyEq_ok_iff ..).mp hr4 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hRVltB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr5, k⟩; rcases (pubkeyEq_ok_iff ..).mp hr5 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hRUserB, _⟩
  exact ⟨n, vault, receipt, owner, ix, progId,
    h0, h2, h3, bne_iff_ne.mp hSigB, hVOwn, hVLen, hVMag,
    of_decide_eq_true hROwnB, beq_iff_eq.mp hRLenB, beq_iff_eq.mp hRMagB,
    (of_decide_eq_true hRVltB).symm, (of_decide_eq_true hRUserB).symm⟩

/-! ===========================================================================
    SECTION 4: COMPILED `PercolatorVault` CROSS-DEX PINNING & FLOOR MARGIN PROOFS
    =========================================================================== -/

private theorem pureM_pvPubkeyIsZero (p : Ptr) : PureM (PercolatorVault.pvPubkeyIsZero p) :=
  fun _ _ _ h => by
    unfold PercolatorVault.pvPubkeyIsZero at h
    simp only [do_bind_ok_iff, loadU64_ok_iff, do_pure_ok_iff] at h
    rcases h with ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, rfl⟩
    rfl

private theorem pureM_isSigner (acc : AccountView) : PureM (AccountView.isSigner acc) :=
  fun _ _ _ h => by
    unfold AccountView.isSigner at h
    rw [do_bind_ok_iff] at h; rcases h with ⟨_, _, h1, k1⟩
    rcases do_rawReadU8_ok h1 with ⟨_, rfl⟩
    exact ((do_pure_ok_iff ..).mp k1).2

private theorem pv_computeMarginWithFloor_memAbove (effQty markPrice bps floor r : UInt64) (s s' : SvmState)
    (hSpLo : 16 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PercolatorVault.pvComputeMarginWithFloor effQty markPrice bps floor s = .ok r s') :
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold PercolatorVault.pvComputeMarginWithFloor at h
  split at h
  · rcases (do_pure_ok_iff ..).mp h with ⟨_, rfl⟩; exact fun _ _ => rfl
  · rcases (do_bind_ok_iff ..).mp h with ⟨n1, s1, h1, h2⟩
    have ⟨_, _, _, _, _, hSt1, _, hAbv1, _⟩ := MathSpecs.mulDiv64Ceil_full_spec effQty markPrice POS_SCALE n1 s s1 ⟨by omega, hSpHi⟩ h1
    rcases (do_bind_ok_iff ..).mp h2 with ⟨n2, s2, h3, h4⟩
    have ⟨_, _, _, _, _, _, _, hAbv2, _⟩ := MathSpecs.mulDiv64Ceil_full_spec n1 bps BPS_DEN n2 s1 s2 ⟨by have := hSt1.1; omega, Nat.le_trans hSt1.2 hSpHi⟩ h3
    rcases (do_pure_ok_iff ..).mp h4 with ⟨_, rfl⟩
    intro x hx
    exact (hAbv2 x (UInt64.le_iff_toNat_le.mpr hx)).trans (hAbv1 x (UInt64.le_iff_toNat_le.mpr hx))

/-- **T6F (`pv_setVaultMatcher_dex_pinned`)**:
    Directly on compiled `PercolatorVault.handleSetVaultMatcher`:
    EVERY succeeding matcher binding pins BOTH `ammCtx.percolatorProg == vault.percProg`
    AND `ammCtx.dex == vault.dex` (ruling out cross-DEX `marketId`-collision matcher pinning!). -/
theorem pv_setVaultMatcher_dex_pinned {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleSetVaultMatcher input s = .ok () s') :
    ∃ (n : UInt64) (vault payer vaultPfl vaultAuthPda percProg ammCtx : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok payer s ∧
      AccountView.nextCursor payer s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok percProg s ∧
      AccountView.nextCursor percProg s = .ok ammCtx s ∧
      accOwner s ammCtx = readPubkey s (AccountView.dataPtr vault + PvOff.allowedMatcherProg) ∧
      readPubkey s (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.percolatorProg) =
        readPubkey s (AccountView.dataPtr vault + PvOff.percProg) ∧
      readPubkey s (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.dex) =
        readPubkey s (AccountView.dataPtr vault + PvOff.dex) := by
  unfold PercolatorVault.handleSetVaultMatcher at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, vault, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor vault)] at k; rcases k with ⟨payer, h1, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor payer)] at k; rcases k with ⟨vaultPfl, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor vaultPfl)] at k; rcases k with ⟨vaultAuthPda, h3, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor vaultAuthPda)] at k; rcases k with ⟨percProg, h4, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor percProg)] at k; rcases k with ⟨mc, h5, k⟩
  repeat (rw [do_bind_pure_ok_iff (pureM_pvRequireNonDup _)] at k; rcases k with ⟨_, _, k⟩)
  rw [do_bind_pure_ok_iff (pureM_isSigner _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_isWritable _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hVlt, k⟩
  rcases pv_checkPvVault_ok hVlt with ⟨_, _, _, rfl⟩
  -- `percProg`, `vaultPfl` key + owner + dataLen + magic + matcherCtx == 0 checks:
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hp, k⟩
          rcases (pubkeyEq_ok_iff ..).mp hp with ⟨_, rfl⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩)
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hL1, k⟩; unfold AccountView.dataLen at hL1; rcases do_rawReadU64_ok hL1 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hM1, k⟩; rcases do_readU32_ok hM1 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_pvPubkeyIsZero _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  -- `mc` owner, dataLen, magic, `percolatorProg`, `dex`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hMcOwn, k⟩; rcases (pubkeyEq_ok_iff ..).mp hMcOwn with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMcOwnB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hL2, k⟩; unfold AccountView.dataLen at hL2; rcases do_rawReadU64_ok hL2 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hM2, k⟩; rcases do_readU32_ok hM2 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hMcProg, k⟩; rcases (pubkeyEq_ok_iff ..).mp hMcProg with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMcProgB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hMcDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hMcDex with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMcDexB, _⟩
  exact ⟨n, vault, payer, vaultPfl, vaultAuthPda, percProg, mc, ix, progId,
    h0, h1, h2, h3, h4, h5,
    of_decide_eq_true hMcOwnB, of_decide_eq_true hMcProgB, of_decide_eq_true hMcDexB⟩

/-- **T6G (`pv_takeoverLiquidate_dex_pinned`)**:
    Directly on compiled `PercolatorVault.handleVaultTakeoverLiquidate`:
    EVERY succeeding vault takeover liquidation pins BOTH `ammCtx.dex == vault.dex`
    AND `mkt.dex == vault.dex` (as well as `dex.key == vault.dex`)! -/
theorem pv_takeoverLiquidate_dex_pinned {input : Ptr} {s s' : SvmState}
    (h : PercolatorVault.handleVaultTakeoverLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (vault ammCtx dex mkt : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
      AccountView.nextCursor vault s = .ok ammCtx s ∧
      AccountView.nextCursor ammCtx s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧
      accKey s dex = readPubkey s (AccountView.dataPtr vault + PvOff.dex) ∧
      readPubkey s (AccountView.dataPtr ammCtx + OracleAmmMatcher.AmmOff.dex) =
        readPubkey s (AccountView.dataPtr vault + PvOff.dex) ∧
      readPubkey s (AccountView.dataPtr mkt + MktOff.dex) =
        readPubkey s (AccountView.dataPtr vault + PvOff.dex) := by
  unfold PercolatorVault.handleVaultTakeoverLiquidate at h
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, vault, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor vault)] at k; rcases k with ⟨ammCtx, h1, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor ammCtx)] at k; rcases k with ⟨dex, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor dex)] at k; rcases k with ⟨mkt, h3, k⟩
  repeat (rw [do_bind_pure_ok_iff (PureM.nextCursor _)] at k; rcases k with ⟨_, _, k⟩)
  repeat (rw [do_bind_pure_ok_iff (pureM_pvRequireNonDup _)] at k; rcases k with ⟨_, _, k⟩)
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hVlt, k⟩
  rcases pv_checkPvVault_ok hVlt with ⟨_, _, _, rfl⟩
  -- `percProg`, `dex`, `vaultPfl`, `vaultFeeTok`, `tokProg`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hP0, k⟩; rcases (pubkeyEq_ok_iff ..).mp hP0 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hDexK, k⟩; rcases (pubkeyEq_ok_iff ..).mp hDexK with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hDexKB, k⟩
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hp, k⟩
          rcases (pubkeyEq_ok_iff ..).mp hp with ⟨_, rfl⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩)
  rw [do_bind_pure_ok_iff (pureM_checkSplTokenProg _)] at k; rcases k with ⟨_, _, k⟩
  -- `vaultPfl` owner, dataLen, magic; `ammCtx` key, owner, dataLen, magic, `percolatorProg`, `dex`, `paused`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hp, k⟩; rcases (pubkeyEq_ok_iff ..).mp hp with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hL1, k⟩; unfold AccountView.dataLen at hL1; rcases do_rawReadU64_ok hL1 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hM1, k⟩; rcases do_readU32_ok hM1 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hp, k⟩
          rcases (pubkeyEq_ok_iff ..).mp hp with ⟨_, rfl⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩)
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hL2, k⟩; unfold AccountView.dataLen at hL2; rcases do_rawReadU64_ok hL2 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hM2, k⟩; rcases do_readU32_ok hM2 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hAP, k⟩; rcases (pubkeyEq_ok_iff ..).mp hAP with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hAmmDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hAmmDex with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hAmmDexB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hPau, k⟩; rcases do_readU8_ok hPau with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  -- `mkt` owner, dataLen, magic, `dex`:
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hMO, k⟩; rcases (pubkeyEq_ok_iff ..).mp hMO with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hL3, k⟩; unfold AccountView.dataLen at hL3; rcases do_rawReadU64_ok hL3 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hM3, k⟩; rcases do_readU32_ok hM3 with ⟨_, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hMktDex, k⟩; rcases (pubkeyEq_ok_iff ..).mp hMktDex with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMktDexB, _⟩
  exact ⟨n, vault, ammCtx, dex, mkt, ix, progId,
    h0, h1, h2, h3,
    of_decide_eq_true hDexKB, of_decide_eq_true hAmmDexB, of_decide_eq_true hMktDexB⟩

/-- **T6H (`pv_verifyLegMarketEntry_margin_ge_minMm`)**:
    Directly on compiled `PercolatorVault.verifyLegMarketEntryKLoop`:
    whenever a non-zero rawBasis leg (`rawB > 0`) passes live ADL/margin verification,
    the matched market's `minMm` floor is enforced (`minMm ≤ cachedMm`), even if post-ADL
    `effRaw = floor(rawB * adlSide / ADL_ONE)` truncates to `0`! -/
theorem pv_verifyLegMarketEntry_margin_ge_minMm
    {mktCur lp percProgKeyPtr curSlot rem : UInt64} {s s' : SvmState}
    (hRawPos : 0 < (s.readU64 (lp + LegOff.rawBasis)).toNat)
    (h : PercolatorVault.verifyLegMarketEntryKLoop mktCur lp percProgKeyPtr curSlot rem s = .ok () s') :
    ∃ mkt : AccountView,
      accKey s mkt = readPubkey s (lp + LegOff.market) ∧
      accOwner s mkt = readPubkey s percProgKeyPtr ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
        (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
      (24 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
       ACC_MEM_LO.toNat ≤ lp.toNat → lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64 →
       (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
         (s.readU64 (lp + LegOff.cachedMm)).toNat) := by
  suffices ∀ n : Nat, ∀ (cur r : UInt64), r.toNat = n →
      PercolatorVault.verifyLegMarketEntryKLoop cur lp percProgKeyPtr curSlot r s = .ok () s' →
      ∃ mkt : AccountView,
        accKey s mkt = readPubkey s (lp + LegOff.market) ∧
        accOwner s mkt = readPubkey s percProgKeyPtr ∧
        s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
          (s'.readU64 (lp + LegOff.cachedMm)).toNat ∧
        (24 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
         ACC_MEM_LO.toNat ≤ lp.toNat → lp.toNat + PflOff.legStride.toNat ≤ 2 ^ 64 →
         (s.readU64 (AccountView.dataPtr mkt + MktOff.minMm)).toNat ≤
           (s.readU64 (lp + LegOff.cachedMm)).toNat) from
    this rem.toNat mktCur rem rfl h
  intro n; induction n with
  | zero =>
    intro cur r hr hOk
    have hr0 : ¬ (r > 0) := fun hgt => by have := UInt64.lt_iff_toNat_lt.mp hgt; omega
    unfold PercolatorVault.verifyLegMarketEntryKLoop at hOk
    simp only [hr0, ↓reduceDIte] at hOk; cases hOk
  | succ k ih =>
    intro cur r hr hOk
    have hrPos : r > 0 := UInt64.lt_iff_toNat_lt.mpr (by change 0 < r.toNat; omega)
    unfold PercolatorVault.verifyLegMarketEntryKLoop at hOk
    simp only [hrPos, ↓reduceDIte] at hOk
    rw [do_bind_pure_ok_iff (pureM_pvRequireNonDup cur)] at hOk; rcases hOk with ⟨_, _, hOk⟩
    rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨eqB, s0, hEq, hOk⟩
    rcases (pubkeyEq_ok_iff ..).mp hEq with ⟨hEqB, hS0⟩; subst hEqB; subst s0
    by_cases hMatch : decide (readPubkey s (AccountView.keyPtr cur) = readPubkey s (lp + LegOff.market)) = true
    · simp only [hMatch, ↓reduceIte] at hOk
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hO, hOk⟩; rcases (pubkeyEq_ok_iff ..).mp hO with ⟨rfl, hS1⟩; subst s1
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨hOB, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hL, hOk⟩; unfold AccountView.dataLen at hL; rcases do_rawReadU64_ok hL with ⟨rfl, hS1⟩; subst s1
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨hLB, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hM, hOk⟩; rcases do_readU32_ok hM with ⟨rfl, hS1⟩; subst s1
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨hMB, hOk⟩
      -- peel side, kSide, entryK == kSide, lastOrac, postOracle check:
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, h1, hOk⟩; rcases do_readU8_ok h1 with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, h2, hOk⟩; rcases do_readU64_ok h2 with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, h3, hOk⟩; rcases do_readU64_ok h3 with ⟨rfl, hS1⟩; subst s1
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨_, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, h4, hOk⟩; rcases do_readU64_ok h4 with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, h5, hOk⟩; rcases do_readU8_ok h5 with ⟨rfl, hS1⟩; subst s1
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨_, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hR, hOk⟩; rcases do_readU64_ok hR with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hA, hOk⟩; rcases do_readU64_ok hA with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hP, hOk⟩; rcases do_readU64_ok hP with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hB, hOk⟩; rcases do_readU64_ok hB with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s1, hMin, hOk⟩; rcases do_readU64_ok hMin with ⟨rfl, hS1⟩; subst s1
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨effRaw, s1, hMd, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨expMm0, s2, hCm, hOk⟩
      rw [do_bind_ok_iff] at hOk; rcases hOk with ⟨_, s3, hLdCm, hOk⟩; rcases do_readU64_ok hLdCm with ⟨rfl, hS3⟩; subst s3
      rw [do_require_bind_ok] at hOk; rcases hOk with ⟨hEqExpB, hPure⟩
      rcases (do_pure_ok_iff ..).mp hPure with ⟨_, hS'⟩; subst hS'
      have hCmEq := beq_iff_eq.mp hEqExpB
      have hRawGt : decide (s.readU64 (lp + LegOff.rawBasis) > 0) = true :=
        decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by change (0 : UInt64).toNat < _; exact hRawPos))
      have hMinLe : (s.readU64 (AccountView.dataPtr cur + MktOff.minMm)).toNat ≤
          (s'.readU64 (lp + LegOff.cachedMm)).toNat := by
        rw [hCmEq]
        by_cases hLt : expMm0 < s.readU64 (AccountView.dataPtr cur + MktOff.minMm)
        · have hC : (decide (s.readU64 (lp + LegOff.rawBasis) > 0) && decide (expMm0 < s.readU64 (AccountView.dataPtr cur + MktOff.minMm))) = true := by
            simp [hRawGt, hLt]
          simp only [hC, ↓reduceIte]; exact Nat.le_refl _
        · have hC : (decide (s.readU64 (lp + LegOff.rawBasis) > 0) && decide (expMm0 < s.readU64 (AccountView.dataPtr cur + MktOff.minMm))) = false := by
            simp [hRawGt, hLt]
          simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_of_not_lt fun hlt => hLt (UInt64.lt_iff_toNat_lt.mpr hlt)
      refine ⟨cur, of_decide_eq_true hMatch, of_decide_eq_true hOB, beq_iff_eq.mp hLB, beq_iff_eq.mp hMB, hMinLe, ?_⟩
      intro hSpLo hSpHi hLpLo hLpNW
      have ⟨_, _, _, _, hSt1, _, hAbv1, _⟩ := MathSpecs.mulDiv64_full_spec _ _ _ effRaw s s1 ⟨by omega, hSpHi⟩ hMd
      have hAbv2 := pv_computeMarginWithFloor_memAbove effRaw _ _ _ expMm0 s1 s' (by have := hSt1.1; omega) (Nat.le_trans hSt1.2 hSpHi) hCm
      have hCmOff : LegOff.cachedMm.toNat = 72 := rfl; have hLegSz : PflOff.legStride.toNat = 104 := rfl
      have hAdd := u64_add_toNat_noWrap (a := lp) (b := LegOff.cachedMm) (by omega)
      have hEqCm : s'.readU64 (lp + LegOff.cachedMm) = s.readU64 (lp + LegOff.cachedMm) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx; have h8 : (8 : UInt64).toNat = 8 := rfl
          exact (hAbv2 x (by omega)).trans (hAbv1 x (UInt64.le_iff_toNat_le.mpr (by omega)))
      rwa [← hEqCm]
    · simp only [hMatch, Bool.false_eq_true, ↓reduceIte] at hOk
      rw [do_bind_pure_ok_iff (PureM.nextCursor cur)] at hOk; rcases hOk with ⟨nxt, _, hOk⟩
      have h1 : (1 : UInt64).toNat = 1 := rfl
      exact ih nxt (r - 1) (by rw [u64_sub_toNat_noWrap (by omega), h1]; omega) hOk

end Percolator.Verify.T6
