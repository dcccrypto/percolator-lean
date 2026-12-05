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

end Percolator.Verify.T6
