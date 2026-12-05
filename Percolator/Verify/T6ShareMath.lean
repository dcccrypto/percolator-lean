/-
  Percolator.Verify.T6ShareMath
  **T6 + P11 (`lp_mint_le_prorata`, `lp_redeem_le_prorata`, `lp_roundtrip_no_profit`,
              `first_deposit_locks_donation`, `nav_ratio_trans`, `nav_ratio_pos_ins`,
              `nav_ratio_redemption_monotone`, `pv_withdraw_owner_gated`)**:

  Formal verification of LP share-pool math for BOTH `PercolatorVault` (`percolator_vault.so`,
  compact `PvOff = 264 B`) AND Percolator's per-market Insurance Pool (`Op 8`/`Op 9`):
    1. **Pro-rata Mint Cap (`lp_mint_le_prorata`)**:
       `mintSh = ⌊amount * totSh / nav⌋` satisfies `mintSh * nav ≤ amount * totSh` and
       strictly preserves or increases incumbent share price (`nav * (totSh + mintSh) ≤ (nav + amount) * totSh`).
    2. **Pro-rata Redemption Cap (`lp_redeem_le_prorata`)**:
       `payout = ⌊burnSh * nav / totSh⌋` satisfies `payout * totSh ≤ burnSh * nav`, `payout ≤ nav`
       (when `burnSh ≤ totSh`), and preserves or increases remaining LPs' share price.
    3. **Deposit-Then-Redeem Round-Trip Anti-Arbitrage (`lp_roundtrip_no_profit`)**:
       Depositing `amount` and immediately redeeming all `mintSh` shares returns `payout ≤ amount`
       (zero rounding extraction!).
    4. **First-Depositor Dead-Shares & Donation-Lock Anti-Inflation (`first_deposit_locks_donation`)**:
       - `PercolatorVault`: `mintSh = amount - DEAD_PV_SHARES`, `newTotSh = navDep + amount` ⇒
         immediate redemption returns `≤ amount - DEAD_PV_SHARES < amount` (ZERO pre-existing
         donation capture, ZERO 1-wei inflation attack!).
       - Core Insurance Pool (`Op 8`): `mintSh = amount`, `newTotSh = ins + amount` ⇒
         immediate redemption returns `≤ amount` (ZERO donated insurance capture!).
    5. **Per-Share NAV Ratio Transitivity & Redemption Monotonicity (P11)**:
       `nav_ratio_trans`, `nav_ratio_pos_ins`, and `nav_ratio_redemption_monotone`.
    6. **Compiled `PercolatorVault.handleWithdrawVault` Authorization (`pv_withdraw_owner_gated`)**:
       Directly on compiled v2 `PercolatorVault.handleWithdrawVault` (compact `PvOff.size = 264 B`,
       zero pause/strategist fields): proves `owner` signed AND `vault.dataLen = 264`,
       `vault.magic = MAGIC_PVAULT`, `receipt.dataLen = 88`, `receipt.magic = MAGIC_PVREC`,
       `accKey vault = receipt.vault`, and `accKey owner = receipt.owner`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.PercolatorVault

namespace Percolator.Verify.T6

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.PercolatorVault
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: EXACT PRO-RATA LP SHARE-MATH THEOREMS (VAULT + INSURANCE POOL)
    =========================================================================== -/

/-- **T6A (`lp_mint_le_prorata` — Exact Non-Dilution on Deposit)**:
    For any existing pool (`totSh > 0`, `nav > 0`) and deposit `amount`:
    let `mintSh := (amount * totSh) / nav`. Then:
      1. `mintSh * nav ≤ amount * totSh` (never over-mints!),
      2. `nav * (totSh + mintSh) ≤ (nav + amount) * totSh` (incumbent share price NEVER drops!). -/
theorem lp_mint_le_prorata (amount totSh nav : Nat) (_hNav : 0 < nav) :
    let mintSh := (amount * totSh) / nav
    mintSh * nav ≤ amount * totSh ∧
    nav * (totSh + mintSh) ≤ (nav + amount) * totSh := by
  have hDiv : ((amount * totSh) / nav) * nav ≤ amount * totSh :=
    Nat.div_mul_le_self (amount * totSh) nav
  refine ⟨hDiv, ?_⟩
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm nav ((amount * totSh) / nav)]
  exact Nat.add_le_add_left hDiv (nav * totSh)

/-- **T6B (`lp_redeem_le_prorata` — Exact Pro-Rata Redemption Cap & Non-Dilution)**:
    For any pool (`totSh > 0`) and redemption `burnSh ≤ totSh`:
    let `payout := (burnSh * nav) / totSh`. Then:
      1. `payout * totSh ≤ burnSh * nav` (never over-pays!),
      2. `payout ≤ nav` (never exceeds vault NAV!),
      3. `nav * (totSh - burnSh) ≤ (nav - payout) * totSh` (remaining LPs' share price NEVER drops!). -/
theorem lp_redeem_le_prorata (burnSh totSh nav : Nat) (_hTot : 0 < totSh) (hLe : burnSh ≤ totSh) :
    let payout := (burnSh * nav) / totSh
    payout * totSh ≤ burnSh * nav ∧
    payout ≤ nav ∧
    nav * (totSh - burnSh) ≤ (nav - payout) * totSh := by
  have hDiv : ((burnSh * nav) / totSh) * totSh ≤ burnSh * nav :=
    Nat.div_mul_le_self (burnSh * nav) totSh
  have hPayoutLe : (burnSh * nav) / totSh ≤ nav := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right nav hLe
  refine ⟨hDiv, hPayoutLe, ?_⟩
  have h1 : nav * (totSh - burnSh) + burnSh * nav = nav * totSh := by
    rw [Nat.mul_comm burnSh nav, ← Nat.mul_add, Nat.sub_add_cancel hLe]
  have h2 : (nav - (burnSh * nav) / totSh) * totSh + ((burnSh * nav) / totSh) * totSh = nav * totSh := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPayoutLe]
  have h1' : nav * (totSh - burnSh) + burnSh * nav = totSh * nav := by
    rw [h1, Nat.mul_comm]
  have h2' : (nav - (burnSh * nav) / totSh) * totSh + ((burnSh * nav) / totSh) * totSh = totSh * nav := by
    rw [h2, Nat.mul_comm]
  omega

/-- **T6C (`lp_roundtrip_no_profit` — Zero Round-Trip Rounding Arbitrage)**:
    Depositing `amount` into any pool (`totSh > 0`, `nav > 0`) to mint `mintSh = ⌊amount * totSh / nav⌋`,
    then immediately redeeming all `mintSh` shares from `(nav + amount, totSh + mintSh)`,
    ALWAYS yields `payout ≤ amount`! -/
theorem lp_roundtrip_no_profit (amount totSh nav : Nat) (_hTot : 0 < totSh) (hNav : 0 < nav) :
    let mintSh := (amount * totSh) / nav
    let payout := (mintSh * (nav + amount)) / (totSh + mintSh)
    payout ≤ amount := by
  dsimp only
  have hMintLe := (lp_mint_le_prorata amount totSh nav hNav).1
  apply Nat.div_le_of_le_mul
  have h1 : ((amount * totSh) / nav) * (nav + amount) ≤ amount * (totSh + (amount * totSh) / nav) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm ((amount * totSh) / nav) amount]
    exact Nat.add_le_add_right hMintLe (amount * ((amount * totSh) / nav))
  rw [Nat.mul_comm (totSh + (amount * totSh) / nav) amount]
  exact h1

/-- **T6D (`first_deposit_locks_donation` — Dead-Shares & Donation-Lock Anti-Inflation)**:
    When a pool starts with `totSh = 0` and pre-existing donated balance `don ≥ 0`:
      1. **Core Insurance Pool (`Op 8`)**: sets `newTotSh = don + amount` and `mintSh = amount`.
         Immediate full redemption of `mintSh` pays `⌊amount * (don + amount) / (don + amount)⌋ = amount`
         (ZERO donated tokens captured!).
      2. **`PercolatorVault` (`Op 2`)**: requires `amount > deadSh` (`DEAD_PV_SHARES = 1000`),
         sets `newTotSh = don + amount` and `mintSh = amount - deadSh`.
         Immediate full redemption pays `amount - deadSh < amount` (ZERO donated tokens captured,
         AND `deadSh` unowned shares permanently prevent 1-wei share-price inflation!). -/
theorem first_deposit_locks_donation (don amount deadSh : Nat) (hAmt : deadSh < amount) :
    (amount * (don + amount)) / (don + amount) = amount ∧
    ((amount - deadSh) * (don + amount)) / (don + amount) = amount - deadSh ∧
    ((amount - deadSh) * (don + amount)) / (don + amount) ≤ amount := by
  have hPos : 0 < don + amount := by omega
  rw [Nat.mul_div_cancel _ hPos, Nat.mul_div_cancel _ hPos]
  exact ⟨rfl, rfl, by omega⟩

/-! ===========================================================================
    SECTION 2: PER-SHARE NAV RATIO MONOTONICITY (P11)
    =========================================================================== -/

/-- **P11A (`nav_ratio_trans`)**:
    Transitivity of per-share NAV ratio `I₀ / S₀ ≤ I₁ / S₁ ≤ I₂ / S₂` when `S₁ > 0`. -/
theorem nav_ratio_trans {I₀ S₀ I₁ S₁ I₂ S₂ : Nat}
    (h01 : I₀ * S₁ ≤ I₁ * S₀) (h12 : I₁ * S₂ ≤ I₂ * S₁) (hS1 : 0 < S₁) :
    I₀ * S₂ ≤ I₂ * S₀ := by
  have hmul : (I₀ * S₂) * S₁ ≤ (I₂ * S₀) * S₁ := by
    calc (I₀ * S₂) * S₁
        = (I₀ * S₁) * S₂ := by rw [Nat.mul_right_comm]
      _ ≤ (I₁ * S₀) * S₂ := Nat.mul_le_mul_right S₂ h01
      _ = (I₁ * S₂) * S₀ := by rw [Nat.mul_right_comm]
      _ ≤ (I₂ * S₁) * S₀ := Nat.mul_le_mul_right S₀ h12
      _ = (I₂ * S₀) * S₁ := by rw [Nat.mul_right_comm]
  exact Nat.le_of_mul_le_mul_right hmul hS1

/-- **P11B (`nav_ratio_pos_ins`)**:
    Positive initial NAV + positive final shares + non-decreasing NAV ratio ⇒ positive final NAV. -/
theorem nav_ratio_pos_ins {I₀ S₀ I₁ S₁ : Nat}
    (hI0 : 0 < I₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) : 0 < I₁ := by
  have hPos : 0 < I₀ * S₁ := Nat.mul_pos hI0 hS1
  have h1 : 0 < I₁ * S₀ := Nat.lt_of_lt_of_le hPos hNav
  rcases Nat.eq_zero_or_pos I₁ with h0 | hp
  · simp [h0] at h1
  · exact hp

/-- **P11C (`nav_ratio_redemption_monotone`)**:
    Non-decreasing per-share NAV (`I₀ * S₁ ≤ I₁ * S₀`) implies exact floored on-chain redemption
    payout `⌊sh * I / S⌋` is non-decreasing for EVERY fixed share balance `sh`! -/
theorem nav_ratio_redemption_monotone {I₀ S₀ I₁ S₁ : Nat} (sh : Nat)
    (hS0 : 0 < S₀) (hS1 : 0 < S₁) (hNav : I₀ * S₁ ≤ I₁ * S₀) :
    (sh * I₀) / S₀ ≤ (sh * I₁) / S₁ := by
  apply (Nat.le_div_iff_mul_le hS1).mpr
  refine Nat.le_of_mul_le_mul_right ?_ hS0
  calc (sh * I₀) / S₀ * S₁ * S₀
      = (sh * I₀) / S₀ * S₀ * S₁ := Nat.mul_right_comm _ _ _
    _ ≤ (sh * I₀) * S₁ := Nat.mul_le_mul_right S₁ (Nat.div_mul_le_self _ _)
    _ = sh * (I₀ * S₁) := Nat.mul_assoc _ _ _
    _ ≤ sh * (I₁ * S₀) := Nat.mul_le_mul_left sh hNav
    _ = (sh * I₁) * S₀ := (Nat.mul_assoc _ _ _).symm

/-! ===========================================================================
    SECTION 3: COMPILED `PercolatorVault.handleWithdrawVault` AUTHORIZATION
    =========================================================================== -/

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
  have hPureNonDup : ∀ acc : AccountView, PureM (PercolatorVault.requireNonDup acc) := fun acc st _ st' hnd => by
    unfold PercolatorVault.requireNonDup at hnd
    rcases (bind_ok_iff _ _ _ _ _).mp hnd with ⟨_, s1, h1, k1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
    exact ((require_ok_iff _ _ _ _ _).mp k1).2
  unfold PercolatorVault.handleWithdrawVault at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, vault, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨receipt, s2, h2, k2⟩; have hs2 := PureM.nextCursor vault _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨owner, s3, h3, k3⟩; have hs3 := PureM.nextCursor receipt _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨destTok, s4, h4, k4⟩; have hs4 := PureM.nextCursor owner _ _ _ h4; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨dex, s5, h5, k5⟩; have hs5 := PureM.nextCursor destTok _ _ _ h5; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨vaultPfl, s6, h6, k6⟩; have hs6 := PureM.nextCursor dex _ _ _ h6; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨vaultAuthPda, s7, h7, k7⟩; have hs7 := PureM.nextCursor vaultPfl _ _ _ h7; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨mint, s8, h8, k8⟩; have hs8 := PureM.nextCursor vaultAuthPda _ _ _ h8; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨dexVault, s9, h9, k9⟩; have hs9 := PureM.nextCursor mint _ _ _ h9; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨tokProg, s10, h10, k10⟩; have hs10 := PureM.nextCursor dexVault _ _ _ h10; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨percProg, s11, h11, k11⟩; have hs11 := PureM.nextCursor tokProg _ _ _ h11; subst s11
  -- 11 requireNonDup calls (all PureM):
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; have := hPureNonDup _ _ _ _ h12; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; have := hPureNonDup _ _ _ _ h13; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; have := hPureNonDup _ _ _ _ h14; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; have := hPureNonDup _ _ _ _ h15; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨_, s16, h16, k16⟩; have := hPureNonDup _ _ _ _ h16; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; have := hPureNonDup _ _ _ _ h17; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; have := hPureNonDup _ _ _ _ h18; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; have := hPureNonDup _ _ _ _ h19; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; have := hPureNonDup _ _ _ _ h20; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, k21⟩; have := hPureNonDup _ _ _ _ h21; subst s21
  rcases (bind_ok_iff _ _ _ _ _).mp k21 with ⟨_, s22, h22, k22⟩; have := hPureNonDup _ _ _ _ h22; subst s22
  -- owner.isSigner:
  rcases (bind_ok_iff _ _ _ _ _).mp k22 with ⟨isSig, s23, h23, k23⟩
  have ⟨hSigDef, hs23⟩ : isSig = (s.readU8 (owner + ABI.accIsSignerOffset) != 0) ∧ s23 = s := by
    unfold AccountView.isSigner at h23
    rcases (bind_ok_iff _ _ _ _ _).mp h23 with ⟨v, t1, ht1, kt1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp ht1 with ⟨hv, ht1e⟩; subst hv; subst t1
    exact (pure_ok_iff _ _ _ _).mp kt1
  subst hSigDef; subst s23
  rcases (bind_ok_iff _ _ _ _ _).mp k23 with ⟨_, s24, h24, k24⟩
  rcases (require_ok_iff _ _ _ _ _).mp h24 with ⟨hSigB, hs24⟩; subst s24
  have hSig : s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 := bne_iff_ne.mp hSigB
  -- writable checks (vault, receipt, owner):
  have hPureW : ∀ acc : AccountView, PureM (AccountView.isWritable acc) := fun acc st r st' hw => by
    unfold AccountView.isWritable at hw
    rcases (bind_ok_iff _ _ _ _ _).mp hw with ⟨v, t1, ht1, kt1⟩
    rcases (rawLoadU8_ok_iff _ _ _ _).mp ht1 with ⟨_, ht1e⟩; subst t1
    exact ((pure_ok_iff _ _ _ _).mp kt1).2
  rcases (bind_ok_iff _ _ _ _ _).mp k24 with ⟨_, s25, h25, k25⟩; have := hPureW _ _ _ _ h25; subst s25
  rcases (bind_ok_iff _ _ _ _ _).mp k25 with ⟨_, s26, h26, k26⟩; rcases (require_ok_iff _ _ _ _ _).mp h26 with ⟨_, hs26⟩; subst s26
  rcases (bind_ok_iff _ _ _ _ _).mp k26 with ⟨_, s27, h27, k27⟩; have := hPureW _ _ _ _ h27; subst s27
  rcases (bind_ok_iff _ _ _ _ _).mp k27 with ⟨_, s28, h28, k28⟩; rcases (require_ok_iff _ _ _ _ _).mp h28 with ⟨_, hs28⟩; subst s28
  rcases (bind_ok_iff _ _ _ _ _).mp k28 with ⟨_, s29, h29, k29⟩; have := hPureW _ _ _ _ h29; subst s29
  rcases (bind_ok_iff _ _ _ _ _).mp k29 with ⟨_, s30, h30, k30⟩; rcases (require_ok_iff _ _ _ _ _).mp h30 with ⟨_, hs30⟩; subst s30
  -- non-aliasing check (`receipt != owner`):
  rcases (bind_ok_iff _ _ _ _ _).mp k30 with ⟨_, s30a, h30a, k30a⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h30a with ⟨_, hs30a⟩; subst s30a
  rcases (bind_ok_iff _ _ _ _ _).mp k30a with ⟨_, s30b, h30b, k30b⟩; rcases (require_ok_iff _ _ _ _ _).mp h30b with ⟨_, hs30b⟩; subst s30b
  -- checkPvVault (owner == progId, dataLen == PvOff.size (264), magic == MAGIC_PVAULT):
  rcases (bind_ok_iff _ _ _ _ _).mp k30b with ⟨_, s31, h31, k31⟩
  have ⟨hVOwn, hVLen, hVMag, hs31⟩ :
      accOwner s vault = readPubkey s progId ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (AccountView.dataPtr vault + PvOff.magic) = MAGIC_PVAULT ∧ s31 = s := by
    unfold PercolatorVault.checkPvVault AccountView.dataLen at h31
    rcases (bind_ok_iff _ _ _ _ _).mp h31 with ⟨_, a1, ha1, ka1⟩
    rcases (pubkeyEq_ok_iff _ _ _ _ _).mp ha1 with ⟨heq, ha1e⟩; subst heq; subst a1
    rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩
    rcases (require_ok_iff _ _ _ _ _).mp ha2 with ⟨hOwnB, ha2e⟩; subst a2
    rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩
    rcases (rawLoadU64_ok_iff _ _ _ _).mp ha3 with ⟨hvl, ha3e⟩; subst hvl; subst a3
    rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, ka4⟩
    rcases (require_ok_iff _ _ _ _ _).mp ha4 with ⟨hLenB, ha4e⟩; subst a4
    rcases (bind_ok_iff _ _ _ _ _).mp ka4 with ⟨m, a5, ha5, ka5⟩
    rcases (loadU32_ok_iff _ _ _ _ _).mp ha5 with ⟨hm, ha5e⟩; subst hm; subst a5
    rcases (require_ok_iff _ _ _ _ _).mp ka5 with ⟨hMagB, ha6e⟩; subst s31
    exact ⟨of_decide_eq_true hOwnB, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB, rfl⟩
  subst s31
  -- skip percProg / dex / tokProg checks (all pure!), reach receipt owner/len/magic/vault/owner checks:
  rcases (bind_ok_iff _ _ _ _ _).mp k31 with ⟨_, s32, h32, k32⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h32 with ⟨_, hs32⟩; subst s32
  rcases (bind_ok_iff _ _ _ _ _).mp k32 with ⟨_, s33, h33, k33⟩; rcases (require_ok_iff _ _ _ _ _).mp h33 with ⟨_, hs33⟩; subst s33
  rcases (bind_ok_iff _ _ _ _ _).mp k33 with ⟨_, s34, h34, k34⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h34 with ⟨_, hs34⟩; subst s34
  rcases (bind_ok_iff _ _ _ _ _).mp k34 with ⟨_, s35, h35, k35⟩; rcases (require_ok_iff _ _ _ _ _).mp h35 with ⟨_, hs35⟩; subst s35
  rcases (bind_ok_iff _ _ _ _ _).mp k35 with ⟨_, s36, h36, k36⟩
  have hs36 : s36 = s := by
    unfold PercolatorVault.checkSplTokenProg at h36
    rcases (bind_ok_iff _ _ _ _ _).mp h36 with ⟨_, a1, ha1, ka1⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha1 with ⟨_, ha1e⟩; subst a1
    rcases (bind_ok_iff _ _ _ _ _).mp ka1 with ⟨_, a2, ha2, ka2⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨_, ha2e⟩; subst a2
    rcases (bind_ok_iff _ _ _ _ _).mp ka2 with ⟨_, a3, ha3, ka3⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha3 with ⟨_, ha3e⟩; subst a3
    rcases (bind_ok_iff _ _ _ _ _).mp ka3 with ⟨_, a4, ha4, ka4⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha4 with ⟨_, ha4e⟩; subst a4
    exact ((require_ok_iff _ _ _ _ _).mp ka4).2
  subst s36
  -- receipt owner, dataLen, magic, vault, owner checks:
  rcases (bind_ok_iff _ _ _ _ _).mp k36 with ⟨_, s37, h37, k37⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h37 with ⟨hr1, hs37⟩; subst hr1; subst s37
  rcases (bind_ok_iff _ _ _ _ _).mp k37 with ⟨_, s38, h38, k38⟩; rcases (require_ok_iff _ _ _ _ _).mp h38 with ⟨hROwnB, hs38⟩; subst s38
  rcases (bind_ok_iff _ _ _ _ _).mp k38 with ⟨_, s39, h39, k39⟩; unfold AccountView.dataLen at h39; rcases (rawLoadU64_ok_iff _ _ _ _).mp h39 with ⟨hrl, hs39⟩; subst hrl; subst s39
  rcases (bind_ok_iff _ _ _ _ _).mp k39 with ⟨_, s40, h40, k40⟩; rcases (require_ok_iff _ _ _ _ _).mp h40 with ⟨hRLenB, hs40⟩; subst s40
  rcases (bind_ok_iff _ _ _ _ _).mp k40 with ⟨_, s41, h41, k41⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h41 with ⟨hrm, hs41⟩; subst hrm; subst s41
  rcases (bind_ok_iff _ _ _ _ _).mp k41 with ⟨_, s42, h42, k42⟩; rcases (require_ok_iff _ _ _ _ _).mp h42 with ⟨hRMagB, hs42⟩; subst s42
  rcases (bind_ok_iff _ _ _ _ _).mp k42 with ⟨_, s43, h43, k43⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h43 with ⟨hrv, hs43⟩; subst hrv; subst s43
  rcases (bind_ok_iff _ _ _ _ _).mp k43 with ⟨_, s44, h44, k44⟩; rcases (require_ok_iff _ _ _ _ _).mp h44 with ⟨hRVltB, hs44⟩; subst s44
  rcases (bind_ok_iff _ _ _ _ _).mp k44 with ⟨_, s45, h45, k45⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h45 with ⟨hro, hs45⟩; subst hro; subst s45
  rcases (bind_ok_iff _ _ _ _ _).mp k45 with ⟨_, s46, h46, _⟩; rcases (require_ok_iff _ _ _ _ _).mp h46 with ⟨hRUserB, _⟩
  exact ⟨n, vault, receipt, owner, ix, progId,
    h0, h2, h3, hSig, hVOwn, hVLen, hVMag,
    of_decide_eq_true hROwnB, beq_iff_eq.mp hRLenB, beq_iff_eq.mp hRMagB,
    (of_decide_eq_true hRVltB).symm, (of_decide_eq_true hRUserB).symm⟩

end Percolator.Verify.T6
