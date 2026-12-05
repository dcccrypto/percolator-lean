/-
  Percolator.Verify.T5OracleAuth
  **T5 + P3 (`op4_updateOracle_authenticated`, `checkFundingCfg_ok_spec`,
             `oracleAdapter_op{2,3,4}_always_fails`, `oracleAmm_op{1,3}_always_fails`,
             `oracleAdapter_crank_pins_market_and_prog`,
             `p3_compiled_handleUpdateOracle_speed_limit`,
             `p3_compiled_oracle_clamp_and_survival_slots`)**:

  Formal verification of oracle authentication, S2 runtime funding-config enforcement,
  zero-admin dispatch surfaces, and P3 compiled price speed-limit & survival-slot bounds
  directly on compiled `percolator-lean` v2:
    1. `Percolator.Program.handleUpdateOracle` (`Op 4`):
       - `oracleAuth` signed (`oracleAuth.isSigner ≠ 0`),
       - `mkt` owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
       - `accKey oracleAuth = mkt.oracleAuth` (birth-immutable; `Op 3` deleted → `PErr.invalidInstruction`),
       - `curSlot > mkt.lastOracleSlot` (strictly at most 1 oracle update per slot),
       - `0 < newPrice ≤ MAX_PRICE`,
       - **S2**: when loaded & `fundingCfg ≠ 0`, `checkFundingCfg` is enforced at runtime
         against `irrecFeeBps = (tradeFeeBps * rewardBps) / BPS_DEN`,
       - **P3**: loaded markets enforce `dt = 1` half-step pacing (`maxMoveBps >>> 1`),
         `natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN`, and 1-slot &
         `k`-slot survival above MM from IM.
    2. `Percolator.OracleAdapter` (`AdpOff`, compact `312 B`):
       - `OracleAdapter.dispatch` unconditionally returns `PErr.invalidInstruction` on Ops `2, 3, 4`
         and every `op ≥ 2` (ZERO admin/operator surface!).
       - `handleCrank` (`Op 1`) pins `adp.owner = progId`, `adp.dataLen = AdpOff.size (312)`,
         `adp.magic = MAGIC_ADAPTER`, `percProg.key = adp.percProg`, and `mkt.key = adp.market`.
    3. `Percolator.OracleAmmMatcher` (`AmmOff`, compact `1712 B`):
       - `OracleAmmMatcher.dispatch` unconditionally returns `PErr.invalidInstruction` on Ops `1, 3`
         and every `op ∉ {0, 2}` (ZERO admin/operator surface!).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions
import Percolator.OracleAdapter
import Percolator.OracleAmmMatcher

namespace Percolator.Verify.T5

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 0: PURE ARITHMETIC HELPERS FOR P3 CLAMP & SURVIVAL BOUNDS
    =========================================================================== -/

/-- Exact natural-number absolute difference `|a - b|`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- Exact integer ceiling division `⌈a / b⌉` (`0` if `a = 0` or `b = 0`). -/
def ceilDiv (a b : Nat) : Nat :=
  if b = 0 || a = 0 then 0 else (a + b - 1) / b

private theorem mul_le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  by_cases ha : a = 0
  · simp [ha]
  · have hb0 : b ≠ 0 := by omega
    simp only [hb0, ha, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at hmod
    omega

private theorem ceilDiv_mono {a b d : Nat} (hab : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  unfold ceilDiv
  by_cases hd : d = 0
  · simp [hd]
  · by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp only [hd, ha, hb, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)

private theorem ceilDiv_le_of_le_mul {a d K : Nat} (hd : 0 < d) (hle : a ≤ K * d) :
    ceilDiv a d ≤ K := by
  unfold ceilDiv
  by_cases ha : a = 0
  · simp [ha]
  · have hd0 : d ≠ 0 := by omega
    simp only [hd0, ha, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hlt : (a + d - 1) / d < K + 1 :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
    omega

private theorem floor_add_ceilDiv_le {a b d : Nat} (hd : 0 < d) :
    a / d + ceilDiv b d ≤ ceilDiv (a + b) d := by
  unfold ceilDiv
  have hd0 : d ≠ 0 := by omega
  by_cases hb : b = 0
  · simp only [hb, Nat.add_zero]
    by_cases ha : a = 0
    · simp [ha]
    · simp only [hd0, ha, Bool.false_or, Bool.or_true, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.div_le_div_right (by omega)
  · have hab : a + b ≠ 0 := by omega
    simp only [hd0, hb, hab, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hma := Nat.div_add_mod a d
    have hmb := Nat.div_add_mod (b + d - 1) d
    have hdm : d * (a / d + (b + d - 1) / d) ≤ a + b + d - 1 := by rw [Nat.mul_add]; omega
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hdm)

private theorem oracle_clamp_up_compound (P : Nat → Nat) (stepBps : Nat)
    (hStep : ∀ i, P (i + 1) * BPS_DEN.toNat ≤ P i * (BPS_DEN.toNat + stepBps)) :
    ∀ n : Nat, P n * BPS_DEN.toNat ^ n ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    calc P (k + 1) * BPS_DEN.toNat ^ (k + 1)
        = P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ P k * (BPS_DEN.toNat + stepBps) * BPS_DEN.toNat ^ k :=
            Nat.mul_le_mul_right _ (hStep k)
      _ = P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat + stepBps) := Nat.mul_right_comm _ _ _
      _ ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k * (BPS_DEN.toNat + stepBps) :=
            Nat.mul_le_mul_right _ ih
      _ = P 0 * (BPS_DEN.toNat + stepBps) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

private theorem oracle_clamp_down_compound (P : Nat → Nat) (stepBps : Nat)
    (hStep : ∀ i, P i * (BPS_DEN.toNat - stepBps) ≤ P (i + 1) * BPS_DEN.toNat) :
    ∀ n : Nat, P 0 * (BPS_DEN.toNat - stepBps) ^ n ≤ P n * BPS_DEN.toNat ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    calc P 0 * (BPS_DEN.toNat - stepBps) ^ (k + 1)
        = P 0 * (BPS_DEN.toNat - stepBps) ^ k * (BPS_DEN.toNat - stepBps) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat - stepBps) :=
            Nat.mul_le_mul_right _ ih
      _ = P k * (BPS_DEN.toNat - stepBps) * BPS_DEN.toNat ^ k := Nat.mul_right_comm _ _ _
      _ ≤ P (k + 1) * BPS_DEN.toNat * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P (k + 1) * BPS_DEN.toNat ^ (k + 1) := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm]

private theorem solanaM_bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s s1 : SvmState} (hm : m s = .ok a s1) : (m >>= f) s = f a s1 := by
  change SolanaM.bind m f s = f a s1; unfold SolanaM.bind; rw [hm]

private theorem u64_and_ffff_toNat_le (x : UInt64) : (x &&& 0xFFFF).toNat ≤ 65535 := by
  rw [UInt64.toNat_and]
  have hMask : (0xFFFF : UInt64).toNat = 65535 := rfl
  rw [hMask]
  exact Nat.and_le_right

private theorem u64_mul_toNat_noWrap {a b : UInt64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

/-! ===========================================================================
    SECTION 1: S2 `checkFundingCfg` & `Program.handleUpdateOracle` (`Op 4`)
    =========================================================================== -/

/-- **S2 (`checkFundingCfg_ok_spec`)**:
    Directly on compiled `Program.checkFundingCfg`:
    Pure guard (`s' = s`) that, whenever `fundingCfg ≠ 0`, enforces all built-in funding
    bounds strictly against the irrecoverable fee budget `irrecFeeBps = ⌊tradeFeeBps * rewardBps / BPS_DEN⌋`
    with zero `UInt64` overflow! -/
theorem checkFundingCfg_ok_spec (fundingCfg tradeFeeBps maxMoveBps rewardBps : UInt64)
    (s s' : SvmState)
    (h : Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps rewardBps s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let baseIntE6   := (fundingCfg &&& 0xFFFF).toNat
      let deadbandE6  := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
      let maxFundBps  := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      let decaySlots  := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
      let irrecFeeBps := (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat
      let feeBudget   := irrecFeeBps * SLOTS_PER_8H.toNat
      tradeFeeBps.toNat ≤ 1000 ∧
      rewardBps.toNat ≤ BPS_DEN.toNat ∧
      maxMoveBps.toNat ≤ 1500 ∧
      0 < irrecFeeBps ∧
      1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧
      1 ≤ decaySlots ∧
      baseIntE6 ≤ maxFundBps * 100 ∧
      deadbandE6 ≤ MAX_FUND_DEADBAND_E6.toNat ∧
      maxFundBps * decaySlots ≤ feeBudget ∧
      maxMoveBps.toNat * decaySlots ≤ feeBudget) := by
  unfold Program.checkFundingCfg at h
  by_cases hnz : fundingCfg != 0
  · simp only [hnz, ↓reduceIte] at h
    rcases (require_ok_iff _ _ _ _ _).mp h with ⟨hReq, hs'⟩
    refine ⟨hs', fun _ => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
    rcases hReq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hTf, hRb⟩, hMm⟩, hIrPos⟩, hMf1⟩, hMfMax⟩, hDec1⟩, hBi⟩, hDb⟩, hMfBud⟩, hMmBud⟩
    have hTfN : tradeFeeBps.toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp hTf
    have hRbN : rewardBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp hRb
    have hMmN : maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp hMm
    have hBpsN : BPS_DEN.toNat = 10000 := rfl
    have hS8hN : SLOTS_PER_8H.toNat = 72000 := rfl
    have hProdNW : tradeFeeBps.toNat * rewardBps.toNat < 2 ^ 64 := by
      have : tradeFeeBps.toNat * rewardBps.toNat ≤ 1000 * 10000 := Nat.mul_le_mul hTfN (by omega)
      omega
    have hIrEq : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat =
        (tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat := by
      rw [UInt64.toNat_div, u64_mul_toNat_noWrap hProdNW]
    have hIrLe : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat ≤ 1000 := by
      rw [hIrEq, hBpsN]
      have : tradeFeeBps.toNat * rewardBps.toNat ≤ 1000 * 10000 := Nat.mul_le_mul hTfN (by omega)
      omega
    have hBudNW : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat * SLOTS_PER_8H.toNat < 2 ^ 64 := by
      have : ((tradeFeeBps * rewardBps) / BPS_DEN).toNat * SLOTS_PER_8H.toNat ≤ 1000 * 72000 :=
        Nat.mul_le_mul hIrLe (by omega)
      omega
    have hBudEq : (((tradeFeeBps * rewardBps) / BPS_DEN) * SLOTS_PER_8H).toNat =
        ((tradeFeeBps.toNat * rewardBps.toNat) / BPS_DEN.toNat) * SLOTS_PER_8H.toNat := by
      rw [u64_mul_toNat_noWrap hBudNW, hIrEq]
    have hMfLe65 : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
    have hDecLe65 : ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
    have h100N : (100 : UInt64).toNat = 100 := rfl
    have hMf100NW : ((fundingCfg >>> 32) &&& 0xFFFF).toNat * (100 : UInt64).toNat < 2 ^ 64 := by
      rw [h100N]; omega
    have hMfDecNW : ((fundingCfg >>> 32) &&& 0xFFFF).toNat *
        ((fundingCfg >>> 48) &&& 0xFFFF).toNat < 2 ^ 64 := by
      have : ((fundingCfg >>> 32) &&& 0xFFFF).toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤
          65535 * 65535 := Nat.mul_le_mul hMfLe65 hDecLe65
      omega
    have hMmDecNW : maxMoveBps.toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat < 2 ^ 64 := by
      have : maxMoveBps.toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤ 1500 * 65535 :=
        Nat.mul_le_mul hMmN hDecLe65
      omega
    refine ⟨hTfN, hRbN, hMmN, ?_, UInt64.le_iff_toNat_le.mp hMf1, UInt64.le_iff_toNat_le.mp hMfMax,
      UInt64.le_iff_toNat_le.mp hDec1, ?_, UInt64.le_iff_toNat_le.mp hDb, ?_, ?_⟩
    · have := UInt64.lt_iff_toNat_lt.mp hIrPos; rw [hIrEq] at this; exact this
    · have := UInt64.le_iff_toNat_le.mp hBi; rw [u64_mul_toNat_noWrap hMf100NW, h100N] at this; exact this
    · have := UInt64.le_iff_toNat_le.mp hMfBud; rw [u64_mul_toNat_noWrap hMfDecNW, hBudEq] at this; exact this
    · have := UInt64.le_iff_toNat_le.mp hMmBud; rw [u64_mul_toNat_noWrap hMmDecNW, hBudEq] at this; exact this
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
    rcases (pure_ok_iff _ _ _ _).mp h with ⟨_, hs'⟩
    refine ⟨hs', fun hne => absurd (bne_iff_ne.mpr hne) hnz⟩

/-- Shared compiled core decomposition of v2 `Program.handleUpdateOracle` (`Op 4`),
    extracting authentication, slot monotonicity, final `(markPrice, lastOracleSlot)` writes,
    P3 loaded-market speed-limit bounds, AND S2 runtime `checkFundingCfg` enforcement. -/
private theorem handleUpdateOracle_core_spec {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (newPrice : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s mkt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
        newPrice = s.readU64 (ix.ptr + 1)) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
        let mData := AccountView.dataPtr mkt
        let oldPrice := s.readU64 (mData + MktOff.markPrice)
        let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
        let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
        let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
        lastSlot.toNat < s.slot.toNat ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat ∧
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat) ∧
          (s.readU64 (mData + MktOff.fundingCfg) ≠ 0 →
            let fCfg := s.readU64 (mData + MktOff.fundingCfg)
            let tf := s.readU64 (mData + MktOff.tradeFeeBps)
            let rb := s.readU64 (mData + MktOff.rewardBps)
            let irrecFeeBps := (tf.toNat * rb.toNat) / BPS_DEN.toNat
            0 < irrecFeeBps ∧
            ((fCfg >>> 32) &&& 0xFFFF).toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
              irrecFeeBps * SLOTS_PER_8H.toNat ∧
            maxMoveBps.toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
              irrecFeeBps * SLOTS_PER_8H.toNat))) := by
  unfold Program.handleUpdateOracle at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨mkt, oracleAuth, ix, progId⟩, s0, h0, k⟩
  have hs0 := PureM.parseStrict2 input PErr.aliasedAccounts _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s1, h1, k⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s2, h2, k⟩; rcases (prog_requireSigner_ok_iff _ _ _).mp h2 with ⟨hSig, hs2⟩; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s3, h3, k⟩; rcases (prog_requireWritable_ok_iff _ _ _).mp h3 with ⟨_, hs3⟩; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s4, h4, k⟩; rcases (prog_checkOwnedMagic_ok_iff _ _ _ _ _ _).mp h4 with ⟨hOwn, _, hMag, hs4⟩; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨st8, s5, h5, k⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp h5 with ⟨hst8, hs5⟩; subst hst8; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s6, h6, k⟩; rcases (require_ok_iff _ _ _ _ _).mp h6 with ⟨hActB, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, s7, h7, k⟩; rcases (prog_requireKeyEq_ok_iff _ _ _ _ _).mp h7 with ⟨hAuthEq, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨curSl, a1, ha1, k⟩
  have hSpNe : s.stackSp - 40 ≠ 0 := by
    intro h0'
    have h40 : (40 : UInt64).toNat = 40 := rfl
    have hsub := u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
    rw [h0'] at hsub; change 0 = _ at hsub; omega
  have ⟨hSlotEq, hSpA1, _⟩ := prog_getClockSlot_ok_spec curSl s a1 (by omega) hSpNe ha1
  have hClkFrame := prog_getClockSlot_stack_frame curSl s a1 (by omega) hSpHi hSpNe ha1
  subst hSlotEq
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨lastSlot, a2, ha2, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha2 with ⟨hLsEq, ha2e⟩; subst a2
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, a3, ha3, k⟩; rcases (require_ok_iff _ _ _ _ _).mp ha3 with ⟨hGtB, ha3e⟩; subst a3
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨newPrice, a4, ha4, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha4 with ⟨hNpEq, ha4e⟩; subst a4
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨fundSign, a5, ha5, k⟩; rcases (loadU8_ok_iff _ _ _ _ _).mp ha5 with ⟨_, ha5e⟩; subst a5
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨fundE6, a6, ha6, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha6 with ⟨_, ha6e⟩; subst a6
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, a7, ha7, k⟩; rcases (require_ok_iff _ _ _ _ _).mp ha7 with ⟨hPB, ha7e⟩; subst a7
  rcases Bool.and_eq_true _ _ |>.mp hPB with ⟨hPosB, hMaxB⟩
  have hNpPos : 0 < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPosB)
  have hNpMax : newPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxB)
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨oldPrice, a8, ha8, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha8 with ⟨hOpEq, ha8e⟩; subst a8
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨oiL, a9, ha9, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha9 with ⟨hOiLEq, ha9e⟩; subst a9
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨oiS, a10, ha10, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha10 with ⟨hOiSEq, ha10e⟩; subst a10
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨rL, a11, ha11, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha11 with ⟨hRLEq, ha11e⟩; subst a11
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨rS, a12, ha12, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ha12 with ⟨hRSEq, ha12e⟩; subst a12
  refine ⟨mkt, oracleAuth, ix, progId, newPrice, h0, hSig, hOwn, hMag, beq_iff_eq.mp hActB, hAuthEq, ?_, ?_⟩
  · intro hixHi hixNW
    rw [hNpEq]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have ha := u64_add_toNat_noWrap (a := ix.ptr) (b := 1) (by omega)
    exact readU64_eq_of_memEqRange (by omega) (fun x hx => hClkFrame x (by unfold inSpan at hx; omega))
  · intro hmHi hmNW
    let mData := AccountView.dataPtr mkt
    have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
    have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
    have hReadA1 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        a1.readU64 (mData + off) = s.readU64 (mData + off) := fun off hfit => by
      have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hClkFrame x (by unfold inSpan at hx; omega))
    have hLsS : lastSlot = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadA1 _ (by decide))
    have hOpS : oldPrice = s.readU64 (mData + MktOff.markPrice) := hOpEq.trans (hReadA1 _ (by decide))
    have hOiLS : oiL = s.readU64 (mData + MktOff.oiLong) := hOiLEq.trans (hReadA1 _ (by decide))
    have hOiSS : oiS = s.readU64 (mData + MktOff.oiShort) := hOiSEq.trans (hReadA1 _ (by decide))
    have hRLS : rL = s.readU64 (mData + MktOff.rawBasisLong) := hRLEq.trans (hReadA1 _ (by decide))
    have hRSS : rS = s.readU64 (mData + MktOff.rawBasisShort) := hRSEq.trans (hReadA1 _ (by decide))
    have hSlotLt : (s.readU64 (mData + MktOff.lastOracleSlot)).toNat < s.slot.toNat := by
      rw [← hLsS]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB)
    have hFinalStore : ∀ (sF : SvmState) (efs : UInt8) (efe : UInt64),
        (do storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot s.slot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sF = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sF efs efe hT
      rcases (bind_ok_iff _ _ _ _ _).mp hT with ⟨_, sG, hG, kG⟩
      have hsG := (storeU64_ok_iff _ _ _ _ _ _).mp hG
      rcases (bind_ok_iff _ _ _ _ _).mp kG with ⟨_, sH, hH, kH⟩
      have hsH := (storeU64_ok_iff _ _ _ _ _ _).mp hH
      rcases (bind_ok_iff _ _ _ _ _).mp kH with ⟨_, sI, hI, kI⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp hI with ⟨_, hsI⟩; subst sI
      have hLogMem : s'.mem = sH.mem := by
        unfold log64 sysLog64 at kI; injection kI with _ hs'; rw [← hs']
      have hReadLog : ∀ p, s'.readU64 p = sH.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; rw [hLogMem]
      have hMpFit : MktOff.markPrice.toNat + 8 ≤ MktOff.size.toNat := by decide
      have hLsFit : MktOff.lastOracleSlot.toNat + 8 ≤ MktOff.size.toNat := by decide
      refine ⟨?_, ?_⟩
      · rw [hReadLog, hsH,
          readU64_writeU64_field_disj sG mData MktOff.markPrice MktOff.lastOracleSlot s.slot
            (by decide) (by omega) (by omega),
          hsG, SvmState.readU64_writeU64_same]
      · rw [hReadLog, hsH, SvmState.readU64_writeU64_same]
    have hAfterFunding : ∀ (sE : SvmState) (efs : UInt8) (efe adlL adlS : UInt64),
        (do if efe > 0 then
              if efs == 0 then do
                let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
              else do
                let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                Program.subU64At mData MktOff.kShort dkS
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot s.slot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sE = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sE efs efe adlL adlS hF
      by_cases he : efe > 0
      · simp only [he, ↓reduceIte] at hF
        by_cases hs : (efs == 0) = true
        · simp only [hs, ↓reduceIte] at hF
          by_cases hrL : (rL == 0) = true
          · simp only [hrL, ↓reduceIte] at hF
            rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, t1, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            exact hFinalStore t4 efs efe kt
          · simp only [hrL, Bool.false_eq_true, ↓reduceIte] at hF
            rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, t1, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            exact hFinalStore t4 efs efe kt
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hF
          by_cases hrS : (rS == 0) = true
          · simp only [hrS, ↓reduceIte] at hF
            rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, t1, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            exact hFinalStore t4 efs efe kt
          · simp only [hrS, Bool.false_eq_true, ↓reduceIte] at hF
            rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨_, t1, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            exact hFinalStore t4 efs efe kt
      · simp only [he, ↓reduceIte] at hF
        exact hFinalStore sE efs efe hF
    let diffU := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
    have hAfterEmpty : ∀ (sA : SvmState) (efs : UInt8) (efe : UInt64),
        (let maxOiCur := if oiL > oiS then oiL else oiS
         do if maxOiCur > 0 then do
              let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
              SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
            let adlL ← loadU64 mData MktOff.adlLong
            let adlS ← loadU64 mData MktOff.adlShort
            if newPrice > oldPrice then do
              Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diffU ADL_ONE)
              let dkS ← if rS == 0 then pure diffU else Math.mulDiv64Ceil oiS diffU rS
              Program.subU64At mData MktOff.kShort dkS
            else if oldPrice > newPrice then do
              let dkL ← if rL == 0 then pure diffU else Math.mulDiv64Ceil oiL diffU rL
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diffU ADL_ONE)
            if efe > 0 then
              if efs == 0 then do
                let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
              else do
                let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                Program.subU64At mData MktOff.kShort dkS
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice
            storeU64 mData MktOff.lastOracleSlot s.slot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sA = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sA efs efe hT
      have hAfterMaxOi : ∀ (sB : SvmState),
          (do let adlL ← loadU64 mData MktOff.adlLong
              let adlS ← loadU64 mData MktOff.adlShort
              if newPrice > oldPrice then do
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diffU ADL_ONE)
                let dkS ← if rS == 0 then pure diffU else Math.mulDiv64Ceil oiS diffU rS
                Program.subU64At mData MktOff.kShort dkS
              else if oldPrice > newPrice then do
                let dkL ← if rL == 0 then pure diffU else Math.mulDiv64Ceil oiL diffU rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diffU ADL_ONE)
              if efe > 0 then
                if efs == 0 then do
                  let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                  Program.subU64At mData MktOff.kLong dkL
                  Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
                else do
                  let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                  Program.subU64At mData MktOff.kShort dkS
                  Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice
              storeU64 mData MktOff.lastOracleSlot s.slot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sB = .ok () s' →
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
        intro sB hB
        rcases (bind_ok_iff _ _ _ _ _).mp hB with ⟨adlL, sC, _, kC⟩
        rcases (bind_ok_iff _ _ _ _ _).mp kC with ⟨adlS, sD, _, kD⟩
        by_cases hUp : newPrice > oldPrice
        · simp only [hUp, ↓reduceIte] at kD
          rcases (bind_ok_iff _ _ _ _ _).mp kD with ⟨_, t1, _, kt⟩
          rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
          by_cases hrS : (rS == 0) = true
          · simp only [hrS, ↓reduceIte] at kt
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            have hAF := hAfterFunding t4 efs efe adlL adlS
            simp only [hrS, ↓reduceIte] at hAF
            exact hAF kt
          · simp only [hrS, Bool.false_eq_true, ↓reduceIte] at kt
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
            rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
            have hAF := hAfterFunding t4 efs efe adlL adlS
            simp only [hrS, Bool.false_eq_true, ↓reduceIte] at hAF
            exact hAF kt
        · simp only [hUp, ↓reduceIte] at kD
          by_cases hDn : oldPrice > newPrice
          · simp only [hDn, ↓reduceIte] at kD
            by_cases hrL : (rL == 0) = true
            · simp only [hrL, ↓reduceIte] at kD
              rcases (bind_ok_iff _ _ _ _ _).mp kD with ⟨_, t1, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
              have hAF := hAfterFunding t4 efs efe adlL adlS
              simp only [hrL, ↓reduceIte] at hAF
              exact hAF kt
            · simp only [hrL, Bool.false_eq_true, ↓reduceIte] at kD
              rcases (bind_ok_iff _ _ _ _ _).mp kD with ⟨_, t1, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t3, _, kt⟩
              rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t4, _, kt⟩
              have hAF := hAfterFunding t4 efs efe adlL adlS
              simp only [hrL, Bool.false_eq_true, ↓reduceIte] at hAF
              exact hAF kt
          · simp only [hDn, ↓reduceIte] at kD
            exact hAfterFunding sD efs efe adlL adlS kD
      by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
      · simp only [hMo, ↓reduceIte] at hT
        rcases (bind_ok_iff _ _ _ _ _).mp hT with ⟨_, t1, _, kt⟩
        rcases (bind_ok_iff _ _ _ _ _).mp kt with ⟨_, t2, _, kt⟩
        exact hAfterMaxOi t2 kt
      · simp only [hMo, ↓reduceIte] at hT
        exact hAfterMaxOi sA hT
    by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
    · simp only [hEmp, ↓reduceIte] at k
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t1, _, k⟩
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t2, _, k⟩
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨tpPnl, t3, _, k⟩
      have ⟨hMp', hLs'⟩ : s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
        by_cases hTp : (tpPnl == 0) = true
        · simp only [hTp, ↓reduceIte] at k
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t4, _, k⟩
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t5, _, k⟩
          exact hAfterEmpty t5 0 0 k
        · simp only [hTp, Bool.false_eq_true, ↓reduceIte] at k
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t4, _, k⟩
          exact hAfterEmpty t4 0 0 k
      rcases Bool.and_eq_true _ _ |>.mp hEmp with ⟨hE123, hE4⟩
      rcases Bool.and_eq_true _ _ |>.mp hE123 with ⟨hE12, hE3⟩
      rcases Bool.and_eq_true _ _ |>.mp hE12 with ⟨hE1, hE2⟩
      have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by rw [← hOiLS, beq_iff_eq.mp hE1]; rfl
      have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by rw [← hOiSS, beq_iff_eq.mp hE2]; rfl
      have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by rw [← hRLS, beq_iff_eq.mp hE3]; rfl
      have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by rw [← hRSS, beq_iff_eq.mp hE4]; rfl
      exact ⟨hSlotLt, hNpPos, hNpMax, hMp', hLs', fun hNonEmp => by
        dsimp only [mData] at h0L h0S h0RL h0RS
        rcases hNonEmp with h | h | h | h <;> omega⟩
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨rawMaxMove, t1, ht1, k⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ht1 with ⟨hMmEq, ht1e⟩; subst t1
      have hMmS : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps) := hMmEq.trans (hReadA1 _ (by decide))
      let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨maxAllowed, aM, haM, k⟩
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSpA1Nat : a1.stackSp.toNat = s.stackSp.toNat - 40 := by
        rw [hSpA1]; exact u64_sub_toNat_noWrap (by omega)
      have ⟨_, hMaEq, _, hMemM⟩ := Math.mulDiv64_ok_spec oldPrice effMaxMove BPS_DEN maxAllowed a1 aM (by omega) haM
      have hReadAM : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          aM.readU64 (mData + off) = s.readU64 (mData + off) := fun off hfit => by
        have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
        have hEqA1 : aM.readU64 (mData + off) = a1.readU64 (mData + off) :=
          readU64_eq_of_memEqRange (by omega) (fun x hx => hMemM x (Or.inr (UInt64.le_iff_toNat_le.mpr (by unfold inSpan at hx; omega))))
        exact hEqA1.trans (hReadA1 off hfit)
      rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨fundingCfg, t2, ht2, k⟩
      rcases (loadU64_ok_iff _ _ _ _ _).mp ht2 with ⟨hFcEq, ht2e⟩; subst t2
      have hFcS : fundingCfg = s.readU64 (mData + MktOff.fundingCfg) := hFcEq.trans (hReadAM _ (by decide))
      have hAfterRamp : ∀ (sR : SvmState) (efs : UInt8) (efe : UInt64),
          (do if maxAllowed > 0 && diffU >= maxAllowed >>> 1 then
                storeU64 mData MktOff.lastRampSlot s.slot
              let maxOiCur := if oiL > oiS then oiL else oiS
              if maxOiCur > 0 then do
                let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
                SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
              let adlL ← loadU64 mData MktOff.adlLong
              let adlS ← loadU64 mData MktOff.adlShort
              if newPrice > oldPrice then do
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diffU ADL_ONE)
                let dkS ← if rS == 0 then pure diffU else Math.mulDiv64Ceil oiS diffU rS
                Program.subU64At mData MktOff.kShort dkS
              else if oldPrice > newPrice then do
                let dkL ← if rL == 0 then pure diffU else Math.mulDiv64Ceil oiL diffU rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diffU ADL_ONE)
              if efe > 0 then
                if efs == 0 then do
                  let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                  Program.subU64At mData MktOff.kLong dkL
                  Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
                else do
                  let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                  Program.subU64At mData MktOff.kShort dkS
                  Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice
              storeU64 mData MktOff.lastOracleSlot s.slot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sR = .ok () s' →
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
        intro sR efs efe hR
        by_cases hrm : (decide (maxAllowed > 0) && decide (diffU >= maxAllowed >>> 1)) = true
        · simp only [hrm, ↓reduceIte] at hR
          rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨_, sA, _, kA⟩
          exact hAfterEmpty sA efs efe kA
        · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at hR
          exact hAfterEmpty sR efs efe hR
      have hBranch : diffU.toNat ≤ maxAllowed.toNat ∧
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          (fundingCfg ≠ 0 →
            let tf := s.readU64 (mData + MktOff.tradeFeeBps)
            let rb := s.readU64 (mData + MktOff.rewardBps)
            let irrecFeeBps := (tf.toNat * rb.toNat) / BPS_DEN.toNat
            0 < irrecFeeBps ∧
            ((fundingCfg >>> 32) &&& 0xFFFF).toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤
              irrecFeeBps * SLOTS_PER_8H.toNat ∧
            rawMaxMove.toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤
              irrecFeeBps * SLOTS_PER_8H.toNat) := by
        by_cases hFc : (fundingCfg != 0) = true
        · simp only [hFc, ↓reduceIte] at k
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t3, ht3, k⟩; rcases (require_ok_iff _ _ _ _ _).mp ht3 with ⟨_, ht3e⟩; subst t3
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t4, ht4, k⟩; rcases (require_ok_iff _ _ _ _ _).mp ht4 with ⟨hClB, ht4e⟩; subst t4
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨tf, t5, ht5, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ht5 with ⟨hTfEq, ht5e⟩; subst t5
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨rb, t6, ht6, k⟩; rcases (loadU64_ok_iff _ _ _ _ _).mp ht6 with ⟨hRbEq, ht6e⟩; subst t6
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t7, ht7, k⟩
          have ⟨ht7e, hS2⟩ := checkFundingCfg_ok_spec fundingCfg tf rawMaxMove rb aM t7 ht7
          subst t7
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t8, _, k⟩
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t9, _, k⟩
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨fs, fe, _⟩, t10, _, k⟩
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t11, _, k⟩
          have ⟨hMp', hLs'⟩ := hAfterRamp t11 fs fe k
          have hTfS : tf = s.readU64 (mData + MktOff.tradeFeeBps) := hTfEq.trans (hReadAM _ (by decide))
          have hRbS : rb = s.readU64 (mData + MktOff.rewardBps) := hRbEq.trans (hReadAM _ (by decide))
          refine ⟨UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB), hMp', hLs', fun hne => ?_⟩
          have hSpec := hS2 hne
          rw [hTfS, hRbS] at hSpec
          exact ⟨hSpec.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2.2⟩
        · simp only [hFc, Bool.false_eq_true, ↓reduceIte] at k
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨totMove, t3, ht3, k⟩
          rcases (checkedAdd64_ok_iff _ _ _ _ _).mp ht3 with ⟨_, _, hTotN, ht3e⟩; subst t3
          change totMove.toNat = diffU.toNat + fundE6.toNat at hTotN
          rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨_, t4, ht4, k⟩; rcases (require_ok_iff _ _ _ _ _).mp ht4 with ⟨hClB, ht4e⟩; subst t4
          have ⟨hMp', hLs'⟩ := hAfterRamp aM fundSign fundE6 k
          have hTotLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB)
          exact ⟨by omega, hMp', hLs', fun hne => absurd (bne_iff_ne.mpr hne) hFc⟩
      obtain ⟨hDiffLeMa, hMp', hLs', hS2Out⟩ := hBranch
      have hDiffEq : diffU.toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
        dsimp only [diffU]; unfold natAbsDiff
        by_cases hge : newPrice ≥ oldPrice
        · have hgeN : oldPrice.toNat ≤ newPrice.toNat := UInt64.le_iff_toNat_le.mp hge
          simp only [hge, ↓reduceIte]
          by_cases hle : newPrice.toNat ≤ oldPrice.toNat
          · simp only [hle, ↓reduceIte]; rw [u64_sub_toNat_noWrap hgeN]; omega
          · simp only [hle, ↓reduceIte]; exact u64_sub_toNat_noWrap hgeN
        · have hltN : newPrice.toNat < oldPrice.toNat := by
            have : ¬ oldPrice.toNat ≤ newPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
            omega
          simp only [hge, ↓reduceIte, Nat.le_of_lt hltN]
          exact u64_sub_toNat_noWrap (Nat.le_of_lt hltN)
      have hShr1 : ∀ v : UInt64, (v >>> 1).toNat = v.toNat / 2 := fun v => by
        rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hEffLeRaw : effMaxMove.toNat ≤ rawMaxMove.toNat := by
        show (if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove).toNat ≤ rawMaxMove.toNat
        by_cases hc : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true
        · simp only [hc, ↓reduceIte, hShr1]; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      have hB1 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat := by
        rw [← hDiffEq, ← hMaEq]; exact hDiffLeMa
      have hB2 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * rawMaxMove.toNat) / BPS_DEN.toNat :=
        Nat.le_trans hB1 (Nat.div_le_div_right (Nat.mul_le_mul_left _ hEffLeRaw))
      refine ⟨hSlotLt, hNpPos, hNpMax, hMp', hLs', fun _ => ?_⟩
      rw [← hOpS, ← hMmS, ← hLsS, ← hFcS]
      refine ⟨hB1, hB2, fun hDt1 hGt1 => ?_, hS2Out⟩
      have hDt1U : s.slot = lastSlot + 1 := UInt64.toNat_inj.mp (by
        have h1n : (1 : UInt64).toNat = 1 := rfl
        rw [u64_add_toNat_noWrap (by have := s.slot.toNat_lt; omega), h1n]
        exact hDt1)
      have hCond : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true := by
        rw [Bool.and_eq_true]
        exact ⟨beq_iff_eq.mpr hDt1U, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hGt1)⟩
      have hEffHalf : effMaxMove.toNat = rawMaxMove.toNat / 2 := by
        show (if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove).toNat =
          rawMaxMove.toNat / 2
        simp only [hCond, ↓reduceIte, hShr1]
      rwa [hEffHalf] at hB1

/-- **T5A (`op4_updateOracle_authenticated`)**:
    Directly on compiled v2 `Percolator.Program.handleUpdateOracle`:
    EVERY succeeding `Op 4` update proves:
      1. `oracleAuth` signed the tx (`oracleAuth.isSigner ≠ 0`),
      2. `mkt` is owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
      3. `accKey s oracleAuth = readPubkey s (mkt.dataPtr + MktOff.oracleAuth)` (birth-immutable!),
      4. `s.slot > s.readU64 (mkt.dataPtr + MktOff.lastOracleSlot)` (strictly 1 step per slot!),
      5. `0 < newPrice ≤ MAX_PRICE`,
      6. **S2**: when loaded and `fundingCfg ≠ 0`, `checkFundingCfg` holds against
         `irrecFeeBps = (tradeFeeBps * rewardBps) / BPS_DEN`! -/
theorem op4_updateOracle_authenticated {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (newPrice : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accOwner s mkt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr mkt + 0) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       s.slot > s.readU64 (mData + MktOff.lastOracleSlot) ∧
       newPrice = s.readU64 (ix.ptr + 1) ∧
       0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
       ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
         0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
         0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
         0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
        s.readU64 (mData + MktOff.fundingCfg) ≠ 0 →
        let fCfg := s.readU64 (mData + MktOff.fundingCfg)
        let tf := s.readU64 (mData + MktOff.tradeFeeBps)
        let rb := s.readU64 (mData + MktOff.rewardBps)
        let mm := s.readU64 (mData + MktOff.maxMoveBps)
        let irrecFeeBps := (tf.toNat * rb.toNat) / BPS_DEN.toNat
        0 < irrecFeeBps ∧
        ((fCfg >>> 32) &&& 0xFFFF).toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
          irrecFeeBps * SLOTS_PER_8H.toNat ∧
        mm.toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
          irrecFeeBps * SLOTS_PER_8H.toNat)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, h0, hSig, hOwn, hMag, hAct, hAuth, hIx, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, newPrice, h0, hSig, hOwn, hMag, hAct, hAuth,
    fun hmHi hmNW hixHi hixNW => ?_⟩
  obtain ⟨hSl, hPos, hMax, _, _, hLoaded⟩ := hMkt hmHi hmNW
  exact ⟨UInt64.lt_iff_toNat_lt.mpr hSl, hIx hixHi hixNW, hPos, hMax,
    fun hNE hFc => (hLoaded hNE).2.2.2 hFc⟩

/-! ===========================================================================
    SECTION 2: ZERO-ADMIN SURFACE OF `OracleAdapter` & `OracleAmmMatcher`
    =========================================================================== -/

/-- **T5B (`oracleAdapter_op_ge2_always_fails`)**:
    Directly on compiled v2 `OracleAdapter.dispatch`: EVERY opcode `op ≥ 2` (including deleted
    `Op 2 InitEwma`, `Op 3 PushEwmaMark`, `Op 4 BurnAdmin`) unconditionally returns
    `PErr.invalidInstruction`! -/
theorem oracleAdapter_op_ge2_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : 2 ≤ (s.readU8 ix.ptr).toNat) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold OracleAdapter.dispatch
  rw [solanaM_bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [solanaM_bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by
    unfold loadU8; rw [u64_add_0]; rfl
  rw [solanaM_bind_ok hLd]
  have hNe0 : (s.readU8 ix.ptr == 0) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hOp; exact absurd hOp (by decide)
  have hNe1 : (s.readU8 ix.ptr == 1) = false := by
    rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hOp; exact absurd hOp (by decide)
  simp only [hNe0, hNe1, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem oracleAdapter_op2_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 2) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

theorem oracleAdapter_op3_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 3) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

theorem oracleAdapter_op4_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 4) :
    OracleAdapter.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAdapter_op_ge2_always_fails input s s1 n acc0 ix progId hParse hLen (by rw [hOp]; decide)

/-- **T5C (`oracleAmm_dead_ops_always_fails`)**:
    Directly on compiled v2 `OracleAmmMatcher.dispatch`: EVERY opcode outside `{0, 2}`
    (including deleted `Op 1 UpdateOracleAmm` and `Op 3 BurnAmmOwner`) unconditionally
    returns `PErr.invalidInstruction`! -/
theorem oracleAmm_dead_ops_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hNe0 : s.readU8 ix.ptr ≠ 0) (hNe2 : s.readU8 ix.ptr ≠ 2) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s := by
  have hs1 : s1 = s := PureM.parseIxOnly input s _ s1 hParse
  subst s1
  unfold OracleAmmMatcher.dispatch
  rw [solanaM_bind_ok hParse]; dsimp only
  have hGe : decide (ix.len ≥ 1) = true :=
    decide_eq_true ((UInt64.le_iff_toNat_le (a := 1) (b := ix.len)).mpr hLen)
  rw [solanaM_bind_ok (require_succeeds _ _ s hGe)]
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by
    unfold loadU8; rw [u64_add_0]; rfl
  rw [solanaM_bind_ok hLd]
  have hb0 : (s.readU8 ix.ptr == 0) = false := beq_eq_false_iff_ne.mpr hNe0
  have hb2 : (s.readU8 ix.ptr == 2) = false := beq_eq_false_iff_ne.mpr hNe2
  simp only [hb0, hb2, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem oracleAmm_op1_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 1) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAmm_dead_ops_always_fails input s s1 n acc0 ix progId hParse hLen
    (by rw [hOp]; decide) (by rw [hOp]; decide)

theorem oracleAmm_op3_always_fails (input : Ptr) (s s1 : SvmState)
    (n : UInt64) (acc0 : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : parseIxOnly input s = .ok (n, acc0, ix, progId) s1)
    (hLen : 1 ≤ ix.len.toNat)
    (hOp : s.readU8 ix.ptr = 3) :
    OracleAmmMatcher.dispatch input s = .err PErr.invalidInstruction s :=
  oracleAmm_dead_ops_always_fails input s s1 n acc0 ix progId hParse hLen
    (by rw [hOp]; decide) (by rw [hOp]; decide)

/-- **T5D (`oracleAdapter_crank_pins_market_and_prog`)**:
    Directly on compiled v2 `OracleAdapter.handleCrank` (compact `AdpOff.size = 312 B`):
    EVERY succeeding crank proves `adp` is owned by `progId` with `dataLen = 312` and
    `magic = MAGIC_ADAPTER`, and `(percProg, mkt)` match the birth-immutable pubkeys pinned inside `adp`! -/
theorem oracleAdapter_crank_pins_market_and_prog {input : Ptr} {s s' : SvmState}
    (h : OracleAdapter.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (adp mkt feed oracAuthPda percProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, adp, ix, progId) s ∧
      AccountView.nextCursor adp s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok feed s ∧
      AccountView.nextCursor feed s = .ok oracAuthPda s ∧
      AccountView.nextCursor oracAuthPda s = .ok percProg s ∧
      accOwner s adp = readPubkey s progId ∧
      s.readU64 (adp + ABI.accDataLenOffset) = OracleAdapter.AdpOff.size ∧
      s.readU32 (AccountView.dataPtr adp + OracleAdapter.AdpOff.magic) = OracleAdapter.MAGIC_ADAPTER ∧
      accKey s percProg = readPubkey s (AccountView.dataPtr adp + OracleAdapter.AdpOff.percProg) ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr adp + OracleAdapter.AdpOff.market) := by
  unfold OracleAdapter.handleCrank at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨n, adp, ix, progId⟩, s0, h0, k0⟩
  have hs0 := PureM.parseIxOnly input _ _ _ h0; subst s0
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨_, s1, h1, k1⟩; rcases (require_ok_iff _ _ _ _ _).mp h1 with ⟨_, hs1⟩; subst s1
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨mkt, s2, h2, k2⟩; have hs2 := PureM.nextCursor adp _ _ _ h2; subst s2
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨feed, s3, h3, k3⟩; have hs3 := PureM.nextCursor mkt _ _ _ h3; subst s3
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨oracAuthPda, s4, h4, k4⟩; have hs4 := PureM.nextCursor feed _ _ _ h4; subst s4
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨percProg, s5, h5, k5⟩; have hs5 := PureM.nextCursor oracAuthPda _ _ _ h5; subst s5
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨_, s6, h6, k6⟩; rcases (rawLoadU8_ok_iff _ _ _ _).mp h6 with ⟨_, hs6⟩; subst s6
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨_, s7, h7, k7⟩; rcases (rawLoadU8_ok_iff _ _ _ _).mp h7 with ⟨_, hs7⟩; subst s7
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨_, s8, h8, k8⟩; rcases (rawLoadU8_ok_iff _ _ _ _).mp h8 with ⟨_, hs8⟩; subst s8
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨_, s9, h9, k9⟩; rcases (rawLoadU8_ok_iff _ _ _ _).mp h9 with ⟨_, hs9⟩; subst s9
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨_, s10, h10, k10⟩; rcases (rawLoadU8_ok_iff _ _ _ _).mp h10 with ⟨_, hs10⟩; subst s10
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨_, s11, h11, k11⟩; rcases (require_ok_iff _ _ _ _ _).mp h11 with ⟨_, hs11⟩; subst s11
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨_, s12, h12, k12⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h12 with ⟨ho, hs12⟩; subst ho; subst s12
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨_, s13, h13, k13⟩; rcases (require_ok_iff _ _ _ _ _).mp h13 with ⟨hOwnB, hs13⟩; subst s13
  rcases (bind_ok_iff _ _ _ _ _).mp k13 with ⟨_, s14, h14, k14⟩; unfold AccountView.dataLen at h14; rcases (rawLoadU64_ok_iff _ _ _ _).mp h14 with ⟨hLenDef, hs14⟩; subst hLenDef; subst s14
  rcases (bind_ok_iff _ _ _ _ _).mp k14 with ⟨_, s15, h15, k15⟩; rcases (require_ok_iff _ _ _ _ _).mp h15 with ⟨hLenB, hs15⟩; subst s15
  rcases (bind_ok_iff _ _ _ _ _).mp k15 with ⟨m, s16, h16, k16⟩; rcases (loadU32_ok_iff _ _ _ _ _).mp h16 with ⟨hm, hs16⟩; subst hm; subst s16
  rcases (bind_ok_iff _ _ _ _ _).mp k16 with ⟨_, s17, h17, k17⟩; rcases (require_ok_iff _ _ _ _ _).mp h17 with ⟨hMagB, hs17⟩; subst s17
  rcases (bind_ok_iff _ _ _ _ _).mp k17 with ⟨_, s18, h18, k18⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h18 with ⟨hp, hs18⟩; subst hp; subst s18
  rcases (bind_ok_iff _ _ _ _ _).mp k18 with ⟨_, s19, h19, k19⟩; rcases (require_ok_iff _ _ _ _ _).mp h19 with ⟨hProgB, hs19⟩; subst s19
  rcases (bind_ok_iff _ _ _ _ _).mp k19 with ⟨_, s20, h20, k20⟩; rcases (pubkeyEq_ok_iff _ _ _ _ _).mp h20 with ⟨hm2, hs20⟩; subst hm2; subst s20
  rcases (bind_ok_iff _ _ _ _ _).mp k20 with ⟨_, s21, h21, _⟩; rcases (require_ok_iff _ _ _ _ _).mp h21 with ⟨hMktB, _⟩
  exact ⟨n, adp, mkt, feed, oracAuthPda, percProg, ix, progId, h0, h2, h3, h4, h5,
    of_decide_eq_true hOwnB, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB,
    of_decide_eq_true hProgB, of_decide_eq_true hMktB⟩

/-! ===========================================================================
    SECTION 3: P3 — COMPILED ORACLE SPEED LIMIT & SURVIVAL-SLOT THEOREMS
    =========================================================================== -/

/-- **P3 PART 1 (`p3_compiled_handleUpdateOracle_speed_limit`)**:
    Directly on compiled v2 `Program.handleUpdateOracle`:
    EVERY succeeding oracle update strictly advances `lastOracleSlot < curSlot`, writes
    `0 < newPrice ≤ MAX_PRICE` and `lastOracleSlot' = curSlot`, and whenever the market has
    any open/dead position (`oiLong > 0 ∨ oiShort > 0 ∨ rawBasisLong > 0 ∨ rawBasisShort > 0`)
    enforces the exact paced speed limit:
      - `natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN`,
      - `dt = 1` consecutive-slot half-step `effMaxMove = maxMoveBps >>> 1` (for `maxMoveBps > 1`)! -/
theorem p3_compiled_handleUpdateOracle_speed_limit {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
        let mData := AccountView.dataPtr mkt
        let oldPrice := s.readU64 (mData + MktOff.markPrice)
        let newPrice := s'.readU64 (mData + MktOff.markPrice)
        let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
        let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
        let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
        lastSlot.toNat < s.slot.toNat ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat ∧
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, h0, hSig, _, _, _, hAuth, _, hMkt⟩ :=
    handleUpdateOracle_core_spec hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, h0, hSig, hAuth, fun hmHi hmNW => ?_⟩
  obtain ⟨hSl, hPos, hMax, hMp', hLs', hLoaded⟩ := hMkt hmHi hmNW
  dsimp only at hSl hPos hMax hMp' hLs' hLoaded ⊢
  rw [hMp']
  exact ⟨hSl, hPos, hMax, hLs', fun hNE =>
    let ⟨h1, h2, h3, _⟩ := hLoaded hNE
    ⟨h1, h2, h3⟩⟩

/-- **P3 PART 2 (`p3_compiled_oracle_clamp_and_survival_slots`)**:
    1-slot and `k`-slot survival corollaries from IM above MM under
    `p3_compiled_handleUpdateOracle_speed_limit`:
      1. 1-slot mark-to-market loss is bounded by `ceilDiv (notional₀ * effMaxMove) BPS_DEN`,
      2. Starting at or above IM (`mmBps + effMaxMove ≤ imBps`), 1 clamped step ALWAYS stays
         above MM (`(notional₀ * mmBps) / BPS_DEN + loss ≤ equity₀`, and on drops
         `(notional₁ * mmBps) / BPS_DEN + loss ≤ equity₀`),
      3. Across `k` clamped steps (`∀ t, |P(t+1) - P(t)| ≤ P(t) * stepBps / BPS_DEN`), price
         obeys exact upward & downward compounding bounds AND survives above MM whenever
         `mmBps + kMoveBps ≤ imBps`! -/
theorem p3_compiled_oracle_clamp_and_survival_slots
    (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat)
    (hClamp : natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat)
    (hBuf : mmBps + effMaxMove ≤ imBps)
    (hIm : ceilDiv (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀) :
    let notional₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    let diff := natAbsDiff newPrice oldPrice
    let loss := ceilDiv (effQty * diff) POS_SCALE.toNat
    loss ≤ ceilDiv (effQty * ((oldPrice * effMaxMove) / BPS_DEN.toNat)) POS_SCALE.toNat ∧
    loss ≤ ceilDiv (notional₀ * effMaxMove) BPS_DEN.toNat ∧
    (notional₀ * mmBps) / BPS_DEN.toNat + loss ≤ equity₀ ∧
    (newPrice ≤ oldPrice →
      (ceilDiv (effQty * newPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat + loss ≤ equity₀) ∧
    (∀ (P : Nat → Nat) (stepBps k kMoveBps : Nat),
      P 0 = oldPrice →
      (∀ t, natAbsDiff (P (t + 1)) (P t) ≤ (P t * stepBps) / BPS_DEN.toNat) →
      P k * BPS_DEN.toNat ^ k ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k ∧
      P 0 * (BPS_DEN.toNat - stepBps) ^ k ≤ P k * BPS_DEN.toNat ^ k ∧
      (natAbsDiff (P k) (P 0) * BPS_DEN.toNat ≤ P 0 * kMoveBps →
       mmBps + kMoveBps ≤ imBps →
       (notional₀ * mmBps) / BPS_DEN.toNat +
         ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat ≤ equity₀)) := by
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hLossOfRatio : ∀ {Δ moveBps : Nat},
      Δ * BPS_DEN.toNat ≤ oldPrice * moveBps →
      ceilDiv (effQty * Δ) POS_SCALE.toNat ≤
        ceilDiv (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * moveBps) BPS_DEN.toNat := by
    intro Δ moveBps hRat
    apply ceilDiv_le_of_le_mul hScalePos
    refine Nat.le_of_mul_le_mul_right ?_ hBpsPos
    let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc effQty * Δ * BPS_DEN.toNat
        = effQty * (Δ * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
      _ ≤ effQty * (oldPrice * moveBps) := Nat.mul_le_mul_left effQty hRat
      _ = (effQty * oldPrice) * moveBps := (Nat.mul_assoc _ _ _).symm
      _ ≤ (not₀ * POS_SCALE.toNat) * moveBps := Nat.mul_le_mul_right _ (mul_le_ceilDiv_mul hScalePos)
      _ = (not₀ * moveBps) * POS_SCALE.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (ceilDiv (not₀ * moveBps) BPS_DEN.toNat * BPS_DEN.toNat) * POS_SCALE.toNat :=
            Nat.mul_le_mul_right _ (mul_le_ceilDiv_mul hBpsPos)
      _ = ceilDiv (not₀ * moveBps) BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat :=
            Nat.mul_right_comm _ _ _
  have hRat1 : natAbsDiff newPrice oldPrice * BPS_DEN.toNat ≤ oldPrice * effMaxMove :=
    Nat.le_trans (Nat.mul_le_mul_right _ hClamp) (Nat.div_mul_le_self _ _)
  have hL1 := ceilDiv_mono (d := POS_SCALE.toNat) (Nat.mul_le_mul_left effQty hClamp)
  have hL2 := hLossOfRatio hRat1
  have hSurv1 : (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
      ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀ := by
    let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat
        ≤ (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (not₀ * effMaxMove) BPS_DEN.toNat :=
            Nat.add_le_add_left hL2 _
      _ ≤ ceilDiv (not₀ * mmBps + not₀ * effMaxMove) BPS_DEN.toNat := floor_add_ceilDiv_le hBpsPos
      _ = ceilDiv (not₀ * (mmBps + effMaxMove)) BPS_DEN.toNat := by rw [Nat.mul_add]
      _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := ceilDiv_mono (Nat.mul_le_mul_left _ hBuf)
      _ ≤ equity₀ := hIm
  refine ⟨hL1, hL2, hSurv1, fun hDrop =>
    Nat.le_trans
      (Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ (ceilDiv_mono (Nat.mul_le_mul_left _ hDrop)))) _)
      hSurv1,
    fun P stepBps k kMoveBps hP0 hSteps => ?_⟩
  have hUp : ∀ t, P (t + 1) * BPS_DEN.toNat ≤ P t * (BPS_DEN.toNat + stepBps) := fun t => by
    have ht := hSteps t
    unfold natAbsDiff at ht
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ ht)
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    by_cases hle : P (t + 1) ≤ P t
    · rw [Nat.mul_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte] at hMul; rw [Nat.sub_mul] at hMul; rw [Nat.mul_add]; omega
  have hDn : ∀ t, P t * (BPS_DEN.toNat - stepBps) ≤ P (t + 1) * BPS_DEN.toNat := fun t => by
    have ht := hSteps t
    unfold natAbsDiff at ht
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ ht)
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    by_cases hle : P (t + 1) ≤ P t
    · simp only [hle, ↓reduceIte] at hMul; rw [Nat.sub_mul] at hMul; rw [Nat.mul_sub]; omega
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨oracle_clamp_up_compound P stepBps hUp k,
          oracle_clamp_down_compound P stepBps hDn k, fun hKMove hKBuf => ?_⟩
  rw [hP0] at hKMove
  have hLK := hLossOfRatio hKMove
  let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
  calc (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat
      ≤ (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (not₀ * kMoveBps) BPS_DEN.toNat :=
          Nat.add_le_add_left (by rwa [hP0]) _
    _ ≤ ceilDiv (not₀ * mmBps + not₀ * kMoveBps) BPS_DEN.toNat := floor_add_ceilDiv_le hBpsPos
    _ = ceilDiv (not₀ * (mmBps + kMoveBps)) BPS_DEN.toNat := by rw [Nat.mul_add]
    _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := ceilDiv_mono (Nat.mul_le_mul_left _ hKBuf)
    _ ≤ equity₀ := hIm

end Percolator.Verify.T5
