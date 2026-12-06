/-
  Percolator.Verify.T5OracleAuth
  **T5 + P3 (`op4_updateOracle_authenticated`, `checkFundingCfg_ok_spec`,
             `oracleAdapter_op{2,3,4}_always_fails`, `oracleAmm_op{1,3}_always_fails`,
             `oracleAdapter_crank_pins_market_and_prog`,
             `p3_compiled_handleUpdateOracle_speed_limit`,
             `p3_compiled_oracle_clamp_and_survival_slots`)**:

  Formal verification of oracle authentication, S2 runtime funding-config enforcement
  (100%-trade-fees-to-rewards ABI: `MktOff.size = 360`, 3-arg `Program.checkFundingCfg`),
  zero-admin dispatch surfaces, and P3 compiled price speed-limit & survival-slot bounds
  directly on compiled `percolator-lean` v2:
    1. `Percolator.Program.handleUpdateOracle` (`Op 4`):
       - `oracleAuth` signed (`oracleAuth.isSigner ≠ 0`),
       - `mkt` owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
       - `accKey oracleAuth = mkt.oracleAuth` (birth-immutable; `Op 3` deleted → `PErr.invalidInstruction`),
       - `curSlot > mkt.lastOracleSlot` (strictly at most 1 oracle update per slot),
       - `0 < newPrice ≤ MAX_PRICE`,
       - **S2**: when loaded & `fundingCfg ≠ 0`, 3-arg `checkFundingCfg` is enforced at runtime
         directly against `tradeFeeBps * SLOTS_PER_8H`,
       - **S9**: when loaded & `fundingCfg = 0`, external `fundE6 = 0` is enforced AND
         `effFundSign = 0, effFundE6 = 0` unconditionally (`op4_updateOracle_fundingCfg0_zero_funding`),
         so `kLong'`/`kShort'` move strictly by the pure clamped price delta `diff ≤ maxAllowed`
         with zero funding injection,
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
open LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs
open LeanSVM.Input
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 0: PURE ARITHMETIC ALIASES & HELPERS (VIA `LeanSVM.Verify.MathSpecs`)
    =========================================================================== -/

/-- Exact natural-number absolute difference `|a - b|` (delegated to `MathSpecs.natAbsDiff`). -/
abbrev natAbsDiff := MathSpecs.natAbsDiff

/-- Exact integer ceiling division `⌈a / b⌉` (delegated to `MathSpecs.ceilDiv`). -/
abbrev ceilDiv := MathSpecs.ceilDiv

private theorem ceilDiv_le_of_le_mul {a d K : Nat} (hd : 0 < d) (hle : a ≤ K * d) :
    ceilDiv a d ≤ K := by
  unfold ceilDiv MathSpecs.ceilDiv
  have hlt : (a + d - 1) / d < K + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
  omega

private theorem floor_add_ceilDiv_le {a b d : Nat} (hd : 0 < d) :
    a / d + ceilDiv b d ≤ ceilDiv (a + b) d := by
  unfold ceilDiv MathSpecs.ceilDiv
  have hma := Nat.mul_div_le a d
  have hmb := Nat.mul_div_le (b + d - 1) d
  exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm, Nat.mul_add]; omega)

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
      _ ≤ P k * (BPS_DEN.toNat + stepBps) * BPS_DEN.toNat ^ k := Nat.mul_le_mul_right _ (hStep k)
      _ = P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat + stepBps) := Nat.mul_right_comm _ _ _
      _ ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k * (BPS_DEN.toNat + stepBps) := Nat.mul_le_mul_right _ ih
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
      _ ≤ P k * BPS_DEN.toNat ^ k * (BPS_DEN.toNat - stepBps) := Nat.mul_le_mul_right _ ih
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
    Directly on compiled 3-arg `Program.checkFundingCfg` (100%-trade-fees-to-rewards ABI):
    Pure guard (`s' = s`) that, whenever `fundingCfg ≠ 0`, enforces all built-in funding
    bounds strictly against `feeBudget = tradeFeeBps * SLOTS_PER_8H` with zero `UInt64` overflow! -/
theorem checkFundingCfg_ok_spec (fundingCfg tradeFeeBps maxMoveBps : UInt64)
    (s s' : SvmState)
    (h : Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps s = .ok () s') :
    s' = s ∧
    (fundingCfg ≠ 0 →
      let baseIntE6  := (fundingCfg &&& 0xFFFF).toNat
      let deadbandE6 := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
      let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
      let decaySlots := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
      let feeBudget  := tradeFeeBps.toNat * SLOTS_PER_8H.toNat
      0 < tradeFeeBps.toNat ∧
      tradeFeeBps.toNat ≤ 1000 ∧
      maxMoveBps.toNat ≤ 1500 ∧
      1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧
      1 ≤ decaySlots ∧
      baseIntE6 ≤ maxFundBps * 100 ∧
      deadbandE6 ≤ MAX_FUND_DEADBAND_E6.toNat ∧
      maxFundBps * decaySlots ≤ feeBudget ∧
      maxMoveBps.toNat * decaySlots ≤ feeBudget) := by
  unfold Program.checkFundingCfg at h
  by_cases hnz : fundingCfg != 0
  · simp only [hnz, ↓reduceIte] at h
    rcases (do_require_ok_iff ..).mp h with ⟨hReq, hs'⟩
    refine ⟨hs', fun _ => ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hReq
    rcases hReq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hTfPos, hTfLe⟩, hMm⟩, hMf1⟩, hMfMax⟩, hDec1⟩, hBi⟩, hDb⟩, hMfBud⟩, hMmBud⟩
    have hTfN : tradeFeeBps.toNat ≤ 1000 := UInt64.le_iff_toNat_le.mp hTfLe
    have hMmN : maxMoveBps.toNat ≤ 1500 := UInt64.le_iff_toNat_le.mp hMm
    have hS8hN : SLOTS_PER_8H.toNat = 72000 := rfl
    have h100N : (100 : UInt64).toNat = 100 := rfl
    have hMfLe65 : ((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
    have hDecLe65 : ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤ 65535 := u64_and_ffff_toNat_le _
    have hBudNW : tradeFeeBps.toNat * SLOTS_PER_8H.toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul hTfN (show SLOTS_PER_8H.toNat ≤ 72000 by omega); omega
    have hMf100NW : ((fundingCfg >>> 32) &&& 0xFFFF).toNat * (100 : UInt64).toNat < 2 ^ 64 := by
      rw [h100N]; omega
    have hMfDecNW : ((fundingCfg >>> 32) &&& 0xFFFF).toNat *
        ((fundingCfg >>> 48) &&& 0xFFFF).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul hMfLe65 hDecLe65; omega
    have hMmDecNW : maxMoveBps.toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat < 2 ^ 64 := by
      have := Nat.mul_le_mul hMmN hDecLe65; omega
    refine ⟨UInt64.lt_iff_toNat_lt.mp hTfPos, hTfN, hMmN,
      UInt64.le_iff_toNat_le.mp hMf1, UInt64.le_iff_toNat_le.mp hMfMax,
      UInt64.le_iff_toNat_le.mp hDec1, ?_, UInt64.le_iff_toNat_le.mp hDb, ?_, ?_⟩
    · have := UInt64.le_iff_toNat_le.mp hBi; rw [u64_mul_toNat_noWrap hMf100NW, h100N] at this; exact this
    · have := UInt64.le_iff_toNat_le.mp hMfBud
      rw [u64_mul_toNat_noWrap hMfDecNW, u64_mul_toNat_noWrap hBudNW] at this; exact this
    · have := UInt64.le_iff_toNat_le.mp hMmBud
      rw [u64_mul_toNat_noWrap hMmDecNW, u64_mul_toNat_noWrap hBudNW] at this; exact this
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
    rcases (do_pure_ok_iff ..).mp h with ⟨_, hs'⟩
    refine ⟨hs', fun hne => absurd (bne_iff_ne.mpr hne) hnz⟩

/-- Shared compiled core decomposition of v2 `Program.handleUpdateOracle` (`Op 4`),
    extracting authentication, slot monotonicity, final `(markPrice, lastOracleSlot)` writes,
    P3 loaded-market speed-limit bounds, AND S2 runtime 3-arg `checkFundingCfg` enforcement. -/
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
            0 < tf.toNat ∧
            ((fCfg >>> 32) &&& 0xFFFF).toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
              tf.toNat * SLOTS_PER_8H.toNat ∧
            maxMoveBps.toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
              tf.toNat * SLOTS_PER_8H.toNat))) := by
  unfold Program.handleUpdateOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at h
  rcases h with ⟨⟨mkt, oracleAuth, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireSigner _)] at k; rcases k with ⟨_, h2, k⟩
  have hSig := ((prog_requireSigner_ok_iff ..).mp h2).1
  rw [do_bind_pure_ok_iff (pureM_prog_requireWritable _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _)] at k; rcases k with ⟨_, h4, k⟩
  have ⟨hOwn, _, hMag, _⟩ := (prog_checkOwnedMagic_ok_iff ..).mp h4
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, h5, k⟩
  have hStEq := (do_readU8_ok h5).1; subst hStEq
  rw [do_require_bind_ok] at k; rcases k with ⟨hActB, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _)] at k; rcases k with ⟨_, h7, k⟩
  have hAuthEq := ((prog_requireKeyEq_ok_iff ..).mp h7).1
  rw [do_bind_ok_iff] at k; rcases k with ⟨curSl, a1, ha1, k⟩
  have ⟨hSlotEq, hSlotA1, hSpA1, hClkFrame, _⟩ :=
    do_getSlot_ok (by omega) hSpHi ((prog_getClockSlot_ok_iff_leanSVM curSl s a1).mp ha1)
  subst hSlotEq
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨lastSlot, ha2, k⟩; have hLsEq := (do_readU64_ok ha2).1
  rw [do_require_bind_ok] at k; rcases k with ⟨hGtB, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨newPrice, ha4, k⟩; have hNpEq := (do_readU64_ok ha4).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundE6, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hPB, k⟩
  rcases Bool.and_eq_true _ _ |>.mp hPB with ⟨hPosB, hMaxB⟩
  have hNpPos : 0 < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hPosB)
  have hNpMax : newPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hMaxB)
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oldPrice, ha8, k⟩; have hOpEq := (do_readU64_ok ha8).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiL, ha9, k⟩; have hOiLEq := (do_readU64_ok ha9).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiS, ha10, k⟩; have hOiSEq := (do_readU64_ok ha10).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rL, ha11, k⟩; have hRLEq := (do_readU64_ok ha11).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rS, ha12, k⟩; have hRSEq := (do_readU64_ok ha12).1
  refine ⟨mkt, oracleAuth, ix, progId, newPrice, h0, hSig, hOwn, hMag, beq_iff_eq.mp hActB, hAuthEq, ?_, ?_⟩
  · intro hixHi hixNW
    rw [hNpEq]
    have h1n : (1 : UInt64).toNat = 1 := rfl
    have ha := u64_add_toNat_noWrap (a := ix.ptr) (b := 1) (by omega)
    exact readU64_eq_of_mem_eq_outside (by omega) hClkFrame (fun x hx => by unfold inSpan at hx; omega)
  · intro hmHi hmNW
    let mData := AccountView.dataPtr mkt
    have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
    have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
    have hReadOutside : ∀ {st : SvmState},
        memEqOutside st.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
        ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        st.readU64 (mData + off) = s.readU64 (mData + off) := fun hFr off hfit => by
      have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
      exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)
    have hLsS : lastSlot = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOpS : oldPrice = s.readU64 (mData + MktOff.markPrice) := hOpEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOiLS : oiL = s.readU64 (mData + MktOff.oiLong) := hOiLEq.trans (hReadOutside hClkFrame _ (by decide))
    have hOiSS : oiS = s.readU64 (mData + MktOff.oiShort) := hOiSEq.trans (hReadOutside hClkFrame _ (by decide))
    have hRLS : rL = s.readU64 (mData + MktOff.rawBasisLong) := hRLEq.trans (hReadOutside hClkFrame _ (by decide))
    have hRSS : rS = s.readU64 (mData + MktOff.rawBasisShort) := hRSEq.trans (hReadOutside hClkFrame _ (by decide))
    have hSlotLt : (s.readU64 (mData + MktOff.lastOracleSlot)).toNat < s.slot.toNat := by
      rw [← hLsS]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB)
    let diffU := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
    let tailFinal (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot s.slot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe
    let tailFund (efs : UInt8) (efe adlL adlS : UInt64) : SolanaM Unit := do
      if efe > 0 then
        if efs == 0 then do
          let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
        else do
          let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
          Program.subU64At mData MktOff.kShort dkS
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
      tailFinal efs efe
    let tailAdl (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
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
      tailFund efs efe adlL adlS
    let tailEmpty (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then do
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      tailAdl efs efe
    have hFinal : ∀ (sF : SvmState) (efs : UInt8) (efe : UInt64),
        tailFinal efs efe sF = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sF efs efe hFin
      dsimp only [tailFinal] at hFin
      simp only [do_bind_ok_iff, storeU64_ok_iff, loadU64_ok_iff] at hFin
      rcases hFin with ⟨_, sG, hsG, _, sH, hsH, _, sI, ⟨_, hsI⟩, hLog⟩
      subst sI
      have hLogMem : s'.mem = sH.mem := by
        unfold log64 sysLog64 at hLog; injection hLog with _ hs'; rw [← hs']
      have hReadLog : ∀ p, s'.readU64 p = sH.readU64 p := fun p => by
        unfold SvmState.readU64 SvmState.readU32; rw [hLogMem]
      have hMpFit : MktOff.markPrice.toNat + 8 ≤ MktOff.size.toNat := by decide
      have hLsFit : MktOff.lastOracleSlot.toNat + 8 ≤ MktOff.size.toNat := by decide
      exact ⟨by rw [hReadLog, hsH, readU64_writeU64_field_disj sG mData MktOff.markPrice MktOff.lastOracleSlot s.slot
                      (by decide) (by omega) (by omega), hsG, SvmState.readU64_writeU64_same],
             by rw [hReadLog, hsH, SvmState.readU64_writeU64_same]⟩
    have hFund : ∀ (sE : SvmState) (efs : UInt8) (efe adlL adlS : UInt64),
        tailFund efs efe adlL adlS sE = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sE efs efe adlL adlS hF
      dsimp only [tailFund] at hF
      by_cases he : efe > 0
      · simp only [he, ↓reduceIte] at hF
        split at hF <;> split at hF <;> (
          rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, _, _, hF⟩
          rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, _, _, hF⟩
          rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, _, _, hF⟩
          rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, _, _, hF⟩
          exact hFinal _ efs efe hF)
      · simp only [he, ↓reduceIte] at hF
        exact hFinal _ efs efe hF
    have hAdl : ∀ (sB : SvmState) (efs : UInt8) (efe : UInt64),
        tailAdl efs efe sB = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sB efs efe hB
      dsimp only [tailAdl] at hB
      rw [do_bind_ok_iff] at hB; rcases hB with ⟨adlL, _, _, hB⟩
      rw [do_bind_ok_iff] at hB; rcases hB with ⟨adlS, _, _, hB⟩
      by_cases hUp : newPrice > oldPrice
      · simp only [hUp, ↓reduceIte] at hB
        rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
        rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
        split at hB <;> (
          rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
          rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
          exact hFund _ efs efe adlL adlS hB)
      · simp only [hUp, ↓reduceIte] at hB
        by_cases hDn : oldPrice > newPrice
        · simp only [hDn, ↓reduceIte] at hB
          split at hB <;> (
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, _, _, hB⟩
            exact hFund _ efs efe adlL adlS hB)
        · simp only [hDn, ↓reduceIte] at hB
          exact hFund _ efs efe adlL adlS hB
    have hPostEmpty : ∀ (sA : SvmState) (efs : UInt8) (efe : UInt64),
        tailEmpty efs efe sA = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sA efs efe hT
      dsimp only [tailEmpty] at hT
      by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
      · simp only [hMo, ↓reduceIte] at hT
        rw [do_bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
        rw [do_bind_ok_iff] at hT; rcases hT with ⟨_, _, _, hT⟩
        exact hAdl _ efs efe hT
      · simp only [hMo, ↓reduceIte] at hT
        exact hAdl _ efs efe hT
    by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
    · simp only [hEmp, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
      rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
      rw [do_bind_ok_iff] at k; rcases k with ⟨tpPnl, _, _, k⟩
      have ⟨hMp', hLs'⟩ : s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
        by_cases hTp : (tpPnl == 0) = true
        · simp only [hTp, ↓reduceIte] at k
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          exact hPostEmpty _ 0 0 k
        · simp only [hTp, Bool.false_eq_true, ↓reduceIte] at k
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          exact hPostEmpty _ 0 0 k
      simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
      rcases hEmp with ⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩
      have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by rw [← hOiLS, hE1]; rfl
      have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by rw [← hOiSS, hE2]; rfl
      have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by rw [← hRLS, hE3]; rfl
      have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by rw [← hRSS, hE4]; rfl
      exact ⟨hSlotLt, hNpPos, hNpMax, hMp', hLs', fun hNonEmp => by
        dsimp only [mData] at h0L h0S h0RL h0RS
        rcases hNonEmp with h | h | h | h <;> omega⟩
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawMaxMove, ht1, k⟩
      have hMmEq := (do_readU64_ok ht1).1
      have hMmS : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps) :=
        hMmEq.trans (hReadOutside hClkFrame _ (by decide))
      let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
      rw [do_bind_ok_iff] at k; rcases k with ⟨maxAllowed, aM, haM, k⟩
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hSpA1Nat : a1.stackSp.toNat = s.stackSp.toNat - 40 := by
        rw [hSpA1]; exact u64_sub_toNat_noWrap (by omega)
      have hRoomA1 : StackRoom a1 8 := ⟨by omega, by omega⟩
      have ⟨_, hMaEq, _, _, _, hMemM, _, _⟩ :=
        mulDiv64_full_spec oldPrice effMaxMove BPS_DEN maxAllowed a1 aM hRoomA1 haM
      have hFrameAM : memEqOutside aM.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
        memEqOutside_trans hMemM hClkFrame
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundingCfg, ht2, k⟩
      have hFcEq := (do_readU64_ok ht2).1
      have hFcS : fundingCfg = s.readU64 (mData + MktOff.fundingCfg) :=
        hFcEq.trans (hReadOutside hFrameAM _ (by decide))
      have hRamp : ∀ (sR : SvmState) (efs : UInt8) (efe : UInt64),
          (do if maxAllowed > 0 && diffU >= maxAllowed >>> 1 then
                storeU64 mData MktOff.lastRampSlot s.slot
              tailEmpty efs efe) sR = .ok () s' →
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
        intro sR efs efe hR
        split at hR
        · rw [do_bind_ok_iff] at hR; rcases hR with ⟨_, _, _, hR⟩; exact hPostEmpty _ efs efe hR
        · exact hPostEmpty _ efs efe hR
      have hBranch : diffU.toNat ≤ maxAllowed.toNat ∧
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          (fundingCfg ≠ 0 →
            let tf := s.readU64 (mData + MktOff.tradeFeeBps)
            0 < tf.toNat ∧
            ((fundingCfg >>> 32) &&& 0xFFFF).toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤
              tf.toNat * SLOTS_PER_8H.toNat ∧
            rawMaxMove.toNat * ((fundingCfg >>> 48) &&& 0xFFFF).toNat ≤
              tf.toNat * SLOTS_PER_8H.toNat) := by
        by_cases hFc : (fundingCfg != 0) = true
        · simp only [hFc, ↓reduceIte] at k
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨hClB, k⟩
          rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨tf, ht5, k⟩
          have hTfEq := (do_readU64_ok ht5).1
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, s6, ht6, k⟩
          have ⟨hs6, hS2⟩ := checkFundingCfg_ok_spec fundingCfg tf rawMaxMove aM s6 ht6
          subst s6
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          rw [do_bind_ok_iff] at k; rcases k with ⟨⟨fs, fe, _⟩, _, _, k⟩
          rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, _, k⟩
          have ⟨hMp', hLs'⟩ := hRamp _ fs fe k
          have hTfS : tf = s.readU64 (mData + MktOff.tradeFeeBps) :=
            hTfEq.trans (hReadOutside hFrameAM _ (by decide))
          refine ⟨UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB), hMp', hLs', fun hne => ?_⟩
          have hSpec := hS2 hne
          rw [hTfS] at hSpec
          exact ⟨hSpec.1, hSpec.2.2.2.2.2.2.2.2.1, hSpec.2.2.2.2.2.2.2.2.2⟩
        · simp only [hFc, Bool.false_eq_true, ↓reduceIte] at k
          rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
          rw [do_require_bind_ok] at k; rcases k with ⟨hClB, k⟩
          have ⟨hMp', hLs'⟩ := hRamp _ 0 0 k
          exact ⟨UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB), hMp', hLs',
            fun hne => absurd (bne_iff_ne.mpr hne) hFc⟩
      obtain ⟨hDiffLeMa, hMp', hLs', hS2Out⟩ := hBranch
      have hDiffEq : diffU.toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
        dsimp only [diffU]; unfold natAbsDiff MathSpecs.natAbsDiff
        by_cases hge : newPrice ≥ oldPrice
        · have hgeN : newPrice.toNat ≥ oldPrice.toNat := UInt64.le_iff_toNat_le.mp hge
          simp only [hge, hgeN, ↓reduceIte]; exact u64_sub_toNat_noWrap hgeN
        · have hltN : ¬ newPrice.toNat ≥ oldPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
          simp only [hge, hltN, ↓reduceIte]; exact u64_sub_toNat_noWrap (by omega)
      have hShr1 : ∀ v : UInt64, (v >>> 1).toNat = v.toNat / 2 := fun v => by
        rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hEffLeRaw : effMaxMove.toNat ≤ rawMaxMove.toNat := by
        dsimp only [effMaxMove]
        by_cases hc : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true
        · simp only [hc, ↓reduceIte, hShr1]; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
      have hB1 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat := by
        rw [← hDiffEq]; rw [hMaEq] at hDiffLeMa; exact hDiffLeMa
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
        dsimp only [effMaxMove]; simp only [hCond, ↓reduceIte, hShr1]
      rwa [hEffHalf] at hB1

/-- **T5A (`op4_updateOracle_authenticated`)**:
    Directly on compiled v2 `Percolator.Program.handleUpdateOracle` (`MktOff.size = 360`):
    EVERY succeeding `Op 4` update proves:
      1. `oracleAuth` signed the tx (`oracleAuth.isSigner ≠ 0`),
      2. `mkt` is owned by `progId` with `magic = MAGIC_MARKET` and `status = STATUS_ACTIVE`,
      3. `accKey s oracleAuth = readPubkey s (mkt.dataPtr + MktOff.oracleAuth)` (birth-immutable!),
      4. `s.slot > s.readU64 (mkt.dataPtr + MktOff.lastOracleSlot)` (strictly 1 step per slot!),
      5. `0 < newPrice ≤ MAX_PRICE`,
      6. **S2**: when loaded and `fundingCfg ≠ 0`, 3-arg `checkFundingCfg` holds directly against
         `tradeFeeBps * SLOTS_PER_8H`! -/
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
        let mm := s.readU64 (mData + MktOff.maxMoveBps)
        0 < tf.toNat ∧
        ((fCfg >>> 32) &&& 0xFFFF).toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
          tf.toNat * SLOTS_PER_8H.toNat ∧
        mm.toNat * ((fCfg >>> 48) &&& 0xFFFF).toNat ≤
          tf.toNat * SLOTS_PER_8H.toNat)) := by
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
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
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
  have hLd : loadU8 ix.ptr 0 s = .ok (s.readU8 ix.ptr) s := by unfold loadU8; rw [u64_add_0]; rfl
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
  rw [do_bind_pure_ok_iff (PureM.parseIxOnly input)] at h; rcases h with ⟨⟨n, adp, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor adp)] at k; rcases k with ⟨mkt, h2, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor mkt)] at k; rcases k with ⟨feed, h3, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor feed)] at k; rcases k with ⟨oracAuthPda, h4, k⟩
  rw [do_bind_pure_ok_iff (PureM.nextCursor oracAuthPda)] at k; rcases k with ⟨percProg, h5, k⟩
  repeat (rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, hr, k⟩; rcases do_rawReadU8_ok hr with ⟨_, rfl⟩)
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h12, k⟩; rcases (pubkeyEq_ok_iff ..).mp h12 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hOwnB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h14, k⟩; unfold AccountView.dataLen at h14; rcases do_rawReadU64_ok h14 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hLenB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h16, k⟩; rcases do_readU32_ok h16 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMagB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h18, k⟩; rcases (pubkeyEq_ok_iff ..).mp h18 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hProgB, k⟩
  rw [do_bind_ok_iff] at k; rcases k with ⟨_, _, h20, k⟩; rcases (pubkeyEq_ok_iff ..).mp h20 with ⟨rfl, rfl⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨hMktB, _⟩
  exact ⟨n, adp, mkt, feed, oracAuthPda, percProg, ix, progId, h0, h2, h3, h4, h5,
    of_decide_eq_true hOwnB, beq_iff_eq.mp hLenB, beq_iff_eq.mp hMagB,
    of_decide_eq_true hProgB, of_decide_eq_true hMktB⟩

/-! ===========================================================================
    SECTION 3: P3 — COMPILED ORACLE SPEED LIMIT & SURVIVAL-SLOT THEOREMS
    =========================================================================== -/

/-- **P3 PART 1 (`p3_compiled_handleUpdateOracle_speed_limit`)**:
    Directly on compiled v2 `Program.handleUpdateOracle` (`MktOff.size = 360`):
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
      _ ≤ (not₀ * POS_SCALE.toNat) * moveBps := Nat.mul_le_mul_right _ (ceilDiv_mul_ge _ _ hScalePos)
      _ = (not₀ * moveBps) * POS_SCALE.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (ceilDiv (not₀ * moveBps) BPS_DEN.toNat * BPS_DEN.toNat) * POS_SCALE.toNat :=
            Nat.mul_le_mul_right _ (ceilDiv_mul_ge _ _ hBpsPos)
      _ = ceilDiv (not₀ * moveBps) BPS_DEN.toNat * POS_SCALE.toNat * BPS_DEN.toNat :=
            Nat.mul_right_comm _ _ _
  have hRat1 : natAbsDiff newPrice oldPrice * BPS_DEN.toNat ≤ oldPrice * effMaxMove :=
    Nat.le_trans (Nat.mul_le_mul_right _ hClamp) (Nat.div_mul_le_self _ _)
  have hL1 := MathSpecs.ceilDiv_mono (d := POS_SCALE.toNat) (Nat.mul_le_mul_left effQty hClamp)
  have hL2 := hLossOfRatio hRat1
  have hSurv1 : (ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
      ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀ := by
    let not₀ := ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat
        ≤ (not₀ * mmBps) / BPS_DEN.toNat + ceilDiv (not₀ * effMaxMove) BPS_DEN.toNat :=
            Nat.add_le_add_left hL2 _
      _ ≤ ceilDiv (not₀ * mmBps + not₀ * effMaxMove) BPS_DEN.toNat := floor_add_ceilDiv_le hBpsPos
      _ = ceilDiv (not₀ * (mmBps + effMaxMove)) BPS_DEN.toNat := by rw [Nat.mul_add]
      _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hBuf)
      _ ≤ equity₀ := hIm
  refine ⟨hL1, hL2, hSurv1, fun hDrop =>
    Nat.le_trans
      (Nat.add_le_add_right
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ (MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hDrop)))) _)
      hSurv1,
    fun P stepBps k kMoveBps hP0 hSteps => ?_⟩
  have hUp : ∀ t, P (t + 1) * BPS_DEN.toNat ≤ P t * (BPS_DEN.toNat + stepBps) := fun t => by
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ (hSteps t))
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    have hAdd : P (t + 1) ≤ P t + natAbsDiff (P (t + 1)) (P t) := (natAbsDiff_add_le (P (t + 1)) (P t)).1
    have hM := Nat.mul_le_mul_right BPS_DEN.toNat hAdd
    rw [Nat.add_mul] at hM; rw [Nat.mul_add]; omega
  have hDn : ∀ t, P t * (BPS_DEN.toNat - stepBps) ≤ P (t + 1) * BPS_DEN.toNat := fun t => by
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ (hSteps t))
      (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    have hAdd : P t ≤ P (t + 1) + natAbsDiff (P (t + 1)) (P t) := (natAbsDiff_add_le (P (t + 1)) (P t)).2
    have hM := Nat.mul_le_mul_right BPS_DEN.toNat hAdd
    rw [Nat.add_mul] at hM; rw [Nat.mul_sub]; omega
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
    _ ≤ ceilDiv (not₀ * imBps) BPS_DEN.toNat := MathSpecs.ceilDiv_mono (Nat.mul_le_mul_left _ hKBuf)
    _ ≤ equity₀ := hIm

/-! ===========================================================================
    SECTION 4: GAP-1 EXACT DIRECTIONAL `k`-ACCUMULATOR & BUILT-IN FUNDING SPEC
    =========================================================================== -/

/-- Exact winning-side `k`-accumulator step (`⌊adl * d / ADL_ONE⌋`), matching
    `Math.mulDiv64 adl d ADL_ONE` in `Program.handleUpdateOracle`. -/
def oracleWinDelta (adl d : Nat) : Nat :=
  mulDivNat adl d ADL_ONE.toNat

/-- Exact losing-side `k`-accumulator step (`if r = 0 then d else ⌈oi * d / r⌉`), matching
    `if r == 0 then pure d else Math.mulDiv64Ceil oi d r` in `Program.handleUpdateOracle`. -/
def oracleLoseDelta (oi r d : Nat) : Nat :=
  if r = 0 then d else ceilDiv (oi * d) r

theorem oracleWinDelta_zero (adl : Nat) : oracleWinDelta adl 0 = 0 := by
  unfold oracleWinDelta mulDivNat; simp

theorem oracleLoseDelta_zero (oi r : Nat) : oracleLoseDelta oi r 0 = 0 := by
  unfold oracleLoseDelta ceilDiv MathSpecs.ceilDiv
  split
  · rfl
  · next hr =>
    have hrPos : 0 < r := Nat.pos_of_ne_zero hr
    simp only [Nat.mul_zero, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)

theorem oracleLoseDelta_pos {oi r d : Nat} (hd : 0 < d) (hSide : r = 0 ∨ 0 < oi) :
    1 ≤ oracleLoseDelta oi r d := by
  unfold oracleLoseDelta ceilDiv MathSpecs.ceilDiv
  split
  · omega
  · next hr =>
    have hrPos : 0 < r := Nat.pos_of_ne_zero hr
    have hoiPos : 0 < oi := by rcases hSide with h0 | hp; exact absurd h0 hr; exact hp
    have hProdPos : 1 ≤ oi * d := Nat.mul_pos hoiPos hd
    exact (Nat.le_div_iff_mul_le hrPos).mpr (by omega)

theorem oracleWinDelta_pos {adl d : Nat} (hGe : ADL_ONE.toNat ≤ adl * d) :
    1 ≤ oracleWinDelta adl d := by
  unfold oracleWinDelta mulDivNat
  have hOnePos : 0 < ADL_ONE.toNat := by decide
  exact (Nat.le_div_iff_mul_le hOnePos).mpr (by omega)

private theorem fundingRateDt_bound
    (rawSign : UInt8) (rateMagRaw maxFundE6 baseDb premDt dt : UInt64)
    (hMf : maxFundE6.toNat ≤ 100000) (hDt : dt.toNat ≤ SLOTS_PER_8H.toNat)
    (hPremLe : premDt.toNat ≤ dt.toNat) :
    let rateMagE6 := if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6
    let zeroPremRateE6 := if baseDb < maxFundE6 then baseDb else maxFundE6
    let premAcc := rateMagE6 * premDt
    let baseAcc := zeroPremRateE6 * (dt - premDt)
    (if rawSign == 0 then premAcc + baseAcc
     else if premAcc >= baseAcc then premAcc - baseAcc
     else baseAcc - premAcc).toNat ≤ maxFundE6.toNat * dt.toNat := by
  dsimp only
  have hS8 : SLOTS_PER_8H.toNat = 72000 := rfl
  have hRmLe : (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6).toNat ≤ maxFundE6.toNat := by
    by_cases h : rateMagRaw < maxFundE6
    · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  have hZrLe : (if baseDb < maxFundE6 then baseDb else maxFundE6).toNat ≤ maxFundE6.toNat := by
    by_cases h : baseDb < maxFundE6
    · simp only [h, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  have hTail : (dt - premDt).toNat = dt.toNat - premDt.toNat := u64_sub_toNat_noWrap hPremLe
  have hPremNW : (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6).toNat * premDt.toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hRmLe hPremLe
    have := Nat.mul_le_mul hMf hDt
    omega
  have hBaseNW : (if baseDb < maxFundE6 then baseDb else maxFundE6).toNat * (dt - premDt).toNat < 2 ^ 64 := by
    have h1 : (dt - premDt).toNat ≤ dt.toNat := by omega
    have := Nat.mul_le_mul hZrLe h1
    have := Nat.mul_le_mul hMf hDt
    omega
  have hPremEq := u64_mul_toNat_noWrap hPremNW
  have hBaseEq := u64_mul_toNat_noWrap hBaseNW
  have hSumLe : ((if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt).toNat +
      ((if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)).toNat ≤
      maxFundE6.toNat * dt.toNat := by
    rw [hPremEq, hBaseEq, hTail]
    have h1 := Nat.mul_le_mul_right premDt.toNat hRmLe
    have h2 := Nat.mul_le_mul_right (dt.toNat - premDt.toNat) hZrLe
    calc (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6).toNat * premDt.toNat +
          (if baseDb < maxFundE6 then baseDb else maxFundE6).toNat * (dt.toNat - premDt.toNat)
        ≤ maxFundE6.toNat * premDt.toNat + maxFundE6.toNat * (dt.toNat - premDt.toNat) := Nat.add_le_add h1 h2
      _ = maxFundE6.toNat * (premDt.toNat + (dt.toNat - premDt.toNat)) := (Nat.mul_add ..).symm
      _ = maxFundE6.toNat * dt.toNat := by rw [Nat.add_sub_of_le hPremLe]
  have hSumNW : ((if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt).toNat +
      ((if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)).toNat < 2 ^ 64 := by
    have := Nat.mul_le_mul hMf hDt; omega
  by_cases hs : (rawSign == 0) = true
  · simp only [hs, ↓reduceIte]
    rw [u64_add_toNat_noWrap hSumNW]; exact hSumLe
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : (if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt ≥
        (if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)
    · simp only [hge, ↓reduceIte]
      rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hge)]; omega
    · simp only [hge, ↓reduceIte]
      have hle : ((if rateMagRaw < maxFundE6 then rateMagRaw else maxFundE6) * premDt).toNat ≤
          ((if baseDb < maxFundE6 then baseDb else maxFundE6) * (dt - premDt)).toNat :=
        Nat.le_of_not_lt fun hlt => hge (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      rw [u64_sub_toNat_noWrap hle]; omega

private theorem do_if_val_ok {P : Prop} [Decidable P] {α β : Type}
    {t e : SolanaM α} {k : α → SolanaM β} {s s' : SvmState} {b : β}
    (h : (if P then t >>= k else e >>= k) s = .ok b s') :
    ∃ a s1, (if P then t else e) s = .ok a s1 ∧ k a s1 = .ok b s' := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h ⊢; exact (do_bind_ok_iff ..).mp h
  · simp only [hp, ↓reduceIte] at h ⊢; exact (do_bind_ok_iff ..).mp h

private theorem ite_sol_cases {P : Prop} [Decidable P] {α : Type} {t e : SolanaM α}
    {s s' : SvmState} {a : α} (h : (if P then t else e) s = .ok a s') :
    (P ∧ t s = .ok a s') ∨ (¬ P ∧ e s = .ok a s') := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte] at h; exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact Or.inr ⟨hp, h⟩

/-- Compiled specification of `Program.computeBuiltInFunding`:
    1. Pure stack-only footprint (`StackStep s s' 16`, zero writes outside `[0, STACK_MEM_HI)`),
    2. Strict remaining-budget cap (`fundE6 ≤ remBudget`),
    3. Birth-frozen `dt`-scaled `maxFund8hBps` cap (`fundE6 ≤ oldPrice * (maxFundBps * 100 * dt) / (POS_SCALE * SLOTS_PER_8H)`
       and equivalently `(oldPrice * maxFundBps * dt) / (BPS_DEN * SLOTS_PER_8H)`),
    4. Exact inside-deadband zero-funding guarantee (`baseIntE6 = 0 ∧ |cur - PREM_ZERO| ≤ deadbandE6 → fundE6 = 0`). -/
theorem computeBuiltInFunding_ok_spec
    (fundingCfg premBiased oldPrice remBudget dt : UInt64)
    (fSign : UInt8) (fundE6 nextPrem : UInt64) (s s' : SvmState)
    (hSp : StackRoom s 16)
    (hOk : Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
      .ok (fSign, fundE6, nextPrem) s') :
    let baseIntE6  := (fundingCfg &&& 0xFFFF).toNat
    let deadbandE6 := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
    let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
    let cur        := if premBiased == 0 then PREM_ZERO else premBiased
    StackStep s s' 16 ∧
    memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
    fundE6.toNat ≤ remBudget.toNat ∧
    (maxFundBps ≤ MAX_FUND_8H_BPS.toNat → dt.toNat ≤ SLOTS_PER_8H.toNat →
      fundE6.toNat ≤ mulDivNat oldPrice.toNat (maxFundBps * 100 * dt.toNat)
        (POS_SCALE.toNat * SLOTS_PER_8H.toNat) ∧
      fundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dt.toNat) /
        (BPS_DEN.toNat * SLOTS_PER_8H.toNat)) ∧
    (baseIntE6 = 0 → natAbsDiff cur.toNat PREM_ZERO.toNat ≤ deadbandE6 → fundE6 = 0) := by
  unfold Program.computeBuiltInFunding at hOk
  dsimp only at hOk ⊢
  let baseIntU  := fundingCfg &&& 0xFFFF
  let deadbandU := (fundingCfg >>> 16) &&& 0xFFFF
  let maxFundU  := ((fundingCfg >>> 32) &&& 0xFFFF) * 100
  let decayU    := (fundingCfg >>> 48) &&& 0xFFFF
  let cur       := if premBiased == 0 then PREM_ZERO else premBiased
  let baseBiased := PREM_ZERO + baseIntU
  let rateBiased :=
    if baseBiased >= cur then
      let d := baseBiased - cur
      cur + (if d < deadbandU then d else deadbandU)
    else
      let d := cur - baseBiased
      cur - (if d < deadbandU then d else deadbandU)
  let rawSign : UInt8 := if rateBiased >= PREM_ZERO then 0 else 1
  let rateMagRaw := if rateBiased >= PREM_ZERO then rateBiased - PREM_ZERO else PREM_ZERO - rateBiased
  let rateMagE6 := if rateMagRaw < maxFundU then rateMagRaw else maxFundU
  let premDt := if decayU == 0 || dt < decayU then dt else decayU
  let tailDt := dt - premDt
  let baseDb := if baseIntU < deadbandU then baseIntU else deadbandU
  let zeroPremRateE6 := if baseDb < maxFundU then baseDb else maxFundU
  let premAcc := rateMagE6 * premDt
  let baseAcc := zeroPremRateE6 * tailDt
  let totalRateDt :=
    if rawSign == 0 then premAcc + baseAcc
    else if premAcc >= baseAcc then premAcc - baseAcc
    else baseAcc - premAcc
  rcases do_if_val_ok hOk with ⟨rawFundE6, s1, hRaw, hTail⟩
  have hStep1 : StackStep s s1 8 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      (totalRateDt = 0 → rawFundE6 = 0) ∧
      (((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat → dt.toNat ≤ SLOTS_PER_8H.toNat →
        rawFundE6.toNat ≤ mulDivNat oldPrice.toNat
          (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
          (POS_SCALE.toNat * SLOTS_PER_8H.toNat)) := by
    rcases ite_sol_cases hRaw with ⟨_, hZero⟩ | ⟨hNz, hMul⟩
    · rcases (do_pure_ok_iff ..).mp hZero with ⟨rfl, hs1⟩; subst s1
      exact ⟨StackStep.refl s 8, memEqOutside_refl s.mem _, fun _ => rfl, fun _ _ => Nat.zero_le _⟩
    · have ⟨_, hEq, _, _, hSt1, hFr1, _, _⟩ :=
        mulDiv64_full_spec oldPrice totalRateDt (POS_SCALE * SLOTS_PER_8H) rawFundE6 s s1
          (hSp.mono (by omega)) hMul
      refine ⟨hSt1, hFr1, fun hTr0 => ?_, fun hMfLe hDtLe => ?_⟩
      · exfalso
        have hTrue : (totalRateDt == 0 || dt == 0 || remBudget == 0) = true := by
          rw [hTr0]; simp
        exact hNz hTrue
      · have hDenEq : (POS_SCALE * SLOTS_PER_8H).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := by decide
        have hMfMax : MAX_FUND_8H_BPS.toNat = 1000 := rfl
        have h100 : (100 : UInt64).toNat = 100 := rfl
        have hMf100 : maxFundU.toNat = ((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 := by
          dsimp only [maxFundU]
          rw [u64_mul_toNat_noWrap (by rw [h100]; omega), h100]
        have hPremLe : premDt.toNat ≤ dt.toNat := by
          dsimp only [premDt]
          by_cases hc : (decayU == 0 || dt < decayU) = true
          · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
            exact Nat.le_of_not_lt fun hlt => hc.2 (UInt64.lt_iff_toNat_lt.mpr hlt)
        rw [hEq, MathSpecs.floorMulDiv_eq_mulDivNat, hDenEq, ← hMf100]
        unfold mulDivNat
        exact Nat.div_le_div_right (Nat.mul_le_mul_left oldPrice.toNat
          (fundingRateDt_bound rawSign rateMagRaw maxFundU baseDb premDt dt (by omega) hDtLe hPremLe))
  rcases hStep1 with ⟨hSt1, hFr1, hRawZero, hRawBd⟩
  have hSp1 : StackRoom s1 8 := hSt1.room_after (need := 8) hSp
  have hStep2 : StackStep s1 s' 8 ∧
      memEqOutside s'.mem s1.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      fundE6 = (if rawFundE6 < remBudget then rawFundE6 else remBudget) := by
    rcases ite_sol_cases hTail with ⟨_, hDec⟩ | ⟨_, hKeep⟩
    · rw [do_bind_ok_iff] at hDec; rcases hDec with ⟨_, s2, hP1, hP2⟩
      rcases (do_pure_ok_iff ..).mp hP1 with ⟨_, hs2⟩; subst s2
      rcases (do_pure_ok_iff ..).mp hP2 with ⟨hProd, hs'⟩; subst s'
      exact ⟨StackStep.refl s1 8, memEqOutside_refl s1.mem _, (Prod.mk.inj (Prod.mk.inj hProd).2).1⟩
    · rcases ite_sol_cases hKeep with ⟨_, hPos⟩ | ⟨_, hNeg⟩
      · rw [do_bind_ok_iff] at hPos; rcases hPos with ⟨dec, s2a, hMul, hRet2⟩
        rw [do_bind_ok_iff] at hRet2; rcases hRet2 with ⟨_, s2b, hP1, hP2⟩
        rcases (do_pure_ok_iff ..).mp hP1 with ⟨_, hs2b⟩; subst s2b
        rcases (do_pure_ok_iff ..).mp hP2 with ⟨hProd, hs'⟩; subst s'
        have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ := mulDiv64_full_spec _ _ _ dec s1 s2a hSp1 hMul
        exact ⟨hSt2, hFr2, (Prod.mk.inj (Prod.mk.inj hProd).2).1⟩
      · rw [do_bind_ok_iff] at hNeg; rcases hNeg with ⟨dec, s2a, hMul, hRet2⟩
        rw [do_bind_ok_iff] at hRet2; rcases hRet2 with ⟨_, s2b, hP1, hP2⟩
        rcases (do_pure_ok_iff ..).mp hP1 with ⟨_, hs2b⟩; subst s2b
        rcases (do_pure_ok_iff ..).mp hP2 with ⟨hProd, hs'⟩; subst s'
        have ⟨_, _, _, _, hSt2, hFr2, _, _⟩ := mulDiv64_full_spec _ _ _ dec s1 s2a hSp1 hMul
        exact ⟨hSt2, hFr2, (Prod.mk.inj (Prod.mk.inj hProd).2).1⟩
  rcases hStep2 with ⟨hSt2, hFr2, hFeEq⟩
  have hFundLeRem : fundE6.toNat ≤ remBudget.toNat := by
    rw [hFeEq]; by_cases hlt : rawFundE6 < remBudget
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
  have hFundLeRaw : fundE6.toNat ≤ rawFundE6.toNat := by
    rw [hFeEq]; by_cases hlt : rawFundE6 < remBudget
    · simp only [hlt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hlt, ↓reduceIte]; exact Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
  refine ⟨hSt1.trans hSt2, memEqOutside_trans hFr2 hFr1, hFundLeRem, ?_, ?_⟩
  · intro hMfLe hDtLe
    have hB := Nat.le_trans hFundLeRaw (hRawBd hMfLe hDtLe)
    refine ⟨hB, ?_⟩
    have hDivEq : mulDivNat oldPrice.toNat (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
        (POS_SCALE.toNat * SLOTS_PER_8H.toNat) =
        (oldPrice.toNat * ((fundingCfg >>> 32) &&& 0xFFFF).toNat * dt.toNat) /
        (BPS_DEN.toNat * SLOTS_PER_8H.toNat) := by
      unfold mulDivNat
      have hNum : oldPrice.toNat * (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat) =
          (oldPrice.toNat * ((fundingCfg >>> 32) &&& 0xFFFF).toNat * dt.toNat) * 100 := by
        rw [Nat.mul_right_comm ((fundingCfg >>> 32) &&& 0xFFFF).toNat 100 dt.toNat,
            ← Nat.mul_assoc, ← Nat.mul_assoc]
      have hDen : POS_SCALE.toNat * SLOTS_PER_8H.toNat =
          (BPS_DEN.toNat * SLOTS_PER_8H.toNat) * 100 := by decide
      rw [hNum, hDen, Nat.mul_div_mul_right _ _ (by omega)]
    rwa [hDivEq] at hB
  · intro hBase0 hDead
    have hBaseU0 : baseIntU = 0 := UInt64.toNat_inj.mp hBase0
    have hBaseBiased : baseBiased = PREM_ZERO := by
      dsimp only [baseBiased]; rw [hBaseU0]; exact u64_add_0 PREM_ZERO
    have hRateEq : rateBiased = PREM_ZERO := by
      dsimp only [rateBiased]
      rw [hBaseBiased]
      have hDead' : natAbsDiff cur.toNat PREM_ZERO.toNat ≤ deadbandU.toNat := hDead
      unfold natAbsDiff MathSpecs.natAbsDiff at hDead'
      by_cases hge : PREM_ZERO ≥ cur
      · have hgeN : cur.toNat ≤ PREM_ZERO.toNat := UInt64.le_iff_toNat_le.mp hge
        have hdLe : (PREM_ZERO - cur).toNat ≤ deadbandU.toNat := by
          rw [u64_sub_toNat_noWrap hgeN]
          by_cases hrev : cur.toNat ≥ PREM_ZERO.toNat
          · simp only [hrev, ↓reduceIte] at hDead'; omega
          · simp only [hrev, ↓reduceIte] at hDead'; exact hDead'
        simp only [hge, ↓reduceIte]
        have hMin : (if PREM_ZERO - cur < deadbandU then PREM_ZERO - cur else deadbandU) = PREM_ZERO - cur := by
          by_cases hlt : PREM_ZERO - cur < deadbandU
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hgeD : deadbandU.toNat ≤ (PREM_ZERO - cur).toNat :=
              Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
            exact UInt64.toNat_inj.mp (by omega)
        rw [hMin]
        exact UInt64.toNat_inj.mp (by
          rw [u64_add_toNat_noWrap (by rw [u64_sub_toNat_noWrap hgeN]; have := PREM_ZERO.toNat_lt; omega),
              u64_sub_toNat_noWrap hgeN]; omega)
      · have hltN : PREM_ZERO.toNat < cur.toNat :=
          Nat.lt_of_not_le fun h => hge (UInt64.le_iff_toNat_le.mpr h)
        have hrev : cur.toNat ≥ PREM_ZERO.toNat := by omega
        simp only [hrev, ↓reduceIte] at hDead'
        have hdLe : (cur - PREM_ZERO).toNat ≤ deadbandU.toNat := by
          rw [u64_sub_toNat_noWrap (by omega)]; exact hDead'
        simp only [hge, ↓reduceIte]
        have hMin : (if cur - PREM_ZERO < deadbandU then cur - PREM_ZERO else deadbandU) = cur - PREM_ZERO := by
          by_cases hlt : cur - PREM_ZERO < deadbandU
          · simp only [hlt, ↓reduceIte]
          · simp only [hlt, ↓reduceIte]
            have hgeD : deadbandU.toNat ≤ (cur - PREM_ZERO).toNat :=
              Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
            exact UInt64.toNat_inj.mp (by omega)
        rw [hMin]
        exact UInt64.toNat_inj.mp (by
          rw [u64_sub_toNat_noWrap (by rw [u64_sub_toNat_noWrap (by omega)]; omega),
              u64_sub_toNat_noWrap (by omega)]; omega)
    have hZeroMin : ∀ a : UInt64, (if (0 : UInt64) < a then (0 : UInt64) else a) = 0 := fun a => by
      by_cases h : (0 : UInt64) < a
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        have h0 : a.toNat = 0 := Nat.eq_zero_of_not_pos fun hpos => h (UInt64.lt_iff_toNat_lt.mpr hpos)
        exact UInt64.toNat_inj.mp h0
    have hRmRaw0 : rateMagRaw = 0 := by
      dsimp only [rateMagRaw]; rw [hRateEq]; simp
    have hRmE60 : rateMagE6 = 0 := by dsimp only [rateMagE6]; rw [hRmRaw0]; exact hZeroMin _
    have hPremAcc0 : premAcc = 0 := by dsimp only [premAcc]; rw [hRmE60]; simp
    have hBaseDb0 : baseDb = 0 := by dsimp only [baseDb]; rw [hBaseU0]; exact hZeroMin _
    have hZr0 : zeroPremRateE6 = 0 := by dsimp only [zeroPremRateE6]; rw [hBaseDb0]; exact hZeroMin _
    have hBaseAcc0 : baseAcc = 0 := by dsimp only [baseAcc]; rw [hZr0]; simp
    have hTr0 : totalRateDt = 0 := by
      dsimp only [totalRateDt]; rw [hPremAcc0, hBaseAcc0]; split <;> simp
    have hRaw0 := hRawZero hTr0
    rw [hFeEq, hRaw0]; exact hZeroMin _

/-- **Gap-1 Master Theorem (`op4_updateOracle_exact_k_direction_and_funding`)**:
    Directly on compiled v2 `Percolator.Program.handleUpdateOracle` (`Op 4`) on any non-empty
    market (`oiLong > 0 ∨ oiShort > 0 ∨ rawBasisLong > 0 ∨ rawBasisShort > 0`):
      1. **Exact directional `k`-accumulator settlement (closes sign-bug gap!):**
         - Proves exact post-state `kLong'` and `kShort'` separating price move `diff` and
           funding `effFundE6` in both `Nat` (zero overflow, zero underflow!) and signed `Int`:
             `kL' + pLossL + fLossL = kL + pGainL + fGainL`,
             `kS' + pLossS + fLossS = kS + pGainS + fGainS`.
         - When `effFundE6 = 0` and `newPrice ≥ oldPrice`:
             `kL' = kL + ⌊adlL * (newPrice - oldPrice) / ADL_ONE⌋ ≥ kL` AND
             `kS' + oracleLoseDelta oiS rS (newPrice - oldPrice) = kS` (`kS' ≤ kS`) —
             longs gain, shorts lose!
         - When `effFundE6 = 0` and `newPrice ≤ oldPrice`:
             `kL' + oracleLoseDelta oiL rL (oldPrice - newPrice) = kL` (`kL' ≤ kL`) AND
             `kS' = kS + ⌊adlS * (oldPrice - newPrice) / ADL_ONE⌋ ≥ kS` —
             shorts gain, longs lose!
         - When `effFundE6 > 0` and `newPrice = oldPrice`:
             `effFundSign = 0` ⇒ longs pay shorts (`kL' ≤ kL ∧ kS' ≥ kS`);
             `effFundSign ≠ 0` ⇒ shorts pay longs (`kS' ≤ kS ∧ kL' ≥ kL`).
      2. **Exact built-in funding linkage (closes funding-cap gap!):**
         - Combined clamp `diff + effFundE6 ≤ maxAllowed` ALWAYS holds.
         - Whenever `fundingCfg ≠ 0`:
           - External caller-supplied `fundE6 == 0` is strictly enforced,
           - `Program.checkFundingCfg` succeeded (birth-frozen cap & wash-manipulation guard),
           - `(effFundSign, effFundE6, nextPrem)` is literally the output of compiled
             `Program.computeBuiltInFunding fundingCfg curPrem oldPrice (maxAllowed - diff) dt`
             with `premiumEwma' = nextPrem`,
           - `effFundE6 ≤ maxAllowed - diff` AND `diff + effFundE6 ≤ maxAllowed`,
           - For `dt ≤ SLOTS_PER_8H`, `effFundE6` is strictly bounded by the `dt`-scaled
             birth-frozen `maxFund8hBps` cap `⌊oldPrice * (maxFundBps * 100 * dt) / (POS_SCALE * SLOTS_PER_8H)⌋`
             (`= ⌊oldPrice * maxFundBps * dt / (BPS_DEN * SLOTS_PER_8H)⌋`),
           - Inside deadband (`baseIntE6 = 0 ∧ |curPrem - PREM_ZERO| ≤ deadbandE6`), `effFundE6 = 0`!
      3. **S9 zero-funding enforcement when `fundingCfg = 0`:**
         - External caller-supplied `fundE6 == 0` is strictly enforced,
         - `effFundSign = 0` AND `effFundE6 = 0` unconditionally,
         - `diff ≤ maxAllowed` and `kLong'`/`kShort'` move STRICTLY by the pure clamped price delta
           (`kL' + pLossL = kL + pGainL` and `kS' + pLossS = kS + pGainS`) with ZERO funding injection! -/
theorem op4_updateOracle_exact_k_direction_and_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (newPrice : UInt64) (effFundSign : UInt8) (effFundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       let oldPrice := s.readU64 (mData + MktOff.markPrice)
       let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
       let rawMaxMove := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
       let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
       let diff := natAbsDiff newPrice.toNat oldPrice.toNat
       let adlL := s.readU64 (mData + MktOff.adlLong)
       let adlS := s.readU64 (mData + MktOff.adlShort)
       let kL   := s.readU64 (mData + MktOff.kLong)
       let kS   := s.readU64 (mData + MktOff.kShort)
       let kL'  := s'.readU64 (mData + MktOff.kLong)
       let kS'  := s'.readU64 (mData + MktOff.kShort)
       let fundingCfg := s.readU64 (mData + MktOff.fundingCfg)
       let extFundE6  := s.readU64 (ix.ptr + 10)
       let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
       let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
       let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
       let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
       let fGainL := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then oracleWinDelta adlL.toNat effFundE6.toNat else 0
       let fLossL := if 0 < effFundE6.toNat ∧ effFundSign = 0 then oracleLoseDelta oiL.toNat rL.toNat effFundE6.toNat else 0
       let fGainS := if 0 < effFundE6.toNat ∧ effFundSign = 0 then oracleWinDelta adlS.toNat effFundE6.toNat else 0
       let fLossS := if 0 < effFundE6.toNat ∧ effFundSign ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat effFundE6.toNat else 0
       -- (1) Post-state price, slot, and combined clamp
       newPrice = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
       s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
       diff + effFundE6.toNat ≤ maxAllowed ∧
       -- (2) Exact separated `kLong'` & `kShort'` equations (Nat + signed Int, zero wrap)
       kL'.toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL ∧
       kS'.toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS ∧
       (kL'.toNat : Int) - (kL.toNat : Int) = (pGainL : Int) - (pLossL : Int) + (fGainL : Int) - (fLossL : Int) ∧
       (kS'.toNat : Int) - (kS.toNat : Int) = (pGainS : Int) - (pLossS : Int) + (fGainS : Int) - (fLossS : Int) ∧
       -- (3) Explicit pure-price directional sign theorems (`effFundE6 = 0`)
       (effFundE6 = 0 → oldPrice.toNat ≤ newPrice.toNat →
         kL.toNat ≤ kL'.toNat ∧
         kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
         kS'.toNat ≤ kS.toNat ∧
         kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat) ∧
       (effFundE6 = 0 → newPrice.toNat ≤ oldPrice.toNat →
         kL'.toNat ≤ kL.toNat ∧
         kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
         kS.toNat ≤ kS'.toNat ∧
         kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat)) ∧
       -- (4) Explicit pure-funding directional sign theorems (`effFundE6 > 0`, `newPrice = oldPrice`)
       (0 < effFundE6.toNat → newPrice = oldPrice →
         (effFundSign = 0 →
           kL'.toNat ≤ kL.toNat ∧
           kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat effFundE6.toNat = kL.toNat ∧
           kS.toNat ≤ kS'.toNat ∧
           kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat effFundE6.toNat) ∧
         (effFundSign ≠ 0 →
           kS'.toNat ≤ kS.toNat ∧
           kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat effFundE6.toNat = kS.toNat ∧
           kL.toNat ≤ kL'.toNat ∧
           kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat effFundE6.toNat)) ∧
       -- (5) Built-in funding linkage when `fundingCfg ≠ 0`
       (fundingCfg ≠ 0 →
         let baseIntE6  := (fundingCfg &&& 0xFFFF).toNat
         let deadbandE6 := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
         let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
         let decaySlots := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
         let tf         := s.readU64 (mData + MktOff.tradeFeeBps)
         let dtRaw      := s.slot - lastSlot
         let maxStale   := s.readU64 (mData + MktOff.maxStaleness)
         let dt         := if dtRaw < maxStale then dtRaw else maxStale
         let curPrem    := s.readU64 (mData + MktOff.premiumEwma)
         let diffU      := if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice
         extFundE6 = 0 ∧
         0 < tf.toNat ∧ tf.toNat ≤ 1000 ∧ rawMaxMove.toNat ≤ 1500 ∧
         1 ≤ maxFundBps ∧ maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧ 1 ≤ decaySlots ∧
         baseIntE6 ≤ maxFundBps * 100 ∧ deadbandE6 ≤ MAX_FUND_DEADBAND_E6.toNat ∧
         maxFundBps * decaySlots ≤ tf.toNat * SLOTS_PER_8H.toNat ∧
         rawMaxMove.toNat * decaySlots ≤ tf.toNat * SLOTS_PER_8H.toNat ∧
         (∃ (sF1 sF2 : SvmState) (maxAllowedU nextPrem : UInt64),
           maxAllowedU.toNat = maxAllowed ∧
           Program.computeBuiltInFunding fundingCfg curPrem oldPrice (maxAllowedU - diffU) dt sF1 =
             .ok (effFundSign, effFundE6, nextPrem) sF2 ∧
           s'.readU64 (mData + MktOff.premiumEwma) = nextPrem) ∧
         effFundE6.toNat ≤ maxAllowed - diff ∧
         diff + effFundE6.toNat ≤ maxAllowed ∧
         (dt.toNat ≤ SLOTS_PER_8H.toNat →
           effFundE6.toNat ≤ mulDivNat oldPrice.toNat (maxFundBps * 100 * dt.toNat)
             (POS_SCALE.toNat * SLOTS_PER_8H.toNat) ∧
           effFundE6.toNat ≤ (oldPrice.toNat * maxFundBps * dt.toNat) /
             (BPS_DEN.toNat * SLOTS_PER_8H.toNat)) ∧
         (baseIntE6 = 0 →
           natAbsDiff (if curPrem == 0 then PREM_ZERO else curPrem).toNat PREM_ZERO.toNat ≤ deadbandE6 →
           effFundE6 = 0)) ∧
        -- (6) S9 zero-funding enforcement when `fundingCfg = 0` (blocks external funding injection!)
        (fundingCfg = 0 →
          extFundE6 = 0 ∧
          effFundSign = 0 ∧
          effFundE6 = 0 ∧
          diff ≤ maxAllowed ∧
          kL'.toNat + pLossL = kL.toNat + pGainL ∧
          kS'.toNat + pLossS = kS.toNat + pGainS)) := by
  unfold Program.handleUpdateOracle at h
  rw [do_bind_pure_ok_iff (PureM.parseStrict2 input PErr.aliasedAccounts)] at h
  rcases h with ⟨⟨mkt, oracleAuth, ix, progId⟩, h0, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireSigner _)] at k; rcases k with ⟨_, h2, k⟩
  have hSig := ((prog_requireSigner_ok_iff ..).mp h2).1
  rw [do_bind_pure_ok_iff (pureM_prog_requireWritable _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_checkOwnedMagic _ _ _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (pureM_prog_requireKeyEq _ _ _)] at k; rcases k with ⟨_, h7, k⟩
  have hAuthEq := ((prog_requireKeyEq_ok_iff ..).mp h7).1
  rw [do_bind_ok_iff] at k; rcases k with ⟨curSl, a1, ha1, k⟩
  have ⟨hSlotEq, _, hSpA1, hClkFrame, _⟩ :=
    do_getSlot_ok (by omega) hSpHi ((prog_getClockSlot_ok_iff_leanSVM curSl s a1).mp ha1)
  subst hSlotEq
  have hSpA1Nat : a1.stackSp.toNat = s.stackSp.toNat - 40 := by
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [hSpA1]; exact u64_sub_toNat_noWrap (by omega)
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨lastSlot, ha2, k⟩; have hLsEq := (do_readU64_ok ha2).1
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨newPrice, ha4, k⟩; have hNpEq := (do_readU64_ok ha4).1
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨_, _, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundE6, ha6, k⟩; have hFe6Eq := (do_readU64_ok ha6).1
  rw [do_require_bind_ok] at k; rcases k with ⟨_, k⟩
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oldPrice, ha8, k⟩; have hOpEq := (do_readU64_ok ha8).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiL, ha9, k⟩; have hOiLEq := (do_readU64_ok ha9).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨oiS, ha10, k⟩; have hOiSEq := (do_readU64_ok ha10).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rL, ha11, k⟩; have hRLEq := (do_readU64_ok ha11).1
  rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rS, ha12, k⟩; have hRSEq := (do_readU64_ok ha12).1
  let mData := AccountView.dataPtr mkt
  let diffU := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
  have hDiffEq : diffU.toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
    dsimp only [diffU]; unfold natAbsDiff MathSpecs.natAbsDiff
    by_cases hge : newPrice ≥ oldPrice
    · have hgeN : newPrice.toNat ≥ oldPrice.toNat := UInt64.le_iff_toNat_le.mp hge
      simp only [hge, hgeN, ↓reduceIte]; exact u64_sub_toNat_noWrap hgeN
    · have hltN : ¬ newPrice.toNat ≥ oldPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc)
      simp only [hge, hltN, ↓reduceIte]; exact u64_sub_toNat_noWrap (by omega)
  by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
  · refine ⟨mkt, oracleAuth, ix, progId, newPrice, 0, 0, h0, hSig, hAuthEq,
      fun hmHi hmNW _ _ hNonEmp => ?_⟩
    have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
    have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
    have hReadOutside : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
        a1.readU64 (mData + off) = s.readU64 (mData + off) := fun off hfit => by
      have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
      exact readU64_eq_of_mem_eq_outside (by omega) hClkFrame (fun x hx => by unfold inSpan at hx; omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hEmp
    rcases hEmp with ⟨⟨⟨hE1, hE2⟩, hE3⟩, hE4⟩
    have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hOiLEq, hE1]; rfl
    have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hOiSEq, hE2]; rfl
    have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hRLEq, hE3]; rfl
    have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by
      rw [← hReadOutside _ (by decide), ← hRSEq, hE4]; rfl
    dsimp only [mData] at h0L h0S h0RL h0RS
    rcases hNonEmp with h | h | h | h <;> omega
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨rawMaxMove, ht1, k⟩
    have hMmEq := (do_readU64_ok ht1).1
    let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    rw [do_bind_ok_iff] at k; rcases k with ⟨maxAllowedU, aM, haM, k⟩
    have hRoomA1 : StackRoom a1 64 := ⟨by omega, by omega⟩
    have ⟨_, hMaEq, _, _, hStM, hMemM, _, _⟩ :=
      mulDiv64_full_spec oldPrice effMaxMove BPS_DEN maxAllowedU a1 aM (hRoomA1.mono (by omega)) haM
    have hRoomAM : StackRoom aM 56 := hStM.room_after (need := 56) hRoomA1
    have hFrameAM : memEqOutside aM.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
      memEqOutside_trans hMemM hClkFrame
    rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨fundingCfg, ht2, k⟩
    have hFcEq := (do_readU64_ok ht2).1
    -- Split `fundingCfg != 0` vs `fundingCfg == 0` BEFORE introducing witnesses `(efs, efe)`
    let tailFinal (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot s.slot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe
    let tailFund (efs : UInt8) (efe adlL adlS : UInt64) : SolanaM Unit := do
      if efe > 0 then
        if efs == 0 then do
          let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
        else do
          let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
          Program.subU64At mData MktOff.kShort dkS
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
      tailFinal efs efe
    let tailAdl (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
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
      tailFund efs efe adlL adlS
    let tailEmpty (efs : UInt8) (efe : UInt64) : SolanaM Unit := do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then do
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      tailAdl efs efe
    -- Shared exact tail specification for `tailEmpty` (works for both branches!)
    have hTailExact : ∀ (sA : SvmState) (efs : UInt8) (efe : UInt64),
        STACK_MEM_HI.toNat ≤ mData.toNat →
        mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        StackRoom sA 40 →
        tailEmpty efs efe sA = .ok () s' →
        let adlL := sA.readU64 (mData + MktOff.adlLong)
        let adlS := sA.readU64 (mData + MktOff.adlShort)
        let kL   := sA.readU64 (mData + MktOff.kLong)
        let kS   := sA.readU64 (mData + MktOff.kShort)
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
        let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
        let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
        let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
        let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        s'.readU64 (mData + MktOff.premiumEwma) = sA.readU64 (mData + MktOff.premiumEwma) ∧
        (s'.readU64 (mData + MktOff.kLong)).toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL ∧
        (s'.readU64 (mData + MktOff.kShort)).toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS := by
      intro sA efs efe hmHi hmNW hSpA hT
      have hReadStack : ∀ {st1 st2 : SvmState},
          memEqOutside st2.mem st1.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
          ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          st2.readU64 (mData + off) = st1.readU64 (mData + off) := fun hFr off hfit => by
        have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
        exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)
      have hFit : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          mData.toNat + off.toNat + 8 ≤ 2 ^ 64 := fun off hfit => by omega
      have hLoseStep : ∀ (oi r d : UInt64) (st : SvmState) (dk : UInt64) (st' : SvmState),
          StackRoom st 8 →
          (if r == 0 then pure d else Math.mulDiv64Ceil oi d r) st = .ok dk st' →
          dk.toNat = oracleLoseDelta oi.toNat r.toNat d.toNat ∧
          StackStep st st' 8 ∧
          memEqOutside st'.mem st.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
        intro oi r d st dk st' hSpSt hL
        by_cases hr0 : (r == 0) = true
        · simp only [hr0, ↓reduceIte] at hL
          rcases (do_pure_ok_iff ..).mp hL with ⟨rfl, hs⟩; subst st'
          have hrN0 : r.toNat = 0 := by rw [beq_iff_eq.mp hr0]; rfl
          exact ⟨by unfold oracleLoseDelta; simp [hrN0], StackStep.refl st 8, memEqOutside_refl st.mem _⟩
        · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hL
          have hrNe0 : r.toNat ≠ 0 := fun h0 => hr0 (beq_iff_eq.mpr (UInt64.toNat_inj.mp h0))
          have ⟨_, hEq, _, _, _, hStL, hFrL, _, _⟩ := mulDiv64Ceil_full_spec oi d r dk st st' hSpSt hL
          refine ⟨?_, hStL, hFrL⟩
          unfold oracleLoseDelta ceilDiv
          simp only [hrNe0, ↓reduceIte]
          exact hEq
      have hFinal : ∀ (sF : SvmState),
          tailFinal efs efe sF = .ok () s' →
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          s'.readU64 (mData + MktOff.premiumEwma) = sF.readU64 (mData + MktOff.premiumEwma) ∧
          s'.readU64 (mData + MktOff.kLong) = sF.readU64 (mData + MktOff.kLong) ∧
          s'.readU64 (mData + MktOff.kShort) = sF.readU64 (mData + MktOff.kShort) := by
        intro sF hFin
        dsimp only [tailFinal] at hFin
        simp only [do_bind_ok_iff, storeU64_ok_iff, loadU64_ok_iff] at hFin
        rcases hFin with ⟨_, sG, hsG, _, sH, hsH, _, sI, ⟨_, hsI⟩, hLog⟩
        subst sI
        have hLogMem : s'.mem = sH.mem := by
          unfold log64 sysLog64 at hLog; injection hLog with _ hs'; rw [← hs']
        have hReadLog : ∀ p, s'.readU64 p = sH.readU64 p := fun p => by
          unfold SvmState.readU64 SvmState.readU32; rw [hLogMem]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hReadLog, hsH,
              readU64_writeU64_field_disj sG mData MktOff.markPrice MktOff.lastOracleSlot s.slot
                (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
              hsG, SvmState.readU64_writeU64_same]
        · rw [hReadLog, hsH, SvmState.readU64_writeU64_same]
        · rw [hReadLog, hsH,
              readU64_writeU64_field_disj sG mData MktOff.premiumEwma MktOff.lastOracleSlot s.slot
                (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
              hsG, readU64_writeU64_field_disj sF mData MktOff.premiumEwma MktOff.markPrice newPrice
                (by decide) (hFit _ (by decide)) (hFit _ (by decide))]
        · rw [hReadLog, hsH,
              readU64_writeU64_field_disj sG mData MktOff.kLong MktOff.lastOracleSlot s.slot
                (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
              hsG, readU64_writeU64_field_disj sF mData MktOff.kLong MktOff.markPrice newPrice
                (by decide) (hFit _ (by decide)) (hFit _ (by decide))]
        · rw [hReadLog, hsH,
              readU64_writeU64_field_disj sG mData MktOff.kShort MktOff.lastOracleSlot s.slot
                (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
              hsG, readU64_writeU64_field_disj sF mData MktOff.kShort MktOff.markPrice newPrice
                (by decide) (hFit _ (by decide)) (hFit _ (by decide))]
      have hFund : ∀ (sE : SvmState) (adlL adlS : UInt64),
          StackRoom sE 16 →
          tailFund efs efe adlL adlS sE = .ok () s' →
          let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
          let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
          let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
          let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          s'.readU64 (mData + MktOff.premiumEwma) = sE.readU64 (mData + MktOff.premiumEwma) ∧
          (s'.readU64 (mData + MktOff.kLong)).toNat + fLossL = (sE.readU64 (mData + MktOff.kLong)).toNat + fGainL ∧
          (s'.readU64 (mData + MktOff.kShort)).toNat + fLossS = (sE.readU64 (mData + MktOff.kShort)).toNat + fGainS := by
        intro sE adlL adlS hSpE hF
        dsimp only [tailFund] at hF
        by_cases he : efe > 0
        · have hePos : 0 < efe.toNat := UInt64.lt_iff_toNat_lt.mp he
          simp only [he, ↓reduceIte] at hF
          by_cases hfs : (efs == 0) = true
          · have hfs0 : efs = 0 := beq_iff_eq.mp hfs
            simp only [hfs, ↓reduceIte] at hF
            rcases do_if_val_ok hF with ⟨dkL, s1, h1, hF⟩
            have ⟨hDkL, hSt1, hFr1⟩ := hLoseStep oiL rL efe sE dkL s1 (hSpE.mono (by omega)) h1
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, s2, h2, hF⟩
            rcases (prog_subU64At_ok_iff mData MktOff.kLong dkL s1 s2).mp h2 with ⟨hSubLe, hs2⟩
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨dkS, s3, h3, hF⟩
            have hSp2 : StackRoom s2 8 := by
              have hSp1 := hSt1.room_after (need := 8) hSpE
              rw [hs2]; exact ⟨hSp1.1, hSp1.2⟩
            have ⟨_, hDkS, _, _, _, hFr3, _, _⟩ := mulDiv64_full_spec adlS efe ADL_ONE dkS s2 s3 hSp2 h3
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, s4, h4, hF⟩
            rcases (prog_addU64At_ok_iff mData MktOff.kShort dkS s3 s4).mp h4 with ⟨hAddLt, hs4⟩
            obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFinal s4 hF
            have hPrEq : s4.readU64 (mData + MktOff.premiumEwma) = sE.readU64 (mData + MktOff.premiumEwma) := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.premiumEwma MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.premiumEwma MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hKLEq : s4.readU64 (mData + MktOff.kLong) = sE.readU64 (mData + MktOff.kLong) - dkL := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.kLong MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, SvmState.readU64_writeU64_same, hReadStack hFr1 _ (by decide)]
            have hKSEq : s4.readU64 (mData + MktOff.kShort) = sE.readU64 (mData + MktOff.kShort) + dkS := by
              rw [hs4, SvmState.readU64_writeU64_same, hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hSubLeE : dkL.toNat ≤ (sE.readU64 (mData + MktOff.kLong)).toNat := by
              rwa [hReadStack hFr1 _ (by decide)] at hSubLe
            have hAddLtE : (sE.readU64 (mData + MktOff.kShort)).toNat + dkS.toNat < 2 ^ 64 := by
              rwa [hReadStack hFr3 _ (by decide), hs2,
                   readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                     (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                   hReadStack hFr1 _ (by decide)] at hAddLt
            dsimp only
            have hA : (0 < efe.toNat ∧ efs ≠ 0) = False := eq_false fun hc => hc.2 hfs0
            have hB : (0 < efe.toNat ∧ efs = 0) = True := eq_true ⟨hePos, hfs0⟩
            simp only [hA, hB, ↓reduceIte, Nat.add_zero]
            refine ⟨hMp', hLs', hPr'.trans hPrEq, ?_, ?_⟩
            · rw [hKL', hKLEq, u64_sub_toNat_noWrap hSubLeE, ← hDkL]; omega
            · rw [hKS', hKSEq, u64_add_toNat_noWrap hAddLtE, hDkS]; rfl
          · have hfsNe : efs ≠ 0 := fun h0 => hfs (beq_iff_eq.mpr h0)
            simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hF
            rcases do_if_val_ok hF with ⟨dkS, s1, h1, hF⟩
            have ⟨hDkS, hSt1, hFr1⟩ := hLoseStep oiS rS efe sE dkS s1 (hSpE.mono (by omega)) h1
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, s2, h2, hF⟩
            rcases (prog_subU64At_ok_iff mData MktOff.kShort dkS s1 s2).mp h2 with ⟨hSubLe, hs2⟩
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨dkL, s3, h3, hF⟩
            have hSp2 : StackRoom s2 8 := by
              have hSp1 := hSt1.room_after (need := 8) hSpE
              rw [hs2]; exact ⟨hSp1.1, hSp1.2⟩
            have ⟨_, hDkL, _, _, _, hFr3, _, _⟩ := mulDiv64_full_spec adlL efe ADL_ONE dkL s2 s3 hSp2 h3
            rw [do_bind_ok_iff] at hF; rcases hF with ⟨_, s4, h4, hF⟩
            rcases (prog_addU64At_ok_iff mData MktOff.kLong dkL s3 s4).mp h4 with ⟨hAddLt, hs4⟩
            obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFinal s4 hF
            have hPrEq : s4.readU64 (mData + MktOff.premiumEwma) = sE.readU64 (mData + MktOff.premiumEwma) := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.premiumEwma MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.premiumEwma MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hKSEq : s4.readU64 (mData + MktOff.kShort) = sE.readU64 (mData + MktOff.kShort) - dkS := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.kShort MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, SvmState.readU64_writeU64_same, hReadStack hFr1 _ (by decide)]
            have hKLEq : s4.readU64 (mData + MktOff.kLong) = sE.readU64 (mData + MktOff.kLong) + dkL := by
              rw [hs4, SvmState.readU64_writeU64_same, hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.kLong MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hSubLeE : dkS.toNat ≤ (sE.readU64 (mData + MktOff.kShort)).toNat := by
              rwa [hReadStack hFr1 _ (by decide)] at hSubLe
            have hAddLtE : (sE.readU64 (mData + MktOff.kLong)).toNat + dkL.toNat < 2 ^ 64 := by
              rwa [hReadStack hFr3 _ (by decide), hs2,
                   readU64_writeU64_field_disj s1 mData MktOff.kLong MktOff.kShort _
                     (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                   hReadStack hFr1 _ (by decide)] at hAddLt
            dsimp only
            have hA : (0 < efe.toNat ∧ efs ≠ 0) = True := eq_true ⟨hePos, hfsNe⟩
            have hB : (0 < efe.toNat ∧ efs = 0) = False := eq_false fun hc => hfsNe hc.2
            simp only [hA, hB, ↓reduceIte, Nat.add_zero]
            refine ⟨hMp', hLs', hPr'.trans hPrEq, ?_, ?_⟩
            · rw [hKL', hKLEq, u64_add_toNat_noWrap hAddLtE, hDkL]; rfl
            · rw [hKS', hKSEq, u64_sub_toNat_noWrap hSubLeE, ← hDkS]; omega
        · have he0 : ¬ (0 < efe.toNat) := fun hlt => he (UInt64.lt_iff_toNat_lt.mpr hlt)
          simp only [he, ↓reduceIte] at hF
          obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFinal sE hF
          dsimp only
          simp only [he0, false_and, ↓reduceIte, Nat.add_zero]
          exact ⟨hMp', hLs', hPr', by rw [hKL'], by rw [hKS']⟩
      have hAdl : ∀ (sB : SvmState),
          StackRoom sB 32 →
          tailAdl efs efe sB = .ok () s' →
          let adlL := sB.readU64 (mData + MktOff.adlLong)
          let adlS := sB.readU64 (mData + MktOff.adlShort)
          let diff := natAbsDiff newPrice.toNat oldPrice.toNat
          let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
          let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
          let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
          let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
          let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
          let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
          let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
          let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
          s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
          s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
          s'.readU64 (mData + MktOff.premiumEwma) = sB.readU64 (mData + MktOff.premiumEwma) ∧
          (s'.readU64 (mData + MktOff.kLong)).toNat + pLossL + fLossL =
            (sB.readU64 (mData + MktOff.kLong)).toNat + pGainL + fGainL ∧
          (s'.readU64 (mData + MktOff.kShort)).toNat + pLossS + fLossS =
            (sB.readU64 (mData + MktOff.kShort)).toNat + pGainS + fGainS := by
        intro sB hSpB hB
        dsimp only [tailAdl] at hB
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hB; rcases hB with ⟨adlL, hAL, hB⟩
        have hALEq := (do_readU64_ok hAL).1; subst hALEq
        rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at hB; rcases hB with ⟨adlS, hAS, hB⟩
        have hASEq := (do_readU64_ok hAS).1; subst hASEq
        by_cases hUp : newPrice > oldPrice
        · have hUpN : oldPrice.toNat < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp hUp
          have hNotDnN : ¬ newPrice.toNat < oldPrice.toNat := by omega
          simp only [hUp, ↓reduceIte] at hB
          rw [do_bind_ok_iff] at hB; rcases hB with ⟨dkL, s1, h1, hB⟩
          have ⟨_, hDkL, _, _, hSt1, hFr1, _, _⟩ :=
            mulDiv64_full_spec (sB.readU64 (mData + MktOff.adlLong)) diffU ADL_ONE dkL sB s1
              (hSpB.mono (by omega)) h1
          rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, s2, h2, hB⟩
          rcases (prog_addU64At_ok_iff mData MktOff.kLong dkL s1 s2).mp h2 with ⟨hAddLt, hs2⟩
          rcases do_if_val_ok hB with ⟨dkS, s3, h3, hB⟩
          have hSp2 : StackRoom s2 24 := by
            have hSp1 := hSt1.room_after (need := 24) hSpB
            rw [hs2]; exact ⟨hSp1.1, hSp1.2⟩
          have ⟨hDkS, hSt3, hFr3⟩ := hLoseStep oiS rS diffU s2 dkS s3 (hSp2.mono (by omega)) h3
          rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, s4, h4, hB⟩
          rcases (prog_subU64At_ok_iff mData MktOff.kShort dkS s3 s4).mp h4 with ⟨hSubLe, hs4⟩
          have hSp4 : StackRoom s4 16 := by
            have hSp3 := hSt3.room_after (need := 16) hSp2
            rw [hs4]; exact ⟨hSp3.1, hSp3.2⟩
          obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFund s4 _ _ hSp4 hB
          have hPrEq : s4.readU64 (mData + MktOff.premiumEwma) = sB.readU64 (mData + MktOff.premiumEwma) := by
            rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.premiumEwma MktOff.kShort _
                  (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                hReadStack hFr3 _ (by decide),
                hs2, readU64_writeU64_field_disj s1 mData MktOff.premiumEwma MktOff.kLong _
                  (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                hReadStack hFr1 _ (by decide)]
          have hKLEq : s4.readU64 (mData + MktOff.kLong) = sB.readU64 (mData + MktOff.kLong) + dkL := by
            rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.kLong MktOff.kShort _
                  (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                hReadStack hFr3 _ (by decide),
                hs2, SvmState.readU64_writeU64_same, hReadStack hFr1 _ (by decide)]
          have hKSEq : s4.readU64 (mData + MktOff.kShort) = sB.readU64 (mData + MktOff.kShort) - dkS := by
            rw [hs4, SvmState.readU64_writeU64_same, hReadStack hFr3 _ (by decide),
                hs2, readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                  (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                hReadStack hFr1 _ (by decide)]
          have hAddLtB : (sB.readU64 (mData + MktOff.kLong)).toNat + dkL.toNat < 2 ^ 64 := by
            rwa [hReadStack hFr1 _ (by decide)] at hAddLt
          have hSubLeB : dkS.toNat ≤ (sB.readU64 (mData + MktOff.kShort)).toNat := by
            rwa [hReadStack hFr3 _ (by decide), hs2,
                 readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                   (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                 hReadStack hFr1 _ (by decide)] at hSubLe
          dsimp only at hKL' hKS' ⊢
          simp only [hUpN, hNotDnN, ↓reduceIte, Nat.add_zero]
          refine ⟨hMp', hLs', hPr'.trans hPrEq, ?_, ?_⟩
          · rw [hKLEq, u64_add_toNat_noWrap hAddLtB, hDkL, hDiffEq] at hKL'
            exact hKL'
          · rw [hKSEq, u64_sub_toNat_noWrap hSubLeB] at hKS'
            rw [hDiffEq] at hDkS
            omega
        · have hNotUpN : ¬ oldPrice.toNat < newPrice.toNat := fun hlt => hUp (UInt64.lt_iff_toNat_lt.mpr hlt)
          simp only [hUp, ↓reduceIte] at hB
          by_cases hDn : oldPrice > newPrice
          · have hDnN : newPrice.toNat < oldPrice.toNat := UInt64.lt_iff_toNat_lt.mp hDn
            simp only [hDn, ↓reduceIte] at hB
            rcases do_if_val_ok hB with ⟨dkL, s1, h1, hB⟩
            have ⟨hDkL, hSt1, hFr1⟩ := hLoseStep oiL rL diffU sB dkL s1 (hSpB.mono (by omega)) h1
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, s2, h2, hB⟩
            rcases (prog_subU64At_ok_iff mData MktOff.kLong dkL s1 s2).mp h2 with ⟨hSubLe, hs2⟩
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨dkS, s3, h3, hB⟩
            have hSp2 : StackRoom s2 24 := by
              have hSp1 := hSt1.room_after (need := 24) hSpB
              rw [hs2]; exact ⟨hSp1.1, hSp1.2⟩
            have ⟨_, hDkS, _, _, hSt3, hFr3, _, _⟩ :=
              mulDiv64_full_spec (sB.readU64 (mData + MktOff.adlShort)) diffU ADL_ONE dkS s2 s3
                (hSp2.mono (by omega)) h3
            rw [do_bind_ok_iff] at hB; rcases hB with ⟨_, s4, h4, hB⟩
            rcases (prog_addU64At_ok_iff mData MktOff.kShort dkS s3 s4).mp h4 with ⟨hAddLt, hs4⟩
            have hSp4 : StackRoom s4 16 := by
              have hSp3 := hSt3.room_after (need := 16) hSp2
              rw [hs4]; exact ⟨hSp3.1, hSp3.2⟩
            obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFund s4 _ _ hSp4 hB
            have hPrEq : s4.readU64 (mData + MktOff.premiumEwma) = sB.readU64 (mData + MktOff.premiumEwma) := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.premiumEwma MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.premiumEwma MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hKLEq : s4.readU64 (mData + MktOff.kLong) = sB.readU64 (mData + MktOff.kLong) - dkL := by
              rw [hs4, readU64_writeU64_field_disj s3 mData MktOff.kLong MktOff.kShort _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr3 _ (by decide),
                  hs2, SvmState.readU64_writeU64_same, hReadStack hFr1 _ (by decide)]
            have hKSEq : s4.readU64 (mData + MktOff.kShort) = sB.readU64 (mData + MktOff.kShort) + dkS := by
              rw [hs4, SvmState.readU64_writeU64_same, hReadStack hFr3 _ (by decide),
                  hs2, readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                    (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                  hReadStack hFr1 _ (by decide)]
            have hSubLeB : dkL.toNat ≤ (sB.readU64 (mData + MktOff.kLong)).toNat := by
              rwa [hReadStack hFr1 _ (by decide)] at hSubLe
            have hAddLtB : (sB.readU64 (mData + MktOff.kShort)).toNat + dkS.toNat < 2 ^ 64 := by
              rwa [hReadStack hFr3 _ (by decide), hs2,
                   readU64_writeU64_field_disj s1 mData MktOff.kShort MktOff.kLong _
                     (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
                   hReadStack hFr1 _ (by decide)] at hAddLt
            dsimp only at hKL' hKS' ⊢
            simp only [hNotUpN, hDnN, ↓reduceIte, Nat.add_zero]
            refine ⟨hMp', hLs', hPr'.trans hPrEq, ?_, ?_⟩
            · rw [hKLEq, u64_sub_toNat_noWrap hSubLeB] at hKL'
              rw [hDiffEq] at hDkL
              omega
            · rw [hKSEq, u64_add_toNat_noWrap hAddLtB, hDkS, hDiffEq] at hKS'
              exact hKS'
          · have hNotDnN : ¬ newPrice.toNat < oldPrice.toNat := fun hlt => hDn (UInt64.lt_iff_toNat_lt.mpr hlt)
            simp only [hDn, ↓reduceIte] at hB
            obtain ⟨hMp', hLs', hPr', hKL', hKS'⟩ := hFund sB _ _ (hSpB.mono (by omega)) hB
            dsimp only at hKL' hKS' ⊢
            simp only [hNotUpN, hNotDnN, ↓reduceIte, Nat.add_zero]
            exact ⟨hMp', hLs', hPr', hKL', hKS'⟩
      dsimp only [tailEmpty] at hT
      by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
      · simp only [hMo, ↓reduceIte] at hT
        rw [do_bind_ok_iff] at hT; rcases hT with ⟨curNot, s1, h1, hT⟩
        have ⟨_, _, _, _, _, hSt1, hFr1, _, _⟩ :=
          mulDiv64Ceil_full_spec _ newPrice POS_SCALE curNot sA s1 (hSpA.mono (by omega)) h1
        rw [do_require_bind_ok] at hT; rcases hT with ⟨_, hT⟩
        have hRes := hAdl s1 (hSt1.room_after (need := 32) hSpA) hT
        dsimp only at hRes ⊢
        rw [hReadStack hFr1 _ (by decide), hReadStack hFr1 _ (by decide),
            hReadStack hFr1 _ (by decide), hReadStack hFr1 _ (by decide),
            hReadStack hFr1 _ (by decide)] at hRes
        exact hRes
      · simp only [hMo, ↓reduceIte] at hT
        exact hAdl sA (hSpA.mono (by omega)) hT
    -- Shared ramp-store wrapper
    have hRampExact : ∀ (sR : SvmState) (efs : UInt8) (efe : UInt64),
        STACK_MEM_HI.toNat ≤ mData.toNat →
        mData.toNat + MktOff.size.toNat < 2 ^ 64 →
        StackRoom sR 40 →
        (do if maxAllowedU > 0 && diffU >= maxAllowedU >>> 1 then
              storeU64 mData MktOff.lastRampSlot s.slot
            tailEmpty efs efe) sR = .ok () s' →
        let adlL := sR.readU64 (mData + MktOff.adlLong)
        let adlS := sR.readU64 (mData + MktOff.adlShort)
        let kL   := sR.readU64 (mData + MktOff.kLong)
        let kS   := sR.readU64 (mData + MktOff.kShort)
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
        let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
        let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
        let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
        let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        s'.readU64 (mData + MktOff.premiumEwma) = sR.readU64 (mData + MktOff.premiumEwma) ∧
        (s'.readU64 (mData + MktOff.kLong)).toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL ∧
        (s'.readU64 (mData + MktOff.kShort)).toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS := by
      intro sR efs efe hmHi hmNW hSpR hR
      have hFit : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          mData.toNat + off.toNat + 8 ≤ 2 ^ 64 := fun off hfit => by omega
      split at hR
      · rw [do_bind_ok_iff] at hR; rcases hR with ⟨_, sR1, hSt, hR⟩
        rw [storeU64_ok_iff] at hSt; subst hSt
        have hSpR1 : StackRoom (sR.writeU64 (mData + MktOff.lastRampSlot) s.slot) 40 := ⟨hSpR.1, hSpR.2⟩
        have hRes := hTailExact _ efs efe hmHi hmNW hSpR1 hR
        dsimp only at hRes ⊢
        rw [readU64_writeU64_field_disj sR mData MktOff.adlLong MktOff.lastRampSlot _
              (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
            readU64_writeU64_field_disj sR mData MktOff.adlShort MktOff.lastRampSlot _
              (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
            readU64_writeU64_field_disj sR mData MktOff.kLong MktOff.lastRampSlot _
              (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
            readU64_writeU64_field_disj sR mData MktOff.kShort MktOff.lastRampSlot _
              (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
            readU64_writeU64_field_disj sR mData MktOff.premiumEwma MktOff.lastRampSlot _
              (by decide) (hFit _ (by decide)) (hFit _ (by decide))] at hRes
        exact hRes
      · exact hTailExact sR efs efe hmHi hmNW hSpR hR
    -- Helper to derive the directional corollaries from the exact Nat equations
    have hDirOfEq : ∀ (kL kS kL' kS' adlL adlS : UInt64) (efs : UInt8) (efe : UInt64),
        let diff := natAbsDiff newPrice.toNat oldPrice.toNat
        let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
        let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
        let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
        let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
        let fGainL := if 0 < efe.toNat ∧ efs ≠ 0 then oracleWinDelta adlL.toNat efe.toNat else 0
        let fLossL := if 0 < efe.toNat ∧ efs = 0 then oracleLoseDelta oiL.toNat rL.toNat efe.toNat else 0
        let fGainS := if 0 < efe.toNat ∧ efs = 0 then oracleWinDelta adlS.toNat efe.toNat else 0
        let fLossS := if 0 < efe.toNat ∧ efs ≠ 0 then oracleLoseDelta oiS.toNat rS.toNat efe.toNat else 0
        kL'.toNat + pLossL + fLossL = kL.toNat + pGainL + fGainL →
        kS'.toNat + pLossS + fLossS = kS.toNat + pGainS + fGainS →
        ((kL'.toNat : Int) - (kL.toNat : Int) = (pGainL : Int) - (pLossL : Int) + (fGainL : Int) - (fLossL : Int)) ∧
        ((kS'.toNat : Int) - (kS.toNat : Int) = (pGainS : Int) - (pLossS : Int) + (fGainS : Int) - (fLossS : Int)) ∧
        (efe = 0 → oldPrice.toNat ≤ newPrice.toNat →
          kL.toNat ≤ kL'.toNat ∧
          kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
          kS'.toNat ≤ kS.toNat ∧
          kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat) ∧
        (efe = 0 → newPrice.toNat ≤ oldPrice.toNat →
          kL'.toNat ≤ kL.toNat ∧
          kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
          kS.toNat ≤ kS'.toNat ∧
          kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat)) ∧
        (0 < efe.toNat → newPrice = oldPrice →
          (efs = 0 →
            kL'.toNat ≤ kL.toNat ∧
            kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat efe.toNat = kL.toNat ∧
            kS.toNat ≤ kS'.toNat ∧
            kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat efe.toNat) ∧
          (efs ≠ 0 →
            kS'.toNat ≤ kS.toNat ∧
            kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat efe.toNat = kS.toNat ∧
            kL.toNat ≤ kL'.toNat ∧
            kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat efe.toNat)) := by
      intro kL kS kL' kS' adlL adlS efs efe
      dsimp only
      intro hEqL hEqS
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · intro he0 hUp
        have heN0 : ¬ (0 < efe.toNat) := by rw [he0]; decide
        have hNotDn : ¬ newPrice.toNat < oldPrice.toNat := by omega
        simp only [heN0, false_and, hNotDn, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        have hDiffUp : natAbsDiff newPrice.toNat oldPrice.toNat = newPrice.toNat - oldPrice.toNat := by
          unfold natAbsDiff MathSpecs.natAbsDiff; simp [hUp]
        by_cases hSt : oldPrice.toNat < newPrice.toNat
        · simp only [hSt, ↓reduceIte, hDiffUp] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hEqP : newPrice.toNat - oldPrice.toNat = 0 := by omega
          simp only [hSt, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          rw [hEqP, oracleWinDelta_zero, oracleLoseDelta_zero]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · intro he0 hDn
        have heN0 : ¬ (0 < efe.toNat) := by rw [he0]; decide
        have hNotUp : ¬ oldPrice.toNat < newPrice.toNat := by omega
        simp only [heN0, false_and, hNotUp, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        have hDiffDn : natAbsDiff newPrice.toNat oldPrice.toNat = oldPrice.toNat - newPrice.toNat := by
          unfold natAbsDiff MathSpecs.natAbsDiff
          by_cases hge : newPrice.toNat ≥ oldPrice.toNat
          · simp only [hge, ↓reduceIte]; omega
          · simp only [hge, ↓reduceIte]
        by_cases hSt : newPrice.toNat < oldPrice.toNat
        · simp only [hSt, ↓reduceIte, hDiffDn] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hEqP : oldPrice.toNat - newPrice.toNat = 0 := by omega
          simp only [hSt, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          rw [hEqP, oracleWinDelta_zero, oracleLoseDelta_zero]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · intro hePos hEqP
        have hNu : ¬ oldPrice.toNat < newPrice.toNat := by rw [hEqP]; omega
        have hNd : ¬ newPrice.toNat < oldPrice.toNat := by rw [hEqP]; omega
        simp only [hNu, hNd, ↓reduceIte, Nat.add_zero] at hEqL hEqS
        refine ⟨fun hfs0 => ?_, fun hfsNe => ?_⟩
        · have hA : (0 < efe.toNat ∧ efs ≠ 0) = False := eq_false fun hc => hc.2 hfs0
          have hB : (0 < efe.toNat ∧ efs = 0) = True := eq_true ⟨hePos, hfs0⟩
          simp only [hA, hB, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          exact ⟨by omega, hEqL, by omega, hEqS⟩
        · have hA : (0 < efe.toNat ∧ efs ≠ 0) = True := eq_true ⟨hePos, hfsNe⟩
          have hB : (0 < efe.toNat ∧ efs = 0) = False := eq_false fun hc => hfsNe hc.2
          simp only [hA, hB, ↓reduceIte, Nat.add_zero] at hEqL hEqS
          exact ⟨by omega, hEqS, by omega, hEqL⟩
    -- Now branch on `fundingCfg != 0`
    by_cases hFc : (fundingCfg != 0) = true
    · simp only [hFc, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨hExtZ, k⟩
      rw [do_require_bind_ok] at k; rcases k with ⟨hDiffLeMaB, k⟩
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨tf, ht5, k⟩
      have hTfEq := (do_readU64_ok ht5).1
      rw [do_bind_ok_iff] at k; rcases k with ⟨_, s6, ht6, k⟩
      have ⟨hs6, hCfgSpec⟩ := checkFundingCfg_ok_spec fundingCfg tf rawMaxMove aM s6 ht6
      subst s6
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨maxStale, ht7, k⟩
      have hMsEq := (do_readU64_ok ht7).1
      rw [do_bind_pure_ok_iff (PureM.loadU64 _ _)] at k; rcases k with ⟨curPrem, ht8, k⟩
      have hCpEq := (do_readU64_ok ht8).1
      let remBudget := maxAllowedU - diffU
      let dtRaw := s.slot - lastSlot
      let dt := if dtRaw < maxStale then dtRaw else maxStale
      rw [do_bind_ok_iff] at k; rcases k with ⟨⟨fs, fe, nextPrem⟩, sF2, hComp, k⟩
      have ⟨hStF, hFrF, hFeLeRem, hFeCap, hFeDead⟩ :=
        computeBuiltInFunding_ok_spec fundingCfg curPrem oldPrice remBudget dt fs fe nextPrem aM sF2
          (hRoomAM.mono (by omega)) hComp
      rw [do_bind_ok_iff] at k; rcases k with ⟨_, sP, hStoreP, k⟩
      rw [storeU64_ok_iff] at hStoreP; subst hStoreP
      have hRoomSP : StackRoom (sF2.writeU64 (mData + MktOff.premiumEwma) nextPrem) 40 := by
        have hSpF2 := hStF.room_after (need := 40) hRoomAM
        exact ⟨hSpF2.1, hSpF2.2⟩
      have hFrameF2 : memEqOutside sF2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) :=
        memEqOutside_trans hFrF hFrameAM
      refine ⟨mkt, oracleAuth, ix, progId, newPrice, fs, fe, h0, hSig, hAuthEq,
        fun hmHi hmNW hixHi hixNW _ => ?_⟩
      have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
      have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
      have hReadOut : ∀ {st : SvmState},
          memEqOutside st.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
          ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          st.readU64 (mData + off) = s.readU64 (mData + off) := fun hFr off hfit => by
        have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
        exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)
      have hReadIx : ∀ off : UInt64, off.toNat + 8 ≤ 18 →
          a1.readU64 (ix.ptr + off) = s.readU64 (ix.ptr + off) := fun off hfit => by
        have ha := u64_add_toNat_noWrap (a := ix.ptr) (b := off) (by omega)
        exact readU64_eq_of_mem_eq_outside (by omega) hClkFrame (fun x hx => by unfold inSpan at hx; omega)
      have hFit : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          mData.toNat + off.toNat + 8 ≤ 2 ^ 64 := fun off hfit => by omega
      have hNpS  : newPrice   = s.readU64 (ix.ptr + 1)  := hNpEq.trans (hReadIx 1 (by decide))
      have hFe6S : fundE6     = s.readU64 (ix.ptr + 10) := hFe6Eq.trans (hReadIx 10 (by decide))
      have hLsS  : lastSlot   = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadOut hClkFrame _ (by decide))
      have hOpS  : oldPrice   = s.readU64 (mData + MktOff.markPrice)      := hOpEq.trans (hReadOut hClkFrame _ (by decide))
      have hOiLS : oiL        = s.readU64 (mData + MktOff.oiLong)         := hOiLEq.trans (hReadOut hClkFrame _ (by decide))
      have hOiSS : oiS        = s.readU64 (mData + MktOff.oiShort)        := hOiSEq.trans (hReadOut hClkFrame _ (by decide))
      have hRLS  : rL         = s.readU64 (mData + MktOff.rawBasisLong)   := hRLEq.trans (hReadOut hClkFrame _ (by decide))
      have hRSS  : rS         = s.readU64 (mData + MktOff.rawBasisShort)  := hRSEq.trans (hReadOut hClkFrame _ (by decide))
      have hMmS  : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps)     := hMmEq.trans (hReadOut hClkFrame _ (by decide))
      have hFcS  : fundingCfg = s.readU64 (mData + MktOff.fundingCfg)     := hFcEq.trans (hReadOut hFrameAM _ (by decide))
      have hTfS  : tf         = s.readU64 (mData + MktOff.tradeFeeBps)    := hTfEq.trans (hReadOut hFrameAM _ (by decide))
      have hMsS  : maxStale   = s.readU64 (mData + MktOff.maxStaleness)   := hMsEq.trans (hReadOut hFrameAM _ (by decide))
      have hCpS  : curPrem    = s.readU64 (mData + MktOff.premiumEwma)    := hCpEq.trans (hReadOut hFrameAM _ (by decide))
      have hTail := hRampExact _ fs fe hmHi hmNW hRoomSP k
      dsimp only at hTail
      rw [readU64_writeU64_field_disj sF2 mData MktOff.adlLong MktOff.premiumEwma _
            (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
          readU64_writeU64_field_disj sF2 mData MktOff.adlShort MktOff.premiumEwma _
            (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
          readU64_writeU64_field_disj sF2 mData MktOff.kLong MktOff.premiumEwma _
            (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
          readU64_writeU64_field_disj sF2 mData MktOff.kShort MktOff.premiumEwma _
            (by decide) (hFit _ (by decide)) (hFit _ (by decide)),
          SvmState.readU64_writeU64_same,
          hReadOut hFrameF2 MktOff.adlLong (by decide),
          hReadOut hFrameF2 MktOff.adlShort (by decide),
          hReadOut hFrameF2 MktOff.kLong (by decide),
          hReadOut hFrameF2 MktOff.kShort (by decide)] at hTail
      obtain ⟨hMp', hLs', hPrem', hEqL, hEqS⟩ := hTail
      have hDiffLeMa : diffU.toNat ≤ maxAllowedU.toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLeMaB)
      have hRemEq : remBudget.toNat = maxAllowedU.toNat - diffU.toNat :=
        u64_sub_toNat_noWrap hDiffLeMa
      have hMaNat : maxAllowedU.toNat = mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := hMaEq
      have hComb : natAbsDiff newPrice.toNat oldPrice.toNat + fe.toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        rw [← hDiffEq, ← hMaNat]; omega
      have hDir := hDirOfEq
        (s.readU64 (mData + MktOff.kLong)) (s.readU64 (mData + MktOff.kShort))
        (s'.readU64 (mData + MktOff.kLong)) (s'.readU64 (mData + MktOff.kShort))
        (s.readU64 (mData + MktOff.adlLong)) (s.readU64 (mData + MktOff.adlShort))
        fs fe hEqL hEqS
      dsimp only
      change _
      rw [← hOiLS, ← hOiSS, ← hRLS, ← hRSS, ← hOpS, ← hLsS, ← hMmS, ← hFcS, ← hFe6S]
      refine ⟨hNpS, hMp', hLs', hComb, hEqL, hEqS, hDir.1, hDir.2.1,
        hDir.2.2.1, hDir.2.2.2.1, hDir.2.2.2.2, fun hFcNe => ?_, fun hFc0 => ?_⟩
      · have hC := hCfgSpec hFcNe
        rw [← hTfS, ← hMsS, ← hCpS]
        refine ⟨beq_iff_eq.mp hExtZ, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1,
          hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
          hC.2.2.2.2.2.2.2.2.2,
          ⟨aM, sF2, maxAllowedU, nextPrem, hMaNat, hComp, hPrem'⟩,
          by rw [← hDiffEq, ← hMaNat]; omega,
          hComb,
          fun hDtLe => hFeCap hC.2.2.2.2.1 hDtLe,
          hFeDead⟩
      · rw [hFc0] at hFc; exact absurd hFc (by decide)
    · simp only [hFc, Bool.false_eq_true, ↓reduceIte] at k
      rw [do_require_bind_ok] at k; rcases k with ⟨hExtZ, k⟩
      rw [do_require_bind_ok] at k; rcases k with ⟨hDiffLeMaB, k⟩
      refine ⟨mkt, oracleAuth, ix, progId, newPrice, 0, 0, h0, hSig, hAuthEq,
        fun hmHi hmNW hixHi hixNW _ => ?_⟩
      have hmHi' : STACK_MEM_HI.toNat ≤ mData.toNat := hmHi
      have hmNW' : mData.toNat + MktOff.size.toNat < 2 ^ 64 := hmNW
      have hReadOut : ∀ {st : SvmState},
          memEqOutside st.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) →
          ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
          st.readU64 (mData + off) = s.readU64 (mData + off) := fun hFr off hfit => by
        have ha := u64_add_toNat_noWrap (a := mData) (b := off) (by omega)
        exact readU64_eq_of_mem_eq_outside (by omega) hFr (fun x hx => by unfold inSpan at hx; omega)
      have hReadIx : ∀ off : UInt64, off.toNat + 8 ≤ 18 →
          a1.readU64 (ix.ptr + off) = s.readU64 (ix.ptr + off) := fun off hfit => by
        have ha := u64_add_toNat_noWrap (a := ix.ptr) (b := off) (by omega)
        exact readU64_eq_of_mem_eq_outside (by omega) hClkFrame (fun x hx => by unfold inSpan at hx; omega)
      have hNpS  : newPrice   = s.readU64 (ix.ptr + 1)  := hNpEq.trans (hReadIx 1 (by decide))
      have hFe6S : fundE6     = s.readU64 (ix.ptr + 10) := hFe6Eq.trans (hReadIx 10 (by decide))
      have hLsS  : lastSlot   = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadOut hClkFrame _ (by decide))
      have hOpS  : oldPrice   = s.readU64 (mData + MktOff.markPrice)      := hOpEq.trans (hReadOut hClkFrame _ (by decide))
      have hOiLS : oiL        = s.readU64 (mData + MktOff.oiLong)         := hOiLEq.trans (hReadOut hClkFrame _ (by decide))
      have hOiSS : oiS        = s.readU64 (mData + MktOff.oiShort)        := hOiSEq.trans (hReadOut hClkFrame _ (by decide))
      have hRLS  : rL         = s.readU64 (mData + MktOff.rawBasisLong)   := hRLEq.trans (hReadOut hClkFrame _ (by decide))
      have hRSS  : rS         = s.readU64 (mData + MktOff.rawBasisShort)  := hRSEq.trans (hReadOut hClkFrame _ (by decide))
      have hMmS  : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps)     := hMmEq.trans (hReadOut hClkFrame _ (by decide))
      have hFcS  : fundingCfg = s.readU64 (mData + MktOff.fundingCfg)     := hFcEq.trans (hReadOut hFrameAM _ (by decide))
      have hTail := hRampExact aM 0 0 hmHi hmNW (hRoomAM.mono (by omega)) k
      dsimp only at hTail
      rw [hReadOut hFrameAM MktOff.adlLong (by decide),
          hReadOut hFrameAM MktOff.adlShort (by decide),
          hReadOut hFrameAM MktOff.kLong (by decide),
          hReadOut hFrameAM MktOff.kShort (by decide)] at hTail
      obtain ⟨hMp', hLs', _, hEqL, hEqS⟩ := hTail
      have hDiffLeMa : diffU.toNat ≤ maxAllowedU.toNat :=
        UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLeMaB)
      have hMaNat : maxAllowedU.toNat = mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := hMaEq
      have hDiffBound : natAbsDiff newPrice.toNat oldPrice.toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        rw [← hDiffEq, ← hMaNat]; exact hDiffLeMa
      have hComb : natAbsDiff newPrice.toNat oldPrice.toNat + (0 : UInt64).toNat ≤
          mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat := by
        simpa using hDiffBound
      have hDir := hDirOfEq
        (s.readU64 (mData + MktOff.kLong)) (s.readU64 (mData + MktOff.kShort))
        (s'.readU64 (mData + MktOff.kLong)) (s'.readU64 (mData + MktOff.kShort))
        (s.readU64 (mData + MktOff.adlLong)) (s.readU64 (mData + MktOff.adlShort))
        0 0 hEqL hEqS
      have hEqLPure : (s'.readU64 (mData + MktOff.kLong)).toNat +
          (if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
          (s.readU64 (mData + MktOff.kLong)).toNat +
          (if oldPrice.toNat < newPrice.toNat then oracleWinDelta (s.readU64 (mData + MktOff.adlLong)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) := by
        simpa using hEqL
      have hEqSPure : (s'.readU64 (mData + MktOff.kShort)).toNat +
          (if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) =
          (s.readU64 (mData + MktOff.kShort)).toNat +
          (if newPrice.toNat < oldPrice.toNat then oracleWinDelta (s.readU64 (mData + MktOff.adlShort)).toNat (natAbsDiff newPrice.toNat oldPrice.toNat) else 0) := by
        simpa using hEqS
      dsimp only
      rw [← hOiLS, ← hOiSS, ← hRLS, ← hRSS, ← hOpS, ← hLsS, ← hMmS, ← hFcS, ← hFe6S]
      exact ⟨hNpS, hMp', hLs', hComb, hEqL, hEqS, hDir.1, hDir.2.1,
        hDir.2.2.1, hDir.2.2.2.1, hDir.2.2.2.2,
        fun hFcNe => absurd (bne_iff_ne.mpr hFcNe) hFc,
        fun _ => ⟨beq_iff_eq.mp hExtZ, rfl, rfl, hDiffBound, hEqLPure, hEqSPure⟩⟩

/-- **Gap-1 Corollary (`op4_updateOracle_price_sign_pure`)**:
    Clean pure-sign corollary on compiled `Program.handleUpdateOracle`:
    On a non-empty market with built-in funding enabled (`fundingCfg ≠ 0`):
      - External funding injection is rejected (`s.readU64 (ix.ptr + 10) = 0`),
      - Inside the zero-base deadband (`baseIntE6 = 0 ∧ |curPrem - PREM_ZERO| ≤ deadbandE6`),
        built-in funding is strictly `effFundE6 = 0`,
      - Whenever `effFundE6 = 0`:
        - **Price up (`oldPrice ≤ newPrice`) favors longs**:
          `kL ≤ kL' ∧ kS' ≤ kS` (exact `kL' = kL + ⌊adlL * Δp / ADL_ONE⌋`,
          `kS' + oracleLoseDelta oiS rS Δp = kS`, and strict `kS' < kS` whenever `oldPrice < newPrice` and `rS = 0 ∨ 0 < oiS`),
        - **Price down (`newPrice ≤ oldPrice`) favors shorts**:
          `kS ≤ kS' ∧ kL' ≤ kL` (exact `kS' = kS + ⌊adlS * Δp / ADL_ONE⌋`,
          `kL' + oracleLoseDelta oiL rL Δp = kL`, and strict `kL' < kL` whenever `newPrice < oldPrice` and `rL = 0 ∨ 0 < oiL`)! -/
theorem op4_updateOracle_price_sign_pure {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (effFundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       let fundingCfg := s.readU64 (mData + MktOff.fundingCfg)
       fundingCfg ≠ 0 →
       let oldPrice := s.readU64 (mData + MktOff.markPrice)
       let newPrice := s'.readU64 (mData + MktOff.markPrice)
       let adlL     := s.readU64 (mData + MktOff.adlLong)
       let adlS     := s.readU64 (mData + MktOff.adlShort)
       let kL       := s.readU64 (mData + MktOff.kLong)
       let kS       := s.readU64 (mData + MktOff.kShort)
       let kL'      := s'.readU64 (mData + MktOff.kLong)
       let kS'      := s'.readU64 (mData + MktOff.kShort)
       let curPrem  := s.readU64 (mData + MktOff.premiumEwma)
       let baseIntE6  := (fundingCfg &&& 0xFFFF).toNat
       let deadbandE6 := ((fundingCfg >>> 16) &&& 0xFFFF).toNat
       s.readU64 (ix.ptr + 10) = 0 ∧
       (baseIntE6 = 0 →
         natAbsDiff (if curPrem == 0 then PREM_ZERO else curPrem).toNat PREM_ZERO.toNat ≤ deadbandE6 →
         effFundE6 = 0) ∧
       (effFundE6 = 0 →
         (oldPrice.toNat ≤ newPrice.toNat →
           kL.toNat ≤ kL'.toNat ∧ kS'.toNat ≤ kS.toNat ∧
           kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
           kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat ∧
           (oldPrice.toNat < newPrice.toNat → (rS.toNat = 0 ∨ 0 < oiS.toNat) → kS'.toNat < kS.toNat)) ∧
         (newPrice.toNat ≤ oldPrice.toNat →
           kS.toNat ≤ kS'.toNat ∧ kL'.toNat ≤ kL.toNat ∧
           kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat) ∧
           kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
           (newPrice.toNat < oldPrice.toNat → (rL.toNat = 0 ∨ 0 < oiL.toNat) → kL'.toNat < kL.toNat)))) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, _, efe, h0, _, _, hMain⟩ :=
    op4_updateOracle_exact_k_direction_and_funding hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, efe, h0,
    fun hmHi hmNW hixHi hixNW hNE hFcNe => ?_⟩
  have hM := hMain hmHi hmNW hixHi hixNW hNE
  dsimp only at hM ⊢
  obtain ⟨_, hMp', _, _, _, _, _, _, hUp, hDn, _, hFund, _⟩ := hM
  have hF := hFund hFcNe
  rw [hMp']
  refine ⟨hF.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, fun he0 => ⟨fun hGe => ?_, fun hLe => ?_⟩⟩
  · obtain ⟨hKLGe, hKLEq, hKSLe, hKSEq⟩ := hUp he0 hGe
    refine ⟨hKLGe, hKSLe, hKLEq, hKSEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
      (d := newPrice.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat)
      (by omega) hSide
    omega
  · obtain ⟨hKLLe, hKLEq, hKSGe, hKSEq⟩ := hDn he0 hLe
    refine ⟨hKSGe, hKLLe, hKSEq, hKLEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
      (d := (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat - newPrice.toNat)
      (by omega) hSide
    omega

/-- **S9 Corollary (`op4_updateOracle_fundingCfg0_zero_funding`)**:
    Directly on compiled v2 `Program.handleUpdateOracle` (`Op 4`) on any non-empty market
    with `fundingCfg = 0`:
      1. External funding injection is unconditionally rejected (`s.readU64 (ix.ptr + 10) = 0`),
      2. Effective funding is strictly zero (`effFundSign = 0 ∧ effFundE6 = 0`),
      3. Price movement is strictly clamped (`diff ≤ maxAllowed = ⌊oldPrice * effMaxMove / BPS_DEN⌋`),
      4. `kLong'` and `kShort'` move STRICTLY by the pure clamped price delta with ZERO funding injection:
         - Exact Nat equations: `kL' + pLossL = kL + pGainL` and `kS' + pLossS = kS + pGainS`,
         - Price up (`oldPrice ≤ newPrice`): longs gain `⌊adlL * Δp / ADL_ONE⌋`, shorts lose
           `oracleLoseDelta oiS rS Δp` (strictly `kS' < kS` when `oldPrice < newPrice` and `rS = 0 ∨ 0 < oiS`),
         - Price down (`newPrice ≤ oldPrice`): shorts gain `⌊adlS * Δp / ADL_ONE⌋`, longs lose
           `oracleLoseDelta oiL rL Δp` (strictly `kL' < kL` when `newPrice < oldPrice` and `rL = 0 ∨ 0 < oiL`),
         - Price unchanged (`newPrice = oldPrice`): `kL' = kL ∧ kS' = kS` (ZERO accumulator drift!). -/
theorem op4_updateOracle_fundingCfg0_zero_funding {input : Ptr} {s s' : SvmState}
    (hSpLo : 104 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
      (effFundSign : UInt8) (effFundE6 : UInt64),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
       (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
       STACK_MEM_HI.toNat ≤ ix.ptr.toNat → ix.ptr.toNat + 18 < 2 ^ 64 →
       let mData := AccountView.dataPtr mkt
       let oiL := s.readU64 (mData + MktOff.oiLong)
       let oiS := s.readU64 (mData + MktOff.oiShort)
       let rL  := s.readU64 (mData + MktOff.rawBasisLong)
       let rS  := s.readU64 (mData + MktOff.rawBasisShort)
       (0 < oiL.toNat ∨ 0 < oiS.toNat ∨ 0 < rL.toNat ∨ 0 < rS.toNat) →
       s.readU64 (mData + MktOff.fundingCfg) = 0 →
       let oldPrice   := s.readU64 (mData + MktOff.markPrice)
       let newPrice   := s'.readU64 (mData + MktOff.markPrice)
       let lastSlot   := s.readU64 (mData + MktOff.lastOracleSlot)
       let rawMaxMove := s.readU64 (mData + MktOff.maxMoveBps)
       let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
       let maxAllowed := mulDivNat oldPrice.toNat effMaxMove.toNat BPS_DEN.toNat
       let diff       := natAbsDiff newPrice.toNat oldPrice.toNat
       let adlL       := s.readU64 (mData + MktOff.adlLong)
       let adlS       := s.readU64 (mData + MktOff.adlShort)
       let kL         := s.readU64 (mData + MktOff.kLong)
       let kS         := s.readU64 (mData + MktOff.kShort)
       let kL'        := s'.readU64 (mData + MktOff.kLong)
       let kS'        := s'.readU64 (mData + MktOff.kShort)
       let pGainL := if oldPrice.toNat < newPrice.toNat then oracleWinDelta adlL.toNat diff else 0
       let pLossL := if newPrice.toNat < oldPrice.toNat then oracleLoseDelta oiL.toNat rL.toNat diff else 0
       let pGainS := if newPrice.toNat < oldPrice.toNat then oracleWinDelta adlS.toNat diff else 0
       let pLossS := if oldPrice.toNat < newPrice.toNat then oracleLoseDelta oiS.toNat rS.toNat diff else 0
       s.readU64 (ix.ptr + 10) = 0 ∧
       effFundSign = 0 ∧
       effFundE6 = 0 ∧
       diff ≤ maxAllowed ∧
       kL'.toNat + pLossL = kL.toNat + pGainL ∧
       kS'.toNat + pLossS = kS.toNat + pGainS ∧
       (oldPrice.toNat ≤ newPrice.toNat →
         kL.toNat ≤ kL'.toNat ∧ kS'.toNat ≤ kS.toNat ∧
         kL'.toNat = kL.toNat + oracleWinDelta adlL.toNat (newPrice.toNat - oldPrice.toNat) ∧
         kS'.toNat + oracleLoseDelta oiS.toNat rS.toNat (newPrice.toNat - oldPrice.toNat) = kS.toNat ∧
         (oldPrice.toNat < newPrice.toNat → (rS.toNat = 0 ∨ 0 < oiS.toNat) → kS'.toNat < kS.toNat)) ∧
       (newPrice.toNat ≤ oldPrice.toNat →
         kS.toNat ≤ kS'.toNat ∧ kL'.toNat ≤ kL.toNat ∧
         kS'.toNat = kS.toNat + oracleWinDelta adlS.toNat (oldPrice.toNat - newPrice.toNat) ∧
         kL'.toNat + oracleLoseDelta oiL.toNat rL.toNat (oldPrice.toNat - newPrice.toNat) = kL.toNat ∧
         (newPrice.toNat < oldPrice.toNat → (rL.toNat = 0 ∨ 0 < oiL.toNat) → kL'.toNat < kL.toNat)) ∧
       (newPrice = oldPrice → kL' = kL ∧ kS' = kS)) := by
  obtain ⟨mkt, oracleAuth, ix, progId, newPrice, efs, efe, h0, _, _, hMain⟩ :=
    op4_updateOracle_exact_k_direction_and_funding hSpLo hSpHi h
  refine ⟨mkt, oracleAuth, ix, progId, efs, efe, h0,
    fun hmHi hmNW hixHi hixNW hNE hFc0 => ?_⟩
  have hM := hMain hmHi hmNW hixHi hixNW hNE
  dsimp only at hM ⊢
  obtain ⟨_, hMp', _, _, _, _, _, _, hUp, hDn, _, _, hS9⟩ := hM
  obtain ⟨hExt0, hEfs0, hEfe0, hDiffLe, hEqL, hEqS⟩ := hS9 hFc0
  rw [hMp']
  refine ⟨hExt0, hEfs0, hEfe0, hDiffLe, hEqL, hEqS, fun hGe => ?_, fun hLe => ?_, fun hEqP => ?_⟩
  · obtain ⟨hKLGe, hKLEq, hKSLe, hKSEq⟩ := hUp hEfe0 hGe
    refine ⟨hKLGe, hKSLe, hKLEq, hKSEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiShort)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisShort)).toNat)
      (d := newPrice.toNat - (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat)
      (by omega) hSide
    omega
  · obtain ⟨hKLLe, hKLEq, hKSGe, hKSEq⟩ := hDn hEfe0 hLe
    refine ⟨hKSGe, hKLLe, hKSEq, hKLEq, fun hLt hSide => ?_⟩
    have hPos := oracleLoseDelta_pos
      (oi := (s.readU64 (AccountView.dataPtr mkt + MktOff.oiLong)).toNat)
      (r := (s.readU64 (AccountView.dataPtr mkt + MktOff.rawBasisLong)).toNat)
      (d := (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat - newPrice.toNat)
      (by omega) hSide
    omega
  · have hGe : (s.readU64 (AccountView.dataPtr mkt + MktOff.markPrice)).toNat ≤ newPrice.toNat := by
      rw [hEqP]; exact Nat.le_refl _
    obtain ⟨_, hKLEq, _, hKSEq⟩ := hUp hEfe0 hGe
    rw [hEqP, Nat.sub_self, oracleWinDelta_zero, Nat.add_zero] at hKLEq
    rw [hEqP, Nat.sub_self, oracleLoseDelta_zero, Nat.add_zero] at hKSEq
    exact ⟨UInt64.toNat_inj.mp hKLEq, UInt64.toNat_inj.mp hKSEq⟩

end Percolator.Verify.T5
