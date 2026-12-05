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
  rw [do_bind_pure_ok_iff (PureM.loadU8 _ _)] at k; rcases k with ⟨fundSign, _, k⟩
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
          rw [do_bind_ok_iff] at k; rcases k with ⟨totMove, s3, ht3, k⟩
          have ⟨_, _, hTotN, hs3⟩ := checkedAdd64_exact_spec _ _ _ _ _ ht3
          subst s3
          change totMove.toNat = diffU.toNat + fundE6.toNat at hTotN
          rw [do_require_bind_ok] at k; rcases k with ⟨hClB, k⟩
          have ⟨hMp', hLs'⟩ := hRamp _ fundSign fundE6 k
          have hTotLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB)
          exact ⟨by omega, hMp', hLs', fun hne => absurd (bne_iff_ne.mpr hne) hFc⟩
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

end Percolator.Verify.T5
