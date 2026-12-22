import Percolator.Core.Proofs.LiquidateDslPostFacts
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Proofs.LiquidateDslPortHealth

Symbolic-execution specs for the Op 12 portfolio-health gate (`sumPortfolioMmLoop`,
`sumPortfolioEqLoop`, `creditedLegPnl`, `resolveLegMkt`) and arithmetic helpers linking them to
`Audit.liqOtherMmSumNat`, `Audit.liqOtherLockSumNat`, and `Audit.liqOtherCredPnlSumNat`.
-/
namespace Percolator.Core.Proofs

open LeanSVM hiding getClockSlot
open LeanSVM.Math
open LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels
open Percolator.Verify.AbstractVaultSpecs (RtMeta)
open Percolator.Verify.PromiseCoreWaveHandlersLiqFee (mulDiv64_rt)
open Percolator.Verify.AbstractTradeAndLiqSpecs
  (findMktInArrLoop_pure findMktInTrailLoop_readback)
open Percolator.Core.Proofs.LiqHelpers

theorem satAdd64_toNat (a b : UInt64) :
    (Kernels.satAdd64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold Kernels.satAdd64
  have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hb : b.toNat ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt b.toNat_lt
  have hSub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hMax.symm ▸ hb)), hMax]
  split
  · rename_i hGt
    have hGtN := UInt64.lt_iff_toNat_lt.mp hGt
    rw [hMax, Nat.min_eq_right (by omega)]
  · rename_i hLe
    have hLeN := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLe)
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.min_eq_left (by omega)]

private theorem min_add_min_assoc (a b c m : Nat) :
    min (min (a + b) m + c) m = min (a + (b + c)) m := by
  by_cases h1 : a + b ≤ m
  · rw [Nat.min_eq_left h1, Nat.add_assoc]
  · have hL : min (a + b) m = m := Nat.min_eq_right (by omega)
    rw [hL]
    rw [Nat.min_eq_right (by omega : m ≤ m + c)]
    exact (Nat.min_eq_right (by omega : m ≤ a + (b + c))).symm

theorem creditedLegPnl_spec {mData posPnl curSlot res : UInt64} {s s' : SvmState}
    (_hSp : StackRoom s 8)
    (h : creditedLegPnl mData posPnl curSlot s = .ok res s') :
    res.toNat = liqCreditedPnlNat (Market.read s mData) posPnl curSlot ∧
      Percolator.Core.Kernels.Specs.StepOK s s' 8 ∧ RtMeta s s' ∧
      SymFrame (fun _ => False) s s' := by
  unfold creditedLegPnl at h
  by_cases hP0 : posPnl = 0
  · simp only [hP0, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨hRes, hSt⟩ := (pure_ok_iff ..).mp h
    rw [hRes, hSt]
    exact ⟨by simp [liqCreditedPnlNat, hP0], Percolator.Core.Kernels.Specs.StepOK.refl s 8,
      ⟨rfl, rfl, rfl, rfl⟩, SymFrame.refl _ _⟩
  · have hP0f : (posPnl == 0) = false := beq_false_of_ne hP0
    simp only [hP0f, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨st, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hSt, _⟩ := (loadU8_ok_iff ..).mp h1
    subst s1
    obtain ⟨lastOrac, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hLo, _⟩ := (loadU64_ok_iff ..).mp h2
    subst s2
    obtain ⟨maxStale, s3, h3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hMs, _⟩ := (loadU64_ok_iff ..).mp h3
    subst s3
    let age : UInt64 := if curSlot ≥ lastOrac then curSlot - lastOrac else 0
    have hAgeNat : age.toNat =
        if (Market.read s mData).lastOracleSlot ≤ curSlot then
          curSlot.toNat - (Market.read s mData).lastOracleSlot.toNat
        else 0 := by
      dsimp only [age]
      have hLo' : lastOrac = (Market.read s mData).lastOracleSlot := hLo
      rw [hLo']
      by_cases hGe : (Market.read s mData).lastOracleSlot ≤ curSlot
      · simp only [ge_iff_le, hGe, ↓reduceIte]
        exact UInt64.toNat_sub_of_le _ _ hGe
      · simp only [ge_iff_le, hGe, ↓reduceIte]
        rfl
    have hSt' : st = (Market.read s mData).status := hSt
    have hMs' : maxStale = (Market.read s mData).maxStaleness := hMs
    by_cases hAct : st = STATUS_ACTIVE ∧ age.toNat ≤ maxStale.toNat
    · have hCond : ((st == STATUS_ACTIVE) && decide (age ≤ maxStale)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨hAct.1, UInt64.le_iff_toNat_le.mpr hAct.2⟩
      simp only [show (if curSlot ≥ lastOrac then curSlot - lastOrac else 0) = age from rfl, hCond, ↓reduceIte] at h
      obtain ⟨hRes, hStEq⟩ := (pure_ok_iff ..).mp h
      rw [hRes, hStEq]
      refine ⟨?_, Percolator.Core.Kernels.Specs.StepOK.refl s 8, ⟨rfl, rfl, rfl, rfl⟩, SymFrame.refl _ _⟩
      have hFreshEq : mktOracleFresh (Market.read s mData) curSlot ↔ age.toNat ≤ maxStale.toNat := by
        unfold mktOracleFresh
        rw [hAgeNat, ← hMs']
        by_cases hGe : (Market.read s mData).lastOracleSlot ≤ curSlot
        · rw [ite_eq_left hGe]
          exact ⟨fun h => Nat.sub_le_iff_le_add.mpr (by omega), fun h => by omega⟩
        · rw [ite_eq_right hGe]
          exact ⟨fun _ => Nat.zero_le _, fun _ => by
            have hLt : curSlot.toNat < (Market.read s mData).lastOracleSlot.toNat :=
              Nat.lt_of_not_le fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
            omega⟩
      rw [← hFreshEq] at hAct
      unfold liqCreditedPnlNat
      simp only [hP0, ↓reduceIte, ← hSt', hAct.1, hAct.2, and_self]
    · have hCond : ((st == STATUS_ACTIVE) && decide (age ≤ maxStale)) = false := by
        rw [Bool.and_eq_false_iff]
        by_cases hS : st = STATUS_ACTIVE
        · exact Or.inr (decide_eq_false fun hLe => hAct ⟨hS, UInt64.le_iff_toNat_le.mp hLe⟩)
        · exact Or.inl (beq_false_of_ne hS)
      simp only [show (if curSlot ≥ lastOrac then curSlot - lastOrac else 0) = age from rfl,
        hCond, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hRes, hStEq⟩ := (pure_ok_iff ..).mp h
      rw [hRes, hStEq]
      refine ⟨?_, Percolator.Core.Kernels.Specs.StepOK.refl s 8, ⟨rfl, rfl, rfl, rfl⟩, SymFrame.refl _ _⟩
      unfold liqCreditedPnlNat
      have hNotAct : ¬ ((Market.read s mData).status = STATUS_ACTIVE ∧
          mktOracleFresh (Market.read s mData) curSlot) := by
        intro ⟨hS, hF⟩
        apply hAct ⟨hSt'.symm ▸ hS, ?_⟩
        unfold mktOracleFresh at hF
        rw [hAgeNat, hMs']
        split
        · exact Nat.sub_le_iff_le_add.mpr (by omega)
        · exact Nat.zero_le _
      simp only [hP0, hNotAct, ↓reduceIte]
      rfl

theorem resolveLegMkt_pure {lp freshCtx m : UInt64} {s s' : SvmState}
    (hN1 : s.readU64 (freshCtx + 16) = 1)
    (h : resolveLegMkt lp freshCtx s = .ok m s') :
    s' = s ∧ m ≠ 0 ∧ s.readU64 (m + 80) = Market.size ∧
      ((m = s.readU64 (s.readU64 (freshCtx + 8)) ∧
          accKey s m = readPubkey s (lp + Leg.marketOff)) ∨
        (findMktInTrailLoop (s.readU64 (freshCtx + 24)) (lp + Leg.marketOff)
          (s.readU64 (freshCtx + 32)) s = .ok m s ∧
          accKey s m = readPubkey s (lp + Leg.marketOff) ∧
          s.mem m = ABI.nonDupMarker)) := by
  unfold resolveLegMkt at h
  obtain ⟨progId, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _⟩ := (loadU64_ok_iff ..).mp h1
  subst s1
  obtain ⟨mktArr, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hMa, _⟩ := (loadU64_ok_iff ..).mp h2
  subst s2
  obtain ⟨nArr, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hNa, _⟩ := (loadU64_ok_iff ..).mp h3
  subst s3
  obtain ⟨trailStart, s4, h4, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hTs, _⟩ := (loadU64_ok_iff ..).mp h4
  subst s4
  obtain ⟨trailCnt, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hTc, _⟩ := (loadU64_ok_iff ..).mp h5
  subst s5
  have hNa1 : nArr = 1 := hNa.trans hN1
  have hNaPos : nArr > 0 := by rw [hNa1]
                               decide
  simp only [hNaPos, ↓reduceIte] at h
  obtain ⟨m1, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  have hS6 : s6 = s := findMktInArrLoop_pure mktArr (lp + Leg.marketOff) 0 nArr s m1 s6 h6
  subst s6
  have hM1Case : (m1 = s.readU64 mktArr ∧ accKey s m1 = readPubkey s (lp + Leg.marketOff)) ∨ m1 = 0 := by
    rw [hNa1, findMktInArrLoop] at h6
    have h01 : (0 : UInt64) < 1 := by decide
    rw [dite_eq_left h01] at h6
    svm_symexec +split h6
    · subst_vars
      exact Or.inl ⟨by simp only [UInt64.zero_mul, UInt64.add_zero], hc⟩
    · subst_vars
      rw [findMktInArrLoop] at h6
      have h11 : ¬ ((0 : UInt64) + 1 < 1) := by decide
      rw [dite_eq_right h11] at h6
      obtain ⟨hZ, _⟩ := (pure_ok_iff ..).mp h6
      exact Or.inr hZ
  have hTail : ∀ (mFound : UInt64),
      ((mFound = s.readU64 mktArr ∧ accKey s mFound = readPubkey s (lp + Leg.marketOff)) ∨
        (mFound ≠ 0 → findMktInTrailLoop trailStart (lp + Leg.marketOff) trailCnt s = .ok mFound s ∧
          accKey s mFound = readPubkey s (lp + Leg.marketOff) ∧ s.mem mFound = ABI.nonDupMarker)) →
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        requireKeyEq (AccountView.ownerPtr mFound) progId Err.illegalOwner
        SolanaM.require ((← AccountView.dataLen mFound) == Market.size) Err.invalidAccountData
        SolanaM.require ((← Market.get_magic (AccountView.dataPtr mFound)) == MAGIC_MARKET) PErr.invalidMagic
        pure mFound) s = .ok m s' →
      s' = s ∧ m ≠ 0 ∧ s.readU64 (m + 80) = Market.size ∧
        ((m = s.readU64 (s.readU64 (freshCtx + 8)) ∧
            accKey s m = readPubkey s (lp + Leg.marketOff)) ∨
          (findMktInTrailLoop (s.readU64 (freshCtx + 24)) (lp + Leg.marketOff)
            (s.readU64 (freshCtx + 32)) s = .ok m s ∧
            accKey s m = readPubkey s (lp + Leg.marketOff) ∧
            s.mem m = ABI.nonDupMarker)) := by
    intro mFound hMfCase hT
    obtain ⟨hNe0, hT⟩ := bind_require_ok hT
    have hMfNe : mFound ≠ 0 := bne_iff_ne.mp hNe0
    obtain ⟨_, s8, h8, hT⟩ := (bind_ok_iff ..).mp hT
    have hS8 : s8 = s := by
      unfold requireKeyEq at h8
      obtain ⟨_, s8a, h8a, h8⟩ := (bind_ok_iff ..).mp h8
      have hEq := (pubkeyEq_ok_iff ..).mp h8a |>.2
      subst s8a
      exact (require_ok_iff ..).mp h8 |>.2
    subst s8
    obtain ⟨dLen, s9, h9, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨hDL, h9Eq⟩ := (loadU64_ok_iff ..).mp h9
    subst s9
    obtain ⟨hSzReq, hT⟩ := bind_require_ok hT
    have hSzEq : s.readU64 (mFound + 80) = Market.size := by
      rw [← hDL]
      exact beq_iff_eq.mp hSzReq
    obtain ⟨mag, s10, h10, hT⟩ := (bind_ok_iff ..).mp hT
    obtain ⟨_, h10Eq⟩ := (loadU32_ok_iff ..).mp h10
    subst s10
    obtain ⟨_, hT⟩ := bind_require_ok hT
    obtain ⟨hRes, hSt⟩ := (pure_ok_iff ..).mp hT
    rw [hRes, hSt]
    refine ⟨rfl, hMfNe, hSzEq, ?_⟩
    rcases hMfCase with hA | hTr
    · exact Or.inl ⟨hMa ▸ hA.1, hA.2⟩
    · have hTr' := hTr hMfNe
      rw [hTs, hTc] at hTr'
      exact Or.inr hTr'
  by_cases hM1ne : m1 ≠ 0
  · have hT : (m1 != 0) = true := bne_iff_ne.mpr hM1ne
    simp only [hT, ↓reduceIte] at h
    obtain ⟨mFound, s7, h7, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hMf, hS7⟩ := (pure_ok_iff ..).mp h7
    subst hMf
    subst hS7
    rcases hM1Case with hHit | hZ
    · exact hTail mFound (Or.inl hHit) h
    · exact absurd hZ hM1ne
  · have hZ : m1 = 0 := Classical.not_not.mp hM1ne
    have hF : (m1 != 0) = false := by simp [hZ]
    simp only [hF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hTcPos : trailCnt > 0
    · simp only [hTcPos, ↓reduceIte] at h
      obtain ⟨mFound, s7, h7, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hS7, hRb⟩ := findMktInTrailLoop_readback h7
      subst s7
      exact hTail mFound (Or.inr fun hn => ⟨h7, (hRb hn).1, (hRb hn).2⟩) h
    · simp only [hTcPos, ↓reduceIte] at h
      obtain ⟨mFound, s7, h7, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hMf, hS7⟩ := (pure_ok_iff ..).mp h7
      subst hMf
      subst hS7
      exact hTail 0 (Or.inr fun hn => absurd rfl hn) h

/-- Generic tail sum `∑_{k = start}^{7} f k`. -/
def sumFrom8 (f : Nat → Nat) (start : Nat) : Nat :=
  (List.range (8 - start)).foldl (fun a d => a + f (start + d)) 0

private theorem foldl_add_shift (f : Nat → Nat) (xs : List Nat) (init : Nat) :
    xs.foldl (fun a k => a + f k) init = init + xs.foldl (fun a k => a + f k) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x)]
    omega

private theorem sumFrom8_ge (f : Nat → Nat) {k : Nat} (hk : 8 ≤ k) :
    sumFrom8 f k = 0 := by
  unfold sumFrom8
  have h0 : 8 - k = 0 := by omega
  rw [h0]
  rfl

private theorem sumFrom8_step (f : Nat → Nat) {k : Nat} (hk : k < 8) :
    sumFrom8 f k = f k + sumFrom8 f (k + 1) := by
  unfold sumFrom8
  have hEq : 8 - k = (8 - (k + 1)) + 1 := by omega
  rw [hEq, List.range_succ_eq_map]
  simp only [List.foldl_cons, Nat.zero_add, List.foldl_map, Nat.add_zero]
  rw [foldl_add_shift (fun d => f (k + (d + 1))) (List.range (8 - (k + 1))) (f k)]
  have hCon : (fun a d => a + f (k + (d + 1))) = (fun a d => a + f (k + 1 + d)) := by
    funext a d
    rw [show k + (d + 1) = k + 1 + d by omega]
  rw [hCon]

private theorem sumFrom8_congr {f g : Nat → Nat} {k : Nat}
    (h : ∀ i, k ≤ i → i < 8 → f i = g i) : sumFrom8 f k = sumFrom8 g k := by
  unfold sumFrom8
  have hGen (xs : List Nat) (init : Nat) (hxs : ∀ d ∈ xs, k + d < 8) :
      xs.foldl (fun a d => a + f (k + d)) init = xs.foldl (fun a d => a + g (k + d)) init := by
    induction xs generalizing init with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [h (k + x) (by omega) (hxs x (by simp))]
      exact ih (init + g (k + x)) fun d hd => hxs d (by simp [hd])
  exact hGen (List.range (8 - k)) 0 fun d hd => by
    have := List.mem_range.mp hd
    omega

private theorem foldl_skip_of_not_mem (f : Nat → Nat) (xs : List Nat) (x a : Nat)
    (hNot : x ∉ xs) :
    xs.foldl (fun b k => if k = x then b else b + f k) a =
      xs.foldl (fun b k => b + f k) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    have hyNe : y ≠ x := fun e => hNot (by simp [e])
    have hNot' : x ∉ ys := fun hm => hNot (by simp [hm])
    simp only [List.foldl_cons, hyNe, ↓reduceIte]
    exact ih (a + f y) hNot'

private theorem foldl_skip_j (f : Nat → Nat) (xs : List Nat) (j init : Nat)
    (hNodup : xs.Nodup) (hMem : j ∈ xs) :
    xs.foldl (fun a k => a + f k) init =
      f j + xs.foldl (fun a k => if k = j then a else a + f k) init := by
  induction xs generalizing init with
  | nil => simp at hMem
  | cons x xs ih =>
    have hNd := List.nodup_cons.mp hNodup
    simp only [List.foldl_cons]
    by_cases hxj : x = j
    · subst hxj
      simp only [↓reduceIte]
      rw [foldl_skip_of_not_mem f xs x init hNd.1,
        foldl_add_shift f xs (init + f x), foldl_add_shift f xs init]
      omega
    · have hMem' : j ∈ xs := by
        rcases List.mem_cons.mp hMem with hEq | hIn
        · exact absurd hEq.symm hxj
        · exact hIn
      simp only [hxj, ↓reduceIte]
      exact ih (init + f x) hNd.2 hMem'

private theorem maxLegs_sub_succ_lt {idx : UInt64} (hGe : ¬ (idx ≥ MAX_LEGS)) :
    (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat := by
  have hlt : idx.toNat < MAX_LEGS.toNat :=
    Nat.lt_of_not_ge (fun hge => hGe (UInt64.le_iff_toNat_le.mpr hge))
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by
    rw [UInt64.toNat_add, h1]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- Per-leg `cachedMm` term at index `k`. -/
def legMmTerm (s : SvmState) (pflData : Ptr) (k : Nat) : Nat :=
  let l := Leg.read s (legPtrAt pflData (UInt64.ofNat k))
  if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT then l.cachedMm.toNat else 0

theorem sumPortfolioMmLoop_spec (pflData : Ptr) (idx acc res : UInt64) (s s' : SvmState)
    (h : sumPortfolioMmLoop pflData idx acc s = .ok res s') :
    s' = s ∧ res.toNat = acc.toNat + sumFrom8 (legMmTerm s pflData) idx.toNat := by
  unfold sumPortfolioMmLoop at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨hRes, hSt⟩ := (pure_ok_iff ..).mp h
    have hGeN : 8 ≤ idx.toNat := by
      have := UInt64.le_iff_toNat_le.mp hGe
      have h8 : MAX_LEGS.toNat = 8 := rfl
      omega
    rw [hRes, hSt, sumFrom8_ge _ hGeN]
    exact ⟨rfl, by omega⟩
  · rw [dite_eq_right hGe] at h
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have hIdxEq : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hNext : (idx + 1).toNat = idx.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    svm_symexec +split h
    all_goals
      subst_vars
      obtain ⟨hS', hRec⟩ := sumPortfolioMmLoop_spec pflData (idx + 1) _ res s s' h
      refine ⟨hS', ?_⟩
      rw [sumFrom8_step _ hLt, ← hNext]
    · have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT := hc_1
      have hTerm : legMmTerm s pflData idx.toNat = (Leg.read s (legPtrAt pflData idx)).cachedMm.toNat := by
        unfold legMmTerm
        dsimp only
        rw [hIdxEq, ite_eq_left_iff.mpr fun hn => absurd ⟨hActL, hSdL⟩ hn]
      have hAdd : (acc + s.readU64 (legPtrAt pflData idx + Leg.cachedMmOff)).toNat =
          acc.toNat + (Leg.read s (legPtrAt pflData idx)).cachedMm.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [hTerm]
      omega
    · have hNot : ¬ ((Leg.read s (legPtrAt pflData idx)).active ≠ 0 ∧
          (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT) := fun hC => hc_1 hC.2
      have hTerm : legMmTerm s pflData idx.toNat = 0 := by
        unfold legMmTerm
        dsimp only
        rw [hIdxEq, ite_eq_right_iff.mpr fun h => False.elim (hNot h)]
      rw [hTerm]
      omega
    · have hNot : ¬ ((Leg.read s (legPtrAt pflData idx)).active ≠ 0 ∧
          (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT) := fun hC => hc hC.1
      have hTerm : legMmTerm s pflData idx.toNat = 0 := by
        unfold legMmTerm
        dsimp only
        rw [hIdxEq, ite_eq_right_iff.mpr fun h => False.elim (hNot h)]
      rw [hTerm]
      omega
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  all_goals exact maxLegs_sub_succ_lt hGe

/-- Pure per-leg equity contribution at `k` given an oracle `cred : Nat → Nat` for credited PnL. -/
def legEqTerm (s : SvmState) (pflData : Ptr) (cred : Nat → Nat) (k : Nat) : Nat :=
  let l := Leg.read s (legPtrAt pflData (UInt64.ofNat k))
  if l.active ≠ 0 then
    if l.side ≠ SIDE_FLAT then
      if l.bankruptMark = 0 then l.lockedMm.toNat + cred k else 0
    else cred k
  else 0

theorem resolveLegMkt_state_eq {lp freshCtx m : UInt64} {s s' : SvmState}
    (h : resolveLegMkt lp freshCtx s = .ok m s') : s' = s := by
  unfold resolveLegMkt at h
  svm_symexec +split h using [findMktInArrLoop_pure, findMktInTrailLoop_readback]
  all_goals first | exact hpost | (subst_vars
                                   rfl)

theorem sumPortfolioEqLoop_spec (pflData freshCtx curSlot idx acc res : UInt64)
    (cred : Nat → Nat) (s s' : SvmState)
    (hVp : SpanValid pflData PflOff.size)
    (hSp : StackRoom s (8 * (8 - idx.toNat)))
    (hCred : ∀ (k : Nat), k < 8 → ∀ (st : SvmState) (m : UInt64),
      MemStackOr s st (fun _ => False) →
      (∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → st.mem x = s.mem x) →
      let lp := legPtrAt pflData (UInt64.ofNat k)
      let l := Leg.read st lp
      l.active ≠ 0 → (l.side = SIDE_FLAT ∨ l.bankruptMark = 0) →
      (l.posPnl = 0 → cred k = 0) ∧
      (0 < l.posPnl → resolveLegMkt lp freshCtx st = .ok m st →
        liqCreditedPnlNat (Market.read st (AccountView.dataPtr m)) l.posPnl curSlot = cred k))
    (h : sumPortfolioEqLoop pflData freshCtx curSlot idx acc s = .ok res s') :
    res.toNat = min (acc.toNat + sumFrom8 (legEqTerm s pflData cred) idx.toNat) (2 ^ 64 - 1) ∧
      Percolator.Core.Kernels.Specs.StepOK s s' (8 * (8 - idx.toNat)) ∧ RtMeta s s' ∧
      SymFrame (fun _ => False) s s' := by
  unfold sumPortfolioEqLoop at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨hRes, hSt⟩ := (pure_ok_iff ..).mp h
    have hGeN : 8 ≤ idx.toNat := by
      have := UInt64.le_iff_toNat_le.mp hGe
      have h8 : MAX_LEGS.toNat = 8 := rfl
      omega
    rw [hRes, hSt, sumFrom8_ge _ hGeN]
    have hAccLt : acc.toNat ≤ 2 ^ 64 - 1 := by
      have := acc.toNat_lt
      omega
    exact ⟨by rw [Nat.add_zero, Nat.min_eq_left hAccLt],
      Percolator.Core.Kernels.Specs.StepOK.refl s _, ⟨rfl, rfl, rfl, rfl⟩, SymFrame.refl _ _⟩
  · rw [dite_eq_right hGe] at h
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have hIdxEq : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    have hNext : (idx + 1).toNat = idx.toNat + 1 := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
    have hSp8 : StackRoom s 8 := hSp.mono (by omega)
    have hFinishStep : ∀ {acc' : UInt64} {s2 : SvmState},
        acc'.toNat = min (acc.toNat + legEqTerm s pflData cred idx.toNat) (2 ^ 64 - 1) →
        Percolator.Core.Kernels.Specs.StepOK s s2 8 → RtMeta s s2 →
        SymFrame (fun _ => False) s s2 →
        sumPortfolioEqLoop pflData freshCtx curSlot (idx + 1) acc' s2 = .ok res s' →
        res.toNat = min (acc.toNat + sumFrom8 (legEqTerm s pflData cred) idx.toNat) (2 ^ 64 - 1) ∧
          Percolator.Core.Kernels.Specs.StepOK s s' (8 * (8 - idx.toNat)) ∧ RtMeta s s' ∧
          SymFrame (fun _ => False) s s' := by
      intro acc' s2 hAcc' hOk2 hRt2 hFr2 hRecIn
      have hSpNext : StackRoom s2 (8 * (8 - (idx + 1).toNat)) :=
        ⟨by have := hOk2.1.1
            have := hSp.1
            omega, Nat.le_trans hOk2.1.2 hSp.2⟩
      have hCredNext : ∀ (k : Nat), k < 8 → ∀ (st : SvmState) (m : UInt64),
          MemStackOr s2 st (fun _ => False) →
          (∀ x : Ptr, s2.stackSp.toNat ≤ x.toNat → st.mem x = s2.mem x) →
          let lp := legPtrAt pflData (UInt64.ofNat k)
          let l := Leg.read st lp
          l.active ≠ 0 → (l.side = SIDE_FLAT ∨ l.bankruptMark = 0) →
          (l.posPnl = 0 → cred k = 0) ∧
          (0 < l.posPnl → resolveLegMkt lp freshCtx st = .ok m st →
            liqCreditedPnlNat (Market.read st (AccountView.dataPtr m)) l.posPnl curSlot = cred k) :=
        fun k hk st m hM hAbove => hCred k hk st m (hOk2.2.1.trans_same hM) fun x hx =>
          (hAbove x (Nat.le_trans hOk2.1.2 hx)).trans (hFr2.mem x (fun hOr => hOr.elim (by omega) id))
      obtain ⟨hRec, hOkRec, hRtRec, hFrRec⟩ :=
        sumPortfolioEqLoop_spec pflData freshCtx curSlot (idx + 1) acc' res cred s2 s'
          hVp hSpNext hCredNext hRecIn
      have hSame : sumFrom8 (legEqTerm s2 pflData cred) (idx + 1).toNat =
          sumFrom8 (legEqTerm s pflData cred) (idx + 1).toNat :=
        sumFrom8_congr fun i _ hi8 => by
          have hiU : (UInt64.ofNat i) < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by
            rw [UInt64.toNat_ofNat_of_lt' (by change i < 2 ^ 64
                                              omega)]
            exact hi8)
          have hLegEq : Leg.read s2 (legPtrAt pflData (UInt64.ofNat i)) =
              Leg.read s (legPtrAt pflData (UInt64.ofNat i)) :=
            Leg.read_eq_of_memStackOr
              (legSpanValid hVp hiU)
              hOk2.2.1 fun _ _ h => h
          unfold legEqTerm
          rw [hLegEq]
      refine ⟨?_, (hOk2.trans hOkRec).mono (by omega), hRt2.trans hRtRec, hFr2.trans_same hFrRec⟩
      rw [hRec, hAcc', hSame, hNext, sumFrom8_step _ hLt]
      exact min_add_min_assoc acc.toNat (legEqTerm s pflData cred idx.toNat)
        (sumFrom8 (legEqTerm s pflData cred) (idx.toNat + 1)) (2 ^ 64 - 1)
    have hCredIdx := hCred idx.toNat hLt s
    dsimp only at hCredIdx
    rw [hIdxEq] at hCredIdx
    svm_symexec +split h
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_state_eq h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hAccEq, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst hAccEq
      subst hS2g
      obtain ⟨hCP, hOkF, hRtF, hFrF⟩ := creditedLegPnl_spec hSp8 h2f
      refine hFinishStep ?_ hOkF hRtF hFrF h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT := hc_1
      have hBkL : (Leg.read s (legPtrAt pflData idx)).bankruptMark = 0 := hc_2
      have hPnlPos : 0 < (Leg.read s (legPtrAt pflData idx)).posPnl := hc_3
      have hC := (hCredIdx _ (MemStackOr.refl _ _) (fun _ _ => rfl) hActL (Or.inr hBkL)).2 hPnlPos h2e
      have hCP' : cPnl.toNat = cred idx.toNat := hCP.trans hC
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_left_iff.mpr (fun hn => absurd hActL hn),
        ite_eq_left_iff.mpr (fun hn => absurd hSdL hn),
        ite_eq_left_iff.mpr (fun hn => absurd hBkL hn),
        satAdd64_toNat, satAdd64_toNat, hCP']
      exact min_add_min_assoc acc.toNat (Leg.read s (legPtrAt pflData idx)).lockedMm.toNat
        (cred idx.toNat) (2 ^ 64 - 1)
    · refine hFinishStep ?_ (Percolator.Core.Kernels.Specs.StepOK.refl s 8)
        ⟨rfl, rfl, rfl, rfl⟩ (SymFrame.refl _ _) h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT := hc_1
      have hBkL : (Leg.read s (legPtrAt pflData idx)).bankruptMark = 0 := hc_2
      have hP0 : (Leg.read s (legPtrAt pflData idx)).posPnl = 0 := UInt64.toNat_inj.mp (by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have : ¬ (0 < (Leg.read s (legPtrAt pflData idx)).posPnl.toNat) :=
          fun hlt => hc_3 (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega)
      have hC0 := (hCredIdx 0 (MemStackOr.refl _ _) (fun _ _ => rfl) hActL (Or.inr hBkL)).1 hP0
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_left_iff.mpr (fun hn => absurd hActL hn),
        ite_eq_left_iff.mpr (fun hn => absurd hSdL hn),
        ite_eq_left_iff.mpr (fun hn => absurd hBkL hn), satAdd64_toNat, hC0, Nat.add_zero]
      rfl
    · refine hFinishStep ?_ (Percolator.Core.Kernels.Specs.StepOK.refl s 8)
        ⟨rfl, rfl, rfl, rfl⟩ (SymFrame.refl _ _) h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side ≠ SIDE_FLAT := hc_1
      have hBkL : (Leg.read s (legPtrAt pflData idx)).bankruptMark ≠ 0 := hc_2
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_left_iff.mpr (fun hn => absurd hActL hn),
        ite_eq_left_iff.mpr (fun hn => absurd hSdL hn),
        ite_eq_right_iff.mpr (fun h => absurd h hBkL), Nat.add_zero]
      exact (Nat.min_eq_left (Nat.le_pred_of_lt acc.toNat_lt)).symm
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_state_eq h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hAccEq, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst hAccEq
      subst hS2g
      obtain ⟨hCP, hOkF, hRtF, hFrF⟩ := creditedLegPnl_spec hSp8 h2f
      refine hFinishStep ?_ hOkF hRtF hFrF h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side = SIDE_FLAT := Classical.not_not.mp hc_1
      have hC := (hCredIdx _ (MemStackOr.refl _ _) (fun _ _ => rfl) hActL (Or.inl hSdL)).2 hc_2 h2e
      have hCP' : cPnl.toNat = cred idx.toNat := hCP.trans hC
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_left_iff.mpr (fun hn => absurd hActL hn),
        ite_eq_right_iff.mpr (fun h => False.elim (h hSdL)), satAdd64_toNat, hCP']
    · refine hFinishStep ?_ (Percolator.Core.Kernels.Specs.StepOK.refl s 8)
        ⟨rfl, rfl, rfl, rfl⟩ (SymFrame.refl _ _) h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active ≠ 0 := hc
      have hSdL : (Leg.read s (legPtrAt pflData idx)).side = SIDE_FLAT := Classical.not_not.mp hc_1
      have hP0 : (Leg.read s (legPtrAt pflData idx)).posPnl = 0 := UInt64.toNat_inj.mp (by
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have : ¬ (0 < (Leg.read s (legPtrAt pflData idx)).posPnl.toNat) :=
          fun hlt => hc_2 (UInt64.lt_iff_toNat_lt.mpr hlt)
        omega)
      have hC0 := (hCredIdx 0 (MemStackOr.refl _ _) (fun _ _ => rfl) hActL (Or.inl hSdL)).1 hP0
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_left_iff.mpr (fun hn => absurd hActL hn),
        ite_eq_right_iff.mpr (fun h => False.elim (h hSdL)), hC0, Nat.add_zero]
      exact (Nat.min_eq_left (Nat.le_pred_of_lt acc.toNat_lt)).symm
    · refine hFinishStep ?_ (Percolator.Core.Kernels.Specs.StepOK.refl s 8)
        ⟨rfl, rfl, rfl, rfl⟩ (SymFrame.refl _ _) h
      have hActL : (Leg.read s (legPtrAt pflData idx)).active = 0 := Classical.not_not.mp hc
      unfold legEqTerm
      dsimp only
      rw [hIdxEq, ite_eq_right_iff.mpr (fun h => False.elim (h hActL)), Nat.add_zero]
      exact (Nat.min_eq_left (Nat.le_pred_of_lt acc.toNat_lt)).symm
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  all_goals exact maxLegs_sub_succ_lt hGe

private theorem foldl_skip_congr (f g : Nat → Nat) (xs : List Nat) (j init : Nat)
    (h : ∀ k ∈ xs, k ≠ j → f k = g k) :
    xs.foldl (fun a k => if k = j then a else a + f k) init =
      xs.foldl (fun a k => if k = j then a else a + g k) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxj : x = j
    · simp only [hxj, ↓reduceIte]
      exact ih init fun k hk => h k (by simp [hk])
    · simp only [hxj, ↓reduceIte, h x (by simp) hxj]
      exact ih (init + g x) fun k hk => h k (by simp [hk])

private theorem foldl_skip_add (f g : Nat → Nat) (xs : List Nat) (j initF initG : Nat) :
    xs.foldl (fun a k => if k = j then a else a + (f k + g k)) (initF + initG) =
      xs.foldl (fun a k => if k = j then a else a + f k) initF +
      xs.foldl (fun a k => if k = j then a else a + g k) initG := by
  induction xs generalizing initF initG with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxj : x = j
    · simp only [hxj, ↓reduceIte]
      exact ih initF initG
    · simp only [hxj, ↓reduceIte]
      have hEq : initF + initG + (f x + g x) = (initF + f x) + (initG + g x) := by omega
      rw [hEq]
      exact ih (initF + f x) (initG + g x)

private theorem foldl_ite_add (p : Nat → Prop) [DecidablePred p] (f : Nat → Nat)
    (xs : List Nat) (j init : Nat) :
    xs.foldl (fun a k => if k = j then a else if p k then a + f k else a) init =
      xs.foldl (fun a k => if k = j then a else a + (if p k then f k else 0)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hxj : x = j
    · simp only [hxj, ↓reduceIte]
      exact ih init
    · by_cases hp : p x
      · simp only [hxj, hp, ↓reduceIte]
        exact ih (init + f x)
      · simp only [hxj, hp, ↓reduceIte, Nat.add_zero]
        exact ih init

theorem mmSumFrom_eq_split {s : SvmState} {pflData : Ptr} {pData : ByteArray} {j : Nat}
    (hj : j < 8)
    (hActJ : (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).active ≠ 0)
    (hSideJ : (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).side ≠ SIDE_FLAT)
    (hOth : ∀ k < 8, k ≠ j → Leg.read s (legPtrAt pflData (UInt64.ofNat k)) = legAt pData k) :
    sumFrom8 (legMmTerm s pflData) 0 =
      (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).cachedMm.toNat + liqOtherMmSumNat pData j := by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  unfold sumFrom8
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [foldl_skip_j (legMmTerm s pflData) (List.range 8) j 0 List.nodup_range (List.mem_range.mpr hj)]
  have hJ : legMmTerm s pflData j = (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).cachedMm.toNat := by
    unfold legMmTerm
    dsimp only
    exact ite_eq_left_iff.mpr fun h => absurd ⟨hActJ, hSideJ⟩ h
  have hRest :
      (List.range 8).foldl (fun a k => if k = j then a else a + legMmTerm s pflData k) 0 =
      liqOtherMmSumNat pData j := by
    unfold liqOtherMmSumNat
    rw [h8]
    rw [foldl_ite_add (fun k => (legAt pData k).active ≠ 0 ∧ (legAt pData k).side ≠ SIDE_FLAT)
      (fun k => (legAt pData k).cachedMm.toNat) (List.range 8) j 0]
    exact foldl_skip_congr _ _ (List.range 8) j 0 fun k hk hne => by
      unfold legMmTerm
      dsimp only
      rw [hOth k (List.mem_range.mp hk) hne]
  rw [hJ, hRest]

theorem eqSumFrom_eq_split {c : Chain} {s : SvmState} {pflData : Ptr} {pData : ByteArray}
    {cred : Nat → Nat} {j : Nat}
    (hj : j < 8)
    (hActJ : (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).active ≠ 0)
    (hSideJ : (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).side ≠ SIDE_FLAT)
    (hBkJ : (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).bankruptMark = 0)
    (hCredJ : cred j = (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).posPnl.toNat)
    (hOth : ∀ k < 8, k ≠ j → Leg.read s (legPtrAt pflData (UInt64.ofNat k)) = legAt pData k)
    (hCredOth : ∀ k < 8, k ≠ j →
      let l := legAt pData k
      l.active ≠ 0 → (l.side = SIDE_FLAT ∨ l.bankruptMark = 0) →
      cred k = liqCreditedPnlNat (Market.readBytes (c.acctOrEmpty l.market).data) l.posPnl c.slot) :
    sumFrom8 (legEqTerm s pflData cred) 0 =
      (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).lockedMm.toNat +
      (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).posPnl.toNat +
      liqOtherLockSumNat pData j + liqOtherCredPnlSumNat c pData j := by
  have h8 : MAX_LEGS.toNat = 8 := rfl
  unfold sumFrom8
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [foldl_skip_j (legEqTerm s pflData cred) (List.range 8) j 0 List.nodup_range (List.mem_range.mpr hj)]
  have hJ : legEqTerm s pflData cred j =
      (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).lockedMm.toNat +
      (Leg.read s (legPtrAt pflData (UInt64.ofNat j))).posPnl.toNat := by
    unfold legEqTerm
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hn => absurd hActJ hn),
      ite_eq_left_iff.mpr (fun hn => absurd hSideJ hn),
      ite_eq_left_iff.mpr (fun hn => absurd hBkJ hn), hCredJ]
  have hRest :
      (List.range 8).foldl (fun a k => if k = j then a else a + legEqTerm s pflData cred k) 0 =
      liqOtherLockSumNat pData j + liqOtherCredPnlSumNat c pData j := by
    unfold liqOtherLockSumNat liqOtherCredPnlSumNat
    rw [h8]
    rw [foldl_ite_add
      (fun k => (legAt pData k).active ≠ 0 ∧ (legAt pData k).side ≠ SIDE_FLAT ∧
        (legAt pData k).bankruptMark = 0)
      (fun k => (legAt pData k).lockedMm.toNat) (List.range 8) j 0]
    rw [foldl_ite_add
      (fun k => (legAt pData k).active ≠ 0 ∧
        ((legAt pData k).side = SIDE_FLAT ∨ (legAt pData k).bankruptMark = 0))
      (fun k => liqCreditedPnlNat (Market.readBytes (c.acctOrEmpty (legAt pData k).market).data)
        (legAt pData k).posPnl c.slot) (List.range 8) j 0]
    rw [← foldl_skip_add _ _ (List.range 8) j 0 0]
    exact foldl_skip_congr _ _ (List.range 8) j 0 fun k hk hne => by
      have hk8 : k < 8 := List.mem_range.mp hk
      unfold legEqTerm
      dsimp only
      rw [hOth k hk8 hne]
      by_cases hA : (legAt pData k).active ≠ 0
      · by_cases hS : (legAt pData k).side ≠ SIDE_FLAT
        · by_cases hB : (legAt pData k).bankruptMark = 0
          · have hC := hCredOth k hk8 hne hA (Or.inr hB)
            rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
              ite_eq_left_iff.mpr (fun hn => absurd hS hn),
              ite_eq_left_iff.mpr (fun hn => absurd hB hn),
              ite_eq_left_iff.mpr (fun hn => absurd ⟨hA, hS, hB⟩ hn),
              ite_eq_left_iff.mpr (fun hn => absurd ⟨hA, Or.inr hB⟩ hn), hC]
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
              ite_eq_left_iff.mpr (fun hn => absurd hS hn),
              ite_eq_right_iff.mpr (fun h => absurd h hB),
              ite_eq_right_iff.mpr (fun h => False.elim (hB h.2.2)),
              ite_eq_right_iff.mpr (fun h => False.elim (h.2.elim hS hB))]
        · have hSeq : (legAt pData k).side = SIDE_FLAT := Classical.not_not.mp hS
          have hC := hCredOth k hk8 hne hA (Or.inl hSeq)
          rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn),
            ite_eq_right_iff.mpr (fun h => absurd h hS),
            ite_eq_right_iff.mpr (fun h => False.elim (hS h.2.1)),
            ite_eq_left_iff.mpr (fun hn => absurd ⟨hA, Or.inl hSeq⟩ hn), Nat.zero_add, hC]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hA),
          ite_eq_right_iff.mpr (fun h => False.elim (hA h.1)),
          ite_eq_right_iff.mpr (fun h => False.elim (hA h.1))]
  rw [hJ, hRest]
  omega

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
