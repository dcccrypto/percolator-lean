import Percolator.Oracles.Proofs.OraclesCpiHelper

/-!
# Percolator.Oracles.Proofs.OraclesPyth

Shared Pyth V2 parsing/scaling/freshness proofs, full `UpdateOracle` CPI target/metas/seeds
+ non-market memory-frame extraction, `computeCrankStep` price binding, and `commitTx`
crank post-state/frame helpers shared by BOTH `OracleAdapter` and `EwmaOracle`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

/-! ### 1. Pure Pyth V2 Scaling & Parser Lemmas -/

private theorem req_bind {α : Type} {cond : Bool} {err : UInt64} {k : Unit → SolanaM α}
    {s u : SvmState} {v : α}
    (h : (SolanaM.require cond err >>= k) s = .ok v u) :
    cond = true ∧ k () s = .ok v u := by
  obtain ⟨_, s1, hReq, hK⟩ := SymExec.step_bind h
  obtain ⟨hC, rfl⟩ := (require_ok_iff ..).mp hReq
  exact ⟨hC, hK⟩

theorem scaleU64ToE6_ok {val negExp res : UInt64} {s u : SvmState}
    (h : scaleU64ToE6 val negExp s = .ok res u) :
    u = s ∧ negExp ≤ 18 ∧
    (if negExp == 6 then res = val
     else if negExp > 6 then res = val / pow10Loop 1 (negExp - 6)
     else
       let mult := pow10Loop 1 (6 - negExp)
       res = val * mult ∧ res / mult = val) := by
  unfold scaleU64ToE6 at h
  obtain ⟨hLe, h⟩ := req_bind h
  have hLe' : negExp ≤ 18 := by simpa using hLe
  by_cases h6 : (negExp == 6) = true
  · simp only [h6, ↓reduceIte, pure_ok_iff] at h ⊢
    exact ⟨h.2, hLe', h.1⟩
  · have h6f : (negExp == 6) = false := Bool.eq_false_iff.mpr h6
    simp only [h6f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hgt : negExp > 6
    · simp only [hgt, ↓reduceIte, pure_ok_iff] at h ⊢
      exact ⟨h.2, hLe', h.1⟩
    · simp only [hgt, ↓reduceIte] at h ⊢
      obtain ⟨hDiv, h⟩ := req_bind h
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨rfl, hLe', rfl, beq_iff_eq.mp hDiv⟩

theorem scaleU64ToE6Ceil_ok {val negExp res : UInt64} {s u : SvmState}
    (h : scaleU64ToE6Ceil val negExp s = .ok res u) :
    u = s ∧ negExp ≤ 18 ∧
    (if negExp == 6 then res = val
     else if negExp > 6 then
       let div := pow10Loop 1 (negExp - 6)
       res = val / div + (if val % div != 0 then 1 else 0)
     else
       let mult := pow10Loop 1 (6 - negExp)
       res = val * mult ∧ res / mult = val) := by
  unfold scaleU64ToE6Ceil at h
  obtain ⟨hLe, h⟩ := req_bind h
  have hLe' : negExp ≤ 18 := by simpa using hLe
  by_cases hgt : negExp > 6
  · simp only [hgt, ↓reduceIte, pure_ok_iff] at h
    have h6f : (negExp == 6) = false := by
      have h6N : (6 : UInt64).toNat = 6 := rfl
      have : 6 < negExp.toNat := by
        have := UInt64.lt_iff_toNat_lt.mp hgt
        omega
      exact beq_false_of_ne (fun heq => by
        subst heq
        omega)
    simp only [h6f, Bool.false_eq_true, ↓reduceIte, hgt]
    exact ⟨h.2, hLe', h.1⟩
  · simp only [hgt, ↓reduceIte] at h
    obtain ⟨hu, hLe2, hSc⟩ := scaleU64ToE6_ok h
    simp only [hgt, ↓reduceIte] at hSc ⊢
    exact ⟨hu, hLe2, hSc⟩

theorem pythScaleOk_unique {rawPrice rawConf : UInt64} {rawExpo : UInt32}
    {p1 c1 p2 c2 : UInt64}
    (h1 : pythScaleOk rawPrice rawConf rawExpo p1 c1)
    (h2 : pythScaleOk rawPrice rawConf rawExpo p2 c2) :
    p1 = p2 ∧ c1 = c2 := by
  unfold pythScaleOk at h1 h2
  split at h1
  · rename_i hNeg
    simp only [hNeg, ↓reduceIte] at h2
    obtain ⟨_, hm1, _, _⟩ := h1
    obtain ⟨_, hm2, _, _⟩ := h2
    split at hm1
    · rename_i h6
      simp only [h6, ↓reduceIte] at hm2
      exact ⟨hm1.1.trans hm2.1.symm, hm1.2.trans hm2.2.symm⟩
    · rename_i h6
      simp only [h6] at hm2
      split at hm1
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at hm2
        exact ⟨hm1.1.trans hm2.1.symm, hm1.2.trans hm2.2.symm⟩
      · rename_i hgt
        simp only [hgt] at hm2
        exact ⟨hm1.1.trans hm2.1.symm, hm1.2.2.1.trans hm2.2.2.1.symm⟩
  · rename_i hNeg
    simp only [hNeg] at h2
    exact ⟨h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm⟩

theorem parseOracleFeed_pyth_ok {feed : AccountView}
    {expKey expOwn expFid : Ptr} {pinFid allowStale : Bool}
    {maxAge curSlot curTs p c : UInt64} {s u : SvmState}
    (h : parseOracleFeed feed expKey expOwn expFid FEED_PYTH_V2 pinFid allowStale
      maxAge curSlot curTs s = .ok (p, c) u) :
    u = s ∧
    readPubkey s (keyPtr feed) = readPubkey s expKey ∧
    readPubkey s (ownerPtr feed) = readPubkey s expOwn ∧
    PythOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat ∧
    s.readU64 (dataPtr feed) = DISC_PYTH_V2 ∧
    s.readU8 (dataPtr feed + PythOff.verLevel) = 1 ∧
    (pinFid = true → readPubkey s (dataPtr feed + PythOff.feedId) = readPubkey s expFid) ∧
    0 < s.readU64 (dataPtr feed + PythOff.price) ∧
    (s.readU64 (dataPtr feed + PythOff.price) >>> 63) = 0 ∧
    let pubTime := s.readU64 (dataPtr feed + PythOff.publishTime)
    let postSlot := s.readU64 (dataPtr feed + PythOff.postedSlot)
    let freshP : Prop :=
      (pubTime >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
      ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨
       (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
      postSlot ≤ curSlot
    ((p = 0 ∧ c = 0 ∧ allowStale = true ∧ ¬ freshP) ∨
     (freshP ∧
      pythScaleOk (s.readU64 (dataPtr feed + PythOff.price))
        (s.readU64 (dataPtr feed + PythOff.conf))
        (s.readU32 (dataPtr feed + PythOff.expo)) p c ∧
      0 < p ∧ p ≤ MAX_PRICE)) := by
  have hu := StateEq.elim (parseOracleFeed_state_eq feed expKey expOwn expFid FEED_PYTH_V2
    pinFid allowStale maxAge curSlot curTs) h
  subst u
  unfold parseOracleFeed at h
  have hNe0 : (FEED_PYTH_V2 == FEED_CUSTOM) = false := by decide
  have hEq1 : (FEED_PYTH_V2 == FEED_PYTH_V2) = true := rfl
  simp only [hNe0, hEq1, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨eqK, s1, hEqK, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS1⟩ := (pubkeyEq_ok_iff ..).mp hEqK
  subst s1
  obtain ⟨hKeyEq, h⟩ := req_bind h
  have hKeyEq' : readPubkey s (keyPtr feed) = readPubkey s expKey := of_decide_eq_true hKeyEq
  obtain ⟨eqO, s2, hEqO, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS2⟩ := (pubkeyEq_ok_iff ..).mp hEqO
  subst s2
  obtain ⟨hOwnEq, h⟩ := req_bind h
  have hOwnEq' : readPubkey s (ownerPtr feed) = readPubkey s expOwn := of_decide_eq_true hOwnEq
  obtain ⟨dLen, s3, hDL, h⟩ := SymExec.step_bind h
  unfold AccountView.dataLen rawLoadU64 at hDL
  cases hDL
  obtain ⟨hSz, h⟩ := req_bind h
  have hSz' : PythOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat :=
    UInt64.le_iff_toNat_le.mp (by simpa using hSz)
  obtain ⟨disc, s4, hDisc, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS4⟩ := (loadU64_ok_iff ..).mp hDisc
  subst s4
  obtain ⟨hDiscEq, h⟩ := req_bind h
  have hDiscEq' : s.readU64 (dataPtr feed) = DISC_PYTH_V2 := by
    simpa [UInt64.add_zero] using beq_iff_eq.mp hDiscEq
  obtain ⟨vl, s5, hVl, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS5⟩ := (loadU8_ok_iff ..).mp hVl
  subst s5
  obtain ⟨hVlEq, h⟩ := req_bind h
  have hVlEq' : s.readU8 (dataPtr feed + PythOff.verLevel) = 1 := beq_iff_eq.mp hVlEq
  have hPinAndRest :
      (pinFid = true → readPubkey s (dataPtr feed + PythOff.feedId) = readPubkey s expFid) ∧
      (do
        let rawPrice ← loadU64 (dataPtr feed) PythOff.price
        let rawConf ← loadU64 (dataPtr feed) PythOff.conf
        let rawExpo ← loadU32 (dataPtr feed) PythOff.expo
        let pubTime ← loadU64 (dataPtr feed) PythOff.publishTime
        let postSlot ← loadU64 (dataPtr feed) PythOff.postedSlot
        SolanaM.require (rawPrice > 0 && (rawPrice >>> 63) == 0) OErr.badFeedFormat
        let fresh := (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
          ((curTs >= pubTime && (curTs - pubTime) <= maxAge) ||
           (pubTime > curTs && (pubTime - curTs) <= 30)) &&
          postSlot <= curSlot
        if !fresh then
          if allowStale then return (0, 0)
          else SolanaM.fail OErr.feedStale
        if (rawExpo &&& 0x80000000) != 0 then
          let negExp := (0 - rawExpo).toUInt64
          let pE6 ← scaleU64ToE6 rawPrice negExp
          let cE6 ← scaleU64ToE6Ceil rawConf negExp
          SolanaM.require (pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
          return (pE6, cE6)
        else
          let posExp := rawExpo.toUInt64
          SolanaM.require (posExp <= 6) OErr.badFeedFormat
          let mult := pow10Loop 1 (posExp + 6)
          let pE6 := rawPrice * mult
          let cE6 := rawConf * mult
          SolanaM.require (pE6 / mult == rawPrice && pE6 > 0 && pE6 <= MAX_PRICE) PErr.invalidParams
          SolanaM.require (rawConf == 0 || cE6 / mult == rawConf) Err.arithmeticOverflow
          return (pE6, cE6)) s = .ok (p, c) s := by
    cases pinFid
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨fun hf => Bool.noConfusion hf, h⟩
    · simp only [↓reduceIte] at h
      obtain ⟨eqF, s6', hEqF, hRest⟩ := SymExec.step_bind h
      obtain ⟨rfl, hS6'⟩ := (pubkeyEq_ok_iff ..).mp hEqF
      subst s6'
      obtain ⟨hFidB, hRest⟩ := req_bind hRest
      exact ⟨fun _ => of_decide_eq_true hFidB, hRest⟩
  obtain ⟨hFid, h⟩ := hPinAndRest
  obtain ⟨rawPrice, s7, hRP, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS7⟩ := (loadU64_ok_iff ..).mp hRP
  subst s7
  obtain ⟨rawConf, s8, hRC, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS8⟩ := (loadU64_ok_iff ..).mp hRC
  subst s8
  obtain ⟨rawExpo, s9, hRE, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS9⟩ := (loadU32_ok_iff ..).mp hRE
  subst s9
  obtain ⟨pubTime, s10, hPT, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS10⟩ := (loadU64_ok_iff ..).mp hPT
  subst s10
  obtain ⟨postSlot, s11, hPS, h⟩ := SymExec.step_bind h
  obtain ⟨rfl, hS11⟩ := (loadU64_ok_iff ..).mp hPS
  subst s11
  obtain ⟨hPriceB, h⟩ := req_bind h
  have hPricePos : 0 < s.readU64 (dataPtr feed + PythOff.price) := by
    have h1 := (Bool.and_eq_true ..).mp hPriceB |>.1
    simpa [gt_iff_lt] using h1
  have hPriceSign : (s.readU64 (dataPtr feed + PythOff.price) >>> 63) = 0 := by
    have h2 := (Bool.and_eq_true ..).mp hPriceB |>.2
    exact beq_iff_eq.mp h2
  refine ⟨rfl, hKeyEq', hOwnEq', hSz', hDiscEq', hVlEq', hFid, hPricePos, hPriceSign, ?_⟩
  let fresh : Bool :=
    (s.readU64 (dataPtr feed + PythOff.publishTime) >>> 63 == 0 && curTs >>> 63 == 0 &&
      (decide (s.readU64 (dataPtr feed + PythOff.publishTime) ≤ curTs) &&
        decide (curTs - s.readU64 (dataPtr feed + PythOff.publishTime) ≤ maxAge) ||
       decide (curTs < s.readU64 (dataPtr feed + PythOff.publishTime)) &&
        decide (s.readU64 (dataPtr feed + PythOff.publishTime) - curTs ≤ 30))) &&
    decide (s.readU64 (dataPtr feed + PythOff.postedSlot) ≤ curSlot)
  have hFreshIff : fresh = true ↔
      ((s.readU64 (dataPtr feed + PythOff.publishTime) >>> 63) = 0 ∧ (curTs >>> 63) = 0 ∧
       ((s.readU64 (dataPtr feed + PythOff.publishTime) ≤ curTs ∧
         curTs - s.readU64 (dataPtr feed + PythOff.publishTime) ≤ maxAge) ∨
        (curTs < s.readU64 (dataPtr feed + PythOff.publishTime) ∧
         s.readU64 (dataPtr feed + PythOff.publishTime) - curTs ≤ 30)) ∧
       s.readU64 (dataPtr feed + PythOff.postedSlot) ≤ curSlot) := by
    simp only [fresh, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  cases hFr : fresh
  · have hFr' : (((s.readU64 (dataPtr feed + PythOff.publishTime) >>> 63 == 0 && curTs >>> 63 == 0) &&
        ((curTs >= s.readU64 (dataPtr feed + PythOff.publishTime) &&
          curTs - s.readU64 (dataPtr feed + PythOff.publishTime) <= maxAge) ||
         (s.readU64 (dataPtr feed + PythOff.publishTime) > curTs &&
          s.readU64 (dataPtr feed + PythOff.publishTime) - curTs <= 30))) &&
        s.readU64 (dataPtr feed + PythOff.postedSlot) <= curSlot) = false := hFr
    simp only [hFr', Bool.not_false, ↓reduceIte] at h
    cases allowStale
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact False.elim (by cases h)
    · simp only [↓reduceIte, pure_ok_iff] at h
      obtain ⟨hPair, _⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      left
      refine ⟨rfl, rfl, rfl, fun hFp => ?_⟩
      have hT := hFreshIff.mpr hFp
      rw [hFr] at hT
      exact Bool.noConfusion hT
  · have hFr' : (((s.readU64 (dataPtr feed + PythOff.publishTime) >>> 63 == 0 && curTs >>> 63 == 0) &&
        ((curTs >= s.readU64 (dataPtr feed + PythOff.publishTime) &&
          curTs - s.readU64 (dataPtr feed + PythOff.publishTime) <= maxAge) ||
         (s.readU64 (dataPtr feed + PythOff.publishTime) > curTs &&
          s.readU64 (dataPtr feed + PythOff.publishTime) - curTs <= 30))) &&
        s.readU64 (dataPtr feed + PythOff.postedSlot) <= curSlot) = true := hFr
    simp only [hFr', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    right
    refine ⟨hFreshIff.mp hFr, ?_⟩
    by_cases hNeg : ((s.readU32 (dataPtr feed + PythOff.expo) &&& 0x80000000) != 0) = true
    · simp only [hNeg, ↓reduceIte] at h
      obtain ⟨pE6, s6, hScP, h⟩ := SymExec.step_bind h
      obtain ⟨rfl, hLe18, hScP'⟩ := scaleU64ToE6_ok hScP
      obtain ⟨cE6, s7, hScC, h⟩ := SymExec.step_bind h
      obtain ⟨rfl, _, hScC'⟩ := scaleU64ToE6Ceil_ok hScC
      obtain ⟨hPB, h⟩ := req_bind h
      obtain ⟨hPair, _⟩ := (pure_ok_iff ..).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      have hPPos : 0 < p := by
        simpa [gt_iff_lt] using (Bool.and_eq_true ..).mp hPB |>.1
      have hPLe : p ≤ MAX_PRICE := by
        simpa using (Bool.and_eq_true ..).mp hPB |>.2
      refine ⟨?_, hPPos, hPLe⟩
      unfold pythScaleOk
      simp only [hNeg, ↓reduceIte]
      refine ⟨hLe18, ?_, hPPos, hPLe⟩
      split at hScP'
      · rename_i h6
        simp only [h6, ↓reduceIte] at hScC' ⊢
        exact ⟨hScP', hScC'⟩
      · rename_i h6
        simp only [h6] at hScC' ⊢
        split at hScP'
        · rename_i hgt
          simp only [hgt, ↓reduceIte] at hScC' ⊢
          exact ⟨hScP', hScC'⟩
        · rename_i hgt
          simp only [hgt] at hScC' ⊢
          exact ⟨hScP'.1, hScP'.2, hScC'.1, hScC'.2⟩
    · have hNegF : ((s.readU32 (dataPtr feed + PythOff.expo) &&& 0x80000000) != 0) = false :=
        Bool.eq_false_iff.mpr hNeg
      simp only [hNegF, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hPosLe, h⟩ := req_bind h
      obtain ⟨hPB, h⟩ := req_bind h
      obtain ⟨hCB, h⟩ := req_bind h
      obtain ⟨hPair, _⟩ := (pure_ok_iff ..).mp h
      obtain ⟨hPEq, hCEq⟩ := Prod.mk.inj hPair
      have hPosLe' : (s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 ≤ 6 := by
        simpa using hPosLe
      have hP1 := (Bool.and_eq_true ..).mp hPB
      have hP11 := (Bool.and_eq_true ..).mp hP1.1
      have hDivP : p / pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) =
          s.readU64 (dataPtr feed + PythOff.price) := hPEq ▸ beq_iff_eq.mp hP11.1
      have hPPos : 0 < p := hPEq ▸ (by simpa [gt_iff_lt] using hP11.2)
      have hPLe : p ≤ MAX_PRICE := hPEq ▸ (by simpa using hP1.2)
      have hCOr : s.readU64 (dataPtr feed + PythOff.conf) = 0 ∨
          c / pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) =
            s.readU64 (dataPtr feed + PythOff.conf) := by
        rcases (Bool.or_eq_true ..).mp hCB with hc0 | hcd
        · exact Or.inl (beq_iff_eq.mp hc0)
        · exact Or.inr (hCEq ▸ beq_iff_eq.mp hcd)
      refine ⟨?_, hPPos, hPLe⟩
      unfold pythScaleOk
      simp only [hNegF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hPosLe', hPEq, hCEq, hDivP, hPPos, hPLe, hCOr⟩

/-! ### 2. `crankStepPriceU64` Exact Binding & Direction Bounds -/

theorem computeCrankStep_price_eq
    {oldP feedPrice rawMaxMove fundBps mktFundCfg curSlot lastSlot maxStale np fK : UInt64}
    {fSign : UInt8} {isEmpty : Bool} {s u : SvmState}
    (h : computeCrankStep oldP feedPrice rawMaxMove fundBps mktFundCfg curSlot lastSlot isEmpty maxStale s =
      .ok (np, fSign, fK) u) :
    u = s ∧
    let moveDen :=
      if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN
    np = crankStepPriceU64 oldP feedPrice
      (UInt64.ofNat (oldP.toNat * rawMaxMove.toNat / moveDen.toNat)) isEmpty := by
  unfold computeCrankStep at h
  cases isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨maxAllowed, s1, hMul, h⟩ := SymExec.step_bind h
    obtain ⟨_, hMa, hS1⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
    subst s1
    obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
    have hMaEq : maxAllowed = UInt64.ofNat
        (oldP.toNat * rawMaxMove.toNat /
          (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat) :=
      UInt64.toNat_inj.mp (by
        rw [hMa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hMa ▸ maxAllowed.toNat_lt)])
    have hRes : ∀ {remBudget : UInt64} {np0 : UInt64},
        (do
          let (fSign, fK) ← if mktFundCfg != 0 && fundBps > 0 && feedPrice != oldP && remBudget > 0 then do
              let maxFundE6 := ((mktFundCfg >>> 32) &&& 0xFFFF) * 100
              let dt := if curSlot > lastSlot then curSlot - lastSlot else 0
              let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
              let maxFundDelta ←
                if dtCap == 0 then pure 0
                else LeanSVM.Math.mulDiv64 oldP (maxFundE6 * dtCap) FUND_DEN_K
              let remBudgetK ← checkedMul64 remBudget K_SCALE
              let fundCap := if maxFundDelta < remBudgetK then maxFundDelta else remBudgetK
              let rawF ← LeanSVM.Math.mulDiv64 oldP (fundBps * K_SCALE) BPS_DEN
              let f := if rawF < fundCap then rawF else fundCap
              if f == 0 then pure (0, 0)
              else
                let sign : UInt8 := if oldP > feedPrice then 0 else 1
                pure (sign, f)
            else pure (0, 0)
          return (np0, fSign, fK)) s = .ok (np, fSign, fK) u →
        u = s ∧ np = np0 := by
      intro remBudget np0 hF
      dsimp only at hF
      by_cases hDoF : (mktFundCfg != 0 && decide (fundBps > 0) && feedPrice != oldP &&
          decide (remBudget > 0)) = true
      · simp only [hDoF, ↓reduceIte] at hF
        let dt := if curSlot > lastSlot then curSlot - lastSlot else 0
        let dtCap := if dt < SLOTS_PER_8H * 10 then dt else SLOTS_PER_8H * 10
        have hTail : ∀ (maxFD : UInt64),
            (do
              let remBudgetK ← checkedMul64 remBudget K_SCALE
              let fundCap := if maxFD < remBudgetK then maxFD else remBudgetK
              let rawF ← LeanSVM.Math.mulDiv64 oldP (fundBps * K_SCALE) BPS_DEN
              let f := if rawF < fundCap then rawF else fundCap
              let (fSign, fK) ← if f == 0 then pure ((0 : UInt8), (0 : UInt64))
                else pure ((if oldP > feedPrice then (0 : UInt8) else (1 : UInt8)), f)
              return (np0, fSign, fK)) s = .ok (np, fSign, fK) u →
            u = s ∧ np = np0 := by
          intro maxFD hT
          obtain ⟨remK, sK, hRK, hT⟩ := SymExec.step_bind hT
          obtain ⟨_, _, _, hSK⟩ := (checkedMul64_ok_iff ..).mp hRK
          subst sK
          obtain ⟨rawF, s3, h2, hT⟩ := SymExec.step_bind hT
          obtain ⟨_, _, hS3⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h2
          subst s3
          by_cases hf0 : ((if rawF < (if maxFD < remK then maxFD else remK)
              then rawF else (if maxFD < remK then maxFD else remK)) == 0) = true
          · simp only [hf0, ↓reduceIte] at hT
            obtain ⟨⟨_, _⟩, s4, h3, h4⟩ := SymExec.step_bind hT
            obtain ⟨_, hS4⟩ := (pure_ok_iff ..).mp h3
            subst s4
            obtain ⟨hP, hU⟩ := (pure_ok_iff ..).mp h4
            exact ⟨hU, congrArg Prod.fst hP⟩
          · have hf0' : ((if rawF < (if maxFD < remK then maxFD else remK)
                then rawF else (if maxFD < remK then maxFD else remK)) == 0) = false :=
              Bool.eq_false_iff.mpr hf0
            simp only [hf0', Bool.false_eq_true, ↓reduceIte] at hT
            obtain ⟨⟨_, _⟩, s4, h3, h4⟩ := SymExec.step_bind hT
            obtain ⟨_, hS4⟩ := (pure_ok_iff ..).mp h3
            subst s4
            obtain ⟨hP, hU⟩ := (pure_ok_iff ..).mp h4
            exact ⟨hU, congrArg Prod.fst hP⟩
        by_cases hDt0 : (dtCap == 0) = true
        · simp only [dtCap, dt] at hDt0
          simp only [hDt0, ↓reduceIte] at hF
          obtain ⟨maxFD, s2, h1, hF⟩ := SymExec.step_bind hF
          obtain ⟨_, hS2⟩ := (pure_ok_iff ..).mp h1
          subst s2
          exact hTail maxFD hF
        · have hDt0' : (dtCap == 0) = false := Bool.eq_false_iff.mpr hDt0
          simp only [dtCap, dt] at hDt0'
          simp only [hDt0', Bool.false_eq_true, ↓reduceIte] at hF
          obtain ⟨maxFD, s2, h1, hF⟩ := SymExec.step_bind hF
          obtain ⟨_, _, hS2⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h1
          subst s2
          exact hTail maxFD hF
      · have hDoF' : (mktFundCfg != 0 && decide (fundBps > 0) && feedPrice != oldP &&
            decide (remBudget > 0)) = false := Bool.eq_false_iff.mpr hDoF
        simp only [hDoF', Bool.false_eq_true, ↓reduceIte] at hF
        obtain ⟨⟨_, _⟩, s2, h3, h4⟩ := SymExec.step_bind hF
        obtain ⟨_, hS2⟩ := (pure_ok_iff ..).mp h3
        subst s2
        obtain ⟨hP, hU⟩ := (pure_ok_iff ..).mp h4
        exact ⟨hU, congrArg Prod.fst hP⟩
    obtain ⟨hU, hNp⟩ := hRes h
    refine ⟨hU, ?_⟩
    rw [hNp]
    unfold crankStepPriceU64
    simp only [Bool.false_eq_true, ↓reduceIte, ← hMaEq]
    split
    · rfl
    · split
      · split
        · rfl
        · rfl
      · split
        · rfl
        · rfl
  · simp only [↓reduceIte, pure_ok_iff] at h
    obtain ⟨hPair, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    unfold crankStepPriceU64
    simp only [↓reduceIte]
    exact congrArg Prod.fst hPair

theorem crankStepPriceU64_bounds {oldP targetP maxAllowed : UInt64} {isEmpty : Bool}
    (hOld1 : 1 ≤ oldP) (hTgt : 0 < targetP)
    (hNoWrap : oldP.toNat + maxAllowed.toNat < 2 ^ 64) :
    min oldP.toNat targetP.toNat ≤ (crankStepPriceU64 oldP targetP maxAllowed isEmpty).toNat ∧
    (crankStepPriceU64 oldP targetP maxAllowed isEmpty).toNat ≤ max oldP.toNat targetP.toNat := by
  have h1N : (1 : UInt64).toNat = 1 := rfl
  have h0N : (0 : UInt64).toNat = 0 := rfl
  have hOldPos : 1 ≤ oldP.toNat := by
    have := UInt64.le_iff_toNat_le.mp hOld1
    omega
  have hTgtPos : 1 ≤ targetP.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp hTgt
    omega
  unfold crankStepPriceU64
  cases isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hge : targetP ≥ oldP
    · simp only [hge, ↓reduceIte]
      have hgeN : oldP.toNat ≤ targetP.toNat := UInt64.le_iff_toNat_le.mp hge
      have hSub : (targetP - oldP).toNat = targetP.toNat - oldP.toNat :=
        UInt64.toNat_sub_of_le targetP oldP hge
      split
      · rename_i hlt
        have hltN : (targetP - oldP).toNat < maxAllowed.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        rw [u64_add_toNat_noWrap (by omega), hSub]
        omega
      · rename_i hlt
        have hgeM : maxAllowed.toNat ≤ (targetP - oldP).toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hlt
          omega
        rw [u64_add_toNat_noWrap (by omega)]
        omega
    · simp only [hge, ↓reduceIte]
      have hltN : targetP.toNat < oldP.toNat := by
        have := mt UInt64.le_iff_toNat_le.mpr hge
        omega
      have hSub : (oldP - targetP).toNat = oldP.toNat - targetP.toNat :=
        UInt64.toNat_sub_of_le oldP targetP (UInt64.le_iff_toNat_le.mpr (by omega))
      let s : UInt64 := if oldP - targetP < maxAllowed then oldP - targetP else maxAllowed
      have hsLe : s.toNat ≤ oldP.toNat - targetP.toNat := by
        dsimp only [s]
        split
        · omega
        · rename_i hnl
          have := mt UInt64.lt_iff_toNat_lt.mpr hnl
          omega
      have hsLtOld : s < oldP := UInt64.lt_iff_toNat_lt.mpr (by omega)
      change min oldP.toNat targetP.toNat ≤ (if oldP > s then oldP - s else 1).toNat ∧
        (if oldP > s then oldP - s else 1).toNat ≤ max oldP.toNat targetP.toNat
      simp only [gt_iff_lt, hsLtOld, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le oldP s (UInt64.le_iff_toNat_le.mpr (by omega))]
      omega
  · simp only [↓reduceIte]
    omega

private theorem ite_min {a m : UInt64} (h : a.toNat ≤ m.toNat) : (if a < m then a else m) = a := by
  split
  · rfl
  · rename_i hn
    exact UInt64.toNat_inj.mp (by
      have := mt UInt64.lt_iff_toNat_lt.mpr hn
      omega)

/-- Clipping the target to `room` first and then stepping by at most `maxAllowed ≥ room` is one step of at most `room`. -/
theorem crankStepPriceU64_clipped {oldP feedPrice room maxAllowed : UInt64}
    (hLe : room.toNat ≤ maxAllowed.toNat) :
    crankStepPriceU64 oldP
      (if (!true) = true then feedPrice
       else if feedPrice ≥ oldP then (if feedPrice - oldP < room then feedPrice else oldP + room)
       else (if oldP - feedPrice < room then feedPrice else oldP - room)) maxAllowed false =
    crankStepPriceU64 oldP feedPrice room false := by
  have hOldLt := oldP.toNat_lt
  have hFeedLt := feedPrice.toNat_lt
  unfold crankStepPriceU64
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hge : feedPrice ≥ oldP
  · have hgeN := UInt64.le_iff_toNat_le.mp hge
    have hSub := UInt64.toNat_sub_of_le feedPrice oldP hge
    simp only [hge, ↓reduceIte]
    by_cases hlt : feedPrice - oldP < room
    · have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      simp only [hlt, hge, ↓reduceIte]
      rw [ite_min (by omega)]
    · have hnl : room.toNat ≤ (feedPrice - oldP).toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hlt
        omega
      have hAdd : (oldP + room).toNat = oldP.toNat + room.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hGe2 : oldP + room ≥ oldP := UInt64.le_iff_toNat_le.mpr (by omega)
      have hBack : oldP + room - oldP = room := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_sub_of_le _ _ hGe2, hAdd]
        omega)
      simp only [hlt, hGe2, ↓reduceIte, hBack]
      rw [ite_min hLe]
  · have hltO : feedPrice.toNat < oldP.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr hge
      omega
    have hSub := UInt64.toNat_sub_of_le oldP feedPrice (UInt64.le_iff_toNat_le.mpr (by omega))
    simp only [hge, ↓reduceIte]
    by_cases hlt : oldP - feedPrice < room
    · have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      simp only [hlt, hge, ↓reduceIte]
      rw [ite_min (by omega)]
    · have hnl : room.toNat ≤ (oldP - feedPrice).toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hlt
        omega
      have hRO : room ≤ oldP := UInt64.le_iff_toNat_le.mpr (by omega)
      have hTN := UInt64.toNat_sub_of_le oldP room hRO
      simp only [hlt, ↓reduceIte]
      by_cases hr0 : room.toNat = 0
      · have hr : room = 0 := UInt64.toNat_inj.mp hr0
        subst hr
        have hGe2 : oldP - 0 ≥ oldP := UInt64.le_iff_toNat_le.mpr (by omega)
        have hz : oldP - 0 = oldP := UInt64.toNat_inj.mp (by omega)
        have hpos : oldP > 0 := UInt64.lt_iff_toNat_lt.mpr (by
          have h0N : (0 : UInt64).toNat = 0 := rfl
          omega)
        have hle : oldP ≥ oldP := UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
        have hself : oldP - oldP = 0 := UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_sub_of_le _ _ hle, Nat.sub_self]
          rfl)
        have hadd : oldP + 0 = oldP := UInt64.toNat_inj.mp (by
          have h0N : (0 : UInt64).toNat = 0 := rfl
          rw [UInt64.toNat_add, h0N, Nat.add_zero, Nat.mod_eq_of_lt hOldLt])
        simp only [hz, hle, hpos, ↓reduceIte, hself]
        rw [ite_min hLe, hadd]
      · have hNGe : ¬ (oldP - room ≥ oldP) := fun hc => by
          have := UInt64.le_iff_toNat_le.mp hc
          omega
        have hBack : oldP - (oldP - room) = room := UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hTN]
          omega)
        simp only [hNGe, ↓reduceIte, hBack]
        rw [ite_min hLe]

theorem averagePremium_state {size dt slots r : UInt64} {s u : SvmState}
    (h : averagePremium size dt slots s = .ok r u) : u = s := by
  unfold averagePremium at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · split at h
    · exact ((LeanSVM.Math.mulDiv64_ok_iff ..).mp h).2.2
    · exact ((LeanSVM.Math.mulDiv64_ok_iff ..).mp h).2.2

/-- Funding changes no state and never exceeds the given budget. -/
theorem premiumFunding_ok {oldP prem cfg dt0 capK fK : UInt64} {sg : UInt8} {s u : SvmState}
    (h : premiumFunding oldP prem cfg dt0 capK s = .ok (sg, fK) u) :
    u = s ∧ fK.toNat ≤ capK.toNat := by
  unfold premiumFunding at h
  dsimp only at h
  obtain ⟨avg, s1, h1, h⟩ := SymExec.step_bind h
  have hs1 := averagePremium_state h1
  subst s1
  obtain ⟨due, s2, h2, h⟩ := SymExec.step_bind h
  have hs2 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp h2).2.2
  subst s2
  obtain ⟨hP, hU⟩ := (pure_ok_iff ..).mp h
  refine ⟨hU, ?_⟩
  have hF : fK = if due < capK then due else capK := congrArg Prod.snd hP
  rw [hF]
  split
  · rename_i hlt
    exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
  · exact Nat.le_refl _

/-- A crank step never moves further than its room. -/
theorem crankStepPriceU64_diff {oldP targetP room : UInt64}
    (hOld1 : 1 ≤ oldP) (hNoWrap : oldP.toNat + room.toNat < 2 ^ 64) :
    (if crankStepPriceU64 oldP targetP room false ≥ oldP
      then (crankStepPriceU64 oldP targetP room false).toNat - oldP.toNat
      else oldP.toNat - (crankStepPriceU64 oldP targetP room false).toNat) ≤ room.toNat := by
  have h1N : (1 : UInt64).toNat = 1 := rfl
  have hOldPos : 1 ≤ oldP.toNat := by
    have := UInt64.le_iff_toNat_le.mp hOld1
    omega
  unfold crankStepPriceU64
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hge : targetP ≥ oldP
  · simp only [hge, ↓reduceIte]
    let st : UInt64 := if targetP - oldP < room then targetP - oldP else room
    have hst : st.toNat ≤ room.toNat := by
      dsimp only [st]
      split
      · rename_i hlt
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · exact Nat.le_refl _
    change (if oldP + st ≥ oldP then (oldP + st).toNat - oldP.toNat else oldP.toNat - (oldP + st).toNat) ≤ _
    rw [u64_add_toNat_noWrap (by omega)]
    split <;> omega
  · simp only [hge, ↓reduceIte]
    let st : UInt64 := if oldP - targetP < room then oldP - targetP else room
    have hst : st.toNat ≤ room.toNat := by
      dsimp only [st]
      split
      · rename_i hlt
        exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
      · exact Nat.le_refl _
    change (if (if oldP > st then oldP - st else 1) ≥ oldP
      then (if oldP > st then oldP - st else 1).toNat - oldP.toNat
      else oldP.toNat - (if oldP > st then oldP - st else 1).toNat) ≤ _
    by_cases hgt : oldP > st
    · have hgtN : st.toNat < oldP.toNat := UInt64.lt_iff_toNat_lt.mp hgt
      simp only [hgt, ↓reduceIte]
      rw [UInt64.toNat_sub_of_le oldP st (UInt64.le_iff_toNat_le.mpr (by omega))]
      split <;> omega
    · have hleN : oldP.toNat ≤ st.toNat := by
        have := mt UInt64.lt_iff_toNat_lt.mpr hgt
        omega
      simp only [hgt, ↓reduceIte]
      split <;> omega

/-- Exact price and budget of one crank: the funding `fK` is served first, then the price moves toward the feed by at most
    the largest step minus that funding (rounded up to whole price units). -/
theorem crankStepAndFunding_ok
    {oldP feedPrice rawMaxMove fundBps cfg prem curSlot lastSlot maxStale np fK : UInt64}
    {sg : UInt8} {isEmpty : Bool} {s u : SvmState}
    (h : crankStepAndFunding oldP feedPrice rawMaxMove fundBps cfg prem curSlot lastSlot maxStale isEmpty s =
      .ok (np, sg, fK) u) :
    let moveDen :=
      if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN
    u = s ∧ (isEmpty = true → np = feedPrice ∧ fK = 0) ∧
    fK.toNat ≤ oldP.toNat * rawMaxMove.toNat / moveDen.toNat * 10_000 ∧
    np = crankStepPriceU64 oldP feedPrice
      (UInt64.ofNat (oldP.toNat * rawMaxMove.toNat / moveDen.toNat - (fK.toNat + 9_999) / 10_000)) isEmpty := by
  unfold crankStepAndFunding at h
  dsimp only at h ⊢
  obtain ⟨maxAllowed, s1, hMul, h⟩ := SymExec.step_bind h
  obtain ⟨_, hMa, hS1⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
  subst s1
  rw [← hMa]
  generalize hFunds : (!isEmpty && cfg != 0 && fundBps != 0 && decide (maxAllowed ≥ 2)) = funds at h
  obtain ⟨half, hHalf⟩ : ∃ half : UInt64, half = if funds then maxAllowed / 2 else 0 := ⟨_, rfl⟩
  rw [← hHalf] at h
  obtain ⟨halfK, s2, hHK, h⟩ := SymExec.step_bind h
  obtain ⟨_, _, hHalfK, hS2⟩ := (checkedMul64_ok_iff ..).mp hHK
  subst s2
  obtain ⟨⟨sg0, fK0⟩, s3, hPF, h⟩ := SymExec.step_bind h
  obtain ⟨hS3, hFLe⟩ := premiumFunding_ok hPF
  subst s3
  dsimp only at h
  obtain ⟨⟨np0, sg1, fK1⟩, s4, hStep, h⟩ := SymExec.step_bind h
  obtain ⟨hS4, hNp0⟩ := computeCrankStep_price_eq hStep
  subst s4
  obtain ⟨hP, hU⟩ := (pure_ok_iff ..).mp h
  have hNp : np = np0 := congrArg Prod.fst hP
  have hFk : fK = fK0 := congrArg (fun x => x.2.2) hP
  subst hNp hFk
  have hK : K_SCALE.toNat = 10000 := rfl
  have h0N : (0 : UInt64).toNat = 0 := rfl
  rw [hK] at hHalfK
  have hHalfLe : half.toNat ≤ maxAllowed.toNat / 2 := by
    rw [hHalf]
    split
    · rw [UInt64.toNat_div]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have hMaLt := maxAllowed.toNat_lt
  have hMaOf : UInt64.ofNat (oldP.toNat * rawMaxMove.toNat /
      (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat) = maxAllowed :=
    UInt64.toNat_inj.mp (by
      rw [← hMa, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hMaLt])
  dsimp only at hNp0
  rw [hMaOf] at hNp0
  refine ⟨hU, fun hE => ?_, by omega, ?_⟩
  · subst hE
    have hF0 : funds = false := by
      rw [← hFunds]
      rfl
    subst hF0
    have hH0 : half.toNat = 0 := by
      rw [hHalf]
      rfl
    refine ⟨?_, UInt64.toNat_inj.mp (by omega)⟩
    rw [hNp0]
    rfl
  · cases funds
    · have hH0 : half.toNat = 0 := by
        rw [hHalf]
        rfl
      have hRoomEq : UInt64.ofNat (maxAllowed.toNat - (fK.toNat + 9_999) / 10_000) = maxAllowed :=
        UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega)
      rw [hRoomEq, hNp0]
      rfl
    · have hE : isEmpty = false := by
        cases isEmpty
        · rfl
        · exact absurd hFunds (by simp)
      subst hE
      have hSub : (halfK - fK).toNat = halfK.toNat - fK.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hFLe)
      have hMH : (maxAllowed - half).toNat = maxAllowed.toNat - half.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have hDiv : ((halfK - fK) / K_SCALE).toNat = (halfK.toNat - fK.toNat) / 10000 := by
        rw [UInt64.toNat_div, hSub, hK]
      have hRoomN : (maxAllowed - half + (halfK - fK) / K_SCALE).toNat =
          maxAllowed.toNat - (fK.toNat + 9_999) / 10_000 := by
        rw [u64_add_toNat_noWrap (by
          rw [hMH, hDiv]
          omega), hMH, hDiv]
        omega
      have hRoomEq : UInt64.ofNat (maxAllowed.toNat - (fK.toNat + 9_999) / 10_000) =
          maxAllowed - half + (halfK - fK) / K_SCALE :=
        UInt64.toNat_inj.mp (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hRoomN])
      rw [hRoomEq, hNp0]
      exact crankStepPriceU64_clipped (by
        rw [hRoomN]
        omega)

/-! ### 3. Serialized-Slot Pyth V2 Bridge (Shared by Adapter, EWMA Crank, and EWMA Settle) -/

theorem parseOracleFeed_pyth_slot_ok
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix)
    {j : Nat} (hj : j < ms.length)
    (hndj : ((txAccSpecs c ms sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false)
    {s1 s2 : SvmState}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      s1.mem x = (serializeTx c ms sg ix pid).mem x)
    {expKey expOwn expFid : Ptr} {pinFid allowStale : Bool} {maxAge p cf : UInt64}
    (hPF : parseOracleFeed (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      expKey expOwn expFid FEED_PYTH_V2 pinFid allowStale maxAge c.slot c.unixTimestamp s1 =
      .ok (p, cf) s2) :
    let fd := (c.acctOrEmpty (ms[j]'hj).key).data
    let pv := readPythV2 fd
    s2 = s1 ∧
    PythOff.minSize.toNat ≤ fd.size ∧
    pv.disc = DISC_PYTH_V2 ∧
    pv.verLevel = 1 ∧
    (pinFid = true → pv.feedId = readPubkey s1 expFid) ∧
    0 < pv.rawPrice ∧ (pv.rawPrice >>> 63) = 0 ∧
    ((p = 0 ∧ cf = 0 ∧ allowStale = true ∧ ¬ pythFreshOk pv c.slot c.unixTimestamp maxAge) ∨
     (pythFreshOk pv c.slot c.unixTimestamp maxAge ∧
      pythScaleOk pv.rawPrice pv.rawConf pv.rawExpo p cf ∧
      0 < p ∧ p ≤ MAX_PRICE)) := by
  obtain ⟨hS2, _, _, hSz1, hDisc1, hVl1, hFid1, hPrPos1, hPrSign1, hDisj1⟩ :=
    parseOracleFeed_pyth_ok hPF
  have hIj := serializeTx_slot_info c ms sg ix pid hB hj hndj
  have hDj := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (by omega)
  have hLenEq : s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact (readU64_eq_of_inSpanNat (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hMem x (by omega)).trans hIj.2.2.2.2.2.2.1
  have hSz : PythOff.minSize.toNat ≤ (c.acctOrEmpty (ms[j]'hj).key).data.size := by
    rw [hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hSz1
    exact hSz1
  have hMin : PythOff.minSize.toNat = 133 := rfl
  have hOff : ∀ off : Nat, off < 133 →
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 + off := by
    intro off hoff
    have hO : (UInt64.ofNat off).toNat = off := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), hDj, hO]
  have hR8 : ∀ off : Nat, off + 1 ≤ 133 →
      s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        byteArrayRead (c.acctOrEmpty (ms[j]'hj).key).data off := by
    intro off hoff
    have h1 := hMem _ (by
      rw [hOff off (by omega)]
      omega)
    have h2 := serializeTx_slot_readU8 c ms sg ix pid hB hj hndj off (by omega)
    exact h1.trans h2
  have hR32 : ∀ off : Nat, off + 4 ≤ 133 →
      s1.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        byteArrayReadU32 (c.acctOrEmpty (ms[j]'hj).key).data off := by
    intro off hoff
    have h1 : s1.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        (serializeTx c ms sg ix pid).readU32
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
      readU32_eq_of_inSpanNat (by
        rw [hOff off (by omega)]
        omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hOff off (by omega)] at hx
        exact hMem x (by omega)
    exact h1.trans (serializeTx_slot_readU32 c ms sg ix pid hB hj hndj off (by omega))
  have hR64 : ∀ off : Nat, off + 8 ≤ 133 →
      s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        byteArrayReadU64 (c.acctOrEmpty (ms[j]'hj).key).data off := by
    intro off hoff
    have h1 : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        (serializeTx c ms sg ix pid).readU64
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
      readU64_eq_of_inSpanNat (by
        rw [hOff off (by omega)]
        omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hOff off (by omega)] at hx
        exact hMem x (by omega)
    exact h1.trans (serializeTx_slot_readU64 c ms sg ix pid hB hj hndj off (by omega))
  have hRPk : ∀ off : Nat, off + 32 ≤ 133 →
      readPubkey s1 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        byteArrayReadPubkey (c.acctOrEmpty (ms[j]'hj).key).data off := by
    intro off hoff
    have h1 : readPubkey s1 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) =
        readPubkey (serializeTx c ms sg ix pid)
          (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + UInt64.ofNat off) :=
      readPubkey_eq_of_inSpanNat (by
        rw [hOff off (by omega)]
        omega) fun x hx => by
        unfold inSpanNat at hx
        rw [hOff off (by omega)] at hx
        exact hMem x (by omega)
    exact h1.trans (serializeTx_slot_readPubkey c ms sg ix pid hB hj hndj off (by omega))
  have hDiscEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).disc := by
    simpa [readPythV2, UInt64.add_zero] using hR64 0 (by decide)
  have hVlEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.verLevel) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).verLevel :=
    hR8 40 (by decide)
  have hFidEq : readPubkey s1 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.feedId) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).feedId :=
    hRPk 41 (by decide)
  have hPrEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.price) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).rawPrice :=
    hR64 73 (by decide)
  have hCfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.conf) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).rawConf :=
    hR64 81 (by decide)
  have hExEq : s1.readU32 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.expo) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).rawExpo :=
    hR32 89 (by decide)
  have hPtEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.publishTime) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).publishTime :=
    hR64 93 (by decide)
  have hPsEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) + PythOff.postedSlot) =
      (readPythV2 (c.acctOrEmpty (ms[j]'hj).key).data).postedSlot :=
    hR64 125 (by decide)
  dsimp only at hDisj1 ⊢
  rw [hDiscEq] at hDisc1
  rw [hVlEq] at hVl1
  rw [hFidEq] at hFid1
  rw [hPrEq] at hPrPos1 hPrSign1 hDisj1
  rw [hCfEq, hExEq, hPtEq, hPsEq] at hDisj1
  exact ⟨hS2, hSz, hDisc1, hVl1, hFid1, hPrPos1, hPrSign1, hDisj1⟩

/-- Exact `unixTimestamp` readback from `OracleAdapter.getClockSlotAndTs` on `serializeTx`. -/
theorem getClockSlotAndTs_ts_of_serializeTx
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {cpiH : VerifyCpiHandler} {sl ts : UInt64} {s1 : SvmState}
    (hClk : getClockSlotAndTs { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok (sl, ts) s1) :
    ts = c.unixTimestamp := by
  have hSp : ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp = STACK_MEM_HI := rfl
  have hSpLo : 40 ≤ ({ serializeTx c ms sg ix pid with cpiHandler := cpiH }).stackSp.toNat := by
    rw [hSp]
    decide
  unfold getClockSlotAndTs at hClk
  svm_symexec hClk
  have hBufEq : buf = STACK_MEM_HI - 40 := by
    rw [← hSp]
    exact hbuf
  have hBufNe : buf ≠ 0 := by
    rw [hBufEq]
    decide
  rcases hclock_1 with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, _, _, hTs⟩
  · exact False.elim (hBufNe h0)
  · have hTs0 : ts = s1.readU64 (buf + 32) := congrArg Prod.snd hret
    rw [hTs0, hTs, hs₁]
    rfl

/-- `parseOracleFeed` guarantees `feedType ≤ FEED_SWITCHBOARD`, feed-specific minimum data length
    for Chainlink (`248`) and Switchboard (`2392`), and `0 < p → p ≤ MAX_PRICE`. -/
theorem parseOracleFeed_type_size_max
    {feed : AccountView} {expKey expOwn expFid : Ptr} {feedType : UInt8}
    {pinFid allowStale : Bool} {maxAge curSlot curTs p cf : UInt64} {s s' : SvmState}
    (h : parseOracleFeed feed expKey expOwn expFid feedType pinFid allowStale
      maxAge curSlot curTs s = .ok (p, cf) s') :
    feedType ≤ FEED_SWITCHBOARD ∧
    (feedType = FEED_CHAINLINK → 248 ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat) ∧
    (feedType = FEED_SWITCHBOARD →
      SwitchboardOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat) ∧
    (0 < p → p ≤ MAX_PRICE) := by
  have hOrig := h
  unfold parseOracleFeed at h
  obtain ⟨_, s1, h1, h⟩ := SymExec.step_bind h
  obtain ⟨_, hS1⟩ := (pubkeyEq_ok_iff ..).mp h1
  subst s1
  obtain ⟨_, h⟩ := req_bind h
  obtain ⟨_, s2, h2, h⟩ := SymExec.step_bind h
  obtain ⟨_, hS2⟩ := (pubkeyEq_ok_iff ..).mp h2
  subst s2
  obtain ⟨_, h⟩ := req_bind h
  obtain ⟨dLen, _, hDL, h⟩ := SymExec.step_bind h
  cases hDL
  by_cases hC : feedType = FEED_CUSTOM
  · subst hC
    simp only [beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, h⟩ := req_bind h
    obtain ⟨_, _, hM, h⟩ := SymExec.step_bind h
    cases hM
    obtain ⟨_, h⟩ := req_bind h
    obtain ⟨pr, _, hP, h⟩ := SymExec.step_bind h
    cases hP
    obtain ⟨cf0, _, hCf, h⟩ := SymExec.step_bind h
    cases hCf
    obtain ⟨sl0, _, hSl, h⟩ := SymExec.step_bind h
    cases hSl
    split at h
    · split at h
      · cases h
        exact ⟨by decide, fun hc => absurd hc (by decide), fun hc => absurd hc (by decide),
          fun hPos => absurd hPos (UInt64.lt_irrefl 0)⟩
      · cases h
    · obtain ⟨hRng, hRet⟩ := req_bind h
      cases hRet
      exact ⟨by decide, fun hc => absurd hc (by decide), fun hc => absurd hc (by decide),
        fun _ => of_decide_eq_true (Bool.and_eq_true_iff.mp hRng).2⟩
  · have hCF : (feedType == FEED_CUSTOM) = false := beq_false_of_ne hC
    simp only [hCF, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hP : feedType = FEED_PYTH_V2
    · subst hP
      refine ⟨by decide, fun hc => absurd hc (by decide), fun hc => absurd hc (by decide), fun hPos => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, hDisj⟩ := parseOracleFeed_pyth_ok hOrig
      rcases hDisj with ⟨h0, _, _, _⟩ | ⟨_, _, _, hMax⟩
      · exact absurd (h0 ▸ hPos) (UInt64.lt_irrefl 0)
      · exact hMax
    · have hPF : (feedType == FEED_PYTH_V2) = false := beq_false_of_ne hP
      simp only [hPF, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hCL : feedType = FEED_CHAINLINK
      · subst hCL
        simp only [beq_self_eq_true, ↓reduceIte] at h
        obtain ⟨hSz, h⟩ := req_bind h
        have hSzNat : 248 ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat :=
          UInt64.le_iff_toNat_le.mp (of_decide_eq_true hSz)
        refine ⟨by decide, fun _ => hSzNat, fun hc => absurd hc (by decide), fun hPos => ?_⟩
        svm_symexec h
        split at h
        · split at h
          · cases h
            exact absurd hPos (UInt64.lt_irrefl 0)
          · cases h
        · obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
          obtain ⟨hRng, hRet⟩ := req_bind h
          cases hRet
          exact of_decide_eq_true (Bool.and_eq_true_iff.mp hRng).2
      · have hCLF : (feedType == FEED_CHAINLINK) = false := beq_false_of_ne hCL
        simp only [hCLF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hSB : feedType = FEED_SWITCHBOARD
        · subst hSB
          simp only [beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨hSz, h⟩ := req_bind h
          have hSzNat : SwitchboardOff.minSize.toNat ≤ (s.readU64 (feed + ABI.accDataLenOffset)).toNat :=
            UInt64.le_iff_toNat_le.mp (of_decide_eq_true hSz)
          refine ⟨by decide, fun hc => absurd hc (by decide), fun _ => hSzNat, fun hPos => ?_⟩
          svm_symexec h
          split at h
          · split at h
            · cases h
              exact absurd hPos (UInt64.lt_irrefl 0)
            · cases h
          · obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
            obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
            obtain ⟨hRng, hRet⟩ := req_bind h
            cases hRet
            exact of_decide_eq_true (Bool.and_eq_true_iff.mp hRng).2
        · have hSBF : (feedType == FEED_SWITCHBOARD) = false := beq_false_of_ne hSB
          simp only [hSBF, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
          cases h

end Percolator.Oracles.Proofs
