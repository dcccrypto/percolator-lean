import Percolator.Matchers.Proofs.OracleAmmFeed

/-!
# Percolator.Matchers.Proofs.OracleAmmQuote

Full EV+ GLFT quote risk, freshness & pricing content proof for `OracleAmmMatcher` Op 2
(`handleOracleAmmQuote`), lifting `oracleAmmQuoteBody_content_svm` into `OracleAmmQuoteContent`
over real `OracleAmmMatcher.dispatch`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. O(1) Join-Point Peel Helpers -/

private theorem findPflLegSlotLoop_ro_aux (fData mid : UInt64) :
    ∀ (fuel : Nat) (i r : UInt64) {s t : SvmState},
      MAX_LEGS.toNat - i.toNat ≤ fuel →
      findPflLegSlotLoop fData mid i s = .ok r t → t = s
  | 0, i, r, s, t, hFuel, h => by
    unfold findPflLegSlotLoop at h
    have hNLt : ¬ i < MAX_LEGS := by
      intro hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    simp only [hNLt, ↓reduceDIte] at h
    cases h
    rfl
  | fuel + 1, i, r, s, t, hFuel, h => by
    unfold findPflLegSlotLoop at h
    split at h
    · rename_i hLt
      obtain ⟨_, _, h1, h⟩ := step_bind h
      cases h1
      obtain ⟨_, _, h2, h⟩ := step_bind h
      cases h2
      split at h
      · cases h
        rfl
      · have hLtN : i.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hLt
        have hInc : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by
          have : MAX_LEGS.toNat = 8 := rfl
          have : (1 : UInt64).toNat = 1 := rfl
          omega)
        exact findPflLegSlotLoop_ro_aux fData mid fuel (i + 1) r (by omega) h
    · cases h
      rfl

theorem findPflLegSlotLoop_ro (fData mid i r : UInt64) {s t : SvmState}
    (h : findPflLegSlotLoop fData mid i s = .ok r t) : t = s :=
  findPflLegSlotLoop_ro_aux fData mid (MAX_LEGS.toNat - i.toNat) i r (Nat.le_refl _) h

private theorem step_jp_val {α β : Type} {c : Prop} [Decidable c]
    {a b : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {r : β}
    (h : (have jp := k
          if c then a >>= jp else b >>= jp) s = .ok r t) :
    ∃ v s1, (if c then a else b) s = .ok v s1 ∧ k v s1 = .ok r t := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact step_bind h
  · simp only [hc, ↓reduceIte] at h ⊢
    exact step_bind h

private theorem peel_legFresh_ro {β : Type} {fData ammSlot curSlot : UInt64}
    {ammSide isRamping : UInt8} {k : Unit → SolanaM β} {s t : SvmState} {r : β}
    (h : (have jp := k
          if (decide (ammSlot < MAX_LEGS) && ammSide != SIDE_FLAT) = true then do
            let legPtr := fData + PflOff.headerSize + ammSlot * PflOff.legStride
            let legSlot ← loadU64 legPtr LegOff.lastRefreshSlot
            let legBank ← loadU8 legPtr LegOff.bankruptMark
            SolanaM.require (legBank == 0 && legSlot == curSlot) AErr.stalePortfolio
            let __r ← SolanaM.require ((isRamping &&& 4) == 0 ||
              (← loadU8 legPtr LegOff.postOracle) == 1) AErr.stalePortfolio
            jp __r
          else jp ()) s = .ok r t) :
    (ammSlot < MAX_LEGS → ammSide ≠ SIDE_FLAT →
      s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.bankruptMark) = 0 ∧
      s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.lastRefreshSlot) = curSlot ∧
      ((isRamping &&& 4) = 0 ∨
        s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.postOracle) = 1)) ∧
    k () s = .ok r t := by
  by_cases hCond : (decide (ammSlot < MAX_LEGS) && ammSide != SIDE_FLAT) = true
  · simp only [hCond] at h
    obtain ⟨_, _, hLS, h⟩ := step_bind h
    cases hLS
    obtain ⟨_, _, hLB, h⟩ := step_bind h
    cases hLB
    obtain ⟨_, _, hR1, h⟩ := step_bind h
    have hBS :
        s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.bankruptMark) = 0 ∧
        s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.lastRefreshSlot) = curSlot := by
      have hb := (ammRequireOk hR1).1
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact hb
    rw [ReadOnly.require _ _ hR1] at h
    obtain ⟨_, _, hPO, h⟩ := step_bind h
    cases hPO
    obtain ⟨_, _, hR2, h⟩ := step_bind h
    have hPOOk : (isRamping &&& 4) = 0 ∨
        s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.postOracle) = 1 := by
      have hb := (ammRequireOk hR2).1
      simp only [Bool.or_eq_true, beq_iff_eq] at hb
      exact hb
    rw [ReadOnly.require _ _ hR2] at h
    exact ⟨fun _ _ => ⟨hBS.1, hBS.2, hPOOk⟩, h⟩
  · simp only [hCond] at h
    refine ⟨fun hLt hNe => False.elim (hCond ?_), h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    exact ⟨hLt, hNe⟩

private theorem peel_curVol_ro {β : Type} {decaySlots dt prevVol prevP feedP authMag prevSlot : UInt64}
    {k : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (h : (have jp := k
          if decaySlots > 0 then do
            let decVol ← if dt ≥ decaySlots then pure 0
              else mulDiv64Ceil prevVol (decaySlots - dt) decaySlots
            let instVol ←
              if (decide (prevP > 0) &&
                  (decide (authMag > 0) || prevSlot != 0 && decide (dt < decaySlots))) = true then do
                let dP := if feedP > prevP then feedP - prevP else prevP - feedP
                let rawV ← mulDiv64 dP (BPS_DEN * VOL_SUB_SCALE) prevP
                pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
              else pure 0
            let v1 := decVol + instVol
            let v ← pure (if v1 < BPS_DEN * VOL_SUB_SCALE then v1 else BPS_DEN * VOL_SUB_SCALE)
            jp v
          else do
            let v ← pure 0
            jp v) s = .ok r t) :
    ∃ curVol, k curVol s = .ok r t := by
  have hAfterDec : ∀ (decVol : UInt64),
      (do
        let instVol ←
          if (decide (prevP > 0) && (decide (authMag > 0) || prevSlot != 0 && decide (dt < decaySlots))) = true then do
            let dP := if feedP > prevP then feedP - prevP else prevP - feedP
            let rawV ← mulDiv64 dP (BPS_DEN * VOL_SUB_SCALE) prevP
            pure (if rawV < BPS_DEN * VOL_SUB_SCALE then rawV else BPS_DEN * VOL_SUB_SCALE)
          else pure 0
        let v1 := decVol + instVol
        let v ← pure (if v1 < BPS_DEN * VOL_SUB_SCALE then v1 else BPS_DEN * VOL_SUB_SCALE)
        k v) s = .ok r t → ∃ curVol, k curVol s = .ok r t := by
    intro decVol h2
    by_cases hI : (decide (prevP > 0) && (decide (authMag > 0) || prevSlot != 0 && decide (dt < decaySlots))) = true
    · simp only [hI] at h2
      obtain ⟨_, _, hrv, h2⟩ := step_bind h2
      rw [(mulDiv64_ok_iff ..).mp hrv |>.2.2] at h2
      obtain ⟨_, _, hp1, h2⟩ := step_bind h2
      cases hp1
      obtain ⟨_, _, hp2, h2⟩ := step_bind h2
      cases hp2
      exact ⟨_, h2⟩
    · simp only [hI] at h2
      obtain ⟨_, _, hp1, h2⟩ := step_bind h2
      cases hp1
      obtain ⟨_, _, hp2, h2⟩ := step_bind h2
      cases hp2
      exact ⟨_, h2⟩
  by_cases hD : decaySlots > 0
  · simp only [hD, ↓reduceIte] at h
    by_cases hDt : dt ≥ decaySlots
    · simp only [hDt, ↓reduceIte] at h
      obtain ⟨_, _, hdv, h⟩ := step_bind h
      cases hdv
      exact hAfterDec _ h
    · simp only [hDt, ↓reduceIte] at h
      obtain ⟨decVol, _, hdv, h⟩ := step_bind h
      rw [(ammMulDiv64Ceil_exact hdv).2.2] at h
      exact hAfterDec decVol h
  · simp only [hD, ↓reduceIte] at h
    obtain ⟨_, _, hp, h⟩ := step_bind h
    cases hp
    exact ⟨_, h⟩

private theorem peel_curFlow_ro {β : Type} {decaySlots dt prevFlow authMag maxInv : UInt64}
    {authIsBuy : Bool} {k : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (h : (have jp := k
          if decaySlots > 0 then do
            let decFlow ←
              if dt ≥ decaySlots then pure FLOW_ZERO
              else if prevFlow ≥ FLOW_ZERO then do
                let mag := prevFlow - FLOW_ZERO
                let decMag ← mulDiv64Ceil mag (decaySlots - dt) decaySlots
                pure (FLOW_ZERO + decMag)
              else do
                let mag := FLOW_ZERO - prevFlow
                let decMag ← mulDiv64Ceil mag (decaySlots - dt) decaySlots
                pure (FLOW_ZERO - decMag)
            if authMag > 0 then do
              let effAuth := if authMag < maxInv then authMag else maxInv
              let flowStep ← mulDiv64 effAuth FLOW_ZERO maxInv
              if authIsBuy = true then do
                let v ← pure (if (decide (flowStep ≤ FLOW_MAX) && decide (decFlow ≤ FLOW_MAX - flowStep)) = true
                  then decFlow + flowStep else FLOW_MAX)
                jp v
              else do
                let v ← pure (if decFlow ≥ flowStep then decFlow - flowStep else 0)
                jp v
            else do
              let v ← pure decFlow
              jp v
          else do
            let v ← pure FLOW_ZERO
            jp v) s = .ok r t) :
    ∃ curFlow, k curFlow s = .ok r t := by
  have hTail : ∀ (decFlow : UInt64),
      (if authMag > 0 then do
        let effAuth := if authMag < maxInv then authMag else maxInv
        let flowStep ← mulDiv64 effAuth FLOW_ZERO maxInv
        if authIsBuy = true then do
          let v ← pure (if (decide (flowStep ≤ FLOW_MAX) && decide (decFlow ≤ FLOW_MAX - flowStep)) = true
            then decFlow + flowStep else FLOW_MAX)
          k v
        else do
          let v ← pure (if decFlow ≥ flowStep then decFlow - flowStep else 0)
          k v
      else do
        let v ← pure decFlow
        k v) s = .ok r t → ∃ curFlow, k curFlow s = .ok r t := by
    intro decFlow hT
    by_cases hA : authMag > 0
    · simp only [hA, ↓reduceIte] at hT
      obtain ⟨_, _, hfs, hT⟩ := step_bind hT
      rw [(mulDiv64_ok_iff ..).mp hfs |>.2.2] at hT
      by_cases hB : authIsBuy = true
      · simp only [hB] at hT
        obtain ⟨_, _, hp, hT⟩ := step_bind hT
        cases hp
        exact ⟨_, hT⟩
      · simp only [hB] at hT
        obtain ⟨_, _, hp, hT⟩ := step_bind hT
        cases hp
        exact ⟨_, hT⟩
    · simp only [hA, ↓reduceIte] at hT
      obtain ⟨_, _, hp, hT⟩ := step_bind hT
      cases hp
      exact ⟨_, hT⟩
  by_cases hD : decaySlots > 0
  · simp only [hD, ↓reduceIte] at h
    by_cases hDt : dt ≥ decaySlots
    · simp only [hDt, ↓reduceIte] at h
      obtain ⟨_, _, hdf, h⟩ := step_bind h
      cases hdf
      exact hTail _ h
    · simp only [hDt, ↓reduceIte] at h
      by_cases hGe : prevFlow ≥ FLOW_ZERO
      · simp only [hGe, ↓reduceIte] at h
        obtain ⟨decMag, _, hm, h⟩ := step_bind h
        rw [(ammMulDiv64Ceil_exact hm).2.2] at h
        exact hTail (FLOW_ZERO + decMag) h
      · simp only [hGe, ↓reduceIte] at h
        obtain ⟨decMag, _, hm, h⟩ := step_bind h
        rw [(ammMulDiv64Ceil_exact hm).2.2] at h
        exact hTail (FLOW_ZERO - decMag) h
  · simp only [hD, ↓reduceIte] at h
    obtain ⟨_, _, hp, h⟩ := step_bind h
    cases hp
    exact ⟨_, h⟩

private theorem peel_util_ro {β : Type} {postInv markP feedP lpEquity maxUtil nAllowed : UInt64}
    {k : Unit → SolanaM β} {s t : SvmState} {r : β}
    (h : (have jp := k
          if maxUtil > 0 then do
            let refNotP := if markP > feedP then markP else feedP
            let postNot ← mulDiv64Ceil postInv refNotP POS_SCALE
            let maxNotTotal ← mulDiv64 lpEquity maxUtil BPS_DEN
            let maxNotSlot := maxNotTotal / nAllowed
            let __r ← SolanaM.require (postNot ≤ maxNotSlot) AErr.utilCapExceeded
            jp __r
          else jp ()) s = .ok r t) :
    (0 < maxUtil →
      (postInv.toNat * max markP.toNat feedP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
        (lpEquity.toNat * maxUtil.toNat / BPS_DEN.toNat) / nAllowed.toNat) ∧
    k () s = .ok r t := by
  have hRefHiEq : (if markP > feedP then markP else feedP).toNat = max markP.toNat feedP.toNat := by
    split
    · rename_i hlt
      have := UInt64.lt_iff_toNat_lt.mp hlt
      omega
    · rename_i hnl
      have : ¬ feedP.toNat < markP.toNat := fun hc => hnl (UInt64.lt_iff_toNat_lt.mpr hc)
      omega
  by_cases hPos : maxUtil > 0
  · simp only [hPos, ↓reduceIte] at h
    obtain ⟨postNot, _, hPN, h⟩ := step_bind h
    obtain ⟨_, hPNNat, hSPN⟩ := ammMulDiv64Ceil_exact hPN
    rw [hSPN] at h
    obtain ⟨maxNotTotal, _, hMNT, h⟩ := step_bind h
    obtain ⟨_, hMNTNat, hSMNT⟩ := (mulDiv64_ok_iff ..).mp hMNT
    rw [hSMNT] at h
    obtain ⟨_, _, hRU, h⟩ := step_bind h
    have hULe : postNot.toNat ≤ (maxNotTotal / nAllowed).toNat :=
      UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRU).1)
    rw [ReadOnly.require _ _ hRU] at h
    rw [UInt64.toNat_div, hMNTNat, hPNNat, hRefHiEq] at hULe
    exact ⟨fun _ => hULe, h⟩
  · simp only [hPos, ↓reduceIte] at h
    exact ⟨fun hc => absurd hc hPos, h⟩

private theorem peel_inc_edge {β : Type} {d sPtr fData : Ptr}
    {ammInv maxInv maxSkew postInv mSlot nAllowed lpEquity decaySlots curVol curFlow markP feedP : UInt64}
    {isBuying : Bool} {k : UInt64 → SolanaM β} {s t : SvmState} {r : β}
    (h : (do
      let effInvI := if ammInv < maxInv then ammInv else maxInv
      let rawSkew ← mulDiv64 effInvI maxSkew maxInv
      let skewBps := if rawSkew < maxSkew then rawSkew else maxSkew
      let baseSp ← loadU64 d AmmOff.baseSpreadBps
      let impBps ← loadU64 d AmmOff.impactBps
      let imp ← mulDiv64 postInv impBps maxInv
      let quadBps := (← loadU16 d AmmOff.quadImpactBps).toUInt64
      let quadImp ←
        if quadBps > 0 then do
          let uRaw ← mulDiv64 postInv BPS_DEN maxInv
          let u := if uRaw < BPS_DEN then uRaw else BPS_DEN
          let uSq ← mulDiv64 u u BPS_DEN
          mulDiv64 uSq quadBps BPS_DEN
        else pure 0
      let crossMax := (← loadU16 d AmmOff.crossBetaBps).toUInt64
      let grp ← loadU8 sPtr AmmSlotOff.corrGroup
      let adjBase ←
        if (decide (crossMax > 0) && grp != 0 && decide (lpEquity > 0)) = true then do
          let grpL ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_LONG 0 0
          let grpS ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_SHORT 0 0
          if grpL != grpS then do
            let netMm := if grpL > grpS then grpL - grpS else grpS - grpL
            let refMm := if lpEquity ≥ 20 then lpEquity / 20 else 1
            let rawC ← mulDiv64 netMm crossMax refMm
            let cBps := if rawC < crossMax then rawC else crossMax
            let grpIsLong := decide (grpL > grpS)
            let isCrossHedge := isBuying && grpIsLong || !isBuying && !grpIsLong
            if isCrossHedge = true then pure (if baseSp > cBps then baseSp - cBps else 0)
            else checkedAdd64 baseSp cBps
          else pure baseSp
        else pure baseSp
      let toxMax := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
      let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
      let volPad ←
        if (decide (decaySlots > 0) && decide (volMult > 0) && decide (curVol > 0)) = true then do
          let vp ← mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
          pure (if (decide (toxMax > 0) && decide (vp > toxMax)) = true then toxMax else vp)
        else pure 0
      let toxicPad ←
        if (decide (decaySlots > 0) && decide (toxMax > 0)) = true then do
          let hitMag :=
            if isBuying = true then if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0
            else if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0
          let tp ← mulDiv64 hitMag toxMax FLOW_ZERO
          pure (if tp < toxMax then tp else toxMax)
        else pure 0
      let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
      let basisPad ←
        if (decide (basMult > 0) && decide (feedP > 0)) = true then do
          let gap := if markP > feedP then markP - feedP else feedP - markP
          let bBps ← mulDiv64 gap BPS_DEN feedP
          let bp ← mulDiv64 bBps basMult BPS_DEN
          pure (if bp < BPS_DEN then bp else BPS_DEN)
        else pure 0
      let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
      let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
      let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
      let edgeBps ← checkedAdd64 edge0 edge1
      k edgeBps) s = .ok r t) :
    ∃ edgeBps sE, k edgeBps sE = .ok r t := by
  have hAfterBasis : ∀ (adjBase skewBps imp quadImp volPad toxicPad basisPad : UInt64) (s0 : SvmState),
      (do
        let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
        let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
        let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
        let edgeBps ← checkedAdd64 edge0 edge1
        k edgeBps) s0 = .ok r t → ∃ edgeBps sE, k edgeBps sE = .ok r t := by
    intro _ _ _ _ _ _ _ s0 h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨_, _, _, h0⟩ := step_bind h0
    obtain ⟨edgeBps, sE, _, h0⟩ := step_bind h0
    exact ⟨edgeBps, sE, h0⟩
  have hAfterTox : ∀ (adjBase skewBps imp quadImp volPad toxicPad : UInt64) (s0 : SvmState),
      (do
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if (decide (basMult > 0) && decide (feedP > 0)) = true then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← mulDiv64 gap BPS_DEN feedP
            let bp ← mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
        let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
        let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
        let edgeBps ← checkedAdd64 edge0 edge1
        k edgeBps) s0 = .ok r t → ∃ edgeBps sE, k edgeBps sE = .ok r t := by
    intro a sk im qi vp tp s0 h0
    obtain ⟨bm, _, _, h0⟩ := step_bind h0
    by_cases hb : (decide (bm.toUInt64 > 0) && decide (feedP > 0)) = true
    · simp only [hb, ↓reduceIte] at h0
      obtain ⟨_, _, _, h0⟩ := step_bind h0
      obtain ⟨_, _, _, h0⟩ := step_bind h0
      obtain ⟨bp, s1, _, h0⟩ := step_bind h0
      exact hAfterBasis a sk im qi vp tp bp s1 h0
    · simp only [hb] at h0
      obtain ⟨bp, s1, _, h0⟩ := step_bind h0
      exact hAfterBasis a sk im qi vp tp bp s1 h0
  have hAfterVol : ∀ (adjBase skewBps imp quadImp toxMax volPad : UInt64) (s0 : SvmState),
      (do
        let toxicPad ←
          if (decide (decaySlots > 0) && decide (toxMax > 0)) = true then do
            let hitMag :=
              if isBuying = true then if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0
              else if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0
            let tp ← mulDiv64 hitMag toxMax FLOW_ZERO
            pure (if tp < toxMax then tp else toxMax)
          else pure 0
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if (decide (basMult > 0) && decide (feedP > 0)) = true then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← mulDiv64 gap BPS_DEN feedP
            let bp ← mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
        let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
        let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
        let edgeBps ← checkedAdd64 edge0 edge1
        k edgeBps) s0 = .ok r t → ∃ edgeBps sE, k edgeBps sE = .ok r t := by
    intro a sk im qi tm vp s0 h0
    by_cases ht : (decide (decaySlots > 0) && decide (tm > 0)) = true
    · simp only [ht, ↓reduceIte] at h0
      obtain ⟨_, _, _, h0⟩ := step_bind h0
      obtain ⟨tp, s1, _, h0⟩ := step_bind h0
      exact hAfterTox a sk im qi vp tp s1 h0
    · simp only [ht] at h0
      obtain ⟨tp, s1, _, h0⟩ := step_bind h0
      exact hAfterTox a sk im qi vp tp s1 h0
  have hAfterAdj : ∀ (adjBase skewBps imp quadImp : UInt64) (s0 : SvmState),
      (do
        let toxMax := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
        let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
        let volPad ←
          if (decide (decaySlots > 0) && decide (volMult > 0) && decide (curVol > 0)) = true then do
            let vp ← mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
            pure (if (decide (toxMax > 0) && decide (vp > toxMax)) = true then toxMax else vp)
          else pure 0
        let toxicPad ←
          if (decide (decaySlots > 0) && decide (toxMax > 0)) = true then do
            let hitMag :=
              if isBuying = true then if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0
              else if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0
            let tp ← mulDiv64 hitMag toxMax FLOW_ZERO
            pure (if tp < toxMax then tp else toxMax)
          else pure 0
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if (decide (basMult > 0) && decide (feedP > 0)) = true then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← mulDiv64 gap BPS_DEN feedP
            let bp ← mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
        let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
        let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
        let edgeBps ← checkedAdd64 edge0 edge1
        k edgeBps) s0 = .ok r t → ∃ edgeBps sE, k edgeBps sE = .ok r t := by
    intro a sk im qi s0 h0
    obtain ⟨tm, _, _, h0⟩ := step_bind h0
    obtain ⟨vm, _, _, h0⟩ := step_bind h0
    by_cases hv : (decide (decaySlots > 0) && decide (vm.toUInt64 > 0) && decide (curVol > 0)) = true
    · simp only [hv, ↓reduceIte] at h0
      obtain ⟨_, _, _, h0⟩ := step_bind h0
      obtain ⟨vp, s1, _, h0⟩ := step_bind h0
      exact hAfterVol a sk im qi tm.toUInt64 vp s1 h0
    · simp only [hv] at h0
      obtain ⟨vp, s1, _, h0⟩ := step_bind h0
      exact hAfterVol a sk im qi tm.toUInt64 vp s1 h0
  have hAfterQuad : ∀ (baseSp skewBps imp quadImp : UInt64) (s0 : SvmState),
      (do
        let crossMax := (← loadU16 d AmmOff.crossBetaBps).toUInt64
        let grp ← loadU8 sPtr AmmSlotOff.corrGroup
        let adjBase ←
          if (decide (crossMax > 0) && grp != 0 && decide (lpEquity > 0)) = true then do
            let grpL ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_LONG 0 0
            let grpS ← sumCorrGroupMmSideLoop d fData mSlot nAllowed grp SIDE_SHORT 0 0
            if grpL != grpS then do
              let netMm := if grpL > grpS then grpL - grpS else grpS - grpL
              let refMm := if lpEquity ≥ 20 then lpEquity / 20 else 1
              let rawC ← mulDiv64 netMm crossMax refMm
              let cBps := if rawC < crossMax then rawC else crossMax
              let grpIsLong := decide (grpL > grpS)
              let isCrossHedge := isBuying && grpIsLong || !isBuying && !grpIsLong
              if isCrossHedge = true then pure (if baseSp > cBps then baseSp - cBps else 0)
              else checkedAdd64 baseSp cBps
            else pure baseSp
          else pure baseSp
        let toxMax := (← loadU16 d AmmOff.toxicFlowMaxBps).toUInt64
        let volMult := (← loadU16 d AmmOff.volMultBps).toUInt64
        let volPad ←
          if (decide (decaySlots > 0) && decide (volMult > 0) && decide (curVol > 0)) = true then do
            let vp ← mulDiv64 curVol volMult (BPS_DEN * VOL_SUB_SCALE)
            pure (if (decide (toxMax > 0) && decide (vp > toxMax)) = true then toxMax else vp)
          else pure 0
        let toxicPad ←
          if (decide (decaySlots > 0) && decide (toxMax > 0)) = true then do
            let hitMag :=
              if isBuying = true then if curFlow > FLOW_ZERO then curFlow - FLOW_ZERO else 0
              else if curFlow < FLOW_ZERO then FLOW_ZERO - curFlow else 0
            let tp ← mulDiv64 hitMag toxMax FLOW_ZERO
            pure (if tp < toxMax then tp else toxMax)
          else pure 0
        let basMult := (← loadU16 d AmmOff.basisSurchargeBps).toUInt64
        let basisPad ←
          if (decide (basMult > 0) && decide (feedP > 0)) = true then do
            let gap := if markP > feedP then markP - feedP else feedP - markP
            let bBps ← mulDiv64 gap BPS_DEN feedP
            let bp ← mulDiv64 bBps basMult BPS_DEN
            pure (if bp < BPS_DEN then bp else BPS_DEN)
          else pure 0
        let mktFeeBps := (← loadU16 sPtr AmmSlotOff.tradeFeeBps).toUInt64
        let edge0 ← checkedAdd64 (← checkedAdd64 adjBase skewBps) (← checkedAdd64 imp quadImp)
        let edge1 ← checkedAdd64 (← checkedAdd64 volPad toxicPad) (← checkedAdd64 basisPad mktFeeBps)
        let edgeBps ← checkedAdd64 edge0 edge1
        k edgeBps) s0 = .ok r t → ∃ edgeBps sE, k edgeBps sE = .ok r t := by
    intro bSp sk im qi s0 h0
    obtain ⟨cm, _, _, h0⟩ := step_bind h0
    obtain ⟨grp, _, _, h0⟩ := step_bind h0
    by_cases hc : (decide (cm.toUInt64 > 0) && grp != 0 && decide (lpEquity > 0)) = true
    · simp only [hc, ↓reduceIte] at h0
      obtain ⟨gL, _, _, h0⟩ := step_bind h0
      obtain ⟨gS, _, _, h0⟩ := step_bind h0
      by_cases hNe : (gL != gS) = true
      · simp only [hNe, ↓reduceIte] at h0
        obtain ⟨_, _, _, h0⟩ := step_bind h0
        by_cases hCh : (isBuying && decide (gL > gS) || !isBuying && !decide (gL > gS)) = true
        · simp only [hCh, ↓reduceIte] at h0
          obtain ⟨a, s1, _, h0⟩ := step_bind h0
          exact hAfterAdj a sk im qi s1 h0
        · simp only [hCh] at h0
          obtain ⟨a, s1, _, h0⟩ := step_bind h0
          exact hAfterAdj a sk im qi s1 h0
      · simp only [hNe] at h0
        obtain ⟨a, s1, _, h0⟩ := step_bind h0
        exact hAfterAdj a sk im qi s1 h0
    · simp only [hc] at h0
      obtain ⟨a, s1, _, h0⟩ := step_bind h0
      exact hAfterAdj a sk im qi s1 h0
  obtain ⟨rSk, _, _, h⟩ := step_bind h
  obtain ⟨bSp, _, _, h⟩ := step_bind h
  obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨im, _, _, h⟩ := step_bind h
  obtain ⟨qb, _, _, h⟩ := step_bind h
  by_cases hq : qb.toUInt64 > 0
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨qi, s1, _, h⟩ := step_bind h
    exact hAfterQuad bSp _ im qi s1 h
  · simp only [hq, ↓reduceIte] at h
    obtain ⟨qi, s1, _, h⟩ := step_bind h
    exact hAfterQuad bSp _ im qi s1 h

private theorem peel_red_buy_exec {skewBps redSp refP markLo markHi : UInt64} {mode : UInt8}
    {k : UInt64 → SolanaM Unit} {s post : SvmState}
    (h : (have jp := fun (rawExec : UInt64) => do
            let execPrice ←
              if (mode == 1) = true then pure rawExec
              else do
                SolanaM.require (rawExec ≤ markHi) AErr.oracleDiverged
                pure (if rawExec < markLo then markLo else rawExec)
            k execPrice
          if skewBps ≥ redSp then do
            let reb := skewBps - redSp
            let dlt ← mulDiv64 refP reb BPS_DEN
            let v ← pure (if refP > dlt then refP - dlt else 1)
            jp v
          else do
            let net := redSp - skewBps
            let dlt ← mulDiv64Ceil refP net BPS_DEN
            let v ← checkedAdd64 refP dlt
            jp v) s = .ok () post) :
    ∃ execPrice sT,
      (mode ≠ 1 → markLo.toNat ≤ markHi.toNat →
        markLo.toNat ≤ execPrice.toNat ∧ execPrice.toNat ≤ markHi.toNat) ∧
      k execPrice sT = .ok () post := by
  have hFinish : ∀ (rawExec : UInt64) (sR : SvmState),
      (do
        let execPrice ←
          if (mode == 1) = true then pure rawExec
          else do
            SolanaM.require (rawExec ≤ markHi) AErr.oracleDiverged
            pure (if rawExec < markLo then markLo else rawExec)
        k execPrice) sR = .ok () post →
      ∃ execPrice sT,
        (mode ≠ 1 → markLo.toNat ≤ markHi.toNat →
          markLo.toNat ≤ execPrice.toNat ∧ execPrice.toNat ≤ markHi.toNat) ∧
        k execPrice sT = .ok () post := by
    intro rawExec sR hE0
    by_cases hM1 : mode = 1
    · simp only [hM1, beq_self_eq_true, ↓reduceIte] at hE0
      obtain ⟨_, _, hP, hTail⟩ := step_bind hE0
      cases hP
      exact ⟨rawExec, sR, fun hNe _ => absurd hM1 hNe, hTail⟩
    · have hM1F : (mode == 1) = false := beq_false_of_ne hM1
      simp only [hM1F, Bool.false_eq_true, ↓reduceIte] at hE0
      obtain ⟨_, _, hRHi, hE0⟩ := step_bind hE0
      have hLeHi : rawExec.toNat ≤ markHi.toNat :=
        UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRHi).1)
      rw [ReadOnly.require _ _ hRHi] at hE0
      obtain ⟨_, _, hP, hTail⟩ := step_bind hE0
      cases hP
      refine ⟨if rawExec < markLo then markLo else rawExec, sR, fun _ hLH => ?_, hTail⟩
      split
      · exact ⟨Nat.le_refl _, hLH⟩
      · rename_i hNLt
        have : ¬ rawExec.toNat < markLo.toNat := fun hc => hNLt (UInt64.lt_iff_toNat_lt.mpr hc)
        omega
  by_cases hSk : skewBps ≥ redSp
  · simp only [hSk, ↓reduceIte] at h
    obtain ⟨dlt, sR, _, h⟩ := step_bind h
    obtain ⟨v, _, hv, h⟩ := step_bind h
    cases hv
    exact hFinish _ sR h
  · simp only [hSk, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨v, sR, _, h⟩ := step_bind h
    exact hFinish v sR h

private theorem peel_red_sell_exec {skewBps redSp refP markLo markHi : UInt64} {mode : UInt8}
    {k : UInt64 → SolanaM Unit} {s post : SvmState}
    (h : (have jp := fun (rawExec : UInt64) => do
            let execPrice ←
              if (mode == 1) = true then pure rawExec
              else do
                SolanaM.require (rawExec ≥ markLo) AErr.oracleDiverged
                pure (if rawExec > markHi then markHi else rawExec)
            k execPrice
          if skewBps ≥ redSp then do
            let reb := skewBps - redSp
            let dlt ← mulDiv64 refP reb BPS_DEN
            let v ← checkedAdd64 refP dlt
            jp v
          else do
            let net := redSp - skewBps
            let dlt ← mulDiv64Ceil refP net BPS_DEN
            let v ← pure (if refP > dlt then refP - dlt else 1)
            jp v) s = .ok () post) :
    ∃ execPrice sT,
      (mode ≠ 1 → markLo.toNat ≤ markHi.toNat →
        markLo.toNat ≤ execPrice.toNat ∧ execPrice.toNat ≤ markHi.toNat) ∧
      k execPrice sT = .ok () post := by
  have hFinish : ∀ (rawExec : UInt64) (sR : SvmState),
      (do
        let execPrice ←
          if (mode == 1) = true then pure rawExec
          else do
            SolanaM.require (rawExec ≥ markLo) AErr.oracleDiverged
            pure (if rawExec > markHi then markHi else rawExec)
        k execPrice) sR = .ok () post →
      ∃ execPrice sT,
        (mode ≠ 1 → markLo.toNat ≤ markHi.toNat →
          markLo.toNat ≤ execPrice.toNat ∧ execPrice.toNat ≤ markHi.toNat) ∧
        k execPrice sT = .ok () post := by
    intro rawExec sR hE0
    by_cases hM1 : mode = 1
    · simp only [hM1, beq_self_eq_true, ↓reduceIte] at hE0
      obtain ⟨_, _, hP, hTail⟩ := step_bind hE0
      cases hP
      exact ⟨rawExec, sR, fun hNe _ => absurd hM1 hNe, hTail⟩
    · have hM1F : (mode == 1) = false := beq_false_of_ne hM1
      simp only [hM1F, Bool.false_eq_true, ↓reduceIte] at hE0
      obtain ⟨_, _, hRLo, hE0⟩ := step_bind hE0
      have hGeLo : markLo.toNat ≤ rawExec.toNat :=
        UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRLo).1)
      rw [ReadOnly.require _ _ hRLo] at hE0
      obtain ⟨_, _, hP, hTail⟩ := step_bind hE0
      cases hP
      refine ⟨if rawExec > markHi then markHi else rawExec, sR, fun _ hLH => ?_, hTail⟩
      split
      · exact ⟨hLH, Nat.le_refl _⟩
      · rename_i hNGt
        have : ¬ markHi.toNat < rawExec.toNat := fun hc => hNGt (UInt64.lt_iff_toNat_lt.mpr hc)
        omega
  by_cases hSk : skewBps ≥ redSp
  · simp only [hSk, ↓reduceIte] at h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨v, sR, _, h⟩ := step_bind h
    exact hFinish v sR h
  · simp only [hSk, ↓reduceIte] at h
    obtain ⟨dlt, sR, _, h⟩ := step_bind h
    obtain ⟨v, _, hv, h⟩ := step_bind h
    cases hv
    exact hFinish _ sR h

/-! ### 2. Core `oracleAmmQuoteBody` Risk, Freshness & Pricing Extraction -/

theorem oracleAmmQuoteBody_content_svm
    {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64}
    {mode takerIsLong isRamping : UInt8}
    {s post : SvmState}
    (hDLo : ACC_MEM_LO.toNat ≤ d.toNat) (hDHi : d.toNat + 1856 < 2 ^ 64)
    (hSLo : ACC_MEM_LO.toNat ≤ sPtr.toNat) (hSHi : sPtr.toNat + 184 < 2 ^ 64)
    (hFLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hFHi : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hFeedLo : ACC_MEM_LO.toNat ≤ feedAcc.toNat) (hFeedHi : feedAcc.toNat + 88 < 2 ^ 64)
    (hFeedDataNW : (dataPtr feedAcc).toNat + (s.readU64 (feedAcc + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMarkPos : 0 < markP)
    (hRun : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () post) :
    ∃ ammSlot : UInt64,
      findPflLegSlotLoop fData mid 0 s = .ok ammSlot s ∧
      let legPtr := fData + PflOff.headerSize + ammSlot * PflOff.legStride
      let ammSide := if ammSlot < MAX_LEGS then s.readU8 (legPtr + LegOff.side) else SIDE_FLAT
      let ammInv := if ammSlot < MAX_LEGS then s.readU64 (legPtr + LegOff.rawBasis) else 0
      let isBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let isReducing :=
        (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
        (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let maxFill := s.readU64 (sPtr + AmmSlotOff.maxFillQty)
      let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let rawFill := if maxQty < maxFill then maxQty else maxFill
      let maxMoveDelta := markP.toNat * maxMove.toNat / BPS_DEN.toNat
      let markLo := if markP.toNat > maxMoveDelta then markP.toNat - maxMoveDelta else 1
      let markHi := markP.toNat + maxMoveDelta
      let equity := (s.readU64 (fData + PflOff.capital)).toNat +
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat
      let execP := post.readU64 (d + AmmOff.quotesBase)
      let fillQ := post.readU64 (d + (AmmOff.quotesBase + 8))
      (ammSlot < MAX_LEGS → ammSide ≠ SIDE_FLAT →
        s.readU8 (legPtr + LegOff.bankruptMark) = 0 ∧
        s.readU64 (legPtr + LegOff.lastRefreshSlot) = s.slot ∧
        ((isRamping &&& 4) = 0 ∨ s.readU8 (legPtr + LegOff.postOracle) = 1)) ∧
      ∃ feedP feedC : UInt64,
        FeedQuoteSvm s (dataPtr feedAcc) (s.readU8 (sPtr + AmmSlotOff.feedType)) feedP feedC ∧
        FeedFreshSvm s (dataPtr feedAcc) (s.readU64 (feedAcc + ABI.accDataLenOffset))
          (s.readU8 (sPtr + AmmSlotOff.feedType))
          ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
          (sPtr + AmmSlotOff.feedId)
          (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp ∧
        0 < feedP ∧ feedP ≤ MAX_PRICE ∧
        feedC.toNat ≤ feedP.toNat * (s.readU64 (sPtr + AmmSlotOff.maxConfBps)).toNat / BPS_DEN.toNat ∧
        let confMult := s.readU64 (d + AmmOff.confMultBps)
        let confPad :=
          if 0 < feedC.toNat ∧ 0 < confMult.toNat then
            (feedC.toNat * confMult.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
          else 0
        let refHi := max markP.toNat feedP.toNat
        let refLo := min markP.toNat feedP.toNat
        fillQ = (if isReducing && rawFill > ammInv then ammInv else rawFill) ∧
        (mode ≠ 1 → markLo ≤ execP.toNat ∧ execP.toNat ≤ markHi) ∧
        if isReducing = true then
          (mode = 1 ∨ mode = 4) ∧ (mode = 1 ∨ (isRamping &&& 2) = 0) ∧
          0 < fillQ ∧ fillQ.toNat = min rawFill.toNat ammInv.toNat ∧ fillQ ≤ ammInv
        else
          (s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 →
            s.slot < s.readU64 (d + AmmOff.exitUnlockSlot)) ∧
          s.readU8 (d + AmmOff.paused) = 0 ∧ fillQ = rawFill ∧
          ammInv.toNat + fillQ.toNat ≤ maxInv.toNat ∧
          (0 < s.readU64 (d + AmmOff.maxUtilBps) →
            ((ammInv.toNat + fillQ.toNat) * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
              (equity * (s.readU64 (d + AmmOff.maxUtilBps)).toNat / BPS_DEN.toNat) / nAllowed.toNat) ∧
          (let fillNot := (fillQ.toNat * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat
           let linIm :=
             (fillNot * (s.readU16 (sPtr + AmmSlotOff.imBps)).toUInt64.toNat + BPS_DEN.toNat - 1) /
               BPS_DEN.toNat
           (s.readU64 (fData + PflOff.totalIm)).toNat +
             max linIm (s.readU64 (sPtr + AmmSlotOff.minMm)).toNat ≤ equity / 10) ∧
          if isBuying = true then
            refHi + confPad ≤ execP.toNat
          else
            confPad < refLo ∧ execP.toNat ≤ refLo - confPad := by
  unfold oracleAmmQuoteBody at hRun
  obtain ⟨ammSlot, s1, hSlot, hRun⟩ := step_bind hRun
  have hS1 := findPflLegSlotLoop_ro fData mid 0 ammSlot hSlot
  rw [hS1] at hSlot hRun
  have hRun := ammReadIf (a := loadU8 _ _) rfl hRun
  have hRun := ammReadIf (a := loadU64 _ _) rfl hRun
  obtain ⟨lpIm, _, hImL, hRun⟩ := step_bind hRun
  cases hImL
  obtain ⟨imBps16, _, hImB, hRun⟩ := step_bind hRun
  cases hImB
  obtain ⟨slotMinMm, _, hMinM, hRun⟩ := step_bind hRun
  cases hMinM
  obtain ⟨cap, _, hCap, hRun⟩ := step_bind hRun
  cases hCap
  obtain ⟨lmm, _, hLmm, hRun⟩ := step_bind hRun
  cases hLmm
  obtain ⟨lpEquity, s4, hEqAdd, hRun⟩ := step_bind hRun
  obtain ⟨hEqNoW, hEqVal, _, hS4⟩ := (checkedAdd64_ok_iff ..).mp hEqAdd
  rw [hS4] at hRun
  have hEqNat : lpEquity.toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by
    rw [hEqVal, u64_add_toNat_noWrap hEqNoW]
  obtain ⟨⟨curSlot, curTs⟩, sClk, hClk, hRun⟩ := step_bind hRun
  obtain ⟨hSlEq, hTsEq, _, _, hClkMem⟩ := ammGetClockSlotAndTs_spec hSpLo hSpHi hClk
  rw [hSlEq, hTsEq] at hRun
  have hRd8 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → sClk.readU8 p = s.readU8 p :=
    fun p hp => hClkMem p hp
  have hRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      sClk.readU64 p = s.readU64 p := by
    intro p hp hnw
    apply readU64_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
    exact hClkMem _ (by omega)
  have hSOff : ∀ o : UInt64, o.toNat ≤ 184 → (sPtr + o).toNat = sPtr.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  have hDOff : ∀ o : UInt64, o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat :=
    fun o ho => u64_add_toNat_noWrap (by omega)
  obtain ⟨feedType, _, hFT, hRun⟩ := step_bind hRun
  cases hFT
  obtain ⟨flags, _, hFl, hRun⟩ := step_bind hRun
  cases hFl
  obtain ⟨maxFeedAge, _, hMFA, hRun⟩ := step_bind hRun
  cases hMFA
  obtain ⟨maxConfBps, _, hMCB, hRun⟩ := step_bind hRun
  cases hMCB
  obtain ⟨⟨feedP, feedC⟩, sFeed, hFeed, hRun⟩ := step_bind hRun
  obtain ⟨hSFeed, hFPPos, hFPLe, hQuoteClk, hFreshClk⟩ := ammParseOracleFeed_fresh_and_price hFeed
  rw [hSFeed] at hRun
  obtain ⟨maxC, sMaxC, hMaxC, hRun⟩ := step_bind hRun
  obtain ⟨_, hMaxCNat, hSMaxC⟩ := (mulDiv64_ok_iff ..).mp hMaxC
  rw [hSMaxC] at hRun
  obtain ⟨_, _, hRConf, hRun⟩ := step_bind hRun
  have hConfLe : feedC.toNat ≤ maxC.toNat :=
    UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRConf).1)
  rw [ReadOnly.require _ _ hRConf] at hRun
  obtain ⟨maxFill, _, hMF, hRun⟩ := step_bind hRun
  cases hMF
  obtain ⟨maxInv, _, hMI, hRun⟩ := step_bind hRun
  cases hMI
  obtain ⟨maxSkew, _, hMS, hRun⟩ := step_bind hRun
  cases hMS
  obtain ⟨confMult, _, hCM, hRun⟩ := step_bind hRun
  cases hCM
  obtain ⟨confPad, sCP, hCP, hRun⟩ := step_jp_val hRun
  have ⟨hCPNat, hSCP⟩ :
      confPad.toNat =
        (if 0 < feedC.toNat ∧ 0 < (sClk.readU64 (d + AmmOff.confMultBps)).toNat then
          (feedC.toNat * (sClk.readU64 (d + AmmOff.confMultBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
        else 0) ∧ sCP = sClk := by
    split at hCP
    · rename_i hc
      obtain ⟨_, hq, hEq⟩ := ammMulDiv64Ceil_exact hCP
      have hc' : 0 < feedC.toNat ∧ 0 < (sClk.readU64 (d + AmmOff.confMultBps)).toNat := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨UInt64.lt_iff_toNat_lt.mp hc.1, UInt64.lt_iff_toNat_lt.mp hc.2⟩
      simp only [hc', and_self, ↓reduceIte]
      exact ⟨hq, hEq⟩
    · rename_i hc
      cases hCP
      have hc' : ¬ (0 < feedC.toNat ∧ 0 < (sClk.readU64 (d + AmmOff.confMultBps)).toNat) := by
        intro ⟨h1, h2⟩
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UInt64.lt_iff_toNat_lt.mpr h1, UInt64.lt_iff_toNat_lt.mpr h2⟩
      exact ⟨by simp [hc'], rfl⟩
  rw [hSCP] at hRun
  obtain ⟨maxMoveDelta, sMMD, hMMD, hRun⟩ := step_bind hRun
  obtain ⟨_, hMMDNat, hSMMD⟩ := (mulDiv64_ok_iff ..).mp hMMD
  rw [hSMMD] at hRun
  obtain ⟨markHi, sMHi, hMHi, hRun⟩ := step_bind hRun
  obtain ⟨hMHiNoW, hMHiVal, _, hSMHi⟩ := (checkedAdd64_ok_iff ..).mp hMHi
  rw [hSMHi] at hRun
  have hMHiNat : markHi.toNat = markP.toNat + markP.toNat * maxMove.toNat / BPS_DEN.toNat := by
    rw [hMHiVal, u64_add_toNat_noWrap hMHiNoW, hMMDNat]
  let markLo : UInt64 := if markP > maxMoveDelta then markP - maxMoveDelta else 1
  have hMLoNat : markLo.toNat =
      if markP.toNat > markP.toNat * maxMove.toNat / BPS_DEN.toNat then
        markP.toNat - markP.toNat * maxMove.toNat / BPS_DEN.toNat else 1 := by
    unfold markLo
    split
    · rename_i hgt
      have hgt' : markP.toNat > maxMoveDelta.toNat := UInt64.lt_iff_toNat_lt.mp hgt
      have hgt'' : markP.toNat > markP.toNat * maxMove.toNat / BPS_DEN.toNat := hMMDNat ▸ hgt'
      simp only [hgt'', ↓reduceIte]
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hMMDNat]
    · rename_i hle
      have hle' : ¬ markP.toNat > markP.toNat * maxMove.toNat / BPS_DEN.toNat :=
        fun h => hle (UInt64.lt_iff_toNat_lt.mpr (hMMDNat.symm ▸ h))
      simp only [hle', ↓reduceIte]
      rfl
  obtain ⟨decay16, _, hDec, hRun⟩ := step_bind hRun
  cases hDec
  obtain ⟨prevP, _, hPP, hRun⟩ := step_bind hRun
  cases hPP
  obtain ⟨hLegFresh, hRun⟩ := peel_legFresh_ro hRun
  obtain ⟨prevSlot, _, hPS, hRun⟩ := step_bind hRun
  cases hPS
  obtain ⟨prevVol, _, hPV, hRun⟩ := step_bind hRun
  cases hPV
  obtain ⟨prevFlow0, _, hPF, hRun⟩ := step_bind hRun
  cases hPF
  obtain ⟨prevInv, _, hPI, hRun⟩ := step_bind hRun
  cases hPI
  obtain ⟨prevSide, _, hPSd, hRun⟩ := step_bind hRun
  cases hPSd
  obtain ⟨curVol, hRun⟩ := peel_curVol_ro hRun
  obtain ⟨curFlow, hRun⟩ := peel_curFlow_ro hRun
  have hS8 : ∀ o : UInt64, o.toNat < 184 → sClk.readU8 (sPtr + o) = s.readU8 (sPtr + o) :=
    fun o ho => hRd8 _ (by
      rw [hSOff o (by omega)]
      omega)
  have hS64 : ∀ o : UInt64, o.toNat + 8 ≤ 184 → sClk.readU64 (sPtr + o) = s.readU64 (sPtr + o) :=
    fun o ho => hRd64 _ (by
      rw [hSOff o (by omega)]
      omega) (by
      rw [hSOff o (by omega)]
      omega)
  have hD8 : ∀ o : UInt64, o.toNat < 1856 → sClk.readU8 (d + o) = s.readU8 (d + o) :=
    fun o ho => hRd8 _ (by
      rw [hDOff o (by omega)]
      omega)
  have hD64 : ∀ o : UInt64, o.toNat + 8 ≤ 1856 → sClk.readU64 (d + o) = s.readU64 (d + o) :=
    fun o ho => hRd64 _ (by
      rw [hDOff o (by omega)]
      omega) (by
      rw [hDOff o (by omega)]
      omega)
  have hFeedTypeEq := hS8 AmmSlotOff.feedType (by decide)
  have hFlagsEq := hS8 AmmSlotOff.flags (by decide)
  have hMFAEq := hS64 AmmSlotOff.maxFeedAge (by decide)
  have hMCBEq := hS64 AmmSlotOff.maxConfBps (by decide)
  have hMFEq := hS64 AmmSlotOff.maxFillQty (by decide)
  have hMIEq := hS64 AmmSlotOff.maxInvQty (by decide)
  have hCMEq := hD64 AmmOff.confMultBps (by decide)
  have hFreshS : FeedFreshSvm s (dataPtr feedAcc) (s.readU64 (feedAcc + ABI.accDataLenOffset))
      (s.readU8 (sPtr + AmmSlotOff.feedType))
      ((s.readU8 (sPtr + AmmSlotOff.flags) &&& 1) != 0)
      (sPtr + AmmSlotOff.feedId)
      (s.readU64 (sPtr + AmmSlotOff.maxFeedAge)) s.slot s.unixTimestamp := by
    rw [hFeedTypeEq, hFlagsEq, hMFAEq] at hFreshClk
    have hDL0 : sClk.readU64 (feedAcc + ABI.accDataLenOffset) =
        s.readU64 (feedAcc + ABI.accDataLenOffset) := by
      have hO : (feedAcc + ABI.accDataLenOffset).toNat = feedAcc.toNat + 80 := by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact hRd64 _ (by omega) (by omega)
    rw [hDL0] at hFreshClk
    have hFDLo : ACC_MEM_LO.toNat ≤ (dataPtr feedAcc).toNat := by
      change ACC_MEM_LO.toNat ≤ (feedAcc + 88).toNat
      have : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
      omega
    have hFidO : (sPtr + AmmSlotOff.feedId).toNat = sPtr.toNat + 104 :=
      hSOff AmmSlotOff.feedId (by decide)
    exact feedFreshSvm_of_accMemEq hClkMem hFDLo hFeedDataNW (by omega) (by omega) hFreshClk
  have hQuoteS : FeedQuoteSvm s (dataPtr feedAcc) (s.readU8 (sPtr + AmmSlotOff.feedType))
      feedP feedC := by
    rw [hFeedTypeEq] at hQuoteClk
    have hFDLo : ACC_MEM_LO.toNat ≤ (dataPtr feedAcc).toNat := by
      change ACC_MEM_LO.toNat ≤ (feedAcc + 88).toNat
      have : (88 : UInt64).toNat = 88 := rfl
      rw [u64_add_toNat_noWrap (by omega), this]
      omega
    exact feedQuoteSvm_of_accMemEq hClkMem hFDLo hFeedDataNW hFreshS hQuoteClk
  have hMLoLeMark : markLo.toNat ≤ markP.toNat := by
    have hMp := UInt64.lt_iff_toNat_lt.mp hMarkPos
    rw [hMLoNat]
    split
    · omega
    · omega
  have hMarkLeMHi : markP.toNat ≤ markHi.toNat := by omega
  have hRefHiEq : (if markP > feedP then markP else feedP).toNat = max markP.toNat feedP.toNat := by
    split
    · rename_i h
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rename_i h
      have : ¬ feedP.toNat < markP.toNat := fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
      omega
  have hRefLoEq : (if markP < feedP then markP else feedP).toNat = min markP.toNat feedP.toNat := by
    split
    · rename_i h
      have := UInt64.lt_iff_toNat_lt.mp h
      omega
    · rename_i h
      have : ¬ markP.toNat < feedP.toNat := fun hc => h (UInt64.lt_iff_toNat_lt.mpr hc)
      omega
  rw [hCMEq] at hCPNat
  have hBranch :
      let rawFill := if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
        else s.readU64 (sPtr + AmmSlotOff.maxFillQty)
      let ammSide := if ammSlot < MAX_LEGS then
        s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side) else SIDE_FLAT
      let ammInv := if ammSlot < MAX_LEGS then
        s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0
      let isBuying := (mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)
      let isReducing :=
        (isBuying && ammSide == SIDE_LONG && ammInv > 0) ||
        (!isBuying && ammSide == SIDE_SHORT && ammInv > 0)
      let fillQ := post.readU64 (d + (AmmOff.quotesBase + 8))
      let execP := post.readU64 (d + AmmOff.quotesBase)
      let refHi := max markP.toNat feedP.toNat
      let refLo := min markP.toNat feedP.toNat
      let confPadN :=
        if 0 < feedC.toNat ∧ 0 < (s.readU64 (d + AmmOff.confMultBps)).toNat then
          (feedC.toNat * (s.readU64 (d + AmmOff.confMultBps)).toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat
        else 0
      fillQ = (if isReducing && rawFill > ammInv then ammInv else rawFill) ∧
      (mode ≠ 1 → markLo.toNat ≤ execP.toNat ∧ execP.toNat ≤ markHi.toNat) ∧
      if isReducing = true then
        (mode = 1 ∨ mode = 4) ∧ (mode = 1 ∨ (isRamping &&& 2) = 0) ∧
        0 < fillQ ∧ fillQ.toNat = min rawFill.toNat ammInv.toNat ∧ fillQ ≤ ammInv
      else
        (s.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 →
          s.slot < s.readU64 (d + AmmOff.exitUnlockSlot)) ∧
        s.readU8 (d + AmmOff.paused) = 0 ∧ fillQ = rawFill ∧
        ammInv.toNat + fillQ.toNat ≤ (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat ∧
        (0 < s.readU64 (d + AmmOff.maxUtilBps) →
          ((ammInv.toNat + fillQ.toNat) * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤
            (lpEquity.toNat * (s.readU64 (d + AmmOff.maxUtilBps)).toNat / BPS_DEN.toNat) / nAllowed.toNat) ∧
        (let fillNot := (fillQ.toNat * refHi + POS_SCALE.toNat - 1) / POS_SCALE.toNat
         let linIm :=
           (fillNot * (s.readU16 (sPtr + AmmSlotOff.imBps)).toUInt64.toNat + BPS_DEN.toNat - 1) /
             BPS_DEN.toNat
         (s.readU64 (fData + PflOff.totalIm)).toNat +
           max linIm (s.readU64 (sPtr + AmmSlotOff.minMm)).toNat ≤ lpEquity.toNat / 10) ∧
        if isBuying = true then
          refHi + confPadN ≤ execP.toNat
        else
          confPadN < refLo ∧ execP.toNat ≤ refLo - confPadN := by
    dsimp only
    by_cases hRed : (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) &&
        (if ammSlot < MAX_LEGS then
          s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
          else SIDE_FLAT) == SIDE_LONG &&
        (if ammSlot < MAX_LEGS then
          s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) > 0 ||
        !((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) &&
        (if ammSlot < MAX_LEGS then
          s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
          else SIDE_FLAT) == SIDE_SHORT &&
        (if ammSlot < MAX_LEGS then
          s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) > 0) = true
    · simp only [hRed, ↓reduceIte] at hRun ⊢
      have hExec := hRun
      obtain ⟨_, _, hRM, hExec⟩ := step_bind hExec
      have hMode14 : mode = 1 ∨ mode = 4 := by
        have hb := (ammRequireOk hRM).1
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        exact hb
      rw [ReadOnly.require _ _ hRM] at hExec
      obtain ⟨_, _, hRR, hExec⟩ := step_bind hExec
      have hRamp : mode = 1 ∨ (isRamping &&& 2) = 0 := by
        have hb := (ammRequireOk hRR).1
        simp only [Bool.or_eq_true, beq_iff_eq] at hb
        exact hb
      rw [ReadOnly.require _ _ hRR] at hExec
      obtain ⟨_, _, hRQ, hExec⟩ := step_bind hExec
      have hFQPos : 0 < (if (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
              else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty)) >
              (if ammSlot < MAX_LEGS then
                s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
            then (if ammSlot < MAX_LEGS then
                s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
            else (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
              else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty))) := by
        have hb := (ammRequireOk hRQ).1
        simpa [hRed, decide_eq_true_eq] using hb
      rw [ReadOnly.require _ _ hRQ] at hExec
      obtain ⟨_, _, _, hExec⟩ := step_bind hExec
      obtain ⟨_, _, _, hExec⟩ := step_bind hExec
      have hExecDone :
          post.readU64 (d + (AmmOff.quotesBase + 8)) =
            (if (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
                else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty)) >
                (if ammSlot < MAX_LEGS then
                  s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
              then (if ammSlot < MAX_LEGS then
                  s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
              else (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
                else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty))) ∧
          (mode ≠ 1 → markLo.toNat ≤ (post.readU64 (d + AmmOff.quotesBase)).toNat ∧
            (post.readU64 (d + AmmOff.quotesBase)).toNat ≤ markHi.toNat) := by
        by_cases hBuy : ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = true
        · simp only [hBuy, ↓reduceIte] at hExec
          obtain ⟨_, _, _, hExec⟩ := step_bind hExec
          obtain ⟨execPrice, sT, hBand, hTail⟩ := peel_red_buy_exec hExec
          have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
          simp only [Bool.true_and, decide_eq_true_eq] at hF
          exact ⟨hF, fun hNe => by
            rw [hE]
            exact hBand hNe (Nat.le_trans hMLoLeMark hMarkLeMHi)⟩
        · simp only [hBuy] at hExec
          obtain ⟨execPrice, sT, hBand, hTail⟩ := peel_red_sell_exec hExec
          have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
          simp only [Bool.true_and, decide_eq_true_eq] at hF
          exact ⟨hF, fun hNe => by
            rw [hE]
            exact hBand hNe (Nat.le_trans hMLoLeMark hMarkLeMHi)⟩
      rw [hMFEq] at hFQPos hExecDone
      refine ⟨by simpa [hRed] using hExecDone.1, hExecDone.2, hMode14, hRamp,
        hExecDone.1.symm ▸ hFQPos, ?_, ?_⟩
      · rw [hExecDone.1]
        by_cases hgt :
            (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
              else s.readU64 (sPtr + AmmSlotOff.maxFillQty)) >
            (if ammSlot < MAX_LEGS then
              s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
        · simp only [hgt, ↓reduceIte]
          have := UInt64.lt_iff_toNat_lt.mp hgt
          omega
        · simp only [hgt, ↓reduceIte]
          have : ¬ (if ammSlot < MAX_LEGS then
              s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0).toNat <
              (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
                else s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat :=
            fun hc => hgt (UInt64.lt_iff_toNat_lt.mpr hc)
          omega
      · rw [hExecDone.1]
        by_cases hgt :
            (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
              else s.readU64 (sPtr + AmmSlotOff.maxFillQty)) >
            (if ammSlot < MAX_LEGS then
              s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0)
        · simp only [hgt, ↓reduceIte]
          exact UInt64.le_refl _
        · simp only [hgt, ↓reduceIte]
          exact UInt64.le_iff_toNat_le.mpr (by
            have : ¬ (if ammSlot < MAX_LEGS then
                s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0).toNat <
                (if maxQty < s.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
                  else s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat :=
              fun hc => hgt (UInt64.lt_iff_toNat_lt.mpr hc)
            omega)
    · have hRedF : (((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) &&
          (if ammSlot < MAX_LEGS then
            s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
            else SIDE_FLAT) == SIDE_LONG &&
          (if ammSlot < MAX_LEGS then
            s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) > 0 ||
          !((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) &&
          (if ammSlot < MAX_LEGS then
            s.readU8 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.side)
            else SIDE_FLAT) == SIDE_SHORT &&
          (if ammSlot < MAX_LEGS then
            s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0) > 0) = false :=
        Bool.eq_false_iff.mpr hRed
      simp only [hRedF, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hRun ⊢
      have hExec := hRun
      obtain ⟨_, sEx1, hExit, hExec⟩ := step_bind hExec
      have ⟨hExitOk, hSEx1⟩ :
          (sClk.readU64 (d + AmmOff.exitRequestSlot) ≠ 0 →
            s.slot < sClk.readU64 (d + AmmOff.exitUnlockSlot)) ∧ sEx1 = sClk := by
        unfold requireAmmExitOpen at hExit
        obtain ⟨_, _, hL1, hExit⟩ := step_bind hExit
        cases hL1
        split at hExit
        · obtain ⟨_, _, hL2, hExit⟩ := step_bind hExit
          cases hL2
          have hLt : s.slot < sClk.readU64 (d + AmmOff.exitUnlockSlot) := by
            simpa [decide_eq_true_eq] using (ammRequireOk hExit).1
          exact ⟨fun _ => hLt, ReadOnly.require _ _ hExit⟩
        · rename_i hEq
          cases hExit
          have hZ : sClk.readU64 (d + AmmOff.exitRequestSlot) = 0 := by
            simpa [bne_iff_ne] using hEq
          exact ⟨fun hc => absurd hZ hc, rfl⟩
      rw [hSEx1] at hExec
      obtain ⟨_, _, hLPau, hExec⟩ := step_bind hExec
      cases hLPau
      obtain ⟨_, _, hRPau, hExec⟩ := step_bind hExec
      have hPau0 : sClk.readU8 (d + AmmOff.paused) = 0 := by
        simpa [beq_iff_eq] using (ammRequireOk hRPau).1
      rw [ReadOnly.require _ _ hRPau] at hExec
      obtain ⟨postInv, sPI, hPIAdd, hExec⟩ := step_bind hExec
      obtain ⟨hPINoW, hPIVal, _, hSPI⟩ := (checkedAdd64_ok_iff ..).mp hPIAdd
      rw [hSPI] at hExec
      have hPINat : postInv.toNat =
          (if ammSlot < MAX_LEGS then
            s.readU64 (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.rawBasis) else 0).toNat +
          (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
            else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat := by
        rw [hPIVal, u64_add_toNat_noWrap hPINoW]
      obtain ⟨_, _, hRInv, hExec⟩ := step_bind hExec
      have hInvLe : postInv.toNat ≤ (sClk.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat :=
        UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRInv).1)
      rw [ReadOnly.require _ _ hRInv] at hExec
      obtain ⟨maxUtil, _, hMU, hExec⟩ := step_bind hExec
      cases hMU
      obtain ⟨hUtilOk, hExec⟩ := peel_util_ro hExec
      obtain ⟨_, sIm, hImCap, hExec⟩ := step_bind hExec
      have ⟨hImOk, hSIm⟩ :
          (let fillNot :=
             ((if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
               else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat *
               max markP.toNat feedP.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat
           let linIm :=
             (fillNot * (s.readU16 (sPtr + AmmSlotOff.imBps)).toUInt64.toNat + BPS_DEN.toNat - 1) /
               BPS_DEN.toNat
           (s.readU64 (fData + PflOff.totalIm)).toNat +
             max linIm (s.readU64 (sPtr + AmmSlotOff.minMm)).toNat ≤ lpEquity.toNat / 10) ∧
          sIm = sClk := by
        unfold requireAmmImEntryCap at hImCap
        obtain ⟨fillNot, _, hFN, hImCap⟩ := step_bind hImCap
        obtain ⟨_, hFNNat, hSFN⟩ := ammMulDiv64Ceil_exact hFN
        rw [hSFN] at hImCap
        obtain ⟨linIm, _, hLI, hImCap⟩ := step_bind hImCap
        obtain ⟨_, hLINat, hSLI⟩ := ammMulDiv64Ceil_exact hLI
        rw [hSLI] at hImCap
        obtain ⟨newIm, _, hNI, hImCap⟩ := step_bind hImCap
        obtain ⟨hNINoW, hNIVal, _, hSNI⟩ := (checkedAdd64_ok_iff ..).mp hNI
        rw [hSNI] at hImCap
        have hILe : newIm.toNat ≤ (lpEquity / 10).toNat :=
          UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hImCap).1)
        have h10 : (10 : UInt64).toNat = 10 := rfl
        rw [UInt64.toNat_div, h10, hNIVal, u64_add_toNat_noWrap hNINoW] at hILe
        have hMaxIm : (if linIm < s.readU64 (sPtr + AmmSlotOff.minMm) then
            s.readU64 (sPtr + AmmSlotOff.minMm) else linIm).toNat =
            max linIm.toNat (s.readU64 (sPtr + AmmSlotOff.minMm)).toNat := by
          split
          · rename_i hlt
            have := UInt64.lt_iff_toNat_lt.mp hlt
            omega
          · rename_i hnl
            have : ¬ linIm.toNat < (s.readU64 (sPtr + AmmSlotOff.minMm)).toNat :=
              fun hc => hnl (UInt64.lt_iff_toNat_lt.mpr hc)
            omega
        rw [hMaxIm, hLINat, hFNNat, hRefHiEq] at hILe
        exact ⟨hILe, ReadOnly.require _ _ hImCap⟩
      rw [hSIm] at hExec
      obtain ⟨edgeBps, sE, hExec⟩ := peel_inc_edge hExec
      have hPriceFacts :
          post.readU64 (d + (AmmOff.quotesBase + 8)) =
            (if maxQty < sClk.readU64 (sPtr + AmmSlotOff.maxFillQty) then maxQty
              else sClk.readU64 (sPtr + AmmSlotOff.maxFillQty)) ∧
          (mode ≠ 1 → markLo.toNat ≤ (post.readU64 (d + AmmOff.quotesBase)).toNat ∧
            (post.readU64 (d + AmmOff.quotesBase)).toNat ≤ markHi.toNat) ∧
          if ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = true then
            max markP.toNat feedP.toNat + confPad.toNat ≤ (post.readU64 (d + AmmOff.quotesBase)).toNat
          else
            confPad.toNat < min markP.toNat feedP.toNat ∧
            (post.readU64 (d + AmmOff.quotesBase)).toNat ≤ min markP.toNat feedP.toNat - confPad.toNat := by
        by_cases hBuy : ((mode != 1 && takerIsLong != 0) || (mode == 1 && takerIsLong == 0)) = true
        · simp only [hBuy, ↓reduceIte] at hExec ⊢
          obtain ⟨refP, _, hRefAdd, hExec⟩ := step_bind hExec
          obtain ⟨hRefNoW, hRefVal, _, _⟩ := (checkedAdd64_ok_iff ..).mp hRefAdd
          have hRefNat : refP.toNat = max markP.toNat feedP.toNat + confPad.toNat := by
            rw [hRefVal, u64_add_toNat_noWrap hRefNoW, hRefHiEq]
          obtain ⟨dlt, _, _, hExec⟩ := step_bind hExec
          obtain ⟨ask, _, hAskAdd, hExec⟩ := step_bind hExec
          obtain ⟨hAskNoW, hAskVal, _, _⟩ := (checkedAdd64_ok_iff ..).mp hAskAdd
          have hAskNat : ask.toNat = refP.toNat + dlt.toNat := by
            rw [hAskVal, u64_add_toNat_noWrap hAskNoW]
          by_cases hMNe : (mode != 1) = true
          · simp only [hMNe, ↓reduceIte] at hExec
            obtain ⟨_, _, hBandReq, hExec⟩ := step_bind hExec
            have hLeHi : ask.toNat ≤ markHi.toNat :=
              UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hBandReq).1)
            rw [ReadOnly.require _ _ hBandReq] at hExec
            obtain ⟨_, _, hP, hTail⟩ := step_bind hExec
            cases hP
            have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
            rw [hE]
            exact ⟨hF, fun _ => ⟨by omega, hLeHi⟩, by omega⟩
          · simp only [hMNe] at hExec
            obtain ⟨_, _, hP, hTail⟩ := step_bind hExec
            cases hP
            have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
            have hM1 : mode = 1 := by simpa [bne_iff_ne] using hMNe
            rw [hE]
            exact ⟨hF, fun hNe => absurd hM1 hNe, by omega⟩
        · simp only [hBuy] at hExec ⊢
          obtain ⟨_, _, hRLo, hExec⟩ := step_bind hExec
          have hConfLt : confPad.toNat < min markP.toNat feedP.toNat := by
            have := UInt64.lt_iff_toNat_lt.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRLo).1)
            rwa [hRefLoEq] at this
          obtain ⟨dlt, _, _, hExec⟩ := step_bind hExec
          obtain ⟨_, _, hRDlt, hExec⟩ := step_bind hExec
          have hDltLt : dlt.toNat < (if markP < feedP then markP else feedP).toNat - confPad.toNat := by
            have h1 := UInt64.lt_iff_toNat_lt.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hRDlt).1)
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
              rw [hRefLoEq]
              omega))] at h1
            exact h1
          have hBidNat : (((if markP < feedP then markP else feedP) - confPad) - dlt).toNat =
              min markP.toNat feedP.toNat - confPad.toNat - dlt.toNat := by
            have hSub1 : ((if markP < feedP then markP else feedP) - confPad).toNat =
                min markP.toNat feedP.toNat - confPad.toNat := by
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
                rw [hRefLoEq]
                omega)), hRefLoEq]
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
              rw [hSub1, ← hRefLoEq]
              omega)), hSub1]
          by_cases hMNe : (mode != 1) = true
          · simp only [hMNe, ↓reduceIte] at hExec
            obtain ⟨_, _, hBandReq, hExec⟩ := step_bind hExec
            have hGeLo : markLo.toNat ≤ (((if markP < feedP then markP else feedP) - confPad) - dlt).toNat :=
              UInt64.le_iff_toNat_le.mp (by simpa [decide_eq_true_eq] using (ammRequireOk hBandReq).1)
            rw [ReadOnly.require _ _ hBandReq] at hExec
            obtain ⟨_, _, hP, hTail⟩ := step_bind hExec
            cases hP
            have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
            rw [hE]
            exact ⟨hF, fun _ => ⟨hGeLo, by omega⟩, hConfLt, by omega⟩
          · simp only [hMNe] at hExec
            obtain ⟨_, _, hP, hTail⟩ := step_bind hExec
            cases hP
            have ⟨hE, hF⟩ := ammQuoteTail_exec_fill hDHi hTail
            have hM1 : mode = 1 := by simpa [bne_iff_ne] using hMNe
            rw [hE]
            exact ⟨hF, fun hNe => absurd hM1 hNe, hConfLt, by omega⟩
      have hExitReqEq := hD64 AmmOff.exitRequestSlot (by decide)
      have hExitUnlEq := hD64 AmmOff.exitUnlockSlot (by decide)
      have hPauEq := hD8 AmmOff.paused (by decide)
      have hMUEq := hD64 AmmOff.maxUtilBps (by decide)
      rw [hExitReqEq, hExitUnlEq] at hExitOk
      rw [hPauEq] at hPau0
      rw [hMFEq] at hPINat hImOk hPriceFacts
      rw [hMIEq] at hInvLe
      rw [hMUEq, hPINat] at hUtilOk
      rw [hCPNat] at hPriceFacts
      refine ⟨hPriceFacts.1, hPriceFacts.2.1, hExitOk, hPau0, hPriceFacts.1,
        by
          rw [hPriceFacts.1]
          omega,
        by
          intro hPos
          rw [hPriceFacts.1]
          exact hUtilOk hPos,
        by
          rw [hPriceFacts.1]
          exact hImOk,
        hPriceFacts.2.2⟩
  refine ⟨ammSlot, hSlot, ?_, feedP, feedC, hQuoteS, hFreshS, hFPPos, hFPLe, ?_, ?_, ?_, ?_⟩
  · intro hLt hNe
    have ⟨h1, h2, h3⟩ := hLegFresh hLt hNe
    have hLegOff : (fData + PflOff.headerSize + ammSlot * PflOff.legStride).toNat =
        fData.toNat + 144 + ammSlot.toNat * 104 := by
      have hLt8 : ammSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt
      have h144 : PflOff.headerSize.toNat = 144 := rfl
      have h104 : PflOff.legStride.toNat = 104 := rfl
      have hPfl : PflOff.size.toNat = 976 := rfl
      have h1' : (fData + PflOff.headerSize).toNat = fData.toNat + 144 := by
        rw [u64_add_toNat_noWrap (by omega), h144]
      have hM : (ammSlot * PflOff.legStride).toNat = ammSlot.toNat * 104 := by
        rw [UInt64.toNat_mul, h104, Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), h1', hM]
    have hPfl : PflOff.size.toNat = 976 := rfl
    have hLt8 : ammSlot.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hLt
    have hBM : LegOff.bankruptMark.toNat = 2 := rfl
    have hLR : LegOff.lastRefreshSlot.toNat = 88 := rfl
    have hPOo : LegOff.postOracle.toNat = 3 := rfl
    have hB : (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.bankruptMark).toNat =
        fData.toNat + 144 + ammSlot.toNat * 104 + 2 := by
      rw [u64_add_toNat_noWrap (by omega), hLegOff, hBM]
    have hR : (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.lastRefreshSlot).toNat =
        fData.toNat + 144 + ammSlot.toNat * 104 + 88 := by
      rw [u64_add_toNat_noWrap (by omega), hLegOff, hLR]
    have hPO : (fData + PflOff.headerSize + ammSlot * PflOff.legStride + LegOff.postOracle).toNat =
        fData.toNat + 144 + ammSlot.toNat * 104 + 3 := by
      rw [u64_add_toNat_noWrap (by omega), hLegOff, hPOo]
    rw [hRd8 _ (by omega)] at h1
    rw [hRd64 _ (by omega) (by omega)] at h2
    rw [hRd8 _ (by omega)] at h3
    exact ⟨h1, h2, h3⟩
  · rw [hMaxCNat, hMCBEq] at hConfLe
    exact hConfLe
  · exact hBranch.1
  · rw [← hMLoNat, ← hMHiNat]
    exact hBranch.2.1
  · rw [← hEqNat]
    exact hBranch.2.2

end Percolator.Matchers.Proofs
