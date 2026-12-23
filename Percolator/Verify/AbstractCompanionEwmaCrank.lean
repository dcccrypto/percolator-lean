import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedEwmaAndOcoSpecs
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompanionEwmaCrank
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator EwmaOracle EwoOff MktOff OracleAdapter
open TypedEwmaAndOcoSpecs TypedCompanionStrengthened
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)

theorem ewmaAfterHoursPrice_exact {mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 16 ≤ s.stackSp.toNat)
    (h : ewmaAfterHoursPrice mark last now move maxStep premium decay horizon s = .ok price t) :
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    0 < horizon.toNat ∧ price = if premium > PREM_ZERO then if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
    else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN := by
  unfold ewmaAfterHoursPrice at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split
      all_goals u64_arith
    simp only [TypedOracleAmmSpecs.minWord, el] at hmulDiv_2 hmulDiv_2_1
    refine ⟨hmulDiv_1_1, ?_⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret]
    simp only [hc, ↓reduceIte]

/-- Exact arithmetic specification of `ewmaAfterHoursBanded`. -/
theorem ewmaAfterHoursBanded_exact {d mark last now move maxStep premium decay horizon price : UInt64}
    {s t : SvmState} (room : 24 ≤ s.stackSp.toNat)
    (hBps : (d + EwoOff.ahBandBps).toNat + 2 ≤ 2 ^ 64)
    (hLive : (d + EwoOff.lastLivePrice).toNat + 8 ≤ 2 ^ 64)
    (hDisj1 : s.stackSp.toNat ≤ (d + EwoOff.ahBandBps).toNat)
    (hDisj2 : s.stackSp.toNat ≤ (d + EwoOff.lastLivePrice).toNat)
    (h : ewmaAfterHoursBanded d mark last now move maxStep premium decay horizon s = .ok price t) :
    let up := decide (premium > PREM_ZERO)
    let mag := if premium > PREM_ZERO then premium - PREM_ZERO else PREM_ZERO - premium
    let step := mark.toNat * min mag.toNat (move * 100).toNat / POS_SCALE.toNat
    let raw := step * min (now.toNat - last.toNat) decay.toNat / horizon.toNat
    let nudge := UInt64.ofNat (min raw maxStep.toNat)
    let cand := if premium > PREM_ZERO then if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
      else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN
    let bandBps := s.readU16 (d + EwoOff.ahBandBps)
    let lastLive := s.readU64 (d + EwoOff.lastLivePrice)
    0 < horizon.toNat ∧ (bandBps = 0 → price = cand) ∧
    (bandBps ≠ 0 → ∃ bandDelta : UInt64,
      bandDelta.toNat = lastLive.toNat * bandBps.toNat / BPS_DEN.toNat ∧
      price = EwmaOracle.clampAfterHoursBandU64 mark cand lastLive bandDelta bandBps up) := by
  unfold ewmaAfterHoursBanded TypedEwmaAndOcoSpecs.md at h
  svm_symexec +split h
  all_goals
    have el : (if now > last then now - last else 0).toNat = now.toNat - last.toNat := by
      split
      all_goals u64_arith
    simp only [TypedOracleAmmSpecs.minWord, el] at hmulDiv_2 hmulDiv_2_1
  · have hBpsEq : t.readU16 (d + EwoOff.ahBandBps) = s.readU16 (d + EwoOff.ahBandBps) :=
      readU16_eq_of_memEqRange hBps fun x hx => hframe.mem x fun h =>
        h.elim (by simp only [inSpan, EwoOff.ahBandBps] at hx hDisj1
                   omega) id
    refine ⟨hmulDiv_1_1, fun _ => ?_, fun hnz => absurd (by simpa [hBpsEq] using hc) hnz⟩
    rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret]
  · have hBpsEq : s₂.readU16 (d + EwoOff.ahBandBps) = s.readU16 (d + EwoOff.ahBandBps) :=
      readU16_eq_of_memEqRange hBps fun x hx => (hF₁.trans hF₂).mem x fun h =>
        h.elim (by simp only [inSpan, EwoOff.ahBandBps] at hx hDisj1
                   omega) (fun hh => hh.elim id id)
    have hLiveEq : s₂.readU64 (d + EwoOff.lastLivePrice) = s.readU64 (d + EwoOff.lastLivePrice) :=
      readU64_eq_of_memEqRange hLive fun x hx => (hF₁.trans hF₂).mem x fun h =>
        h.elim (by simp only [inSpan, EwoOff.lastLivePrice] at hx hDisj2
                   omega) (fun hh => hh.elim id id)
    refine ⟨hmulDiv_1_1, fun hz => absurd (by simpa [hBpsEq] using hz) hc, fun _ => ⟨bandDelta, ?_, ?_⟩⟩
    · simpa [hBpsEq, hLiveEq] using hmulDiv_2_2
    · rw [← hmulDiv_2, ← hmulDiv_2_1, ← TypedOracleAmmSpecs.minWord raw maxStep, UInt64.ofNat_toNat, hret,
        hBpsEq, hLiveEq]

theorem ewmaOracle_updateOracle_cpi_builder
    {cfg mkt pda prog : AccountView} {price : UInt64} {bump : UInt8} {s t : SvmState}
    (h : cpiUpdateOracle cfg mkt pda prog price bump s = .ok () t) :
    ∃ buf allocated afterOpcode afterPrice beforeInstruction afterInstruction signers ready,
    stackAlloc 280 s = .ok buf allocated ∧ storeU8 (buf + 184) 0 IxOp.updateOracle allocated = .ok () afterOpcode ∧
    storeU64 (buf + 184) 1 price afterOpcode = .ok () afterPrice ∧
    writeInstruction buf prog.keyPtr (buf + 40) 2 (buf + 184) 18 beforeInstruction = .ok () afterInstruction ∧
    writeEwoPdaSeeds (buf + 208) cfg.keyPtr bump afterInstruction = .ok signers ready ∧
    sysInvokeSignedC buf (buf + 72) 2 signers 1 ready = .ok 0 t ∧ t.cpiTrace = ready.cpiTrace ++
    [decodeCpiInvocation ready.mem buf (buf + 72) 2 signers 1 ready.callerProgramId ready.txDataAllocated
      ready.callerSlotPrivileges] := by
  obtain ⟨buf, allocated, hAlloc, h⟩ := step_bind h
  obtain ⟨_, afterOpcode, hOp, h⟩ := step_bind h
  obtain ⟨_, afterPrice, hPrice, h⟩ := step_bind h
  iterate 6 obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, afterInstruction, hIx, h⟩ := step_bind h
  obtain ⟨signers, ready, hSeeds, h⟩ := step_bind h
  have call := CpiInvokeAuto.signedCall_of_checked h
  exact ⟨buf, allocated, afterOpcode, afterPrice, _, afterInstruction, signers, ready,
    hAlloc, hOp, hPrice, hIx, hSeeds, call.run, call.trace⟩

def CrankReturn (cfg mkt pda prog : AccountView) (next curSlot : UInt64) (bump : UInt8)
    (liveAnchor : Option UInt64) (beforeCpi t : SvmState) : Prop :=
  ∃ afterCpi afterPrice afterSlot, cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    storeU64 cfg.dataPtr ewmaPrice next afterCpi = .ok () afterPrice ∧
    storeU64 cfg.dataPtr lastCrankSlot curSlot afterPrice = .ok () afterSlot ∧
    match liveAnchor with
    | some liveP => storeU64 cfg.dataPtr lastLivePrice liveP afterSlot = .ok () t
    | none => t = afterSlot ∨ storeU8 cfg.dataPtr state STATE_TERMINATED afterSlot = .ok () t

def LiveCrankPrice (d m mark last now move maxStep rawP : UInt64)
    (empty confOk : Bool) (ready : SvmState) (next : UInt64) : Prop :=
  let prem := ready.readU64 (m + premiumEwma)
  if rawP > 0 && confOk then
    next = computeSettleStepU64 mark (if rawP < BPS_DEN then BPS_DEN else rawP) maxStep empty
  else if empty then next = mark
  else if prem == 0 || prem == PREM_ZERO then next = mark
  else ∃ after, ewmaAfterHoursBanded d mark last now move maxStep prem
    (ready.readU64 (d + decaySlots)) (ready.readU64 (d + markHorizonSlots)) ready = .ok next after

private theorem emptyQuote {d m mark last move now step raw next : UInt64} {empty conf : Bool}
    {s t : SvmState} (h : crankCandidate d m mark last move now step raw empty conf s = .ok next t) :
    empty = true → 0 < raw ∧ conf = true := by
  rintro rfl
  by_cases good : 0 < raw ∧ conf = true
  · exact good
  · rw [empty_crank_candidate_rejects good] at h
    contradiction

/-- The compiled crank passes the computed step to Core and persists that price. -/
theorem ewmaOracle_crank_binds_horizon_and_cpi_price
    {input : Ptr} {s t : SvmState} (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mkt live pda prog : AccountView) (now : UInt64) (ts : UInt64)
    (clockState boundState : SvmState) (maxStep next : UInt64),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok mkt s ∧
    nextCursor mkt s = .ok live s ∧ nextCursor live s = .ok pda s ∧ nextCursor pda s = .ok prog s ∧
    getClockSlotAndTs s = .ok (now, ts) clockState ∧ let d := cfg.dataPtr
    let m := dataPtr mkt
    let mark := clockState.readU64 (m + markPrice)
    let last := clockState.readU64 (m + lastOracleSlot)
    let move := clockState.readU64 (m + maxMoveBps)
    let empty := clockState.readU64 (m + oiLong) == 0 && clockState.readU64 (m + oiShort) == 0 &&
    clockState.readU64 (m + rawBasisLong) == 0 && clockState.readU64 (m + rawBasisShort) == 0
    mulDiv64 mark move (if now == last + 1 && move > 1 then 2 * BPS_DEN else BPS_DEN)
    clockState = .ok maxStep boundState ∧
    (if s.readU8 (d + state) == STATE_SETTLING then
    CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + pdaBump)) none boundState t ∧
    next = computeSettleStepU64 mark (boundState.readU64 (d + settledPrice)) maxStep empty else
    ∃ rawP rawC feedState ready after confOk, parseOracleFeed live (d + liveFeed) (d + liveFeedOwner) (d + liveFeedId)
    (boundState.readU8 (d + feedKind)) ((boundState.readU8 (d + flags) &&& FLAG_PIN_LIVE_FID) != 0)
    true (boundState.readU64 (d + maxFeedAge)) now ts boundState = .ok (rawP, rawC) feedState ∧
    (rawP > 0 || !empty) = true ∧ (if rawP > 0 then do
    let maxC ← mulDiv64 rawP (boundState.readU64 (d + maxConfBps)) BPS_DEN
    return decide (rawC ≤ maxC) else pure false : SolanaM Bool) feedState = .ok confOk ready ∧
    (empty = true → 0 < rawP ∧ confOk = true) ∧
    crankCandidate d m mark last move now maxStep rawP empty confOk ready = .ok next after ∧
    CrankReturn cfg mkt pda prog next now (boundState.readU8 (d + pdaBump))
      (if rawP > 0 && confOk then some (if rawP < BPS_DEN then BPS_DEN else rawP) else none) after t ∧
    LiveCrankPrice d m mark last now move maxStep rawP empty confOk ready next) := by
  obtain ⟨⟨n, cfg, ix, progId⟩, hparse, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨⟨now, ts⟩, clockState, hc, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxStep, boundState, hb, h⟩ := step_bind h
  svm_symexec h
  refine ⟨n, cfg, ix, progId, mkt, liveFeed, ewoPda, percProg, now, ts, clockState, boundState, maxStep, ?_⟩
  by_cases hs : (s.readU8 (cfg.dataPtr + state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at h
    svm_symexec h
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    obtain ⟨_, s3, h3, h⟩ := step_bind h
    refine ⟨computeSettleStepU64 (clockState.readU64 (dataPtr mkt + markPrice))
        (boundState.readU64 (cfg.dataPtr + settledPrice)) maxStep
        (clockState.readU64 (dataPtr mkt + oiLong) == 0 && clockState.readU64 (dataPtr mkt + oiShort) == 0 &&
          clockState.readU64 (dataPtr mkt + rawBasisLong) == 0 &&
          clockState.readU64 (dataPtr mkt + rawBasisShort) == 0),
      hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ?_⟩
    rw [ite_eq_left hs]
    refine ⟨⟨s1, s2, s3, h1, h2, h3, ?_⟩, rfl⟩
    rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact Or.inl ((pure_ok_iff ..).mp h).2
  · rw [ite_eq_right hs] at h
    svm_symexec h
    obtain ⟨⟨rawP, rawC⟩, feedState, hf, h⟩ := step_bind h
    dsimp only at h
    rw [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
    obtain ⟨confOk, ready, hConf, h⟩ := step_bind h
    obtain ⟨next, after, candidate, tail⟩ := step_bind (m := crankCandidate _ _ _ _ _ _ _ _ _ _)
      (f := fun next => do
        if !(rawP > 0 && confOk) && !_ then SolanaM.require (next != _) OErr.feedStale
        cpiUpdateOracle cfg mkt ewoPda percProg next _
        storeU64 cfg.dataPtr ewmaPrice next
        storeU64 cfg.dataPtr lastCrankSlot now
        if rawP > 0 && confOk then
          storeU64 cfg.dataPtr lastLivePrice (if rawP < BPS_DEN then BPS_DEN else rawP)) (by
          simpa only [crankCandidate, ewmaAfterHoursBanded, TypedEwmaAndOcoSpecs.md, bind_assoc,
            ite_bind_solana, pure_bind] using h)
    refine ⟨next, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hc, hb, ?_⟩
    rw [ite_eq_right hs]
    have guard := emptyQuote candidate
    refine ⟨rawP, rawC, feedState, ready, after, confOk, hf, by grind, hConf, guard, candidate, ?_, ?_⟩
    · have run := (SvmPeel.ite_jp_require_ok tail).2
      obtain ⟨_, firstStore, invoke, run⟩ := step_bind run
      obtain ⟨_, priceStore, price, run⟩ := step_bind run
      obtain ⟨_, slotStore, slot, run⟩ := step_bind run
      refine ⟨firstStore, priceStore, slotStore, invoke, price, slot, ?_⟩
      by_cases hLive : (decide (rawP > 0) && confOk) = true
      · simpa only [hLive, ↓reduceIte] using run
      · simp only [hLive] at run ⊢
        exact Or.inl ((pure_ok_iff ..).mp run).2
    · unfold crankCandidate at candidate
      unfold LiveCrankPrice
      svm_peel_branches candidate
      all_goals simp only [*, ↓reduceIte]
      all_goals first | trivial | exact ⟨after, rfl⟩

private theorem crank_readback_some {cfg : AccountView} {next curSlot p : UInt64}
    {afterCpi afterPrice afterSlot t : SvmState} (hd : cfg.dataPtr.toNat + 376 ≤ 2 ^ 64)
    (hw : storeU64 cfg.dataPtr ewmaPrice next afterCpi = .ok () afterPrice)
    (hc : storeU64 cfg.dataPtr lastCrankSlot curSlot afterPrice = .ok () afterSlot)
    (he : storeU64 cfg.dataPtr lastLivePrice p afterSlot = .ok () t) :
    t.readU64 (cfg.dataPtr + ewmaPrice) = next ∧ t.readU64 (cfg.dataPtr + lastCrankSlot) = curSlot ∧
    t.readU16 (cfg.dataPtr + ahBandBps) = afterCpi.readU16 (cfg.dataPtr + ahBandBps) ∧
    t.readU64 (cfg.dataPtr + lastLivePrice) = p := by
  simp only [ewmaPrice, lastCrankSlot, ahBandBps, lastLivePrice] at *
  exact ⟨by svm_raw_read, by svm_raw_read, by svm_raw_read, by svm_raw_read⟩

private theorem crank_readback_none {cfg : AccountView} {next curSlot : UInt64}
    {afterCpi afterPrice afterSlot t : SvmState} (hd : cfg.dataPtr.toNat + 376 ≤ 2 ^ 64)
    (hw : storeU64 cfg.dataPtr ewmaPrice next afterCpi = .ok () afterPrice)
    (hc : storeU64 cfg.dataPtr lastCrankSlot curSlot afterPrice = .ok () afterSlot)
    (he : t = afterSlot ∨ storeU8 cfg.dataPtr state STATE_TERMINATED afterSlot = .ok () t) :
    t.readU64 (cfg.dataPtr + ewmaPrice) = next ∧ t.readU64 (cfg.dataPtr + lastCrankSlot) = curSlot ∧
    t.readU16 (cfg.dataPtr + ahBandBps) = afterCpi.readU16 (cfg.dataPtr + ahBandBps) ∧
    t.readU64 (cfg.dataPtr + lastLivePrice) = afterCpi.readU64 (cfg.dataPtr + lastLivePrice) := by
  svm_symexec hw
  svm_symexec hc
  rcases he with rfl | he
  · exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
  · svm_symexec he
    exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩

/-- The recorded CPI argument is the final EWMA price, `ahBandBps` is immutable across cranks,
    and `lastLivePrice` updates iff `liveAnchor = some liveP`. -/
theorem ewmaOracle_crank_readback {cfg mkt pda prog : AccountView}
    {next curSlot : UInt64} {bump : UInt8} {liveAnchor : Option UInt64} {beforeCpi t : SvmState}
    (hd : cfg.dataPtr.toNat + 376 ≤ 2 ^ 64)
    (h : CrankReturn cfg mkt pda prog next curSlot bump liveAnchor beforeCpi t) :
    ∃ afterCpi : SvmState, cpiUpdateOracle cfg mkt pda prog next bump beforeCpi = .ok () afterCpi ∧
    t.readU64 (cfg.dataPtr + ewmaPrice) = next ∧
    t.readU64 (cfg.dataPtr + lastCrankSlot) = curSlot ∧
    t.readU16 (cfg.dataPtr + ahBandBps) = afterCpi.readU16 (cfg.dataPtr + ahBandBps) ∧
    t.readU64 (cfg.dataPtr + lastLivePrice) =
      match liveAnchor with | some p => p | none => afterCpi.readU64 (cfg.dataPtr + lastLivePrice) := by
  obtain ⟨afterCpi, afterPrice, afterSlot, hCpi, hw, hc, he⟩ := h
  refine ⟨afterCpi, hCpi, ?_⟩
  cases liveAnchor with
  | some p => exact crank_readback_some hd hw hc he
  | none => exact crank_readback_none hd hw hc he

end Percolator.Verify.AbstractCompanionEwmaCrank

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionEwmaCrank."
