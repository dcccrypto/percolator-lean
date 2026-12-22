import LeanSVM.Verify.UInt64ArithAuto
import Percolator.EwmaOracle
import Percolator.LimitMatcher
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Input LeanSVM.CPI LeanSVM.Math
open Percolator Percolator.LimitMatcher Percolator.EwmaOracle Percolator.OracleAdapter
namespace Percolator.Verify.TypedCompanionStrengthened
/-- The two divisions and two clamps used in the after-hours crank. -/
def ewmaAfterHoursPrice (mark last now move maxStep premium decay horizon : UInt64) : SolanaM UInt64 := do
  let up := premium > PREM_ZERO
  let mag := if up then premium - PREM_ZERO else PREM_ZERO - premium
  let capped := if mag < move * 100 then mag else move * 100
  let elapsed := if now > last then now - last else 0
  let dt := if elapsed < decay then elapsed else decay
  let step ← mulDiv64 mark capped POS_SCALE
  let raw ← mulDiv64 step dt horizon
  let nudge := if raw < maxStep then raw else maxStep
  if up then return if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
  else return if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN
end Percolator.Verify.TypedCompanionStrengthened
namespace Percolator.Verify.TypedEwmaAndOcoSpecs
open TypedCompanionStrengthened
private theorem zeroed {op : UInt64} {s s' : SvmState} (hNW : op.toNat + 80 < 2 ^ 64)
    (h : zeroWords op 0 (BookOff.orderStride >>> 3) s = .ok () s') :
    (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
      s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0 := by
  have hz := (zeroWords_exact op 0 10 s s' (show op.toNat + 0 + 10 * 8 < 2 ^ 64 by omega) h).2.1
  change ∀ x : Ptr, op.toNat + 0 ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0 at hz
  have a : (op + OrdOff.active).toNat = op.toNat + 0 := u64_add_toNat_noWrap (show op.toNat + 0 < _ by omega)
  have r : (op + OrdOff.remainingQty).toNat = op.toNat + 32 := u64_add_toNat_noWrap (show _ + 32 < _ by omega)
  exact ⟨hz, hz _ (by omega) (by omega), readU64_of_mem_zero s' _ (by omega) fun x _ _ => hz x (by omega) (by omega)⟩
theorem limitMatcher_oco_cancel_clears_slot (input : Ptr) (s s' : SvmState)
    (h : handleCancelOrder input s = .ok () s') :
    ∃ (ctx owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slot : UInt64),
      Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ readPubkey s (keyPtr owner) =
        readPubkey s (dataPtr ctx + BookOff.owner) ∧ slot = (s.readU8 (ix.ptr + 1)).toUInt64 ∧
      slot < MAX_ORDERS ∧ ((orderPtrAt (dataPtr ctx) slot).toNat + 80 < 2 ^ 64 →
        let op := orderPtrAt (dataPtr ctx) slot
        (∀ x : UInt64, op.toNat ≤ x.toNat → x.toNat < op.toNat + 80 → s'.mem x = 0) ∧
        s'.readU8 (op + OrdOff.active) = 0 ∧ s'.readU64 (op + OrdOff.remainingQty) = 0) := by
  unfold handleCancelOrder at h
  svm_symexec h
  refine ⟨_, _, _, _, _, hparse, hreq_1, hreq_6, rfl, hreq_7, fun hNW => ?_⟩
  unfold clearOrderSlot at h
  svm_symexec +split h
  all_goals exact zeroed hNW hzero
def PriceStep (cur next step : UInt64) (empty : Bool) : Prop :=
  (∃ target, next = computeSettleStepU64 cur target step empty ∧ (empty = true → next = target) ∧
      (empty = false → target ≥ cur →
        next = cur + (if target - cur < step then target - cur else step)) ∧ (empty = false → ¬ target ≥ cur →
        next = cur - (if cur - target < step then cur - target else step))) ∨ next = cur ∨
    (∃ nudge, nudge.toNat ≤ step.toNat ∧
      ((next = (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE) ∨
        next = (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)) ∨
       (∃ (lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool),
        let cand := if premUp then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
          else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
        next = clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps premUp)))
/-- `mulDiv64` under a local name (equal by `rfl`), so `svm_symexec` steps over the divisions without stack room. -/
def md := mulDiv64
def ewmaAfterHoursBanded (d mark last now move maxStep premium decay horizon : UInt64) : SolanaM UInt64 := do
  let up := premium > PREM_ZERO
  let mag := if up then premium - PREM_ZERO else PREM_ZERO - premium
  let capped := if mag < move * 100 then mag else move * 100
  let elapsed := if now > last then now - last else 0
  let dt := if elapsed < decay then elapsed else decay
  let step ← md mark capped POS_SCALE
  let raw ← md step dt horizon
  let nudge := if raw < maxStep then raw else maxStep
  let cand := if up then if mark + nudge ≤ MAX_PRICE then mark + nudge else MAX_PRICE
    else if mark > nudge + BPS_DEN then mark - nudge else BPS_DEN
  let ahBandBps ← loadU16 d EwoOff.ahBandBps
  if ahBandBps == 0 then pure cand
  else
    let lastLive ← loadU64 d EwoOff.lastLivePrice
    let bandDelta ← md lastLive ahBandBps.toUInt64 BPS_DEN
    pure (clampAfterHoursBandU64 mark cand lastLive bandDelta ahBandBps up)
def crankCandidate (d mData curMark lastSlot rawMaxMove curSlot maxAllowed rawP : UInt64)
    (isEmpty liveConfOk : Bool) : SolanaM UInt64 :=
  if rawP > 0 && liveConfOk then
    pure (computeSettleStepU64 curMark (if rawP < BPS_DEN then BPS_DEN else rawP) maxAllowed isEmpty)
  else if isEmpty then SolanaM.fail OErr.feedStale
  else do
    let prem ← loadU64 mData MktOff.premiumEwma
    if prem == 0 || prem == PREM_ZERO then pure curMark
    else
      let decay ← loadU64 d EwoOff.decaySlots
      let horizon ← loadU64 d EwoOff.markHorizonSlots
      ewmaAfterHoursBanded d curMark lastSlot curSlot rawMaxMove maxAllowed prem decay horizon
/-- An empty live market rejects a missing or wide quote before the Core CPI. -/
theorem empty_crank_candidate_rejects {d m mark last move now step raw : UInt64} {conf : Bool}
    (bad : ¬ (0 < raw ∧ conf = true)) (s : SvmState) :
    crankCandidate d m mark last move now step raw true conf s = .err OErr.feedStale s := by
  simp only [crankCandidate, Bool.and_eq_true, decide_eq_true_eq, bad, ↓reduceIte]
  rfl
/-- The live-feed arm of `handleCrank` up to the price passed to the CPI. -/
private def livePrice (d mData curMark lastSlot rawMaxMove curSlot maxAllowed maxConfBps rawP rawC : UInt64)
    (isEmpty : Bool) : SolanaM (UInt64 × Bool) := do
  let liveConfOk : Bool ← if rawP > 0 then do
      let maxC ← md rawP maxConfBps BPS_DEN
      pure (rawC <= maxC)
    else pure false
  let nextMark ← crankCandidate d mData curMark lastSlot rawMaxMove curSlot maxAllowed rawP isEmpty liveConfOk
  if !(rawP > 0 && liveConfOk) && !isEmpty then SolanaM.require (nextMark != curMark) OErr.feedStale
  return (nextMark, liveConfOk)
theorem ite_bind_solana {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (f : α → SolanaM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl
abbrev Readback (s' sC : SvmState) (d next slot : UInt64) : Prop :=
  s'.readU64 (d + EwoOff.ewmaPrice) = next ∧ s'.readU64 (d + EwoOff.lastCrankSlot) = slot ∧
  s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
  readPubkey s' (d + EwoOff.percProg) = readPubkey sC (d + EwoOff.percProg) ∧
  readPubkey s' (d + EwoOff.market) = readPubkey sC (d + EwoOff.market) ∧
  (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨ s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)
/-- Parsed accounts and market checks common to the source and machine crank results. -/
abbrev CrankAccounts (input : Ptr) (s : SvmState)
    (result : AccountView → AccountView → AccountView → AccountView → AccountView → UInt8 → Prop) : Prop :=
  ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkt live ewo perc : AccountView)
    (st : UInt8),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
    nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
    nextCursor live s = .ok ewo s ∧ nextCursor ewo s = .ok perc s ∧
    let d := dataPtr cfg
    s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧ readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
    s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧
    s.readU32 (d + EwoOff.magic) = MAGIC_EWMA_ORACLE ∧ (st == STATE_LIVE || st == STATE_SETTLING) = true ∧
    st = s.readU8 (d + EwoOff.state) ∧ readPubkey s (keyPtr perc) = readPubkey s (d + EwoOff.percProg) ∧
    readPubkey s (keyPtr mkt) = readPubkey s (d + EwoOff.market) ∧
    readPubkey s (ownerPtr mkt) = readPubkey s (keyPtr perc) ∧
    s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
    s.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
    (d.toNat + 376 ≤ 2 ^ 64 → result cfg mkt live ewo perc st)

/-- Common clock, price clamp, CPI and readback facts, extended by branch or machine evidence. -/
abbrev CrankTrace (s post : SvmState) (cfg mkt ewo perc : AccountView) (curSlot curTs maxAllowed nextMark : UInt64)
    (sClk sMd sB sC : SvmState) (result : UInt64 → UInt64 → UInt64 → Bool → Prop) : Prop :=
  let d := dataPtr cfg
  let m := dataPtr mkt
  getClockSlotAndTs s = .ok (curSlot, curTs) sClk ∧
  let curMark := sClk.readU64 (m + MktOff.markPrice)
  let lastSlot := sClk.readU64 (m + MktOff.lastOracleSlot)
  let rawMax := sClk.readU64 (m + MktOff.maxMoveBps)
  let isEmpty := sClk.readU64 (m + MktOff.oiLong) == 0 && sClk.readU64 (m + MktOff.oiShort) == 0 &&
    sClk.readU64 (m + MktOff.rawBasisLong) == 0 && sClk.readU64 (m + MktOff.rawBasisShort) == 0
  let eff := if (curSlot == lastSlot + 1 && decide (rawMax > 1)) = true then rawMax >>> 1 else rawMax
  mulDiv64 curMark eff BPS_DEN sClk = .ok maxAllowed sMd ∧
  (8 ≤ sClk.stackSp.toNat → maxAllowed.toNat = curMark.toNat * eff.toNat / BPS_DEN.toNat) ∧
  PriceStep curMark nextMark maxAllowed isEmpty ∧
  cpiUpdateOracle cfg mkt ewo perc nextMark (sMd.readU8 (d + EwoOff.pdaBump)) sB = .ok () sC ∧
  Readback post sC d nextMark curSlot ∧ result curMark lastSlot rawMax isEmpty

/-- The crank's run from `s`: every state is the output of a compiled step (clock, `mulDiv64`, feed
    parse, live pricing, CPI) and `sC` is the CPI's post-state, which `s'` extends by the crank's stores. -/
private abbrev CrankOut (s s' : SvmState) (cfg mkt live ewo perc : AccountView) (st : UInt8) (sC : SvmState) : Prop :=
  let d := dataPtr cfg
  let m := dataPtr mkt
  ∃ (curSlot curTs maxAllowed nextMark : UInt64) (sClk sMd sB : SvmState),
    CrankTrace s s' cfg mkt ewo perc curSlot curTs maxAllowed nextMark sClk sMd sB sC
      fun curMark lastSlot rawMax isEmpty =>
      ((st == STATE_SETTLING) = true ∧ sB = sMd ∧
      nextMark = computeSettleStepU64 curMark (sMd.readU64 (d + EwoOff.settledPrice)) maxAllowed isEmpty ∨
        (st == STATE_SETTLING) = false ∧ ∃ (rawP rawC : UInt64) (wasLive : Bool) (sF : SvmState),
          parseOracleFeed live (d + EwoOff.liveFeed) (d + EwoOff.liveFeedOwner) (d + EwoOff.liveFeedId)
            (sMd.readU8 (d + EwoOff.feedKind)) (sMd.readU8 (d + EwoOff.flags) &&& FLAG_PIN_LIVE_FID != 0) true
            (sMd.readU64 (d + EwoOff.maxFeedAge)) curSlot curTs sMd = .ok (rawP, rawC) sF ∧
          livePrice d m curMark lastSlot rawMax curSlot maxAllowed (sMd.readU64 (d + EwoOff.maxConfBps)) rawP rawC
            isEmpty sF = .ok (nextMark, wasLive) sB)
private theorem settleStep (cur target step : UInt64) (empty : Bool) :
    PriceStep cur (computeSettleStepU64 cur target step empty) step empty :=
  Or.inl ⟨target, rfl, fun h => by simp [computeSettleStepU64, h], fun h hg => by
    simp [computeSettleStepU64, h, hg], fun h hg => by simp [computeSettleStepU64, h, hg]⟩
private theorem minLe (a b : UInt64) : (if a < b then a else b).toNat ≤ b.toNat := by
  split <;> svm_u64_arith
private theorem rawCandStep (cur step raw : UInt64) (p : Prop) [Decidable p] (empty : Bool) :
    let nudge := if raw < step then raw else step
    let cand := if p then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
      else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
    PriceStep cur cand step empty := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
    exact Or.inr (Or.inr ⟨_, minLe _ _, Or.inl (Or.inl rfl)⟩)
  · simp only [hp, ↓reduceIte]
    exact Or.inr (Or.inr ⟨_, minLe _ _, Or.inl (Or.inr rfl)⟩)
private theorem bandStep (cur step raw lastLive bandDelta : UInt64) (ahBandBps : UInt16)
    (p : Prop) [Decidable p] (empty : Bool) :
    let nudge := if raw < step then raw else step
    let cand := if p then (if cur + nudge ≤ MAX_PRICE then cur + nudge else MAX_PRICE)
      else (if cur > nudge + BPS_DEN then cur - nudge else BPS_DEN)
    PriceStep cur (clampAfterHoursBandU64 cur cand lastLive bandDelta ahBandBps (decide p)) step empty := by
  by_cases hp : p
  · simp only [hp, decide_true, ↓reduceIte]
    exact Or.inr (Or.inr ⟨if raw < step then raw else step, minLe _ _,
      Or.inr ⟨lastLive, bandDelta, ahBandBps, true, rfl⟩⟩)
  · simp only [hp, decide_false, ↓reduceIte]
    exact Or.inr (Or.inr ⟨if raw < step then raw else step, minLe _ _,
      Or.inr ⟨lastLive, bandDelta, ahBandBps, false, rfl⟩⟩)
private theorem md_step {β : Type} {a b c : UInt64} {f : UInt64 → SolanaM β} {s s' : SvmState} {r : β}
    (h : (md a b c >>= f) s = .ok r s') : ∃ q s₁, md a b c s = .ok q s₁ ∧ f q s₁ = .ok r s' := step_bind h
private theorem storesT {d next slot : UInt64} {c : Bool} {sC s' : SvmState} (hD : d.toNat + 376 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot >>= fun _ =>
      if c = true then storeU8 d EwoOff.state STATE_TERMINATED else pure ()) sC = .ok () s') :
    Readback s' sC d next slot := by
  svm_symexec +split h
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | svm_frame_close | exact Or.inl (by svm_frame_close) | exact Or.inr (by svm_frame_close)
private theorem storesLive {d next slot floored : UInt64} {wasLive : Bool} {sC s' : SvmState}
    (hD : d.toNat + 376 ≤ 2 ^ 64)
    (h : (storeU64 d EwoOff.ewmaPrice next >>= fun _ => storeU64 d EwoOff.lastCrankSlot slot >>= fun _ =>
      if wasLive = true then storeU64 d EwoOff.lastLivePrice floored else pure ()) sC = .ok () s') :
    Readback s' sC d next slot := by
  svm_symexec +split h
  all_goals refine ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, Or.inl (by svm_frame_close)⟩
theorem ewmaOracle_crank_price_clamp_and_horizon (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    CrankAccounts input s fun cfg mkt live ewo perc st => ∃ sC, CrankOut s s' cfg mkt live ewo perc st sC := by
  unfold EwmaOracle.handleCrank at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_2, hreq_3, hreq_4,
    hreq_5, by simpa using hreq_6, rfl, hreq_7, hreq_8, hreq_9, hreq_10, hreq_11, fun hD => ?_⟩
  obtain ⟨⟨curSlot, curTs⟩, sClk, hClk, h⟩ := step_bind h
  svm_symexec h 7
  obtain ⟨maxAllowed, sMd, hMd, h⟩ := step_bind h
  have quot (h8 : 8 ≤ sClk.stackSp.toNat) := (mulDiv64_ok_spec _ _ _ _ _ _ h8 hMd).2.1
  svm_symexec +split h
  · obtain ⟨_, sC, hC, h⟩ := step_bind h
    exact ⟨sC, _, _, _, _, sClk, sMd, sMd, hClk, hMd, quot, settleStep .., hC, storesT hD h,
      Or.inl ⟨by simpa using hc, rfl, rfl⟩⟩
  · obtain ⟨⟨rawP, rawC⟩, sF, hF, h⟩ := step_bind h
    dsimp only at h
    rw [← bind_assoc, ← ite_bind_solana] at h
    obtain ⟨confOk, sConf, hConf, h⟩ := step_bind h
    obtain ⟨nm, sCand, hCand, h⟩ := step_bind (m := crankCandidate _ _ _ _ _ _ _ _ _ _)
      (f := fun nextMark => do
        if !(rawP > 0 && confOk) && !_ then SolanaM.require (nextMark != _) OErr.feedStale
        cpiUpdateOracle _ _ _ _ nextMark _
        storeU64 _ EwoOff.ewmaPrice nextMark
        storeU64 _ EwoOff.lastCrankSlot curSlot
        if rawP > 0 && confOk then storeU64 _ EwoOff.lastLivePrice (if rawP < BPS_DEN then BPS_DEN else rawP)) (by
        simpa only [crankCandidate, ewmaAfterHoursBanded, md, bind_assoc, ite_bind_solana, pure_bind] using h)
    have hReqOk := SvmPeel.ite_jp_require_ok h
    obtain ⟨_, sC, hC, hTail⟩ := step_bind hReqOk.2
    have hL : livePrice (dataPtr cfg) (dataPtr mkt) (sClk.readU64 (dataPtr mkt + MktOff.markPrice))
        (sClk.readU64 (dataPtr mkt + MktOff.lastOracleSlot))
        (sClk.readU64 (dataPtr mkt + MktOff.maxMoveBps)) curSlot maxAllowed
        (sMd.readU64 (dataPtr cfg + EwoOff.maxConfBps)) rawP rawC
        (sClk.readU64 (dataPtr mkt + MktOff.oiLong) == 0 && sClk.readU64 (dataPtr mkt + MktOff.oiShort) == 0 &&
          sClk.readU64 (dataPtr mkt + MktOff.rawBasisLong) == 0 &&
          sClk.readU64 (dataPtr mkt + MktOff.rawBasisShort) == 0) sF = .ok (nm, confOk) sCand := by
      unfold livePrice
      rw [← bind_assoc, ← ite_bind_solana, bind_ok_iff]
      refine ⟨confOk, sConf, by simpa only [md] using hConf, ?_⟩
      rw [bind_ok_iff]
      refine ⟨nm, sCand, hCand, ?_⟩
      dsimp only
      split
      · rename_i hG
        have hne := hReqOk.1 hG
        simp only [SolanaM.require, hne, ↓reduceIte]
        rfl
      · rfl
    have final := storesLive (d := dataPtr cfg) (next := nm) (slot := curSlot)
      (floored := if rawP < BPS_DEN then BPS_DEN else rawP) (wasLive := rawP > 0 && confOk) hD hTail
    refine ⟨sC, _, _, _, _, sClk, sMd, sCand, hClk, hMd, quot, ?_, hC, final,
      Or.inr ⟨by simpa using hc, _, _, _, _, hF, hL⟩⟩
    unfold crankCandidate ewmaAfterHoursBanded at hCand
    svm_symexec +split hCand using [md_step]
    all_goals try contradiction
    all_goals subst hret
    all_goals first
      | exact settleStep .. | exact Or.inr (Or.inl rfl)
      | exact rawCandStep .. | exact bandStep ..
theorem ewmaOracle_init_pins_authorities (input : Ptr) (s s' : SvmState)
    (h : handleInitEwmaOracle input s = .ok () s') :
    ∃ (cfg ewo perc mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : UInt64) (mode : UInt8) (s1 : SvmState),
      (∃ n, Input.parseIxOnly input s = .ok (n, cfg, ix, progId) s) ∧ AccountView.nextCursor cfg s = .ok ewo s ∧
      AccountView.nextCursor ewo s = .ok perc s ∧ AccountView.nextCursor perc s = .ok mkt s ∧
      s.readU8 (cfg + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (ownerPtr cfg) = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = EwoOff.size ∧ s.readU32 (dataPtr cfg + EwoOff.magic) = 0 ∧
      s.readU8 (perc + ABI.accIsExecutableOffset) ≠ 0 ∧ readPubkey s (keyPtr perc) ≠ readPubkey s progId ∧
      mode = s.readU8 (ix.ptr + 2) ∧ verifyEwoPda cfg ewo (s.readU8 (ix.ptr + 1)) progId s = .ok () s1 ∧
      readPubkey s1 (ownerPtr mkt) = readPubkey s1 (keyPtr perc) ∧
      s1.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s1.readU32 (dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s1.readU8 (dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      readPubkey s1 (dataPtr mkt + MktOff.oracleAuth) =
        readPubkey s1 (keyPtr ewo) ∧ (mode == MODE_AFTER_HOURS || mode == MODE_TERMINAL) = true := by
  unfold handleInitEwmaOracle at h
  svm_symexec h
  obtain ⟨_, s1, hV, h⟩ := step_bind h
  svm_symexec h
  exact ⟨_, _, _, _, _, _, _, s1, ⟨_, hparse⟩, hcursor, hcursor_1, hcursor_2,
    hreq_3, hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, hreq_9, rfl, hV, hreq_13,
    hreq_14, hreq_15, hreq_16, hreq_17, by simpa using hreq_18⟩
theorem ewmaOracle_terminal_monotonic (input : Ptr) (s s' : SvmState)
    (h : EwmaOracle.handleCrank input s = .ok () s') :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (mkt live ewo perc : AccountView)
      (st : UInt8),
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
      nextCursor live s = .ok ewo s ∧ nextCursor ewo s = .ok perc s ∧
      let d := dataPtr cfg
      (st == STATE_LIVE || st == STATE_SETTLING) = true ∧ st = s.readU8 (d + EwoOff.state) ∧
      (d.toNat + 376 ≤ 2 ^ 64 → ∃ (sC : SvmState), CrankOut s s' cfg mkt live ewo perc st sC ∧
        s'.readU64 (d + EwoOff.settledPrice) = sC.readU64 (d + EwoOff.settledPrice) ∧
        (s'.readU8 (d + EwoOff.state) = sC.readU8 (d + EwoOff.state) ∨
          s'.readU8 (d + EwoOff.state) = STATE_TERMINATED)) := by
  obtain ⟨_, _, _, _, _, _, _, _, st, hP, h1, h2, h3, h4, _, _, _, _, hG, hSt, _, _, _, _, _, hD⟩ :=
    ewmaOracle_crank_price_clamp_and_horizon input s s' h
  refine ⟨_, _, _, _, _, _, _, _, st, hP, h1, h2, h3, h4, hG, hSt, fun hw => ?_⟩
  obtain ⟨sC, hC⟩ := hD hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, hSet, _, _, hSt'⟩, _⟩ := id hC
  exact ⟨sC, hC, hSet, hSt'⟩
theorem limitMatcher_oco_fill_cancels_sibling (d oPtr : UInt64) (qOff slot cur : UInt64) (s s' : SvmState) (b : Bool)
    (hAct : s.readU8 (orderPtrAt d slot + OrdOff.active) = 0)
    (h : tryFillOrderSlot d oPtr qOff slot cur s = .ok b s') : b = false ∧ s' = s := by
  unfold tryFillOrderSlot at h
  svm_symexec h
  exact ⟨hret, hpost⟩

/-- Optional after-hours band disabled (`ahBandBps = 0`): returns candidate mark unchanged. -/
theorem clampAfterHoursBandU64_zero (curMark cand lastLive bandDelta : UInt64) (premUp : Bool) :
    clampAfterHoursBandU64 curMark cand lastLive bandDelta 0 premUp = cand := by
  simp [clampAfterHoursBandU64]

/-- Optional after-hours band containment: whenever `curMark` starts inside `[bandLo, bandHi]`,
    `clampAfterHoursBandU64` keeps the next mark inclusively inside `[bandLo, bandHi]`. -/
theorem clampAfterHoursBandU64_within_band
    {curMark cand lastLive bandDelta : UInt64} {ahBandBps : UInt16} {premUp : Bool}
    (hOn : ahBandBps ≠ 0) (hLive : lastLive ≠ 0)
    (hLo : (if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN) ≤ curMark)
    (hHi : curMark ≤ (if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE))
    (hDir : premUp = true → curMark ≤ cand) (hDirDn : premUp = false → cand ≤ curMark) :
    let bandLo := if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN
    let bandHi := if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE
    let out := clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp
    bandLo ≤ out ∧ out ≤ bandHi := by
  have hB : (ahBandBps == 0 || lastLive == 0) = false := by
    simp [beq_false_of_ne hOn, beq_false_of_ne hLive]
  dsimp only [clampAfterHoursBandU64]
  simp only [hB, Bool.false_eq_true, ↓reduceIte]
  generalize (if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN) = bandLo at hLo ⊢
  generalize (if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE) = bandHi at hHi ⊢
  rw [UInt64.le_iff_toNat_le] at hLo hHi
  cases premUp
  · have hdn := UInt64.le_iff_toNat_le.mp (hDirDn rfl)
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨UInt64.le_iff_toNat_le.mpr hLo, UInt64.le_iff_toNat_le.mpr hHi⟩
    · split
      · have h2' := UInt64.le_iff_toNat_le.mp (by assumption)
        exact ⟨UInt64.le_iff_toNat_le.mpr h2', UInt64.le_iff_toNat_le.mpr (by omega)⟩
      · exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  · have hup := UInt64.le_iff_toNat_le.mp (hDir rfl)
    simp only [↓reduceIte]
    split
    · exact ⟨UInt64.le_iff_toNat_le.mpr hLo, UInt64.le_iff_toNat_le.mpr hHi⟩
    · split
      · have h2' := UInt64.le_iff_toNat_le.mp (by assumption)
        exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr h2'⟩
      · exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_refl _⟩

/-- Reaching the band edge in the push direction stalls at `curMark` (`out = curMark`),
    which `handleCrank` rejects with `OErr.feedStale` so `lastOracleSlot` is not refreshed. -/
theorem clampAfterHoursBandU64_edge_stalls
    {curMark cand lastLive bandDelta : UInt64} {ahBandBps : UInt16} {premUp : Bool}
    (hOn : ahBandBps ≠ 0) (hLive : lastLive ≠ 0)
    (hEdge : (premUp = true ∧
        (if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE) ≤ curMark) ∨
      (premUp = false ∧
        curMark ≤ (if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN))) :
    clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp = curMark := by
  have hB : (ahBandBps == 0 || lastLive == 0) = false := by
    simp [beq_false_of_ne hOn, beq_false_of_ne hLive]
  dsimp only [clampAfterHoursBandU64]
  simp only [hB, Bool.false_eq_true, ↓reduceIte]
  rcases hEdge with ⟨rfl, hge⟩ | ⟨rfl, hle⟩
  · simp [hge]
  · simp [hle]

/-- Band clamping never amplifies the step size beyond `|cand - curMark|` (preserving the core
    per-slot `maxMoveBps` clamp on every crank). -/
theorem clampAfterHoursBandU64_step_le
    (curMark cand lastLive bandDelta : UInt64) (ahBandBps : UInt16) (premUp : Bool)
    (hDir : premUp = true → curMark ≤ cand) (hDirDn : premUp = false → cand ≤ curMark) :
    let out := clampAfterHoursBandU64 curMark cand lastLive bandDelta ahBandBps premUp
    (premUp = true → curMark ≤ out ∧ out ≤ cand) ∧
    (premUp = false → cand ≤ out ∧ out ≤ curMark) := by
  dsimp only [clampAfterHoursBandU64]
  cases hOff : (ahBandBps == 0 || lastLive == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    generalize (if lastLive > bandDelta + BPS_DEN then lastLive - bandDelta else BPS_DEN) = bandLo
    generalize (if lastLive ≤ MAX_PRICE - bandDelta then lastLive + bandDelta else MAX_PRICE) = bandHi
    cases premUp
    · refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have hdn := UInt64.le_iff_toNat_le.mp (hDirDn rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨UInt64.le_iff_toNat_le.mpr hdn, UInt64.le_refl _⟩
      · rename_i h1
        have h1' : bandLo.toNat < curMark.toNat := by
          rw [UInt64.le_iff_toNat_le] at h1
          omega
        split
        · exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr hdn⟩
        · rename_i h2
          have h2' : cand.toNat < bandLo.toNat := by
            rw [ge_iff_le, UInt64.le_iff_toNat_le] at h2
            omega
          exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega)⟩
    · refine ⟨fun _ => ?_, fun h => by cases h⟩
      have hup := UInt64.le_iff_toNat_le.mp (hDir rfl)
      simp only [↓reduceIte]
      split
      · exact ⟨UInt64.le_refl _, UInt64.le_iff_toNat_le.mpr hup⟩
      · rename_i h1
        have h1' : curMark.toNat < bandHi.toNat := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le] at h1
          omega
        split
        · exact ⟨UInt64.le_iff_toNat_le.mpr hup, UInt64.le_refl _⟩
        · rename_i h2
          have h2' : bandHi.toNat < cand.toNat := by
            rw [UInt64.le_iff_toNat_le] at h2
            omega
          exact ⟨UInt64.le_iff_toNat_le.mpr (by omega), UInt64.le_iff_toNat_le.mpr (by omega)⟩
  · simp only [↓reduceIte]
    exact ⟨fun h => ⟨hDir h, UInt64.le_refl _⟩, fun h => ⟨UInt64.le_refl _, hDirDn h⟩⟩
end Percolator.Verify.TypedEwmaAndOcoSpecs
