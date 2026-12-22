import Percolator.LimitMatcher
import Percolator.OracleAmmMatcher
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedEwmaAndOcoSpecs
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.MathAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.Hygiene
/-!
# Compiled companion handler specifications
-/
namespace Percolator.Verify.AbstractCompanionSuite
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep
open LeanSVM.Verify.SvmPeel LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.MathAuto LeanSVM.Math LeanSVM.Verify.MathSpecs
local macro "pure_auto" : tactic => `(tactic| repeat (first
  | exact PureM.pure _ | exact PureM.require _ _ | exact PureM.rawLoadU8 _ | exact PureM.rawLoadU64 _
  | exact PureM.loadU32 _ _ | exact PureM.loadU64 _ _ | exact PureM.pubkeyEq _ _ | exact PureM.dataLen _
  | exact PureM.isWritable _ | exact PureM.numAccounts _ | exact PureM.skipAccounts _ _
  | exact PureM.parseStrict7 _ _ | exact PureM.nextCursor _ | exact PureM.isExecutable _
  | exact PureM.requireNonDup _ _ | exact PureM.requireKeyEq _ _ _ | refine PureM.bind ?_ fun _ => ?_))
instance (i e : Ptr) : PureOp (parseStrict7Trail i e) := ⟨by pure_auto⟩
instance (a : AccountView) : PureOp (PercolatorVault.requireNonDup a) := ⟨by pure_auto⟩
instance (v : AccountView) (p : Ptr) : PureOp (PercolatorVault.checkPvVault v p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (PercolatorVault.checkSplTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (PercolatorVault.checkSplTokenOwnerPtr p) := ⟨by pure_auto⟩
instance (t : AccountView) : PureOp (Core.Kernels.checkTokenProg t) := ⟨by pure_auto⟩
instance (p : Ptr) : PureOp (Core.Kernels.pubkeyIsZero p) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.VaultTransferAccs.unpack i) := ⟨by pure_auto⟩
instance (i : Ptr) : PureOp (Core.VaultOps.RewardTransferAccs.unpack i) := ⟨by pure_auto⟩
local macro "step " h:ident " with " v:rcasesPat st:rcasesPat hr:rcasesPat : tactic =>
  `(tactic| obtain ⟨$v, $st, $hr, $h⟩ := (bind_ok_iff ..).mp $h)
local macro "skipStep " h:ident : tactic => `(tactic| obtain ⟨_, _, _, $h⟩ := (bind_ok_iff ..).mp $h)

section Limit
open Percolator.LimitMatcher
theorem limitMatcher_place_requires_owner_signer {input : Ptr} {s t : SvmState}
    (h : handlePlaceOrder input s = .ok () t) :
    ∃ (book owner : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (book, owner, ix, prog) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s owner = readPubkey s (book.dataPtr + BookOff.owner) ∧
      s.readU32 (book.dataPtr + BookOff.magic) = MAGIC_MRET ∧
      (s.readU8 (ix.ptr + 1)).toUInt64 < MAX_ORDERS := by
  unfold handlePlaceOrder at h
  obtain ⟨⟨book, owner, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  exact ⟨book, owner, ix, prog, hp, ‹_›, ‹_›, ‹_›, ‹_›⟩
private def sysvarInstructionsId : Pubkey :=
  { w0 := SYSVAR_IX_W0, w1 := SYSVAR_IX_W1, w2 := SYSVAR_IX_W2, w3 := SYSVAR_IX_W3 }
theorem limitMatcher_match_checks_lpPfl_and_caller {input : Ptr} {s s' : SvmState}
    (h : LimitMatcher.handleFillOrders input s = .ok () s') :
    ∃ (ctx sysvarIx lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, sysvarIx, lpPfl, ix, progId) s ∧
      accOwner s ctx = readPubkey s progId ∧
      s.readU64 (ctx + ABI.accDataLenOffset) = BookOff.size ∧
      s.readU32 (AccountView.dataPtr ctx + BookOff.magic) = MAGIC_MRET ∧
      s.readU8 (AccountView.dataPtr ctx + BookOff.paused) = 0 ∧
      accOwner s lpPfl = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr lpPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.dex) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.owner) =
        readPubkey s (AccountView.dataPtr ctx + BookOff.owner) ∧
      readPubkey s (AccountView.dataPtr lpPfl + PflOff.matcherCtx) = accKey s ctx ∧
      (let sysLen   := s.readU64 (sysvarIx + ABI.accDataLenOffset)
       let sysData  := AccountView.dataPtr sysvarIx
       let curIdx   := (s.readU16 (sysData + (sysLen - 2))).toUInt64
       let ixStart  := (s.readU16 (sysData + (2 + curIdx * 2))).toUInt64
       let p        := sysData + ixStart
       let numAccs  := (s.readU16 (p + 0)).toUInt64
       let accBytes := numAccs * 33
       accKey s sysvarIx = sysvarInstructionsId ∧
       readPubkey s (p + 3) = readPubkey s (AccountView.dataPtr ctx + BookOff.dex) ∧
       readPubkey s (p + 102) = accKey s lpPfl ∧ readPubkey s (p + 168) = accKey s ctx ∧
       readPubkey s (p + 2 + accBytes) = readPubkey s (AccountView.dataPtr ctx + BookOff.percolatorProg) ∧
       s.readU8 (p + (36 + accBytes)) = IxOp.tradeWithMatcher) := by
  unfold LimitMatcher.handleFillOrders at h
  obtain ⟨⟨ctx, sysvarIx, lpPfl, ix, progId⟩, hP, k⟩ := bind_pureM_ok h
  dsimp only at k
  svm_peel_ext_all k
  rename_i _ hOwn hDL hMag hPau hLpOwn hLpLen hLpMag hLpDex hLpOwner
  have hCtxKey := hg
  step k with _ _ hCaller
  unfold LimitMatcher.checkCallerIsPercolatorTradeWithMatcher at hCaller
  svm_peel_ext_all hCaller
  rename_i hSysKeyB _ _ _ _ _ hDex hLp hCtx hProg
  rcases hSysKeyB with ⟨⟨⟨hw0, hw1⟩, hw2⟩, hw3⟩
  rw [u64_add_0] at hw0
  have hSysKey : accKey s sysvarIx = sysvarInstructionsId := by
    unfold accKey readPubkey sysvarInstructionsId
    rw [hw0, hw1, hw2, hw3]
  exact ⟨ctx, sysvarIx, lpPfl, ix, progId, hP, hOwn, hDL, hMag, hPau, hLpOwn, hLpLen, hLpMag, hLpDex, hLpOwner,
    hCtxKey, hSysKey, hDex, hLp, hCtx, hProg, beq_iff_eq.mp ((do_require_ok_iff ..).mp hCaller).1⟩
theorem u64_min_toNat (a b : UInt64) : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  grind
theorem limitMatcher_trigger_price_sound
    {buy : Bool} {mark maxDelta limit bps price : UInt64} {s t : SvmState}
    (room : bps ≠ 0 → 8 ≤ s.stackSp.toNat)
    (h : computeTriggerExecPrice buy mark maxDelta limit bps s = .ok price t) :
    let slip := min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat
    let raw := if buy then mark.toNat + slip else max 1 (mark.toNat - slip)
    let expected :=
      if limit = 0 then raw
      else if buy then if raw ≤ limit.toNat then raw else if mark.toNat ≤ limit.toNat then limit.toNat else 0
      else if limit.toNat ≤ raw then raw else if limit.toNat ≤ mark.toNat then limit.toNat else 0
    price.toNat = expected ∧ (bps = 0 → t = s) ∧ (t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8) ∧
    (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → t.mem x = s.mem x) := by
  unfold computeTriggerExecPrice at h
  obtain ⟨rawSlip, st, hSlip, hZero, hSp, hMem, hTail⟩ :
      ∃ (rawSlip : UInt64) (st : SvmState), rawSlip.toNat = mark.toNat * bps.toNat / BPS_DEN.toNat ∧
        (bps = 0 → st = s) ∧ (st.stackSp = s.stackSp ∨ st.stackSp = s.stackSp - 8) ∧
        (∀ x : UInt64, x < s.stackSp - 8 ∨ s.stackSp ≤ x → st.mem x = s.mem x) ∧ _ := by
    by_cases hb : 0 < bps
    all_goals simp only [hb, ↓reduceIte] at h
    · step h with rawSlip st hSlip
      have hn : bps ≠ 0 := fun e => (by decide : ¬ (0 : UInt64) > 0) (e ▸ hb)
      have ⟨_, he, hs, hm⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (room hn) hSlip
      exact ⟨rawSlip, st, he, fun hz => (hn hz).elim, hs, hm, h⟩
    · step h with _ _ hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      exact ⟨0, _, by simp [show bps = 0 by simpa using hb], fun _ => rfl, Or.inl rfl, fun _ _ => rfl, h⟩
  let slip := if rawSlip < maxDelta then rawSlip else maxDelta
  have hSlipNat : slip.toNat = min (mark.toNat * bps.toNat / BPS_DEN.toNat) maxDelta.toNat :=
    hSlip ▸ u64_min_toNat _ _
  obtain ⟨raw, he, hTail'⟩ : ∃ raw : UInt64,
      raw.toNat = (if buy then mark.toNat + slip.toNat else max 1 (mark.toNat - slip.toNat)) ∧
      ((if (limit == 0) = true then pure raw
        else if buy = true then if raw ≤ limit then pure raw else if mark ≤ limit then pure limit else pure 0
        else if raw ≥ limit then pure raw else if mark ≥ limit then pure limit else pure 0) :
          SolanaM UInt64) st = .ok price t := by
    cases hb : buy
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
    · step hTail with _ _ hp
      obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
      refine ⟨_, ?_, hTail⟩
      by_cases hc : slip < mark
      · have hn := lt_iff_toNat.mp hc
        rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt hn), Nat.max_eq_right (by omega)]
      · rw [ite_eq_right hc, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt fun x => hc (lt_iff_toNat.mpr x))]
        rfl
    · obtain ⟨raw0, st0, hAdd, hT0⟩ := (bind_ok_iff ..).mp hTail
      obtain ⟨he, _, rfl⟩ := checkedAdd64_lift hAdd
      exact ⟨raw0, he, hT0⟩
  simp only [← apply_ite (pure : UInt64 → SolanaM UInt64)] at hTail'
  obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp hTail'
  refine ⟨?_, hZero, hSp, hMem⟩
  rw [← hSlipNat, ← he, hPrice]
  simp only [beq_iff_eq, ge_iff_le, le_iff_toNat]
  repeat (first | split | rfl)

end Limit

section Amm
open OracleAmmMatcher OracleAdapter
def AmmFeedAccepted (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeClock beforeParse afterParse : SvmState)
    (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs beforeClock = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence
private theorem findPflLegSlotLoop_pure (fData mid i : UInt64) :
    PureM (OracleAmmMatcher.findPflLegSlotLoop fData mid i) := by
  intro s r s' h
  unfold OracleAmmMatcher.findPflLegSlotLoop at h
  by_cases hi : i < MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte] at h
  · svm_peel_ext_all h
    by_cases hm : ((s.readU8 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.active) != 0 &&
        s.readU64 (fData + PflOff.headerSize + i * PflOff.legStride + LegOff.marketId) == mid) = true)
    · simp only [hm, ↓reduceIte] at h
      exact ((pure_ok_iff ..).mp h).2
    · simp only [hm] at h
      exact findPflLegSlotLoop_pure fData mid (i + 1) _ r s' h
  · exact ((pure_ok_iff ..).mp h).2
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  have hMax : MAX_LEGS.toNat = 8 := rfl
  svm_u64_arith
instance (fData mid i : UInt64) : PureOp (OracleAmmMatcher.findPflLegSlotLoop fData mid i) :=
  ⟨findPflLegSlotLoop_pure fData mid i⟩
def AmmQuoteBounds (d slot portfolio : Ptr) (mid maxQty mark maxMove : UInt64)
    (mode takerLong : UInt8) (s t maxFillState : SvmState) : Prop :=
    ∃ (invSlot : UInt64) (deltaState afterDelta : SvmState) (delta : UInt64),
      findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      mulDiv64 mark maxMove BPS_DEN deltaState = .ok delta afterDelta ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let raw := min maxQty.toNat cap
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      let price := (t.readU64 (d + AmmOff.quotesBase)).toNat
      let lo := if delta.toNat < mark.toNat then mark.toNat - delta.toNat else 1
      0 < price ∧ price ≤ MAX_PRICE.toNat ∧
      (8 ≤ deltaState.stackSp.toNat → delta.toNat = mark.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
      (reducing = true → qty = min raw inv.toNat ∧ 0 < qty) ∧
      (reducing = false → qty = raw ∧
        (buying = true → mark.toNat ≤ price) ∧ (buying = false → price ≤ mark.toNat) ∧
        (mode ≠ 1 → lo ≤ price ∧ price ≤ mark.toNat + delta.toNat))
/-- `AmmFeedAccepted` with the clock read run from the quote's own entry state `s`. -/
def AmmFeedAcceptedFrom (s : SvmState) (slot : Ptr) (feed : AccountView) (afterConfidence : SvmState) : Prop :=
  ∃ (beforeParse afterParse : SvmState) (clockSlot clockTs feedPrice confidence maxConfidence : UInt64),
    getClockSlotAndTs s = .ok (clockSlot, clockTs) beforeParse ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner)
      (slot + AmmSlotOff.feedId) (beforeParse.readU8 (slot + AmmSlotOff.feedType))
      ((beforeParse.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false
      (beforeParse.readU64 (slot + AmmSlotOff.maxFeedAge)) clockSlot clockTs beforeParse =
        .ok (feedPrice, confidence) afterParse ∧
    mulDiv64 feedPrice (beforeParse.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterParse =
      .ok maxConfidence afterConfidence ∧ confidence ≤ maxConfidence

end Amm

/-!
# Oracle AMM companion: exact quote clamp
-/
theorem joinUnit {α β : Type} (c : Prop) [Decidable c] (m : SolanaM α) (k : α → SolanaM β) (a : α) :
    (if c then m >>= k else k a) = (if c then m else pure a) >>= k := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, pure_bind]
theorem readIf {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {x y : α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (read : a s = .ok x s)
    (h : (if c then a >>= next else pure y >>= next) s = .ok v t) :
    next (if c then x else y) s = .ok v t := by
  by_cases hc : c
  · obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using h)
    cases read.symm.trans h1
    simpa only [hc, ↓reduceIte] using h2
  · simpa only [hc, ↓reduceIte, pure_bind] using h

section Amm
open OracleAmmMatcher OracleAdapter
private theorem u64_floor_toNat (a b : UInt64) :
    (if a > b then a - b else 1).toNat = if b.toNat < a.toNat then a.toNat - b.toNat else 1 := by
  grind
theorem ammTail {d execPrice fillQty reqSeq : UInt64} {cond : SolanaM Unit} {s0 t : SvmState}
    (hSpan : d.toNat + 32 ≤ 2 ^ 64)
    (h : (cond >>= fun _ => do
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) s0 = .ok () t) :
    t.readU64 (d + AmmOff.quotesBase) = execPrice ∧ t.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty ∧
    t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ t.readU32 (d + AmmOff.status) = 0 ∧
    t.readU64 (d + AmmOff.seq) = reqSeq := by
  skipStep h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
variable {d slot portfolio : Ptr} {feed : AccountView} {seq mid maxQty mark maxMove slotIdx count : UInt64}
  {mode takerLong ramp : UInt8} {s t : SvmState} (hSpan : d.toNat + 32 ≤ 2 ^ 64) (hMark : 0 < mark)
  (h : oracleAmmQuoteBody d slot portfolio feed seq mid maxQty mark maxMove slotIdx count
    mode takerLong ramp s = .ok () t)
include hSpan hMark h
omit hMark in
/-- Whole-quote core: feed chain anchored at `s` plus every `AmmQuoteBounds` clause. -/
private theorem quoteCore : ∃ afterConfidence, AmmFeedAcceptedFrom s slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h
  have h := readIf (a := loadU8 _ _) rfl h
  have h := readIf (a := loadU64 _ _) rfl h
  svm_symexec h 5
  obtain ⟨_, _, h⟩ := bind_pureM_ok h
  obtain ⟨⟨clockSlot, clockTs⟩, beforeParse, hClock, h⟩ := SymExec.step_bind h
  svm_symexec h 4
  obtain ⟨⟨feedPrice, confidence⟩, afterParse, hFeed, h⟩ := SymExec.step_bind h
  obtain ⟨maxConfidence, maxFillState, hMaxConf, h⟩ := SymExec.step_bind h
  obtain ⟨hConf, h⟩ := SymExec.step_require h
  refine ⟨maxFillState, ⟨beforeParse, afterParse, clockSlot, clockTs,
    feedPrice, confidence, maxConfidence, hClock, hFeed, hMaxConf, of_decide_eq_true hConf⟩, ?_⟩
  svm_symexec h 4
  rw [← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨confPad, deltaState, _, h⟩ := SymExec.step_bind h
  obtain ⟨delta, afterDelta, hDelta, h⟩ := SymExec.step_bind h
  obtain ⟨hi, bandState, hHi, h⟩ := SymExec.step_bind h
  have hHiNat := (checkedAdd64_lift hHi).1
  have hDeltaNat (hr : 8 ≤ deltaState.stackSp.toNat) := (Math.mulDiv64_ok_spec _ _ _ _ _ _ hr hDelta).2.1
  refine ⟨invSlot, deltaState, afterDelta, delta, hSlot, hDelta, ?_⟩
  dsimp only
  iterate 2 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  iterate 5 obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  dsimp (config := { zeta := false }) only [flow] at h
  extract_lets -underBinder +onlyGivenNames price at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨_, _, _, h⟩ := SymExec.step_bind h
  let buy : Bool := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let red : Bool := (buy && side == SIDE_LONG && inv > 0) || (!buy && side == SIDE_SHORT && inv > 0)
  let maxFill := maxFillState.readU64 (slot + AmmSlotOff.maxFillQty)
  let raw := if maxQty < maxFill then maxQty else maxFill
  have hRaw : raw.toNat = min maxQty.toNat maxFill.toNat := u64_min_toNat _ _
  have hLo := u64_floor_toNat mark delta
  change _ ∧ _ ∧ _ ∧ (red = true → _) ∧ (red = false → _)
  dsimp (config := { zeta := false }) only [price] at h
  extract_lets -underBinder +onlyGivenNames rawFill fillQty commit at h
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana] at h
  obtain ⟨execP, sCommit, h, hCommit⟩ := SymExec.step_bind h
  simp only [bind_assoc] at h
  dsimp (config := { zeta := false }) only [commit] at hCommit
  obtain ⟨_, _, _, hCommit⟩ := SymExec.step_bind hCommit
  obtain ⟨hPB, hCommit⟩ := SymExec.step_require hCommit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hPB
  obtain ⟨_, _, _, hCommit⟩ := SymExec.step_bind hCommit
  extract_lets -underBinder +onlyGivenNames writeHeader at hCommit
  simp only [← bind_assoc, ← TypedEwmaAndOcoSpecs.ite_bind_solana, joinUnit] at hCommit
  obtain ⟨hp, hq, _, _, _⟩ := ammTail hSpan hCommit
  obtain ⟨hpos, hmax⟩ := hPB
  by_cases hRed : red = true
  · have ht := hRed
    simp only [red, side, inv, leg, buy] at ht
    simp only [ht, ↓reduceIte] at h
    (iterate 2 skipStep h)
    obtain ⟨hqPos, _⟩ := SvmPeel.bind_require_ok h
    svm_norm_guard hqPos
    refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, fun _ => ?_, fun hF => nomatch hRed.symm.trans hF⟩
    refine ⟨?_, hq ▸ lt_iff_toNat.mp hqPos⟩
    rw [hq, ← hRaw]
    dsimp only [fillQty, rawFill]
    simp only [ht, Bool.true_and, decide_eq_true_eq, Nat.min_comm]
    simpa [raw, inv, maxFill, leg] using u64_min_toNat inv raw
  · have hFalse : red = false := Bool.eq_false_iff.mpr hRed
    have hz := hFalse
    simp only [red, side, inv, leg, buy] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    have hqFalse : fillQty = raw := by
      dsimp only [fillQty, rawFill]
      simp only [hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
    repeat skipStep h
    cases hb : buy
    all_goals have hb' := hb
    all_goals simp only [buy] at hb'
    · simp only [hb', Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hConfPad, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hConfPad
      step h with edge _ _
      obtain ⟨hPositive, h⟩ := SvmPeel.bind_require_ok h
      svm_norm_guard hPositive
      obtain ⟨hFloor, h⟩ := ite_jp_require_ok h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp h
      have hPN : execP.toNat = (((if mark < feedPrice then mark else feedPrice) - confPad) - edge).toNat :=
        congrArg UInt64.toNat hPrice
      have hBidLe : execP.toNat ≤ mark.toNat := by
        have h1 : (if mark < feedPrice then mark else feedPrice).toNat ≤ mark.toNat :=
          u64_min_toNat mark feedPrice ▸ Nat.min_le_left _ _
        rw [hPN, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hPositive)),
          toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hConfPad))]
        omega
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      rw [hp, hq, hqFalse, hRaw]
      exact ⟨rfl, (fun hT => nomatch hb.symm.trans hT), fun _ => hBidLe, fun hm =>
        ⟨hPN ▸ hLo ▸ le_iff_toNat.mp (of_decide_eq_true (hFloor (bne_iff_ne.mpr hm))),
          Nat.le_trans hBidLe (Nat.le_add_right ..)⟩⟩
    · simp only [hb', ↓reduceIte] at h
      step h with ref _ hRef
      skipStep h
      step h with ask _ hAsk
      obtain ⟨hCeil, h⟩ := ite_jp_require_ok h
      obtain ⟨hPrice, rfl⟩ := (pure_ok_iff ..).mp h
      have hPN : execP.toNat = ask.toNat := congrArg UInt64.toNat hPrice
      have hr := (checkedAdd64_lift hRef).1
      have ha := (checkedAdd64_lift hAsk).1
      have hRefLe : mark.toNat ≤ (if mark > feedPrice then mark else feedPrice).toNat := by
        by_cases hc : feedPrice < mark
        all_goals simp only [hc, ↓reduceIte]
        · exact Nat.le_refl _
        · exact Nat.le_of_not_lt fun h => hc (lt_iff_toNat.mpr h)
      refine ⟨hp ▸ hpos, hp ▸ hmax, hDeltaNat, (fun hT => nomatch hFalse.symm.trans hT), fun _ => ?_⟩
      rw [hp, hq, hqFalse, hRaw]
      refine ⟨rfl, fun _ => by omega, (fun hF => nomatch hb.symm.trans hF),
        fun hm => ⟨?_, hPN ▸ hHiNat ▸ le_iff_toNat.mp (of_decide_eq_true (hCeil (bne_iff_ne.mpr hm)))⟩⟩
      rw [← hLo, hPN]
      by_cases hc : delta < mark
      · rw [ite_eq_left hc, toNat_sub_eq (Nat.le_of_lt (lt_iff_toNat.mp hc))]
        omega
      · rw [ite_eq_right hc]
        exact hPN ▸ hpos
theorem oracleAmm_nonReducing_clamp_exact : ∃ afterConfidence, AmmFeedAccepted slot feed afterConfidence ∧
    AmmQuoteBounds d slot portfolio mid maxQty mark maxMove mode takerLong s t afterConfidence := by
  -- `hMark` is a frozen premise: price positivity now comes from the quote's own `execPrice > 0` gate.
  have _ := hMark
  obtain ⟨st, hf, hB⟩ := quoteCore hSpan h
  exact ⟨st, ⟨s, hf⟩, hB⟩
omit hMark in
/-- Reducing-fill sizing of `oracleAmm_nonReducing_clamp_exact`, with the feed chain anchored at `s`. -/
theorem oracleAmm_reducing_clamp_exact_from : ∃ afterConfidence invSlot,
    AmmFeedAcceptedFrom s slot feed afterConfidence ∧ findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
      let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
      let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
      let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
      let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
      let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
      let cap := (afterConfidence.readU64 (slot + AmmSlotOff.maxFillQty)).toNat
      let qty := (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat
      reducing = true → qty = min (min maxQty.toNat cap) inv.toNat ∧ 0 < qty :=
  let ⟨st, hf, inv, _, _, _, hSlot, _, _, _, _, hR, _⟩ := quoteCore hSpan h
  ⟨st, inv, hf, hSlot, hR⟩

end Amm

/-!
# Percolator vault companion: init, deposit and withdraw checks
-/

section Vault
open PercolatorVault LeanSVM.CPI
/-- A `let x ← if c then a else b` whose continuation `next` was copied into both arms. -/
theorem iteJoin {α β : Type} {c : Prop} [Decidable c] {x y : SolanaM α} {next : α → SolanaM β}
    {s t : SvmState} {v : β} (h : (if c then x >>= next else y >>= next) s = .ok v t) :
    ((if c then x else y) >>= next) s = .ok v t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte] using h
theorem iteJoinPure {β : Type} {c : Prop} [Decidable c] {x : SolanaM Unit} {next : Unit → SolanaM β}
    {s t : SvmState} {v : β} (h : (if c then x >>= next else next ()) s = .ok v t) :
    ((if c then x else pure ()) >>= next) s = .ok v t := by
  by_cases hc : c
  all_goals simpa only [hc, ↓reduceIte, pure_bind] using h
private theorem pvOptIxPure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)
theorem percolatorVault_init_pins_authorities {input : Ptr} {s t : SvmState}
    (h : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee perc matcher : AccountView) (ix : LeanSVM.ByteSlice)
      (prog : Ptr) (delay : UInt64) (zeroed written beforeCpi : SvmState),
      parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog) s ∧
      let d := vault.dataPtr
      let bump := s.readU8 (ix.ptr + 1)
      let count := s.readU8 (ix.ptr + 2)
      OracleAmmMatcher.ammOptIxU64 ix (28 + count.toUInt64 * 8 + 8) (28 + count.toUInt64 * 8) s = .ok delay s ∧
      zeroWords d 0 (PvOff.size >>> 3) s = .ok () zeroed ∧
      (d.toNat + PvOff.size.toNat < 2 ^ 64 →
        ∀ x : UInt64, d.toNat + PvOff.totalShares.toNat ≤ x.toNat →
          x.toNat < d.toNat + PvOff.totalShares.toNat + 8 → zeroed.mem x = 0) ∧
      (do
        storeU32 d PvOff.magic MAGIC_PVAULT
        storeU8 d PvOff.pdaBump bump
        storeU8 d PvOff.allowedCount count
        pubkeyCopy (d + PvOff.percProg) perc.keyPtr
        pubkeyCopy (d + PvOff.dex) dex.keyPtr
        pubkeyCopy (d + PvOff.vaultPortfolio) pfl.keyPtr
        pubkeyCopy (d + PvOff.vaultFeeTok) fee.keyPtr
        pubkeyCopy (d + PvOff.allowedMatcherProg) matcher.keyPtr
        storeU64 d PvOff.lockupSlots (s.readU64 (ix.ptr + 4))
        storeU64 d PvOff.depositCap (s.readU64 (ix.ptr + 12))
        storeU64 d PvOff.minDeposit (s.readU64 (ix.ptr + 20))
        storeU64 d PvOff.withdrawDelaySlots delay) zeroed = .ok () written ∧
      copyPvMarketsLoop (d + PvOff.allowedMarkets) (ix.ptr + 28) 0 count.toUInt64 written = .ok () beforeCpi ∧
      cpiInitPvPortfolio perc dex pfl auth vault.keyPtr bump beforeCpi = .ok () t := by
  unfold handleInitVault at h
  obtain ⟨⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_ext_all h
  obtain ⟨delay, hDelay, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  svm_peel_ext_all h
  step h with checked zeroed hZero
  cases checked
  simp only [← bind_assoc] at h
  obtain ⟨⟨⟩, beforeCpi, hW, hCpi⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, written, hWr, hMarkets⟩ := (bind_ok_iff ..).mp hW
  refine ⟨vault, payer, dex, pfl, auth, fee, perc, matcher, ix, prog, delay, zeroed, written, beforeCpi,
    hp, hDelay, hZero, fun span x hl hh => ?_, ?_, hMarkets, hCpi⟩
  · have hn : (PvOff.size >>> 3).toNat = 38 := rfl
    have hzero : (0 : UInt64).toNat = 0 := rfl
    simp only [PvOff.size, PvOff.totalShares, UInt64.reduceToNat] at span hl hh ⊢
    exact (zeroWords_exact _ _ _ _ _ (by omega) hZero).2.1 x (by omega) (by omega)
  · simpa only [← bind_assoc] using hWr
/-- `loadFreshPvNav` returns `cap = capital + totalLockedMm` of its final state, and `nav = cap` only when the
    position-PnL scan summed to `0`. -/
theorem freshNav {d mCtx : Ptr} {pfl perc : AccountView} {slot cap nav : UInt64} {mode : UInt8} {s t : SvmState}
    (h : loadFreshPvNav d pfl perc mCtx slot mode s = .ok (cap, nav) t) :
    cap.toNat = (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (t.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
    (nav = cap → ∃ st, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 mode s = .ok 0 st) := by
  unfold loadFreshPvNav at h
  svm_peel_ext_all h
  step h with pnl _ hPnl
  svm_peel_ext_all h
  obtain ⟨he, rfl⟩ := (pure_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨MathAuto.toNat_add_eq ‹_›, fun hEq => ⟨_, (by simpa using hEq : pnl = 0) ▸ hPnl⟩⟩
def DepositChecks (input : Ptr) (s : SvmState) : Prop :=
    ∃ (n : UInt64) (vault receipt : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧ AccountView.nextCursor vault s = .ok receipt s ∧
      (s.readU32 (receipt.dataPtr + PvRecOff.magic) = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      ∃ (pfl percProg : AccountView) (mCtx : Ptr) (slot cap : UInt64) (navIn navOut : SvmState),
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 1 navIn = .ok (cap, cap) navOut ∧
        ∃ scanOut, scanPvPflPosPnlLoop pfl.dataPtr mCtx slot 0 0 1 navIn = .ok 0 scanOut
private theorem freshReceiptJoin {α : Type} {magic : UInt32} {receipt : AccountView}
    {a b c d : SolanaM Unit} {existing : SolanaM α} {next : Unit → SolanaM α} {s t : SvmState} {v : α}
    (h : (if (magic == 0) = true then
      AccountView.isSigner receipt >>= fun signed =>
        SolanaM.require signed Err.missingRequiredSignature >>= fun _ =>
          a >>= fun _ => b >>= fun _ => c >>= fun _ => d >>= next
      else existing) s = .ok v t) (other : existing s = .ok v t → ∃ x st, next x st = .ok v t) :
    (magic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧ ∃ x st, next x st = .ok v t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨hn, h⟩
  · obtain ⟨hSig, h⟩ := SvmPeel.bind_require_ok (bind_isSigner_ok h)
    (iterate 4 skipStep h)
    exact ⟨fun _ => bne_iff_ne.mp hSig, (), _, h⟩
  · exact ⟨fun hz => (hn (beq_iff_eq.mpr hz)).elim, other h⟩
private theorem depositChecks {input : Ptr} {s t : SvmState}
    (h : handleDepositVault input s = .ok () t) : DepositChecks input s := by
  unfold handleDepositVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  svm_peel_step_ext h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  svm_peel_ext_all h
  obtain ⟨hSig, _, st0, h⟩ := freshReceiptJoin h fun h => by
    (iterate 5 svm_peel_step_ext h)
    exact ⟨(), _, h⟩
  obtain ⟨_, _, h⟩ := (do_bind_pure_ok_iff (pvOptIxPure _ _ _) ..).mp h
  step h with slot _ _
  step h with _ _ _
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp (iteJoin h)
  step h with mCtx _ _
  (iterate 3 skipStep h)
  obtain ⟨⟨cap, nav⟩, navOut, hNav, h⟩ := (bind_ok_iff ..).mp h
  step h with _ _ _
  svm_peel_step_ext h
  rw [show nav = cap from hg] at hNav
  exact ⟨n, vault, receipt, ix, prog, hp, hReceipt, hSig, _, _, mCtx, slot, cap, _, navOut, hNav, (freshNav hNav).2 rfl⟩
/-- `WithdrawVault`'s `20%` exit gate on a state: no open IM, or `totalIm ≤ (capital + totalLockedMm) / 5`. -/
def PvExitGate (f : Ptr) (t : SvmState) : Prop := t.readU64 (f + PflOff.totalIm) = 0 ∨ (t.readU64 (f +
    PflOff.totalIm)).toNat ≤ ((t.readU64 (f + PflOff.capital)).toNat + (t.readU64 (f + PflOff.totalLockedMm)).toNat) / 5
/-- **`pv_dust_burn_exit_gate_passes`** (Issue #59): with a zero payout the exit gate succeeds and leaves the state
    unchanged for EVERY `totalIm`. Only the `capital + totalLockedMm` sum must fit in a `u64`. -/
theorem pv_dust_burn_exit_gate_passes (f : Ptr) (s : SvmState) (hFit : (s.readU64 (f + PflOff.capital)).toNat +
    (s.readU64 (f + PflOff.totalLockedMm)).toNat < 2 ^ 64) : pvRequireExitGate f 0 s = .ok () s := by
  unfold pvRequireExitGate
  (iterate 3 refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
  exact (bind_ok_iff ..).mpr ⟨_, s, (checkedAdd64_ok_iff ..).mpr ⟨hFit, rfl, MathAuto.toNat_add_eq hFit, rfl⟩, rfl⟩
private theorem exitGate {f : Ptr} {out : UInt64} {s t : SvmState} (h : pvRequireExitGate f out s = .ok () t) :
    t = s ∧ (out ≠ 0 → PvExitGate f t) := by
  unfold pvRequireExitGate at h
  svm_symexec h
  subst hpost
  refine ⟨rfl, fun hn => ?_⟩
  rcases hreq with (hz | hz) | hle
  · exact absurd hz hn
  · exact .inl hz
  · exact .inr (by simpa [MathAuto.toNat_add_eq hadd] using UInt64.le_iff_toNat_le.mp hle)
/-- Build the `WithdrawPos` cursor for the 11 fixed `handleWithdrawVault` account slots. -/
def withdrawCursor (vault receipt owner destTok dex pfl auth mint dexVault tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (prog : Ptr) : LeanSVM.Verify.Query.Cursor WithdrawPos :=
  ⟨fun i => match i with
    | .vault => vault
    | .receipt => receipt
    | .owner => owner
    | .destTok => destTok
    | .dex => dex
    | .vaultPfl => pfl
    | .vaultAuthPda => auth
    | .mint => mint
    | .dexVault => dexVault
    | .tokProg => tokProg
    | .percProg => percProg, ix, prog⟩
/-- Peel `withdrawQuery.run`: state is unchanged, all 18 `WithdrawRead` fields match `s`, and the
    receipt-owner signature and magic/binding checks hold. -/
theorem withdrawQuery_run_ok {p : LeanSVM.Verify.Query.Cursor WithdrawPos} {s sQ : SvmState}
    {a : WithdrawRead} (h : withdrawQuery.run p s = .ok a sQ) :
    sQ = s ∧
    s.readU8 (p.slot .owner + ABI.accIsSignerOffset) ≠ 0 ∧
    accOwner s (p.slot .receipt) = readPubkey s p.pid ∧
    s.readU32 ((p.slot .receipt).dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
    readPubkey s ((p.slot .receipt).dataPtr + PvRecOff.vault) = accKey s (p.slot .vault) ∧
    readPubkey s ((p.slot .receipt).dataPtr + PvRecOff.owner) = accKey s (p.slot .owner) ∧
    a = ⟨s.readU64 (p.ix.ptr + 1),
      s.readU64 ((p.slot .vault).dataPtr + PvOff.lockupSlots),
      s.readU64 ((p.slot .vault).dataPtr + PvOff.totalPendingShares),
      s.readU64 ((p.slot .vault).dataPtr + PvOff.totalShares),
      s.readU64 ((p.slot .vault).dataPtr + PvOff.withdrawDelaySlots),
      s.readU8 ((p.slot .vault).dataPtr + PvOff.pdaBump),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.lastDepositSlot),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.pendingWithdrawShares),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.shares),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.withdrawUnlockSlot),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.withdrawRequestSlot),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.exitCapPayout),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.minShares),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.lastAccrualSlot),
      s.readU64 ((p.slot .receipt).dataPtr + PvRecOff.cumShareSlots),
      s.readU64 ((p.slot .vaultPfl).dataPtr + PflOff.totalIm),
      s.readU64 ((p.slot .vaultPfl).dataPtr + PflOff.capital),
      s.readU64 ((p.slot .vaultPfl).dataPtr + PflOff.totalLockedMm)⟩ := by
  have qBind : ∀ {α β} (q : LeanSVM.Verify.Query WithdrawPos 9 α)
      (f : α → LeanSVM.Verify.Query WithdrawPos 9 β) (p : LeanSVM.Verify.Query.Cursor WithdrawPos),
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) := fun _ _ _ => rfl
  simp only [withdrawQuery, qBind, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.same,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.specialize,
    LeanSVM.Verify.Query.size, LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.pure,
    LeanSVM.Verify.Query.Key.ptr, Pure.pure, pvCheckTokenProg] at h
  svm_peel_ext_all h
  obtain ⟨haEq, rfl⟩ := (pure_ok_iff ..).mp h
  exact ⟨rfl, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, haEq⟩
/-- Factor `withdrawVaultWrites`/`withdrawReceiptWrites` emission ahead of any continuation `k`. -/
theorem withdrawWrites_bind (vault receipt : AccountView) (slot : UInt64)
    (a : WithdrawRead) (b : WithdrawPlan) (st : SvmState) (k : SolanaM Unit) :
    ((withdrawVaultWrites a slot b).emit (AccountView.dataPtr vault)
      ((withdrawReceiptWrites a slot b).emit (AccountView.dataPtr receipt) k)) st =
    (((withdrawVaultWrites a slot b).emit (AccountView.dataPtr vault)
      ((withdrawReceiptWrites a slot b).emit (AccountView.dataPtr receipt) (pure ()))) >>= fun _ => k) st := by
  simp only [withdrawVaultWrites, withdrawReceiptWrites, Writes.put, Writes.nil, bind_assoc, pure_bind]
/-- `handleWithdrawVault` share/NAV bounds plus the Issue #59 exit gate, as one chain of the handler's own steps.
    `receipt`, `owner` and `pfl` are the handler's accounts (cursor chain from `vault` at entry state `s`). `a` is
    read from `s` by `withdrawQuery`, `b` is computed from `a` and `slot` by `withdrawComputeRun` on `navOut` into
    `queueOut`, and `mid` is the state right after the vault/receipt writes (and optional auto-close). A zero
    `b.payout` (dust burn) ends in `mid` itself: no Core CPI ran and the gate changed nothing
    (`pv_dust_burn_exit_gate_passes`: it passes for every `totalIm`), so `vaultPfl` equity and `totalIm` are those of
    `mid`. A positive `b.payout` must leave the final state inside `PvExitGate`. -/
def WithdrawChecks (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseIxOnly input s = .ok (n, vault, ix, prog) s ∧
      ∃ (receipt owner destTok dex pfl auth mint dexVault tokProg percProg : AccountView)
          (mktStart mCtx : Ptr) (slot nMk cap capNav nav live : UInt64)
          (a : WithdrawRead) (b : WithdrawPlan)
          (clkOut navIn freshOut navOut queueIn queueOut afterWrites mid : SvmState),
        vault.nextCursor s = .ok receipt s ∧ receipt.nextCursor s = .ok owner s ∧ owner.nextCursor s = .ok destTok s ∧
        destTok.nextCursor s = .ok dex s ∧ dex.nextCursor s = .ok pfl s ∧ pfl.nextCursor s = .ok auth s ∧
        auth.nextCursor s = .ok mint s ∧ mint.nextCursor s = .ok dexVault s ∧ dexVault.nextCursor s = .ok tokProg s ∧
        tokProg.nextCursor s = .ok percProg s ∧
        withdrawQuery.run (withdrawCursor vault receipt owner destTok dex pfl auth mint dexVault tokProg percProg
          ix prog) s = .ok a s ∧
        PercolatorVault.getClockSlot s = .ok slot clkOut ∧
        pvDepositMktCount vault.dataPtr pfl (n - 1) clkOut = .ok nMk clkOut ∧
        (if n > 11 then percProg.nextCursor else pure 0) clkOut = .ok mktStart clkOut ∧
        (do let m ← stackAlloc 24
            storeU64 m 0 mktStart
            storeU64 m 8 percProg.keyPtr
            storeU64 m 16 nMk
            pure m) clkOut = .ok mCtx navIn ∧
        loadFreshPvNav vault.dataPtr pfl percProg mCtx slot 0 navIn = .ok (capNav, nav) freshOut ∧
        capNav.toNat = (freshOut.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
          (freshOut.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat ∧
        pvCheckDepositSpotAligned vault.dataPtr pfl percProg mCtx true freshOut = .ok () navOut ∧
        withdrawComputeRun a slot navOut = .ok b queueOut ∧
        a.burnSh = s.readU64 (ix.ptr + 1) ∧ a.totSh = s.readU64 (vault.dataPtr + PvOff.totalShares) ∧
        a.delay = s.readU64 (vault.dataPtr + PvOff.withdrawDelaySlots) ∧
        a.freeCap = s.readU64 (pfl.dataPtr + PflOff.capital) ∧
        a.lockedMm = s.readU64 (pfl.dataPtr + PflOff.totalLockedMm) ∧
        cap = a.freeCap + a.lockedMm ∧ cap.toNat = a.freeCap.toNat + a.lockedMm.toNat ∧
        0 < a.burnSh ∧ a.burnSh ≤ a.totSh ∧ DEAD_PV_SHARES ≤ a.totSh - a.burnSh ∧
        mulDiv64 a.burnSh cap a.totSh navOut = .ok live queueIn ∧
        (8 ≤ navOut.stackSp.toNat →
          live.toNat = pvWithdrawPayoutNat a.burnSh.toNat a.totSh.toNat cap.toNat ∧ live.toNat ≤ cap.toNat) ∧
        (a.delay > 0 → 0 < a.pendingSh ∧ a.burnSh ≤ a.pendingSh ∧ a.unlockSlot ≤ slot) ∧
        b.payout ≤ live ∧
        b.newVaultPend = a.curPend - (if a.burnSh ≥ a.pendingSh then a.pendingSh else a.burnSh) ∧
        b.newTotSh = a.totSh - a.burnSh ∧ b.newRecSh = a.curSh - a.burnSh ∧
        b.newCum = pvAccrueCum a.cum a.curSh a.pendingSh slot a.lastAccrual ∧
        b.newRecPend = (if a.burnSh ≥ a.pendingSh then 0 else a.pendingSh - a.burnSh) ∧
        ((withdrawVaultWrites a slot b).emit vault.dataPtr
          ((withdrawReceiptWrites a slot b).emit receipt.dataPtr (pure ()))) queueOut = .ok () afterWrites ∧
        (if b.newRecSh == 0 then pvCloseReceipt receipt owner else pure ()) afterWrites = .ok () mid ∧
        (b.payout = 0 → t = mid) ∧ (b.payout ≠ 0 → PvExitGate pfl.dataPtr t)
private theorem withdrawChecks {input : Ptr} {s t : SvmState}
    (h : handleWithdrawVault input s = .ok () t) : WithdrawChecks input s t := by
  unfold handleWithdrawVault at h
  obtain ⟨⟨n, vault, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  dsimp only at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨receipt, hReceipt, h⟩ := bind_pureM_ok h
  obtain ⟨owner, hOwner, h⟩ := bind_pureM_ok h
  obtain ⟨destTok, hDest, h⟩ := bind_pureM_ok h
  obtain ⟨dex, hDex, h⟩ := bind_pureM_ok h
  obtain ⟨pfl, hPfl, h⟩ := bind_pureM_ok h
  obtain ⟨auth, hAuth, h⟩ := bind_pureM_ok h
  obtain ⟨mint, hMint, h⟩ := bind_pureM_ok h
  obtain ⟨dexVault, hDexV, h⟩ := bind_pureM_ok h
  obtain ⟨tokProg, hTok, h⟩ := bind_pureM_ok h
  obtain ⟨percProg, hPerc, h⟩ := bind_pureM_ok h
  (iterate 11 obtain ⟨_, _, h⟩ := bind_pureM_ok h)
  dsimp only [LeanSVM.Verify.Query.CpiUpdate2.run, PercolatorVault.withdrawAction,
    PercolatorVault.withdrawCompute] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨a, sQ, ha, h1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, _, _, _, _, _, haEq⟩ := withdrawQuery_run_ok ha
  dsimp only [withdrawClock] at h1
  obtain ⟨slot, navOut, hClk, h2⟩ := (bind_ok_iff ..).mp h1
  obtain ⟨slot', clkOut, hClock, hClk⟩ := (bind_ok_iff ..).mp hClk
  replace hClk := SvmPeel.bind_loadU64_ok hClk
  unfold pvDepositMktCount at hClk
  obtain ⟨nMk, hMk, hClk⟩ := bind_pureM_ok hClk
  obtain ⟨mktStart, hMs, hClk⟩ := bind_pureM_ok (iteJoin hClk)
  obtain ⟨mCtx, navIn, hCtx, hClk⟩ := (bind_ok_iff ..).mp (show ((stackAlloc 24 >>= fun m =>
      storeU64 m 0 _ >>= fun _ => storeU64 m 8 _ >>= fun _ => storeU64 m 16 _ >>= fun _ => pure m) >>= _) clkOut = _ by
    simp only [bind_assoc, pure_bind]
    exact hClk)
  replace hClk := SvmPeel.bind_loadU64_ok hClk
  (iterate 2 obtain ⟨_, -, hClk⟩ := bind_pureM_ok hClk)
  obtain ⟨⟨capNav, nav⟩, freshOut, hNav, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨⟨⟩, navOut', hSpot, hClk⟩ := (bind_ok_iff ..).mp hClk
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hClk
  obtain ⟨b, queueOut, hCompOrig, h3⟩ := (bind_ok_iff ..).mp h2
  have hComp := hCompOrig
  dsimp only [withdrawComputeRun] at hComp
  obtain ⟨_, hComp⟩ := SvmPeel.bind_checkedAdd64_ok hComp
  obtain ⟨_, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨_, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨_, hComp⟩ := SvmPeel.bind_checkedSub64_ok hComp
  obtain ⟨hb, hComp⟩ := SvmPeel.bind_require_ok hComp
  svm_norm_guard hb
  obtain ⟨hCapFit, hComp⟩ := SvmPeel.bind_checkedAdd64_ok hComp
  obtain ⟨live, queueIn, hLive, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hDelay1, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨hDelay2, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨hDelay3, hComp⟩ := SvmPeel.bind_require_ok hComp
  obtain ⟨usedCap, _, hUsed, hComp⟩ := (bind_ok_iff ..).mp hComp
  obtain ⟨hbEq, rfl⟩ := (pure_ok_iff ..).mp hComp
  rw [withdrawWrites_bind] at h3
  obtain ⟨⟨⟩, afterWrites, hW, h4⟩ := (bind_ok_iff ..).mp h3
  dsimp only [PercolatorVault.withdrawAfter] at h4
  obtain ⟨⟨⟩, mid, hMid, h5⟩ := (bind_ok_iff ..).mp (iteJoinPure h4)
  have hBurnTotal : a.burnSh.toNat ≤ a.totSh.toNat :=
    Nat.le_trans (le_iff_toNat.mp hb.1.1.2) (le_iff_toNat.mp hb.1.2)
  have hPlan : b.payout ≤ live ∧
      b.newVaultPend = a.curPend - (if a.burnSh ≥ a.pendingSh then a.pendingSh else a.burnSh) ∧
      b.newTotSh = a.totSh - a.burnSh ∧ b.newRecSh = a.curSh - a.burnSh ∧
      b.newCum = pvAccrueCum a.cum a.curSh a.pendingSh slot a.lastAccrual ∧
      b.newRecPend = (if a.burnSh ≥ a.pendingSh then 0 else a.pendingSh - a.burnSh) := by
    rw [hbEq]
    dsimp only [mkWithdrawPlan]
    refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
    split
    · split
      · exact UInt64.le_refl _
      · exact UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr
          (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (by assumption))))
    · exact UInt64.le_refl _
  refine ⟨n, vault, ix, prog, hp, receipt, owner, destTok, dex, pfl, auth, mint, dexVault, tokProg, percProg,
    mktStart, mCtx, slot, nMk, a.freeCap + a.lockedMm, capNav, nav, live, a, b, clkOut, navIn, freshOut, navOut,
    queueIn, queueOut, afterWrites, mid,
    hReceipt, hOwner, hDest, hDex, hPfl, hAuth, hMint, hDexV, hTok, hPerc, ha, hClock, hMk, hMs, hCtx,
    hNav, (freshNav hNav).1, hSpot,
    hCompOrig, congrArg WithdrawRead.burnSh haEq, congrArg WithdrawRead.totSh haEq,
    congrArg WithdrawRead.delay haEq, congrArg WithdrawRead.freeCap haEq, congrArg WithdrawRead.lockedMm haEq,
    rfl, MathAuto.toNat_add_eq hCapFit, hb.1.1.1, le_iff_toNat.mpr hBurnTotal, hb.2,
    hLive, fun room => ?_, ?_, hPlan.1, hPlan.2.1, hPlan.2.2.1, hPlan.2.2.2.1, hPlan.2.2.2.2.1, hPlan.2.2.2.2.2,
    hW, hMid, ?_⟩
  · have htPos : a.totSh.toNat ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_iff_toNat.mp hb.1.1.1) hBurnTotal)
    have hEq := (Math.mulDiv64_ok_spec _ _ _ _ _ _ room hLive).2.1
    have he : live.toNat = pvWithdrawPayoutNat a.burnSh.toNat a.totSh.toNat (a.freeCap + a.lockedMm).toNat := by
      simp only [pvWithdrawPayoutNat, htPos, ↓reduceIte]
      exact hEq
    exact ⟨he, he ▸ pv_withdraw_le_capital _ _ _ hBurnTotal⟩
  · intro hDel
    have hDelNe : a.delay ≠ 0 := (UInt64.ne_of_lt hDel).symm
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hDelNe, false_or] at hDelay1 hDelay2 hDelay3
    exact ⟨hDelay1, hDelay2, hDelay3⟩
  · rcases (do_ite_ok_iff ..).mp h5 with ⟨hc, h6⟩ | ⟨hc, h6⟩
    · (repeat skipStep h6)
      refine ⟨fun hz => absurd (hz ▸ hc) (by decide), fun hn => ?_⟩
      rcases (do_ite_ok_iff ..).mp h6 with ⟨_, h7⟩ | ⟨_, h7⟩
      · (iterate 2 skipStep h7)
        exact (exitGate h7).2 hn
      · skipStep h7
        exact (exitGate h7).2 hn
    · exact ⟨fun _ => (exitGate h6).1, fun hn => absurd (UInt64.pos_iff_ne_zero.mpr hn) hc⟩
theorem percolatorVault_deposit_withdraw_nav_bounds {input : Ptr} {s t : SvmState} :
    (handleDepositVault input s = .ok () t → DepositChecks input s) ∧
    (handleWithdrawVault input s = .ok () t → WithdrawChecks input s t) :=
  ⟨depositChecks, withdrawChecks⟩

end Vault

/-!
# Limit matcher fill gates and Core outflow companion
-/

section Limit
open Percolator.LimitMatcher
theorem continueOnFill {c : Prop} [Decidable c] {next : SolanaM Bool} {s t : SvmState}
    (h : (if c then pure false else next) s = .ok true t) : ¬ c ∧ next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, bad⟩ | good
  · exact absurd ((pure_ok_iff ..).mp bad).1 (by decide)
  · exact good
theorem optionalFillChecks {p q r u : Prop} [Decidable p] [Decidable q] [Decidable r] [Decidable u]
    {next : SolanaM Bool} {s t : SvmState}
    (h : (if p then if q then pure false else if r then pure false else if u then pure false else next
      else next) s = .ok true t) : next s = .ok true t := by
  rcases (do_ite_ok_iff ..).mp h with ⟨_, h⟩ | ⟨_, h⟩
  · exact (continueOnFill (continueOnFill (continueOnFill h).2).2).2
  · exact h
private theorem stopDir {x : UInt8} {trig : Bool} {p q : Prop} [Decidable p] [Decidable q]
    {next : SolanaM Bool} {s t : SvmState} (ht : trig = false)
    (h : (if (!trig && !decide (if (x != 0) = true then p else q)) = true then pure false else next) s = .ok true t) :
    (x ≠ 0 → p) ∧ (¬ x ≠ 0 → q) := by
  obtain ⟨hf, _⟩ := continueOnFill h
  exact ⟨fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht]),
         fun hb => Classical.not_not.mp fun hn => hf (by simp [hb, hn, ht])⟩
open Lean Elab Tactic Meta in
local elab "cont_if " h:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← instantiateMVars (← getLocalDeclFromUserName h.getId).type).eq? | throwError "ci"
  if (← whnfCore lhs.appFn!).isAppOf ``ite then
    evalTactic (← `(tactic| (obtain ⟨_, $h:ident⟩ := continueOnFill $h)))
  else throwError "ci: not ite"
theorem limitMatcher_stop_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  skipStep h
  have h := optionalFillChecks h
  dsimp only
  constructor
  all_goals
    intro hT
    simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
    exact stopDir (by simp [hu]) h
theorem limitMatcher_trailing_trigger_direction {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    s.readU8 (order + OrdOff.orderType) = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta) := by
  unfold tryFillOrderSlot at h
  repeat (first | svm_peel_step_ext h | cont_if h)
  step h with _ s1 hMax
  have hSp1 : 8 ≤ s1.stackSp.toNat := by
    have ⟨_, _, hsp, _⟩ := Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMax
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rcases hsp with hsp | hsp
    · rw [hsp]
      omega
    · rw [hsp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h8]
      omega
  have h := optionalFillChecks h
  dsimp only
  intro hT
  simp +decide only [hT, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := continueOnFill h
  step h with delta s2 hDelta
  have ⟨h1, h2⟩ := stopDir (by simp [hu]) h
  exact ⟨delta, (Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hSp1 hDelta).2.1, h1, fun hb => by simpa using h2 hb⟩
/-- Untriggered stop/take-profit/trailing orders can only fill when their exact trigger condition holds
    (with trailing-stop `delta` equal to `⌈trigger * trailBps / BPS_DEN⌉`). -/
theorem tryFillOrderSlot_untriggered_stop_requires_trigger
    {book offer qOff idx now : UInt64} {s t : SvmState}
    (hSp : 16 ≤ s.stackSp.toNat)
    (h : tryFillOrderSlot book offer qOff idx now s = .ok true t)
    (hu : s.readU8 (orderPtrAt book idx + OrdOff.flags) &&& OrdFlag.triggered = 0) :
    let order := orderPtrAt book idx
    let buy := s.readU8 (order + OrdOff.makerIsBuy) ≠ 0
    let mark := s.readU64 (offer + 32)
    let trigger := s.readU64 (order + OrdOff.triggerPrice)
    let trailBps := s.readU64 (order + OrdOff.paramA)
    let kind := s.readU8 (order + OrdOff.orderType)
    (kind = OrdType.stopLoss → (buy → trigger ≤ mark) ∧ (¬ buy → mark ≤ trigger)) ∧
    (kind = OrdType.takeProfit → (buy → mark ≤ trigger) ∧ (¬ buy → trigger ≤ mark)) ∧
    (kind = OrdType.trailingStop →
      ∃ delta : UInt64,
        delta.toNat = (trigger.toNat * trailBps.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat ∧
        (buy → trigger + delta ≤ mark) ∧ (¬ buy → delta < trigger ∧ mark ≤ trigger - delta)) :=
  ⟨(limitMatcher_stop_trigger_direction h hu).1, (limitMatcher_stop_trigger_direction h hu).2,
    limitMatcher_trailing_trigger_direction hSp h hu⟩

end Limit

section Core
open Percolator.Core Percolator.Core.VaultOps Percolator.Core.Kernels Percolator.Verify.TypedChainComposition
private instance (d : Ptr) (m v t : AccountView) : PureOp (checkDexVaultAndMint d m v t) := ⟨by pure_auto⟩
private theorem vaultKeys {d : Ptr} {mint vault tok : AccountView} {u : Unit} {s t : SvmState}
    (h : checkDexVaultAndMint d mint vault tok s = .ok u t) : accKey s vault = readPubkey s (Dex.ptr_vaultPda d) := by
  unfold checkDexVaultAndMint at h
  svm_peel_ext_all h
  assumption
private theorem signedTail {rd gb : SolanaM UInt8} {f : UInt8 → UInt8 → SolanaM Unit} {s t : SvmState}
    (h : (rd >>= fun dec => gb >>= f dec) s = .ok () t) : ∃ dec bump st, f dec bump st = .ok () t :=
  let ⟨dec, _, _, h⟩ := (bind_ok_iff ..).mp h
  let ⟨bump, st, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨dec, bump, st, h⟩
def SignedVaultTransfer (dex vault mint dest tok : AccountView) (amount : UInt64) (t : SvmState) : Prop :=
  ∃ (dec bump : UInt8) (beforeCpi : SvmState),
    LeanSVM.CPI.tokenTransferCheckedSigned tok vault mint dest vault amount dec
      TAG_DEX_VAULT dex.keyPtr bump beforeCpi = .ok () t
def CollateralSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (trail : Ptr)
        (count : UInt64) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      parseStrict7Trail input PErr.aliasedAccounts s =
        .ok (dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let amount := s.readU64 (ix.ptr + 1)
      0 < amount ∧ SignedVaultTransfer dex vault mint dest tok amount t
def MarketVaultSigner (authPtr : Ptr → Ptr) (cashOff : Ptr) (input : Ptr) (s t : SvmState) : Prop :=
  ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
    VaultTransferAccs.unpack input s = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) s ∧
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (authPtr subject.dataPtr) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let amount := s.readU64 (ix.ptr + 1)
    0 < amount ∧ amount ≤ s.readU64 (subject.dataPtr + cashOff) ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev InsuranceSigner := MarketVaultSigner Market.ptr_insuranceAuth Market.insuranceOff
def RewardSigner (input : Ptr) (s t : SvmState) : Prop :=
    ∃ (dex subject auth dest mint vault tok : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
      RewardTransferAccs.unpack input s = .ok (dex, subject, auth, mint, vault, dest, tok, ix, prog) s ∧
      s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
      accKey s auth = readPubkey s (Market.ptr_rewardRecipient subject.dataPtr) ∧
      accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
      let requested := s.readU64 (ix.ptr + 1)
      let available := s.readU64 (subject.dataPtr + Market.rewardAccruedOff)
      let amount := if (requested == 0) = true then available else requested
      0 < amount ∧ amount ≤ available ∧ SignedVaultTransfer dex vault mint dest tok amount t
abbrev BufferSigner := MarketVaultSigner Market.ptr_bufferAuth Market.bufferOff
local macro "peel_core" n:num pat:rcasesPat hp:ident h:ident : tactic => `(tactic| (
  obtain ⟨$pat, $hp, $h⟩ := bind_pureM_ok $h
  dsimp only at *
  svm_peel_ext_all $h
  (iterate $n skipStep $h)))
private theorem withdraw_read_ok {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s wRd : SvmState} {rRead : Percolator.Core.Impl.WithdrawRead}
    (hRd : Percolator.Core.Impl.withdrawAction.read.run
      ⟨fun i => match i with
        | .dex => dex | .pfl => subject | .owner => auth | .dest => dest
        | .mint => mint | .vault => vault | .tok => tok, ix, prog⟩ s = .ok rRead wRd) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    0 < s.readU64 (ix.ptr + 1) ∧ rRead.amount = s.readU64 (ix.ptr + 1) ∧ wRd = s := by
  have hQBind : ∀ {α β}
      (q : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler] at hRd
  simp only [hQBind, hQPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, Percolator.Core.Impl.checkTokenProgQuery] at hRd
  have hWrSt : ∀ {a : AccountView} {b : Bool} {s0 s' : SvmState},
      AccountView.isWritable a s0 = .ok b s' → s' = s0 := by
    intro a b s0 s' hw
    unfold AccountView.isWritable at hw
    obtain ⟨_, _, hR0, hP⟩ := (bind_ok_iff ..).mp hw
    obtain ⟨_, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    exact (pure_ok_iff ..).mp hP |>.2
  obtain ⟨bSg, sSg, hSg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSgT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthSg : s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧ sSg = s := by
    unfold AccountView.isSigner at hSg
    obtain ⟨b0, _, hR0, hP⟩ := (bind_ok_iff ..).mp hSg
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    exact ⟨by simpa using hSgT, rfl⟩
  rw [hAuthSg.2] at hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [hWrSt hEq] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [hWrSt hEq] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bOwn, _, hOwnP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hOwnEqB, hOwnSt⟩ := (pubkeyEq_ok_iff ..).mp hOwnP
  rw [hOwnSt] at hRd
  obtain ⟨hOwnT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hOwnEq : accKey s auth = readPubkey s (PortfolioHeader.ptr_owner subject.dataPtr) :=
    (of_decide_eq_true (hOwnEqB.symm.trans hOwnT)).symm
  obtain ⟨_, _, hTok, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mp hTok).1] at hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bV, _, hVP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hVEqB, hVSt⟩ := (pubkeyEq_ok_iff ..).mp hVP
  rw [hVSt] at hRd
  obtain ⟨hVT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hVEq : accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) :=
    (of_decide_eq_true (hVEqB.symm.trans hVT)).symm
  iterate 3
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨amt, _, hAmt, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAmtEq, hAmtSt⟩ := (loadU64_ok_iff ..).mp hAmt
  rw [hAmtSt] at hRd
  obtain ⟨hPos, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hPos' : 0 < s.readU64 (ix.ptr + 1) := by
    apply of_decide_eq_true
    rw [← hAmtEq]
    exact hPos
  iterate 5
    obtain ⟨_, _, hR1, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU64_ok_iff ..).mp hR1).2] at hRd
  iterate 2
    obtain ⟨_, _, hR2, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU8_ok_iff ..).mp hR2).2] at hRd
  obtain ⟨hReadEq, hRdSt⟩ := (pure_ok_iff ..).mp hRd
  exact ⟨hAuthSg.1, hOwnEq, hVEq, hPos', by
    rw [hReadEq]
    exact hAmtEq, hRdSt⟩

private theorem withdraw_collateral_signer {input : Ptr} {s t : SvmState}
    (h : handleWithdrawCollateral input s = .ok () t) : CollateralSigner input s t := by
  unfold handleWithdrawCollateral at h
  obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
  unfold LeanSVM.Verify.Query.CpiUpdate2.run at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rRead, wRd, hRd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hAuthSg', hOwnEq, hVEq, hPos', hAmtEq, hRdSt⟩ := withdraw_read_ok hRd
  rw [hRdSt] at h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler,
    LeanSVM.Writes.put, LeanSVM.Writes.nil, LeanSVM.Writes.emit,
    LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run, Percolator.Core.Impl.withdrawTransferCall] at h
  iterate 3
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  rw [hAmtEq] at h
  exact ⟨dex, subject, auth, dest, mint, vault, tok, trail, count, ix, prog, hp, hAuthSg', hOwnEq, hVEq, hPos',
    ⟨_, _, _, h⟩⟩

private theorem payout_read_ok {authOff cashOff dexOff : UInt64} {allowZeroAll : Bool}
    {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s wRd : SvmState} {rRead : Percolator.Core.Impl.PayoutRead}
    (hRd : (Percolator.Core.Impl.payoutHandler authOff cashOff dexOff allowZeroAll).read.run
      ⟨fun i => match i with
        | .dex => dex | .state => subject | .auth => auth | .tok => dest
        | .mint => mint | .vault => vault | .tokProg => tok, ix, prog⟩ s = .ok rRead wRd) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (subject.dataPtr + authOff) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let reqAmt := s.readU64 (ix.ptr + 1)
    let avail := s.readU64 (subject.dataPtr + cashOff)
    let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
    0 < amt ∧ amt ≤ avail ∧ rRead.amt = amt ∧ wRd = s := by
  have hQBind : ∀ {α β}
      (q : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α)
      (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 β) p,
      (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
    fun _ _ _ => rfl
  have hQPure : ∀ {α} (a : α) p,
      (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.VaultSlot 9 α).run p = Pure.pure a :=
    fun _ _ => rfl
  dsimp only [Percolator.Core.Impl.payoutHandler, Percolator.Core.Impl.checkOwnedMagicQuery,
    Percolator.Core.Impl.checkDexVaultAndMintQuery, Percolator.Core.Impl.readKey] at hRd
  simp only [hQBind, hQPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
    LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, bind_assoc] at hRd
  have hWrSt : ∀ {a : AccountView} {b : Bool} {s0 s' : SvmState},
      AccountView.isWritable a s0 = .ok b s' → s' = s0 := by
    intro a b s0 s' hw
    unfold AccountView.isWritable at hw
    obtain ⟨_, _, hR0, hP⟩ := (bind_ok_iff ..).mp hw
    obtain ⟨_, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    exact (pure_ok_iff ..).mp hP |>.2
  obtain ⟨bSg, sSg, hSg, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hSgT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthSg : s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧ sSg = s := by
    unfold AccountView.isSigner at hSg
    obtain ⟨b0, _, hR0, hP⟩ := (bind_ok_iff ..).mp hSg
    obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp hR0
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hP
    exact ⟨by simpa using hSgT, rfl⟩
  rw [hAuthSg.2] at hRd
  iterate 4
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [hWrSt hEq] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  iterate 2
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((rawLoadU64_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU32_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadPubkeyAt_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bAuth, _, hAuthP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAuthEqB, hAuthSt⟩ := (pubkeyEq_ok_iff ..).mp hAuthP
  rw [hAuthSt] at hRd
  obtain ⟨hAuthT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hAuthEq : accKey s auth = readPubkey s (subject.dataPtr + authOff) :=
    (of_decide_eq_true (hAuthEqB.symm.trans hAuthT)).symm
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((loadPubkeyAt_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
  rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
  obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨bV, _, hVP, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hVEqB, hVSt⟩ := (pubkeyEq_ok_iff ..).mp hVP
  rw [hVSt] at hRd
  obtain ⟨hVT, hRd⟩ := SvmPeel.bind_require_ok hRd
  have hVEq : accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) :=
    (of_decide_eq_true (hVEqB.symm.trans hVT)).symm
  iterate 3
    obtain ⟨_, _, hEq, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((pubkeyEq_ok_iff ..).mp hEq).2] at hRd
    obtain ⟨_, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨reqAmt, _, hReq, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hReqEq, hReqSt⟩ := (loadU64_ok_iff ..).mp hReq
  rw [hReqSt] at hRd
  obtain ⟨avail, _, hAv, hRd⟩ := (bind_ok_iff ..).mp hRd
  obtain ⟨hAvEq, hAvSt⟩ := (loadU64_ok_iff ..).mp hAv
  rw [hAvSt] at hRd
  obtain ⟨hPos, hRd⟩ := SvmPeel.bind_require_ok hRd
  obtain ⟨hLe, hRd⟩ := SvmPeel.bind_require_ok hRd
  subst hReqEq hAvEq
  iterate 2
    obtain ⟨_, _, hR1, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU64_ok_iff ..).mp hR1).2] at hRd
  iterate 2
    obtain ⟨_, _, hR2, hRd⟩ := (bind_ok_iff ..).mp hRd
    rw [((loadU8_ok_iff ..).mp hR2).2] at hRd
  obtain ⟨hReadEq, hRdSt⟩ := (pure_ok_iff ..).mp hRd
  exact ⟨hAuthSg.1, hAuthEq, hVEq, of_decide_eq_true hPos, of_decide_eq_true hLe,
    by rw [hReadEq], hRdSt⟩

private theorem payout_run_ok {authOff cashOff dexOff : UInt64} {allowZeroAll : Bool}
    {dex subject auth dest mint vault tok : AccountView}
    {ix : LeanSVM.ByteSlice} {prog : Ptr} {s t : SvmState}
    (h : (Percolator.Core.Impl.payoutHandler authOff cashOff dexOff allowZeroAll).run (pure 0)
      ⟨fun i => match i with
        | .dex => dex | .state => subject | .auth => auth | .tok => dest
        | .mint => mint | .vault => vault | .tokProg => tok, ix, prog⟩ s = .ok () t) :
    s.readU8 (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    accKey s auth = readPubkey s (subject.dataPtr + authOff) ∧
    accKey s vault = readPubkey s (Dex.ptr_vaultPda dex.dataPtr) ∧
    let reqAmt := s.readU64 (ix.ptr + 1)
    let avail := s.readU64 (subject.dataPtr + cashOff)
    let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
    0 < amt ∧ amt ≤ avail ∧ SignedVaultTransfer dex vault mint dest tok amt t := by
  unfold LeanSVM.Verify.Query.CpiUpdate2.run at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨rRead, wRd, hRd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hSg, hAuth, hV, hPos, hLe, hAmt, hRdSt⟩ := payout_read_ok hRd
  rw [hRdSt] at h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  dsimp only [Percolator.Core.Impl.payoutHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil,
    LeanSVM.Writes.emit, LeanSVM.Verify.VerifiedCpiHandler.splAfter,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
    LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run, Percolator.Core.Impl.payoutSplCall] at h
  iterate 3
    obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  rw [hAmt] at h
  exact ⟨hSg, hAuth, hV, hPos, hLe, _, _, _, h⟩

theorem core_outflow_ops_exhaustive {input : Ptr} {s t : SvmState} :
    (∀ {w : TypedWorld} (_handlers : WaveHandlers w) {log : List StepRec} {c c' : AccountDb},
      TypedChainTrace w log c c' → w.Inv c →
      ∀ r ∈ log, w.splBal r.post < w.splBal r.pre →
        ∃ o : LiveOp, r.kind = .live o ∧
          (o.code = 7 ∨ o.code = 9 ∨ o.code = 12 ∨ o.code = 21 ∨ o.code = 25)) ∧
    (Core.dispatch input s = .ok () t →
      ∃ (o : LiveOp) (n : UInt64) (firstAcc : AccountView) (ix : LeanSVM.ByteSlice) (prog : Ptr),
        parseIxOnly input s = .ok (n, firstAcc, ix, prog) s ∧
        s.readU8 ix.ptr = o.code ∧ o.handler input s = .ok () t ∧
        (o = .withdrawCollateral → CollateralSigner input s t) ∧ (o = .withdrawInsurance → InsuranceSigner input s t) ∧
        (o = .claimReward → RewardSigner input s t) ∧ (o = .withdrawBuffer → BufferSigner input s t)) := by
  refine ⟨fun {_} H {_ _ _} tr hi => typedChainTrace_no_unauthorized_outflow H tr hi, fun h => ?_⟩
  obtain ⟨o, n, firstAcc, ix, prog, st, hp, _, hop, hRun⟩ := dispatch_ok_exists_op h
  have hs := PureM.parseIxOnly input s _ st hp
  subst st
  have run (o' : LiveOp) (e : o = o') : o'.handler input s = .ok () t := e ▸ hRun
  refine ⟨o, n, firstAcc, ix, prog, hp, hop, hRun, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · exact withdraw_collateral_signer (run _ e)
  · have h : handleWithdrawInsurance input s = .ok () t := run _ e
    unfold handleWithdrawInsurance runVault7 Percolator.Core.Impl.withdrawInsuranceHandler at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩
  · have h : handleClaimReward input s = .ok () t := run _ e
    unfold handleClaimReward runReward7 Percolator.Core.Impl.claimRewardHandler at h
    obtain ⟨⟨dex, subject, auth, mint, vault, dest, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    dsimp only at h
    have hSlotEq :
        (fun i : Percolator.Core.Impl.VaultSlot => match i with
          | .dex => dex | .state => subject | .auth => auth | .mint => mint
          | .vault => vault | .tok => dest | .tokProg => tok) =
        (fun i : Percolator.Core.Impl.VaultSlot => match i with
          | .dex => dex | .state => subject | .auth => auth | .tok => dest
          | .mint => mint | .vault => vault | .tokProg => tok) := by
      funext i
      cases i
      all_goals rfl
    have hCur :
        (⟨(fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .mint => mint
            | .vault => vault | .tok => dest | .tokProg => tok), ix, prog⟩ :
          LeanSVM.Verify.Query.Cursor Percolator.Core.Impl.VaultSlot) =
        ⟨(fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .tok => dest
            | .mint => mint | .vault => vault | .tokProg => tok), ix, prog⟩ :=
      congrArg (fun f => LeanSVM.Verify.Query.Cursor.mk f ix prog) hSlotEq
    have h' : (Percolator.Core.Impl.payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff
          Dex.totalRewardsOff true).run (pure 0)
        ⟨(fun i : Percolator.Core.Impl.VaultSlot => match i with
            | .dex => dex | .state => subject | .auth => auth | .tok => dest
            | .mint => mint | .vault => vault | .tokProg => tok), ix, prog⟩ s = .ok () t :=
      (congrArg (fun cur => (Percolator.Core.Impl.payoutHandler Market.rewardRecipientOff
          Market.rewardAccruedOff Dex.totalRewardsOff true).run (pure 0) cur s) hCur).symm.trans h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h'
    simp only [Bool.true_and] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩
  · have h : handleWithdrawBuffer input s = .ok () t := run _ e
    unfold handleWithdrawBuffer runVault7 Percolator.Core.Impl.withdrawBufferHandler at h
    obtain ⟨⟨dex, subject, auth, dest, mint, vault, tok, ix, prog⟩, hp, h⟩ := bind_pureM_ok h
    obtain ⟨hSg, hAuth, hV, hPos, hLe, hXfer⟩ := payout_run_ok h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hPos hLe hXfer
    exact ⟨dex, subject, auth, dest, mint, vault, tok, ix, prog, hp, hSg, hAuth, hV, hPos, hLe, hXfer⟩

end Core

end Percolator.Verify.AbstractCompanionSuite
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionSuite."
