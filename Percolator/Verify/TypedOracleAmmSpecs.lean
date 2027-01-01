import Percolator.OracleAmmMatcher
import Percolator.Verify.AbstractCompanionSuite
import LeanSVM.Verify.Hygiene
import Percolator.Matchers.Proofs.OracleAmmMatcherDslEq

-- Keep `readU8` opaque to `simp`; the SDK tags `readU8 = mem` as `@[simp]`.
attribute [-simp] LeanSVM.Verify.MemBytes.readU8_mem_byte
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.Verify.DoStep
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractCompanionSuite (u64_min_toNat joinUnit readIf ammTail)
open Percolator.Verify.TypedEwmaAndOcoSpecs (ite_bind_solana)
namespace Percolator.Verify.TypedCompanionStrengthened
def AmmUtilization (post mark feed equity util count : UInt64) (capState : SvmState) : Prop :=
  if util > 0 then ∃ postNot maxNot midState endState,
    mulDiv64Ceil post (if mark > feed then mark else feed) POS_SCALE capState = .ok postNot midState ∧
    mulDiv64 equity util BPS_DEN midState = .ok maxNot endState ∧ postNot ≤ maxNot / count
  else util = 0
/-- Issue #59 entry cap over VALUES: `totalIm` plus the fill's settled IM `max(linearIm, minMm)` (linear part at
    `imBps`, rounded up twice) is `≤ equity / 10`. `AmmRiskCaps` instantiates the values at the entry state. -/
def AmmImEntryCap (totalIm imBps minMm fill ref equity : UInt64) : Prop :=
  ∃ fillNot linIm capState midState endState,
    mulDiv64Ceil fill ref POS_SCALE capState = .ok fillNot midState ∧
    mulDiv64Ceil fillNot imBps BPS_DEN midState = .ok linIm endState ∧
    totalIm.toNat + max linIm.toNat minMm.toNat ≤ (equity / 10).toNat
def AmmRiskCaps (d slot portfolio : Ptr) (feed : AccountView) (mid maxQty mark count : UInt64)
    (mode takerLong ramp : UInt8) (s : SvmState) : Prop :=
  ∃ invSlot equity beforeClock now ts beforeFeed afterFeed feedP feedC maxC afterConf,
    findPflLegSlotLoop portfolio mid 0 s = .ok invSlot s ∧
    checkedAdd64 (s.readU64 (portfolio + PflOff.capital)) (s.readU64 (portfolio + PflOff.totalLockedMm)) s =
      .ok equity beforeClock ∧
    getClockSlotAndTs beforeClock = .ok (now, ts) beforeFeed ∧
    parseOracleFeed feed (slot + AmmSlotOff.feedAccount) (slot + AmmSlotOff.feedOwner) (slot + AmmSlotOff.feedId)
      (beforeFeed.readU8 (slot + AmmSlotOff.feedType)) ((beforeFeed.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0)
      false (beforeFeed.readU64 (slot + AmmSlotOff.maxFeedAge)) now ts beforeFeed = .ok (feedP, feedC) afterFeed ∧
    mulDiv64 feedP (beforeFeed.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN afterFeed = .ok maxC afterConf ∧
    feedC ≤ maxC ∧
    let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
    let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
    let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
    let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
    let reducing := (buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)
    let raw := if maxQty < afterConf.readU64 (slot + AmmSlotOff.maxFillQty) then maxQty
      else afterConf.readU64 (slot + AmmSlotOff.maxFillQty)
    if reducing then
      (mode == 1 || mode == 4) = true ∧ (mode == 1 || (ramp &&& 3) == 0) = true ∧
      0 < min raw.toNat inv.toNat ∧ inv.toNat - min raw.toNat inv.toNat < inv.toNat
    else
      ∃ capState post,
        capState.readU8 (d + AmmOff.paused) = 0 ∧ post.toNat = inv.toNat + raw.toNat ∧
        post ≤ afterConf.readU64 (slot + AmmSlotOff.maxInvQty) ∧
        AmmUtilization post mark feedP equity (capState.readU64 (d + AmmOff.maxUtilBps)) count capState ∧
        AmmImEntryCap (s.readU64 (portfolio + PflOff.totalIm)) (s.readU16 (slot + AmmSlotOff.imBps)).toUInt64
          (s.readU64 (slot + AmmSlotOff.minMm)) raw (if mark > feedP then mark else feedP) equity

end Percolator.Verify.TypedCompanionStrengthened
namespace Percolator.Verify.TypedOracleAmmSpecs
open TypedCompanionStrengthened
theorem ammMarketSlot {d mid i count index : UInt64} {s t : SvmState}
    (h : findAmmMarketSlotLoop d mid i count s = .ok index t) :
    t = s ∧ (index < count → count ≤ MAX_LEGS →
      s.readU64 (d + (AmmOff.allowedMarkets + index * 8)) = mid) := by
  induction i using findAmmMarketSlotLoop.induct count
  all_goals rw [findAmmMarketSlotLoop] at h
  all_goals svm_peel_loop h
  all_goals first
    | solve_by_elim | exact ⟨hpost, fun _ _ => hret ▸ beq_iff_eq.mp hbranch_1⟩
    | exact ⟨hpost, fun lt le => absurd (hret ▸ UInt64.lt_of_lt_of_le lt le) (UInt64.lt_irrefl _)⟩
theorem pure_findAmmMarketSlotLoop (d mid idx count : UInt64) : PureM (findAmmMarketSlotLoop d mid idx count) :=
  fun _ _ _ h => (ammMarketSlot h).1
theorem pure_findPflLegSlotLoop (fData mid idx : UInt64) : PureM (findPflLegSlotLoop fData mid idx) :=
  SvmPeel.PureOp.pureM
theorem quotedFill_le_maxQty (maxQty maxFill ammInv : UInt64) (isReducing : Bool) :
    (let rawFill := if maxQty < maxFill then maxQty else maxFill
     if isReducing && rawFill > ammInv then ammInv else rawFill) ≤ maxQty := by
  svm_u64_arith
/-- The first two checks of `parseOracleFeed` pin the live feed key and owner. -/
theorem parseOracleFeed_pins_feed (feed : AccountView) (kPtr oPtr fPtr : Ptr) (ft : UInt8) (pin stale : Bool)
    (maxAge curSlot curTs price conf : UInt64) {s s' : SvmState}
    (h : parseOracleFeed feed kPtr oPtr fPtr ft pin stale maxAge curSlot curTs s = .ok (price, conf) s') :
    readPubkey s (keyPtr feed) = readPubkey s kPtr ∧ readPubkey s (ownerPtr feed) = readPubkey s oPtr := by
  unfold parseOracleFeed at h
  svm_peel_body h
  exact ⟨by assumption, by assumption⟩
private abbrev AmmHeader (d req maxQty : UInt64) (s : SvmState) : Prop :=
  s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s.readU32 (d + AmmOff.status) = 0 ∧
  s.readU64 (d + AmmOff.seq) = req ∧ s.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty
theorem ammImEntryCap {im bps floor fill ref equity : UInt64} {s t : SvmState}
    (h : requireAmmImEntryCap im bps floor fill ref equity s = .ok () t) :
    AmmImEntryCap im bps floor fill ref equity := by
  unfold requireAmmImEntryCap at h
  obtain ⟨fillNot, midState, hNot, h⟩ := step_bind h
  obtain ⟨linIm, endState, hLin, h⟩ := step_bind h
  svm_symexec h
  have hMax : (if linIm < floor then floor else linIm).toNat = max linIm.toNat floor.toNat := by
    split
    all_goals svm_u64_arith
  exact ⟨fillNot, linIm, s, midState, endState, hNot, hLin,
    hMax ▸ MathAuto.toNat_add_eq hadd ▸ UInt64.le_iff_toNat_le.mp hreq⟩
theorem quoteBody_risk_and_header {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s s' : SvmState}
    (h : oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed
      mode takerIsLong isRamping s = .ok () s') :
    AmmRiskCaps d sPtr fData feedAcc mid maxQty markP nAllowed mode takerIsLong isRamping s ∧
      (SpanValid d AmmOff.size → AmmHeader d reqSeq maxQty s') := by
  obtain ⟨invSlot, hSlot, h⟩ := (do_bind_pure_ok_iff SvmPeel.PureOp.pureM ..).mp h
  have h := readIf (a := loadU8 _ _) rfl h
  have h := readIf (a := loadU64 _ _) rfl h
  svm_symexec h 5
  obtain ⟨equity, beforeClock, hEq, h⟩ := step_bind h
  obtain ⟨⟨now, ts⟩, beforeFeed, hClock, h⟩ := step_bind h
  svm_symexec h 4
  obtain ⟨⟨feedP, feedC⟩, afterFeed, hFeed, h⟩ := step_bind h
  obtain ⟨maxC, afterConf, hMax, h⟩ := step_bind h
  obtain ⟨hConf, h⟩ := step_require h
  svm_symexec h 4
  rw [← ite_bind_solana] at h
  iterate 5 obtain ⟨_, _, _, h⟩ := step_bind h
  extract_lets -underBinder +onlyGivenNames next at h
  simp only [← bind_assoc, joinUnit] at h
  obtain ⟨_, _, _, tail⟩ := step_bind h
  iterate 5 obtain ⟨_, _, _, tail⟩ := step_bind tail
  extract_lets -underBinder +onlyGivenNames mag buying dt flow at tail
  simp only [← bind_assoc, ← ite_bind_solana] at tail
  obtain ⟨_, _, _, tail⟩ := step_bind tail
  dsimp (config := { zeta := false }) only [flow] at tail
  extract_lets -underBinder +onlyGivenNames price at tail
  simp only [← bind_assoc, ← ite_bind_solana] at tail
  obtain ⟨_, _, _, h⟩ := step_bind tail
  constructor
  · refine ⟨invSlot, equity, beforeClock, now, ts, beforeFeed, afterFeed, feedP, feedC, maxC, afterConf,
      hSlot, hEq, hClock, hFeed, hMax, of_decide_eq_true hConf, ?_⟩
    rcases (do_ite_ok_iff ..).mp h with ⟨red, h⟩ | ⟨red, h⟩
    · rw [ite_eq_left red]
      obtain ⟨hMode, h⟩ := step_require h
      obtain ⟨hPaused, h⟩ := step_require h
      obtain ⟨hQty, h⟩ := step_require h
      have hp := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hQty)
      simp only [red, Bool.true_and, decide_eq_true_eq] at hp
      rw [u64_min_toNat, Nat.min_comm] at hp
      exact ⟨hMode, hPaused, hp, Nat.sub_lt (Nat.lt_of_lt_of_le hp (Nat.min_le_right ..)) hp⟩
    · rw [ite_eq_right red]
      simp only [Bool.eq_false_iff.mpr red, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, _, h⟩ := step_bind h
      svm_symexec h
      refine ⟨_, _, hreq, MathAuto.toNat_add_eq hadd, hreq_1, ?_⟩
      unfold AmmUtilization
      split
      · rename_i on
        rw [ite_eq_left on] at h
        obtain ⟨postNot, midState, hNot, h⟩ := step_bind h
        obtain ⟨maxNot, endState, hTotal, h⟩ := step_bind h
        obtain ⟨hUtil, h⟩ := step_require h
        obtain ⟨_, _, hIm, _⟩ := step_bind h
        exact ⟨⟨postNot, maxNot, midState, endState, hNot, hTotal, of_decide_eq_true hUtil⟩, ammImEntryCap hIm⟩
      · rename_i on
        rw [ite_eq_right on] at h
        obtain ⟨_, _, hIm, _⟩ := step_bind h
        exact ⟨UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos (fun p => on (UInt64.lt_iff_toNat_lt.mpr p))),
          ammImEntryCap hIm⟩
  · intro hv
    dsimp (config := { zeta := false }) only [price] at h
    extract_lets -underBinder +onlyGivenNames rawFill fillQty commit at h
    simp only [← bind_assoc, ← ite_bind_solana] at h
    obtain ⟨_, _, _, tail⟩ := step_bind h
    iterate 3 obtain ⟨_, _, _, tail⟩ := step_bind tail
    extract_lets -underBinder +onlyGivenNames writeHeader at tail
    simp only [← bind_assoc, ← ite_bind_solana, joinUnit] at tail
    obtain ⟨_, hFill, hm, hst, hseq⟩ := ammTail
      (by
        simp only [SpanValid, AmmOff.size, UInt64.reduceToNat] at hv
        omega) tail
    exact ⟨hm, hst, hseq, by
      rw [u64_add_assoc, hFill]
      exact quotedFill_le_maxQty ..⟩
/-- Init checks the authority, LP key, risk parameters, external program and first market adapter. -/
theorem oracleAmm_init_pins_lpPfl_and_authorities {input : Ptr} {s s' : SvmState}
    (h : handleInitOracleAmm input s = .ok () s') :
    ∃ (ctx lpPflAcc percProg : AccountView) (progId : Ptr) (n : UInt64) (ix : LeanSVM.ByteSlice),
      Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s ∧ AccountView.nextCursor ctx s = .ok lpPflAcc s ∧
      AccountView.nextCursor lpPflAcc s = .ok percProg s ∧
      AccountView.isSigner ctx s = .ok true s ∧
      (∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      AccountView.isExecutable percProg s = .ok true s ∧
      (∃ b, pubkeyEq (keyPtr percProg) progId s = .ok b s ∧ b = false) ∧
      let paused := s.readU8 (ix.ptr + 1)
      let nMkts8 := s.readU8 (ix.ptr + 2)
      let baseSpread := s.readU64 (ix.ptr + 4)
      let reduceSpread := s.readU64 (ix.ptr + 12)
      let maxSkew := s.readU64 (ix.ptr + 20)
      let impact := s.readU64 (ix.ptr + 28)
      let confMult := s.readU64 (ix.ptr + 36)
      let maxUtil := s.readU64 (ix.ptr + 44)
      let cross := s.readU16 (ix.ptr + 52)
      let tox := s.readU16 (ix.ptr + 54)
      let bas := s.readU16 (ix.ptr + 56)
      let quad := s.readU16 (ix.ptr + 58)
      let vol := s.readU16 (ix.ptr + 60)
      (decide (paused ≤ 1) && decide (nMkts8.toUInt64 ≥ 1) && decide (nMkts8.toUInt64 ≤ MAX_LEGS)) = true ∧
      (decide (baseSpread ≥ 1) && decide (reduceSpread ≤ baseSpread) && decide (baseSpread ≤ BPS_DEN) &&
        decide (cross.toUInt64 ≤ baseSpread) && decide (maxSkew ≤ BPS_DEN) &&
        decide (maxSkew + cross.toUInt64 ≤ baseSpread + reduceSpread) && decide (impact ≤ BPS_DEN) &&
        decide (quad.toUInt64 ≤ BPS_DEN) && decide (tox.toUInt64 ≤ BPS_DEN) &&
        decide (bas.toUInt64 ≤ 50000) && decide (vol.toUInt64 ≤ 50000) &&
        decide (confMult ≥ 10000) && decide (confMult ≤ 50000) &&
        decide (maxUtil ≥ 1) && decide (maxUtil ≤ 20000)) = true ∧
      ∃ (d : Ptr), d = dataPtr ctx ∧ (∃ (sMag : SvmState), sMag.readU32 (d + AmmOff.magic) = MAGIC_MRET) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.lpPfl) (keyPtr lpPflAcc) s1 = .ok () s2) ∧
        (∃ (s1 s2 : SvmState), pubkeyCopy (d + AmmOff.percolatorProg) (keyPtr percProg) s1 = .ok () s2) ∧
        ∃ (adp : AccountView) (mData : Ptr) (sA sB : SvmState), verifyOracleAdapterPda adp mData sA = .ok () sB ∧
          sA.readU32 (dataPtr adp + AdpOff.magic) = MAGIC_ADAPTER ∧
          sA.readU64 (dataPtr adp + AdpOff.ewmaAlphaBps) = 0 ∧
          sA.readU8 (dataPtr adp + AdpOff.flags) &&& FLAG_HYBRID_AH = 0 := by
  unfold handleInitOracleAmm at h
  svm_symexec h
  obtain ⟨nz, hNz, h⟩ := (do_bind_pure_ok_iff (by simp only [ammPubkeyIsZero, SvmPeel.PureOp.pureM]) ..).mp h
  svm_symexec h
  obtain ⟨_, _, h⟩ := (do_bind_pure_ok_iff (by simp only [ammOptIxU64, SvmPeel.PureOp.pureM]) ..).mp h
  iterate 3 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, sMag, hMagic, h⟩ := (bind_ok_iff ..).mp h
  iterate 5 (obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h)
  obtain ⟨_, _, hCopyLp, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hCopyPerc, h⟩ := (bind_ok_iff ..).mp h
  have hlt := UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 1) hreq_11.1.2
  refine ⟨ctx, lpPflAcc, percProg, progId, n, ix, hparse, hcursor, hcursor_1,
    by simp [AccountView.isSigner, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_2],
    ⟨nz, hNz, by simpa using hreq_8⟩,
    by simp [AccountView.isExecutable, LoopAuto.map_ok_iff, rawLoadU8_ok_iff, hreq_9],
    ⟨false, (pubkeyEq_ok_iff ..).mpr ⟨by simp [hreq_10], rfl⟩, rfl⟩,
    by simpa [Bool.and_eq_true] using hreq_11, by simpa [Bool.and_eq_true] using hreq_13,
    dataPtr ctx, rfl, ⟨sMag, (storeU32_ok_iff ..).mp hMagic ▸ readU32_writeU32_same ..⟩,
    ⟨_, _, hCopyLp⟩, ⟨_, _, hCopyPerc⟩, ?_⟩
  unfold initAmmMarketsLoop at h
  svm_symexec h
  obtain ⟨_, _, hadp, _⟩ := (bind_ok_iff ..).mp h
  refine ⟨_, _, _, _, hadp, ?_, ?_, ?_⟩
  all_goals
    unfold verifyOracleAdapterPda at hadp
    svm_peel_fast hadp
  iterate 2 assumption
  rw [show FLAG_HYBRID_AH = (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH) &&& FLAG_HYBRID_AH by decide,
    ← UInt8.and_assoc, ‹_ &&& (FLAG_HAS_QUOTE ||| FLAG_HYBRID_AH) = 0›, UInt8.zero_and]
theorem oracleAmm_match_bounds_and_return_header {input : Ptr} {s s' : SvmState}
    (h : handleOracleAmmQuote input s = .ok () s') :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
      d = dataPtr ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
      s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
      (SpanValid d AmmOff.size →
        s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧
        s'.readU64 (d + AmmOff.seq) = reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧
        ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64) (ft : UInt8) (pin : Bool)
          (maxAge curSlot curTs price conf : UInt64),
          nAllowed = (s.readU8 (d + AmmOff.allowedCount)).toUInt64 ∧
          1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
          parseOracleFeed feedAcc (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)
            (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedId)
            ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧
          readPubkey s0 (keyPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
          readPubkey s0 (ownerPtr feedAcc) =
            readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner)) := by
  rw [handleOracleAmmQuote_eq] at h
  unfold handleOracleAmmQuoteRef at h
  svm_symexec h
  obtain ⟨mSlot, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
  obtain rfl := ((pure_findAmmMarketSlotLoop _ _ _ _) _ _ _ hLoop).symm
  svm_symexec h
  refine ⟨ctx, feedAcc, lpPfl, ix, progId, dataPtr ctx,
    s.readU64 (ix.ptr + 24), s.readU64 (ix.ptr + 32 + 16), hparse, rfl, rfl, rfl, hreq_4, hreq_14, fun hv => ?_⟩
  obtain ⟨risk, header⟩ := quoteBody_risk_and_header h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hFP, _⟩ := risk
  obtain ⟨hm, hst, hq, hf⟩ := header hv
  exact ⟨hm, hst, hq, hf, _, _, mSlot, _, _, _, _, _, _, _, _, rfl, UInt64.le_iff_toNat_le.mp hreq_7.1,
    hreq_7.2, hreq_8, hFP, parseOracleFeed_pins_feed (h := hFP)⟩
theorem oracleAmm_config_requires_authority {input : Ptr} {s s' : SvmState}
    (h : OracleAmmMatcher.dispatch input s = .ok () s') :
    ∃ (op : UInt8), (op = 0 ∨ op = 2 ∨ op = 3 ∨ op = 4) ∧
      (op = 0 → ∃ (ctx lpPflAcc : AccountView), AccountView.isSigner ctx s = .ok true s ∧
        ∃ nz, ammPubkeyIsZero (keyPtr lpPflAcc) s = .ok nz s ∧ nz = false) ∧
      (op = 2 → ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty : UInt64),
        Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧
        reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧
        s.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧
        readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧
        (SpanValid d AmmOff.size →
          s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧
          s'.readU64 (d + AmmOff.seq) = reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty)) := by
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec +split h
  · obtain ⟨ctx, lpPflAcc, _, _, _, _, _, _, _, hSig, hNz, _⟩ :=
      oracleAmm_init_pins_lpPfl_and_authorities h
    exact ⟨0, Or.inl rfl, fun _ => ⟨ctx, lpPflAcc, hSig, hNz⟩, fun h2 => absurd h2 (by decide)⟩
  · obtain ⟨ctx, feed, lp, ix, prog, d, seq, qty, parsed, _, hs, hq, hm, hk, post⟩ :=
      oracleAmm_match_bounds_and_return_header h
    exact ⟨2, by decide, fun h0 => absurd h0 (by decide), fun _ =>
      ⟨ctx, feed, lp, ix, prog, d, seq, qty, parsed, hs, hq, hm, hk, fun hv =>
        let ⟨magic, status, sequence, fill, _⟩ := post hv
        ⟨magic, status, sequence, fill⟩⟩⟩
  · exact ⟨3, by decide, fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · exact ⟨4, by decide, fun h0 => absurd h0 (by decide), fun h2 => absurd h2 (by decide)⟩
  · cases h

end Percolator.Verify.TypedOracleAmmSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOracleAmmSpecs."
