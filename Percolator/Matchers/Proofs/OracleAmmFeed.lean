import Percolator.Matchers.Proofs.OracleAmmMatcherQuoteSvm

/-!
# Percolator.Matchers.Proofs.OracleAmmFeed

Shared pure-helper, clock, `parseOracleFeed` freshness (all 4 feed formats), and quote-tail
readback lemmas for `OracleAmmMatcher` Op 2 (`OracleAmmQuote`).
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.OracleAdapter Percolator.OracleAmmMatcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit

/-! ### 1. Pure Read-Only Helper Specs (`t = s`) -/

theorem ammRequireOk {c : Bool} {e : UInt64} {s t : SvmState}
    (h : SolanaM.require c e s = .ok () t) : c = true ∧ t = s := by
  unfold SolanaM.require at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc, rfl⟩
  · cases h

theorem ammIteBind {α β : Type} {c : Prop} [Decidable c]
    (a b : SolanaM α) (f : α → SolanaM β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split
  · rfl
  · rfl

theorem ammReadIf {α β : Type} {c : Prop} [Decidable c] {a : SolanaM α} {v x : α}
    {f : α → SolanaM β} {s t : SvmState} {r : β}
    (ha : a s = .ok x s)
    (h : (if c then a >>= f else pure v >>= f) s = .ok r t) :
    f (if c then x else v) s = .ok r t := by
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    obtain ⟨y, s1, hy, hf⟩ := step_bind h
    cases ha.symm.trans hy
    exact hf
  · rename_i hc
    simp only [hc, ↓reduceIte]
    simpa [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] using h

private theorem divU128By64_spec {hi lo d r : UInt64} {s t : SvmState}
    (h : divU128By64 hi lo d s = .ok r t) :
    t = s ∧ divU128By64Pure hi lo d = some r := by
  unfold divU128By64 at h
  obtain ⟨_, _, hr, h⟩ := step_bind h
  have ⟨hNZ, hRo⟩ := ammRequireOk hr
  rw [hRo] at h
  unfold divU128By64Pure divU128By64
  have hReq0 : SolanaM.require (d != 0) Err.arithmeticOverflow { mem := fun _ => 0 } =
      .ok () { mem := fun _ => 0 } := by
    simp [SolanaM.require, hNZ, SolanaM.pure]
  simp only [Bind.bind, SolanaM.bind, hReq0]
  split at h
  · rename_i h0
    simp only [h0, ↓reduceIte, pure, SolanaM.pure] at h ⊢
    cases h
    exact ⟨rfl, rfl⟩
  · rename_i h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨_, _, hr2, h⟩ := step_bind h
    have ⟨hLt, hRo2⟩ := ammRequireOk hr2
    rw [hRo2] at h
    cases h
    refine ⟨rfl, ?_⟩
    simp [SolanaM.require, hLt, pure, SolanaM.bind, SolanaM.pure]

private theorem divU128By64Ceil_spec {hi lo d r : UInt64} {s t : SvmState}
    (h : divU128By64Ceil hi lo d s = .ok r t) :
    t = s ∧ divU128By64CeilPure hi lo d = some r := by
  unfold divU128By64Ceil at h
  obtain ⟨q, _, hq, h⟩ := step_bind h
  obtain ⟨hSq, hPure⟩ := divU128By64_spec hq
  rw [hSq] at h
  unfold divU128By64CeilPure
  rw [hPure]
  split at h
  · rename_i hEq
    simp only [hEq, ↓reduceIte]
    cases h
    exact ⟨rfl, rfl⟩
  · rename_i hEq
    simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, _, hr, h⟩ := step_bind h
    have ⟨hNM, hRo⟩ := ammRequireOk hr
    rw [hRo] at h
    simp only [hNM, ↓reduceIte]
    cases h
    exact ⟨rfl, rfl⟩

private theorem scaleU64ToE6_spec {v e r : UInt64} {s t : SvmState}
    (h : scaleU64ToE6 v e s = .ok r t) :
    t = s ∧ scaleU64ToE6Pure v e = some r := by
  unfold scaleU64ToE6 at h
  obtain ⟨_, _, hr, h⟩ := step_bind h
  have ⟨hLe, hRo⟩ := ammRequireOk hr
  rw [hRo] at h
  have hLe' : e ≤ 18 := by simpa [decide_eq_true_eq] using hLe
  unfold scaleU64ToE6Pure
  simp only [hLe', ↓reduceIte]
  split at h
  · rename_i h6
    simp only [h6, ↓reduceIte]
    cases h
    exact ⟨rfl, rfl⟩
  · rename_i h6
    simp only [h6, Bool.false_eq_true, ↓reduceIte]
    split at h
    · rename_i hGt
      simp only [hGt, ↓reduceIte]
      cases h
      exact ⟨rfl, rfl⟩
    · rename_i hGt
      simp only [hGt, ↓reduceIte]
      obtain ⟨_, _, hr2, h⟩ := step_bind h
      have ⟨hOv, hRo2⟩ := ammRequireOk hr2
      rw [hRo2] at h
      simp only [hOv, ↓reduceIte]
      cases h
      exact ⟨rfl, rfl⟩

private theorem scaleU64ToE6Ceil_spec {v e r : UInt64} {s t : SvmState}
    (h : scaleU64ToE6Ceil v e s = .ok r t) :
    t = s ∧ scaleU64ToE6CeilPure v e = some r := by
  unfold scaleU64ToE6Ceil at h
  obtain ⟨_, _, hr, h⟩ := step_bind h
  have ⟨hLe, hRo⟩ := ammRequireOk hr
  rw [hRo] at h
  have hLe' : e ≤ 18 := by simpa [decide_eq_true_eq] using hLe
  unfold scaleU64ToE6CeilPure
  simp only [hLe', ↓reduceIte]
  split at h
  · rename_i hGt
    simp only [hGt, ↓reduceIte]
    cases h
    exact ⟨rfl, rfl⟩
  · rename_i hGt
    simp only [hGt, ↓reduceIte]
    exact scaleU64ToE6_spec h

private theorem scaleU128ToE6_spec {hi lo d r : UInt64} {s t : SvmState}
    (h : scaleU128ToE6 hi lo d s = .ok r t) :
    t = s ∧ scaleU128ToE6Pure hi lo d = some r := by
  unfold scaleU128ToE6 at h
  obtain ⟨_, _, hr, h⟩ := step_bind h
  have ⟨hLe, hRo⟩ := ammRequireOk hr
  rw [hRo] at h
  have hLe' : d ≤ 18 := by simpa [decide_eq_true_eq] using hLe
  unfold scaleU128ToE6Pure
  simp only [hLe', ↓reduceIte]
  split at h
  · rename_i hGe
    simp only [hGe, ↓reduceIte]
    split at h
    · rename_i h6
      simp only [h6, ↓reduceIte]
      obtain ⟨_, _, hr2, h⟩ := step_bind h
      have ⟨hH0, hRo2⟩ := ammRequireOk hr2
      rw [hRo2] at h
      simp only [hH0, ↓reduceIte]
      cases h
      exact ⟨rfl, rfl⟩
    · rename_i h6
      simp only [h6, Bool.false_eq_true, ↓reduceIte]
      exact divU128By64_spec h
  · rename_i hGe
    simp only [hGe, ↓reduceIte]
    obtain ⟨_, _, hr2, h⟩ := step_bind h
    have ⟨hH0, hRo2⟩ := ammRequireOk hr2
    rw [hRo2] at h
    simp only [hH0, ↓reduceIte]
    exact scaleU64ToE6_spec h

theorem ammMulDiv64Ceil_exact {a b d q : UInt64} {s t : SvmState}
    (h : mulDiv64Ceil a b d s = .ok q t) :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ t = s := by
  have hUnf : (do
      SolanaM.require (d != 0) Err.arithmeticOverflow
      if a == 0 || b == 0 then pure 0
      else do
        let q0 ← mulDiv64 a b d
        if a ||| b ≤ 4294967295 then
          if a * b % d == 0 then pure q0 else checkedAdd64 q0 1
        else
          if q0 * d == a * b then pure q0 else checkedAdd64 q0 1) s = .ok q t := h
  obtain ⟨_, _, hr, hRest⟩ := step_bind hUnf
  have ⟨hdB, hRo⟩ := ammRequireOk hr
  rw [hRo] at hRest
  have hEq : t = s := by
    split at hRest
    · cases hRest
      rfl
    · obtain ⟨q0, s1, hq0, hRest⟩ := step_bind hRest
      rw [(mulDiv64_ok_iff ..).mp hq0 |>.2.2] at hRest
      split at hRest
      · split at hRest
        · cases hRest
          rfl
        · exact (checkedAdd64_ok_iff ..).mp hRest |>.2.2.2
      · split at hRest
        · cases hRest
          rfl
        · exact (checkedAdd64_ok_iff ..).mp hRest |>.2.2.2
  cases hEq
  have hEval : mulDiv64Ceil a b d { s with stackSp := 8 } = .ok q { s with stackSp := 8 } := by
    unfold mulDiv64Ceil
    have hR' : SolanaM.require (d != 0) Err.arithmeticOverflow { s with stackSp := 8 } =
        .ok () { s with stackSp := 8 } := by
      simp [SolanaM.require, hdB, SolanaM.pure]
    simp only [Bind.bind, SolanaM.bind, hR']
    split at hRest
    · rename_i hc
      simp only [hc, ↓reduceIte]
      cases hRest
      rfl
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨q0, s1, hq0, hRest⟩ := step_bind hRest
      obtain ⟨hd, hq0Nat, hS1⟩ := (mulDiv64_ok_iff ..).mp hq0
      rw [hS1] at hRest
      have hM' : mulDiv64 a b d { s with stackSp := 8 } = .ok q0 { s with stackSp := 8 } :=
        (mulDiv64_ok_iff ..).mpr ⟨hd, hq0Nat, rfl⟩
      simp only [SolanaM.bind, hM']
      split at hRest
      · rename_i h1
        simp only [h1, ↓reduceIte]
        split at hRest
        · rename_i h2
          simp only [h2, ↓reduceIte]
          cases hRest
          rfl
        · rename_i h2
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hnw, hv, hNat, _⟩ := (checkedAdd64_ok_iff ..).mp hRest
          exact (checkedAdd64_ok_iff ..).mpr ⟨hnw, hv, hNat, rfl⟩
      · rename_i h1
        simp only [h1, ↓reduceIte]
        split at hRest
        · rename_i h2
          simp only [h2, ↓reduceIte]
          cases hRest
          rfl
        · rename_i h2
          simp only [h2, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hnw, hv, hNat, _⟩ := (checkedAdd64_ok_iff ..).mp hRest
          exact (checkedAdd64_ok_iff ..).mpr ⟨hnw, hv, hNat, rfl⟩
  have hSpec := mulDiv64Ceil_ok_spec a b d q { s with stackSp := 8 } { s with stackSp := 8 }
    (by
      show 8 ≤ (8 : UInt64).toNat
      decide) hEval
  exact ⟨hSpec.1, hSpec.2.1, rfl⟩

theorem ammGetClockSlotAndTs_spec {s t : SvmState} {curSlot curTs : UInt64}
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : getClockSlotAndTs s = .ok (curSlot, curTs) t) :
    curSlot = s.slot ∧ curTs = s.unixTimestamp ∧
    t.slot = s.slot ∧ t.unixTimestamp = s.unixTimestamp ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) := by
  unfold getClockSlotAndTs at h
  obtain ⟨buf, s1, hAlloc, h⟩ := step_bind h
  unfold stackAlloc rawStackAlloc at hAlloc
  dsimp only at hAlloc
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hAl40 : ((40 : UInt64) + 7 &&& 0xfffffffffffffff8) = 40 := by decide
  rw [hAl40] at hAlloc
  have hSub : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
  cases hAlloc
  obtain ⟨rc, s2, hClk, h⟩ := step_bind h
  unfold sysGetClock at hClk
  split at hClk
  · cases hClk
    obtain ⟨_, _, hReq, _⟩ := step_bind h
    have hb := (ammRequireOk hReq).1
    cases hb
  · split at hClk
    · cases hClk
    · cases hClk
      obtain ⟨_, _, hReq, h⟩ := step_bind h
      rw [ReadOnly.require _ _ hReq] at h
      obtain ⟨sl, _, hSl, h⟩ := step_bind h
      cases hSl
      obtain ⟨ts, _, hTs, h⟩ := step_bind h
      cases hTs
      cases h
      have hStVal : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
      have hW8 : (s.stackSp - 40 + 8).toNat = (s.stackSp - 40).toNat + 8 := u64_add_toNat_noWrap (by
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
      have hW16 : (s.stackSp - 40 + 16).toNat = (s.stackSp - 40).toNat + 16 := u64_add_toNat_noWrap (by
        have : (16 : UInt64).toNat = 16 := rfl
        omega)
      have hW24 : (s.stackSp - 40 + 24).toNat = (s.stackSp - 40).toNat + 24 := u64_add_toNat_noWrap (by
        have : (24 : UInt64).toNat = 24 := rfl
        omega)
      have hW32 : (s.stackSp - 40 + 32).toNat = (s.stackSp - 40).toNat + 32 := u64_add_toNat_noWrap (by
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
      have hSlotEq : (((((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
          (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64 (s.stackSp - 40 + 16) s.epoch).writeU64
          (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64 (s.stackSp - 40 + 32) s.unixTimestamp).readU64
          (s.stackSp - 40 + 0)) = s.slot := by
        rw [u64_add_0]
        have hEq : (((((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
            (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64 (s.stackSp - 40 + 16) s.epoch).writeU64
            (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64 (s.stackSp - 40 + 32) s.unixTimestamp).readU64
            (s.stackSp - 40)) =
            ({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).readU64
              (s.stackSp - 40) := by
          apply readU64_eq_of_mem_eq
          intro k hk
          have hX := u64_add_ofNat_toNat_noWrap (a := s.stackSp - 40) (k := k) (by omega)
          exact (writeU64_mem_outside (by omega) (Or.inl (by omega))).trans <|
            (writeU64_mem_outside (by omega) (Or.inl (by omega))).trans <|
            (writeU64_mem_outside (by omega) (Or.inl (by omega))).trans <|
            writeU64_mem_outside (by omega) (Or.inl (by omega))
        exact hEq.trans (SvmState.readU64_writeU64_same _ (s.stackSp - 40) s.slot)
      have hTsEq : (((((({ s with stackSp := s.stackSp - 40 }.writeU64 (s.stackSp - 40) s.slot).writeU64
          (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64 (s.stackSp - 40 + 16) s.epoch).writeU64
          (s.stackSp - 40 + 24) s.leaderScheduleEpoch).writeU64 (s.stackSp - 40 + 32) s.unixTimestamp).readU64
          (s.stackSp - 40 + 32)) =
          s.unixTimestamp :=
        SvmState.readU64_writeU64_same _ (s.stackSp - 40 + 32) s.unixTimestamp
      refine ⟨hSlotEq, hTsEq, rfl, rfl, fun x hx => ?_⟩
      exact (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        writeU64_mem_outside (by omega) (Or.inr (by omega))

/-! ### 2. `parseOracleFeed` Freshness & Price Bounds (All 4 Feed Formats) -/

def FeedFreshSvm (s : SvmState) (fData : Ptr) (dLen : UInt64) (feedType : UInt8)
    (pinFid : Bool) (expectedFidPtr : Ptr) (maxAge curSlot curTs : UInt64) : Prop :=
  if feedType = FEED_CUSTOM then
    FeedOff.size ≤ dLen ∧
    s.readU32 (fData + FeedOff.magic) = MAGIC_FEED ∧
    let pubSlot := s.readU64 (fData + FeedOff.publishSlot)
    pubSlot ≤ curSlot ∧ curSlot - pubSlot ≤ maxAge
  else if feedType = FEED_PYTH_V2 then
    PythOff.minSize ≤ dLen ∧
    s.readU64 (fData + 0) = DISC_PYTH_V2 ∧
    s.readU8 (fData + PythOff.verLevel) = 1 ∧
    (pinFid = true → readPubkey s (fData + PythOff.feedId) = readPubkey s expectedFidPtr) ∧
    let pubTime := s.readU64 (fData + PythOff.publishTime)
    let postSlot := s.readU64 (fData + PythOff.postedSlot)
    pubTime >>> 63 = 0 ∧ curTs >>> 63 = 0 ∧
    ((pubTime ≤ curTs ∧ curTs - pubTime ≤ maxAge) ∨
     (curTs < pubTime ∧ pubTime - curTs ≤ 30)) ∧
    postSlot ≤ curSlot
  else if feedType = FEED_CHAINLINK then
    ChainlinkOff.headerTotal + ChainlinkOff.entrySize ≤ dLen ∧
    s.readU64 (fData + 0) = DISC_CHAINLINK ∧
    s.readU8 (fData + ChainlinkOff.version) = 2 ∧
    let roundId := (s.readU32 (fData + ChainlinkOff.latestRoundId)).toUInt64
    let liveLen := (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64
    let liveCur := (s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64
    0 < roundId ∧ 0 < liveLen ∧
    let idx := (liveCur + liveLen - 1) % liveLen
    let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
    entryOff + ChainlinkOff.entrySize ≤ dLen ∧
    let slot := s.readU64 (fData + (entryOff + ChainlinkOff.entrySlot))
    slot ≤ curSlot ∧ curSlot - slot ≤ maxAge
  else if feedType = FEED_SWITCHBOARD then
    SwitchboardOff.minSize ≤ dLen ∧
    s.readU64 (fData + 0) = DISC_SWITCHBOARD ∧
    1 ≤ s.readU8 (fData + SwitchboardOff.numSamples) ∧
    let resSlot := s.readU64 (fData + SwitchboardOff.resSlot)
    0 < resSlot ∧ resSlot ≤ curSlot ∧ curSlot - resSlot ≤ maxAge
  else False

def FeedQuoteSvm (s : SvmState) (fData : Ptr) (feedType : UInt8) (feedP feedC : UInt64) : Prop :=
  if feedType = FEED_CUSTOM then
    feedP = s.readU64 (fData + FeedOff.price) ∧ feedC = s.readU64 (fData + FeedOff.conf)
  else if feedType = FEED_PYTH_V2 then
    let rawPrice := s.readU64 (fData + PythOff.price)
    let rawConf := s.readU64 (fData + PythOff.conf)
    let rawExpo := s.readU32 (fData + PythOff.expo)
    (rawPrice > 0 && (rawPrice >>> 63) == 0) = true ∧
    if (rawExpo &&& 0x80000000) != 0 then
      let negExp := (0 - rawExpo).toUInt64
      scaleU64ToE6Pure rawPrice negExp = some feedP ∧
      scaleU64ToE6CeilPure rawConf negExp = some feedC
    else
      let posExp := rawExpo.toUInt64
      let mult := pow10Loop 1 (posExp + 6)
      posExp ≤ 6 ∧ feedP = rawPrice * mult ∧ feedC = rawConf * mult ∧
      (feedP / mult == rawPrice && (rawConf == 0 || feedC / mult == rawConf)) = true
  else if feedType = FEED_CHAINLINK then
    let dec := (s.readU8 (fData + ChainlinkOff.decimals)).toUInt64
    let liveLen := (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64
    let liveCur := (s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64
    let idx := (liveCur + liveLen - 1) % liveLen
    let entryOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
    let ansLo := s.readU64 (fData + (entryOff + ChainlinkOff.entryAnswerLo))
    let ansHi := s.readU64 (fData + (entryOff + ChainlinkOff.entryAnswerHi))
    0 < liveLen ∧
    ((ansHi >>> 63) == 0 && (ansHi != 0 || ansLo != 0)) = true ∧
    scaleU128ToE6Pure ansHi ansLo dec = some feedP ∧ feedC = 0
  else if feedType = FEED_SWITCHBOARD then
    let valLo := s.readU64 (fData + SwitchboardOff.resValLo)
    let valHi := s.readU64 (fData + SwitchboardOff.resValHi)
    let stdLo := s.readU64 (fData + SwitchboardOff.resStdLo)
    let stdHi := s.readU64 (fData + SwitchboardOff.resStdHi)
    ((valHi >>> 63) == 0 && (valHi != 0 || valLo != 0) && (stdHi >>> 63) == 0) = true ∧
    divU128By64Pure valHi valLo SwitchboardOff.scaleToE6 = some feedP ∧
    divU128By64CeilPure stdHi stdLo SwitchboardOff.scaleToE6 = some feedC
  else False

theorem ammParseOracleFeed_fresh_and_price {feed : AccountView}
    {kPtr oPtr fPtr : Ptr} {ft : UInt8} {pin : Bool} {maxAge curSlot curTs feedP feedC : UInt64}
    {s t : SvmState}
    (h : parseOracleFeed feed kPtr oPtr fPtr ft pin false maxAge curSlot curTs s =
      .ok (feedP, feedC) t) :
    t = s ∧ 0 < feedP ∧ feedP ≤ MAX_PRICE ∧
    FeedQuoteSvm s (dataPtr feed) ft feedP feedC ∧
    FeedFreshSvm s (dataPtr feed) (s.readU64 (feed + ABI.accDataLenOffset))
      ft pin fPtr maxAge curSlot curTs := by
  unfold parseOracleFeed at h
  obtain ⟨_, _, hK, h⟩ := step_bind h
  rw [ReadOnly.pubkeyEq' _ _ hK] at h
  obtain ⟨_, _, hRK, h⟩ := step_bind h
  rw [ReadOnly.require _ _ hRK] at h
  obtain ⟨_, _, hO, h⟩ := step_bind h
  rw [ReadOnly.pubkeyEq' _ _ hO] at h
  obtain ⟨_, _, hRO, h⟩ := step_bind h
  rw [ReadOnly.require _ _ hRO] at h
  obtain ⟨_, _, hDL, h⟩ := step_bind h
  cases hDL
  unfold FeedQuoteSvm FeedFreshSvm
  split at h
  · rename_i hCustom
    have hFt : ft = FEED_CUSTOM := by simpa [beq_iff_eq] using hCustom
    simp only [hFt, ↓reduceIte]
    obtain ⟨_, _, hR1, h⟩ := step_bind h
    have hSz : FeedOff.size ≤ s.readU64 (feed + ABI.accDataLenOffset) := by
      simpa [decide_eq_true_eq] using (ammRequireOk hR1).1
    rw [ReadOnly.require _ _ hR1] at h
    obtain ⟨_, _, hL1, h⟩ := step_bind h
    cases hL1
    obtain ⟨_, _, hR2, h⟩ := step_bind h
    have hMag : s.readU32 (dataPtr feed + FeedOff.magic) = MAGIC_FEED := by
      simpa [beq_iff_eq] using (ammRequireOk hR2).1
    rw [ReadOnly.require _ _ hR2] at h
    obtain ⟨_, _, hL2, h⟩ := step_bind h
    cases hL2
    obtain ⟨_, _, hL3, h⟩ := step_bind h
    cases hL3
    obtain ⟨_, _, hL4, h⟩ := step_bind h
    cases hL4
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · obtain ⟨_, _, hf, _⟩ := step_bind h
      cases hf
    · rename_i hNotFresh
      have hFr : s.readU64 (dataPtr feed + FeedOff.publishSlot) ≤ curSlot ∧
          curSlot - s.readU64 (dataPtr feed + FeedOff.publishSlot) ≤ maxAge := by
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hNotFresh
        exact hNotFresh
      obtain ⟨_, _, hR3, h⟩ := step_bind h
      have hPx : 0 < s.readU64 (dataPtr feed + FeedOff.price) ∧
          s.readU64 (dataPtr feed + FeedOff.price) ≤ MAX_PRICE := by
        have hb := (ammRequireOk hR3).1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hb
      rw [ReadOnly.require _ _ hR3] at h
      cases h
      exact ⟨rfl, hPx.1, hPx.2, ⟨rfl, rfl⟩, hSz, hMag, hFr.1, hFr.2⟩
  · rename_i hNotC
    have hNeC : ft ≠ FEED_CUSTOM := by simpa [beq_iff_eq] using hNotC
    simp only [hNeC, ↓reduceIte]
    split at h
    · rename_i hPyth
      have hFt : ft = FEED_PYTH_V2 := by simpa [beq_iff_eq] using hPyth
      simp only [hFt, ↓reduceIte]
      obtain ⟨_, _, hR1, h⟩ := step_bind h
      have hSz : PythOff.minSize ≤ s.readU64 (feed + ABI.accDataLenOffset) := by
        simpa [decide_eq_true_eq] using (ammRequireOk hR1).1
      rw [ReadOnly.require _ _ hR1] at h
      obtain ⟨_, _, hL1, h⟩ := step_bind h
      cases hL1
      obtain ⟨_, _, hR2, h⟩ := step_bind h
      have hDisc : s.readU64 (dataPtr feed + 0) = DISC_PYTH_V2 := by
        simpa [beq_iff_eq] using (ammRequireOk hR2).1
      rw [ReadOnly.require _ _ hR2] at h
      obtain ⟨_, _, hL2, h⟩ := step_bind h
      cases hL2
      obtain ⟨_, _, hR3, h⟩ := step_bind h
      have hVer : s.readU8 (dataPtr feed + PythOff.verLevel) = 1 := by
        simpa [beq_iff_eq] using (ammRequireOk hR3).1
      rw [ReadOnly.require _ _ hR3] at h
      have hPin : (pin = true → readPubkey s (dataPtr feed + PythOff.feedId) = readPubkey s fPtr) ∧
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
              if false then return (0, 0)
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
              return (pE6, cE6)) s = .ok (feedP, feedC) t := by
        dsimp only at h
        cases pin
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨fun hc => (by cases hc), h⟩
        · simp only [↓reduceIte] at h
          obtain ⟨bFid, sF, hPk, h⟩ := step_bind h
          have hSF := ReadOnly.pubkeyEq' _ _ hPk
          rw [hSF] at hPk h
          obtain ⟨_, sReq, hReq, h⟩ := step_bind h
          have ⟨hb, hRo⟩ := ammRequireOk hReq
          rw [hRo] at h
          have hEqB := ((pubkeyEq_ok_iff ..).mp hPk).1
          rw [hb] at hEqB
          exact ⟨fun _ => of_decide_eq_true hEqB.symm, h⟩
      obtain ⟨hFid, h⟩ := hPin
      obtain ⟨_, _, hL3, h⟩ := step_bind h
      cases hL3
      obtain ⟨_, _, hL4, h⟩ := step_bind h
      cases hL4
      obtain ⟨_, _, hL5, h⟩ := step_bind h
      cases hL5
      obtain ⟨_, _, hL6, h⟩ := step_bind h
      cases hL6
      obtain ⟨_, _, hL7, h⟩ := step_bind h
      cases hL7
      obtain ⟨_, _, hR4, h⟩ := step_bind h
      have ⟨hRawP, hRo4⟩ := ammRequireOk hR4
      rw [hRo4] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · obtain ⟨_, _, hf, _⟩ := step_bind h
        cases hf
      · rename_i hNotFresh
        have hFr :
            (s.readU64 (dataPtr feed + PythOff.publishTime) >>> 63 = 0 ∧ curTs >>> 63 = 0) ∧
            ((s.readU64 (dataPtr feed + PythOff.publishTime) ≤ curTs ∧
              curTs - s.readU64 (dataPtr feed + PythOff.publishTime) ≤ maxAge) ∨
             (curTs < s.readU64 (dataPtr feed + PythOff.publishTime) ∧
              s.readU64 (dataPtr feed + PythOff.publishTime) - curTs ≤ 30)) ∧
            s.readU64 (dataPtr feed + PythOff.postedSlot) ≤ curSlot := by
          simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, decide_eq_true_eq] at hNotFresh
          exact ⟨hNotFresh.1.1, hNotFresh.1.2, hNotFresh.2⟩
        split at h
        · rename_i hNeg
          obtain ⟨pE6, _, hP, h⟩ := step_bind h
          obtain ⟨hSP, hPPure⟩ := scaleU64ToE6_spec hP
          rw [hSP] at h
          obtain ⟨cE6, _, hC, h⟩ := step_bind h
          obtain ⟨hSC, hCPure⟩ := scaleU64ToE6Ceil_spec hC
          rw [hSC] at h
          obtain ⟨_, _, hR5, h⟩ := step_bind h
          have hPx : 0 < pE6 ∧ pE6 ≤ MAX_PRICE := by
            have hb := (ammRequireOk hR5).1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact hb
          rw [ReadOnly.require _ _ hR5] at h
          cases h
          exact ⟨rfl, hPx.1, hPx.2, ⟨hRawP, by
              simp only [hNeg, ↓reduceIte]
              exact ⟨hPPure, hCPure⟩⟩,
            hSz, hDisc, hVer, hFid, hFr.1.1, hFr.1.2, hFr.2.1, hFr.2.2⟩
        · rename_i hNeg
          obtain ⟨_, _, hR5, h⟩ := step_bind h
          have ⟨hPosE, hRo5⟩ := ammRequireOk hR5
          have hPosE' : (s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 ≤ 6 := by
            simpa [decide_eq_true_eq] using hPosE
          rw [hRo5] at h
          obtain ⟨_, _, hR6, h⟩ := step_bind h
          have hb6 := (ammRequireOk hR6).1
          have hb6' := hb6
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb6
          rw [ReadOnly.require _ _ hR6] at h
          obtain ⟨_, _, hR7, h⟩ := step_bind h
          have ⟨hCOv, hRo7⟩ := ammRequireOk hR7
          rw [hRo7] at h
          cases h
          have hP6 : ((s.readU64 (dataPtr feed + PythOff.price) *
              pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) /
              pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) ==
              s.readU64 (dataPtr feed + PythOff.price)) &&
              (s.readU64 (dataPtr feed + PythOff.conf) == 0 ||
              s.readU64 (dataPtr feed + PythOff.conf) *
              pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) /
              pow10Loop 1 ((s.readU32 (dataPtr feed + PythOff.expo)).toUInt64 + 6) ==
              s.readU64 (dataPtr feed + PythOff.conf))) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]
            exact ⟨hb6.1.1, hCOv⟩
          exact ⟨rfl, hb6.1.2, hb6.2,
            ⟨hRawP, by
              simp only [hNeg]
              exact ⟨hPosE', trivial, trivial, hP6⟩⟩,
            hSz, hDisc, hVer, hFid, hFr.1.1, hFr.1.2, hFr.2.1, hFr.2.2⟩
    · rename_i hNotP
      have hNeP : ft ≠ FEED_PYTH_V2 := by simpa [beq_iff_eq] using hNotP
      simp only [hNeP, ↓reduceIte]
      split at h
      · rename_i hCL
        have hFt : ft = FEED_CHAINLINK := by simpa [beq_iff_eq] using hCL
        simp only [hFt, ↓reduceIte]
        obtain ⟨_, _, hR1, h⟩ := step_bind h
        have hSz : ChainlinkOff.headerTotal + ChainlinkOff.entrySize ≤
            s.readU64 (feed + ABI.accDataLenOffset) := by
          simpa [decide_eq_true_eq] using (ammRequireOk hR1).1
        rw [ReadOnly.require _ _ hR1] at h
        obtain ⟨_, _, hL1, h⟩ := step_bind h
        cases hL1
        obtain ⟨_, _, hR2, h⟩ := step_bind h
        have hDisc : s.readU64 (dataPtr feed + 0) = DISC_CHAINLINK := by
          simpa [beq_iff_eq] using (ammRequireOk hR2).1
        rw [ReadOnly.require _ _ hR2] at h
        obtain ⟨_, _, hL2, h⟩ := step_bind h
        cases hL2
        obtain ⟨_, _, hR3, h⟩ := step_bind h
        have hVer : s.readU8 (dataPtr feed + ChainlinkOff.version) = 2 := by
          simpa [beq_iff_eq] using (ammRequireOk hR3).1
        rw [ReadOnly.require _ _ hR3] at h
        obtain ⟨_, _, hL3, h⟩ := step_bind h
        cases hL3
        obtain ⟨_, _, hL4, h⟩ := step_bind h
        cases hL4
        obtain ⟨_, _, hL5, h⟩ := step_bind h
        cases hL5
        obtain ⟨_, _, hL6, h⟩ := step_bind h
        cases hL6
        obtain ⟨_, _, hR4, h⟩ := step_bind h
        have hRL : 0 < (s.readU32 (dataPtr feed + ChainlinkOff.latestRoundId)).toUInt64 ∧
            0 < (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 := by
          have hb := (ammRequireOk hR4).1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          exact hb
        rw [ReadOnly.require _ _ hR4] at h
        obtain ⟨_, _, hR5, h⟩ := step_bind h
        have hEntSz := by
          have hb := (ammRequireOk hR5).1
          exact (by simpa [decide_eq_true_eq] using hb :
            ChainlinkOff.headerTotal +
              ((s.readU32 (dataPtr feed + ChainlinkOff.liveCursor)).toUInt64 +
                (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 - 1) %
                (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 *
                ChainlinkOff.entrySize + ChainlinkOff.entrySize ≤
              s.readU64 (feed + ABI.accDataLenOffset))
        rw [ReadOnly.require _ _ hR5] at h
        obtain ⟨_, _, hL7, h⟩ := step_bind h
        cases hL7
        obtain ⟨_, _, hL8, h⟩ := step_bind h
        cases hL8
        obtain ⟨_, _, hL9, h⟩ := step_bind h
        cases hL9
        obtain ⟨_, _, hR6, h⟩ := step_bind h
        have ⟨hAnsPos, hRo6⟩ := ammRequireOk hR6
        rw [hRo6] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · obtain ⟨_, _, hf, _⟩ := step_bind h
          cases hf
        · rename_i hNotFresh
          have hFr :
              s.readU64 (dataPtr feed + (ChainlinkOff.headerTotal +
                ((s.readU32 (dataPtr feed + ChainlinkOff.liveCursor)).toUInt64 +
                  (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 - 1) %
                  (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 *
                  ChainlinkOff.entrySize + ChainlinkOff.entrySlot)) ≤ curSlot ∧
              curSlot - s.readU64 (dataPtr feed + (ChainlinkOff.headerTotal +
                ((s.readU32 (dataPtr feed + ChainlinkOff.liveCursor)).toUInt64 +
                  (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 - 1) %
                  (s.readU32 (dataPtr feed + ChainlinkOff.liveLength)).toUInt64 *
                  ChainlinkOff.entrySize + ChainlinkOff.entrySlot)) ≤ maxAge := by
            simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hNotFresh
            exact hNotFresh
          obtain ⟨pE6, _, hSc, h⟩ := step_bind h
          obtain ⟨hSSc, hScPure⟩ := scaleU128ToE6_spec hSc
          rw [hSSc] at h
          obtain ⟨_, _, hR7, h⟩ := step_bind h
          have hPx : 0 < pE6 ∧ pE6 ≤ MAX_PRICE := by
            have hb := (ammRequireOk hR7).1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact hb
          rw [ReadOnly.require _ _ hR7] at h
          cases h
          exact ⟨rfl, hPx.1, hPx.2, ⟨hRL.2, hAnsPos, hScPure, rfl⟩,
            hSz, hDisc, hVer, hRL.1, hRL.2, hEntSz, hFr.1, hFr.2⟩
      · rename_i hNotCL
        have hNeCL : ft ≠ FEED_CHAINLINK := by simpa [beq_iff_eq] using hNotCL
        simp only [hNeCL, ↓reduceIte]
        split at h
        · rename_i hSB
          have hFt : ft = FEED_SWITCHBOARD := by simpa [beq_iff_eq] using hSB
          simp only [hFt, ↓reduceIte]
          obtain ⟨_, _, hR1, h⟩ := step_bind h
          have hSz : SwitchboardOff.minSize ≤ s.readU64 (feed + ABI.accDataLenOffset) := by
            simpa [decide_eq_true_eq] using (ammRequireOk hR1).1
          rw [ReadOnly.require _ _ hR1] at h
          obtain ⟨_, _, hL1, h⟩ := step_bind h
          cases hL1
          obtain ⟨_, _, hR2, h⟩ := step_bind h
          have hDisc : s.readU64 (dataPtr feed + 0) = DISC_SWITCHBOARD := by
            simpa [beq_iff_eq] using (ammRequireOk hR2).1
          rw [ReadOnly.require _ _ hR2] at h
          obtain ⟨_, _, hL2, h⟩ := step_bind h
          cases hL2
          obtain ⟨_, _, hL3, h⟩ := step_bind h
          cases hL3
          obtain ⟨_, _, hL4, h⟩ := step_bind h
          cases hL4
          obtain ⟨_, _, hL5, h⟩ := step_bind h
          cases hL5
          obtain ⟨_, _, hL6, h⟩ := step_bind h
          cases hL6
          obtain ⟨_, _, hL7, h⟩ := step_bind h
          cases hL7
          obtain ⟨_, _, hR3, h⟩ := step_bind h
          have hSmp : 1 ≤ s.readU8 (dataPtr feed + SwitchboardOff.numSamples) ∧
              0 < s.readU64 (dataPtr feed + SwitchboardOff.resSlot) := by
            have hb := (ammRequireOk hR3).1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
            exact hb
          rw [ReadOnly.require _ _ hR3] at h
          obtain ⟨_, _, hR4, h⟩ := step_bind h
          have ⟨hVPos, hRo4⟩ := ammRequireOk hR4
          rw [hRo4] at h
          obtain ⟨_, _, hR5, h⟩ := step_bind h
          have ⟨hSNn, hRo5⟩ := ammRequireOk hR5
          rw [hRo5] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · obtain ⟨_, _, hf, _⟩ := step_bind h
            cases hf
          · rename_i hNotFresh
            have hFr : s.readU64 (dataPtr feed + SwitchboardOff.resSlot) ≤ curSlot ∧
                curSlot - s.readU64 (dataPtr feed + SwitchboardOff.resSlot) ≤ maxAge := by
              simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hNotFresh
              exact hNotFresh
            obtain ⟨pE6, _, hP, h⟩ := step_bind h
            obtain ⟨hSP, hPPure⟩ := divU128By64_spec hP
            rw [hSP] at h
            obtain ⟨cE6, _, hC, h⟩ := step_bind h
            obtain ⟨hSC, hCPure⟩ := divU128By64Ceil_spec hC
            rw [hSC] at h
            obtain ⟨_, _, hR6, h⟩ := step_bind h
            have hPx : 0 < pE6 ∧ pE6 ≤ MAX_PRICE := by
              have hb := (ammRequireOk hR6).1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
              exact hb
            rw [ReadOnly.require _ _ hR6] at h
            cases h
            have hBoth : (((s.readU64 (dataPtr feed + SwitchboardOff.resValHi) >>> 63) == 0 &&
                (s.readU64 (dataPtr feed + SwitchboardOff.resValHi) != 0 ||
                s.readU64 (dataPtr feed + SwitchboardOff.resValLo) != 0)) &&
                (s.readU64 (dataPtr feed + SwitchboardOff.resStdHi) >>> 63) == 0) = true := by
              rw [hVPos, hSNn]
              rfl
            exact ⟨rfl, hPx.1, hPx.2, ⟨hBoth, hPPure, hCPure⟩,
              hSz, hDisc, hSmp.1, hSmp.2, hFr.1, hFr.2⟩
        · cases h

/-! ### 3. Exact `execPrice` & `fillQty` Extraction from `oracleAmmQuoteBody` Tail -/

private theorem quoteStores_exec_fill {d : Ptr} {execPrice fillQty reqSeq : UInt64}
    {s0 post : SvmState} (hD : d.toNat + 1856 < 2 ^ 64)
    (h : (do
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) s0 = .ok () post) :
    post.readU64 (d + AmmOff.quotesBase) = execPrice ∧
    post.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  obtain ⟨_, _, h1, h⟩ := step_bind h
  cases h1
  obtain ⟨_, _, h2, h⟩ := step_bind h
  cases h2
  obtain ⟨_, _, h3, h⟩ := step_bind h
  cases h3
  obtain ⟨_, _, h4, h⟩ := step_bind h
  cases h4
  cases h
  have hOff : ∀ (o : UInt64), o.toNat ≤ 1856 → (d + o).toNat = d.toNat + o.toNat := fun o ho =>
    u64_add_toNat_noWrap (by omega)
  have hO0 := hOff AmmOff.magic (by decide)
  have hO4 := hOff AmmOff.status (by decide)
  have hO8 := hOff AmmOff.seq (by decide)
  have hO16 := hOff AmmOff.quotesBase (by decide)
  have hO24 := hOff (AmmOff.quotesBase + 8) (by decide)
  have hN0 : AmmOff.magic.toNat = 0 := rfl
  have hN4 : AmmOff.status.toNat = 4 := rfl
  have hN8 : AmmOff.seq.toNat = 8 := rfl
  have hN16 : AmmOff.quotesBase.toNat = 16 := rfl
  have hN24 : (AmmOff.quotesBase + 8).toNat = 24 := rfl
  constructor
  · have hEq : (((((s0.writeU64 (d + AmmOff.quotesBase) execPrice).writeU64
        (d + (AmmOff.quotesBase + 8)) fillQty).writeU32 (d + AmmOff.magic) MAGIC_MRET).writeU32
        (d + AmmOff.status) 0).writeU64 (d + AmmOff.seq) reqSeq).readU64 (d + AmmOff.quotesBase) =
        (s0.writeU64 (d + AmmOff.quotesBase) execPrice).readU64 (d + AmmOff.quotesBase) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + AmmOff.quotesBase) (k := k) (by omega)
      exact (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        (writeU32_mem_outside' (by omega) (Or.inr (by omega))).trans <|
        (writeU32_mem_outside' (by omega) (Or.inr (by omega))).trans <|
        writeU64_mem_outside (by omega) (Or.inl (by omega))
    exact hEq.trans (SvmState.readU64_writeU64_same s0 (d + AmmOff.quotesBase) execPrice)
  · have hEq : (((((s0.writeU64 (d + AmmOff.quotesBase) execPrice).writeU64
        (d + (AmmOff.quotesBase + 8)) fillQty).writeU32 (d + AmmOff.magic) MAGIC_MRET).writeU32
        (d + AmmOff.status) 0).writeU64 (d + AmmOff.seq) reqSeq).readU64 (d + (AmmOff.quotesBase + 8)) =
        ((s0.writeU64 (d + AmmOff.quotesBase) execPrice).writeU64
          (d + (AmmOff.quotesBase + 8)) fillQty).readU64 (d + (AmmOff.quotesBase + 8)) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hX := u64_add_ofNat_toNat_noWrap (a := d + (AmmOff.quotesBase + 8)) (k := k) (by omega)
      exact (writeU64_mem_outside (by omega) (Or.inr (by omega))).trans <|
        (writeU32_mem_outside' (by omega) (Or.inr (by omega))).trans <|
        (writeU32_mem_outside' (by omega) (Or.inr (by omega)))
    exact hEq.trans (SvmState.readU64_writeU64_same _ (d + (AmmOff.quotesBase + 8)) fillQty)

theorem ammQuoteTail_exec_fill {d sPtr : Ptr}
    {authMag cntMag feedP lpEquity curSlot execPrice decaySlots ammInv prevSlot dt
     curVol curFlow fillQty reqSeq : UInt64} {ammSide : UInt8}
    {s0 post : SvmState} (hD : d.toNat + 1856 < 2 ^ 64)
    (h : (do
        updateAmmRewardCounters d cntMag feedP lpEquity curSlot
        SolanaM.require (execPrice > 0 && execPrice <= MAX_PRICE) PErr.invalidParams
        persistAmmInvLegacy sPtr decaySlots authMag ammInv ammSide
        if decaySlots > 0 && authMag > 0 then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps curVol.toUInt32
          storeU32 sPtr AmmSlotOff.flowEwmaBiased curFlow.toUInt32
          storeU64 sPtr AmmSlotOff.lastAmmInv ammInv
          storeU8 sPtr AmmSlotOff.lastAmmSide ammSide
        else if decaySlots > 0 && prevSlot == 0 then
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
        else if decaySlots > 0 && dt >= decaySlots then do
          storeU64 sPtr AmmSlotOff.lastFeedPrice feedP
          storeU64 sPtr AmmSlotOff.lastQuoteSlot curSlot
          storeU32 sPtr AmmSlotOff.volEwmaBps 0
          storeU32 sPtr AmmSlotOff.flowEwmaBiased FLOW_ZERO.toUInt32
        storeU64 d AmmOff.quotesBase execPrice
        storeU64 d (AmmOff.quotesBase + 8) fillQty
        storeU32 d AmmOff.magic MAGIC_MRET
        storeU32 d AmmOff.status 0
        storeU64 d AmmOff.seq reqSeq) s0 = .ok () post) :
    post.readU64 (d + AmmOff.quotesBase) = execPrice ∧
    post.readU64 (d + (AmmOff.quotesBase + 8)) = fillQty := by
  obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, _, _, h⟩ := step_bind h
  obtain ⟨_, _, _, h⟩ := step_bind h
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    obtain ⟨_, _, _, h⟩ := step_bind h
    exact quoteStores_exec_fill hD h
  · split at h
    · obtain ⟨_, _, _, h⟩ := step_bind h
      exact quoteStores_exec_fill hD h
    · split at h
      · obtain ⟨_, _, _, h⟩ := step_bind h
        obtain ⟨_, _, _, h⟩ := step_bind h
        obtain ⟨_, _, _, h⟩ := step_bind h
        obtain ⟨_, _, _, h⟩ := step_bind h
        exact quoteStores_exec_fill hD h
      · exact quoteStores_exec_fill hD h

/-! ### 4. Transfer `FeedFreshSvm` Across Account-Memory Equivalence -/

theorem feedFreshSvm_of_accMemEq {s sClk : SvmState} {fData fidPtr : Ptr}
    {dLen maxAge curSlot curTs : UInt64} {ft : UInt8} {pin : Bool}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hFDLo : ACC_MEM_LO.toNat ≤ fData.toNat) (hFDNW : fData.toNat + dLen.toNat < 2 ^ 64)
    (hFidLo : ACC_MEM_LO.toNat ≤ fidPtr.toNat) (hFidNW : fidPtr.toNat + 32 ≤ 2 ^ 64)
    (h : FeedFreshSvm sClk fData dLen ft pin fidPtr maxAge curSlot curTs) :
    FeedFreshSvm s fData dLen ft pin fidPtr maxAge curSlot curTs := by
  have hRd8 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → sClk.readU8 p = s.readU8 p :=
    fun p hp => hMem p hp
  have hRd32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      sClk.readU32 p = s.readU32 p := by
    intro p hp hnw
    apply readU32_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
    exact hMem _ (by omega)
  have hRd64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      sClk.readU64 p = s.readU64 p := by
    intro p hp hnw
    apply readU64_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := p) (k := k) (by omega)
    exact hMem _ (by omega)
  have hRdPk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey sClk p = readPubkey s p := by
    intro p hp hnw
    unfold readPubkey
    have h8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by
      have : (8 : UInt64).toNat = 8 := rfl
      omega)
    have h16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by
      have : (16 : UInt64).toNat = 16 := rfl
      omega)
    have h24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by
      have : (24 : UInt64).toNat = 24 := rfl
      omega)
    rw [hRd64 p hp (by omega), hRd64 (p + 8) (by omega) (by omega),
      hRd64 (p + 16) (by omega) (by omega), hRd64 (p + 24) (by omega) (by omega)]
  have hFD8 : ∀ off : UInt64, off.toNat < dLen.toNat →
      sClk.readU8 (fData + off) = s.readU8 (fData + off) := fun off hoff =>
    hRd8 _ (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hFD32 : ∀ off : UInt64, off.toNat + 4 ≤ dLen.toNat →
      sClk.readU32 (fData + off) = s.readU32 (fData + off) := fun off hoff =>
    hRd32 _ (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega) (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hFD64 : ∀ off : UInt64, off.toNat + 8 ≤ dLen.toNat →
      sClk.readU64 (fData + off) = s.readU64 (fData + off) := fun off hoff =>
    hRd64 _ (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega) (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hFDPk : ∀ off : UInt64, off.toNat + 32 ≤ dLen.toNat →
      readPubkey sClk (fData + off) = readPubkey s (fData + off) := fun off hoff =>
    hRdPk _ (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega) (by
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  unfold FeedFreshSvm at h ⊢
  split at h
  · rename_i hC
    simp only [hC, ↓reduceIte]
    obtain ⟨hSz, hMag, hS1, hS2⟩ := h
    have hSzN : FeedOff.size.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hSz
    have hM0 : FeedOff.magic.toNat + 4 ≤ FeedOff.size.toNat := by decide
    have hPS : FeedOff.publishSlot.toNat + 8 ≤ FeedOff.size.toNat := by decide
    rw [hFD32 FeedOff.magic (by omega)] at hMag
    rw [hFD64 FeedOff.publishSlot (by omega)] at hS1 hS2
    exact ⟨hSz, hMag, hS1, hS2⟩
  · rename_i hNC
    simp only [hNC, ↓reduceIte]
    split at h
    · rename_i hP
      simp only [hP, ↓reduceIte]
      obtain ⟨hSz, hD, hV, hFid, hT1, hT2, hTw, hPS⟩ := h
      have hSzN : PythOff.minSize.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hSz
      have hZ : (0 : UInt64).toNat + 8 ≤ PythOff.minSize.toNat := by decide
      have hV40 : PythOff.verLevel.toNat < PythOff.minSize.toNat := by decide
      have hPT : PythOff.publishTime.toNat + 8 ≤ PythOff.minSize.toNat := by decide
      have hPSl : PythOff.postedSlot.toNat + 8 ≤ PythOff.minSize.toNat := by decide
      have hFI : PythOff.feedId.toNat + 32 ≤ PythOff.minSize.toNat := by decide
      rw [hFD64 0 (by omega)] at hD
      rw [hFD8 PythOff.verLevel (by omega)] at hV
      rw [hFD64 PythOff.publishTime (by omega)] at hT1 hTw
      rw [hFD64 PythOff.postedSlot (by omega)] at hPS
      refine ⟨hSz, hD, hV, fun hp => ?_, hT1, hT2, hTw, hPS⟩
      have hEq := hFid hp
      rw [hFDPk PythOff.feedId (by omega), hRdPk fidPtr hFidLo hFidNW] at hEq
      exact hEq
    · rename_i hNP
      simp only [hNP, ↓reduceIte]
      split at h
      · rename_i hCL
        simp only [hCL, ↓reduceIte]
        obtain ⟨hSz, hD, hV, hR, hL, hEntSz, hS1, hS2⟩ := h
        have hSzN : (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat ≤ dLen.toNat :=
          UInt64.le_iff_toNat_le.mp hSz
        have hZ : (0 : UInt64).toNat + 8 ≤ (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hV8 : ChainlinkOff.version.toNat < (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hLR : ChainlinkOff.latestRoundId.toNat + 4 ≤
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hLL : ChainlinkOff.liveLength.toNat + 4 ≤
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hLC : ChainlinkOff.liveCursor.toNat + 4 ≤
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        rw [hFD64 0 (by omega)] at hD
        rw [hFD8 ChainlinkOff.version (by omega)] at hV
        rw [hFD32 ChainlinkOff.latestRoundId (by omega)] at hR
        rw [hFD32 ChainlinkOff.liveLength (by omega)] at hL hEntSz hS1 hS2
        rw [hFD32 ChainlinkOff.liveCursor (by omega)] at hEntSz hS1 hS2
        have hEntN := UInt64.le_iff_toNat_le.mp hEntSz
        let idx := ((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
          (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1) %
          (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64
        let eOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
        have hES : ChainlinkOff.entrySize.toNat = 48 := by decide
        have hESl : ChainlinkOff.entrySlot.toNat + 8 ≤ ChainlinkOff.entrySize.toNat := by decide
        have hEO : (eOff + ChainlinkOff.entrySlot).toNat + 8 ≤ dLen.toNat := by
          have hNoW : eOff.toNat + ChainlinkOff.entrySize.toNat < 2 ^ 64 := by
            have hIdxLt : idx.toNat < 2 ^ 32 := by
              have hLenLt : (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64.toNat < 2 ^ 32 :=
                (s.readU32 (fData + ChainlinkOff.liveLength)).toNat_lt
              have hModLt := Nat.mod_lt
                (((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
                  (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1).toNat)
                (UInt64.lt_iff_toNat_lt.mp hL)
              have hModEq : idx.toNat =
                  (((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
                    (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1).toNat) %
                    (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64.toNat :=
                UInt64.toNat_mod _ _
              omega
            have hMul : (idx * ChainlinkOff.entrySize).toNat = idx.toNat * 48 := by
              rw [UInt64.toNat_mul, hES, Nat.mod_eq_of_lt (by omega)]
            have hAdd : eOff.toNat = ChainlinkOff.headerTotal.toNat + idx.toNat * 48 := by
              have hHT : ChainlinkOff.headerTotal.toNat < 2 ^ 32 := by decide
              rw [u64_add_toNat_noWrap (by omega), hMul]
            have hHT : ChainlinkOff.headerTotal.toNat < 2 ^ 32 := by decide
            omega
          have hAdd1 : (eOff + ChainlinkOff.entrySlot).toNat = eOff.toNat + ChainlinkOff.entrySlot.toNat :=
            u64_add_toNat_noWrap (by omega)
          rw [u64_add_toNat_noWrap hNoW] at hEntN
          omega
        rw [hFD64 (eOff + ChainlinkOff.entrySlot) hEO] at hS1 hS2
        exact ⟨hSz, hD, hV, hR, hL, hEntSz, hS1, hS2⟩
      · rename_i hNCL
        simp only [hNCL, ↓reduceIte]
        split at h
        · rename_i hSB
          simp only [hSB, ↓reduceIte]
          obtain ⟨hSz, hD, hN, hP0, hS1, hS2⟩ := h
          have hSzN : SwitchboardOff.minSize.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hSz
          have hZ : (0 : UInt64).toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          have hNS : SwitchboardOff.numSamples.toNat < SwitchboardOff.minSize.toNat := by decide
          have hRS : SwitchboardOff.resSlot.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          rw [hFD64 0 (by omega)] at hD
          rw [hFD8 SwitchboardOff.numSamples (by omega)] at hN
          rw [hFD64 SwitchboardOff.resSlot (by omega)] at hP0 hS1 hS2
          exact ⟨hSz, hD, hN, hP0, hS1, hS2⟩
        · exact False.elim h

theorem feedQuoteSvm_of_accMemEq {s sClk : SvmState} {fData dLen feedP feedC : UInt64}
    {ft : UInt8} {pin : Bool} {fidPtr maxAge curSlot curTs : UInt64}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sClk.mem x = s.mem x)
    (hFDLo : ACC_MEM_LO.toNat ≤ fData.toNat)
    (hFDNW : fData.toNat + dLen.toNat < 2 ^ 64)
    (hFr : FeedFreshSvm s fData dLen ft pin fidPtr maxAge curSlot curTs)
    (hQ : FeedQuoteSvm sClk fData ft feedP feedC) :
    FeedQuoteSvm s fData ft feedP feedC := by
  have hFD8 : ∀ o : UInt64, o.toNat < dLen.toNat → sClk.readU8 (fData + o) = s.readU8 (fData + o) := by
    intro o ho
    have hA := u64_add_toNat_noWrap (a := fData) (b := o) (by omega)
    exact hMem _ (by omega)
  have hFD32 : ∀ o : UInt64, o.toNat + 4 ≤ dLen.toNat → sClk.readU32 (fData + o) = s.readU32 (fData + o) := by
    intro o ho
    have hA := u64_add_toNat_noWrap (a := fData) (b := o) (by omega)
    apply readU32_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := fData + o) (k := k) (by omega)
    exact hMem _ (by omega)
  have hFD64 : ∀ o : UInt64, o.toNat + 8 ≤ dLen.toNat → sClk.readU64 (fData + o) = s.readU64 (fData + o) := by
    intro o ho
    have hA := u64_add_toNat_noWrap (a := fData) (b := o) (by omega)
    apply readU64_eq_of_mem_eq
    intro k hk
    have hX := u64_add_ofNat_toNat_noWrap (a := fData + o) (k := k) (by omega)
    exact hMem _ (by omega)
  unfold FeedQuoteSvm at hQ ⊢
  unfold FeedFreshSvm at hFr
  split at hQ
  · rename_i hC
    simp only [hC, ↓reduceIte] at hFr ⊢
    have hSzN : FeedOff.size.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hFr.1
    have hP : FeedOff.price.toNat + 8 ≤ FeedOff.size.toNat := by decide
    have hCo : FeedOff.conf.toNat + 8 ≤ FeedOff.size.toNat := by decide
    rw [hFD64 FeedOff.price (by omega), hFD64 FeedOff.conf (by omega)] at hQ
    exact hQ
  · rename_i hNC
    simp only [hNC, ↓reduceIte] at hFr ⊢
    split at hQ
    · rename_i hP
      simp only [hP, ↓reduceIte] at hFr ⊢
      have hSzN : PythOff.minSize.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hFr.1
      have hPr : PythOff.price.toNat + 8 ≤ PythOff.minSize.toNat := by decide
      have hCo : PythOff.conf.toNat + 8 ≤ PythOff.minSize.toNat := by decide
      have hEx : PythOff.expo.toNat + 4 ≤ PythOff.minSize.toNat := by decide
      rw [hFD64 PythOff.price (by omega), hFD64 PythOff.conf (by omega),
          hFD32 PythOff.expo (by omega)] at hQ
      exact hQ
    · rename_i hNP
      simp only [hNP, ↓reduceIte] at hFr ⊢
      split at hQ
      · rename_i hCL
        simp only [hCL, ↓reduceIte] at hFr ⊢
        obtain ⟨hSz, _, _, _, hL, hEntSz, _, _⟩ := hFr
        have hSzN : (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat ≤ dLen.toNat :=
          UInt64.le_iff_toNat_le.mp hSz
        have hDec : ChainlinkOff.decimals.toNat <
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hLL : ChainlinkOff.liveLength.toNat + 4 ≤
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        have hLC : ChainlinkOff.liveCursor.toNat + 4 ≤
            (ChainlinkOff.headerTotal + ChainlinkOff.entrySize).toNat := by decide
        rw [hFD8 ChainlinkOff.decimals (by omega), hFD32 ChainlinkOff.liveLength (by omega),
            hFD32 ChainlinkOff.liveCursor (by omega)] at hQ
        let idx := ((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
          (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1) %
          (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64
        let eOff := ChainlinkOff.headerTotal + idx * ChainlinkOff.entrySize
        have hES : ChainlinkOff.entrySize.toNat = 48 := by decide
        have hALo : ChainlinkOff.entryAnswerLo.toNat + 8 ≤ ChainlinkOff.entrySize.toNat := by decide
        have hAHi : ChainlinkOff.entryAnswerHi.toNat + 8 ≤ ChainlinkOff.entrySize.toNat := by decide
        have hNoW : eOff.toNat + ChainlinkOff.entrySize.toNat < 2 ^ 64 := by
          have hIdxLt : idx.toNat < 2 ^ 32 := by
            have hLenLt : (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64.toNat < 2 ^ 32 :=
              (s.readU32 (fData + ChainlinkOff.liveLength)).toNat_lt
            have hModLt := Nat.mod_lt
              (((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
                (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1).toNat)
              (UInt64.lt_iff_toNat_lt.mp hL)
            have hModEq : idx.toNat =
                (((s.readU32 (fData + ChainlinkOff.liveCursor)).toUInt64 +
                  (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64 - 1).toNat) %
                  (s.readU32 (fData + ChainlinkOff.liveLength)).toUInt64.toNat :=
              UInt64.toNat_mod _ _
            omega
          have hMul : (idx * ChainlinkOff.entrySize).toNat = idx.toNat * 48 := by
            rw [UInt64.toNat_mul, hES, Nat.mod_eq_of_lt (by omega)]
          have hHT : ChainlinkOff.headerTotal.toNat < 2 ^ 32 := by decide
          have hAdd : eOff.toNat = ChainlinkOff.headerTotal.toNat + idx.toNat * 48 := by
            rw [u64_add_toNat_noWrap (by omega), hMul]
          omega
        have hEntN := UInt64.le_iff_toNat_le.mp hEntSz
        rw [u64_add_toNat_noWrap hNoW] at hEntN
        have hELo : (eOff + ChainlinkOff.entryAnswerLo).toNat + 8 ≤ dLen.toNat := by
          rw [u64_add_toNat_noWrap (by omega)]
          omega
        have hEHi : (eOff + ChainlinkOff.entryAnswerHi).toNat + 8 ≤ dLen.toNat := by
          rw [u64_add_toNat_noWrap (by omega)]
          omega
        dsimp only at hQ
        rw [hFD64 (eOff + ChainlinkOff.entryAnswerLo) hELo,
            hFD64 (eOff + ChainlinkOff.entryAnswerHi) hEHi] at hQ
        exact hQ
      · rename_i hNCL
        simp only [hNCL, ↓reduceIte] at hFr ⊢
        split at hQ
        · rename_i hSB
          simp only [hSB, ↓reduceIte] at hFr ⊢
          have hSzN : SwitchboardOff.minSize.toNat ≤ dLen.toNat := UInt64.le_iff_toNat_le.mp hFr.1
          have hVL : SwitchboardOff.resValLo.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          have hVH : SwitchboardOff.resValHi.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          have hSL : SwitchboardOff.resStdLo.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          have hSH : SwitchboardOff.resStdHi.toNat + 8 ≤ SwitchboardOff.minSize.toNat := by decide
          rw [hFD64 SwitchboardOff.resValLo (by omega), hFD64 SwitchboardOff.resValHi (by omega),
              hFD64 SwitchboardOff.resStdLo (by omega), hFD64 SwitchboardOff.resStdHi (by omega)] at hQ
          exact hQ
        · exact False.elim hQ

end Percolator.Matchers.Proofs
