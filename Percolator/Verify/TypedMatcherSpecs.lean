import Percolator.Verify.AbstractKernelSpecs
import Percolator.Matcher
import LeanSVM.Verify.UInt64ArithAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Matcher LeanSVM.Math
namespace Percolator.Verify.TypedMatcherSpecs
def legBuying (mode side : UInt8) : Bool := (mode != 1 && side != 0) || (mode == 1 && side == 0)
private theorem offerIsBuying_leg (mode side : UInt8) : offerIsBuying mode side = legBuying mode side := by
  unfold offerIsBuying legBuying
  cases h1 : (mode == 1) <;> cases h0 : (side == 0) <;> simp_all [bne]
def QuoteLeg (s0 s' : SvmState) (d ix j : UInt64) : Prop :=
  let o := (ix + 32) + j * 48
  let mode := s0.readU8 o
  let side := s0.readU8 (o + 1)
  let maxQty := s0.readU64 (o + 16)
  let mark := s0.readU64 (o + 32)
  let maxMove := s0.readU64 (o + 40)
  let maxFill := s0.readU64 (d + PropOff.maxFillQty)
  let fill := if maxQty < maxFill then maxQty else maxFill
  let exec := s'.readU64 (d + (PropOff.quotesBase + j * 16))
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty.toNat ∧ 0 < mark.toNat ∧
  s'.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) = fill ∧
  fill.toNat ≤ maxQty.toNat ∧ fill.toNat ≤ maxFill.toNat ∧ ((legBuying mode side = true ∧ mark.toNat ≤ exec.toNat ∧
      exec.toNat - mark.toNat ≤ mark.toNat * maxMove.toNat / 10000) ∨
   (legBuying mode side = false ∧ exec.toNat ≤ mark.toNat ∧
      mark.toNat - exec.toNat ≤ mark.toNat * maxMove.toNat / 10000))
theorem matcher_config_requires_authority
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hOk : handleUpdatePropAmm input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (keyPtr authority) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧ s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧ 28 ≤ ix.len.toNat ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧ 0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    readPubkey s' (ownerPtr ctx) = readPubkey s progId ∧
    s'.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    memEqOutside s'.mem s.mem (inSpanNat (dataPtr ctx + 176) 25) := by
  unfold handleUpdatePropAmm at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have frame : memEqOutside s'.mem s.mem (inSpanNat (ctx.dataPtr + 176) 25) := fun x hx => by svm_frame_close
  refine ⟨hreq_1, hreq_2, hreq_6, hreq_3, hreq_5, hreq_4, hreq, hreq_7.1, hreq_7.2,
    (by svm_frame_close : _ = _).trans hreq_5, by svm_frame_close,
    (by svm_frame_close : _ = _).trans hreq_3, by svm_frame_close, by svm_frame_close, ?_, frame⟩
  exact hs₄ ▸ SvmState.readU64_writeU64_same ..
private theorem copyAllowedFrame {dst src i count : UInt64} {s t : SvmState}
    (fits : dst.toNat + count.toNat * 8 ≤ 2^64) (run : copyAllowedMarketsLoop dst src i count s = .ok () t) :
    memEqOutside t.mem s.mem (inSpanNat dst (count.toNat * 8)) := by
  induction i using copyAllowedMarketsLoop.induct count generalizing s <;> rw [copyAllowedMarketsLoop] at run
  case case1 i hi ih =>
    svm_peel_loop run
    have addr := LoopAuto.u64_stride_addr (stride := 8) fits hi
    exact fun x hx => (ih run x hx).trans (by svm_frame_close)
  case case2 i hi =>
    rw [dite_eq_right hi] at run
    exact ((pure_ok_iff ..).mp run).2 ▸ fun _ _ => rfl
theorem matcher_init_pins_authorities
    (input : Ptr) (s s' : SvmState) (ctx authority : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, authority, ix, progId) s)
    (hOk : handleInitPropAmm input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hKeyDisj : spansDisjoint (dataPtr ctx) PropOff.size (keyPtr authority) 32)
    (hKeyFit : (keyPtr authority).toNat + 32 ≤ 2 ^ 64) :
    s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (dataPtr ctx + PropOff.magic) = 0 ∧ 36 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 ∧
    (s.readU64 (ix.ptr + 4)).toNat ≤ 10000 ∧ 0 < (s.readU64 (ix.ptr + 20)).toNat ∧
    s'.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s' (dataPtr ctx + PropOff.owner) = readPubkey s (keyPtr authority) ∧
    readPubkey s' (keyPtr authority) = readPubkey s (keyPtr authority) ∧
    s'.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    s'.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    s'.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    readPubkey s' (ownerPtr ctx) = readPubkey s progId ∧
    memEqOutside s'.mem s.mem (inSpanNat (dataPtr ctx) 272) := by
  unfold handleInitPropAmm at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have size : ctx.dataPtr.toNat = ctx.toNat + 88 := u64_add_toNat_noWrap (show ctx.toNat + 88 < _ by omega)
  have count : (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_7.1.2
  have start : (ctx.dataPtr + PropOff.allowedMarkets).toNat = ctx.dataPtr.toNat + 208 :=
    u64_add_toNat_noWrap (show _ + 208 < _ by omega)
  have tail := copyAllowedFrame (by omega) hOk
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, hreq, hreq_7.1.1, count,
    hreq_8.1, hreq_8.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | svm_frame_close
    | exact (by svm_frame_close : _ = _).trans hreq_4
end Percolator.Verify.TypedMatcherSpecs
namespace Percolator.Verify.TypedCompanionStrengthened
open TypedMatcherSpecs
def matcherNotional (n : Notional) : Nat := n.hi.toNat * 2 ^ 64 + n.lo.toNat
private theorem notionalHighStep (n : Notional) (qty mark : UInt64) (hp : mark ≤ MAX_PRICE) :
    (n.addProduct qty mark).hi.toNat ≤ n.hi.toNat + 1_000_000_000_001 := by
  have hm : mark.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hp
  have prod := Nat.mul_le_mul (Nat.le_of_lt qty.toNat_lt) hm
  have wide : (Core.Kernels.mulHi64 qty mark).toNat ≤ 1_000_000_000_000 := by
    simpa [Core.Kernels.Specs.mulHi64_spec] using (Nat.div_le_iff_le_mul (by decide)).2 (by omega)
  have carry : (if n.lo + qty * mark < n.lo then (1 : UInt64) else 0).toNat ≤ 1 := by split <;> decide
  change (n.hi + Core.Kernels.mulHi64 qty mark + (if n.lo + qty * mark < n.lo then 1 else 0)).toNat ≤ _
  rw [UInt64.toNat_add, UInt64.toNat_add]
  omega
private theorem scanHigh {ix i k maxFill : UInt64} {b a outB outA : Notional} {s t : SvmState}
    (h : scanBatchNotionals ix i k maxFill b a s = .ok (outB, outA) t) : t = s ∧
    outB.hi.toNat ≤ b.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 ∧
    outA.hi.toNat ≤ a.hi.toNat + (k.toNat - i.toNat) * 1_000_000_000_001 := by
  induction i, b, a using scanBatchNotionals.induct ix k maxFill with
  | case1 i b a hi ih1 ih2 =>
    rw [scanBatchNotionals, dite_eq_left hi] at h
    have inc := LoopAuto.idx_succ_toNat hi
    have il := UInt64.lt_iff_toNat_lt.mp hi
    svm_symexec +split h
    all_goals
      have nb := notionalHighStep b (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
      have na := notionalHighStep a (cappedFill (s.readU64 (ix + 32 + i * 48 + 16)) maxFill) _ hreq
      obtain ⟨state, hb, ha⟩ := (by first | exact ih1 _ _ h | exact ih2 _ _ h : t = s ∧ _ ∧ _)
      exact ⟨state, by omega⟩
  | case2 i b a hi =>
    rw [scanBatchNotionals, dite_eq_right hi] at h
    obtain ⟨⟨⟩, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨rfl, by omega⟩
theorem scanFits {ix k maxFill : UInt64} {outB outA : Notional} {s : SvmState} (hk : k.toNat ≤ 8)
    (h : scanBatchNotionals ix 0 k maxFill ⟨0, 0⟩ ⟨0, 0⟩ s = .ok (outB, outA) s) :
    matcherNotional outB * 5000 < 2 ^ 128 ∧ matcherNotional outA * 5000 < 2 ^ 128 := by
  have hs := (scanHigh h).2
  have := outB.lo.toNat_lt
  have := outA.lo.toNat_lt
  unfold matcherNotional
  change _ ≤ 0 + (k.toNat - 0) * _ ∧ _ ≤ 0 + (k.toNat - 0) * _ at hs
  omega
private instance (ix i k maxFill : UInt64) (a b : Notional) :
    SvmPeel.PureOp (scanBatchNotionals ix i k maxFill a b) := ⟨fun _ ⟨_, _⟩ _ run => (scanHigh run).1⟩
private theorem minGt (a b : UInt64) : (if a > b then b else a).toNat = min a.toNat b.toNat := by
  split <;> svm_u64_arith
private theorem subOrOne (m d : UInt64) : (if m > d then m - d else 1).toNat = max 1 (m.toNat - d.toNat) := by
  split <;> svm_u64_arith
def matcherLegSpread (mode side : UInt8) (buy sell : UInt64) : UInt64 := if offerIsBuying mode side then buy else sell
/-- The exact price written by an accepted leg, with unsigned flooring as in the program. -/
def matcherLegPrice (mode side : UInt8) (requested mark maxMove maxFill impact buy sell : UInt64) : Nat :=
  let qty := (cappedFill requested maxFill).toNat
  let rawBps := (matcherLegSpread mode side buy sell).toNat + qty * impact.toNat / POS_SCALE.toNat
  let delta := mark.toNat * min rawBps maxMove.toNat / BPS_DEN.toNat
  if offerIsBuying mode side then mark.toNat + delta else max 1 (mark.toNat - delta)
def ExactLeg (s t : SvmState) (d ix j nAllowed maxFill buy sell : UInt64) : Prop :=
  let o := ix + 32 + j * 48
  let mid := s.readU64 (o + 8)
  let qty := s.readU64 (o + 16)
  let mark := s.readU64 (o + 32)
  let move := s.readU64 (o + 40)
  let impact := s.readU64 (d + PropOff.impactBps)
  checkMarketAllowedLoop d mid 0 nAllowed s = .ok () s ∧
  (∃ a, a < nAllowed ∧ mid = s.readU64 (d + (PropOff.allowedMarkets + a * 8))) ∧
  (t.readU64 (d + (PropOff.quotesBase + j * 16))).toNat =
    matcherLegPrice (s.readU8 (o + 0)) (s.readU8 (o + 1)) qty mark move maxFill impact buy sell
/-- The allowlist loop is read-only, and it succeeds on any state agreeing on the allowlist. -/
private theorem allowedLoop {d mid i count : UInt64} {s t u : SvmState}
    (hw : ∀ j, j < count → s.readU64 (d + (PropOff.allowedMarkets + j * 8)) =
      u.readU64 (d + (PropOff.allowedMarkets + j * 8))) (h : checkMarketAllowedLoop d mid i count s = .ok () t) :
    t = s ∧ checkMarketAllowedLoop d mid i count u = .ok () u ∧
      ∃ a, a < count ∧ mid = u.readU64 (d + (PropOff.allowedMarkets + a * 8)) := by
  induction i using checkMarketAllowedLoop.induct count with
  | case1 i hi ih =>
    rw [checkMarketAllowedLoop, dite_eq_left hi] at h ⊢
    simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, ← hw i hi]
    svm_peel_loop h
    · rw [ite_eq_left hbranch]
      exact ⟨hpost, rfl, i, hi, (beq_iff_eq.mp hbranch).symm.trans (hw i hi)⟩
    · rw [ite_eq_right hbranch]
      exact ih h
  | case2 i hi =>
    rw [checkMarketAllowedLoop, dite_eq_right hi] at h
    svm_peel_loop h
private instance (d mid i count : UInt64) : SvmPeel.PureOp (checkMarketAllowedLoop d mid i count) :=
  ⟨fun s ⟨⟩ _ h => (allowedLoop (u := s) (fun _ _ => rfl) h).1⟩
theorem exactQuoteLoop {d ix buy sell maxFill count i k : UInt64} {origin s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64) (ha : STACK_MEM_HI.toNat ≤ d.toNat) (hk : k.toNat ≤ 8) (hc : count.toNat ≤ 8)
    (hl : 16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat) (hh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (sep : ∀ j : UInt64, j < k → STACK_MEM_HI.toNat ≤ (ix + 32 + j * 48).toNat ∧
      (ix + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix + 32 + j * 48).toNat + 48 ≤ d.toNat ∨ d.toNat + 272 ≤ (ix + 32 + j * 48).toNat))
    (hfill : maxFill = origin.readU64 (d + PropOff.maxFillQty)) (prior : MemBelowBoundOr STACK_MEM_HI.toNat origin s
      (fun x => d.toNat + 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16))
    (h : quoteBatchOffersLoop d ix buy sell maxFill count i k s = .ok () t) : MemBelowBoundOr STACK_MEM_HI.toNat s t
      (fun x => d.toNat + 16 + i.toNat * 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16) ∧
      ∀ j, i ≤ j → j < k → ExactLeg origin t d ix j count maxFill buy sell ∧ QuoteLeg origin t d ix j := by
  induction i using quoteBatchOffersLoop.induct ix k generalizing s t with
  | case1 i hi ih =>
    rw [quoteBatchOffersLoop, dite_eq_left hi] at h
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hinc := LoopAuto.idx_succ_toNat hi
    have m16 : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (show i.toNat * 16 < 2 ^ 64 by omega)
    svm_symexec +split h
    all_goals
      have room := hstack.1
      obtain ⟨ihF, ihL⟩ := ih (by omega) (Nat.le_trans hframe.spLe hh) (by svm_frame_close) h
      refine ⟨by svm_frame_close, fun j hij hjk => ?_⟩
      by_cases hj : j = i
      · subst hj
        have eqs : ∀ off : UInt64, off.toNat + 8 ≤ 48 →
            origin.readU64 (ix + 32 + j * 48 + off) = s.readU64 (ix + 32 + j * 48 + off) ∧
              origin.readU8 (ix + 32 + j * 48 + off) = s.readU8 (ix + 32 + j * 48 + off) := by
          have := sep j hi
          exact fun off hoff => ⟨by svm_frame_close, by svm_frame_close⟩
        obtain ⟨-, run, allowed⟩ := allowedLoop (u := origin) (fun a ha => by
          have := UInt64.lt_iff_toNat_lt.mp ha
          have : (a * 8).toNat = a.toNat * 8 := MathAuto.toNat_mul_eq (show a.toNat * 8 < 2 ^ 64 by omega)
          svm_frame_close) hcheckMarketAllowedLoop
        have priceEq : t.readU64 (d + (PropOff.quotesBase + j * 16)) =
            s₃.readU64 (d + (PropOff.quotesBase + j * 16)) := by svm_frame_close
        have fillEq : t.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) =
            cappedFill (s.readU64 (ix + 32 + j * 48 + 16)) maxFill := by svm_frame_close
        constructor
        · unfold ExactLeg
          simp (disch := decide) only [eqs, show origin.readU64 (d + PropOff.impactBps) =
            s.readU64 (d + PropOff.impactBps) by svm_frame_close]
          refine ⟨run, allowed, ?_⟩
          rw [priceEq, hs₃, readU64_writeU64_same']
          simp only [matcherLegPrice, matcherLegSpread, ← hmulDiv_2, ← MathAuto.toNat_add_eq hadd]
          rw [← minGt, ← hmulDiv_2_1]
          simp only [hc_1, ↓reduceIte, Bool.false_eq_true]
          first | exact MathAuto.toNat_add_eq hadd_1 | exact subOrOne _ _
        · unfold QuoteLeg
          have modeEq := (eqs 0 (by decide)).2
          simp only [UInt64.add_zero] at modeEq
          simp (disch := decide) only [modeEq, eqs, ← hfill, fillEq]
          obtain ⟨⟨⟨modes, qty⟩, mark⟩, _⟩ := hreq_1
          refine ⟨by simpa [or_assoc] using modes, UInt64.lt_iff_toNat_lt.mp qty, UInt64.lt_iff_toNat_lt.mp mark,
            rfl, (Core.Kernels.Specs.minU_toNat ..) ▸ Nat.min_le_left ..,
            (Core.Kernels.Specs.minU_toNat ..) ▸ Nat.min_le_right .., ?_⟩
          rw [priceEq, hs₃, readU64_writeU64_same']
          have bound (a b c : Nat) := Nat.div_le_div_right (c := 10000) (Nat.mul_le_mul_left a (Nat.min_le_right b c))
          rw [minGt] at hmulDiv_2_1
          have hm := UInt64.lt_iff_toNat_lt.mp mark
          have hd : delta.toNat ≤ (s.readU64 (ix + 32 + j * 48 + 32)).toNat *
              (s.readU64 (ix + 32 + j * 48 + 40)).toNat / 10000 := hmulDiv_2_1 ▸ bound ..
          simp only [UInt64.add_zero] at hc_1
          rw [← offerIsBuying_leg]
          first
            | rw [MathAuto.toNat_add_eq hadd_1]
              exact Or.inl ⟨hc_1, by omega, by omega⟩
            | refine Or.inr ⟨Bool.eq_false_iff.mpr hc_1, ?_⟩
              rw [subOrOne]
              omega
      · have hle := UInt64.le_iff_toNat_le.mp hij
        have hne : j.toNat ≠ i.toNat := fun e => hj (UInt64.toNat_inj.mp e)
        exact ihL j (UInt64.le_iff_toNat_le.mpr (by omega)) hjk
  | case2 i hi =>
    rw [quoteBatchOffersLoop, dite_eq_right hi] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    refine ⟨fun _ _ => rfl, fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) hi⟩
end Percolator.Verify.TypedCompanionStrengthened
namespace Percolator.Verify.TypedMatcherSpecs
open TypedCompanionStrengthened
theorem matcher_match_return_header_and_bounds
    (input : Ptr) (s s' : SvmState) (n : UInt64) (ctx : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (hParse : Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s)
    (hOk : handlePropAmmQuote input s = .ok () s') (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat) (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64) (hDisj : spansDisjoint (dataPtr ctx) PropOff.size ix.ptr ix.len)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.mem ctx = ABI.nonDupMarker ∧ s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧ s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU8 (dataPtr ctx + PropOff.paused) = 0 ∧ 1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
    1 ≤ (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
    (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
    s'.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧ s'.readU32 (dataPtr ctx + PropOff.status) = 0 ∧
    s'.readU64 (dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 → QuoteLeg s s' (dataPtr ctx) ix.ptr j) ∧
    readPubkey s' (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    s'.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (dataPtr ctx + PropOff.halfSpreadBps) ∧
    s'.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (dataPtr ctx + PropOff.impactBps) ∧
    s'.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (dataPtr ctx + PropOff.maxFillQty) ∧
    s'.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (dataPtr ctx + PropOff.paused) ∧
    s'.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (dataPtr ctx + PropOff.allowedCount) ∧
    (∀ i : UInt64, i.toNat < 8 →
      s'.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
        s.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (dataPtr ctx) 144 x → s'.mem x = s.mem x) := by
  unfold handlePropAmmQuote at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  let d := ctx.dataPtr
  let k := (s.readU8 (ix.ptr + 1)).toUInt64
  have hkn : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
  have hcn : (s.readU8 (d + PropOff.allowedCount)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_7.2
  have fits := UInt64.le_iff_toNat_le.mp hreq_6.2
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at fits
  rw [Nat.mod_eq_of_lt (show k.toNat * 48 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)] at fits
  have size : d.toNat = ctx.toNat + 88 := u64_add_toNat_noWrap (show ctx.toNat + 88 < _ by omega)
  have stack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have disj : d.toNat + 272 ≤ ix.ptr.toNat ∨ ix.ptr.toNat + ix.len.toNat ≤ d.toNat := hDisj
  obtain ⟨buy, sell, q, run, tail⟩ : ∃ buy sell q,
      quoteBatchOffersLoop d ix.ptr buy sell _ _ 0 k s = .ok () q ∧ (_ : SolanaM Unit) q = .ok () s' := by
    svm_symexec +split hOk
    all_goals
      obtain ⟨_, q, run, tail⟩ := step_bind hOk
      exact ⟨_, _, q, run, tail⟩
  have ⟨frame, legs⟩ := exactQuoteLoop (d := d) (by omega) (by omega) hkn hcn
    (by simpa using (show 16 * k.toNat ≤ _ by omega)) hHi (fun j hj => by
      have hjn := UInt64.lt_iff_toNat_lt.mp hj
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
      omega) rfl (fun _ _ => rfl) run
  svm_symexec tail
  refine ⟨((AccountView.requireNonDup_ok_iff ..).mp (by assumption)).1, hreq_1, hreq_2, hreq_3,
    hreq_4, hreq_5, hreq.1, hreq.2, hreq_6.1.1, hkn,
    hreq_7.1, hcn, by svm_frame_close, by svm_frame_close, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ‹s' = _› ▸ SvmState.readU64_writeU64_same ..
  · intro j hj
    have leg := (legs j UInt64.zero_le hj).2
    have hjn : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hj
    have : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (show j.toNat * 16 < 2^64 by omega)
    unfold QuoteLeg at leg ⊢
    rw [show s'.readU64 (d + (PropOff.quotesBase + j * 16)) =
        q.readU64 (d + (PropOff.quotesBase + j * 16)) by svm_frame_close,
      show s'.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) =
        q.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) by svm_frame_close]
    exact leg
  all_goals first
    | svm_frame_close
    | intro i hi
      have : (i * 8).toNat = i.toNat * 8 := MathAuto.toNat_mul_eq (show i.toNat * 8 < 2^64 by omega)
      svm_frame_close
    | intro x hx ho
      svm_frame_close
end Percolator.Verify.TypedMatcherSpecs
