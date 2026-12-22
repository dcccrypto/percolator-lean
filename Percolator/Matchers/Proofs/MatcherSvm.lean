
import Percolator.Matchers.Proofs.Common
import Percolator.Matchers.Audit.Matcher

/-!
# Percolator.Matchers.Proofs.MatcherSvm

Kernel-checked universal proofs of all 4 security promises for `Percolator.Matcher` (`PropAMM`)
directly over REAL compiled `Percolator.Matcher.dispatch`, combined with all 4 paired `*NV`
witnesses into `matcher_complete : MatcherPromises`.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.DoStep
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.Matcher
open Percolator.Matchers.Impl Percolator.Matchers.Audit


/-! ### 1. Dispatch Routing & Pure Loop Lemmas -/

theorem matcher_dispatch_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ixData : ByteArray} (hB : AgaveTxBounds c ms sg ixData) (hPos : 0 < ixData.size) :
    Percolator.Matcher.dispatch ACC_MEM_LO (serializeTx c ms sg ixData pid) =
      let op := byteArrayRead ixData 0
      (if op == 0 then handleInitPropAmm ACC_MEM_LO
       else if op == 1 then handleUpdatePropAmm ACC_MEM_LO
       else if op == 2 then handlePropAmmQuote ACC_MEM_LO
       else SolanaM.fail PErr.invalidInstruction) (serializeTx c ms sg ixData pid) := by
  unfold Percolator.Matcher.dispatch
  have hParse := parseIxOnly_of_bounds hB (pid := pid)
  have hLe : (1 : UInt64) ≤ UInt64.ofNat ixData.size :=
    UInt64.le_iff_toNat_le.mpr (by
      rw [ixLen_toNat_of_bounds hB]
      exact hPos)
  have hOp : (serializeTx c ms sg ixData pid).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ixData 0 := by
    simpa [UInt64.add_zero] using ixByte_of_bounds hB (pid := pid) (off := 0) hPos
  simp only [Bind.bind, SolanaM.bind, hParse, SolanaM.require, ge_iff_le, decide_eq_true hLe,
    ↓reduceIte, SolanaM.pure, loadU8, rawLoadU8, hOp]

private theorem copyAllowedMarketsLoop_spec {dst src i count : UInt64} {s t : SvmState}
    (hDst : dst.toNat + count.toNat * 8 ≤ 2 ^ 64)
    (hSrc : src.toNat + count.toNat * 8 ≤ 2 ^ 64)
    (hDisj : dst.toNat + count.toNat * 8 ≤ src.toNat ∨ src.toNat + count.toNat * 8 ≤ dst.toNat)
    (hRun : copyAllowedMarketsLoop dst src i count s = .ok () t) :
    memEqOutside t.mem s.mem
      (fun x => dst.toNat + i.toNat * 8 ≤ x.toNat ∧ x.toNat < dst.toNat + count.toNat * 8) ∧
    (∀ j : UInt64, i ≤ j → j < count →
      t.readU64 (dst + j * 8) = s.readU64 (src + j * 8) ∧ 0 < t.readU64 (dst + j * 8)) := by
  induction i using copyAllowedMarketsLoop.induct count generalizing s with
  | case1 i hi ih =>
    rw [copyAllowedMarketsLoop, dite_eq_left hi] at hRun
    have hIn : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have hInc := LoopAuto.idx_succ_toNat hi
    have hAddrD := LoopAuto.u64_stride_addr (stride := 8) hDst hi
    have hAddrS := LoopAuto.u64_stride_addr (stride := 8) hSrc hi
    svm_peel_loop hRun
    obtain ⟨hTailFrame, hTailVal⟩ := ih hRun
    have hFrame : memEqOutside t.mem s.mem
        (fun x => dst.toNat + i.toNat * 8 ≤ x.toNat ∧ x.toNat < dst.toNat + count.toNat * 8) := by
      intro x hx
      have hx' : ¬ (dst.toNat + (i + 1).toNat * 8 ≤ x.toNat ∧ x.toNat < dst.toNat + count.toNat * 8) := by
        omega
      exact (hTailFrame x hx').trans (by svm_frame_close)
    refine ⟨hFrame, fun j hij hjk => ?_⟩
    by_cases hEq : j = i
    · subst hEq
      have hRead : t.readU64 (dst + j * 8) = st.readU64 (dst + j * 8) := by svm_frame_close
      have hWr : st.readU64 (dst + j * 8) = s.readU64 (src + j * 8) := by
        rw [hst, SvmState.readU64_writeU64_same]
      rw [hRead, hWr]
      exact ⟨rfl, hreq⟩
    · have hLt : i < j := by
        have hLe := UInt64.le_iff_toNat_le.mp hij
        have hNe : j.toNat ≠ i.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hSuccLe : i + 1 ≤ j := UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.lt_iff_toNat_lt.mp hLt
        omega)
      have hJAddrS := LoopAuto.u64_stride_addr (stride := 8) hSrc hjk
      have hSrcEq : st.readU64 (src + j * 8) = s.readU64 (src + j * 8) := by svm_frame_close
      simpa [hSrcEq] using hTailVal j hSuccLe hjk
  | case2 i hi =>
    rw [copyAllowedMarketsLoop, dite_eq_right hi] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact ⟨fun _ _ => rfl, fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) hi⟩

private theorem scanBatchNotionals_pure {ix i k maxFill : UInt64}
    {b a outB outA : Notional} {s t : SvmState}
    (h : scanBatchNotionals ix i k maxFill b a s = .ok (outB, outA) t) : t = s := by
  induction i, b, a using scanBatchNotionals.induct ix k maxFill with
  | case1 i b a hi ih1 ih2 =>
    rw [scanBatchNotionals, dite_eq_left hi] at h
    svm_symexec +split h
    all_goals first | exact ih1 _ _ h | exact ih2 _ _ h
  | case2 i b a hi =>
    rw [scanBatchNotionals, dite_eq_right hi] at h
    exact ((pure_ok_iff ..).mp h).2

private instance (ix i k maxFill : UInt64) (a b : Notional) :
    SvmPeel.PureOp (scanBatchNotionals ix i k maxFill a b) :=
  ⟨fun _ ⟨_, _⟩ _ run => scanBatchNotionals_pure run⟩

private theorem checkMarketAllowedLoop_spec {d mid i count : UInt64} {s t : SvmState}
    (h : checkMarketAllowedLoop d mid i count s = .ok () t) :
    t = s ∧ ∃ a : UInt64, a < count ∧ s.readU64 (d + (PropOff.allowedMarkets + a * 8)) = mid := by
  induction i using checkMarketAllowedLoop.induct count with
  | case1 i hi ih =>
    rw [checkMarketAllowedLoop, dite_eq_left hi] at h
    svm_peel_loop h
    · exact ⟨hpost, i, hi, beq_iff_eq.mp hbranch⟩
    · exact ih h
  | case2 i hi =>
    rw [checkMarketAllowedLoop, dite_eq_right hi] at h
    svm_peel_loop h

private instance (d mid i count : UInt64) :
    SvmPeel.PureOp (checkMarketAllowedLoop d mid i count) :=
  ⟨fun _ ⟨⟩ _ run => (checkMarketAllowedLoop_spec run).1⟩

private theorem minGt_toNat (a b : UInt64) :
    (if a > b then b else a).toNat = min a.toNat b.toNat := by
  split
  all_goals svm_u64_arith

private theorem subOrOne_toNat (m d : UInt64) :
    (if m > d then m - d else 1).toNat = max 1 (m.toNat - d.toNat) := by
  split
  all_goals svm_u64_arith

private theorem cappedFill_le (a b : UInt64) : cappedFill a b ≤ a ∧ cappedFill a b ≤ b := by
  unfold cappedFill
  split
  · exact ⟨UInt64.le_refl _, by svm_u64_arith⟩
  · exact ⟨by svm_u64_arith, UInt64.le_refl _⟩

private theorem quoteBatchOffersLoop_spec {d ix buy sell maxFill count i k : UInt64}
    {origin s t : SvmState}
    (hd : d.toNat + 272 ≤ 2 ^ 64)
    (ha : STACK_MEM_HI.toNat ≤ d.toNat)
    (hk : k.toNat ≤ 8) (hc : count.toNat ≤ 8)
    (hl : 16 * (k.toNat - i.toNat) ≤ s.stackSp.toNat)
    (hh : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSep : ∀ j : UInt64, j < k →
      STACK_MEM_HI.toNat ≤ (ix + 32 + j * 48).toNat ∧
      (ix + 32 + j * 48).toNat + 48 ≤ 2 ^ 64 ∧
      ((ix + 32 + j * 48).toNat + 48 ≤ d.toNat ∨ d.toNat + 272 ≤ (ix + 32 + j * 48).toNat))
    (hPrior : MemBelowBoundOr STACK_MEM_HI.toNat origin s
      (fun x => d.toNat + 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16))
    (hRun : quoteBatchOffersLoop d ix buy sell maxFill count i k s = .ok () t) :
    MemBelowBoundOr STACK_MEM_HI.toNat s t
      (fun x => d.toNat + 16 + i.toNat * 16 ≤ x.toNat ∧ x.toNat < d.toNat + 16 + k.toNat * 16) ∧
    ∀ j : UInt64, i ≤ j → j < k →
      let o := ix + 32 + j * 48
      let mode := origin.readU8 o
      let side := origin.readU8 (o + 1)
      let rFlags := origin.readU8 (o + 2)
      let mid := origin.readU64 (o + 8)
      let maxQty := origin.readU64 (o + 16)
      let markP := origin.readU64 (o + 32)
      let maxMove := origin.readU64 (o + 40)
      let execP := t.readU64 (d + (PropOff.quotesBase + j * 16))
      let fillQ := t.readU64 (d + ((PropOff.quotesBase + j * 16) + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ (rFlags &&& 1) = 0 ∧
      0 < maxQty ∧ 0 < markP ∧ markP ≤ MAX_PRICE ∧ 0 < execP ∧
      (∃ a : UInt64, a < count ∧ origin.readU64 (d + (PropOff.allowedMarkets + a * 8)) = mid) ∧
      fillQ = cappedFill maxQty maxFill ∧
      fillQ ≤ maxQty ∧ fillQ ≤ maxFill ∧
      (if offerIsBuying mode side then
         markP.toNat ≤ execP.toNat ∧
         execP.toNat - markP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat
       else
         execP.toNat ≤ markP.toNat ∧
         markP.toNat - execP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat) := by
  induction i using quoteBatchOffersLoop.induct ix k generalizing s t with
  | case1 i hi ih =>
    rw [quoteBatchOffersLoop, dite_eq_left hi] at hRun
    have hin := UInt64.lt_iff_toNat_lt.mp hi
    have hinc := LoopAuto.idx_succ_toNat hi
    have m16 : (i * 16).toNat = i.toNat * 16 := MathAuto.toNat_mul_eq (show i.toNat * 16 < 2 ^ 64 by omega)
    svm_symexec +split hRun
    all_goals
      have room := hstack.1
      obtain ⟨ihF, ihL⟩ := ih (by omega) (Nat.le_trans hframe.spLe hh) (by svm_frame_close) hRun
      refine ⟨by svm_frame_close, fun j hij hjk => ?_⟩
      by_cases hj : j = i
      · subst hj
        have hS := hSep j hi
        have eqs : ∀ off : UInt64, off.toNat + 8 ≤ 48 →
            origin.readU64 (ix + 32 + j * 48 + off) = s.readU64 (ix + 32 + j * 48 + off) ∧
              origin.readU8 (ix + 32 + j * 48 + off) = s.readU8 (ix + 32 + j * 48 + off) :=
          fun off hoff => ⟨by svm_frame_close, by svm_frame_close⟩
        have modeEq : origin.readU8 (ix + 32 + j * 48) = s.readU8 (ix + 32 + j * 48 + 0) := by
          simpa [UInt64.add_zero] using (eqs 0 (by decide)).2
        have sideEq := (eqs 1 (by decide)).2
        have flagEq := (eqs 2 (by decide)).2
        have midEq := (eqs 8 (by decide)).1
        have qtyEq := (eqs 16 (by decide)).1
        have markEq := (eqs 32 (by decide)).1
        have moveEq := (eqs 40 (by decide)).1
        obtain ⟨-, a, haLt, haMid⟩ := checkMarketAllowedLoop_spec hcheckMarketAllowedLoop
        have haOrig : origin.readU64 (d + (PropOff.allowedMarkets + a * 8)) =
            s.readU64 (d + (PropOff.allowedMarkets + a * 8)) := by
          have han := UInt64.lt_iff_toNat_lt.mp haLt
          have : (a * 8).toNat = a.toNat * 8 := MathAuto.toNat_mul_eq (show a.toNat * 8 < 2 ^ 64 by omega)
          svm_frame_close
        have priceEq : t.readU64 (d + (PropOff.quotesBase + j * 16)) =
            s₃.readU64 (d + (PropOff.quotesBase + j * 16)) := by svm_frame_close
        have fillEq : t.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) =
            cappedFill (s.readU64 (ix + 32 + j * 48 + 16)) maxFill := by svm_frame_close
        obtain ⟨⟨⟨modes, qtyPos⟩, markPos⟩, markLe⟩ := hreq_1
        have hCapLe := cappedFill_le (s.readU64 (ix + 32 + j * 48 + 16)) maxFill
        have hBound : delta.toNat ≤ (s.readU64 (ix + 32 + j * 48 + 32)).toNat *
            (s.readU64 (ix + 32 + j * 48 + 40)).toNat / BPS_DEN.toNat := by
          have hDiv := fun (a b c : Nat) =>
            Nat.div_le_div_right (c := BPS_DEN.toNat) (Nat.mul_le_mul_left a (Nat.min_le_right b c))
          rw [minGt_toNat] at hmulDiv_2_1
          exact hmulDiv_2_1 ▸ hDiv ..
        have hmPos : 0 < (s.readU64 (ix + 32 + j * 48 + 32)).toNat := UInt64.lt_iff_toNat_lt.mp markPos
        dsimp only
        rw [modeEq, sideEq, flagEq, midEq, qtyEq, markEq, moveEq, fillEq, priceEq,
            hs₃, readU64_writeU64_same']
        refine ⟨by simpa [or_assoc] using modes, hreq, qtyPos, markPos, markLe, ?_,
          ⟨a, haLt, haOrig.trans haMid⟩, rfl, hCapLe.1, hCapLe.2, ?_⟩
        · first
            | exact UInt64.lt_iff_toNat_lt.mpr (by
                change 0 < _
                rw [MathAuto.toNat_add_eq hadd_1]
                omega)
            | exact UInt64.lt_iff_toNat_lt.mpr (by
                change 0 < _
                rw [subOrOne_toNat]
                omega)
        · first
            | rw [ite_eq_left hc_1, MathAuto.toNat_add_eq hadd_1]
              exact ⟨by omega, by omega⟩
            | rw [ite_eq_right hc_1, subOrOne_toNat]
              exact ⟨by omega, by omega⟩
      · have hle := UInt64.le_iff_toNat_le.mp hij
        have hne : j.toNat ≠ i.toNat := fun e => hj (UInt64.toNat_inj.mp e)
        exact ihL j (UInt64.le_iff_toNat_le.mpr (by omega)) hjk
  | case2 i hi =>
    rw [quoteBatchOffersLoop, dite_eq_right hi] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact ⟨fun _ _ => rfl, fun j hij hjk => absurd (UInt64.lt_of_le_of_lt hij hjk) hi⟩


/-! ### 2. Abstract `SvmState` Handler Lemmas (Fast `svm_symexec` + `svm_frame_close`) -/

theorem writeU8_mem_other {s : SvmState} {p x : Ptr} {v : UInt8} (h : x ≠ p) :
    (s.writeU8 p v).mem x = s.mem x := by
  simp [SvmState.writeU8, h]

theorem readU8_writeU8_same (s : SvmState) (p : Ptr) (v : UInt8) :
    (s.writeU8 p v).readU8 p = v := by
  simp [SvmState.readU8, SvmState.writeU8]

theorem readU8_writeU8_other {s : SvmState} {p x : Ptr} {v : UInt8} (h : x ≠ p) :
    (s.writeU8 p v).readU8 x = s.readU8 x := by
  simp [SvmState.readU8, SvmState.writeU8, h]

theorem writeU32_mem_outside {s : SvmState} {p x : Ptr} {v : UInt32}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (hOut : ∀ k : Nat, k < 4 → x.toNat ≠ p.toNat + k) :
    (s.writeU32 p v).mem x = s.mem x := by
  have hNe : ∀ k : Nat, k < 4 → x ≠ p + UInt64.ofNat k := by
    intro k hk heq
    have := congrArg UInt64.toNat heq
    rw [u64_add_ofNat_toNat_noWrap (by omega)] at this
    exact hOut k hk this
  have hP2 : p + 2 + 1 = p + 3 := by
    apply UInt64.toNat_inj.mp
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h3 : (3 : UInt64).toNat = 3 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [u64_add_toNat_noWrap (by
      rw [h2]
      omega), h2, h1]
      omega),
        u64_add_toNat_noWrap (by
          rw [h2]
          omega), u64_add_toNat_noWrap (by
          rw [h3]
          omega), h2, h1, h3]
  have h0 : x ≠ p := by simpa using hNe 0 (by decide)
  have h1 : x ≠ p + 1 := hNe 1 (by decide)
  have h2 : x ≠ p + 2 := hNe 2 (by decide)
  have h3 : x ≠ p + 3 := hNe 3 (by decide)
  unfold SvmState.writeU32 SvmState.writeU16
  dsimp only
  rw [hP2, writeU8_mem_other h3, writeU8_mem_other h2, writeU8_mem_other h1, writeU8_mem_other h0]

theorem readU64_writeU8_outside {s : SvmState} {p q : Ptr} {v : UInt8}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hOut : q.toNat < p.toNat ∨ p.toNat + 8 ≤ q.toNat) :
    (s.writeU8 q v).readU64 p = s.readU64 p := by
  apply readU64_eq_of_mem_eq
  intro k hk
  apply writeU8_mem_other
  intro heq
  have := congrArg UInt64.toNat heq
  rw [u64_add_ofNat_toNat_noWrap (by omega)] at this
  omega

theorem initPropAmm_svm
    {input : Ptr} {s post : SvmState} {ctx owner : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s)
    (hOk : handleInitPropAmm input s = .ok () post)
    (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hKeyA : ACC_MEM_LO.toNat ≤ (keyPtr owner).toNat)
    (hKeyDisj : spansDisjoint (dataPtr ctx) PropOff.size (keyPtr owner) 32)
    (hKeyFit : (keyPtr owner).toNat + 32 ≤ 2 ^ 64)
    (hIxFit : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hIxDisj : (dataPtr ctx).toNat + 272 ≤ ix.ptr.toNat)
    (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (ctx + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (dataPtr ctx + 0) = 0 ∧
    36 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 2)).toUInt64.toNat ∧
    (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 ∧
    28 + (s.readU8 (ix.ptr + 2)).toUInt64.toNat * 8 ≤ ix.len.toNat ∧
    s.readU64 (ix.ptr + 4) ≤ BPS_DEN ∧
    0 < s.readU64 (ix.ptr + 20) ∧
    post.readU32 (dataPtr ctx + 0) = MAGIC_MRET ∧
    post.readU32 (dataPtr ctx + 4) = 0 ∧
    readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s (keyPtr owner) ∧
    post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    post.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    post.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (ix.ptr + 1) ∧
    post.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (ix.ptr + 2) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 2)).toUInt64 →
      post.readU64 (dataPtr ctx + PropOff.allowedMarkets + j * 8) = s.readU64 (ix.ptr + 28 + j * 8) ∧
      0 < post.readU64 (dataPtr ctx + PropOff.allowedMarkets + j * 8)) ∧
    MemStackOr s post (inSpanNat (dataPtr ctx) 272) := by
  unfold handleInitPropAmm at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have hD88 : (dataPtr ctx).toNat = ctx.toNat + 88 := u64_add_toNat_noWrap (show ctx.toNat + 88 < _ by omega)
  have hCnt : (s.readU8 (ix.ptr + 2)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_7.1.2
  have hLenN : 28 + (s.readU8 (ix.ptr + 2)).toUInt64.toNat * 8 ≤ ix.len.toNat := by
    have h := UInt64.le_iff_toNat_le.mp hreq_7.2
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hDst : (dataPtr ctx + PropOff.allowedMarkets).toNat = (dataPtr ctx).toNat + 208 :=
    u64_add_toNat_noWrap (show _ + (208 : UInt64).toNat < _ by
      have : (208 : UInt64).toNat = 208 := rfl
      omega)
  have hSrc : (ix.ptr + 28).toNat = ix.ptr.toNat + 28 :=
    u64_add_toNat_noWrap (by
      have h36 : (36 : UInt64).toNat = 36 := rfl
      have h28 : (28 : UInt64).toNat = 28 := rfl
      have := UInt64.le_iff_toNat_le.mp hreq
      omega)
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨hLF, hLV⟩ := copyAllowedMarketsLoop_spec
    (by omega) (by omega) (Or.inl (by omega)) hOk
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, UInt64.le_iff_toNat_le.mp hreq,
    UInt64.le_iff_toNat_le.mp hreq_7.1.1, hCnt, hLenN, hreq_8.1, hreq_8.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hEq : post.readU32 (dataPtr ctx + 0) = s₉.readU32 (dataPtr ctx + 0) := by svm_frame_close
    rw [hEq]
    svm_frame_close
  · have hEq : post.readU32 (dataPtr ctx + 4) = s₉.readU32 (dataPtr ctx + 4) := by svm_frame_close
    rw [hEq]
    svm_frame_close
  · have hEq : readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s₉ (dataPtr ctx + PropOff.owner) := by
      svm_frame_close
    have hEq2 : readPubkey s₉ (dataPtr ctx + PropOff.owner) = readPubkey s₄ (dataPtr ctx + PropOff.owner) := by
      svm_frame_close
    have hDstOwn : (dataPtr ctx + PropOff.owner).toNat = (dataPtr ctx).toNat + 144 :=
      u64_add_toNat_noWrap (by
        have : PropOff.owner.toNat = 144 := rfl
        omega)
    have hDisj32 : spansDisjoint (dataPtr ctx + PropOff.owner) 32 (keyPtr owner) 32 := by
      unfold spansDisjoint at hKeyDisj ⊢
      have hP : PropOff.size.toNat = 272 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      omega
    have hS4 : s₄ = writePubkey s₃ (dataPtr ctx + PropOff.owner) (readPubkey s₃ (keyPtr owner)) :=
      (pubkeyCopy_ok_iff _ _ _ _ hDisj32 (by omega) hKeyFit).mp hcopy
    have hS3 : readPubkey s₃ (keyPtr owner) = readPubkey s (keyPtr owner) := by
      apply readPubkey_eq_of_memEqRange hKeyFit
      intro x hxIn
      have ⟨hxLo, hxHi⟩ : (keyPtr owner).toNat ≤ x.toNat ∧ x.toNat < (keyPtr owner).toNat + 32 := hxIn
      have hNotIn : x.toNat < (dataPtr ctx).toNat ∨ (dataPtr ctx).toNat + 272 ≤ x.toNat := by
        unfold spansDisjoint at hKeyDisj
        have hP : PropOff.size.toNat = 272 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        omega
      have hSt : (dataPtr ctx + PropOff.status).toNat = (dataPtr ctx).toNat + 4 :=
        u64_add_toNat_noWrap (by
          have : PropOff.status.toNat = 4 := rfl
          omega)
      have hM : (dataPtr ctx + PropOff.magic).toNat = (dataPtr ctx).toNat := by simp [PropOff.magic]
      have h32 : s₃.mem x = s₂.mem x := by
        rw [hs₃]
        exact writeU32_mem_outside (by omega) (fun k hk => by omega)
      have h21 : s₂.mem x = s₁.mem x := by
        rw [hs₂]
        exact writeU32_mem_outside (by omega) (fun k hk => by omega)
      have h10 : s₁.mem x = s.mem x :=
        hF₁.mem x (fun hBad => by
          rcases hBad with hSt' | hW
          · omega
          · have hSz8 : (PropOff.size >>> 3).toNat * 8 = 272 := by decide
            rw [hSz8] at hW
            have hW' := WSpan.of_shift hW
            unfold WSpan at hW'
            have := x.toNat_lt
            have h0 : (0 : UInt64).toNat = 0 := rfl
            omega)
      exact h32.trans (h21.trans h10)
    rw [hEq, hEq2, hS4, readPubkey_writePubkey_same _ _ _ (by omega), hS3]
  · have hEq :
        post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) =
          s₉.readU64 (dataPtr ctx + PropOff.halfSpreadBps) := by
      svm_frame_close
    rw [hEq]
    svm_frame_close
  · have hEq : post.readU64 (dataPtr ctx + PropOff.impactBps) = s₉.readU64 (dataPtr ctx + PropOff.impactBps) := by
      svm_frame_close
    rw [hEq]
    svm_frame_close
  · have hEq : post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s₉.readU64 (dataPtr ctx + PropOff.maxFillQty) := by
      svm_frame_close
    have hMf : (dataPtr ctx + PropOff.maxFillQty).toNat = (dataPtr ctx).toNat + 192 :=
      u64_add_toNat_noWrap (by
        have : PropOff.maxFillQty.toNat = 192 := rfl
        omega)
    have hPa : (dataPtr ctx + PropOff.paused).toNat = (dataPtr ctx).toNat + 200 :=
      u64_add_toNat_noWrap (by
        have : PropOff.paused.toNat = 200 := rfl
        omega)
    have hAc : (dataPtr ctx + PropOff.allowedCount).toNat = (dataPtr ctx).toNat + 201 :=
      u64_add_toNat_noWrap (by
        have : PropOff.allowedCount.toNat = 201 := rfl
        omega)
    rw [hEq, hs₉, readU64_writeU8_outside (by omega) (by omega),
        hs₈, readU64_writeU8_outside (by omega) (by omega), hs₇]
    exact SvmState.readU64_writeU64_same ..
  · have hEq : post.readU8 (dataPtr ctx + PropOff.paused) = s₉.readU8 (dataPtr ctx + PropOff.paused) := by
      svm_frame_close
    have hNeP : dataPtr ctx + PropOff.paused ≠ dataPtr ctx + PropOff.allowedCount := by
      intro h
      have h1 := congrArg UInt64.toNat h
      have hp : PropOff.paused.toNat = 200 := rfl
      have ha : PropOff.allowedCount.toNat = 201 := rfl
      rw [u64_add_toNat_noWrap (by
        rw [hp]
        omega), u64_add_toNat_noWrap (by
        rw [ha]
        omega), hp, ha] at h1
      omega
    rw [hEq, hs₉, readU8_writeU8_other hNeP, hs₈]
    exact readU8_writeU8_same ..
  · have hEq : post.readU8 (dataPtr ctx + PropOff.allowedCount) = s₉.readU8 (dataPtr ctx + PropOff.allowedCount) := by
      svm_frame_close
    rw [hEq, hs₉]
    exact readU8_writeU8_same ..
  · have hS9Out : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → ¬ inSpanNat (dataPtr ctx) 272 x →
        s₉.mem x = s.mem x := by
      intro x hxSp hxOut
      have hSz8 : (PropOff.size >>> 3).toNat * 8 = 272 := by decide
      apply hframe.mem x
      rintro (hSt' | hIn)
      · omega
      · have hStep : ∀ (off : UInt64) (sz : Nat), off.toNat + sz ≤ 272 →
            ¬ WSpan (dataPtr ctx + off) sz x := by
          intro off sz hle hW
          have hW' := WSpan.mono (WSpan.of_shift hW) hle
          unfold WSpan at hW'
          have := x.toNat_lt
          exact hxOut ⟨by omega, by omega⟩
        rcases hIn with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
        · exact hStep 0 272 (by decide) (by rwa [hSz8] at h)
        · exact hStep PropOff.magic 4 (by decide) h
        · exact hStep PropOff.status 4 (by decide) h
        · exact hStep PropOff.owner 32 (by decide) h
        · exact hStep PropOff.halfSpreadBps 8 (by decide) h
        · exact hStep PropOff.impactBps 8 (by decide) h
        · exact hStep PropOff.maxFillQty 8 (by decide) h
        · exact hStep PropOff.paused 1 (by decide) h
        · exact hStep PropOff.allowedCount 1 (by decide) h
    intro j hj
    have hjn : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) hCnt
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMul : (j * 8).toNat = j.toNat * 8 := MathAuto.toNat_mul_eq (by
      rw [h8]
      omega)
    have hJ8 : 28 + j.toNat * 8 + 8 ≤ ix.len.toNat := by
      have h1 := Nat.mul_le_mul_right 8 (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp hj))
      rw [Nat.succ_mul] at h1
      omega
    have hSrcEq : s₉.readU64 (ix.ptr + 28 + j * 8) = s.readU64 (ix.ptr + 28 + j * 8) := by
      apply readU64_eq_of_mem_eq
      intro k hk
      have hBase : (ix.ptr + 28 + j * 8).toNat = ix.ptr.toNat + 28 + j.toNat * 8 := by
        rw [u64_add_toNat_noWrap (by
          rw [hSrc, hMul]
          omega), hSrc, hMul]
      have hX : (ix.ptr + 28 + j * 8 + UInt64.ofNat k).toNat = ix.ptr.toNat + 28 + j.toNat * 8 + k := by
        rw [u64_add_ofNat_toNat_noWrap (by
          rw [hBase]
          omega), hBase]
      exact hS9Out _ (by omega) (fun ⟨h1, h2⟩ => by omega)
    simpa [hSrcEq] using hLV j UInt64.zero_le hj
  · intro x hx
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    have hOut : ¬ inSpanNat (dataPtr ctx) 272 x := fun h => hx (Or.inr h)
    have hSz8 : (PropOff.size >>> 3).toNat * 8 = 272 := by decide
    have hStep : ∀ (off : UInt64) (sz : Nat), off.toNat + sz ≤ 272 →
        ¬ WSpan (dataPtr ctx + off) sz x := by
      intro off sz hle hW
      have hW' := WSpan.mono (WSpan.of_shift hW) hle
      unfold WSpan at hW'
      have := x.toNat_lt
      exact hOut ⟨by omega, by omega⟩
    have h9 : s₉.mem x = s.mem x := hframe.mem x (fun hBad => by
      rcases hBad with hSt' | hIn
      · omega
      · rcases hIn with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
        · exact hStep 0 272 (by decide) (by rwa [hSz8] at h)
        · exact hStep PropOff.magic 4 (by decide) h
        · exact hStep PropOff.status 4 (by decide) h
        · exact hStep PropOff.owner 32 (by decide) h
        · exact hStep PropOff.halfSpreadBps 8 (by decide) h
        · exact hStep PropOff.impactBps 8 (by decide) h
        · exact hStep PropOff.maxFillQty 8 (by decide) h
        · exact hStep PropOff.paused 1 (by decide) h
        · exact hStep PropOff.allowedCount 1 (by decide) h)
    exact (hLF x (by
      unfold inSpanNat at hOut
      omega)).trans h9

theorem updatePropAmm_svm
    {input : Ptr} {s post : SvmState} {ctx owner : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseStrict2 input PErr.aliasedAccounts s = .ok (ctx, owner, ix, progId) s)
    (hOk : handleUpdatePropAmm input s = .ok () post)
    (hCtx : ctx.toNat + 360 < 2 ^ 64) :
    s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey s (keyPtr owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    28 ≤ ix.len.toNat ∧
    s.readU64 (ix.ptr + 4) ≤ BPS_DEN ∧
    0 < s.readU64 (ix.ptr + 20) ∧
    post.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    post.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (ix.ptr + 1) ∧
    post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (ix.ptr + 4) ∧
    post.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (ix.ptr + 12) ∧
    post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (ix.ptr + 20) ∧
    post.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (dataPtr ctx + PropOff.allowedCount) ∧
    (∀ i : UInt64, i.toNat < 8 →
      post.readU64 (dataPtr ctx + PropOff.allowedMarkets + i * 8) =
        s.readU64 (dataPtr ctx + PropOff.allowedMarkets + i * 8)) ∧
    memEqOutside post.mem s.mem (inSpanNat (dataPtr ctx) 272) := by
  unfold handleUpdatePropAmm at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  have hD88 : (dataPtr ctx).toNat = ctx.toNat + 88 := u64_add_toNat_noWrap (show ctx.toNat + 88 < _ by omega)
  refine ⟨hreq_1, hreq_2, hreq_3, hreq_4, hreq_5, hreq_6, UInt64.le_iff_toNat_le.mp hreq,
    hreq_7.1, hreq_7.2, (by svm_frame_close : _ = _).trans hreq_5, by svm_frame_close,
    by svm_frame_close, by svm_frame_close, by svm_frame_close,
    hs₄ ▸ SvmState.readU64_writeU64_same .., by svm_frame_close, ?_, fun x hx => by svm_frame_close⟩
  intro i hi
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hMul : (i * 8).toNat = i.toNat * 8 := MathAuto.toNat_mul_eq (by
    rw [h8]
    omega)
  svm_frame_close

theorem quotePropAmm_svm
    {input : Ptr} {s post : SvmState} {n : UInt64} {ctx : Ptr} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hParse : Input.parseIxOnly input s = .ok (n, ctx, ix, progId) s)
    (hOk : handlePropAmmQuote input s = .ok () post)
    (hCtx : ctx.toNat + 360 < 2 ^ 64)
    (hAcc : ACC_MEM_LO.toNat ≤ ctx.toNat)
    (hIxA : ACC_MEM_LO.toNat ≤ ix.ptr.toNat)
    (hIxW : ix.ptr.toNat + ix.len.toNat ≤ 2 ^ 64)
    (hIxDisj : (dataPtr ctx).toNat + 272 ≤ ix.ptr.toNat)
    (hLo : 128 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.mem ctx = ABI.nonDupMarker ∧
    s.readU8 (ctx + ABI.accIsWritableOffset) ≠ 0 ∧
    readPubkey s (ownerPtr ctx) = readPubkey s progId ∧
    s.readU64 (ctx + ABI.accDataLenOffset) = PropOff.size ∧
    s.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    s.readU8 (dataPtr ctx + PropOff.paused) = 0 ∧
    1 ≤ n.toNat ∧ 80 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ∧ (s.readU8 (ix.ptr + 1)).toUInt64.toNat ≤ 8 ∧
    32 + (s.readU8 (ix.ptr + 1)).toUInt64.toNat * 48 ≤ ix.len.toNat ∧
    1 ≤ (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ∧
    (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64.toNat ≤ 8 ∧
    post.readU32 (dataPtr ctx + PropOff.magic) = MAGIC_MRET ∧
    post.readU32 (dataPtr ctx + PropOff.status) = 0 ∧
    post.readU64 (dataPtr ctx + PropOff.seq) = s.readU64 (ix.ptr + 24) ∧
    (∀ j : UInt64, j < (s.readU8 (ix.ptr + 1)).toUInt64 →
      let o := ix.ptr + 32 + j * 48
      let mode := s.readU8 o
      let side := s.readU8 (o + 1)
      let rFlags := s.readU8 (o + 2)
      let mid := s.readU64 (o + 8)
      let maxQty := s.readU64 (o + 16)
      let markP := s.readU64 (o + 32)
      let maxMove := s.readU64 (o + 40)
      let maxFill := s.readU64 (dataPtr ctx + PropOff.maxFillQty)
      let execP := post.readU64 (dataPtr ctx + (PropOff.quotesBase + j * 16))
      let fillQ := post.readU64 (dataPtr ctx + ((PropOff.quotesBase + j * 16) + 8))
      (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ (rFlags &&& 1) = 0 ∧
      0 < maxQty ∧ 0 < markP ∧ markP ≤ MAX_PRICE ∧ 0 < execP ∧
      (∃ a : UInt64, a < (s.readU8 (dataPtr ctx + PropOff.allowedCount)).toUInt64 ∧
        s.readU64 (dataPtr ctx + (PropOff.allowedMarkets + a * 8)) = mid) ∧
      fillQ = cappedFill maxQty maxFill ∧ fillQ ≤ maxQty ∧ fillQ ≤ maxFill ∧
      (if offerIsBuying mode side then
         markP.toNat ≤ execP.toNat ∧
         execP.toNat - markP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat
       else
         execP.toNat ≤ markP.toNat ∧
         markP.toNat - execP.toNat ≤ markP.toNat * maxMove.toNat / BPS_DEN.toNat)) ∧
    readPubkey post (dataPtr ctx + PropOff.owner) = readPubkey s (dataPtr ctx + PropOff.owner) ∧
    post.readU64 (dataPtr ctx + PropOff.halfSpreadBps) = s.readU64 (dataPtr ctx + PropOff.halfSpreadBps) ∧
    post.readU64 (dataPtr ctx + PropOff.impactBps) = s.readU64 (dataPtr ctx + PropOff.impactBps) ∧
    post.readU64 (dataPtr ctx + PropOff.maxFillQty) = s.readU64 (dataPtr ctx + PropOff.maxFillQty) ∧
    post.readU8 (dataPtr ctx + PropOff.paused) = s.readU8 (dataPtr ctx + PropOff.paused) ∧
    post.readU8 (dataPtr ctx + PropOff.allowedCount) = s.readU8 (dataPtr ctx + PropOff.allowedCount) ∧
    (∀ i : UInt64, i.toNat < 8 →
      post.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8)) =
        s.readU64 (dataPtr ctx + (PropOff.allowedMarkets + i * 8))) ∧
    MemStackOr s post (inSpanNat (dataPtr ctx) 272) := by
  unfold handlePropAmmQuote at hOk
  svm_symexec hOk
  cases hParse.symm.trans hparse
  let d := dataPtr ctx
  let k := (s.readU8 (ix.ptr + 1)).toUInt64
  have hKn : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_6.1.2
  have hCn : (s.readU8 (d + PropOff.allowedCount)).toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_7.2
  have hFits : 32 + k.toNat * 48 ≤ ix.len.toNat := by
    have h : (32 + k * 48).toNat ≤ ix.len.toNat := UInt64.le_iff_toNat_le.mp hreq_6.2
    have h48 : (48 : UInt64).toNat = 48 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hMul : (k * 48).toNat = k.toNat * 48 := MathAuto.toNat_mul_eq (by
      rw [h48]
      omega)
    rw [u64_add_toNat_noWrap (by
      rw [h32, hMul]
      omega), h32, hMul] at h
    exact h
  have hD88 : d.toNat = ctx.toNat + 88 := u64_add_toNat_noWrap (show ctx.toNat + 88 < _ by omega)
  have hStack : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨buy, sell, q, hRun, hTail⟩ : ∃ buy sell q,
      quoteBatchOffersLoop d ix.ptr buy sell _ _ 0 k s = .ok () q ∧ (_ : SolanaM Unit) q = .ok () post := by
    svm_symexec +split hOk
    all_goals
      obtain ⟨_, q, hRun, hTail⟩ := step_bind hOk
      exact ⟨_, _, q, hRun, hTail⟩
  have ⟨hLoopFrame, hLegs⟩ := quoteBatchOffersLoop_spec (d := d) (by omega) (by omega) hKn hCn
    (by simpa using (show 16 * k.toNat ≤ _ by omega)) hHi
    (fun j hj => by
      have hjn := UInt64.lt_iff_toNat_lt.mp hj
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h48 : (48 : UInt64).toNat = 48 := rfl
      have hIx32 : (ix.ptr + 32).toNat = ix.ptr.toNat + 32 :=
        u64_add_toNat_noWrap (by
          rw [h32]
          omega)
      have hMul48 : (j * 48).toNat = j.toNat * 48 := MathAuto.toNat_mul_eq (by
        rw [h48]
        omega)
      have hO : 32 + j.toNat * 48 + 48 ≤ ix.len.toNat := by
        have h1 := Nat.mul_le_mul_right 48 (Nat.succ_le_of_lt hjn)
        rw [Nat.succ_mul] at h1
        omega
      have hIxD' : d.toNat + 272 ≤ ix.ptr.toNat := hIxDisj
      rw [u64_add_toNat_noWrap (by
        rw [hIx32, hMul48]
        omega), hIx32, hMul48]
      omega)
    (fun _ _ => rfl) hRun
  svm_symexec hTail
  refine ⟨((AccountView.requireNonDup_ok_iff ..).mp (by assumption)).1, hreq_1, hreq_2, hreq_3,
    hreq_4, hreq_5, UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2,
    UInt64.le_iff_toNat_le.mp hreq_6.1.1, hKn, hFits,
    UInt64.le_iff_toNat_le.mp hreq_7.1, hCn,
    by svm_frame_close, by svm_frame_close, ‹post = _› ▸ SvmState.readU64_writeU64_same ..,
    ?_, by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close, ?_, ?_⟩
  · intro j hj
    have hLeg := hLegs j UInt64.zero_le hj
    have hjn : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) hKn
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hMul : (j * 16).toNat = j.toNat * 16 := MathAuto.toNat_mul_eq (by
      rw [h16]
      omega)
    have hE1 : post.readU64 (d + (PropOff.quotesBase + j * 16)) =
        q.readU64 (d + (PropOff.quotesBase + j * 16)) := by svm_frame_close
    have hE2 : post.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) =
        q.readU64 (d + ((PropOff.quotesBase + j * 16) + 8)) := by svm_frame_close
    dsimp only at hLeg ⊢
    rw [hE1, hE2]
    exact hLeg
  · intro i hi
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMul : (i * 8).toNat = i.toNat * 8 := MathAuto.toNat_mul_eq (by
      rw [h8]
      omega)
    svm_frame_close
  · intro x hx
    have hOut : ¬ inSpanNat d 272 x := fun h => hx (Or.inr h)
    have hNotSt : ¬ x.toNat < STACK_MEM_HI.toNat := fun h => hx (Or.inl h)
    svm_frame_close

end Percolator.Matchers.Proofs
