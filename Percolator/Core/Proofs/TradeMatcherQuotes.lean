import Percolator.Core.Proofs.TradeAndLiqHelpers
import Percolator.Verify.PromiseCoreWaveHandlersTradeMatcher

/-!
# Percolator.Core.Proofs.TradeMatcherQuotes

Matcher return-quote validation and mode-0 post-trade initial-margin extraction
over `settleMatcherOffersLoop` for Op 23 (`IxOp.tradeWithMatcher`).
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.MathSpecs (StackStep)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot tradeCore_foot tradeNettedCore_foot TradeW SolventW
   cell_toNat wspan_range requirePortfolioIm_foot
   findOrAllocLegSlot_foot settleAndRefreshLeg_foot applyExecSpread_foot postAdlRawAddU64_foot
   deriveAdlU64_foot legCloseCap_foot computeMarginReq_foot creditTradeFee_foot updatePremiumEwma_foot
   creditLegRaw_foot debitLegRaw_foot sideCapAndRedU64_foot bilateralReduceCore_foot freeLegIfEmpty_foot)

theorem u64_offer_off (j : Nat) (hj : j < 8) :
    (2 + UInt64.ofNat j * 18 : UInt64) = UInt64.ofNat (2 + 18 * j) := UInt64.toNat_inj.mp (by
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show (2 : UInt64).toNat = 2 from rfl, show (18 : UInt64).toNat = 18 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega)

private theorem u64_offer_add (j c : Nat) (hj : j < 8) (hc : c ≤ 16) :
    (2 + UInt64.ofNat j * 18 + UInt64.ofNat c : UInt64) = UInt64.ofNat (2 + 18 * j + c) := UInt64.toNat_inj.mp (by
  rw [u64_offer_off j hj, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 2 + 18 * j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 + 18 * j + c < 2 ^ 64 by omega)])

private theorem u64_mc_off (i : UInt64) (hi : i.toNat < 8) :
    (16 + i * 16 : UInt64) = UInt64.ofNat (16 + 16 * i.toNat) := UInt64.toNat_inj.mp (by
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat',
    show (16 : UInt64).toNat = 16 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega)

private theorem u64_mc_off8 (i : UInt64) (hi : i.toNat < 8) :
    (16 + i * 16 + 8 : UInt64) = UInt64.ofNat (24 + 16 * i.toNat) := UInt64.toNat_inj.mp (by
  rw [u64_mc_off i hi, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show (8 : UInt64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega)

private theorem pflIm_across_im {p : Ptr} {sMid post : SvmState}
    (hVp : SpanValid p PortfolioHeader.size) (hSp : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hF : SymFrame (fun _ => False) sMid post) (hIm : pflImOk (PortfolioHeader.read sMid p)) :
    pflImOk (PortfolioHeader.read post p) := by
  have hEq : PortfolioHeader.read post p = PortfolioHeader.read sMid p := by
    apply PortfolioHeader.read_eq_of_mem_agree hVp
    intro x hx
    have hLo : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hVp.1 hx.1
    exact (hF.mem x (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) id)).symm
  exact hEq ▸ hIm

theorem tradeCore_open_im {d m p q a : UInt64} {s post : SvmState}
    (hr : 2048 ≤ s.stackSp.toNat) (hSp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hVp : SpanValid p PortfolioHeader.size) (hMode : s.readU8 (a + TradeArgs.modeOff) = 0)
    (h : tradeCore d m p q a s = .ok () post) :
    pflImOk (PortfolioHeader.read post p) ∧ pflImOk (PortfolioHeader.read post q) := by
  unfold tradeCore at h
  svm_symexec +split h using [getClockSlot_foot, checkOracleFresh, findOrAllocLegSlot_foot,
    @settleAndRefreshLeg_foot, @applyExecSpread_foot, postAdlRawAddU64_foot, deriveAdlU64_foot, legCloseCap_foot,
    computeMarginReq_foot, creditTradeFee_foot, updatePremiumEwma_foot, creditLegRaw_foot, debitLegRaw_foot,
    requirePortfolioIm_foot, sideCapAndRedU64_foot, bilateralReduceCore_foot, freeLegIfEmpty_foot]
  all_goals first
    | cases h
    | (exfalso
       first
         | exact hc hMode
         | exact hc_1 hMode
         | exact hc_2 hMode
         | exact hc_3 hMode
         | omega)
    | (refine ⟨pflIm_across_im hVp (by svm_frame_arith)
        (requirePortfolioIm_foot (by svm_frame_arith) hrequirePortfolioIm_1).1
        (requirePortfolioIm_header hrequirePortfolioIm).2,
        (requirePortfolioIm_header hrequirePortfolioIm_1).2⟩)

theorem twm_ix_readU64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    (hB : AgaveTxBounds c ms sg ix) {off : Nat} (hFit : off + 8 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid hB
  have hA := CpiCallerFrame.afterAccsPtr_toNat hv
  have hNw := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hTop : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hIx8 := u64_add_toNat_noWrap (a := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)) (b := 8) (by omega)
  have hIxLt : ix.size < 2 ^ 64 := by
    have := hB.2.2
    omega
  have hIxN : (UInt64.ofNat ix.size).toNat = ix.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
  have hOffLt : off < 2 ^ 64 := by omega
  have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hOffLt]
  have hIxValid : SpanValid (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (UInt64.ofNat ix.size) := by
    refine ⟨by omega, ?_⟩
    rw [hIxN] at hNw ⊢
    omega
  have hRb := rb_u64_of_mem (ba := ix) (s := serializeTx c ms sg ix pid)
    (p := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) (sz := UInt64.ofNat ix.size) (off := UInt64.ofNat off)
    (fun n hn => by
      have hn' : n < ix.size := by rwa [hIxN] at hn
      exact (serializeTx_ix_byte c ms sg ix pid hB.2.2 hn').symm) hIxValid
    (by
      rw [hOffN, hIxN]
      exact hFit)
  rw [hOffN] at hRb
  exact hRb.symm

private theorem not_rec_of_lt {p x : Ptr} {n : Nat} (hNw : p.toNat + n ≤ 2 ^ 64) (hLt : x.toNat < p.toNat) :
    ¬ TxCpiFrameAuto.Rec p n x := by
  intro hr
  unfold TxCpiFrameAuto.Rec WSpan at hr
  have hMod : (x.toNat + (2 ^ 64 - p.toNat)) % 2 ^ 64 = x.toNat + (2 ^ 64 - p.toNat) :=
    Nat.mod_eq_of_lt (by omega)
  omega

private theorem not_tradeW_below_hi {d m p q x : Ptr}
    (hVd : SpanValid d Dex.size) (hVm : SpanValid m Market.size)
    (hVp : SpanValid p PflOff.size) (hVq : SpanValid q PflOff.size)
    (hx : x.toNat < STACK_MEM_HI.toNat) :
    ¬ TradeW SolventW d m p q x := by
  intro hw
  unfold TradeW at hw
  have hDsz : Dex.size.toNat = 136 := rfl
  have hMsz : Market.size.toNat = 464 := rfl
  have hPsz : PflOff.size.toNat = 976 := rfl
  rcases hw with hd | hm | hp | hq
  · exact not_rec_of_lt (by
        have := hVd.2
        omega) (by
        have := hVd.1
        omega) hd
  · unfold SolventW at hm
    have hSub : (x - m).toNat = 2 ^ 64 - m.toNat + x.toNat := by
      have := hVm.1
      have := m.toNat_lt
      have := x.toNat_lt
      rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    have := hVm.2
    omega
  · exact not_rec_of_lt (by
        have := hVp.2
        omega) (by
        have := hVp.1
        omega) hp
  · exact not_rec_of_lt (by
        have := hVq.2
        omega) (by
        have := hVq.1
        omega) hq

private theorem mem_writeU64_byte0 (s : SvmState) (a : Ptr) (v : UInt8) :
    (s.writeU64 a v.toUInt64).mem a = v := by
  have hNe (c : UInt64) (h1 : 1 ≤ c.toNat) (h7 : c.toNat ≤ 7) : (a == a + c) = false := by
    apply beq_false_of_ne
    intro hEq
    have hNat := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_add] at hNat
    have := a.toNat_lt
    omega
  have h1 : (a == a + 1) = false := hNe 1 (by decide) (by decide)
  have h2 : (a == a + 2) = false := hNe 2 (by decide) (by decide)
  have h3 : (a == a + 2 + 1) = false := by
    rw [UInt64.add_assoc]
    exact hNe 3 (by decide) (by decide)
  have h4 : (a == a + 4) = false := hNe 4 (by decide) (by decide)
  have h5 : (a == a + 4 + 1) = false := by
    rw [UInt64.add_assoc]
    exact hNe 5 (by decide) (by decide)
  have h6 : (a == a + 4 + 2) = false := by
    rw [UInt64.add_assoc]
    exact hNe 6 (by decide) (by decide)
  have h7 : (a == a + 4 + 2 + 1) = false := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact hNe 7 (by decide) (by decide)
  simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    h1, h2, h3, h4, h5, h6, h7, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  apply UInt8.toNat_inj.mp
  have hv := v.toNat_lt
  simp only [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32, UInt8.toNat_toUInt64]
  omega

theorem settle_quotes_and_im {d tk lp mc ixPtr mktArr argsBuf ctxBuf k : UInt64}
    {s0 : SvmState} {ix : ByteArray}
    (hValAcc : SpanValid d Dex.size ∧ SpanValid tk PflOff.size ∧ SpanValid lp PflOff.size ∧
      ∀ j : UInt64, j < k → SpanValid (AccountView.dataPtr (s0.readU64 (mktArr + j * 8))) Market.size)
    (hMcNoW : ∀ m : Ptr, (∃ j : UInt64, j < k ∧ m = AccountView.dataPtr (s0.readU64 (mktArr + j * 8))) →
      ∀ x, inSpan mc (UInt64.ofNat (16 + 16 * k.toNat)) x →
        ¬ TradeW SolventW d m tk lp x ∧ ¬ TradeW SolventW d m lp tk x)
    (hIxNoW : ∀ m : Ptr, (∃ j : UInt64, j < k ∧ m = AccountView.dataPtr (s0.readU64 (mktArr + j * 8))) →
      ∀ x, inSpan ixPtr (UInt64.ofNat ix.size) x →
        ¬ TradeW SolventW d m tk lp x ∧ ¬ TradeW SolventW d m lp tk x)
    (hVtk : SpanValid tk PortfolioHeader.size) (hVlp : SpanValid lp PortfolioHeader.size)
    (hVmc : SpanValid mc (UInt64.ofNat (16 + 16 * k.toNat)))
    (hVix : SpanValid ixPtr (UInt64.ofNat ix.size)) (hIxLt : ix.size < 2 ^ 64)
    (hIxRead : ∀ n, n < ix.size → s0.mem (ixPtr + UInt64.ofNat n) = byteArrayRead ix n)
    (hIxU64 : ∀ off, off + 8 ≤ ix.size → s0.readU64 (ixPtr + UInt64.ofNat off) = byteArrayReadU64 ix off)
    (hIxK : 2 + 18 * k.toNat ≤ ix.size) (hk : k ≤ MAX_LEGS) (hk1 : 1 ≤ k.toNat)
    (hGeo : argsBuf.toNat + 40 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ mktArr.toNat ∧
      mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (i : UInt64) (s post : SvmState)
    (hSp : 5000 + (8 - i.toNat) * 6400 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ argsBuf.toNat)
    (hC0 : s.readU64 (ctxBuf + 0) = ixPtr) (hC8 : s.readU64 (ctxBuf + 8) = mktArr)
    (hC16 : s.readU64 (ctxBuf + 16) = mc) (hC24 : s.readU64 (ctxBuf + 24) = k)
    (hC32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hMktEq : ∀ j : UInt64, j < k → s.readU64 (mktArr + j * 8) = s0.readU64 (mktArr + j * 8))
    (hMcAg : ∀ x, inSpan mc (UInt64.ofNat (16 + 16 * k.toNat)) x → s.mem x = s0.mem x)
    (hIxAg : ∀ x, inSpan ixPtr (UInt64.ofNat ix.size) x → s.mem x = s0.mem x)
    (hLoop : settleMatcherOffersLoop d tk lp ctxBuf i s = .ok () post) :
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix j
      let q : DslTrailAndMatcher.MatcherQuote :=
        ⟨s0.readU64 (mc + UInt64.ofNat (16 + 16 * j)), s0.readU64 (mc + UInt64.ofNat (24 + 16 * j))⟩
      matcherQuoteValid maxQty limitPrice (takerIsBuyingOf mode takerIsLong) q) ∧
    (i.toNat < k.toNat → (matcherOfferAt ix (k.toNat - 1)).1 = 0 →
      pflImOk (PortfolioHeader.read post tk) ∧ pflImOk (PortfolioHeader.read post lp)) ∧
    (∀ x, inSpan mc (UInt64.ofNat (16 + 16 * k.toNat)) x → post.mem x = s0.mem x) := by
  have k8 : k.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hk
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [settleMatcherOffersLoop] at hLoop
  svm_symexec +split hLoop
  · have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have ik : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hC24 ▸ hc_1)
    have eSucc := Percolator.Core.Kernels.Specs.succ_toNat i8
    rw [hC0, hC8, hC16, hC32] at hLoop
    have hVixN : ixPtr.toNat + ix.size ≤ 2 ^ 64 := by
      have := hVix.2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt] at this
      exact Nat.le_of_lt this
    have hVmcN : mc.toNat + (16 + 16 * k.toNat) ≤ 2 ^ 64 := by
      have := hVmc.2
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      exact Nat.le_of_lt this
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hIxByte (off : Nat) (hLt : off < ix.size) : s.readU8 (ixPtr + UInt64.ofNat off) = byteArrayRead ix off := by
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hW := u64_add_toNat_noWrap (a := ixPtr) (b := UInt64.ofNat off) (by omega)
      have hIn : inSpan ixPtr (UInt64.ofNat ix.size) (ixPtr + UInt64.ofNat off) := by
        refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
        rw [hW, hOffN, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
        omega
      exact (hIxAg _ hIn).trans (hIxRead off hLt)
    have hIxWord (off : Nat) (hFit : off + 8 ≤ ix.size) :
        s.readU64 (ixPtr + UInt64.ofNat off) = byteArrayReadU64 ix off := by
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hW := u64_add_toNat_noWrap (a := ixPtr) (b := UInt64.ofNat off) (by omega)
      have hEq := readU64_eq_of_memEqRange (a := ixPtr + UInt64.ofNat off) (s1 := s) (s2 := s0) (by omega)
        fun x hx => hIxAg x (by
          have h1 := hx.1
          have h2 := hx.2
          refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
          omega)
      exact hEq.trans (hIxU64 off hFit)
    have hOffEq : (2 + i * 18 : UInt64) = UInt64.ofNat (2 + 18 * i.toNat) :=
      (show (2 + i * 18 : UInt64) = 2 + UInt64.ofNat i.toNat * 18 from
        congrArg (fun x => 2 + x * 18) (UInt64.ofNat_toNat (x := i)).symm).trans
        (u64_offer_off i.toNat i8)
    have hOff1Eq : (2 + i * 18 + 1 : UInt64) = UInt64.ofNat (2 + 18 * i.toNat + 1) :=
      (show (2 + i * 18 + 1 : UInt64) = 2 + UInt64.ofNat i.toNat * 18 + UInt64.ofNat 1 from
        congrArg (fun x => 2 + x * 18 + 1) (UInt64.ofNat_toNat (x := i)).symm).trans
        (u64_offer_add i.toNat 1 i8 (by decide))
    have hOff2Eq : (2 + i * 18 + 2 : UInt64) = UInt64.ofNat (2 + 18 * i.toNat + 2) :=
      (show (2 + i * 18 + 2 : UInt64) = 2 + UInt64.ofNat i.toNat * 18 + UInt64.ofNat 2 from
        congrArg (fun x => 2 + x * 18 + 2) (UInt64.ofNat_toNat (x := i)).symm).trans
        (u64_offer_add i.toNat 2 i8 (by decide))
    have hOff10Eq : (2 + i * 18 + 10 : UInt64) = UInt64.ofNat (2 + 18 * i.toNat + 10) :=
      (show (2 + i * 18 + 10 : UInt64) = 2 + UInt64.ofNat i.toNat * 18 + UInt64.ofNat 10 from
        congrArg (fun x => 2 + x * 18 + 10) (UInt64.ofNat_toNat (x := i)).symm).trans
        (u64_offer_add i.toNat 10 i8 (by decide))
    have hModeEq : s.readU8 (ixPtr + (2 + i * 18)) = (matcherOfferAt ix i.toNat).1 := by
      rw [hOffEq]
      exact hIxByte (2 + 18 * i.toNat) (by omega)
    have hLongEq : s.readU8 (ixPtr + (2 + i * 18 + 1)) = (matcherOfferAt ix i.toNat).2.1 := by
      rw [hOff1Eq]
      exact hIxByte (2 + 18 * i.toNat + 1) (by omega)
    have hQtyEq : s.readU64 (ixPtr + (2 + i * 18 + 2)) = (matcherOfferAt ix i.toNat).2.2.1 := by
      rw [hOff2Eq]
      exact hIxWord (2 + 18 * i.toNat + 2) (by omega)
    have hLimEq : s.readU64 (ixPtr + (2 + i * 18 + 10)) = (matcherOfferAt ix i.toNat).2.2.2 := by
      rw [hOff10Eq]
      exact hIxWord (2 + 18 * i.toNat + 10) (by omega)
    have hMcWord (off : Nat) (hFit : off + 8 ≤ 16 + 16 * k.toNat) :
        s.readU64 (mc + UInt64.ofNat off) = s0.readU64 (mc + UInt64.ofNat off) := by
      have hOffN : (UInt64.ofNat off).toNat = off := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hW := u64_add_toNat_noWrap (a := mc) (b := UInt64.ofNat off) (by omega)
      exact readU64_eq_of_memEqRange (a := mc + UInt64.ofNat off) (s1 := s) (s2 := s0) (by omega)
        fun x hx => hMcAg x (by
          have h1 := hx.1
          have h2 := hx.2
          refine ⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          omega)
    obtain ⟨⟨execPrice, fillQty⟩, sLeg, hValLeg, hLoop⟩ := (bind_ok_iff ..).mp hLoop
    obtain ⟨hP, hQ, hp0, hpM, hq0, hqM, hBuy, hSell, hLegEq⟩ := matcherLeg_valid hValLeg
    subst sLeg
    dsimp only at hLoop
    svm_symexec hLoop
    have hQuoteI :
        let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix i.toNat
        let q : DslTrailAndMatcher.MatcherQuote :=
          ⟨s0.readU64 (mc + UInt64.ofNat (16 + 16 * i.toNat)), s0.readU64 (mc + UInt64.ofNat (24 + 16 * i.toNat))⟩
        matcherQuoteValid maxQty limitPrice (takerIsBuyingOf mode takerIsLong) q := by
      have hP0 : s.readU64 (mc + 16 + i * 16 + 0) = s0.readU64 (mc + UInt64.ofNat (16 + 16 * i.toNat)) := by
        rw [u64_add_0, UInt64.add_assoc, u64_mc_off i i8]
        exact hMcWord (16 + 16 * i.toNat) (by omega)
      have hQ0 : s.readU64 (mc + 16 + i * 16 + 8) = s0.readU64 (mc + UInt64.ofNat (24 + 16 * i.toNat)) := by
        rw [UInt64.add_assoc, UInt64.add_assoc, ← UInt64.add_assoc (16 : UInt64), u64_mc_off8 i i8]
        exact hMcWord (24 + 16 * i.toNat) (by omega)
      rw [hP0] at hP
      rw [hQ0] at hQ
      simp only [hP, hQ, hModeEq, hLongEq, hQtyEq, hLimEq] at hp0 hpM hq0 hqM hBuy hSell
      dsimp only [matcherQuoteValid]
      refine ⟨UInt64.lt_iff_toNat_lt.mp hp0, UInt64.le_iff_toNat_le.mp hpM,
        UInt64.lt_iff_toNat_lt.mp hq0, UInt64.le_iff_toNat_le.mp hqM, fun hLimNz => ?_⟩
      by_cases hB' : takerIsBuyingOf (matcherOfferAt ix i.toNat).1 (matcherOfferAt ix i.toNat).2.1 ≠ 0
      · rw [ite_eq_left hB']
        exact UInt64.le_iff_toNat_le.mp (hBuy hLimNz hB')
      · rw [ite_eq_right hB']
        exact UInt64.le_iff_toNat_le.mp (hSell hLimNz (Classical.not_not.mp hB'))
    have hMktI : s.readU64 (mktArr + i * 8) = s0.readU64 (mktArr + i * 8) := hMktEq i (hC24 ▸ hc_1)
    have hValM := hValAcc.2.2.2 i (hC24 ▸ hc_1)
    have hArgsF : SymFrame (fun x => argsBuf.toNat ≤ x.toNat ∧ x.toNat < argsBuf.toNat + 32) s s₅ := by
      have hW : SymFrame (fun x => WSpan (argsBuf + 0) 8 x ∨ WSpan (argsBuf + 8) 8 x ∨
          WSpan (argsBuf + 9) 1 x ∨ WSpan (argsBuf + 16) 8 x ∨ WSpan (argsBuf + 24) 8 x) s s₅ := by
        svm_frame_close
      refine hW.weaken fun x hx => ?_
      have h9 : (9 : UInt64).toNat = 9 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have a0 : (argsBuf + 0).toNat = argsBuf.toNat := by rw [u64_add_0]
      have a8 := u64_add_toNat_noWrap (a := argsBuf) (b := 8) (by omega)
      have a9 := u64_add_toNat_noWrap (a := argsBuf) (b := 9) (by omega)
      have a16 := u64_add_toNat_noWrap (a := argsBuf) (b := 16) (by omega)
      have a24 := u64_add_toNat_noWrap (a := argsBuf) (b := 24) (by omega)
      rcases hx with hx | hx | hx | hx | hx
      all_goals
        have hr := wspan_range hx (by omega)
        omega
    have sp2 : s₂.stackSp = s.stackSp := by
      rw [hs₂, hs₁]
      rfl
    have sp3 : s₃.stackSp = s.stackSp := by
      rw [hs₃]
      exact sp2
    have sp4 : s₄.stackSp = s.stackSp := by
      rw [hs₄]
      exact sp3
    have hSp5 : s₅.stackSp = s.stackSp := by
      rw [hs₅]
      exact sp4
    have hSp5N : s₅.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat hSp5
    have sp2N : s₂.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat sp2
    have sp3N : s₃.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat sp3
    have sp4N : s₄.stackSp.toNat = s.stackSp.toNat := congrArg UInt64.toNat sp4
    have hMode5 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = s.readU8 (ixPtr + (2 + i * 18)) := by
      have hW5 := SymFrame.of_eq_writeU64 hs₅
      have hW4 := SymFrame.of_eq_writeU64 hs₄
      have hW3 := SymFrame.of_eq_writeU8 hs₃
      have h9 : (9 : UInt64).toNat = 9 := rfl
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have a8 := u64_add_toNat_noWrap (a := argsBuf) (b := 8) (by omega)
      have a9 := u64_add_toNat_noWrap (a := argsBuf) (b := 9) (by omega)
      have a16 := u64_add_toNat_noWrap (a := argsBuf) (b := 16) (by omega)
      have a24 := u64_add_toNat_noWrap (a := argsBuf) (b := 24) (by omega)
      have e5 : s₅.mem (argsBuf + 8) = s₄.mem (argsBuf + 8) :=
        hW5.mem _ (fun h => h.elim (fun lt => by omega) fun hw => by
          have := wspan_range hw (by omega)
          omega)
      have e4 : s₄.mem (argsBuf + 8) = s₃.mem (argsBuf + 8) :=
        hW4.mem _ (fun h => h.elim (fun lt => by omega) fun hw => by
          have := wspan_range hw (by omega)
          omega)
      have e3 : s₃.mem (argsBuf + 8) = s₂.mem (argsBuf + 8) :=
        hW3.mem _ (fun h => h.elim (fun lt => by omega) fun hw => by
          have := wspan_range hw (by omega)
          omega)
      change s₅.mem (argsBuf + 8) = _
      rw [e5, e4, e3, hs₂]
      exact mem_writeU64_byte0 s₁ (argsBuf + 8) _
    have hAfterStep : ∀ (sAfter : SvmState),
        (SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) tk lp) s₅ sAfter ∨
         SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) lp tk) s₅ sAfter) →
        StackStep s₅ sAfter 6400 →
        settleMatcherOffersLoop d tk lp ctxBuf (i + 1) sAfter = .ok () post →
        sAfter.readU64 (ctxBuf + 24) = k ∧
        (∀ j : Nat, i.toNat + 1 ≤ j → j < k.toNat →
          let (mode, takerIsLong, maxQty, limitPrice) := matcherOfferAt ix j
          let q : DslTrailAndMatcher.MatcherQuote :=
            ⟨s0.readU64 (mc + UInt64.ofNat (16 + 16 * j)), s0.readU64 (mc + UInt64.ofNat (24 + 16 * j))⟩
          matcherQuoteValid maxQty limitPrice (takerIsBuyingOf mode takerIsLong) q) ∧
        (i.toNat + 1 < k.toNat → (matcherOfferAt ix (k.toNat - 1)).1 = 0 →
          pflImOk (PortfolioHeader.read post tk) ∧ pflImOk (PortfolioHeader.read post lp)) ∧
        (∀ x, inSpan mc (UInt64.ofNat (16 + 16 * k.toNat)) x → post.mem x = s0.mem x) := by
      intro sAfter hFC hStC hNext
      have hInMem (x : Ptr) (hx : argsBuf.toNat + 32 ≤ x.toNat) (hxMc : ¬ TradeW SolventW d
          (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) tk lp x ∧
          ¬ TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) lp tk x) :
          sAfter.mem x = s.mem x := by
        have h1 : sAfter.mem x = s₅.mem x := by
          rcases hFC with hf | hf
          · exact hf.mem x (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) hxMc.1)
          · exact hf.mem x (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) hxMc.2)
        have h2 : s₅.mem x = s.mem x :=
          hArgsF.mem x (fun hn => hn.elim (fun hlt => absurd hlt (by omega)) (fun hr => by omega))
        exact h1.trans h2
      have hStkKeep (p : Ptr) (hp1 : ctxBuf.toNat ≤ p.toNat) (hp2 : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
          sAfter.readU64 p = s.readU64 p :=
        readU64_eq_of_memEqRange (a := p) (by omega) fun x hx =>
          hInMem x (by
            have := hx.1
            omega) ⟨not_tradeW_below_hi hValAcc.1 hValM hValAcc.2.1 hValAcc.2.2.1 (by
              have := hx.2
              omega), not_tradeW_below_hi hValAcc.1 hValM hValAcc.2.2.1 hValAcc.2.1 (by
              have := hx.2
              omega)⟩
      have hSpNext : 5000 + (8 - (i + 1).toNat) * 6400 ≤ sAfter.stackSp.toNat ∧
          sAfter.stackSp.toNat ≤ argsBuf.toNat := by
        have hSt1 : s.stackSp.toNat - 6400 ≤ sAfter.stackSp.toNat := hSp5N ▸ hStC.1
        have hSt2 : sAfter.stackSp.toNat ≤ argsBuf.toNat := Nat.le_trans (hSp5N ▸ hStC.2) hSp.2
        have hSub : 5000 + (8 - (i + 1).toNat) * 6400 ≤ (5000 + (8 - i.toNat) * 6400) - 6400 := by
          rw [eSucc]
          have hStep : 8 - i.toNat = (8 - (i.toNat + 1)) + 1 :=
            Nat.eq_add_of_sub_eq (Nat.le_sub_of_add_le (Nat.add_comm i.toNat 1 ▸ i8)) rfl
          rw [hStep, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
          exact Nat.le_refl _
        exact ⟨Nat.le_trans hSub (Nat.le_trans (Nat.sub_le_sub_right hSp.1 6400) hSt1), hSt2⟩
      have ca0 : (ctxBuf + 0).toNat = ctxBuf.toNat := by rw [u64_add_0]
      have h16 : (16 : UInt64).toNat = 16 := rfl
      have h24 : (24 : UInt64).toNat = 24 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have ca8 := u64_add_toNat_noWrap (a := ctxBuf) (b := 8) (by omega)
      have ca16 := u64_add_toNat_noWrap (a := ctxBuf) (b := 16) (by omega)
      have ca24 := u64_add_toNat_noWrap (a := ctxBuf) (b := 24) (by omega)
      have ca32 := u64_add_toNat_noWrap (a := ctxBuf) (b := 32) (by omega)
      have hC0' : sAfter.readU64 (ctxBuf + 0) = ixPtr := (hStkKeep _ (by omega) (by omega)).trans hC0
      have hC8' : sAfter.readU64 (ctxBuf + 8) = mktArr := (hStkKeep _ (by omega) (by omega)).trans hC8
      have hC16' : sAfter.readU64 (ctxBuf + 16) = mc := (hStkKeep _ (by omega) (by omega)).trans hC16
      have hC24' : sAfter.readU64 (ctxBuf + 24) = k := (hStkKeep _ (by omega) (by omega)).trans hC24
      have hC32' : sAfter.readU64 (ctxBuf + 32) = argsBuf := (hStkKeep _ (by omega) (by omega)).trans hC32
      have hMkt' (j : UInt64) (hj : j < k) : sAfter.readU64 (mktArr + j * 8) = s0.readU64 (mktArr + j * 8) := by
        have j8 : j.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hj) k8
        have ja := cell_toNat (arr := mktArr) j8 (by omega)
        exact (hStkKeep _ (by omega) (by omega)).trans (hMktEq j hj)
      have hMc' (x : Ptr) (hx : inSpan mc (UInt64.ofNat (16 + 16 * k.toNat)) x) : sAfter.mem x = s0.mem x :=
        (hInMem x (by
          have := hVmc.1
          have := hx.1
          omega) (hMcNoW _ ⟨i, hC24 ▸ hc_1, rfl⟩ x hx)).trans (hMcAg x hx)
      have hIx' (x : Ptr) (hx : inSpan ixPtr (UInt64.ofNat ix.size) x) : sAfter.mem x = s0.mem x :=
        (hInMem x (by
          have := hVix.1
          have := hx.1
          omega) (hIxNoW _ ⟨i, hC24 ▸ hc_1, rfl⟩ x hx)).trans (hIxAg x hx)
      have ih := settle_quotes_and_im hValAcc hMcNoW hIxNoW hVtk hVlp hVmc hVix hIxLt hIxRead hIxU64 hIxK hk hk1 hGeo
        (i + 1) sAfter post hSpNext hC0' hC8' hC16' hC24' hC32' hMkt' hMc' hIx' hNext
      exact ⟨hC24', by simpa only [eSucc] using ih.1, by simpa only [eSucc] using ih.2.1, ih.2.2⟩
    split at hLoop
    · rename_i hMode4
      obtain ⟨_, sAfter, hNet, hNext⟩ := (bind_ok_iff ..).mp hLoop
      obtain ⟨fNet, stNet⟩ := tradeNettedCore_foot (by omega) hNet
      have hFC : SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) tk lp) s₅ sAfter ∨
          SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) lp tk) s₅ sAfter := by
        rw [hMktI] at fNet
        split at fNet
        · exact .inl fNet
        · exact .inr fNet
      obtain ⟨_, hQNext, hImNext, hMcPost⟩ := hAfterStep sAfter hFC stNet hNext
      refine ⟨fun j hjLo hjHi => ?_, fun _ hLast0 => ?_, hMcPost⟩
      · by_cases hEq : j = i.toNat
        · subst hEq
          exact hQuoteI
        · exact hQNext j (by omega) hjHi
      · by_cases hLast : i.toNat + 1 < k.toNat
        · exact hImNext hLast hLast0
        · exfalso
          have hEqLast : i.toNat = k.toNat - 1 := by omega
          rw [← hEqLast] at hLast0
          have h4 : (matcherOfferAt ix i.toNat).1 = 4 := hModeEq.symm.trans (beq_iff_eq.mp hMode4)
          rw [hLast0] at h4
          exact absurd h4 (by decide)
    · rename_i hNot4
      obtain ⟨_, sAfter, hCore, hNext⟩ := (bind_ok_iff ..).mp hLoop
      obtain ⟨fCore, stCore⟩ := tradeCore_foot (by omega) hCore
      have hFC : SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) tk lp) s₅ sAfter ∨
          SymFrame (TradeW SolventW d (AccountView.dataPtr (s0.readU64 (mktArr + i * 8))) lp tk) s₅ sAfter := by
        rw [hMktI] at fCore
        split at fCore
        · exact .inl fCore
        · exact .inr fCore
      have stCore' : StackStep s₅ sAfter 6400 := ⟨Nat.le_trans (by omega) stCore.1, stCore.2⟩
      obtain ⟨hC24', hQNext, hImNext, hMcPost⟩ := hAfterStep sAfter hFC stCore' hNext
      refine ⟨fun j hjLo hjHi => ?_, fun _ hLast0 => ?_, hMcPost⟩
      · by_cases hEq : j = i.toNat
        · subst hEq
          exact hQuoteI
        · exact hQNext j (by omega) hjHi
      · by_cases hLast : i.toNat + 1 < k.toNat
        · exact hImNext hLast hLast0
        · have hEqLast : i.toNat = k.toNat - 1 := by omega
          have hDone : sAfter = post := by
            rw [settleMatcherOffersLoop] at hNext
            split at hNext
            · simp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64] at hNext
              have hNotLt : ¬ (i + 1 < sAfter.readU64 (ctxBuf + 24)) := fun hlt => by
                rw [hC24'] at hlt
                have := UInt64.lt_iff_toNat_lt.mp hlt
                omega
              rw [ite_eq_right hNotLt] at hNext
              exact (SvmStep.ok.inj hNext).2
            · exact (SvmStep.ok.inj hNext).2
          subst hDone
          have hM0 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = 0 :=
            hMode5.trans (hModeEq.trans (hEqLast ▸ hLast0))
          split at hCore
          · exact tradeCore_open_im (by omega) (by omega) hVtk hM0 hCore
          · exact (tradeCore_open_im (by omega) (by omega) hVlp hM0 hCore).symm
  · have hGe : k.toNat ≤ i.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (hC24 ▸ hc_1))
    refine ⟨fun j hjLo hjHi => by omega, fun hLt => by omega, ?_⟩
    subst_vars
    exact hMcAg
  · have hGe : 8 ≤ i.toNat := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)
    refine ⟨fun j hjLo hjHi => by omega, fun hLt => by omega, ?_⟩
    subst_vars
    exact hMcAg
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by
  all_goals
    have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hc
    have _ := Percolator.Core.Kernels.Specs.succ_toNat i8
    have h8 : MAX_LEGS.toNat = 8 := rfl
    omega

end Percolator.Core.Proofs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.settle_quotes_and_im"
