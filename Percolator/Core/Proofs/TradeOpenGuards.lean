import Percolator.Core.Proofs.TradeAndLiqHelpers
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore

/-!
# Percolator.Core.Proofs.TradeOpenGuards

Compact helper lemmas for Op 10 (`RefreshLeg`) and Op 11 (`Trade`):
- `getClockSlot_slot_res`: `Kernels.getClockSlot` returns `s.slot` and preserves `slot`.
- `applyExecSpread_clamp_ok`: `applyExecSpread` with `clampSpread = true` enforces `imBps - mmBps`.
- `tradeCore_mode_qty_openGuards`: `mode ≤ 4`, `0 < qty`, and full `tradeOpenGuards` on `mode = 0`.
- `tradeNettedCore_qty_pos`: `0 < qty` on `mode = 4`.
- `serializeTx_ix_u64` & `args_block_readback`: instruction-data and stack-staged `TradeArgs` readback.
-/

-- Keep `readU8` opaque to `simp`; the SDK tags `readU8 = mem` as `@[simp]`.
attribute [-simp] LeanSVM.Verify.MemBytes.readU8_mem_byte
namespace Percolator.Core.Proofs.TradeOpenGuards

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs (StackStep StackRoom)
open LeanSVM.Verify.SymExec (SymFrame WSpan)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.PromiseCoreKernelFootprints
  (getClockSlot_foot findOrAllocLegSlot_foot settleAndRefreshLeg_foot applyExecSpread_foot
   postAdlRawAddU64_foot deriveAdlU64_foot legCloseCap_foot computeMarginReq_foot
   creditTradeFee_foot updatePremiumEwma_foot creditLegRaw_foot requirePortfolioIm_foot
   AcctB CoreW TradeW SolventW)

private theorem writeU64_mem_ne (s : SvmState) (p v x : UInt64)
    (h0 : p ≠ x) (h1 : p + 1 ≠ x) (h2 : p + 2 ≠ x) (h3 : p + 3 ≠ x)
    (h4 : p + 4 ≠ x) (h5 : p + 5 ≠ x) (h6 : p + 6 ≠ x) (h7 : p + 7 ≠ x) :
    (s.writeU64 p v).mem x = s.mem x := by
  have h5' : p + 4 + 1 ≠ x := by
    rw [UInt64.add_assoc]
    exact h5
  have h6' : p + 4 + 2 ≠ x := by
    rw [UInt64.add_assoc]
    exact h6
  have h7' : p + 4 + 3 ≠ x := by
    rw [UInt64.add_assoc]
    exact h7
  have h2' : p + 2 + 0 ≠ x := by
    rw [u64_add_0]
    exact h2
  have h3' : p + 2 + 1 ≠ x := by
    rw [UInt64.add_assoc]
    exact h3
  have h6'' : p + 4 + 2 + 0 ≠ x := by
    rw [u64_add_0]
    exact h6'
  have h7'' : p + 4 + 2 + 1 ≠ x := by
    rw [UInt64.add_assoc, UInt64.add_assoc]
    exact h7
  simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
    h0.symm, h1.symm, h2.symm, h3'.symm, h4.symm, h5'.symm, h6'.symm, h7''.symm]

theorem getClockSlot_slot_res {r : UInt64} {s t : SvmState}
    (h : Percolator.Core.Kernels.getClockSlot s = .ok r t) :
    r = s.slot ∧ t.slot = s.slot := by
  unfold Percolator.Core.Kernels.getClockSlot at h
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, loadU64, rawLoadU64_ok_iff] at h
  rcases h with ⟨buf, s1, ⟨_, rfl⟩, rc, s2, hclk, _, s3, ⟨hrc, rfl⟩, rfl, rfl⟩
  unfold sysGetClock at hclk
  split at hclk
  · obtain ⟨hrc1, _⟩ := SvmStep.ok.inj hclk
    rw [← hrc1] at hrc
    exact absurd hrc (by decide)
  · split at hclk
    · cases hclk
    · rename_i hNotBad
      obtain ⟨_, hs2⟩ := SvmStep.ok.inj hclk
      cases hs2
      have hLtAcc : buf.toNat < ACC_MEM_LO.toNat := by
        rcases Nat.lt_or_ge buf.toNat ACC_MEM_LO.toNat with hLt | hGe
        · exact hLt
        · exfalso
          exact hNotBad (by simp [hGe])
      have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
      have hDisj : ∀ (k : Nat) (o : UInt64), k < 8 → 8 ≤ o.toNat → o.toNat < 40 →
          buf + o ≠ buf + UInt64.ofNat k := by
        intro k o hk ho1 ho2 hEq
        have hN := congrArg UInt64.toNat hEq
        have hKn : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
            change k < 2 ^ 64
            omega)]
        rw [UInt64.toNat_add, UInt64.toNat_add, hKn,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hN
        omega
      have hNoWr : ∀ (st : SvmState) (o v : UInt64), 8 ≤ o.toNat → o.toNat + 8 ≤ 40 →
          (st.writeU64 (buf + o) v).readU64 buf = st.readU64 buf := by
        intro st o v ho1 ho2
        have hB : ∀ k : Nat, k < 8 →
            (st.writeU64 (buf + o) v).mem (buf + UInt64.ofNat k) = st.mem (buf + UInt64.ofNat k) := by
          intro k hk
          have hStep : ∀ j : UInt64, j.toNat < 8 → buf + o + j ≠ buf + UInt64.ofNat k := fun j hj => by
            rw [UInt64.add_assoc]
            exact hDisj k (o + j) hk
              (by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                omega)
              (by
                rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
                omega)
          exact writeU64_mem_ne st (buf + o) v (buf + UInt64.ofNat k)
            (hDisj k o hk ho1 (by omega)) (hStep 1 (by decide)) (hStep 2 (by decide))
            (hStep 3 (by decide)) (hStep 4 (by decide)) (hStep 5 (by decide))
            (hStep 6 (by decide)) (hStep 7 (by decide))
        have h0 : (st.writeU64 (buf + o) v).mem buf = st.mem buf := by
          have h := hB 0 (by decide)
          change (st.writeU64 (buf + o) v).mem (buf + 0) = st.mem (buf + 0) at h
          rw [u64_add_0] at h
          exact h
        have h1 : (st.writeU64 (buf + o) v).mem (buf + 1) = st.mem (buf + 1) := hB 1 (by decide)
        have h2 : (st.writeU64 (buf + o) v).mem (buf + 2) = st.mem (buf + 2) := hB 2 (by decide)
        have h3 : (st.writeU64 (buf + o) v).mem (buf + 3) = st.mem (buf + 3) := hB 3 (by decide)
        have h4 : (st.writeU64 (buf + o) v).mem (buf + 4) = st.mem (buf + 4) := hB 4 (by decide)
        have h5 : (st.writeU64 (buf + o) v).mem (buf + 4 + 1) = st.mem (buf + 4 + 1) := by
          rw [UInt64.add_assoc]
          exact hB 5 (by decide)
        have h6 : (st.writeU64 (buf + o) v).mem (buf + 4 + 2) = st.mem (buf + 4 + 2) := by
          rw [UInt64.add_assoc]
          exact hB 6 (by decide)
        have h7 : (st.writeU64 (buf + o) v).mem (buf + 4 + 3) = st.mem (buf + 4 + 3) := by
          rw [UInt64.add_assoc]
          exact hB 7 (by decide)
        simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]
      refine ⟨?_, rfl⟩
      rw [u64_add_0,
        hNoWr _ 32 _ (by decide) (by decide),
        hNoWr _ 24 _ (by decide) (by decide),
        hNoWr _ 16 _ (by decide) (by decide),
        hNoWr _ 8 _ (by decide) (by decide)]
      exact SvmState.readU64_writeU64_same _ _ _

theorem applyExecSpread_clamp_ok {m pL pS qty execPrice : UInt64} {s t : SvmState}
    (hSp : StackRoom s 16)
    (h : applyExecSpread m pL pS qty execPrice true s = .ok () t) :
    execPrice = 0 ∨
      (let M := Market.read s m
       let diff := if execPrice > M.markPrice then execPrice - M.markPrice else M.markPrice - execPrice
       diff.toNat ≤ M.markPrice.toNat * (M.imBps - M.mmBps).toNat / BPS_DEN.toNat) := by
  unfold applyExecSpread at h
  by_cases h0 : (execPrice == 0) = true
  · exact .inl (beq_iff_eq.mp h0)
  · right
    rw [ite_eq_right h0] at h
    dsimp only [Bind.bind, SolanaM.bind, Market.get_markPrice, loadU64, rawLoadU64] at h
    by_cases hEq : (execPrice == s.readU64 (m + Market.markPriceOff)) = true
    · have he := beq_iff_eq.mp hEq
      dsimp only [Market.read]
      rw [he, UInt64.sub_self]
      simp
    · rw [ite_eq_right hEq] at h
      dsimp only [↓reduceIte, Bind.bind, SolanaM.bind, Market.get_imBps, Market.get_mmBps,
        loadU64, rawLoadU64] at h
      obtain ⟨imB, sIm, hImRd, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hImEq, hsIm⟩ := (rawLoadU64_ok_iff ..).mp hImRd
      cases hImEq
      cases hsIm
      obtain ⟨mmB, sMm, hMmRd, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hMmEq, hsMm⟩ := (rawLoadU64_ok_iff ..).mp hMmRd
      cases hMmEq
      cases hsMm
      obtain ⟨maxSlip, s1, hMul, hRest⟩ := (bind_ok_iff ..).mp h
      obtain ⟨hDiffLe, _⟩ := SvmPeel.bind_require_ok hRest
      have hMulSpec := LeanSVM.Verify.MathSpecs.mulDiv64_full_spec
        (s.readU64 (m + Market.markPriceOff))
        (s.readU64 (m + Market.imBpsOff) - s.readU64 (m + Market.mmBpsOff))
        BPS_DEN maxSlip s s1 (hSp.mono (by decide)) hMul
      have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hDiffLe)
      have hFl : LeanSVM.Verify.MathSpecs.floorMulDiv
          (s.readU64 (m + Market.markPriceOff)).toNat
          (s.readU64 (m + Market.imBpsOff) - s.readU64 (m + Market.mmBpsOff)).toNat
          BPS_DEN.toNat =
          (s.readU64 (m + Market.markPriceOff)).toNat *
            (s.readU64 (m + Market.imBpsOff) - s.readU64 (m + Market.mmBpsOff)).toNat /
            BPS_DEN.toNat := rfl
      dsimp only [Market.read]
      omega

private theorem readU64_mkt_pres_of_symFrame {d m pL pS : Ptr} {W : Ptr → Prop} {s t : SvmState}
    (qf : QF ⟨d, m, fun x => cond x pL pS⟩)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSubW : ∀ x, W x → TradeW SolventW d m pL pS x)
    (hFr : SymFrame W s t)
    {off : UInt64} (hLo : 5 ≤ off.toNat) (hHi : off.toNat + 8 ≤ 176) :
    t.readU64 (m + off) = s.readU64 (m + off) := by
  have vm : SpanValid m Market.size := (qf.f true).vm
  have vd : SpanValid d Dex.size := (qf.f true).vd
  have vpL : SpanValid pL PflOff.size := (qf.f true).vp
  have vpS : SpanValid pS PflOff.size := (qf.f false).vp
  have hdm : spansDisjoint d Dex.size m Market.size := (qf.f true).dm
  have hmpL : spansDisjoint m Market.size pL PflOff.size := (qf.f true).mp
  have hmpS : spansDisjoint m Market.size pS PflOff.size := (qf.f false).mp
  have hByte : ∀ k : Nat, k < 8 → t.mem (m + off + UInt64.ofNat k) = s.mem (m + off + UInt64.ofNat k) := by
    intro k hk
    have hMsz : 176 ≤ Market.size.toNat := by decide
    have hK : (m + off + UInt64.ofNat k).toNat = m.toNat + off.toNat + k := by
      have h1 : (m + off).toNat = m.toNat + off.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by
          have := vm.2
          omega)]
      have hKn : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          change k < 2 ^ 64
          omega)]
      rw [UInt64.toNat_add, h1, hKn, Nat.mod_eq_of_lt (by
        have := vm.2
        omega)]
    have hInM : inSpan m Market.size (m + off + UInt64.ofNat k) := by
      refine ⟨?_, ?_⟩
      · rw [hK]
        omega
      · rw [hK]
        omega
    apply hFr.mem
    rintro (hLt | hW)
    · have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have := vm.1
      omega
    · simp only [TradeW, SolventW, AcctB, TxCpiFrameAuto.Rec.iff_sub] at hSubW
      rcases hSubW _ hW with hD | hM | hL | hS
      · exact not_inSpan_of_spansDisjoint hdm hInM (rec_span vd (by decide) hD)
      · have hDiff : ((m + off + UInt64.ofNat k) - m).toNat = off.toNat + k := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hK]
          omega
        rcases hM.1 with h4 | h176
        · omega
        · omega
      · exact not_inSpan_of_spansDisjoint hmpL (rec_span vpL (by decide) hL) hInM
      · exact not_inSpan_of_spansDisjoint hmpS (rec_span vpS (by decide) hS) hInM
  have h0 : t.mem (m + off) = s.mem (m + off) := by
    have h := hByte 0 (by decide)
    change t.mem (m + off + 0) = s.mem (m + off + 0) at h
    rw [u64_add_0] at h
    exact h
  have h1 : t.mem (m + off + 1) = s.mem (m + off + 1) := hByte 1 (by decide)
  have h2 : t.mem (m + off + 2) = s.mem (m + off + 2) := hByte 2 (by decide)
  have h3 : t.mem (m + off + 3) = s.mem (m + off + 3) := hByte 3 (by decide)
  have h4 : t.mem (m + off + 4) = s.mem (m + off + 4) := hByte 4 (by decide)
  have h5 : t.mem (m + off + 4 + 1) = s.mem (m + off + 4 + 1) := by
    rw [UInt64.add_assoc]
    exact hByte 5 (by decide)
  have h6 : t.mem (m + off + 4 + 2) = s.mem (m + off + 4 + 2) := by
    rw [UInt64.add_assoc]
    exact hByte 6 (by decide)
  have h7 : t.mem (m + off + 4 + 3) = s.mem (m + off + 4 + 3) := by
    rw [UInt64.add_assoc]
    exact hByte 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem tradeCore_open_im {d m pL pS args : Ptr} {s sPost : SvmState}
    (qf : QF ⟨d, m, fun x => cond x pL pS⟩)
    (hSp : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm0 : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore d m pL pS args s = .ok () sPost) :
    (PortfolioHeader.read sPost pL).totalIm.toNat ≤
      (PortfolioHeader.read sPost pL).capital.toNat +
        (PortfolioHeader.read sPost pL).totalLockedMm.toNat ∧
    (PortfolioHeader.read sPost pS).totalIm.toNat ≤
      (PortfolioHeader.read sPost pS).capital.toNat +
        (PortfolioHeader.read sPost pS).totalLockedMm.toNat := by
  unfold tradeCore at h
  svm_symexec +split h using [getClockSlot_foot, checkOracleFresh, findOrAllocLegSlot_foot,
    @settleAndRefreshLeg_foot, @applyExecSpread_foot, postAdlRawAddU64_foot, deriveAdlU64_foot,
    legCloseCap_foot, computeMarginReq_foot, creditTradeFee_foot, updatePremiumEwma_foot,
    creditLegRaw_foot]
  all_goals first
    | (rw [hm0] at hc
       exact absurd hc (by decide))
    | (peel h with ⟨⟩ sMid hImL
       simp only [StackStep] at hstack
       obtain ⟨_, hSpL⟩ := requirePortfolioIm_foot (by omega) hImL
       simp only [StackStep] at hSpL
       have hImLOk := (requirePortfolioIm_header hImL).2
       have hImSOk := (requirePortfolioIm_header h).2
       have hImLPost := im_after_check ⟨(qf.f false).vp, (qf.f true).vp, qf.pq false⟩
         h ⟨by omega, by omega⟩ hImLOk
       exact ⟨hImLPost, hImSOk⟩)

theorem tradeCore_mode_qty_openGuards {d m pL pS args : Ptr} {s sPost : SvmState}
    (qf : QF ⟨d, m, fun x => cond x pL pS⟩)
    (hSp : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore d m pL pS args s = .ok () sPost) :
    s.readU8 (args + TradeArgs.modeOff) ≤ 4 ∧
    0 < s.readU64 (args + TradeArgs.qtyOff) ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 →
      tradeOpenGuards s.slot (Market.read s m) (s.readU64 (args + TradeArgs.execPriceOff))
        (PortfolioHeader.read sPost pL) (PortfolioHeader.read sPost pS)) := by
  have hOrig := h
  unfold tradeCore at h
  svm_symexec h 7
  have hQtyPos : 0 < s.readU64 (args + TradeArgs.qtyOff) := hreq
  peel h with st sSt hStRd
  obtain ⟨hst, hsSt⟩ := (rawLoadU8_ok_iff ..).mp hStRd
  cases hst
  cases hsSt
  peel h with curSlot sClk hClk
  obtain ⟨hClkF, hClkS⟩ := getClockSlot_foot (by omega) hClk
  obtain ⟨hSlotRes, _⟩ := getClockSlot_slot_res hClk
  peel h with mid sMid hMidRd
  obtain ⟨hmid, hsMid⟩ := (rawLoadU64_ok_iff ..).mp hMidRd
  cases hmid
  cases hsMid
  by_cases hm0 : (s.readU8 (args + TradeArgs.modeOff) == 0) = true
  · have hM0 : s.readU8 (args + TradeArgs.modeOff) = 0 := beq_iff_eq.mp hm0
    refine ⟨by
      rw [hM0]
      decide, hQtyPos, fun _ => ?_⟩
    rw [ite_eq_left hm0] at h
    obtain ⟨hStAct, h⟩ := SvmPeel.bind_require_ok h
    have hStatus : (Market.read s m).status = STATUS_ACTIVE := beq_iff_eq.mp hStAct
    peel h with ⟨⟩ sFresh hFresh
    unfold checkOracleFresh at hFresh
    svm_symexec hFresh
    cases hpost
    have hMktPresClk : ∀ off : UInt64, 5 ≤ off.toNat → off.toNat + 8 ≤ 176 →
        sClk.readU64 (m + off) = s.readU64 (m + off) := fun off hLo hHi =>
      readU64_mkt_pres_of_symFrame qf hSpHi (fun _ => False.elim) hClkF hLo hHi
    have hLastEq : sClk.readU64 (m + Market.lastOracleSlotOff) = s.readU64 (m + Market.lastOracleSlotOff) :=
      hMktPresClk Market.lastOracleSlotOff (by decide) (by decide)
    have hMaxEq : sClk.readU64 (m + Market.maxStalenessOff) = s.readU64 (m + Market.maxStalenessOff) :=
      hMktPresClk Market.maxStalenessOff (by decide) (by decide)
    have hFreshOk : mktOracleFresh (Market.read s m) s.slot := by
      have hAgeLe := UInt64.le_iff_toNat_le.mp hreq_1
      rw [hSlotRes, hLastEq, hMaxEq] at hAgeLe
      by_cases hGe : s.slot ≥ s.readU64 (m + Market.lastOracleSlotOff)
      · rw [ite_eq_left hGe, UInt64.toNat_sub_of_le _ _ hGe] at hAgeLe
        change s.slot.toNat ≤ (s.readU64 (m + Market.lastOracleSlotOff)).toNat +
          (s.readU64 (m + Market.maxStalenessOff)).toNat
        omega
      · have hNotLe : ¬ (s.readU64 (m + Market.lastOracleSlotOff) ≤ s.slot) := hGe
        rw [UInt64.le_iff_toNat_le] at hNotLe
        change s.slot.toNat ≤ (s.readU64 (m + Market.lastOracleSlotOff)).toNat +
          (s.readU64 (m + Market.maxStalenessOff)).toNat
        omega
    peel h with slotL sA1 hA1
    obtain ⟨hLtL, hA1F, hA1S⟩ := findOrAllocLegSlot_foot hA1
    peel h with slotS sA2 hA2
    obtain ⟨hLtS, hA2F, hA2S⟩ := findOrAllocLegSlot_foot hA2
    svm_symexec h 4
    simp only [StackStep] at hClkS hA1S hA2S
    peel h with _ sS1 hS1
    obtain ⟨hS1F, hS1S⟩ := settleAndRefreshLeg_foot hLtL (by omega) hS1
    simp only [StackStep] at hS1S
    peel h with _ sS2 hS2
    obtain ⟨hS2F, hS2S⟩ := settleAndRefreshLeg_foot hLtS (by omega) hS2
    simp only [StackStep] at hS2S
    peel h with ⟨⟩ sSp hSpread
    have hClamp0 := applyExecSpread_clamp_ok ⟨by omega, by omega⟩ hSpread
    have hPresField : ∀ off : UInt64, 5 ≤ off.toNat → off.toNat + 8 ≤ 176 →
        sS2.readU64 (m + off) = s.readU64 (m + off) := fun off hLo hHi => by
      have e1 := readU64_mkt_pres_of_symFrame qf hSpHi (fun _ => False.elim) hClkF hLo hHi
      have e2 := readU64_mkt_pres_of_symFrame qf (by omega)
        (fun x hx => by
          simp only [TradeW]
          exact .inr (.inr (.inl hx))) hA1F hLo hHi
      have e3 := readU64_mkt_pres_of_symFrame qf (by omega)
        (fun x hx => by
          simp only [TradeW]
          exact .inr (.inr (.inr hx))) hA2F hLo hHi
      have e4 := readU64_mkt_pres_of_symFrame qf (by omega)
        (fun x hx => by
          simp only [CoreW, TradeW] at hx ⊢
          rcases hx with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (.inl h3))) hS1F hLo hHi
      have e5 := readU64_mkt_pres_of_symFrame qf (by omega)
        (fun x hx => by
          simp only [CoreW, TradeW] at hx ⊢
          rcases hx with h1 | h2 | h3
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr (.inr h3))) hS2F hLo hHi
      exact e5.trans (e4.trans (e3.trans (e2.trans e1)))
    have hClamp : s.readU64 (args + TradeArgs.execPriceOff) = 0 ∨
        (let diff := if s.readU64 (args + TradeArgs.execPriceOff) > (Market.read s m).markPrice then
            s.readU64 (args + TradeArgs.execPriceOff) - (Market.read s m).markPrice
          else (Market.read s m).markPrice - s.readU64 (args + TradeArgs.execPriceOff)
         diff.toNat ≤ (Market.read s m).markPrice.toNat *
           ((Market.read s m).imBps - (Market.read s m).mmBps).toNat / BPS_DEN.toNat) := by
      rcases hClamp0 with hZ | hC
      · exact .inl hZ
      · right
        dsimp only at hC
        have hMp : (Market.read sS2 m).markPrice = (Market.read s m).markPrice :=
          hPresField Market.markPriceOff (by decide) (by decide)
        have hIm : (Market.read sS2 m).imBps = (Market.read s m).imBps :=
          hPresField Market.imBpsOff (by decide) (by decide)
        have hMm : (Market.read sS2 m).mmBps = (Market.read s m).mmBps :=
          hPresField Market.mmBpsOff (by decide) (by decide)
        rw [hMp, hIm, hMm] at hC
        exact hC
    obtain ⟨hImLPost, hImSPost⟩ := tradeCore_open_im qf hSp hSpHi hM0 hOrig
    exact ⟨hStatus, hFreshOk, hClamp, hImLPost, hImSPost⟩
  · rw [ite_eq_right hm0] at h
    have hNe0 : s.readU8 (args + TradeArgs.modeOff) ≠ 0 := fun hE => hm0 (beq_iff_eq.mpr hE)
    by_cases hm1 : (s.readU8 (args + TradeArgs.modeOff) == 1) = true
    · exact ⟨by
        rw [beq_iff_eq.mp hm1]
        decide, hQtyPos, fun h0 => absurd h0 hNe0⟩
    · rw [ite_eq_right hm1] at h
      by_cases hm2 : (s.readU8 (args + TradeArgs.modeOff) == 2) = true
      · exact ⟨by
          rw [beq_iff_eq.mp hm2]
          decide, hQtyPos, fun h0 => absurd h0 hNe0⟩
      · by_cases hm3 : (s.readU8 (args + TradeArgs.modeOff) == 3) = true
        · exact ⟨by
            rw [beq_iff_eq.mp hm3]
            decide, hQtyPos, fun h0 => absurd h0 hNe0⟩
        · have hNot23 : ¬ ((s.readU8 (args + TradeArgs.modeOff) == 2 ||
              s.readU8 (args + TradeArgs.modeOff) == 3) = true) := by
            simp [hm2, hm3]
          rw [ite_eq_right hNot23] at h
          cases h

theorem tradeNettedCore_qty_pos {d m pL pS args : Ptr} {s sPost : SvmState}
    (h : tradeNettedCore d m pL pS args s = .ok () sPost) :
    0 < s.readU64 (args + TradeArgs.qtyOff) := by
  unfold tradeNettedCore at h
  peel h with _ s1 h1
  obtain ⟨_, hs1⟩ := (rawLoadU64_ok_iff ..).mp h1
  cases hs1
  peel h with _ s2 h2
  obtain ⟨_, hs2⟩ := (rawLoadU8_ok_iff ..).mp h2
  cases hs2
  peel h with qty s3 h3
  obtain ⟨hq, hs3⟩ := (rawLoadU64_ok_iff ..).mp h3
  cases hq
  cases hs3
  peel h with _ s4 h4
  obtain ⟨_, hs4⟩ := (rawLoadU64_ok_iff ..).mp h4
  cases hs4
  peel h with _ s5 h5
  obtain ⟨_, hs5⟩ := (rawLoadU64_ok_iff ..).mp h5
  cases hs5
  obtain ⟨hPos, _⟩ := SvmPeel.bind_require_ok h
  exact of_decide_eq_true hPos

theorem serializeTx_ix_u64 (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hFit : off + 8 ≤ ix.size) :
    (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hB2 := hB.2.2
  have hByte : ∀ k : Nat, k < 8 →
      (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead ix (off + k) := by
    intro k hk
    have hEqPtr : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + UInt64.ofNat k =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + k) := by
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      have hO : (UInt64.ofNat off).toNat = off := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          change off < 2 ^ 64
          omega)]
      have hK : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          change k < 2 ^ 64
          omega)]
      have hOK : (UInt64.ofNat (off + k)).toNat = off + k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          change off + k < 2 ^ 64
          omega)]
      rw [UInt64.toNat_add, hO, hK, hOK, Nat.mod_eq_of_lt (by
        change off + k < 2 ^ 64
        omega)]
    rw [hEqPtr]
    exact serializeTx_ix_byte c ms sg ix pid hB2 (by omega)
  have h0 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off := by
    have h := hByte 0 (by decide)
    change (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 0) =
      byteArrayRead ix off at h
    rw [u64_add_0] at h
    exact h
  have h1 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 1) =
      byteArrayRead ix (off + 1) := hByte 1 (by decide)
  have h2 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 2) =
      byteArrayRead ix (off + 2) := hByte 2 (by decide)
  have h3 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 3) =
      byteArrayRead ix (off + 3) := hByte 3 (by decide)
  have h4 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4) =
      byteArrayRead ix (off + 4) := hByte 4 (by decide)
  have h5 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4 + 1) =
      byteArrayRead ix (off + 5) := by
    rw [UInt64.add_assoc]
    exact hByte 5 (by decide)
  have h6 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4 + 2) =
      byteArrayRead ix (off + 6) := by
    rw [UInt64.add_assoc]
    exact hByte 6 (by decide)
  have h7 : (serializeTxWithCpi c ms sg ix pid defaultCpiHandler).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4 + 3) =
      byteArrayRead ix (off + 7) := by
    rw [UInt64.add_assoc]
    exact hByte 7 (by decide)
  simp only [SvmState.readU64, SvmState.readU32, byteArrayReadU64, byteArrayReadU32,
    h0, h1, h2, h3, h4, h5, h6, h7]

theorem args_block_readback (st : SvmState) (args mk fc qty ep : UInt64) (mode : UInt8)
    (hNoWrap : args.toNat + 40 ≤ 2 ^ 64) :
    let s1 := (((((st.writeU64 (args + 0) mk).writeU64 (args + 8) mode.toUInt64).writeU8
      (args + 9) 1).writeU64 (args + 16) qty).writeU64 (args + 24) ep).writeU64 (args + 32) fc
    s1.readU8 (args + TradeArgs.modeOff) = mode ∧
    s1.readU64 (args + TradeArgs.qtyOff) = qty ∧
    s1.readU64 (args + TradeArgs.execPriceOff) = ep ∧
    s1.slot = st.slot := by
  intro s1
  have hNe : ∀ (a b : UInt64), a.toNat < 40 → b.toNat < 40 → a.toNat ≠ b.toNat →
      args + a ≠ args + b := fun a b ha hb hne hEq => by
    have hN := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hN
    omega
  have hW64Ne : ∀ (u : SvmState) (p v x : UInt64), p.toNat + 8 ≤ 40 → x.toNat < 40 →
      (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) →
      (u.writeU64 (args + p) v).mem (args + x) = u.mem (args + x) := by
    intro u p v x hp hx hOut
    have hOff : ∀ k : UInt64, k.toNat < 8 → args + p + k ≠ args + x := fun k hk => by
      rw [UInt64.add_assoc]
      apply hNe (p + k) x
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · exact hx
      · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
        omega
    exact writeU64_mem_ne u (args + p) v (args + x)
      (hNe p x (by omega) hx (by omega)) (hOff 1 (by decide)) (hOff 2 (by decide))
      (hOff 3 (by decide)) (hOff 4 (by decide)) (hOff 5 (by decide))
      (hOff 6 (by decide)) (hOff 7 (by decide))
  have hW64Eq : ∀ (u : SvmState) (p v : UInt64), p.toNat + 8 ≤ 40 →
      (u.writeU64 (args + p) v).readU64 (args + p) = v := fun u p v _ =>
    SvmState.readU64_writeU64_same u (args + p) v
  have hW64ReadNe : ∀ (u : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 40 → q.toNat + 8 ≤ 40 →
      (q.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ q.toNat) →
      (u.writeU64 (args + p) v).readU64 (args + q) = u.readU64 (args + q) := by
    intro u p q v hp hq hDisj
    have hK : ∀ k : UInt64, k.toNat < 8 →
        (u.writeU64 (args + p) v).mem (args + q + k) = u.mem (args + q + k) := fun k hk => by
      rw [UInt64.add_assoc]
      exact hW64Ne u p v (q + k) hp
        (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega)
        (by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
          omega)
    have h0 : (u.writeU64 (args + p) v).mem (args + q) = u.mem (args + q) := by
      have h := hK 0 (by decide)
      rw [u64_add_0] at h
      exact h
    have h5 : (u.writeU64 (args + p) v).mem (args + q + 4 + 1) = u.mem (args + q + 4 + 1) := by
      rw [UInt64.add_assoc]
      exact hK 5 (by decide)
    have h6 : (u.writeU64 (args + p) v).mem (args + q + 4 + 2) = u.mem (args + q + 4 + 2) := by
      rw [UInt64.add_assoc]
      exact hK 6 (by decide)
    have h7 : (u.writeU64 (args + p) v).mem (args + q + 4 + 3) = u.mem (args + q + 4 + 3) := by
      rw [UInt64.add_assoc]
      exact hK 7 (by decide)
    simp only [SvmState.readU64, SvmState.readU32, h0, hK 1 (by decide), hK 2 (by decide),
      hK 3 (by decide), hK 4 (by decide), h5, h6, h7]
  have hMOff : TradeArgs.modeOff = 8 := rfl
  have hQOff : TradeArgs.qtyOff = 16 := rfl
  have hEOff : TradeArgs.execPriceOff = 24 := rfl
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [hMOff]
    dsimp only [s1, SvmState.readU8]
    rw [hW64Ne _ 32 _ 8 (by decide) (by decide) (by decide),
      hW64Ne _ 24 _ 8 (by decide) (by decide) (by decide),
      hW64Ne _ 16 _ 8 (by decide) (by decide) (by decide)]
    have h9ne8 : args + 9 ≠ args + 8 := hNe 9 8 (by decide) (by decide) (by decide)
    have hWr8 : (((st.writeU64 (args + 0) mk).writeU64 (args + 8) mode.toUInt64).writeU8
        (args + 9) 1).mem (args + 8) =
        ((st.writeU64 (args + 0) mk).writeU64 (args + 8) mode.toUInt64).mem (args + 8) := by
      simp [SvmState.writeU8, h9ne8.symm]
    rw [hWr8]
    have hB0 : ((st.writeU64 (args + 0) mk).writeU64 (args + 8) mode.toUInt64).mem (args + 8) =
        mode.toUInt64.toUInt8 := by
      have h9 : args + 8 + 1 = args + 9 := by
        rw [UInt64.add_assoc]
        rfl
      have h10 : args + 8 + 2 = args + 10 := by
        rw [UInt64.add_assoc]
        rfl
      have h11 : args + 10 + 1 = args + 11 := by
        rw [UInt64.add_assoc]
        rfl
      have h12 : args + 8 + 4 = args + 12 := by
        rw [UInt64.add_assoc]
        rfl
      have h13 : args + 12 + 1 = args + 13 := by
        rw [UInt64.add_assoc]
        rfl
      have h14 : args + 12 + 2 = args + 14 := by
        rw [UInt64.add_assoc]
        rfl
      have h15 : args + 14 + 1 = args + 15 := by
        rw [UInt64.add_assoc]
        rfl
      simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        h9, h10, h11, h12, h13, h14, h15,
        beq_false_of_ne (hNe 8 9 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 10 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 11 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 12 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 13 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 14 (by decide) (by decide) (by decide)),
        beq_false_of_ne (hNe 8 15 (by decide) (by decide) (by decide)),
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      apply UInt8.toNat_inj.mp
      have hm := mode.toNat_lt
      simp only [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32,
        UInt64.toNat_toUInt8, UInt8.toNat_toUInt64]
      omega
    rw [hB0]
    exact UInt8.toNat_inj.mp (by
      rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt mode.toNat_lt])
  · rw [hQOff]
    dsimp only [s1]
    rw [hW64ReadNe _ 32 16 _ (by decide) (by decide) (by decide),
      hW64ReadNe _ 24 16 _ (by decide) (by decide) (by decide),
      hW64Eq _ 16 _ (by decide)]
  · rw [hEOff]
    dsimp only [s1]
    rw [hW64ReadNe _ 32 24 _ (by decide) (by decide) (by decide),
      hW64Eq _ 24 _ (by decide)]

end Percolator.Core.Proofs.TradeOpenGuards
