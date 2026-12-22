import Percolator.Verify.AbstractMode4BothImCore

/-! `bilat_nonInc`, `tradeCore_mode1_nonInc`, and `tradeCore_mode23_im_nonInc` (Issue #159). -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractMode4BothImModes
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl TypedTradeWire3 TypedOpenEquityKernels TypedOpenSettleEquity TypedOpenStepSpread
open TypedOpenStepTradeFields TypedOpenStepTradeCore TypedOpenStepTradeM01 TypedOpenStepTradeCoreEq
open TypedOpenStepTradeMode0Helpers TypedOpenStepTradeMode23Helpers TypedOpenStepTradeNetHelpers
open Percolator.Verify.TypedPoolBucketTradeRules (step_clock oracle_ite)
open Percolator.Verify.AbstractMode4BothImCore

private theorem m_findLeg {β : Type} {p md : Ptr} {f : UInt64 → SolanaM β} {rv : β} {s t : SvmState}
    (h : (findLegLoop p md 0 >>= f) s = .ok rv t) :
    ∃ v, SymExec.SymFrame (fun _ => False) s s ∧ StackStep s s 0 ∧
      (v < MAX_LEGS → (Leg.read s (legPtrAt p v)).active ≠ 0) ∧ f v s = .ok rv t :=
  let ⟨v, hv, hf⟩ := findLeg_fr h
  ⟨v, .of_eq rfl _, StackStep.refl _ _, fun hLt => hv.active hLt, hf⟩
private theorem m_sideCap {oi rM rL q r : UInt64} {s t : SvmState} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL q s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 16 ∧ r ≤ rL :=
  ⟨(sideCap_frame hlo hHi h).1, (sideCap_frame hlo hHi h).2, sideCap_le hlo hHi h⟩
private theorem m_debit {Q : CoreQ} {b : Bool} {i raw cur : UInt64} {s t : SvmState} (qf : Q.QF)
    (hi : i.toNat < 8) (hlo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 40 ∧ LegsEq s t (Q.p !b) ∧
      ((Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0 → raw ≤ (Leg.read s (legPtrAt (Q.p b) i)).rawBasis →
        NiQ Q true s t) := by
  have hF := rawLeg_frame (side := none) (CoreQ.pfb qf b) hi ⟨hlo, hHi⟩ h
  have hM : MemBelowSpOr s t (TriWall Q.d Q.m (Q.p b)) :=
    hF.mem.weaken fun _ hx => hx.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  refine ⟨(qSf hF fun _ hx => hx.elim qw_mkt qw_pfl).1, (qSf hF fun _ hx => hx.elim qw_mkt qw_pfl).2,
    ni_other qf b hHi hM, fun hAct hLe => ni_step qf b hHi hM
      (legNonIncreasing_of_debit (CoreQ.pfb qf b) hi hAct hLe ⟨hlo, hHi⟩ h) hF.stack.2 hF.slotEq⟩
private theorem m_free {Q : CoreQ} {b : Bool} {i : UInt64} {s t : SvmState} (qf : Q.QF) (hi : i.toNat < 8)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : freeLegIfEmpty (Q.p b) i s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ NiQ Q true s t ∧
      ∀ cur, PortImOk s (Q.p !b) cur → PortImOk t (Q.p !b) cur := by
  have hP := freeLegIfEmpty_pres (CoreQ.pfb qf b) hi h
  have hM : MemBelowSpOr s t (TriWall Q.d Q.m (Q.p b)) := hP.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr
  refine ⟨⟨hP.2.2.2.2.2.1.weaken (Nat.le_refl _) fun _ => qw_pfl, hP.2.2.2.2.2.2.1 ▸ Nat.le_refl _, hP.2.2.2.2.2.2.2⟩,
    StackStep.of_sp_eq 0 hP.2.2.2.2.2.2.1, ni_step qf b hHi hM (legNonIncreasing_of_free (CoreQ.pfb qf b) hi h)
      (hP.2.2.2.2.2.2.1 ▸ Nat.le_refl _) hP.2.2.2.2.2.2.2, fun cur hIm => ?_⟩
  cases b
  · exact (pfl_unchanged_of_memBelowSpOr qf.swap hHi hM).2.2.2 cur hIm
  · exact portImOk_of_freeLegIfEmpty_other qf hi hHi h hIm
private theorem m_mkt6 {Q : CoreQ} {a1 a2 a3 a4 a5 a6 : UInt64} {β : Type} {k : SolanaM β} {r : β}
    {s t : SvmState} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
        Market.set_oiLong Q.m a1
        Market.set_oiShort Q.m a2
        Market.set_rawBasisLong Q.m a3
        Market.set_rawBasisShort Q.m a4
        Market.set_adlLong Q.m a5
        Market.set_adlShort Q.m a6
        k) s = .ok r t) :
    ∃ u, SymExec.SymFrame Q.W s u ∧ StackStep s u 0 ∧ NiQ Q true s u ∧
      LegsEq s u (Q.p true) ∧ LegsEq s u (Q.p false) ∧ k u = .ok r t := by
  svm_symexec h 6
  svm_step_compose => w
  have _ := qf.pfL.vm
  have hM := w.weaken (W₂ := fun x => inSpan Q.d Dex.size x ∨ inSpan Q.m Market.size x) (by svm_wall_sub)
  have ⟨hSf, hSt, hNi⟩ := dm_ni qf hHi hM fun _ => id
  exact ⟨s₆, hSf, hSt, hNi, ni_other qf false hHi (hM.weaken fun _ hx => hx.elim Or.inl (Or.inr ∘ Or.inl)).mem,
    ni_other qf true hHi (hM.weaken fun _ hx => hx.elim Or.inl (Or.inr ∘ Or.inl)).mem, h⟩

local macro "sp_hi" : tactic => `(tactic| repeat first
  | assumption | refine Nat.le_trans (SymExec.SymFrame.spLe (by with_reducible assumption)) ?_
  | refine Nat.le_trans (by with_reducible assumption : NiQ _ _ _ _).2.2.1 ?_)
local macro "ni_close" : tactic => `(tactic| repeat first
  | exact NiQ.refl _ _ _ | refine NiQ.trans ?_ (by with_reducible assumption)
  | refine NiQ.trans ?_ (NiQ.weaken (by with_reducible assumption))
  | refine NiQ.trans ?_ (NiQ.of_symFrame_r (by with_reducible assumption) (by with_reducible assumption) (by sp_hi)))

private theorem bilat_aux {Q : CoreQ} (qf : Q.QF) {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool}
    {s t : SvmState} (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (hlo : 112 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur reqPos s = .ok () t) :
    SymExec.SymFrame Q.W s t ∧ StackStep s t 112 ∧
      ((Leg.read s (legPtrAt (Q.p true) slotL)).active ≠ 0 →
        (Leg.read s (legPtrAt (Q.p false) slotS)).active ≠ 0 → NiQ Q true s t) := by
  obtain ⟨u, _, _, _, _, _, _, redL', redS', fr, _, _, rest, facts⟩ :=
    TypedKernelInvPfl.reduction_prefix ⟨by omega, hHi⟩ h
  have hLe : redL' ≤ (Leg.read s (legPtrAt (Q.p true) slotL)).rawBasis ∧
      redS' ≤ (Leg.read s (legPtrAt (Q.p false) slotS)).rawBasis := ⟨facts.x_le_leg, facts.y_le_leg⟩
  have hPre := pure_of_symFrame qf hHi fr.toSymFrame
  have hNi0 : NiQ Q true s u := NiQ.of_symFrame_r fr.toSymFrame qf hHi
  have hRmU := fr.stack.room_after (need := 80) ⟨hlo, hHi⟩
  unfold TypedKernelInvPfl.reductionTail at rest
  obtain ⟨s1, hF1, hSt1, hNi1, hLL1, hLS1, rest⟩ := m_mkt6 qf hRmU.2 rest
  obtain ⟨_, s2, hD1, hD2⟩ := (bind_ok_iff ..).mp rest
  have hRm1 := hSt1.room_after (need := 80) hRmU
  obtain ⟨hF2, hSt2, hLS2, hFn2⟩ := m_debit (b := true) qf hiL (hRm1.mono (by decide)).1 hRm1.2 hD1
  have hRm2 := hSt2.room_after (need := 40) (hRm1.mono (by decide))
  obtain ⟨hF3, hSt3, _, hFn3⟩ := m_debit (b := false) qf hiS hRm2.1 hRm2.2 hD2
  refine ⟨((fr.toSymFrame.trans hF1).trans (hF2.trans hF3)).weaken (by
      unfold CoreQ.W QuadWall
      svm_wall_sub),
    ((fr.stack.trans hSt1).trans (hSt2.trans hSt3)).mono (by decide), fun hAL hAS => ?_⟩
  have hD_1 := hFn2 (hLL1 slotL hiL ▸ hPre.2.2.2.2.2.2.1 slotL hiL ▸ hAL)
    (hLL1 slotL hiL ▸ hPre.2.2.2.2.2.2.1 slotL hiL ▸ hLe.1)
  have hD_2 := hFn3 (hLS2 slotS hiS ▸ hLS1 slotS hiS ▸ hPre.2.2.2.2.2.2.2.1 slotS hiS ▸ hAS)
    (hLS2 slotS hiS ▸ hLS1 slotS hiS ▸ hPre.2.2.2.2.2.2.2.1 slotS hiS ▸ hLe.2)
  ni_close
theorem bilat_nonInc {d m fL fS : Ptr} (qf : QuadFrame d m fL fS)
    {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} {s t : SvmState}
    (hiL : slotL.toNat < 8) (hiS : slotS.toNat < 8) (hActL : (Leg.read s (legPtrAt fL slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt fS slotS)).active ≠ 0) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m fL fS slotL slotS qty redL redS cur reqPos s = .ok () t) :
    LegNonIncreasing s t fL ∧ LegNonIncreasing s t fS ∧ StackStep s t 112 ∧ t.slot = s.slot :=
  let ⟨_, hSt, hFn⟩ := bilat_aux (Q := ⟨d, m, fun b => cond b fL fS⟩) qf hiL hiS hSp.1 hSp.2 h
  let hNi := hFn hActL hActS
  ⟨hNi.1, hNi.2.1 rfl, hSt, hNi.2.2.2⟩

private theorem tradeCore_m1_aux (Q : CoreQ) (qf : Q.QF) {args : Ptr} {s t : SvmState}
    (hSp : StackRoom s 1056) (hMode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) : NiQ Q true s t ∧ StackStep s t 1056 := by
  have ⟨hLo, hHi⟩ := hSp
  unfold tradeCore at h
  svm_symexec h 8
  svm_symexec h 1 using [step_clock]
  have hNi0 : NiQ Q true s s₁ := NiQ.of_symFrame_r hframe qf hHi
  have ⟨hLo1, hHi1⟩ := hstack.room_after hSp
  svm_symexec h 1
  simp only [hMode, show ((1 : UInt8) == 0) = false from by decide,
    show ((1 : UInt8) == 1) = true from by decide, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  svm_symexec +split h using [m_findLeg, m_settle, m_sideCap, bilat_aux, m_spread, m_reqIm, m_free]
  all_goals
    have hLts : slotL < MAX_LEGS ∧ slotS < MAX_LEGS := by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hreq_1
    have ⟨hiL, hiS⟩ : slotL.toNat < 8 ∧ slotS.toNat < 8 :=
      ⟨UInt64.lt_iff_toNat_lt.mp hLts.1, UInt64.lt_iff_toNat_lt.mp hLts.2⟩
    obtain ⟨_, hActL3, hLS3⟩ := hsettleAndRefreshLeg_1 (hfindLegLoop hLts.1)
    obtain ⟨_, hActS4, hLL4⟩ := hsettleAndRefreshLeg_1_1 (hLS3 slotS hiS ▸ hfindLegLoop_1 hLts.2)
    have hQ4 := pure_of_symFrame qf (by sp_hi) hF₄
    have hQ5 := pure_of_symFrame qf (by sp_hi) hF₅
    have hNi6 := hbilateralReduceCore_1 (hQ5.2.2.2.2.2.2.1 slotL hiL ▸ hQ4.2.2.2.2.2.2.1 slotL hiL ▸
      hLL4 slotL hiL ▸ hActL3) (hQ5.2.2.2.2.2.2.2.1 slotS hiS ▸ hQ4.2.2.2.2.2.2.2.1 slotS hiS ▸ hActS4)
    exact ⟨by ni_close, hstack.mono (by omega)⟩
theorem tradeCore_mode1_nonInc {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056) (hMode : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore d m fL fS args s = .ok () t) :
    LegNonIncreasing s t fL ∧ LegNonIncreasing s t fS ∧ StackStep s t 1056 ∧ t.slot = s.slot :=
  let ⟨hNi, hSt⟩ := tradeCore_m1_aux ⟨d, m, fun b => cond b fL fS⟩ qf hSp hMode h
  ⟨hNi.1, hNi.2.1 rfl, hSt, hNi.2.2.2⟩

private theorem m23_mode {md : UInt8} (h : md = 2 ∨ md = 3) :
    (md == 0) = false ∧ (md == 1) = false ∧ (md == 2 || md == 3) = true := by
  rcases h with rfl | rfl
  all_goals decide
private theorem tradeCore_m23_aux (Q : CoreQ) (qf : Q.QF) {args : Ptr} {s t : SvmState}
    (hSp : StackRoom s 1056) (hMode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () t) :
    NiQ Q false s t ∧ PortImOk t (Q.p false) s.slot ∧ StackStep s t 1056 := by
  have ⟨hLo, hHi⟩ := hSp
  unfold tradeCore at h
  svm_symexec h 8
  svm_symexec h 1 using [step_clock]
  have hNi0 : NiQ Q true s s₁ := NiQ.of_symFrame_r hframe qf hHi
  have ⟨hLo1, hHi1⟩ := hstack.room_after hSp
  svm_symexec h 1
  have ⟨hm0, hm1, hm23⟩ := m23_mode hMode
  simp only [hm0, hm1, hm23, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  replace h := oracle_ite h
  svm_symexec +split h using [m_findLeg, m_alloc, m_settle, m_sideCap, legCloseCap_frame, m_debit,
    m_spread, marginReq_frame, m_setCap, m_fee, m_prem, m_credit, m_reqIm, m_free]
  all_goals
    have hiSell : slotSell.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_2
    obtain ⟨hNiAl, hEqAl⟩ := hfindOrAllocLegSlot_3 rfl
    obtain ⟨hNiSL, hActSL, hEqSL⟩ := hsettleAndRefreshLeg_1 (hEqAl slotSell hiSell ▸ hfindLegLoop hreq_2)
    obtain ⟨hNiSS, _, _⟩ := hsettleAndRefreshLeg_1_1 (hEqSL slotBuy hfindOrAllocLegSlot_1 ▸ hfindOrAllocLegSlot_2)
    obtain ⟨hEqSS, _, _⟩ := hsettleAndRefreshLeg_2_1 rfl
    have hQ5 := pure_of_symFrame qf (by sp_hi) hF₅
    first
    | have hDeb := hdebitLegRaw_2 (hQ5.2.2.2.2.2.2.1 slotSell hiSell ▸ hEqSS slotSell hiSell ▸ hActSL)
        (hQ5.2.2.2.2.2.2.1 slotSell hiSell ▸ hsideCapAndRedU64_1)
    | (have hQ6 := pure_of_symFrame qf (by sp_hi) hF₆
       have hDeb := hdebitLegRaw_2 (hQ6.2.2.2.2.2.2.1 slotSell hiSell ▸ hQ5.2.2.2.2.2.2.1 slotSell hiSell ▸
         hEqSS slotSell hiSell ▸ hActSL) (hQ6.2.2.2.2.2.2.1 slotSell hiSell ▸
           hQ5.2.2.2.2.2.2.1 slotSell hiSell ▸ hsideCapAndRedU64_1))
    have hCr := hcreditLegRaw_1 rfl
    refine ⟨by ni_close, ?_, hstack.mono (by omega)⟩
    first
    | exact hfreeLegIfEmpty_2 _ hrequirePortfolioIm_1
    | exact hfreeLegIfEmpty_2 _ (portImOk_of_symFrame qf.pfS.vp (by assumption) (by assumption) hrequirePortfolioIm_1)
theorem tradeCore_mode23_im_nonInc {d m fL fS args : Ptr} (qf : QuadFrame d m fL fS)
    {s t : SvmState} (hSp : StackRoom s 1056)
    (hMode : s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore d m fL fS args s = .ok () t) :
    PortImOk t fS s.slot ∧ LegNonIncreasing s t fL ∧ StackStep s t 1056 ∧ t.slot = s.slot :=
  let ⟨hNi, hIm, hSt⟩ := tradeCore_m23_aux ⟨d, m, fun b => cond b fL fS⟩ qf hSp hMode h
  ⟨hIm, hNi.1, hSt, hNi.2.2.2⟩
def wDex    : Ptr := ACC_MEM_LO + 0x1000
def wMktKey : Ptr := ACC_MEM_LO + 0x2000
def wMkt    : Ptr := ACC_MEM_LO + 0x2100
def wBob    : Ptr := ACC_MEM_LO + 0x3000
def wAlice  : Ptr := ACC_MEM_LO + 0x4000
def wArgs   : Ptr := ACC_MEM_LO + 0x5000
def wSlot   : UInt64 := 10
private def tbl : List (UInt64 × UInt64) → UInt64 → UInt64
  | [], _ => 0
  | (k, v) :: rest, q => if q == k then v else tbl rest q
private def flipMem (qty : UInt64) (a : Ptr) : UInt8 :=
  let mktWord := tbl [(0, MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32)), (8, 1), (80, 1000000),
    (88, wSlot), (112, 10), (128, 1000), (136, 500), (168, 100000000), (208, 4000000), (216, 4000000),
    (224, 4000000), (232, 4000000), (240, ADL_ONE), (248, ADL_ONE), (256, K_ZERO), (264, K_ZERO), (288, 2), (296, 1)]
  let pflWord (cap : UInt64) (side : UInt8) := tbl [(0, MAGIC_PORTFOLIO.toUInt64), (16, 200000), (88, cap),
    (96, 200000), (104, 400000), (144, (1 : UInt64) ||| (side.toUInt64 <<< 8)), (152, 1), (192, 4000000),
    (200, K_ZERO), (216, 200000), (224, 400000), (232, wSlot), (240, 200000)]
  let wd :=
    if wMkt ≤ a && a < wMkt + Market.size then (mktWord ((a - wMkt) &&& 0xFFFFFFFFFFFFFFF8), (a - wMkt) &&& 7)
    else if wBob ≤ a && a < wBob + PflOff.size then
      (pflWord 10000000 SIDE_SHORT ((a - wBob) &&& 0xFFFFFFFFFFFFFFF8), (a - wBob) &&& 7)
    else if wAlice ≤ a && a < wAlice + PflOff.size then
      (pflWord 50000 SIDE_LONG ((a - wAlice) &&& 0xFFFFFFFFFFFFFFF8), (a - wAlice) &&& 7)
    else if wArgs ≤ a && a < wArgs + TradeArgs.size then
      (tbl [(0, wMktKey), (8, (4 : UInt64) ||| ((1 : UInt64) <<< 8)), (16, qty)]
        ((a - wArgs) &&& 0xFFFFFFFFFFFFFFF8), (a - wArgs) &&& 7)
    else (0, 0)
  (wd.1 >>> (wd.2 <<< 3)).toUInt8
def flipState (qty : UInt64) : SvmState :=
  { SvmState.empty with slot := wSlot, stackSp := STACK_MEM_HI, mem := flipMem qty }
private def portImOkBool (s : SvmState) (p slot : Ptr) : Bool :=
  let H := PortfolioHeader.read s p
  decide (H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) && (List.range 8).all fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active != 0 && L.side != SIDE_FLAT then
      L.lastRefreshSlot == slot && L.bankruptMark == 0 && decide (L.cachedMm ≤ L.lockedMm)
    else true
private theorem portImOk_of_bool {s : SvmState} {p slot : Ptr} (h : portImOkBool s p slot = true) :
    PortImOk s p slot := by
  unfold portImOkBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj hAct hSide => ?_⟩
  have hJ := h.2 j.toNat hj
  rw [UInt64.ofNat_toNat, ite_eq_left ⟨bne_iff_ne.mpr hAct, bne_iff_ne.mpr hSide⟩] at hJ
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hJ
  exact ⟨hJ.1.1, hJ.1.2, hJ.2⟩
private def checkFlip6Post (t : SvmState) : Bool :=
  portImOkBool t wBob wSlot && portImOkBool t wAlice wSlot &&
  ((Leg.read t (legPtrAt wAlice 0)).active == 1) && ((Leg.read t (legPtrAt wAlice 0)).side == SIDE_SHORT) &&
  ((Leg.read t (legPtrAt wAlice 0)).rawBasis == 2000000) && ((PortfolioHeader.read t wAlice).totalIm == 200000) &&
  ((PortfolioHeader.read t wAlice).capital + (PortfolioHeader.read t wAlice).totalLockedMm == 250000) &&
  ((Leg.read t (legPtrAt wBob 0)).active == 1) && ((Leg.read t (legPtrAt wBob 0)).side == SIDE_LONG) &&
  ((Leg.read t (legPtrAt wBob 0)).rawBasis == 2000000)
theorem witness_pre_facts : (Leg.read (flipState 7000000) (legPtrAt wAlice 0)).side = SIDE_LONG ∧
    (Leg.read (flipState 7000000) (legPtrAt wAlice 0)).rawBasis = 4000000 ∧
    (PortfolioHeader.read (flipState 7000000) wAlice).capital +
      (PortfolioHeader.read (flipState 7000000) wAlice).totalLockedMm = 250000 ∧
    (PortfolioHeader.read (flipState 7000000) wAlice).totalIm = 400000 ∧
    (Leg.read (flipState 7000000) (legPtrAt wBob 0)).side = SIDE_SHORT ∧
    (Leg.read (flipState 7000000) (legPtrAt wBob 0)).rawBasis = 4000000 := by decide +kernel
theorem witness_flip_q7_rejects_im : ∃ sErr : SvmState,
    tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000) = .err PErr.insufficientMargin sErr := by
  have h : (match tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000) with
      | .err c _ => c == PErr.insufficientMargin | .ok _ _ => false) = true := by decide +kernel
  cases hRun : tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 7000000) with
  | ok _ _ => exact Bool.noConfusion (hRun ▸ h)
  | err c sErr =>
    rw [hRun] at h
    exact ⟨sErr, by rw [beq_iff_eq.mp h]⟩
theorem witness_flip_q6_accepts_bothIm : ∃ sPost : SvmState,
    tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000) = .ok () sPost ∧
      PortImOk sPost wBob (flipState 6000000).slot ∧ PortImOk sPost wAlice (flipState 6000000).slot ∧
      (Leg.read sPost (legPtrAt wAlice 0)).active = 1 ∧ (Leg.read sPost (legPtrAt wAlice 0)).side = SIDE_SHORT ∧
      (Leg.read sPost (legPtrAt wAlice 0)).rawBasis = 2000000 ∧ (PortfolioHeader.read sPost wAlice).totalIm = 200000 ∧
      (PortfolioHeader.read sPost wAlice).capital + (PortfolioHeader.read sPost wAlice).totalLockedMm = 250000 ∧
      (Leg.read sPost (legPtrAt wBob 0)).active = 1 ∧ (Leg.read sPost (legPtrAt wBob 0)).side = SIDE_LONG ∧
      (Leg.read sPost (legPtrAt wBob 0)).rawBasis = 2000000 := by
  have h : (match tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000) with
      | .ok () t => checkFlip6Post t | .err _ _ => false) = true := by decide +kernel
  cases hRun : tradeNettedCore wDex wMkt wBob wAlice wArgs (flipState 6000000) with
  | err _ _ => exact Bool.noConfusion (hRun ▸ h)
  | ok u sPost =>
    cases u
    rw [hRun] at h
    unfold checkFlip6Post at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨sPost, rfl, portImOk_of_bool h.1.1.1.1.1.1.1.1.1, portImOk_of_bool h.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
end Percolator.Verify.AbstractMode4BothImModes
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMode4BothImModes."
