/-
  Percolator.Verify.TypedTradeWire3
  Discharges the remaining 2 of 6 `TradeOpsPres` obligations of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import LeanSVM.Verify
import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.TypedCommitAndSplBridge
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedKernelInvPfl
import Percolator.Verify.TypedKernelInvMkt
import Percolator.Verify.TypedTradeAndLiqSpecs
namespace Percolator.Verify.TypedTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.HandlerAuto
open LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
def MemBelowBoundOr (bound : Nat) (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x : UInt64, ¬ (x.toNat < bound ∨ W x) → s'.mem x = s.mem x
abbrev MemBelowSpOr (s s' : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowBoundOr s.stackSp.toNat s s' W
theorem MemBelowBoundOr.refl (bound : Nat) (s : SvmState) (W : Ptr → Prop) :
    MemBelowBoundOr bound s s W := fun _ _ => rfl
theorem MemBelowBoundOr.weaken {b1 b2 : Nat} {s s' : SvmState} {W1 W2 : Ptr → Prop}
    (hb : b1 ≤ b2) (hw : ∀ x, W1 x → W2 x) (h : MemBelowBoundOr b1 s s' W1) :
    MemBelowBoundOr b2 s s' W2 :=
  fun x hx => h x fun h12 => hx (h12.imp (fun h1 => Nat.lt_of_lt_of_le h1 hb) (hw x))
theorem MemBelowBoundOr.trans_same {bound : Nat} {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowBoundOr bound s1 s2 W) (h23 : MemBelowBoundOr bound s2 s3 W) :
    MemBelowBoundOr bound s1 s3 W := fun x hx => (h23 x hx).trans (h12 x hx)
theorem MemBelowSpOr.trans {s1 s2 s3 : SvmState} {W : Ptr → Prop}
    (h12 : MemBelowSpOr s1 s2 W) (hSp : s2.stackSp.toNat ≤ s1.stackSp.toNat)
    (h23 : MemBelowSpOr s2 s3 W) : MemBelowSpOr s1 s3 W :=
  MemBelowBoundOr.trans_same h12 (h23.weaken hSp (fun _ h => h))
theorem MemBelowBoundOr.to_memStackOr {bound : Nat} {s s' : SvmState} {W : Ptr → Prop}
    (hHi : bound ≤ STACK_MEM_HI.toNat) (h : MemBelowBoundOr bound s s' W) :
    MemStackOr s s' W := SymExec.MemBelowBoundOr.to_memStackOr h hHi
theorem MemBelowSpOr.read_eq_of_disj {s s' : SvmState} {base sz : Ptr} {W : Ptr → Prop}
    (_hv : SpanValid base sz) (hLo : STACK_MEM_HI.toNat ≤ base.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hDisj : ∀ x, inSpan base sz x → ¬ W x) (h : MemBelowSpOr s s' W) :
    AccMemUnchanged s s' base sz := by
  exact HandlerAuto.MemBelowBoundOr.read_eq_of_disj h (Nat.le_trans hHi hLo) hDisj
/-- Stack-only step with caller-stack preservation (`MemBelowSpOr`). -/
def StepOKB (s s' : SvmState) (k : Nat) : Prop :=
  StackStep s s' k ∧ MemBelowSpOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOKB.refl (s : SvmState) (k : Nat) : StepOKB s s k :=
  ⟨StackStep.refl s k, MemBelowBoundOr.refl _ s _, rfl⟩
theorem StepOKB.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat}
    (h1 : StepOKB s1 s2 k1) (h2 : StepOKB s2 s3 k2) : StepOKB s1 s3 (k1 + k2) :=
  ⟨h1.1.trans h2.1, MemBelowSpOr.trans h1.2.1 h1.1.2 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOKB.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOKB s s' k1) (hle : k1 ≤ k2) :
    StepOKB s s' k2 :=
  ⟨KernelSpecs.stackStep_mono h.1 hle, h.2⟩
theorem StepOKB.weaken {s s' : SvmState} {k : Nat} {W : Ptr → Prop} (h : StepOKB s s' k) :
    MemBelowSpOr s s' W := h.2.1.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)
/-! ### Record-level preservation predicates matching `TypedChainGlobalInvAt` & `AuthFrozen` -/
def DexPres (D D' : Dex) : Prop :=
  D'.magic = D.magic ∧
  D'.quoteMint = D.quoteMint ∧
  D'.vaultPda = D.vaultPda ∧
  D'.vaultBalance = D.vaultBalance ∧
  (DexBucketsConserved D → DexBucketsConserved D')
theorem DexPres.refl (D : Dex) : DexPres D D := ⟨rfl, rfl, rfl, rfl, id⟩
theorem DexPres.trans {D1 D2 D3 : Dex} (h12 : DexPres D1 D2) (h23 : DexPres D2 D3) : DexPres D1 D3 :=
  let ⟨a1, a2, a3, a4, a5⟩ := h12
  let ⟨b1, b2, b3, b4, b5⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5 ∘ a5⟩
def MktPres (M M' : Market) : Prop :=
  M'.magic = M.magic ∧
  M'.dex = M.dex ∧
  M'.status = M.status ∧
  M'.maxFrontBps = M.maxFrontBps ∧
  M'.resolvedNum = M.resolvedNum ∧
  M'.resolvedDen = M.resolvedDen ∧
  mktFrozenFields M' = mktFrozenFields M ∧
  (MktGlobalInv M → MktGlobalInv M')
theorem MktPres.refl (M : Market) : MktPres M M := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
theorem MktPres.trans {M1 M2 M3 : Market} (h12 : MktPres M1 M2) (h23 : MktPres M2 M3) : MktPres M1 M3 :=
  let ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h12
  let ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h23
  ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8 ∘ a8⟩
/-- Sum of `lockedMm` over active leg slots (`active ≠ 0`), matching `TypedChainComposition.legSum`. -/
def activeLockedSum (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j =>
    let L := Leg.read s (legPtrAt p (UInt64.ofNat j))
    if L.active = 0 then 0 else L.lockedMm.toNat).sum
def PflExact (s : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s p).totalLockedMm.toNat = activeLockedSum s p
def PflPres (s s' : SvmState) (p : Ptr) : Prop :=
  (PortfolioHeader.read s' p).magic = (PortfolioHeader.read s p).magic ∧
  (PortfolioHeader.read s' p).dex = (PortfolioHeader.read s p).dex ∧
  (PflExact s p → PflExact s' p)
theorem PflPres.refl (s : SvmState) (p : Ptr) : PflPres s s p := ⟨rfl, rfl, id⟩
theorem PflPres.trans {s1 s2 s3 : SvmState} {p : Ptr} (h12 : PflPres s1 s2 p) (h23 : PflPres s2 s3 p) :
    PflPres s1 s3 p :=
  ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun h => h23.2.2 (h12.2.2 h)⟩
/-- Intermediate per-portfolio initial margin & freshness check (H2b). -/
def PortImOk (s : SvmState) (p slot : Ptr) : Prop :=
  let H := PortfolioHeader.read s p
  H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (legPtrAt p j)
    L.active ≠ 0 → L.side ≠ SIDE_FLAT →
      L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm
private def lockedAt (s : SvmState) (p i : Ptr) : Nat :=
  let leg := Leg.read s (legPtrAt p i)
  if leg.active = 0 then 0 else leg.lockedMm.toNat

theorem activeLockedSum_ge (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8)
    (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) :
    (Leg.read s (legPtrAt p i)).lockedMm.toNat ≤ activeLockedSum s p := by
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt, hAct, ↓reduceIte]
    using TypedArrayAuto.elem_le_natSum (fun j => lockedAt s p (UInt64.ofNat j)) hi
theorem activeLockedSum_upd {s s' : SvmState} {p : Ptr} {i : UInt64} (hi : i.toNat < 8)
    (hOth : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p +
      (if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm.toNat) =
    activeLockedSum s p +
      (if (Leg.read s' (legPtrAt p i)).active = 0 then 0 else (Leg.read s' (legPtrAt p i)).lockedMm.toNat) := by
  simpa only [TypedArrayAuto.natSum_eq_list_sum, activeLockedSum, UInt64.ofNat_toNat, lockedAt] using
    TypedArrayAuto.natSum_update (fun j => lockedAt s p (UInt64.ofNat j)) (fun j => lockedAt s' p (UInt64.ofNat j)) hi
      fun j hj hne => by simp only [lockedAt, hOth (UInt64.ofNat j) (Verify.ofNat_lt8 hj) (ofNat_ne hj hne)]
theorem activeLockedSum_eq_of_unchanged {s s' : SvmState} {p : Ptr}
    (hAll : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    activeLockedSum s' p = activeLockedSum s p :=
  congrArg List.sum (List.map_congr_left fun j hj => by
    rw [hAll (UInt64.ofNat j) (Verify.ofNat_lt8 (List.mem_range.mp hj))])
open TypedArrayAuto

private theorem legLens : StructArrayLens legLayout Leg.read :=
  .ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr

theorem legPtrAt_inSpan_pfl {d m p : Ptr} (pf : PFrame d m p) {j x : UInt64} (hj : j.toNat < 8)
    (hx : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x := by
  exact legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ hx)
/-- Pairwise-disjoint `Dex`, `Market`, and two `Portfolio` accounts. -/
structure QuadFrame (d m pL pS : Ptr) : Prop where
  pfL : PFrame d m pL
  pfS : PFrame d m pS
  disjLS : spansDisjoint pL PflOff.size pS PflOff.size
theorem QuadFrame.swap {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) : QuadFrame d m pS pL :=
  ⟨qf.pfS, qf.pfL, spansDisjoint_symm qf.disjLS⟩
def DexMktWall (d m : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x
def MktPflWall (m p : Ptr) (x : Ptr) : Prop :=
  inSpan m Market.size x ∨ inSpan p PflOff.size x
def TriWall (d m p : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x
/-- Whole 4-account memory footprint for `tradeCore` / `tradeNettedCore`. -/
def QuadWall (d m pL pS : Ptr) (x : Ptr) : Prop :=
  inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x
private theorem QuadWall_symm {d m pL pS : Ptr} : ∀ {x}, QuadWall d m pL pS x → QuadWall d m pS pL x := by
  rintro x (h | h | h | h)
  all_goals simp only [QuadWall, h, true_or, or_true]
private theorem QuadWall.inSpan_to_quadL {d m pL pS : Ptr} {x}
    (h : TriWall d m pL x) :
    QuadWall d m pL pS x := by
  rcases h with h | h | h
  all_goals simp only [QuadWall, h, true_or, or_true]
private theorem PortImOk.of_reads {p slot : Ptr} {s t : SvmState}
    (header : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (legs : ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (h : PortImOk s p slot) : PortImOk t p slot :=
  ⟨header ▸ h.1, fun j hj => legs j hj ▸ h.2 j hj⟩
private theorem PflPres.of_reads {p : Ptr} {s s' : SvmState}
    (hHdr : PortfolioHeader.read s' p = PortfolioHeader.read s p)
    (hLegs : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    PflPres s s' p :=
  ⟨congrArg PortfolioHeader.magic hHdr, congrArg PortfolioHeader.dex hHdr, fun h => by
    simpa only [PflExact, hHdr, activeLockedSum_eq_of_unchanged hLegs] using h⟩
theorem pfl_unchanged_of_memBelowSpOr {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowSpOr s s' (TriWall d m pL)) :
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pS ∧ (∀ slot, PortImOk s pS slot → PortImOk s' pS slot) := by
  have pf := qf.pfS
  have hUnch : AccMemUnchanged s s' pS PflOff.size := by
    refine hMem.read_eq_of_disj pf.vp pf.vp.1 hHi (fun x hx hW => ?_)
    rcases hW with h | h | h
    all_goals exact not_inSpan_of_spansDisjoint (spansDisjoint_symm (by first
      | exact pf.dp | exact pf.mp | exact qf.disjLS)) h hx
  obtain ⟨hHdr, hLegs⟩ := portfolioReads pf.vp hUnch
  exact ⟨hHdr, hLegs, PflPres.of_reads hHdr hLegs, fun _ => PortImOk.of_reads hHdr hLegs⟩
/-! ### 2. Stack-Only Helpers (`StepOKB`) & Margin/Freshness Specs -/
/-- The `svm_symexec` rule shape (`SymFrame` + `StackStep` conjuncts) of a `StepFrame`. -/
private theorem rule_of {W : Ptr → Prop} {k : Nat} {s s' : SvmState} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k :=
  AccountFrameAuto.StepFrame.iff_symFrame.mp f
theorem kernelClock_iff (r : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok r s' ↔ LeanSVM.getClockSlot s = .ok r s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, stackAlloc_ok_iff, require_ok_iff, rawLoadU64_ok_iff, UInt64.add_zero]
theorem getClockSlot_stepB {r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 41) (h : Percolator.Core.Kernels.getClockSlot s = .ok r s') :
    r = s.slot ∧ StepOKB s s' 40 := by
  obtain ⟨u, _, frame, stack, rest⟩ := AgaveAuto.step_getClockSlot (f := pure) hSp.1
    ((bind_ok_iff ..).mpr ⟨r, s', (kernelClock_iff ..).mp h, rfl⟩)
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp rest
  exact ⟨rfl, stack, frame.mem, frame.slotEq⟩
@[local svm_symexec_rule]
private theorem step_kernelClock {α : Type} {k : UInt64 → SolanaM α} {r : α} {s s' : SvmState}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
private theorem findLeg_qrule {s s' : SvmState} {β : Type} {p mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, FirstRes (LegMatch s p mid) 0 v ∧ f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, hv⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, hv, e ▸ h2⟩
private theorem legCloseCapU64_qrule {mData pflData mid : Ptr} {side : UInt8} {r : UInt64} {s s' : SvmState}
    (h : legCloseCapU64 mData pflData mid side s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_qrule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem checkOracleFresh_pure (mData curSlot : UInt64) : PureM (checkOracleFresh mData curSlot) := by
  unfold checkOracleFresh
  exact PureM.bind (PureM.loadU64 _ _) fun _ => PureM.bind (PureM.loadU64 _ _) fun _ => PureM.require _ _
theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (findMktInArrLoop mktArr lpKey i count) := TypedTradeAndLiqSpecs.findMktInArrLoop_pure _ _ _ _
theorem checkAllLegsFreshLoop_stepB {d m p : Ptr} (pf : PFrame d m p)
    (fc cur idx : UInt64) (rl : Bool) {s s' : SvmState}
    (hSp : StackRoom s ((8 - idx.toNat) * if rl then 40 else 24))
    (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    StepOKB s s' ((8 - idx.toNat) * if rl then 40 else 24) ∧
    ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let L := Leg.read s' (legPtrAt p j)
      L.active ≠ 0 → L.side ≠ SIDE_FLAT →
        L.lastRefreshSlot = cur ∧ (rl = true → L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm) :=
  let ⟨frame, visits⟩ := TypedTradeAndLiqSpecs.freshLoop_frame
    (TypedKernelInvPfl.portfolio_frame pf.vp) fc cur idx rl hSp h
  ⟨⟨frame.stack, frame.mem, frame.slotEq⟩, visits⟩
/-! ### 3. Mutating Core Kernel Specs (`DexPres`, `MktPres`, `PflPres`, `MemBelowSpOr`) -/
/-- Exact portfolio credit relative to the dex capital bucket. -/
def PortfolioCreditDelta (d p : Ptr) (s t : SvmState) : Prop :=
  (PortfolioHeader.read t p).capital.toNat + (PortfolioHeader.read t p).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat

theorem PortfolioCreditDelta.trans {d p : Ptr} {s t u : SvmState}
    (a : PortfolioCreditDelta d p s t) (b : PortfolioCreditDelta d p t u) :
    PortfolioCreditDelta d p s u := by
  unfold PortfolioCreditDelta at *
  omega

private theorem portfolio_dex_projection (s : SvmState) (p : Ptr) :
    (PortfolioHeader.read s p).dex = readPubkey s (p + PortfolioHeader.dexOff) := rfl

private theorem capital_load (s : SvmState) (p : Ptr) :
    s.readU64 (p + PortfolioHeader.capitalOff) = (PortfolioHeader.read s p).capital := rfl

/-- Signed credit flow, allowing a capital debit and its fee routing to compose. -/
def TradeCreditFlow (d l r : Ptr) (s t : SvmState) (delta : Int) : Prop :=
  ((PortfolioHeader.read t l).capital.toNat : Int) +
      (PortfolioHeader.read t l).totalLockedMm.toNat +
      (PortfolioHeader.read t r).capital.toNat + (PortfolioHeader.read t r).totalLockedMm.toNat +
      (Dex.read s d).totalCapital.toNat =
    ((PortfolioHeader.read s l).capital.toNat : Int) +
      (PortfolioHeader.read s l).totalLockedMm.toNat +
      (PortfolioHeader.read s r).capital.toNat + (PortfolioHeader.read s r).totalLockedMm.toNat +
      (Dex.read t d).totalCapital.toNat + delta

theorem TradeCreditFlow.trans {d l r : Ptr} {s t u : SvmState} {a b : Int}
    (st : TradeCreditFlow d l r s t a) (tu : TradeCreditFlow d l r t u b) :
    TradeCreditFlow d l r s u (a + b) := by
  unfold TradeCreditFlow at *
  omega

private theorem PortfolioCreditDelta.of_ctx {d m p lp : Ptr} {s u t : SvmState} {M L}
    (c : Ctx s u d m p lp (Dex.read s d) M (PortfolioHeader.read s p) L)
    (h : PortfolioCreditDelta d p u t) : PortfolioCreditDelta d p s t := by
  unfold PortfolioCreditDelta at h ⊢
  rwa [c.rd, c.rh] at h

theorem fronted_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {pos pool total avail ret : UInt64} {s t : SvmState}
    (h : realizeFrontedPnl d m p pos pool total avail s = .ok ret t) :
    PortfolioCreditDelta d p s t := by
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)
  unfold realizeFrontedPnl at h
  ctx_peel h
  split at h
  · generalize (if pos < pool then pos else pool) = fromR at h
    dsimp only at h
    generalize pos - fromR = fromIns at h
    by_cases h1 : fromR > 0
    all_goals by_cases h2 : fromIns > 0
    all_goals
      simp only [h1, h2, ↓reduceIte] at h
      ctx_peel h
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
      unfold PortfolioCreditDelta
      rw [c.rd, c.rh]
      dsimp only
      u64_arith
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl

theorem winner_credit {d m p lp : Ptr} (f : Frame d m p lp)
    {pos ret : UInt64} {s t : SvmState} (room : StackRoom s 8)
    (h : realizeWinnerPnl d m p pos s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)
  unfold realizeWinnerPnl at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
  ctx_peel h
  split at h
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl
  split at h
  · ctx_peel h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    unfold PortfolioCreditDelta
    rw [c.rd, c.rh]
    dsimp only
    u64_arith
  ctx_peel h
  split at h
  · ctx_peel h
    by_cases hb : ((Market.read s m).maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hk
      exact .of_ctx c (fronted_credit f h)
    · exact .of_ctx (c.stackOnly f (mulDiv64_step room hk).2.2.2.1) (fronted_credit f h)
  · exact ((pure_ok_iff ..).mp h).2 ▸ rfl

private theorem rwp_rule {d m p : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (vp : SpanValid p PflOff.size) {posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size), (p, PflOff.size)]) s s' ∧
      StackStep s s' 8 := by
  svm_symexec +split h using [realizeWinnerPnl, realizeFrontedPnl]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
theorem findOrAllocLegSlot_pres {d m p : Ptr} (pf : PFrame d m p)
    (mktKey : Ptr) (mid : UInt64) {slotIdx : UInt64} {s s' : SvmState}
    (h : findOrAllocLegSlot p mktKey mid s = .ok slotIdx s') :
    slotIdx.toNat < 8 ∧ (Leg.read s' (legPtrAt p slotIdx)).active ≠ 0 ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have alloc := TypedKernelInvPfl.allocation_effect pf h
  refine ⟨alloc.bound, alloc.active, alloc.header, alloc.others, ⟨by rw [alloc.header], by rw [alloc.header], ?_⟩,
    fun x hx => alloc.memory x fun hw => hx (.inr hw), alloc.stack, alloc.slot⟩
  have update := activeLockedSum_upd alloc.bound alloc.others
  simp only [alloc.active, ↓reduceIte, alloc.locked] at update
  intro eqPre
  simp only [PflExact, alloc.header] at eqPre ⊢
  split at update
  all_goals simp_all only [UInt64.toNat_zero, Nat.add_zero, Nat.add_right_cancel_iff]

theorem freeLegIfEmpty_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) {s s' : SvmState}
    (h : freeLegIfEmpty p slotIdx s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PflPres s s' p ∧ MemBelowSpOr s s' (inSpan p PflOff.size) ∧
    s'.stackSp = s.stackSp ∧ s'.slot = s.slot := by
  have release := release_effect (pf.leg hi).vl h
  obtain ⟨other, header, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites release.memory)
  refine ⟨dex, mkt, header, other, ⟨by rw [header], by rw [header], fun pre => ?_⟩,
    fun x hx => release.memory x fun hw => hx (.inr (legPtrAt_inSpan_pfl pf hi hw)), release.stack, release.slot⟩
  by_cases empty : releasable (Leg.read s (legPtrAt p slotIdx))
  · have sum := activeLockedSum_upd hi other
    simp only [release.clear empty, empty.1, empty.2.2.2.2, zeroLeg, ↓reduceIte, UInt64.toNat_zero, Nat.add_zero] at sum
    simpa only [PflExact, header, sum] using pre
  · rwa [release.keep empty]
private theorem wos_rule {d m sf r : UInt64} {s s' : SvmState} (h : writeOffShortfall d m sf false s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 0 := by
  unfold writeOffShortfall at h
  split at h
  · exact rule_of (.of_eq ((pure_ok_iff ..).mp h).2 _ _)
  · exact nomatch h
private theorem cap_rule {d m capDeb : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    {s s' : SvmState} (h : capStep d m capDeb s = .ok () s') :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(d, Dex.size), (m, Market.size)]) s s' ∧ StackStep s s' 0 := by
  svm_symexec +split h using [capStep, creditMarketFromLoser]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem writeOff_false_state {d m sf ret : UInt64} {s t : SvmState}
    (h : writeOffShortfall d m sf false s = .ok ret t) : t = s := by
  unfold writeOffShortfall at h
  split at h
  · exact ((pure_ok_iff ..).mp h).2
  · exact nomatch h

private theorem firewall_credit {d m p lp pp loss : Ptr} {s t : SvmState}
    {r : UInt64 × UInt64} (f : Frame d m p lp)
    (h : settleFirewallLoss d m p lp pp loss false s = .ok r t) :
    PortfolioCreditDelta d p s t := by
  let D := Dex.read s d
  let H := PortfolioHeader.read s p
  let L := Leg.read s lp
  let pb := minU loss pp
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D (Market.read s m) H L := .init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨_, c, _, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨_, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨_, _, c, hH3, _, locked⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain rfl := writeOff_false_state hk
  bd
  obtain ⟨_, _, c, enough, hD3, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold PortfolioCreditDelta
  rw [c.rd, c.rh, hD3, hH3, hH2]
  dsimp only
  have fdBound : fd.toNat = min (loss - pb).toNat H.capital.toNat := minU_toNat (loss - pb) H.capital
  have ldBound : ld.toNat = min (loss - pb - fd).toNat L.lockedMm.toNat := minU_toNat (loss - pb - fd) L.lockedMm
  have lockBound : ld.toNat ≤ H.totalLockedMm.toNat := by
    by_cases pos : ld > 0
    · simpa only [hH2] using locked pos
    · simp [u64_eq_zero_of_not_pos pos]
  have fdLe : fd.toNat ≤ (loss - pb).toNat := by omega
  rw [toNat_sub_eq fdLe] at ldBound
  have noWrap : fd.toNat + ld.toNat < 2 ^ 64 := by
    have := (loss - pb).toNat_lt
    omega
  rw [toNat_add_eq noWrap] at enough
  rw [toNat_sub_eq (by omega : fd.toNat ≤ H.capital.toNat), toNat_sub_eq lockBound,
    toNat_sub_eq ((toNat_add_eq noWrap).symm ▸ enough), toNat_add_eq noWrap]
  dsimp only [D, H] at *
  omega

private theorem firewall_frame {d m p : Ptr} (pf : PFrame d m p) {i pp loss : UInt64} (hi : i.toNat < 8)
    {s t : SvmState} {r : UInt64 × UInt64} (h : settleFirewallLoss d m p (legPtrAt p i) pp loss false s = .ok r t) :
    SymExec.SymFrame (TriWall d m p) s t ∧ StackStep s t 0 := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  rw [sfl_eq_model] at h
  svm_symexec +split h using [sflModel, burnStep, freeStep, lockStep, wos_rule, cap_rule]
  all_goals
    unfold TriWall
    exact ⟨hframe.weaken (by svm_wall_sub), hstack⟩

private theorem tail_credit {d m p i cur pp r0 ret : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p i)
  unfold tailK at h
  bdn v mid hk
  have credit := winner_credit f (room.mono (by decide)) hk
  obtain ⟨D2, M2, H2, c2, _, _, _, _⟩ := winner_norm
    (realizeWinnerPnl_spec f pp v s mid rfl rfl rfl rfl (room.mono (by decide)) hk)
  have c := c.trans c2
  have step := (rwp_rule pf.vd pf.vm pf.vp hk (room.mono (by decide))).2
  setL Leg.read_after_set_posPnl
  have available := MathSpecs.StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))
  bdn v4 last hk4
  obtain ⟨_, _, _, _, ctx, lock, _⟩ := syncLegMargins_spec pf hi cur _ last
    c.rd c.rm c.rh c.rl available hk4
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  unfold PortfolioCreditDelta at credit ⊢
  rw [ctx.rd, ctx.rh]
  rw [c2.rd, c2.rh] at credit
  exact (congrArg (fun n => n + (Dex.read s d).totalCapital.toNat) lock.1).trans credit

private theorem fin_credit {d m p i cur k pp r0 ret : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 48)
    (h : finK d m p i cur k pp r0 s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c := Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := legPtrAt p i)
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact .of_ctx c (tail_credit pf hi (StackRoom.of_sp_eq room (storeU64_sp hk)) h)

private theorem portfolio_of_lockMove {d m p i : Ptr} {s t : SvmState} {D M H L}
    (pf : PFrame d m p) (hi : i.toNat < 8) (active : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (ctx : Ctx s t d m p (legPtrAt p i) D M H L)
    (move : LockMove (PortfolioHeader.read s p) H (Leg.read s (legPtrAt p i)) L) :
    PflPres s t p ∧ (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
      ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have ids := move.identity
  simp only [Prod.mk.injEq] at ids
  have other (j : Ptr) (hj : j.toNat < 8) (ne : j ≠ i) := Ctx.other_leg pf hi hj ne.symm ctx
  refine ⟨⟨ctx.rh ▸ ids.1, ctx.rh ▸ ids.2.1, fun (eq : (PortfolioHeader.read s p).totalLockedMm.toNat = _) => ?_⟩,
    (congrArg Leg.active ctx.rl).trans ids.2.2, other⟩
  have sum := activeLockedSum_upd hi other
  simp only [ctx.rl, ids.2.2, active, ↓reduceIte] at sum
  have := move.balance (eq ▸ activeLockedSum_ge s p hi active)
  simp only [PflExact, ctx.rh]
  omega

theorem settleAndRefreshLeg_frame {d m p slotIdx curSlot : Ptr} {s s' : SvmState} {rr : UInt64}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    AccountFrameAuto.StepFrame (TriWall d m p) 56 s s' := by
  obtain ⟨vd, vm, vp, -⟩ := id pf
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  unfold settleAndRefreshLeg at h
  svm_symexec +split h using [mulDiv64Sat, ceilSat_frame, creditSatGain, firewall_frame,
    rwp_rule, syncLegMargins_frame]
  all_goals
    unfold TriWall
    svm_step_compose
    all_goals exact fun _ => id

theorem settleAndRefreshLeg_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (curSlot : UInt64) {s s' : SvmState} {rr : UInt64}
    (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 56)
    (h : settleAndRefreshLeg d m p slotIdx curSlot false s = .ok rr s') :
    DexPres (Dex.read s d) (Dex.read s' d) ∧
    MktPres (Market.read s m) (Market.read s' m) ∧
    PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (TriWall d m p) ∧
    StackStep s s' 56 ∧ s'.slot = s.slot := by
  obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, buckets, vault, _, _, move, market⟩, noLoss⟩ :=
    settleAndRefreshLeg_core pf hi curSlot false s s' rr rfl rfl rfl rfl hSp loss winner h
  obtain ⟨magic, mint, pda, mmagic, dex, front, num, den, frozen⟩ :=
    (by simpa only [settlementKeys, Prod.mk.injEq] using market.keys)
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct ctx move
  have stable := market.status (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
  have fr := settleAndRefreshLeg_frame pf hi hSp h
  refine ⟨ctx.rd ▸ ⟨magic, mint, pda, vault, fun eq => buckets.trans (eq.trans (congrArg UInt64.toNat vault).symm)⟩,
    ctx.rm ▸ ⟨mmagic, dex, stable, front, num, den, frozen, market.inv⟩, pfl, active, other,
    fr.mem, fr.stack, fr.slotEq⟩
/-- Non-bankrupt bilateral settlement conserves portfolio credit exactly. -/
theorem settleAndRefreshLeg_credit {d m p : Ptr} (pf : PFrame d m p)
    {i cur ret : UInt64} {s t : SvmState} (hi : i.toNat < 8) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur false s = .ok ret t) : PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  let L := Leg.read s (legPtrAt p i)
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) L := .init
  obtain ⟨hSF, _⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [hc, ↓reduceIte] at h
    ctx_peel h
    have denom : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else
      Market.kShortOff) = kS at h
    by_cases hg : kS > L.entryK
    · simp only [hg, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, step⟩ := mulDiv64Sat_spec denom (room.mono (by decide)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨_, stack, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      exact .of_ctx (c.trans cB) (fin_credit pf hi
        (MathSpecs.StackStep.room_after room (StackStep.of_sp step.1 stack)) h)
    · simp only [hg, ↓reduceIte] at h
      by_cases hl : L.entryK > kS
      · simp only [hl, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨_, step⟩ := mulDiv64CeilSat_spec denom (room.mono (by decide)) hk1
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        have lossCredit := PortfolioCreditDelta.of_ctx c (firewall_credit f hk2)
        obtain ⟨_, _, noLoss, _, _, _, _, _, cB, _⟩ :=
          settleFirewallLoss_spec f L.posPnl loss false _ sB x c.rd c.rm c.rh c.rl hk2
        have zero : x.snd = 0 := Classical.byContradiction fun ne => Bool.false_ne_true (noLoss ne)
        simp only [zero, UInt64.lt_irrefl, ↓reduceIte] at h
        exact lossCredit.trans (fin_credit pf hi
          (MathSpecs.StackStep.room_after room (StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2))) h)
      · simp only [hl, ↓reduceIte] at h
        exact fin_credit pf hi (room.mono (by decide)) h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    exact tail_credit pf hi (room.mono (by decide)) h

private theorem rawLeg_credit {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : TypedKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    PortfolioCreditDelta d p s t := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := .init
  cases side
  all_goals
    simp only [TypedKernelInvPfl.rawLegOp, debitLegRaw, creditLegRaw] at run
    have h := run
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → TypedKernelInvPfl.addU64AtErr_sp,
            → TypedKernelInvPfl.subU64At_sp])) h
      unfold PortfolioCreditDelta
      rw [finish.rd, finish.rh]
      exact congrArg (fun n => n + (Dex.read s d).totalCapital.toNat) lock.1

private theorem rawLeg_pres {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}
    (pf : PFrame d m p) (hi : i.toNat < 8) (hAct : (Leg.read s (legPtrAt p i)).active ≠ 0) (room : StackRoom s 40)
    (run : TypedKernelInvPfl.rawLegOp m p i raw cur side s = .ok () t) :
    Dex.read t d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read t m) ∧ PflPres s t p ∧
    (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s t (MktPflWall m p) ∧ StackStep s t 40 ∧ t.slot = s.slot := by
  obtain ⟨_, _, _, c, move⟩ := TypedKernelInvPfl.rawLeg_effect pf hi room run
  have frame := TypedKernelInvPfl.rawLeg_frame pf hi room run
  have ⟨pfl, active, other⟩ := portfolio_of_lockMove pf hi hAct c move
  exact ⟨c.rd, c.rm ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩, pfl, active, other, frame.mem, frame.stack, frame.slotEq⟩
theorem creditLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (targetSide : UInt8) (rawAdd curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slotIdx targetSide rawAdd curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := some targetSide) pf hi hAct hSp h
theorem debitLegRaw_pres {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx : UInt64} (hi : slotIdx.toNat < 8) (rawSub curSlot : UInt64)
    {s s' : SvmState} (hAct : (Leg.read s (legPtrAt p slotIdx)).active ≠ 0) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slotIdx rawSub curSlot s = .ok () s') :
    Dex.read s' d = Dex.read s d ∧ MktPres (Market.read s m) (Market.read s' m) ∧ PflPres s s' p ∧
    (Leg.read s' (legPtrAt p slotIdx)).active = (Leg.read s (legPtrAt p slotIdx)).active ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemBelowSpOr s s' (MktPflWall m p) ∧
    StackStep s s' 40 ∧ s'.slot = s.slot :=
  rawLeg_pres (side := none) pf hi hAct hSp h
/-! ### 4. Composite Core Kernels (`bilateralReduceCore`, `tradeCore`, `tradeNettedCore`) & H2b Netted IM -/
theorem MemBelowBoundOr.quad_unchanged {d m pL pS : Ptr} (qf : QuadFrame d m pL pS)
    {bound : Nat} {s s' : SvmState} (hHi : bound ≤ STACK_MEM_HI.toNat)
    (h : MemBelowBoundOr bound s s' (fun _ => False)) :
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' pL = PortfolioHeader.read s pL ∧
    PortfolioHeader.read s' pS = PortfolioHeader.read s pS ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pL j) = Leg.read s (legPtrAt pL j)) ∧
    (∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt pS j) = Leg.read s (legPtrAt pS j)) ∧
    PflPres s s' pL ∧ PflPres s s' pS := by
  have hm := MemBelowBoundOr.to_memStackOr hHi h
  have clean {base width : Ptr} (hv : SpanValid base width) : AccMemUnchanged s s' base width :=
    hm.accMemUnchanged hv (fun _ _ => id)
  have hD := Dex.read_eq_of_mem_agree qf.pfL.vd (clean qf.pfL.vd)
  have hM := Market.read_eq_of_mem_agree qf.pfL.vm (clean qf.pfL.vm)
  obtain ⟨hHL, hLL⟩ := portfolioReads qf.pfL.vp (clean qf.pfL.vp)
  obtain ⟨hHS, hLS⟩ := portfolioReads qf.pfS.vp (clean qf.pfS.vp)
  exact ⟨hD, hM, hHL, hHS, hLL, hLS, PflPres.of_reads hHL hLL, PflPres.of_reads hHS hLS⟩
/-- Every active leg of `p` stays active from `s` to `s'`. -/
private def LegsActKeep (p : Ptr) (s s' : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 →
    (Leg.read s' (legPtrAt p j)).active ≠ 0
private theorem LegsActKeep.of_eq {p : Ptr} {s s' : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hA => by rwa [h j hj]
private theorem LegsActKeep.of_slot {p : Ptr} {s s' : SvmState} {i : UInt64}
    (hA : (Leg.read s' (legPtrAt p i)).active ≠ 0 ∨
      (Leg.read s' (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hO : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    LegsActKeep p s s' := fun j hj hAct => by
  by_cases hji : j = i
  · subst hji
    exact hA.elim id fun hEq => hEq ▸ hAct
  · rwa [hO j hj hji]
/-- The accounts of a trade core run. The portfolios are indexed by `Bool` so that step rules can
name the portfolio they leave untouched. -/
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
/-- The four accounts of `Q` are pairwise disjoint. -/
private abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
/-- The memory footprint of `Q`. -/
private abbrev Quad.W (Q : Quad) : Ptr → Prop := QuadWall Q.d Q.m (Q.p true) (Q.p false)
/-- Account-level effect of a run on a `Quad`, with a descending stack pointer. -/
private structure QR (Q : Quad) (s s' : SvmState) : Prop where
  dex : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)
  mkt : MktPres (Market.read s Q.m) (Market.read s' Q.m)
  pl : PflPres s s' (Q.p true)
  ps : PflPres s s' (Q.p false)
  descends : s'.stackSp.toNat ≤ s.stackSp.toNat
  badDebt : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
    (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid
/-- Every active leg of both portfolios stays active. -/
private def AK (Q : Quad) (s s' : SvmState) : Prop := ∀ b, LegsActKeep (Q.p b) s s'
section QuadRel
variable {Q : Quad} {s s' t : SvmState} {k : Nat} {b : Bool} {i cur : UInt64}
private theorem QuadFrame.pfb (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
private theorem QR.refl (Q : Quad) (s : SvmState) : QR Q s s :=
  ⟨DexPres.refl _, MktPres.refl _, PflPres.refl _ _, PflPres.refl _ _, Nat.le_refl _, rfl, rfl⟩
private theorem QR.trans (q1 : QR Q s t) (q2 : QR Q t s') : QR Q s s' :=
  ⟨q1.dex.trans q2.dex, q1.mkt.trans q2.mkt, q1.pl.trans q2.pl, q1.ps.trans q2.ps,
    Nat.le_trans q2.descends q1.descends, q2.badDebt.1.trans q1.badDebt.1, q2.badDebt.2.trans q1.badDebt.2⟩
private theorem AK.refl (Q : Quad) (s : SvmState) : AK Q s s := fun _ _ _ h => h
private theorem AK.trans (q1 : AK Q s t) (q2 : AK Q t s') : AK Q s s' :=
  fun b j hj h => q2 b j hj (q1 b j hj h)
/-- A stack-only step after a run from `s0` (itself reached from `e`) leaves the run's effect unchanged. -/
private theorem QR.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : QR Q s0 s' :=
  have ⟨hD, hM, _, _, _, _, hPL, hPS⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  q.trans ⟨hD ▸ DexPres.refl _, hM ▸ MktPres.refl _, hPL, hPS, hF.spLe, hM ▸ ⟨rfl, rfl⟩⟩
private theorem AK.glue (qf : Q.QF) {e s0 : SvmState} (hHi : e.stackSp.toNat ≤ STACK_MEM_HI.toNat) (qe : QR Q e s0)
    (q : QR Q s0 s) (a : AK Q s0 s) (hF : SymExec.SymFrame (fun _ => False) s s') : AK Q s0 s' :=
  have ⟨_, _, _, _, hLL, hLS, _, _⟩ :=
    MemBelowBoundOr.quad_unchanged qf (Nat.le_trans q.descends (Nat.le_trans qe.descends hHi)) hF.mem
  a.trans fun b => b.casesOn (.of_eq hLS) (.of_eq hLL)
private theorem AK.act {b : Bool} {i : UInt64} (h : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hi : i.toNat < 8)
    (a : AK Q s s') : (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0 :=
  a b i hi h
/-- Lift a step confined to `d`, `m` and portfolio `b` to the quad. The other portfolio is untouched. -/
private theorem QR.lift (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d))
    (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m)) (hP : PflPres s s' (Q.p b))
    (hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid)
    (hMem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b))) (hSt : StackStep s s' k) (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot := by
  cases b
  · have ⟨_, hL, hPL, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ h => QuadWall_symm (QuadWall.inSpan_to_quadL h), hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hPL, hP, hSt.2, hBD⟩, fun hA c => c.casesOn hA (.of_eq hL), hIm⟩
  · have ⟨_, hS, hPS, hIm⟩ := pfl_unchanged_of_memBelowSpOr qf hHi hMem
    exact ⟨⟨hMem.weaken (Nat.le_refl _) fun _ => QuadWall.inSpan_to_quadL, hSt.2, hSl⟩,
      hSt, ⟨hD, hM, hP, hPS, hSt.2, hBD⟩, fun hA c => c.casesOn (.of_eq hS) hA, hIm⟩
/-- Lift a step writing only portfolio `b`'s account. -/
private theorem QR.liftP (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hP : PflPres s s' (Q.p b))
    (hMem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) (stack : StackStep s s' 0)
    (hSl : s'.slot = s.slot) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      (LegsActKeep (Q.p b) s s' → AK Q s s') ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot :=
  have pf := qf.pfb b
  have hD := Dex.read_eq_of_mem_agree pf.vd (hMem.read_eq_of_disj pf.vd pf.vd.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have hM := Market.read_eq_of_mem_agree pf.vm (hMem.read_eq_of_disj pf.vm pf.vm.1 hHi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm)
  QR.lift qf b hHi (hD ▸ DexPres.refl _) (hM ▸ MktPres.refl _) hP (hM ▸ ⟨rfl, rfl⟩)
    (hMem.weaken (Nat.le_refl _) fun _ h => Or.inr (Or.inr h)) stack hSl
private theorem flow_lift (qf : Q.QF) (b : Bool)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (credit : PortfolioCreditDelta Q.d (Q.p b) s s')
    (mem : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b))) :
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have other : PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
    cases b
    · exact (pfl_unchanged_of_memBelowSpOr qf.swap hHi mem).1
    · exact (pfl_unchanged_of_memBelowSpOr qf hHi mem).1
  unfold PortfolioCreditDelta at credit
  unfold TradeCreditFlow
  cases b
  all_goals
    simp only [Bool.not_false, Bool.not_true] at other
    rw [other]
    omega

private theorem credit_of_header (pf : PFrame Q.d Q.m (Q.p b))
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (header : PortfolioHeader.read s' (Q.p b) = PortfolioHeader.read s (Q.p b))
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) :
    PortfolioCreditDelta Q.d (Q.p b) s s' := by
  have dex := Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hi
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  unfold PortfolioCreditDelta
  rw [header, dex]

private theorem flow_stack (qf : Q.QF) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') :
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  obtain ⟨hd, _, hl, hr, _⟩ := MemBelowBoundOr.quad_unchanged qf hi f.mem
  unfold TradeCreditFlow
  rw [hd, hl, hr]
  omega

/-! #### `svm_symexec` rules for the kernels called by `tradeCore` -/
private theorem postAdl_qrule {q oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : postAdlRawAddU64 q oi raw s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem marginReq_qrule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : computeMarginReq eff mark bps s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem sideCap_qrule {oi rM rL q r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : sideCapAndRedU64 oi rM rL q s = .ok r s') : SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem requireIm_qrule {fc : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 ∧ PortImOk s' (Q.p b) cur :=
  have ⟨hFresh, hTot⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, hAll⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1, hTot, fun j hj hAct hSide =>
    ⟨(hAll j (Nat.zero_le _) hj hAct hSide).1, (hAll j (Nat.zero_le _) hj hAct hSide).2 rfl⟩⟩
private theorem oracle_qrule {β : Type} {mk : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
/-- The optional oracle check before a join point is pure: skip it. -/
private theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_qrule h | exact h
private theorem settle_flow {rr : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 56 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok rr s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 56 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    obtain ⟨loss, winner⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge Q.d Q.m (Q.p b) i false
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, market⟩, noLoss⟩ :=
      settleAndRefreshLeg_core (qf.pfb b) hi cur false s s' rr rfl rfl rfl rfl ⟨lo, high⟩ loss winner run
    obtain ⟨sf, hsf, hb, hc⟩ := market.badDebt
    have hz : sf = 0 := hsf (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
    rw [ctx.rm, hb, hc, hz, minU_zero_left, UInt64.sub_zero, UInt64.add_zero]
    exact ⟨rfl, rfl⟩
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := settleAndRefreshLeg_pres (qf.pfb b) hi cur active ⟨lo, high⟩ run
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b high hD hM hP hBD hMem hSt hSl
  ⟨⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩,
    flow_lift qf b high (settleAndRefreshLeg_credit (qf.pfb b) hi ⟨lo, high⟩ run)
      (settleAndRefreshLeg_frame (qf.pfb b) hi ⟨lo, high⟩ run).mem⟩

private theorem rawLeg_flow {side : Option UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : TypedKernelInvPfl.rawLegOp Q.m (Q.p b) i raw cur side s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (qf.pfb b) hi ⟨lo, high⟩ run
    rw [c.rm]
    exact ⟨rfl, rfl⟩
  have ⟨hD, hM, hP, hA, hO, hMem, hSt, hSl⟩ := rawLeg_pres (qf.pfb b) hi active ⟨lo, high⟩ run
  have ⟨f, st, q, ak, _⟩ := QR.lift qf b high (hD ▸ DexPres.refl _) hM hP hBD
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr) hSt hSl
  ⟨⟨f, st, q, ak (.of_slot (.inr hA) hO)⟩, flow_lift qf b high (rawLeg_credit (qf.pfb b) hi ⟨lo, high⟩ run)
    (hMem.weaken (Nat.le_refl _) fun _ => Or.inr)⟩

private theorem credit_flow {side : UInt8} {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  rawLeg_flow (side := some side) qf hi active lo high run

private theorem debit_flow {raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (active : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (lo : 40 ≤ s.stackSp.toNat)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 40 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  rawLeg_flow (side := none) qf hi active lo high run

private theorem alloc_flow {key : Ptr} {mid : UInt64} (qf : Q.QF)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' ∧
      i.toNat < 8 ∧ (Leg.read s' (legPtrAt (Q.p b) i)).active ≠ 0) ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have ⟨hi, hA, hdr, hO, hP, hMem, hSp, hSl⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid run
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b high hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨⟨f, st, q, ak (.of_slot (.inl hA) hO), hi, hA⟩, flow_lift qf b high
    (credit_of_header (qf.pfb b) high hdr hMem) (hMem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr)⟩

private theorem free_flow (qf : Q.QF) (hi : i.toNat < 8)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧
      ∀ slot, PortImOk s (Q.p !b) slot → PortImOk s' (Q.p !b) slot) ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 :=
  have ⟨_, _, hdr, _, hP, hMem, hSp, hSl⟩ := freeLegIfEmpty_pres (qf.pfb b) hi run
  have ⟨f, st, q, _, hIm⟩ := QR.liftP qf b high hP hMem (PeelFrameAuto.StackStep.of_sp_eq 0 hSp) hSl
  ⟨⟨f, st, q, hIm⟩, flow_lift qf b high
    (credit_of_header (qf.pfb b) high hdr hMem) (hMem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inr)⟩

end QuadRel
open Lean Elab Tactic Meta in
elab "flow_close" : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  let mut emptyFrames : Array Ident := #[]
  for decl in (← getLCtx).decls.toList.filterMap id do
    let ty ← whnf decl.type
    let h := mkIdent decl.userName
    if ty.isAppOfArity ``QR 3 then evalTactic (← `(tactic| have bound := ($h).descends))
    if ty.isAppOfArity ``SymExec.SymFrame 3 then
      evalTactic (← `(tactic| have bound := ($h).spLe))
      if ← isDefEq ty.getAppArgs[0]! empty then emptyFrames := emptyFrames.push h
  for h in emptyFrames do
    evalTactic (← `(tactic| (
      have credit := flow_stack (by with_reducible assumption) (by omega) $h
      obtain ⟨hd, hm, hl, hr, _⟩ := MemBelowBoundOr.quad_unchanged
        (by with_reducible assumption) (by omega) ($h).mem)))
  let context := (← getLCtx).decls.toList.filterMap id
  let isReadEq (ty : Expr) := match ty.eq? with
    | some (t, _, _) => t.isConstOf ``PortfolioHeader || t.isConstOf ``Dex | none => false
  let reads := context.filterMap fun d => if isReadEq d.type then some ⟨mkIdent d.userName⟩ else none
  let flows := context.filter fun d => d.type.isAppOf ``TradeCreditFlow
  let amounts := context.filter fun d =>
    d.type.isConstOf ``UInt64 && flows.any fun f => f.type.getAppArgs[5]!.containsFVar d.fvarId
  for d in context do
    if ← isProp d.type then
      let ty := d.type
      let isExec := match ty.eq? with
        | some (t, _, _) => t.isAppOf ``SvmStep || t.isConstOf ``SvmState | none => false
      let keep := !isExec && (isReadEq ty || ty.isAppOf ``TradeCreditFlow ||
        (ty.find? fun e => e.isConstOf ``PortfolioHeader.capital || e.isConstOf ``PortfolioHeader.capitalOff).isSome ||
        amounts.any fun a => ty.containsFVar a.fvarId)
      unless keep do evalTactic (← `(tactic| try clear $(mkIdent d.userName)))
  evalTactic (← `(tactic| (
    unfold TradeCreditFlow at *
    try simp only [capital_load, Bool.not_true, Bool.not_false, $[$(reads.toArray):term],*] at *
    all_goals first | omega | u64_arith)))

/-- Close `QR Q s t` / `AK Q s t` by chaining the step facts and stack-only frames back from `t` to `s`. -/
local macro "quad_chain" : tactic => `(tactic| repeat first
  | exact QR.refl _ _
  | exact AK.refl _ _
  | refine QR.trans ?_ (by with_reducible assumption)
  | refine AK.trans ?_ (by with_reducible assumption)
  | refine QR.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_
      (by with_reducible assumption)
  | refine AK.glue (by with_reducible assumption) (by with_reducible assumption) ?_ ?_ ?_
      (by with_reducible assumption))
section QuadRules2
variable {Q : Quad} {s s' t x : SvmState} {b : Bool} {c : UInt64}
/-- Lift a step writing only `Dex` and `Market`. -/
private theorem QR.liftDM {k : Nat} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hD : DexPres (Dex.read s Q.d) (Dex.read s' Q.d)) (hM : MktPres (Market.read s Q.m) (Market.read s' Q.m))
    (hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid)
    (writes : AccountFrameAuto.StepFrame (DexMktWall Q.d Q.m) k s s') :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  have tri (c : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p c)) :=
    MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) writes.mem
  have ⟨_, hL, hP, _⟩ := pfl_unchanged_of_memBelowSpOr qf.swap hHi (tri false)
  have ⟨f, st, q, ak, _⟩ := QR.lift qf true hHi hD hM hP hBD (tri true) writes.stack writes.slotEq
  ⟨f, st, q, ak (.of_eq hL)⟩
private theorem QR.capital (qf : Q.QF)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : AccountFrameAuto.StepFrame (SymExec.WSpan (Q.p b + PortfolioHeader.capitalOff) 8) 0 s s')
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s' := by
  have pf := qf.pfb b
  have legRead (j : UInt64) (hj : j.toNat < 8) :=
    legLens.readElem_eq_of_hdr_structWrites pf.vp hj (by decide) writes
  simp only [legLayout_ptr] at legRead
  have fits := frame.to_region pf.vp (by decide)
  have ⟨f, st, q, ak, _⟩ := QR.liftP qf b hHi ⟨by rw [read], by rw [read], fun hex => by
      simpa only [PflExact, read, activeLockedSum_eq_of_unchanged legRead] using hex⟩
    (MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim) fits.mem)
    frame.stack frame.slotEq
  exact ⟨f, st, q, ak (.of_eq legRead)⟩
private theorem capital_other (qf : Q.QF)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) :
    PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  have tri := mem.weaken (Nat.le_refl _) (W2 := TriWall Q.d Q.m (Q.p b))
    fun _ => Or.inr ∘ Or.inr
  cases b
  · exact (pfl_unchanged_of_memBelowSpOr qf.swap high tri).1
  · exact (pfl_unchanged_of_memBelowSpOr qf high tri).1

private theorem capital_flow (qf : Q.QF)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hdr : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size)) :
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s'
      ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) := by
  have pf := qf.pfb b
  have dex := Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 high
    fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm)
  have other := capital_other qf high mem
  unfold TradeCreditFlow
  cases b
  all_goals
    simp only [Bool.not_false, Bool.not_true] at other
    rw [dex, hdr, other]
    dsimp only
    omega

private theorem capUpdate_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (read : PortfolioHeader.read s' (Q.p b) = { PortfolioHeader.read s (Q.p b) with capital := c })
    (writes : StructMemWrites (Q.p b) [⟨PortfolioHeader.capitalOff, 8⟩] s s')
    (frame : AccountFrameAuto.StepFrame (SymExec.WSpan (Q.p b + PortfolioHeader.capitalOff) 8) 0 s s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s'
        ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) ∧
      PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) :=
  have mem : MemBelowSpOr s s' (inSpan (Q.p b) PflOff.size) :=
    MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim)
      (frame.to_region (qf.pfb b).vp (by decide)).mem
  ⟨QR.capital qf read writes frame high, capital_flow qf high read mem, capital_other qf high mem⟩

private theorem setCap_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s'
        ((c.toNat : Int) - (PortfolioHeader.read s (Q.p b)).capital.toNat) ∧
      PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨read, writes⟩ := PortfolioHeader.read_after_set_capital _ _ _ _
    ((qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)) run
  exact capUpdate_flow qf high read writes (.of_storeU64 run)

private theorem debitCapital_flow {old fee : UInt64} (qf : Q.QF)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (same : old = (PortfolioHeader.read s (Q.p b)).capital)
    (enough : fee.toNat ≤ old.toNat)
    (run : PortfolioHeader.set_capital (Q.p b) (old - fee) s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' (-(fee.toNat : Int)) ∧
      PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨base, credit, other⟩ := setCap_flow qf high run
  unfold TradeCreditFlow at credit ⊢
  rw [toNat_sub_eq enough, ← same] at credit
  exact ⟨base, by omega, other⟩

private theorem addCap_flow {r : UInt64} (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' c.toNat ∧
      PortfolioHeader.read s' (Q.p !b) = PortfolioHeader.read s (Q.p !b) := by
  obtain ⟨read, _, _, bound, writes⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _
    ((qf.pfb b).vp.mono (show PortfolioHeader.size.toNat ≤ PflOff.size.toNat by decide)) run
  obtain ⟨base, credit, other⟩ := capUpdate_flow qf high read writes (.of_addU64AtErr run)
  rw [toNat_add_eq bound] at credit
  refine ⟨base, ?_, other⟩
  unfold TradeCreditFlow at credit ⊢
  omega

def InPremiumBand (cap p : UInt64) : Prop :=
  PREM_ZERO.toNat - cap.toNat ≤ p.toNat ∧ p.toNat ≤ PREM_ZERO.toNat + cap.toNat

private theorem blend_in_band {cap cur sample w : UInt64} (hc : InPremiumBand cap cur)
    (hs : InPremiumBand cap sample) (hw : w.toNat ≤ POS_SCALE.toNat) :
    InPremiumBand cap (blendPremium cur sample w) := by
  have step (d : UInt64) : (d * w / POS_SCALE).toNat ≤ d.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul]
    apply Nat.div_le_of_le_mul
    exact Nat.le_trans (Nat.mod_le ..) (by
      simpa only [Nat.mul_comm POS_SCALE.toNat] using Nat.mul_le_mul_left d.toNat hw)
  unfold InPremiumBand at *
  unfold blendPremium
  split
  · have h := UInt64.le_iff_toNat_le.mp ‹cur ≤ sample›
    have bound := step (sample - cur)
    rw [toNat_sub_eq h] at bound
    have := sample.toNat_lt
    rw [toNat_add_eq (by omega)]
    omega
  · have h : sample.toNat ≤ cur.toNat := by
      simp only [UInt64.le_iff_toNat_le] at *
      omega
    have bound := step (cur - sample)
    rw [toNat_sub_eq h] at bound
    rw [toNat_sub_eq (by omega)]
    omega

private theorem sample_in_band (up : Prop) [Decidable up] (raw cap : UInt64) (hc : cap.toNat ≤ 150000) :
    let mag := if raw < cap then raw else cap
    InPremiumBand cap (if up then PREM_ZERO + mag else PREM_ZERO - mag) := by
  have hz : PREM_ZERO.toNat = 2 ^ 62 := rfl
  unfold InPremiumBand
  dsimp only
  split
  all_goals split
  all_goals u64_arith

private theorem fill_in_band (up : Bool) (move raw stored w : UInt64)
    (hm : move.toNat ≤ 1500) (hp : stored = 0 ∨ InPremiumBand (move * 100) stored) :
    InPremiumBand (move * 100) (fillPremium up stored (move * 100) raw w) := by
  refine blend_in_band ?_ (sample_in_band _ _ _ (by svm_u64_arith)) ?_
  · split
    · unfold InPremiumBand
      omega
    · exact hp.resolve_left (by simpa only [beq_iff_eq] using ‹¬ (stored == 0) = true›)
  · have : MAX_PREM_WEIGHT_E6.toNat = 250000 := rfl
    have : POS_SCALE.toNat = 1000000 := rfl
    split
    all_goals u64_arith

private theorem premium_write_cases {m qty px mark oi : UInt64} {s t : SvmState}
    (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let cap := pre.maxMoveBps * 100
    t = s ∨ ∃ v, Market.set_premiumEwma m v s = .ok () t ∧ (pre.maxMoveBps.toNat ≤ 1500 →
      (pre.premiumEwma = 0 ∨ InPremiumBand cap pre.premiumEwma) → InPremiumBand cap v) := by
  unfold updatePremiumEwma at run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.fundingCfgOff) run
  split at run
  · exact Or.inl ((pure_ok_iff ..).mp run).2
  replace run := SymExec.step_loadU64 (p := m) (o := Market.maxMoveBpsOff) run
  replace run := SymExec.step_loadU64 (p := m) (o := Market.premiumEwmaOff) run
  exact Or.inr ⟨_, run, fill_in_band _ _ _ _ _⟩

/-- Every accounting field is framed. The only possible write preserves the market's birth band. -/
theorem updatePremiumEwma_frame_and_bound {m qty px mark oi : UInt64} {s t : SvmState}
    (hv : SpanValid m Market.size) (run : updatePremiumEwma m qty px mark oi s = .ok () t) :
    let pre := Market.read s m
    let post := Market.read t m
    let cap := pre.maxMoveBps * 100
    post = { pre with premiumEwma := post.premiumEwma } ∧
      StructMemWrites m [⟨Market.premiumEwmaOff, 8⟩] s t ∧
      (pre.maxMoveBps.toNat ≤ 1500 → InPremiumBand cap pre.premiumEwma → InPremiumBand cap post.premiumEwma) := by
  rcases premium_write_cases run with rfl | ⟨v, store, bounds⟩
  · exact ⟨rfl, StructMemWrites.refl _ _ _, fun _ => id⟩
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ hv store
  dsimp only
  rw [read]
  exact ⟨rfl, writes, fun hm hp => bounds hm (Or.inr hp)⟩

private theorem market_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan Q.m Market.size)) :
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have dex := Dex.read_eq_of_mem_agree qf.pfL.vd
    (mem.read_eq_of_disj qf.pfL.vd qf.pfL.vd.1 high
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm qf.pfL.dm) hx hm)
  have tri (b : Bool) : MemBelowSpOr s s' (TriWall Q.d Q.m (Q.p b)) :=
    mem.weaken (Nat.le_refl _) fun _ => Or.inr ∘ Or.inl
  have left := (pfl_unchanged_of_memBelowSpOr qf.swap high (tri false)).1
  have right := (pfl_unchanged_of_memBelowSpOr qf high (tri true)).1
  unfold TradeCreditFlow
  rw [dex, left, right]
  omega

private theorem premium_flow {qty px mark oi : UInt64} (qf : Q.QF)
    (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : updatePremiumEwma Q.m qty px mark oi s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  rcases premium_write_cases run with rfl | ⟨v, store, _⟩
  · refine ⟨QR.liftDM qf high (DexPres.refl _) (MktPres.refl _) ⟨rfl, rfl⟩ (.of_eq rfl _ _), ?_⟩
    unfold TradeCreditFlow
    omega
  have vm := qf.pfL.vm
  obtain ⟨read, writes⟩ := Market.read_after_set_premiumEwma _ _ _ _ vm store
  have dex := Dex.read_eq_of_structMemWrites qf.pfL.vd vm (fit1 (by decide)) qf.pfL.dm writes
  have frame := (AccountFrameAuto.StepFrame.of_storeU64 store).to_region vm (by decide)
  exact ⟨QR.liftDM qf high (dex ▸ DexPres.refl _) (read ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩)
      (read ▸ ⟨rfl, rfl⟩) (frame.weaken fun _ h => Or.inr (h.elim id False.elim)),
    market_flow qf high (MemBelowBoundOr.weaken (Nat.le_refl _) (fun _ h => h.elim id False.elim) frame.mem)⟩

private theorem fee_flow (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : creditTradeFee Q.d Q.m c s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 0 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' c.toNat := by
  obtain ⟨vd, vm, vl, dm, dl, ml⟩ := qf.pfL
  have vr := qf.pfS.vp
  have dr := qf.pfS.dp
  have mr := qf.pfS.mp
  unfold creditTradeFee at run
  svm_symexec run 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have drewards : (Dex.read s₂ Q.d).totalRewards = (Dex.read s Q.d).totalRewards := by svm_pres_close
  have enough : c.toNat ≤ (Dex.read s Q.d).totalCapital.toNat := hsub
  have noWrap : (Dex.read s Q.d).totalRewards.toNat + c.toNat < 2 ^ 64 := by rwa [← drewards]
  have read : Dex.read s' Q.d = { Dex.read s Q.d with
      totalCapital := (Dex.read s Q.d).totalCapital - c, totalRewards := (Dex.read s₂ Q.d).totalRewards + c } := by
    svm_struct_update
  have hd : DexPres (Dex.read s Q.d) (Dex.read s' Q.d) := by
    rw [read, drewards]
    refine ⟨rfl, rfl, rfl, rfl, fun inv => ?_⟩
    unfold DexBucketsConserved at inv ⊢
    dsimp only
    rw [u64_sub_toNat enough, u64_add_toNat noWrap]
    omega
  have hm : MktPres (Market.read s Q.m) (Market.read s' Q.m) := by
    rw [show Market.read s' Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
  have hBD : (Market.read s' Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s' Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    rw [show Market.read s' Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl⟩
  have left : PortfolioHeader.read s' (Q.p true) = PortfolioHeader.read s (Q.p true) := by svm_struct_update
  have right : PortfolioHeader.read s' (Q.p false) = PortfolioHeader.read s (Q.p false) := by svm_struct_update
  refine ⟨QR.liftDM qf high hd hm hBD frame, ?_⟩
  unfold TradeCreditFlow
  rw [read, left, right]
  dsimp only
  rw [toNat_sub_eq enough]
  omega

private theorem feePair_flow {α : Type} {fee : UInt64} {k : SolanaM α} {r : α}
    (qf : Q.QF) (high : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      let left ← PortfolioHeader.get_capital (Q.p true)
      let right ← PortfolioHeader.get_capital (Q.p false)
      SolanaM.require (left >= fee && right >= fee) PErr.insufficientFunds
      PortfolioHeader.set_capital (Q.p true) (left - fee)
      PortfolioHeader.set_capital (Q.p false) (right - fee)
      creditTradeFee Q.d Q.m (← checkedAdd64 fee fee)
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧ AK Q s t ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s t 0 ∧ k t = .ok r s' := by
  svm_symexec h 7 using [setCap_flow, fee_flow]
  refine ⟨_, hframe.weaken ?_, hstack, by quad_chain, by quad_chain, ?_, h⟩
  · exact fun _ h => by simpa only [or_self, or_false, false_or] using h
  · flow_close

private theorem mktWrite_qrule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (hL : adlL ≤ ADL_ONE) (hS : adlS ≤ ADL_ONE)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, SymExec.SymFrame Q.W s t ∧ StackStep s t 0 ∧ QR Q s t ∧
      AK Q s t ∧ TradeCreditFlow Q.d (Q.p true) (Q.p false) s t 0 ∧ k t = .ok r s' := by
  obtain ⟨hvD, hv, -, hd, -⟩ := qf.pfL
  svm_symexec h 6
  svm_step_compose => writes
  have frame := writes.weaken (W₂ := DexMktWall Q.d Q.m) (by
    unfold DexMktWall
    svm_wall_sub)
  have hDex : Dex.read s₆ Q.d = Dex.read s Q.d := by svm_struct_update
  have hMP : MktPres (Market.read s Q.m) (Market.read s₆ Q.m) := by
    rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun inv => ⟨hL, hS, inv.2.2⟩⟩
  have hBD : (Market.read s₆ Q.m).buffer = (Market.read s Q.m).buffer ∧
      (Market.read s₆ Q.m).cumBadDebtPaid = (Market.read s Q.m).cumBadDebtPaid := by
    rw [show Market.read s₆ Q.m = _ from by svm_struct_update]
    exact ⟨rfl, rfl⟩
  have ⟨f, st, q, ak⟩ := QR.liftDM qf hHi (hDex ▸ DexPres.refl _) hMP hBD frame
  have credit := market_flow qf hHi (MemBelowBoundOr.weaken (Nat.le_refl _)
    (by svm_wall_sub) writes.mem)
  exact ⟨s₆, f, st, q, ak, credit, h⟩
private theorem StepFrame.quad {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') (q : QR Q s s')
    (a : AK Q s s') : SymExec.SymFrame W s s' ∧ StackStep s s' k ∧ QR Q s s' ∧ AK Q s s' :=
  ⟨f.toSymFrame, f.stack, q, a⟩
private theorem spread_qrule {qty px : UInt64} {clamp : Bool} (qf : Q.QF) (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 16 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  cases b
  all_goals
    unfold applyExecSpread at h
    svm_symexec +split h using [setCap_flow, addCap_flow]
  all_goals
    try subst hpost
    refine ⟨StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain), ?_⟩
    flow_close
/-- An `IM` check stays valid across a stack-only step that follows a framed run from `s`. -/
private theorem PortImOk.glue {p slot : Ptr} (pf : PFrame Q.d Q.m p) (h : PortImOk t p slot)
    (hF : SymExec.SymFrame (fun _ => False) t s') (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (q : QR Q s t) : PortImOk s' p slot :=
  have ⟨hHdr, hLegs⟩ := portfolioReads pf.vp (MemBelowSpOr.read_eq_of_disj pf.vp pf.vp.1
    (Nat.le_trans q.descends hHi) (fun _ _ hF => hF) hF.mem)
  PortImOk.of_reads hHdr hLegs h
private theorem AK.found {b : Bool} {mid r : UInt64} (hRes : FirstRes (LegMatch s (Q.p b) mid) 0 r) (hLt : r < MAX_LEGS)
    (a : AK Q s x) : (Leg.read x (legPtrAt (Q.p b) r)).active ≠ 0 :=
  a b r (UInt64.lt_iff_toNat_lt.mp hLt) (hRes.active hLt)
private theorem PortImOk.free {t : SvmState} {slot : Ptr}
    (hfree : ∀ slot, PortImOk t (Q.p false) slot → PortImOk s' (Q.p false) slot)
    (h : PortImOk t (Q.p false) slot) : PortImOk s' (Q.p false) slot :=
  hfree slot h
/-- Package an accumulated quad-wall frame, the chained effect and a postcondition. -/
private theorem QR.out {W : Ptr → Prop} {k K : Nat} {X : Prop} (f : SymExec.SymFrame W s s') (st : StackStep s s' k)
    (q : QR Q s s') (hx : X) (hk : k ≤ K := by omega)
    (hW : ∀ x, W x → Q.W x := by exact fun _ h => by simpa only [or_self, or_false, false_or] using h) :
    SymExec.SymFrame Q.W s s' ∧ StackStep s s' K ∧ QR Q s s' ∧ X :=
  ⟨⟨MemBelowBoundOr.weaken (Nat.le_refl _) hW f.mem, f.spLe, f.slotEq⟩, KernelSpecs.stackStep_mono st hk, q, hx⟩
private theorem bilat_qrule {slotL slotS qty redL redS cur : UInt64} {reqPos : Bool} (qf : Q.QF) (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (hActL : (Leg.read s (legPtrAt (Q.p true) slotL)).active ≠ 0)
    (hActS : (Leg.read s (legPtrAt (Q.p false) slotS)).active ≠ 0) (hlo : 112 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) slotL slotS qty redL redS cur reqPos s = .ok () s') :
    (SymExec.SymFrame Q.W s s' ∧ StackStep s s' 112 ∧ QR Q s s' ∧ AK Q s s') ∧
      TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 := by
  have room : StackRoom s 112 := ⟨hlo, hHi⟩
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, long, short, rest, -⟩ := TypedKernelInvPfl.reduction_prefix (room.mono (by decide)) h
  have before := fr.toSymFrame
  have available := fr.stack.room_after (need := 80) room
  unfold TypedKernelInvPfl.reductionTail at rest
  svm_symexec rest using [mktWrite_qrule, debit_flow]
  all_goals
    try subst hpost
    first
      | refine ⟨StepFrame.quad (by svm_step_compose) (by quad_chain) (by quad_chain), ?_⟩
        flow_close
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
end QuadRules2
/-- `tradeCore`'s quad frame, effect, credit conservation, and IM postconditions. -/
private def TCSpec (Q : Quad) (args : Ptr) (s s' : SvmState) : Prop :=
  SymExec.SymFrame Q.W s s' ∧ StackStep s s' 1056 ∧ QR Q s s' ∧
    TradeCreditFlow Q.d (Q.p true) (Q.p false) s s' 0 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' (Q.p true) s.slot ∧ PortImOk s' (Q.p false) s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' (Q.p false) s.slot)
section QuadCore
variable {Q : Quad} {s s' : SvmState} {args : Ptr}
private theorem mode_ne {a b : UInt8} {P : Prop} (h : s.readU8 (args + TradeArgs.modeOff) = a)
    (hab : a ≠ b) : s.readU8 (args + TradeArgs.modeOff) = b → P :=
  fun hb => absurd (h.symm.trans hb) hab
open Lean Elab Tactic in
local elab "tradeCore_m23_tac" qf:ident hSp:ident hm:ident h:ident : tactic => do
  let (hpost, hframe, hstack) := (mkIdent `hpost, mkIdent `hframe, mkIdent `hstack)
  evalTactic (← `(tactic| (
    have hHi := ($hSp).2
    unfold tradeCore at $h:ident
    svm_symexec $h:ident using [step_kernelClock]
    replace $h:ident := oracle_ite $h
    svm_symexec +split $h:ident using [findLeg_qrule, alloc_flow, settle_flow, sideCap_qrule, closeCap_frame,
      debit_flow, spread_qrule, marginReq_qrule, debitCapital_flow, fee_flow, premium_flow, credit_flow,
      requireIm_qrule, free_flow]
    all_goals
      try subst $hpost:ident
      first
        | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
        | exact AK.found (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
        | refine QR.out $hframe $hstack (by quad_chain) ⟨by flow_close, mode_ne $hm (by decide), fun _ => ?_⟩
          first
            | exact PortImOk.free (by with_reducible assumption) (by with_reducible assumption)
            | exact PortImOk.free (by with_reducible assumption) (PortImOk.glue ($qf).pfS
                (by with_reducible assumption) (by with_reducible assumption) hHi (by quad_chain))
        | rfl
        | svm_struct_update
        | svm_u64_arith)))
private theorem tradeCore_m2 (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  tradeCore_m23_tac qf hSp hm h
private theorem tradeCore_m3 (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  tradeCore_m23_tac qf hSp hm h
private theorem tradeCore_m0 (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, oracle_qrule, alloc_flow, settle_flow, spread_qrule, postAdl_qrule,
    deriveAdl_frame, closeCap_frame, marginReq_qrule, feePair_flow, premium_flow, mktWrite_qrule,
    credit_flow, requireIm_qrule]
  all_goals
    try subst hpost
    first
      | exact AK.act (by with_reducible assumption) (by with_reducible assumption) (by quad_chain)
      | refine QR.out hframe hstack (by quad_chain) ⟨by flow_close, fun _ => ⟨?_, by with_reducible assumption⟩,
          fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
        exact PortImOk.glue qf.pfL (by with_reducible assumption) (by with_reducible assumption) hHi
          (by quad_chain)
private theorem tradeCore_m1 (qf : Q.QF) (hSp : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec +split h using [step_kernelClock, findLeg_qrule, settle_flow, sideCap_qrule, bilat_qrule, spread_qrule,
    requireIm_qrule, free_flow]
  all_goals
    try subst hpost
    first
      | exact AK.found (by with_reducible assumption) hreq_2.1 (by quad_chain)
      | exact AK.found (by with_reducible assumption) hreq_2.2 (by quad_chain)
      | exact QR.out hframe hstack (by quad_chain)
          ⟨by flow_close, mode_ne hm (by decide),
            fun hm2 => hm2.elim (mode_ne hm (by decide)) (mode_ne hm (by decide))⟩
private theorem tradeCore_quad (qf : Q.QF) (hSp : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') : TCSpec Q args s s' := by
  by_cases hm0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact tradeCore_m0 qf hSp hm0 h
  by_cases hm1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact tradeCore_m1 qf hSp hm1 h
  by_cases hm2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact tradeCore_m2 qf hSp hm2 h
  by_cases hm3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact tradeCore_m3 qf hSp hm3 h
  have hHi := hSp.2
  unfold tradeCore at h
  svm_symexec h using [step_kernelClock]
  cases h
end QuadCore
/-- A trade preserves the four accounts and the caller's live stack. -/
structure TradeStep (d m l r : Ptr) (s t : SvmState) (k : Nat) : Prop where
  effect : QR ⟨d, m, fun b => cond b l r⟩ s t
  frame : AccountFrameAuto.StepFrame (QuadWall d m l r) k s t
  credit : TradeCreditFlow d l r s t 0

section
variable {d m l r : Ptr} {s t u : SvmState} {k n : Nat}
private theorem TradeStep.trans (a : TradeStep d m l r s t k) (b : TradeStep d m l r t u n) :
    TradeStep d m l r s u (k + n) :=
  ⟨a.effect.trans b.effect, a.frame.trans_same b.frame, by
    simpa only [Int.add_zero] using a.credit.trans b.credit⟩
private theorem TradeStep.relax (a : TradeStep d m l r s t k) (h : k ≤ n) : TradeStep d m l r s t n :=
  { a with frame := a.frame.relax h }
private theorem TradeStep.swap (a : TradeStep d m l r s t k) : TradeStep d m r l s t k :=
  ⟨⟨a.effect.dex, a.effect.mkt, a.effect.ps, a.effect.pl, a.effect.descends, a.effect.badDebt⟩,
    a.frame.weaken fun _ => QuadWall_symm, by
      have credit := a.credit
      unfold TradeCreditFlow at credit ⊢
      omega⟩
theorem TradeStep.badDebt (a : TradeStep d m l r s t k) :
    (Market.read t m).buffer = (Market.read s m).buffer ∧
    (Market.read t m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid :=
  a.effect.badDebt
private theorem TradeStep.ofStack (qf : QuadFrame d m l r) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s t (fun _ => False)) (stack : StackStep s t k) (slot : t.slot = s.slot) :
    TradeStep d m l r s t k :=
  have ⟨hd, hm, hHdrL, hHdrR, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hi mem
  ⟨⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, stack.2, hm ▸ ⟨rfl, rfl⟩⟩,
    ⟨mem.weaken (Nat.le_refl _) fun _ => False.elim, stack, slot⟩, by
      unfold TradeCreditFlow
      rw [hd, hHdrL, hHdrR]
      omega⟩
end

private theorem tradeCore_spec {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS)
    {s s' : SvmState} (hSp : StackRoom s 1056)
    (h : tradeCore d m pL pS args s = .ok () s') :
    TradeStep d m pL pS s s' 1056 ∧
    (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' pL s.slot ∧ PortImOk s' pS s.slot) ∧
    ((s.readU8 (args + TradeArgs.modeOff) = 2 ∨ s.readU8 (args + TradeArgs.modeOff) = 3) →
      PortImOk s' pS s.slot) :=
  have ⟨f, st, q, cr, h0, h23⟩ := tradeCore_quad (Q := ⟨d, m, fun b => cond b pL pS⟩) qf hSp h
  ⟨⟨q, .of_symexec f st, cr⟩, h0, h23⟩
/-- H2b intermediate IM enforcement for `tradeNettedCore` (`mode = 4`):
    every net opening (`rem2 > 0`) enforces `PortImOk` on BOTH `pBuyer` and `pSeller` at `post`,
    and every pure handoff (`mode = 2` or `mode = 3` when `rem2 = 0`) enforces `PortImOk` on the
    transferee at `post`. Only a 100% pure bilateral close (`cBoth = qty`) performs no opening. -/
def NettedOpenImEnforced (m pBuyer pSeller args : Ptr) (pre post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS : SvmState),
    let mid := (Market.read pre m).marketId
    let qty := pre.readU64 (args + TradeArgs.qtyOff)
    legCloseCapU64 m pBuyer mid SIDE_SHORT pre = .ok closeB sB ∧
    legCloseCapU64 m pSeller mid SIDE_LONG sB = .ok closeS sS ∧
    let cBoth := if qty < (if closeB < closeS then closeB else closeS) then qty
                 else (if closeB < closeS then closeB else closeS)
    (cBoth = qty) ∨
    (cBoth < qty ∧ (PortImOk post pBuyer pre.slot ∨ PortImOk post pSeller pre.slot))
/-- One `tradeNettedCore` sub-trade on the stack-resident args `sub` (just below `s0.stackSp`):
the mode and quantity stores followed by `tradeCore`, with `tradeCore`'s IM implications read back at mode `md`. -/
private theorem netted_sub {d m pL pS : Ptr} (qf : QuadFrame d m pL pS) {sub : Ptr} {md : UInt8}
    {q : UInt64} {s0 s t : SvmState} {K : Nat} {α : Type} {k : Unit → SolanaM α} {r : α}
    (q0 : TradeStep d m pL pS s0 s K) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (hR : StackRoom s0 (1056 + K))
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m pL pS sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ TradeStep d m pL pS s0 s' (K + 1056) ∧
      (md = 0 → PortImOk s' pL s0.slot ∧ PortImOk s' pS s0.slot) ∧
      (md = 2 ∨ md = 3 → PortImOk s' pS s0.slot) := by
  have hHi := hR.2
  have hS : sub.toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have hMd : s₂.readU8 (sub + TradeArgs.modeOff) = md := by svm_frame_close
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have ⟨hd, hm, hHdrL, hHdrR, _, _, hl, hr⟩ := MemBelowBoundOr.quad_unchanged qf hHi mem
  have qB : TradeStep d m pL pS s0 s₂ K :=
    ⟨q0.effect.trans ⟨hd ▸ .refl _, hm ▸ .refl _, hl, hr, hstack.2, hm ▸ ⟨rfl, rfl⟩⟩,
      ⟨fun x hx => (mem x (fun h => hx (h.imp_right False.elim))).trans (q0.frame.mem x hx),
        q0.frame.stack.trans hstack, hframe.slotEq.trans q0.frame.slotEq⟩, by
        have credit := q0.credit
        unfold TradeCreditFlow at credit ⊢
        rw [hd, hHdrL, hHdrR]
        exact credit⟩
  obtain ⟨qc, h0, h23⟩ := tradeCore_spec qf (qB.frame.room_of_le hR (by omega)) hc
  exact ⟨s', run, (qB.trans qc).relax (by omega), fun hm => qB.frame.slotEq ▸ h0 (hMd.trans hm),
    fun hm => qB.frame.slotEq ▸ h23 (hm.imp hMd.trans hMd.trans)⟩
private theorem tradeNettedCore_spec {d m pBuyer pSeller args : Ptr} (qf : QuadFrame d m pBuyer pSeller)
    {s s' : SvmState} (hSp : StackRoom s 3368) (h : tradeNettedCore d m pBuyer pSeller args s = .ok () s') :
    TradeStep d m pBuyer pSeller s s' 3368 ∧ NettedOpenImEnforced m pBuyer pSeller args s s' := by
  have hHi := hSp.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCloseCapU64_qrule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := TradeStep.ofStack qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack hframe.slotEq
  -- Step 1 (`cBoth > 0`): optional `mode = 1` bilateral close
  obtain ⟨s3, q3, h⟩ : ∃ s3, TradeStep d m pBuyer pSeller s s3 1112 ∧
      (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := TradeStep.ofStack qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack hframe.slotEq
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have q := (tradeCore_spec qf.swap (q2f.frame.room_of_le hSp (by omega)) hPos).1
      exact ⟨s3, (q2f.trans q.swap).relax (by omega), h⟩
    · exact ⟨s₆, q2.relax (by omega), h⟩
  let qty := (TradeArgs.read s args).qty
  let minCS := if closeB < closeS then closeB else closeS
  let cBoth := if qty < minCS then qty else minCS
  let tailProg : UInt64 → SolanaM Unit := fun rem2 =>
    if rem2 > 0 then do
      TradeArgs.set_mode subArgs 0
      TradeArgs.set_qty subArgs rem2
      tradeCore d m pBuyer pSeller subArgs
    else pure ()
  -- Step 2 (`rem1 > 0`): optional `mode = 2` / `mode = 3` handoff
  obtain ⟨s4, rem2, q4, hTailRun, hCase4⟩ : ∃ s4 rem2,
      TradeStep d m pBuyer pSeller s s4 2184 ∧ tailProg rem2 s4 = .ok () s' ∧
      (qty - cBoth > 0 → rem2 > 0 ∨ PortImOk s4 pBuyer s.slot ∨ PortImOk s4 pSeller s.slot) := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨hr1, h⟩
    · have hR3 := q3.frame.room_of_le (need := 16) hSp (by omega)
      svm_symexec h 2 using [legCloseCapU64_qrule]
      have q3b := q3.trans (TradeStep.ofStack qf hR3.2 hframe.mem hstack hframe.slotEq)
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, h, q4, -, hIm⟩ := netted_sub qf.swap q3b.swap hSub (hSp.mono (by omega)) h
        exact ⟨s4, _, q4.swap, h, fun _ => Or.inr (Or.inl (hIm (Or.inl rfl)))⟩
      rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨s4, h, q4, -, hIm⟩ := netted_sub qf q3b hSub (hSp.mono (by omega)) h
        exact ⟨s4, _, q4, h, fun _ => Or.inr (Or.inr (hIm (Or.inr rfl)))⟩
      · exact ⟨_, _, q3b.relax (by omega), h, Or.inl⟩
    · exact ⟨s3, _, q3.relax (by omega), h, fun hpos => absurd hpos hr1⟩
  -- Step 3 (`rem2 > 0`): residual `mode = 0` opening
  obtain ⟨qT, hTailIm⟩ : TradeStep d m pBuyer pSeller s s' 3240 ∧
      (qty - cBoth > 0 → PortImOk s' pBuyer s.slot ∨ PortImOk s' pSeller s.slot) := by
    rcases TypedTradeAndLiqSpecs.ifRun hTailRun with ⟨_, hT⟩ | ⟨hZ, hT⟩
    · obtain ⟨_, hp, q5, hIm, -⟩ := netted_sub (k := pure) qf q4 hSub (hSp.mono (by omega))
        (by simpa only [bind_pure] using hT)
      cases hp
      exact ⟨q5, fun _ => .inl (hIm rfl).1⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hT
      exact ⟨q4.relax (by omega), fun hpos => (hCase4 hpos).resolve_left hZ⟩
  refine ⟨qT.relax (by omega), closeB, closeS, s₁, s₂, hlegCloseCapU64, hlegCloseCapU64_1,
    (Decidable.em (cBoth = qty)).imp_right fun hcEq => ?_⟩
  obtain ⟨hcLt, hr1Pos⟩ : cBoth < qty ∧ qty - cBoth > 0 := by
    have nlt : ¬ qty < minCS := fun lt => hcEq (ite_eq_left lt)
    rw [show cBoth = minCS from ite_eq_right nlt] at hcEq ⊢
    constructor
    all_goals u64_arith
  exact ⟨hcLt, hTailIm hr1Pos⟩
section TradeDispatch
variable {d m pL pS args : Ptr} {s s' : SvmState} {mode : UInt8}

/-- Both handlers dispatch the same core. The frame is expressed in the caller's
portfolio order, while the IM evidence records the actual core order. -/
theorem tradeDispatch_spec (takerLong : Bool) (qf : QuadFrame d m pL pS)
    (room : StackRoom s 3368)
    (run : (if mode == 4 then tradeNettedCore d m (cond takerLong pL pS) (cond takerLong pS pL) args
      else tradeCore d m (cond takerLong pL pS) (cond takerLong pS pL) args) s = .ok () s') :
    TradeStep d m pL pS s s' 3368 ∧
      let a := cond takerLong pL pS
      let b := cond takerLong pS pL
      (mode = 4 ∧ tradeNettedCore d m a b args s = .ok () s' ∧ NettedOpenImEnforced m a b args s s') ∨
      (mode ≠ 4 ∧ tradeCore d m a b args s = .ok () s' ∧
        (s.readU8 (args + TradeArgs.modeOff) = 0 → PortImOk s' a s.slot ∧ PortImOk s' b s.slot)) := by
  have frame : QuadFrame d m (cond takerLong pL pS) (cond takerLong pS pL) := takerLong.casesOn qf.swap qf
  have orient : TradeStep d m (cond takerLong pL pS) (cond takerLong pS pL) s s' 3368 →
      TradeStep d m pL pS s s' 3368 := takerLong.casesOn TradeStep.swap id
  rcases TypedTradeAndLiqSpecs.ifRun run with ⟨h, run⟩ | ⟨h, run⟩
  · obtain ⟨q, him⟩ := tradeNettedCore_spec frame room run
    exact ⟨orient q, Or.inl ⟨beq_iff_eq.mp h, run, him⟩⟩
  · obtain ⟨q, him, _⟩ := tradeCore_spec frame (room.mono (by decide)) run
    exact ⟨orient (q.relax (by decide)), Or.inr ⟨fun e => h (beq_iff_eq.mpr e), run, him⟩⟩

end TradeDispatch
/-! ### Committing the trade and matcher effects -/

private theorem pflExact_of_readBytes {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hHdr : PortfolioHeader.readBytes a.data = PortfolioHeader.read s p)
    (hSlots : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = Leg.read s (legPtrAt p (UInt64.ofNat j))) :
    PflExact s p ↔ PflMmExact a := by
  unfold PflExact PflMmExact pflOf
  rw [← hHdr]
  exact Eq.to_iff (congrArg (_ = List.sum ·) (List.map_congr_left fun j hj =>
    congrArg (fun L : Leg => if L.active = 0 then 0 else L.lockedMm.toNat) (hSlots j (List.mem_range.mp hj)).symm))
private theorem commitStructRelation {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {s : SvmState} (codec : TypedStructCodec α) (P : α → α → Prop) (hw : TxCommitFrame.WritableSlot b i)
    (fit : codec.size.toNat ≤ (b.acct i).data.size) (header : AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (rel : P (codec.read b.sPre (b.dataPtr i.val)) (codec.read s (b.dataPtr i.val))) :
    ∃ a, (commitTx c metas signers s).accts (b.key i) = some a ∧ a.owner = (b.acct i).owner ∧
      a.data.size = (b.acct i).data.size ∧ P (codec.readBytes (b.acct i).data) (codec.readBytes a.data) := by
  have after := (TxCommitFrame.readback_of_header hw header).1
  refine ⟨_, after.lookup, after.owner_eq, after.data_size_eq, ?_⟩
  rwa [← TxBuilderAuto.readStruct b hw.1 codec fit, after.readStruct codec fit]
/-- Lift an account predicate by checking only the canonical dirty slots.
    The predicate must hold on newly materialized empty accounts and be independent of lamports. -/
theorem commitTx_preserves_pred_of_dirtySlots {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)
    (P : Pubkey → ChainAcct → Prop) (hLam : ∀ key a lam, P key a → P key { a with lamports := lam })
    (hEmpty : ∀ key lam, P key (emptyChainAcct key lam))
    (hOld : ∀ key a, c.accts key = some a → P key a)
    {sPost : SvmState} {dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (hDirty : ∀ i : Fin k, i.val ∈ dirty → b.nonDup i = true →
      ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → P (b.key i) a) :
    ∀ key a, (commitTx c metas signers sPost).accts key = some a → P key a := by
  refine commitTx_preserves_universal_acct_pred P hLam hEmpty c metas signers ix progId
    defaultCpiHandler sPost (b.inDirtySlots dirty) b.hB hOld ?_ ?_
  · exact fun x hx hClean => hMem x fun h => h.elim
      (fun hs => absurd (Nat.lt_of_lt_of_le hs (by decide : STACK_MEM_HI.toNat ≤ _)) (Nat.not_lt.mpr hx)) hClean
  · rintro _ j hj rfl nd hw ⟨x, hx, i, hi, hnd, hix⟩
    have hx' := inSlotHeaderOrData_sub_inSlotFull
      (serializeTx_slot_info c metas signers ix progId b.hB hj nd).2.1 hx
    have he : j = i.val := Classical.byContradiction fun hne =>
      inSlotFull_disjoint_of_ne c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) hj (Ne.symm hne) (b.hNonDup i hnd) nd hx' hix
    subst j
    exact hDirty i hi hnd _ (commitTx_writable_at_slot c metas signers sPost hw hj rfl nd)
/-- Successful trade writes cannot create another portfolio outside the checked pair. -/
theorem commitTx_no_new_portfolios {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {sPost : SvmState} {dirty : List Nat}
    (left right : Pubkey) (mem : MemStackOr b.sPre sPost (b.inDirtySlots dirty))
    (kinds : ∀ i : Fin n, i.val ∈ dirty → b.nonDup i = true →
      b.key i = left ∨ b.key i = right ∨
        ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → ¬ IsPflAcct pid a) :
    ∀ key a, (commitTx c metas signers sPost).accts key = some a → IsPflAcct pid a →
      key = left ∨ key = right ∨ ∃ old, c.accts key = some old ∧ IsPflAcct pid old := by
  apply commitTx_preserves_pred_of_dirtySlots b
    (fun key a => IsPflAcct pid a → key = left ∨ key = right ∨
      ∃ old, c.accts key = some old ∧ IsPflAcct pid old)
  · exact fun _ _ _ h => h
  · intro key lam live
    exact (by decide : (0 : Nat) ≠ 976) live.2.1 |>.elim
  · exact fun key a lookup live => Or.inr (Or.inr ⟨a, lookup, live⟩)
  · exact mem
  · intro i hi nd a lookup live
    rcases kinds i hi nd with eq | eq | no
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact (no a lookup live).elim

/-- A non-dup header outside the fully dirty `cpi` slots survives a frame on those slots plus dirty data. -/
theorem hdr_unchanged_of_memStackOr_dirtyDataSlots
    {c metas signers ix progId k} (b : TxSlotBundle c metas signers ix progId k) {s1 s2 : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr s1 s2 (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    {i : Fin k} (hi : b.nonDup i = true) (hCpi : i.val ∉ cpi) : AccMemUnchanged s1 s2 (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (FrameAuto.slot_spanValid (slot_base_span (by
    simp [slotSize]
    omega)) hi)
  rintro x hx hW
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hWidth : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx
  rcases hW with ⟨j, hjm, hj, hFull⟩ | ⟨j, _, hj, hData⟩
  · have hSlots := TxCommitFrame.slotDisjoint (fun (h : i = j) => hCpi (h ▸ hjm)) hi hj
    unfold TxCommitFrame.SlotDisjoint at hSlots
    unfold inSlotFull inSpanNat at hFull
    omega
  · have hDataPtr := dataPtr_noWrap (header_end_lt hj)
    change (b.dataPtr j.val).toNat = _ at hDataPtr
    unfold inSpanNat at hData
    by_cases hEq : i = j
    · subst j
      omega
    · have hSlots := TxCommitFrame.slotDisjoint hEq hi hj
      unfold TxCommitFrame.SlotDisjoint at hSlots
      omega
/-- A canonical writable slot holding a program-owned account of a checked size and discriminator. -/
structure Owned {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n) (i : Fin n)
    (size : UInt64) (magic : UInt32) : Prop where
  nd : b.nonDup i = true
  wr : metaIsWritable metas (b.key i) = true
  old : c.accts (b.key i) = some (b.acct i)
  is : (b.acct i).owner = pid ∧ (b.acct i).data.size = size.toNat ∧ byteArrayReadU32 (b.acct i).data 0 = magic

theorem Owned.of_checks {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} {s : SvmState} (nd : b.nonDup i = true) (fit : 4 ≤ size.toNat)
    (wr : s.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0)
    (own : accOwner s (b.slotPtr i.val) = readPubkey s b.progIdPtr)
    (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (mag : s.readU32 (b.dataPtr i.val) = magic) (same : s.mem = b.sPre.mem := by rfl) : Owned b i size magic := by
  obtain ⟨a, old, facts⟩ := b.unpack_owned_magic_slot_of_agree nd fit (fun x _ => congrFun same x)
    (own.trans ((congrArg (memReadPubkey · b.progIdPtr) same).trans b.lift_progId)) len mag
  obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup old
  exact ⟨nd, (b.slot_info nd).2.2.2.2.2.2.2.2.1.mp fun h => wr ((congrFun same _).trans h), old, facts.1,
    facts.2.1, facts.2.2.1⟩

private theorem dirtyOK_portfolio {w : TypedWorld} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {k : Nat} {b : TxSlotBundle c metas signers ix w.progId k} {sPost : SvmState} {i : Fin k}
    (o : Owned b i PflOff.size MAGIC_PORTFOLIO) (hHdr : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hPres : PflPres b.sPre sPost (b.dataPtr i.val))
    (exact : (pflOf (b.acct i)).dex = w.dexKey → PflMmExact (b.acct i)) :
    DirtyOK w c (commitTx c metas signers sPost) (b.key i) := by
  have hFit : portfolioLayout.totalSize.toNat ≤ (b.acct i).data.size := Nat.le_of_eq o.is.2.1.symm
  obtain ⟨hPre, hLegs, _⟩ := portfolioLayout.readBytes_pre b o.nd hFit
  have hr := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ hHdr).1
  obtain ⟨hPost, hLegs'⟩ := hr.readArray portfolioLayout hFit
  change PortfolioHeader.readBytes _ = PortfolioHeader.read b.sPre (b.dataPtr i.val) at hPre
  change PortfolioHeader.readBytes _ = PortfolioHeader.read sPost (b.dataPtr i.val) at hPost
  have link := (congrArg PortfolioHeader.dex hPost).trans (hPres.2.1.trans (congrArg _ hPre).symm)
  exact .of_lookups o.old hr.lookup (fun hm => absurd (hm.2.1.symm.trans (hr.data_size_eq.trans o.is.2.1)) (by decide))
    (fun _ hd => (pflExact_of_readBytes hPost hLegs').mp
      (hPres.2.2 ((pflExact_of_readBytes hPre hLegs).mpr (exact (link.symm.trans hd)))))
    (fun hm => absurd (hm.2.1.symm.trans o.is.2.1) (by decide))
    (fun hr => absurd (hr.2.2.symm.trans o.is.2.2) (by decide))

private theorem mem_cpi_dirty {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {sPost : SvmState} {cpi dirty : List Nat}
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x)) :
    MemStackOr b.sPre sPost (b.inDirtySlots (cpi ++ dirty)) :=
  hMem.weaken fun _ hx => hx.elim (fun ⟨i, hi, at_⟩ => ⟨i, List.mem_append_left _ hi, at_⟩) fun data =>
    (b.inDirtyDataSlots_sub_inDirtySlots data).elim fun i at_ => ⟨i, List.mem_append_right _ at_.1, at_.2⟩

private theorem owned_hdr_unchanged {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {sPost : SvmState} {cpi dirty : List Nat} {i : Fin n} {size : UInt64} {magic : UInt32}
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hForeign : ∀ j : Fin n, j.val ∈ cpi → ∃ oa : ChainAcct, c.accts (b.key j) = some oa ∧ oa.owner ≠ pid)
    (o : Owned b i size magic) : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88 :=
  hdr_unchanged_of_memStackOr_dirtyDataSlots b hMem o.nd fun hi => (hForeign i hi).elim fun _ foreign =>
    foreign.2 ((congrArg ChainAcct.owner (Option.some.inj (foreign.1.symm.trans o.old))).trans o.is.1)

private theorem acct_clash {α : Type} (f : ChainAcct → α) {db : AccountDb} {key : Pubkey} {a a' : ChainAcct}
    {x y : α} (ha : db.accts key = some a') (hb : db.accts key = some a)
    (h1 : f a' = x) (h2 : f a = y) (hxy : x ≠ y) : False :=
  hxy (h1.symm.trans (Option.some.inj (ha.symm.trans hb) ▸ h2))

private theorem owned_nonPfl {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) (ne : sz.toNat ≠ PflOff.size.toNat) :
    ∃ a, c.accts (b.key i) = some a ∧ ¬ IsPflAcct pid a :=
  ⟨_, o.old, fun live => ne (o.is.2.1.symm.trans live.2.1)⟩

/-- Shared `commitTx` StepFacts lifter for BOTH Op 11 (`handleTrade`) and Op 23 (`handleTradeWithMatcher`):
the program-owned slots are written through their data only, the `cpi` slots are foreign-owned. -/
private theorem commitTx_tradeOps_stepFacts {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {k : Nat}
    (b : TxSlotBundle c metas signers ix w.progId k) {sPost : SvmState}
    {iDex iPfl1 iPfl2 : Fin k}
    {mktSlots : List (Fin k)} {cpi dirty : List Nat}
    (dex : Owned b iDex Dex.size MAGIC_DEX) (pfl1 : Owned b iPfl1 PflOff.size MAGIC_PORTFOLIO)
    (pfl2 : Owned b iPfl2 PflOff.size MAGIC_PORTFOLIO)
    (hDPres : DexPres (Dex.read b.sPre (b.dataPtr iDex.val)) (Dex.read sPost (b.dataPtr iDex.val)))
    (hP1Pres : PflPres b.sPre sPost (b.dataPtr iPfl1.val))
    (hP2Pres : PflPres b.sPre sPost (b.dataPtr iPfl2.val))
    (hMktSpec : ∀ im ∈ mktSlots, Owned b im Market.size MAGIC_MARKET ∧
      MktPres (Market.read b.sPre (b.dataPtr im.val)) (Market.read sPost (b.dataPtr im.val)))
    (hMem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (hData : ∀ i : Fin k, i.val ∈ dirty → i = iDex ∨ i = iPfl1 ∨ i = iPfl2 ∨ i ∈ mktSlots)
    (hCpi : ∀ i : Fin k, i.val ∈ cpi → b.key i ≠ w.vaultKey ∧
      (∃ oa : ChainAcct, c.accts (b.key i) = some oa ∧ oa.owner ≠ w.progId) ∧
      ∀ a', (commitTx c metas signers sPost).accts (b.key i) = some a' →
        a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET)
    (hInv : w.Inv c) :
    StepFacts w (.live .trade) c (commitTx c metas signers sPost) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMk, hPf⟩ := id hInv
  have hAll := mem_cpi_dirty b hMem
  have kinds (i : Fin k) (hi : i.val ∈ cpi ++ dirty) := (List.mem_append.mp hi).imp (hCpi i) (hData i)
  have hHdr {i : Fin k} {size : UInt64} {magic : UInt32} (o : Owned b i size magic) :=
    owned_hdr_unchanged b hMem (fun j hj => (hCpi j hj).2.1) o
  let Dirty (key : Pubkey) := ∃ i : Fin k, i.val ∈ cpi ++ dirty ∧ b.nonDup i = true ∧ b.key i = key
  have hClean {key : Pubkey} {old : ChainAcct} (hOld : c.accts key = some old) (hKey : ¬ Dirty key) :
      (commitTx c metas signers sPost).accts key = some old :=
    (b.commitTx_untouched_of_memStackOr rfl hAll (fun i nd eq mem => hKey ⟨i, mem, nd, eq⟩)
      (notNew_of_present hOld)).trans hOld
  obtain ⟨d', hd', hDOwn, hDSz, hDex⟩ := commitStructRelation (svm_codec Dex) DexPres ⟨dex.nd, dex.wr⟩
    (Nat.le_of_eq dex.is.2.1.symm) (hHdr dex) hDPres
  change DexPres (dexOf (b.acct iDex)) (dexOf d') at hDex
  have hIsDex' : IsDexAcct w.progId d' := ⟨hDOwn.trans dex.is.1, hDSz.trans dex.is.2.1, hDex.1.trans dex.is.2.2⟩
  refine stepFacts_core hInv Dirty (fun key a hk ha => ⟨a, hClean ha hk, rfl, rfl⟩) ?_ ?_ ?_
  · intro key hk hOld a hPost
    exact commitTx_preserves_pred_of_dirtySlots b
      (fun key a => c.accts key = none → ¬ Dirty key → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ old missing _ => nomatch old.symm.trans missing) hAll
      (fun i hi nd _ _ _ h => False.elim (h ⟨i, hi, nd, rfl⟩)) key a hPost hOld hk
  · rintro key ⟨i, hi, nd, rfl⟩
    rcases kinds i hi with ⟨_, ⟨old, hOld, hNe⟩, hRet⟩ | rfl | rfl | rfl | hm
    · refine ⟨fun a ha hm _ => (hRet a ha).elim (fun _ => absurd hm.2.1 (by omega : a.data.size ≠ 464))
          fun hM => absurd (hM.symm.trans hm.2.2) (by decide),
        fun a ha hp _ => (hRet a ha).elim (fun _ => absurd hp.2.1 (by omega : a.data.size ≠ 976))
          fun hM => absurd (hM.symm.trans hp.2.2) (by decide),
        fun _ ha hm _ => acct_clash (·.owner) ha hOld hm.1 rfl (Ne.symm hNe) |>.elim,
        fun _ ha hr => acct_clash (·.owner) ha hOld hr.1 rfl (Ne.symm hNe) |>.elim⟩
    · exact DirtyOK.sized dex.old hd' (dex.is.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide) (hIsDex'.2.1 ▸ by decide)
        (fun hr => absurd (hr.2.2.symm.trans dex.is.2.2) (by decide))
    · exact dirtyOK_portfolio pfl1 (hHdr pfl1) hP1Pres (hPf _ _ pfl1.old pfl1.is)
    · exact dirtyOK_portfolio pfl2 (hHdr pfl2) hP2Pres (hPf _ _ pfl2.old pfl2.is)
    · obtain ⟨o, hPres⟩ := hMktSpec i hm
      obtain ⟨post, hPost, hOwner, hSize, hPres'⟩ := commitStructRelation (svm_codec Market) MktPres ⟨o.nd, o.wr⟩
        (Nat.le_of_eq o.is.2.1.symm) (hHdr o) hPres
      exact TypedVaultWire.dirtyOK_market o.old hPost hOwner hSize o.is
        ⟨hPres'.2.1, hPres'.2.2.2.2.2.2.1, hPres'.1, hPres'.2.2.2.2.2.2.2⟩ (hMk _ _ o.old o.is)
  · intro d v hd hv hIsD0 hVk hBk hIsV hMint hOwn hDel hBack
    have hVault : ¬ Dirty w.vaultKey := by
      rintro ⟨i, hi, _, hk⟩
      have hv' : c.accts (b.key i) = some v := hk ▸ hv
      rcases kinds i hi with ⟨hNeV, _, _⟩ | rfl | rfl | rfl | hm
      · exact hNeV hk
      all_goals first
        | exact acct_clash (·.data.size) dex.old hv' dex.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) pfl1.old hv' pfl1.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) pfl2.old hv' pfl2.is.2.1 hIsV.2.1 (by decide)
        | exact acct_clash (·.data.size) (hMktSpec i hm).1.old hv' (hMktSpec i hm).1.is.2.1 hIsV.2.1 (by decide)
    have hv' := hClean hv hVault
    by_cases hk : b.key iDex = w.dexKey
    · obtain rfl := Option.some.inj (dex.old.symm.trans (hk.symm ▸ hd))
      exact ⟨d', v, hk ▸ hd', hIsDex', hDex.2.2.1.trans hVk, hDex.2.2.2.2 hBk, hDex.2.1, hv', hIsV,
        hMint.trans hDex.2.1.symm, hOwn, hDel, hDex.2.2.2.1.symm ▸ hBack,
        Nat.le_of_eq (congrArg (_ + UInt64.toNat ·) hDex.2.2.2.1), fun _ => Nat.le_refl _⟩
    · have hd' : (commitTx c metas signers sPost).accts w.dexKey = some d := by
        apply hClean hd
        rintro ⟨i, hi, _, he⟩
        have hd'' : c.accts (b.key i) = some d := he ▸ hd
        rcases kinds i hi with ⟨_, ⟨a, ha, hNe⟩, _⟩ | rfl | rfl | rfl | hm
        · exact acct_clash (·.owner) ha hd'' rfl hIsD0.1 hNe
        · exact hk he
        all_goals first
          | exact acct_clash (·.data.size) pfl1.old hd'' pfl1.is.2.1 hIsD0.2.1 (by decide)
          | exact acct_clash (·.data.size) pfl2.old hd'' pfl2.is.2.1 hIsD0.2.1 (by decide)
          | exact acct_clash (·.data.size) (hMktSpec i hm).1.old hd''
              (hMktSpec i hm).1.is.2.1 hIsD0.2.1 (by decide)
      exact ⟨d, v, hd', hIsD0, hVk, hBk, rfl, hv', hIsV, hMint, hOwn, hDel, hBack,
        Nat.le_refl _, fun _ => Nat.le_refl _⟩
theorem Owned.fits {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {size : UInt64} {magic : UInt32} (o : Owned b i size magic) : size.toNat ≤ (b.acct i).data.size :=
  Nat.le_of_eq o.is.2.1.symm
theorem Owned.valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd

theorem Owned.commit_read {c metas signers ix pid n}
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {size : UInt64} {magic : UInt32}
    {sPost : SvmState} {α : Type} (o : Owned b i size magic) (codec : TypedStructCodec α)
    (fits : codec.size.toNat ≤ size.toNat)
    (header : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∃ a, (commitTx c metas signers sPost).accts (b.key i) = some a ∧ a.owner = (b.acct i).owner ∧
      a.data.size = (b.acct i).data.size ∧ codec.readBytes a.data = codec.read sPost (b.dataPtr i.val) :=
  commitStructRelation codec (fun _ new => new = codec.read sPost (b.dataPtr i.val))
    ⟨o.nd, o.wr⟩ (Nat.le_trans fits o.fits) header rfl

theorem Owned.not_pfl_post {c metas signers ix pid n}
    {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} {size : UInt64} {magic : UInt32}
    {sPost : SvmState} (o : Owned b i size magic) (ne : size.toNat ≠ PflOff.size.toNat)
    (header : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88) :
    ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → ¬ IsPflAcct pid a := by
  have post := (TxCommitFrame.readback_of_header ⟨o.nd, o.wr⟩ header).1
  intro a lookup live
  obtain rfl := Option.some.inj (post.lookup.symm.trans lookup)
  exact ne (o.is.2.1.symm.trans (post.data_size_eq.symm.trans live.2.1))

/-- The memory and committed-account evidence consumed by portfolio-sum transport. -/
structure TradeCreditEvidence {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) (sPost : SvmState) (d l r : Fin n) : Prop where
  dex : Owned b d Dex.size MAGIC_DEX
  left : Owned b l PflOff.size MAGIC_PORTFOLIO
  right : Owned b r PflOff.size MAGIC_PORTFOLIO
  different : l ≠ r
  dexHeader : AccMemUnchanged b.sPre sPost (b.slotPtr d.val) 88
  leftHeader : AccMemUnchanged b.sPre sPost (b.slotPtr l.val) 88
  rightHeader : AccMemUnchanged b.sPre sPost (b.slotPtr r.val) 88
  leftPres : PflPres b.sPre sPost (b.dataPtr l.val)
  rightPres : PflPres b.sPre sPost (b.dataPtr r.val)
  leftDex : (PortfolioHeader.read b.sPre (b.dataPtr l.val)).dex = b.key d
  rightDex : (PortfolioHeader.read b.sPre (b.dataPtr r.val)).dex = b.key d
  credit : TradeCreditFlow (b.dataPtr d.val) (b.dataPtr l.val) (b.dataPtr r.val) b.sPre sPost 0
  frame : AccountFrame c (commitTx c metas signers sPost) (fun key =>
    key = b.key l ∨ key = b.key r ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a)
  backward : ∀ key a, (commitTx c metas signers sPost).accts key = some a → IsPflAcct pid a →
    key = b.key l ∨ key = b.key r ∨ ∃ old, c.accts key = some old ∧ IsPflAcct pid old
  dexFrame : ∀ key a, key ≠ b.key d → c.accts key = some a → IsDexAcct pid a →
    (commitTx c metas signers sPost).accts key = some a

private theorem credit_evidence_of_memory {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {sPost : SvmState} {d l r : Fin n}
    {markets : List (Fin n)} {cpi dirty : List Nat}
    (dex : Owned b d Dex.size MAGIC_DEX) (left : Owned b l PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b r PflOff.size MAGIC_PORTFOLIO) (different : l ≠ r)
    (lp : PflPres b.sPre sPost (b.dataPtr l.val)) (rp : PflPres b.sPre sPost (b.dataPtr r.val))
    (ld : (PortfolioHeader.read b.sPre (b.dataPtr l.val)).dex = b.key d)
    (rd : (PortfolioHeader.read b.sPre (b.dataPtr r.val)).dex = b.key d)
    (credit : TradeCreditFlow (b.dataPtr d.val) (b.dataPtr l.val) (b.dataPtr r.val) b.sPre sPost 0)
    (market : ∀ i ∈ markets, Owned b i Market.size MAGIC_MARKET)
    (mem : MemStackOr b.sPre sPost (fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x))
    (data : ∀ i : Fin n, i.val ∈ dirty → i = d ∨ i = l ∨ i = r ∨ i ∈ markets)
    (foreign : ∀ i : Fin n, i.val ∈ cpi →
      (∃ old, c.accts (b.key i) = some old ∧ old.owner ≠ pid) ∧
        ∀ a, (commitTx c metas signers sPost).accts (b.key i) = some a → ¬ IsPflAcct pid a)
    (frame : AccountFrame c (commitTx c metas signers sPost) (fun key =>
      key = b.key l ∨ key = b.key r ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a)) :
    TradeCreditEvidence b sPost d l r := by
  have header {i : Fin n} {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) :=
    owned_hdr_unchanged b mem (fun j hj => (foreign j hj).1) o
  have allMem := mem_cpi_dirty b mem
  have backward := commitTx_no_new_portfolios b (b.key l) (b.key r) allMem (by
    intro i hi _
    rcases List.mem_append.mp hi with hc | hd
    · exact Or.inr (Or.inr (foreign i hc).2)
    · rcases data i hd with rfl | rfl | rfl | hm
      · exact Or.inr (Or.inr (dex.not_pfl_post (by decide) (header dex)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((market i hm).not_pfl_post (by decide) (header (market i hm)))))
  have dexFrame : ∀ key a, key ≠ b.key d → c.accts key = some a → IsDexAcct pid a →
      (commitTx c metas signers sPost).accts key = some a := fun key a ne old live =>
    (b.commitTx_untouched_of_memStackOr rfl allMem (fun i _ eq mem => by
      have old' : c.accts (b.key i) = some a := eq ▸ old
      rcases List.mem_append.mp mem with hc | hd
      · obtain ⟨⟨_, lookup, owner⟩, _⟩ := foreign i hc
        exact acct_clash (·.owner) lookup old' rfl live.1 owner
      · rcases data i hd with rfl | rfl | rfl | hm
        · exact ne eq.symm
        all_goals first
          | exact acct_clash (·.data.size) left.old old' left.is.2.1 live.2.1 (by decide)
          | exact acct_clash (·.data.size) right.old old' right.is.2.1 live.2.1 (by decide)
          | exact acct_clash (·.data.size) (market i hm).old old' (market i hm).is.2.1 live.2.1 (by decide))
      (notNew_of_present old)).trans old
  exact ⟨dex, left, right, different, header dex, header left, header right,
    lp, rp, ld, rd, credit, frame, backward, dexFrame⟩

theorem dataSlots_frame {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨dex.valid, mkt.valid, left.valid, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨dex.valid, mkt.valid, right.valid, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩, disj left right lr⟩

theorem dataSlots_wall {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO) :
    ∀ x, QuadWall (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) x →
      b.inDirtyDataSlots [d.val, m.val, l.val, r.val] x := by
  have fits := And.intro dex.fits (And.intro mkt.fits (And.intro left.fits right.fits))
  have nds := And.intro dex.nd (And.intro mkt.nd (And.intro left.nd right.nd))
  unfold QuadWall
  svm_wall_sub
/-- A pure two-way choice feeding a continuation: keep only the continuation. -/
private theorem pure_ite_bind {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
/-! ### 6. Op 23 (`handleTradeWithMatcher_pres` & `handleTradeWithMatcher_h2b_im_enforced`) and Op 11 -/
section Op23Matcher
abbrev fullBundle {c metas signers ix}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) :=
  CommitCoverage.fullBundle (progId := progId) hB
private theorem checked_portfolio_dex {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i j : Fin n} (nd : b.nonDup j = true)
    (check : readPubkey b.sPre (b.dataPtr i.val + PortfolioHeader.dexOff) =
      readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val))) :
    (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex = b.key j :=
  (portfolio_dex_projection _ _).trans (check.trans (b.lift_read_keyPtr nd))

private theorem checked_portfolio_dex_cpi {c metas signers ix pid n}
    (b : TxSlotBundle c metas signers ix pid n) {i j : Fin n} {hCpi : VerifyCpiHandler}
    (nd : b.nonDup j = true)
    (check : readPubkey (b.sPreCpi hCpi) (b.dataPtr i.val + PortfolioHeader.dexOff) =
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr j.val))) :
    (PortfolioHeader.read b.sPre (b.dataPtr i.val)).dex = b.key j := by
  have same (ptr : Ptr) : readPubkey (b.sPreCpi hCpi) ptr = readPubkey b.sPre ptr :=
    congrArg (memReadPubkey · ptr) (b.sPreCpi_mem hCpi)
  exact checked_portfolio_dex b nd ((same _).symm.trans (check.trans (same _)))

private theorem trade_account_frame {c metas signers ix pid} {sPost : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (len : 6 ≤ metas.length)
    (dex : Owned (fullBundle bounds pid) ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (market : Owned (fullBundle bounds pid) ⟨1, by omega⟩ Market.size MAGIC_MARKET)
    (memory : MemStackOr (fullBundle bounds pid).sPre sPost
      ((fullBundle bounds pid).inDirtyDataSlots [0, 1, 2, 4])) :
    AccountFrame c (commitTx c metas signers sPost) (fun key =>
      key = (fullBundle bounds pid).key ⟨2, by omega⟩ ∨
      key = (fullBundle bounds pid).key ⟨4, by omega⟩ ∨
      ∃ a, c.accts key = some a ∧ ¬ IsPflAcct pid a) := by
  apply accountFrame_of_avoid bounds rfl memory
  apply SlotsAvoid.of_dirtyDataSlots
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with eq | eq | eq | eq
  · rw [show i = ⟨0, by omega⟩ from Fin.ext eq]
    exact Or.inr (Or.inr (owned_nonPfl dex (by decide)))
  · rw [show i = ⟨1, by omega⟩ from Fin.ext eq]
    exact Or.inr (Or.inr (owned_nonPfl market (by decide)))
  · exact Or.inl (congrArg (fullBundle bounds pid).key (Fin.ext eq))
  · exact Or.inr (Or.inl (congrArg (fullBundle bounds pid).key (Fin.ext eq)))

theorem nonDup_of_marker_above {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) {j : Nat} (hj : j < metas.length)
    {s : SvmState} (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hMark : s.mem ((fullBundle hB progId).slotPtr j) = ABI.nonDupMarker) :
    (fullBundle hB progId).nonDup ⟨j, hj⟩ = true :=
  have hv := (fullBundle hB progId).validInput
  have hj' : j < (fullBundle hB progId).specs.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using hj
  (CommitCoverage.full_nonDup hB _).2 (nonDup_of_marker_on_validInput hv hj' ((hAbv _ (by
    rw [hv.accPtr_toNat (Nat.le_of_lt hj')]
    omega)).symm.trans hMark))
theorem checkOwnedMagic_fields {acc : AccountView} {pid : Ptr} {sz : UInt64} {mg : UInt32} {err : UInt64}
    {s s' : SvmState} (h : checkOwnedMagic acc pid sz mg err s = .ok () s') :
    readPubkey s (AccountView.ownerPtr acc) = readPubkey s pid ∧
      s.readU64 (acc + ABI.accDataLenOffset) = sz ∧ s.readU32 (AccountView.dataPtr acc) = mg ∧ s' = s := by
  svm_symexec h using [@checkOwnedMagic, @checkMagic]
  exact ⟨howned, howned_1, howned_2, hpost⟩
theorem prep_arith {mktArr reqBuf i : UInt64} (hi : i.toNat < 8) (hRM : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hM : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat) :
    (i + 1).toNat = i.toNat + 1 ∧ (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 ∧
      (reqBuf + 32 + i * 48).toNat = reqBuf.toNat + 32 + i.toNat * 48 ∧ UInt64.ofNat (i.toNat * 8) = i * 8 := by
  have : STACK_MEM_HI.toNat = 12884901888 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals u64_arith
theorem step_checkDistinct {β : Type} {r : β} {s t : SvmState} {arr mid n : UInt64}
    {f : Unit → SolanaM β} (run : (checkDistinctMarketIdLoop arr mid 0 n >>= f) s = .ok r t) :
    f () s = .ok r t := by
  obtain ⟨⟨⟩, u, scan, rest⟩ := (bind_ok_iff ..).mp run
  have same (i : UInt64) : PureM (checkDistinctMarketIdLoop arr mid i n) := by
    induction i using checkDistinctMarketIdLoop.induct (count := n) with
    | case1 i hi ih =>
      rw [checkDistinctMarketIdLoop, dite_eq_left hi]
      exact .bind (.loadU64 _ _) fun _ => .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
    | case2 i hi =>
      rw [checkDistinctMarketIdLoop, dite_eq_right hi]
      exact PureM.pure _
  exact same 0 _ _ _ scan ▸ rest
theorem prepMatcherOffersLoop_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey)
    {mktArr reqBuf ctxBuf k afterMkts : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hCtxLo : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = (fullBundle hB progId).sPre.mem x)
    (hCtx1 : s.readU64 (ctxBuf + 8) = (fullBundle hB progId).progIdPtr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = mktArr)
    (hCtx4 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx5 : s.readU64 (ctxBuf + 40) = k)
    (hOk : prepMatcherOffersLoop ((fullBundle hB progId).slotPtr (6 + i.toNat)) ctxBuf i s = .ok afterMkts sEnd) :
    sEnd.stackSp = s.stackSp ∧ sEnd.cpiHandler = s.cpiHandler ∧
    (∀ x : UInt64, x.toNat < reqBuf.toNat + 32 ∨ mktArr.toNat + 64 ≤ x.toNat ∨
      reqBuf.toNat + 416 ≤ x.toNat ∧ x.toNat < mktArr.toNat + i.toNat * 8 → sEnd.mem x = s.mem x) ∧
    afterMkts = (fullBundle hB progId).slotPtr (6 + k.toNat) ∧
    (∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      ∃ hj : 6 + j < metas.length,
        sEnd.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j) ∧
        Owned (fullBundle hB progId) ⟨6 + j, hj⟩ Market.size MAGIC_MARKET) := by
  generalize hcur : (fullBundle hB progId).slotPtr (6 + i.toNat) = cur at hOk
  induction cur, i using prepMatcherOffersLoop.induct generalizing s with
  | case1 cur i hi8 ih =>
    let b := fullBundle hB progId
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [prepMatcherOffersLoop, dite_eq_left hi8] at hOk
    subst hcur
    by_cases hik : i < k
    · have hHi : STACK_MEM_HI.toNat = 12884901888 := rfl
      have hLo : ACC_MEM_LO.toNat = 17179869184 := rfl
      have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      have hjLt : 6 + i.toNat < metas.length := by omega
      obtain ⟨hI1, hMkt, hR, hOf⟩ := prep_arith hiNat hReqMkt hMktHi
      svm_symexec +split hOk using [@isNonDupAcc, @checkOwnedMagic, @checkMagic, step_checkDistinct]
      simp only [hCtx1, hCtx3, hCtx4] at hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ howned
      have hW : memEqOutside s₉.mem s.mem
          (fun x => inSpan (mktArr + i * 8) 8 x ∨ inSpan (reqBuf + 32 + i * 48) 48 x) := by
        svm_frame_close
      have hC (off : UInt64) (h : off.toNat + 8 ≤ 56) : s₉.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := by
        have : (ctxBuf + off).toNat = ctxBuf.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
        svm_frame_close
      have hS : s₉.readU64 (mktArr + i * 8) = b.slotPtr (6 + i.toNat) := by svm_frame_close
      have hAbv9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s₉.mem x = b.sPre.mem x := fun x hx =>
        (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega).trans (hAbv x hx)
      have hNd := nonDup_of_marker_above hB progId hjLt hAbv hreq
      obtain ⟨hGe6, hNW6, -, -, -, -, -, -, hWb, -⟩ := b.slot_info hNd
      have hPid := b.disj_progId hNd
      have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      dsimp only [b] at hGe6 hNW6 hPid
      have at_ (o : Nat) := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).slotPtr (6 + i.toNat)) (k := o)
      have e2 : (_ + ABI.accIsWritableOffset).toNat = _ := at_ 2 (by omega)
      have e80 : (_ + ABI.accDataLenOffset).toNat = _ := at_ 80 (by omega)
      obtain ⟨mAcct, hmSome, hmOwn, hmSz, hmMag, -⟩ := b.unpack_owned_magic_slot_of_agree
        hNd (by decide) (fun x hx => hAbv x (Nat.le_trans hGe6 hx.1))
        (howned.trans ((readPubkey_eq_of_memEqRange (by omega) fun x ⟨hx, _⟩ => hAbv x (by omega)).trans b.lift_progId))
        howned_1 howned_2
      obtain rfl := AgaveAuto.acctOrEmpty_eq_of_lookup hmSome
      have hNxt : nxt = b.slotPtr (6 + (i + 1).toNat) := by
        have h1 := ((nextCursor_ok_iff _ _ _ _).mp hcursor).2
        have h2 := ((nextCursor_ok_iff _ _ _ _).mp (b.nextCursor_at hjLt)).2
        rw [show 6 + (i + 1).toNat = 6 + i.toNat + 1 by omega, h2, h1, show s₉.readU8 _ = _ from hAbv9 _ (by omega),
          readU64_eq_of_memEqRange (s2 := b.sPre) (by omega) fun x ⟨hx, _⟩ => hAbv9 x (by omega)]
        rfl
      obtain ⟨hEndSp, hEndHdl, hEndOut, hAfterMkts, hEndMkts⟩ :=
        ih nxt (by omega) hAbv9 ((hC 8 (by decide)).trans hCtx1)
          ((hC 24 (by decide)).trans hCtx3) ((hC 32 (by decide)).trans hCtx4) ((hC 40 (by decide)).trans hCtx5)
          hNxt.symm hOk
      subst hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
      refine ⟨hEndSp, hEndHdl, fun x hx => (hEndOut x (by omega)).trans (hW x fun h => by
          simp only [inSpan, UInt64.reduceToNat] at h
          omega), hAfterMkts, fun j hj1 hj2 => ?_⟩
      by_cases hji : j = i.toNat
      · subst hji
        exact ⟨hjLt, hOf ▸ (readU64_eq_of_mem_agree (by omega) fun x ⟨lo, hi⟩ => hEndOut x (by omega)).trans hS, hNd,
          hWb.mp fun h0 => hrequireWritable ((hAbv _ (by omega)).trans h0), hmSome, hmOwn, hmSz, hmMag⟩
      · exact hEndMkts j (by omega) hj2
    · svm_symexec hOk
      have hik := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hik)
      subst hret hpost
      exact ⟨rfl, rfl, fun _ _ => rfl, by rw [show i.toNat = k.toNat by omega], fun j _ _ => by omega⟩
  | case2 cur i hi8 =>
    rw [prepMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    have hi8 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)
    change 8 ≤ i.toNat at hi8
    exact ⟨rfl, rfl, fun _ _ => rfl, by rw [← hcur, show i.toNat = k.toNat by omega], fun j _ _ => by omega⟩
theorem packedLen_pos {k tag : UInt64} (hk : k.toNat ≤ 8) (hT : tag.toNat < 2 ^ 8) :
    1 ≤ ((((32 + k * 48) <<< 8) ||| tag) >>> 8).toNat := by
  have hz : tag >>> 8 = 0 := UInt64.toNat_inj.mp (by svm_u64_arith)
  rw [UInt64.shiftRight_or, hz, UInt64.or_zero]
  svm_u64_arith
/-- An account above the stack with room for its data and the realloc margin. -/
private def AccFits (s : SvmState) (a : AccountView) : Prop :=
  ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (Harness.readAccDataLen s a).toNat + 10240 < 2 ^ 64
open CpiInvokeAuto

/-- The matcher `callExternalSigned` with the context slot writable and at most two read-only bundle slots:
    stack pointer, context-dirty frame, preservation of every live `CallerStackWindow` and SPL-freedom. -/
theorem matcherCall_spec {c metas signers ix progId k} {b : TxSlotBundle c metas signers ix progId k}
    {hCpi : VerifyCpiHandler} {req len n : UInt64} {a1 a2 : AccountView} {s s' : SvmState} (i4 i5 i1 i2 : Fin k)
    (hn : n = 1 ∨ n = 3 ∧ (b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val) ∧ b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val)
    (hNd4 : b.nonDup i4 = true) (hNd5 : b.nonDup i5 = true) (hPol : CpiPolicyAgave progId hCpi)
    (hHdl : s.cpiHandler = hCpi) (hSpLo : 257 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqLo : s.stackSp.toNat ≤ req.toNat)
    (hReq : s.mem req = 2) (hLen : 1 ≤ len.toNat)
    (hPre : MemStackOr b.sPre s (b.inDirtySlots []))
    (h : callExternalSigned (b.slotPtr i4.val) ⟨req, len⟩ n (b.slotPtr i5.val) 1 a1 0 a2 0 s = .ok () s') :
    s'.stackSp = s.stackSp - 256 ∧ MemStackOr b.sPre s' (b.inDirtySlots [i5.val]) ∧
      (∀ p len, CallerStackWindow s p len → AccMemUnchanged s s' p len) ∧
      b.key i4 ≠ splTokenProgId := by
  have hData : MemStackOr b.sPre s (TxCommitFrame.dirtyData b []) := hPre.weaken fun _ ⟨_, hj, _⟩ => nomatch hj
  have hHdr {j : Fin k} (hnd : b.nonDup j = true) := b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) hData hnd
  have hFits (j : Fin k) (hnd : b.nonDup j = true) : AccFits s (b.slotPtr j.val) := by
    have := b.slot_info hnd
    have hMax : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    refine ⟨this.1, ?_⟩
    rw [readAccDataLen_of_dataFrame hData hnd]
    omega
  have h4 := b.slot_info hNd4
  have frame := b.callExternalSigned_bundle_preserves_other_slots n i1 0 a1 i2 0 a2 hNd5 hPre (hHdr hNd5)
    (fun h2 => (hn.resolve_left fun h1 => absurd (h1 ▸ h2) (by decide)).2.1.elim fun nd e => ⟨nd, e, hHdr nd⟩)
    (fun h3 => (hn.resolve_left fun h1 => absurd (h1.symm.trans h3) (by decide)).2.2.elim fun nd e =>
      ⟨nd, e, hHdr nd⟩) hSpLo hSpHi h
  let entries := typedEntries n (b.slotPtr i5.val) a1 a2 1 0 0
  obtain ⟨fits, size⟩ : (∀ a ∈ entries.map Prod.fst, AccFits s a) ∧ (entries.map Prod.fst).length ≤ 3 := by
    rcases hn with rfl | ⟨rfl, ⟨nd1, rfl⟩, nd2, rfl⟩
    all_goals simpa [entries, typedEntries] using
      (by first | exact hFits _ hNd5 | exact ⟨hFits _ hNd5, hFits _ nd1, hFits _ nd2⟩)
  obtain ⟨u, success, ok, wire, step⟩ := typedExternal_spec ⟨by omega, hSpHi⟩ (fun e he =>
    have ⟨lo, fit⟩ := fits e.1 (List.mem_map_of_mem he)
    ⟨lo, by omega⟩) h
  have buf : (s.stackSp - 256 + 88).toNat = s.stackSp.toNat - 256 + 88 := by u64_arith
  refine ⟨frame.1, by simpa [TxSlotBundle.extDirtySlots] using frame.2.2.2.2.2.2.1, fun p len window =>
    wire.preserve_caller_stack step window (show (s.stackSp - 256 + 88).toNat + 56 * (entries.map Prod.fst).length ≤ _
      by omega) (fun a ha => ?_) fun a ha => .inr (.inr ?_), fun spl => ?_⟩
  · have ⟨lo, fit⟩ := fits a ha
    exact ⟨Nat.le_trans (by decide) lo, by omega⟩
  · have ⟨lo, fit⟩ := fits a ha
    have inc : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    unfold Harness.readAccDataLen at fit
    rw [dataPtr_toNat_of_lt (by omega)]
    omega
  · let inv := (⟨s.stackSp - 256, s.stackSp - 256 + 88, n, 0, 0⟩ : CpiCallArgs).inv u
    have token := (isSplTokenV1Inv_iff_readPubkey u inv).mpr ((wire.programKey ⟨h4.1, by omega⟩ hSpHi).trans
      (((b.slot_hdr_info_of_unchanged hNd4 (hHdr hNd4)).1).trans spl))
    have policy := hPol.1 u.mem inv (Or.inl token)
    rw [← hHdl, success] at policy
    obtain ⟨w0, w1, w2, w3⟩ := token
    have positive : ¬ inv.dataLen < 1 := fun lt =>
      Nat.not_lt.mpr hLen (UInt64.lt_iff_toNat_lt.mp ((show inv.dataLen = len from wire.dataLen) ▸ lt))
    have opcode : u.mem inv.dataPtr = 2 := wire.dataPtr ▸ (wire.above req hReqLo).trans hReq
    unfold defaultCpiHandler at policy
    split at policy
    · cases policy
    · simp (config := { decide := true }) only [w0, w1, w2, w3, CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1,
        CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3, positive, opcode, Prod.mk.injEq, false_and, ↓reduceIte] at policy
/-- H2b per-opening-leg IM enforcement trace across `settleMatcherOffersLoop`:
    extends `TypedTradeAndLiqSpecs.MatcherSettlement` with BOTH mode 4 (`NettedOpenImEnforced`)
    and mode 0 (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    checked at intermediate exit `corePost` BEFORE entering the next leg `(i + 1)`. -/
inductive MatcherSettlementIm (dex taker lp ctx : Ptr) : UInt64 → SvmState → SvmState → Prop
  | done {i : UInt64} {s : SvmState} :
      (i.toNat ≥ 8 ∨ s.readU64 (ctx + 24) ≤ i) → MatcherSettlementIm dex taker lp ctx i s s
  | leg {i : UInt64} {s quotePost corePre corePost post : SvmState}
      {market args quotePtr maxQty limitPrice price qty : UInt64} {mode buy : UInt8}
      {long short : Ptr} :
      i.toNat < 8 →
      i < s.readU64 (ctx + 24) →
      validateMatcherLeg quotePtr maxQty limitPrice buy s = .ok (price, qty) quotePost →
      0 < price → price ≤ MAX_PRICE → 0 < qty → qty ≤ maxQty →
      (limitPrice ≠ 0 → buy ≠ 0 → price ≤ limitPrice) →
      (limitPrice ≠ 0 → buy = 0 → limitPrice ≤ price) →
      ((mode = 4 ∧ tradeNettedCore dex market long short args corePre = .ok () corePost ∧
          NettedOpenImEnforced market long short args corePre corePost) ∨
        (mode ≠ 4 ∧ tradeCore dex market long short args corePre = .ok () corePost ∧
          (mode = 0 → PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot))) →
      MatcherSettlementIm dex taker lp ctx (i + 1) corePost post →
      MatcherSettlementIm dex taker lp ctx i s post
theorem MatcherSettlementIm.toMatcherSettlement {dex taker lp ctx : Ptr} {i : UInt64} {s post : SvmState}
    (h : MatcherSettlementIm dex taker lp ctx i s post) :
    Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement dex taker lp ctx i s post := by
  induction h with
  | done hDone => exact .done hDone
  | leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 hCore _ ih =>
    exact .leg hi hk hV hP1 hP2 hQ1 hQ2 hL1 hL2 (hCore.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩) ih
/-- A clean serialized slot retains every prefix of its account data. -/
theorem cleanSlotData {c metas signers ix pid n} (b : TxSlotBundle c metas signers ix pid n)
    {s t : SvmState} {dirty : List Nat} (frame : MemStackOr s t (b.inDirtySlots dirty))
    {i : Fin n} (nd : b.nonDup i = true) (clean : i.val ∉ dirty)
    {size : Nat} (fit : size ≤ (b.acct i).data.size) {x : Ptr} (hx : inSpanNat (b.dataPtr i.val) size x) :
    t.mem x = s.mem x := by
  have room := (b.slot_info nd).2.1
  have size : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := Nat.mod_eq_of_lt (by omega)
  exact ((b.slot_unchanged_of_memStackOr frame nd clean).2 x
    ⟨hx.1, size.symm ▸ Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left fit _)⟩).symm
section MatcherSettlement
variable {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}

theorem settleMatcherOffersLoop_spec_full
    {progId : Pubkey} (b : TxSlotBundle c metas signers ix progId metas.length)
    {mktArr ctxBuf k argsBuf : Ptr} {i : UInt64} {s sEnd : SvmState}
    (hiLe : i.toNat ≤ k.toNat) (hkLe : k.toNat ≤ 8) (hMLen : 6 + k.toNat ≤ metas.length)
    (hArgsFit : argsBuf.toNat + 32 ≤ ctxBuf.toNat)
    (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hSpLo : (8 - i.toNat) * 3368 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ argsBuf.toNat)
    (hCtx1 : s.readU64 (ctxBuf + 8) = mktArr)
    (hCtx3 : s.readU64 (ctxBuf + 24) = k)
    (hCtx4 : s.readU64 (ctxBuf + 32) = argsBuf)
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX) (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (hMkt : ∀ j : Nat, (hj : j < k.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (hRd : ∀ j : Nat, i.toNat ≤ j → j < k.toNat →
      s.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j))
    (hOk : settleMatcherOffersLoop (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s = .ok () sEnd) :
    DexPres (Dex.read s (b.dataPtr 0)) (Dex.read sEnd (b.dataPtr 0)) ∧
    PflPres s sEnd (b.dataPtr 1) ∧
    PflPres s sEnd (b.dataPtr 3) ∧
    (∀ j : Nat, j < k.toNat →
      MktPres (Market.read s (b.dataPtr (6 + j)))
        (Market.read sEnd (b.dataPtr (6 + j)))) ∧
    MemBelowBoundOr (argsBuf.toNat + 32) s sEnd
      (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
    TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s sEnd 0 ∧
    MatcherSettlementIm (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 3) ctxBuf i s sEnd ∧
    (∀ j : Nat, j < k.toNat →
      (Market.read sEnd (b.dataPtr (6 + j))).buffer = (Market.read s (b.dataPtr (6 + j))).buffer ∧
      (Market.read sEnd (b.dataPtr (6 + j))).cumBadDebtPaid =
        (Market.read s (b.dataPtr (6 + j))).cumBadDebtPaid) := by
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHi64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have mkDone {i : UInt64} {s : SvmState} (hDone : i.toNat ≥ 8 ∨ s.readU64 (ctxBuf + 24) ≤ i) :
      DexPres (Dex.read s (b.dataPtr 0)) (Dex.read s (b.dataPtr 0)) ∧
      PflPres s s (b.dataPtr 1) ∧ PflPres s s (b.dataPtr 3) ∧
      (∀ j : Nat, j < k.toNat → MktPres (Market.read s (b.dataPtr (6 + j))) (Market.read s (b.dataPtr (6 + j)))) ∧
      MemBelowBoundOr (argsBuf.toNat + 32) s s (b.inDirtyDataSlots (0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·))) ∧
      TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s s 0 ∧
      MatcherSettlementIm (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) ctxBuf i s s ∧
      (∀ j : Nat, j < k.toNat →
        (Market.read s (b.dataPtr (6 + j))).buffer = (Market.read s (b.dataPtr (6 + j))).buffer ∧
        (Market.read s (b.dataPtr (6 + j))).cumBadDebtPaid =
          (Market.read s (b.dataPtr (6 + j))).cumBadDebtPaid) :=
    ⟨.refl _, .refl _ _, .refl _ _, fun _ _ => .refl _, .refl _ _ _, (Int.add_zero _).symm, .done hDone,
      fun _ _ => ⟨rfl, rfl⟩⟩
  induction i using settleMatcherOffersLoop.induct generalizing s with
  | case1 i hi8 ih =>
    have hiNat : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi8
    rw [settleMatcherOffersLoop, dite_eq_left hi8] at hOk
    svm_peel_body hOk
    rcases TypedTradeAndLiqSpecs.ifRun hOk with ⟨hik, hOk⟩ | ⟨hik, hOk⟩
    · have hikNat : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp (hCtx3 ▸ hik)
      have hI1 := LoopAuto.idx_succ_toNat hi8
      have hArgs32Lt : argsBuf.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
      have market := hMkt i.toNat hikNat
      svm_peel_body hOk
      rw [hCtx1, hCtx4, show i * 8 = UInt64.ofNat (i.toNat * 8) by simp, hRd i.toNat (Nat.le_refl _) hikNat] at hOk
      generalize s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18)) = mode at hOk
      obtain ⟨⟨price, qty⟩, s11, hVal, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨-, -, hP1, hP2, hQ1, hQ2, hL1, hL2, hs11⟩ := TypedTradeAndLiqSpecs.matcherLeg_valid hVal
      subst s11
      svm_symexec hOk 5
      have hPreMem16 : MemBelowBoundOr (argsBuf.toNat + 32) s s₅ (fun _ => False) := by
        change SymExec.MemBelowBoundOr _ _ _ _
        svm_frame_close
      have hSp16 := Nat.le_antisymm hstack.2 hstack.1
      have hMode16 : s₅.readU8 (argsBuf + TradeArgs.modeOff) = mode := by
        have low : s₂.readU8 (argsBuf + 8) = mode := by
          simp [hs₂, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8, SvmState.readU8,
            UInt64.add_assoc]
        rw [show TradeArgs.modeOff = 8 from rfl, ← low]
        svm_frame_close
      have qfBase := dataSlots_frame dex market left right (by simp +arith) (by simp) (by simp) (by simp +arith)
        (by simp +arith) (by simp)
      have hQuad16 := MemBelowBoundOr.quad_unchanged qfBase hArgs32Lt hPreMem16
      simp only [← Bool.cond_eq_ite (s.readU8 (s.readU64 (ctxBuf + 0) + (2 + i * 18 + 1)) != 0)] at hOk
      replace hOk := apply_ite (fun m : SolanaM Unit => m >>= _) (mode == 4) .. ▸ hOk
      obtain ⟨⟨⟩, corePost, run, hOk⟩ := (bind_ok_iff ..).mp hOk
      obtain ⟨q, coreCase⟩ := tradeDispatch_spec _ qfBase ⟨by omega, by omega⟩ run
      have hSpNext : (8 - (i + 1).toNat) * 3368 ≤ s₅.stackSp.toNat - 3368 := by
        rw [hI1, Nat.sub_add_eq, Nat.sub_one_mul, hSp16]
        exact Nat.sub_le_sub_right hSpLo 3368
      have hTotMem : MemBelowBoundOr (argsBuf.toNat + 32) s corePost (b.inDirtyDataSlots [0, 6 + i.toNat, 1, 3]) :=
        (hPreMem16.weaken (Nat.le_refl _) (fun _ hF => False.elim hF)).trans_same
          (MemBelowBoundOr.weaken (by omega) (dataSlots_wall dex market left right) q.frame.mem)
      have hStackRd (p : UInt64) (off : Nat) (hLo : argsBuf.toNat + 32 ≤ p.toNat)
          (hHi : p.toNat + off + 8 ≤ STACK_MEM_HI.toNat) :
          corePost.readU64 (p + UInt64.ofNat off) = s.readU64 (p + UInt64.ofNat off) := by
        have hpo := u64_add_ofNat_toNat_noWrap (a := p) (k := off) (by omega)
        refine HandlerAuto.MemBelowBoundOr.readU64_eq_of_disj hTotMem (by omega) (by omega) fun x hx h => ?_
        obtain ⟨j, -, nd, hj⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
        have := (b.slot_info nd).1
        simp only [inSpan, UInt64.reduceToNat] at hx
        unfold inSlotFull inSpanNat at hj
        omega
      obtain ⟨hDRec, hP1Rec, hP3Rec, hMRec, hMemRec, hCreditRec, hImRec, hBdRec⟩ :=
        ih (s := corePost) (by omega) (Nat.le_trans hSpNext q.frame.stack.1) (Nat.le_trans q.frame.stack.2 (by omega))
          ((hStackRd ctxBuf 8 (by omega) (by omega)).trans hCtx1)
          ((hStackRd ctxBuf 24 (by omega) (by omega)).trans hCtx3)
          ((hStackRd ctxBuf 32 (by omega) (by omega)).trans hCtx4) dex left right
          hMkt (fun j hj1 hj2 => (hStackRd mktArr (j * 8) (by omega) (by omega)).trans (hRd j (by omega) hj2))
          hOk
      have hStepSub : [0, 6 + i.toNat, 1, 3] ⊆ 0 :: 1 :: 3 :: (List.range k.toNat).map (6 + ·) := by
        simp [hikNat]
      have beforeCredit : TradeCreditFlow (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 3) s s₅ 0 := by
        unfold TradeCreditFlow
        rw [hQuad16.1, hQuad16.2.2.1, hQuad16.2.2.2.1]
        simp only [Int.add_zero]
      have credit := beforeCredit.trans (q.credit.trans hCreditRec)
      refine ⟨(hQuad16.1 ▸ q.effect.dex).trans hDRec, (hQuad16.2.2.2.2.2.2.1.trans q.effect.pl).trans hP1Rec,
        (hQuad16.2.2.2.2.2.2.2.trans q.effect.ps).trans hP3Rec, fun j hj1 => ?_,
        (hTotMem.weaken (Nat.le_refl _) fun _ ⟨idx, hm, hn, hin⟩ => ⟨idx, hStepSub hm, hn, hin⟩).trans_same hMemRec,
        by simpa only [Int.add_zero] using credit,
        .leg hiNat hik hVal hP1 hP2 hQ1 hQ2 hL1 hL2
          (coreCase.imp id fun ⟨hm, hr, hi⟩ => ⟨hm, hr, fun e => hi (hMode16.trans e)⟩) hImRec, fun j hj1 => ?_⟩
      · by_cases hji : j = i.toNat
        · subst hji
          exact (hQuad16.2.1 ▸ q.effect.mkt).trans (hMRec _ hj1)
        · have other := hMkt j hj1
          exact (Market.read_eq_of_mem_agree other.valid fun x hx =>
            cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              other.nd (by simp +arith [hji]) other.fits hx) ▸ hMRec j hj1
      · by_cases hji : j = i.toNat
        · subst hji
          have h1 := hQuad16.2.1 ▸ q.effect.badDebt
          have h2 := hBdRec _ hj1
          exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
        · have other := hMkt j hj1
          exact (Market.read_eq_of_mem_agree other.valid fun x hx =>
            cleanSlotData b ((hTotMem.to_memStackOr hArgs32Lt).weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
              other.nd (by simp +arith [hji]) other.fits hx) ▸ hBdRec j hj1
    · obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
      exact mkDone (Or.inr (UInt64.not_lt.mp hik))
  | case2 i hi8 =>
    rw [settleMatcherOffersLoop, dite_eq_right hi8] at hOk
    obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp hOk
    exact mkDone (Or.inl (UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi8)))
end MatcherSettlement

/-- Op 23 request/context buffer setup: geometry, stack-only frame and readbacks before the prep loop. -/
private theorem op23_setup {α : Type} {s t : SvmState} {r : α} {k8 : UInt8} {lp a0 a1 a2 seq : Ptr}
    {f : Ptr → Ptr → Ptr → SolanaM α} (hSp : s.stackSp = STACK_MEM_HI)
    (h : (do
      let curSlot ← Core.Kernels.getClockSlot
      let mktArr ← stackAlloc 64
      let reqBuf ← stackAlloc 416
      let ctxBuf ← stackAlloc 56
      storeU8 reqBuf 0 2
      storeU8 reqBuf 1 k8
      storeU64 reqBuf 8 (← PortfolioHeader.get_capital lp)
      storeU64 reqBuf 16 curSlot
      storeU64 reqBuf 24 seq
      storeU64 ctxBuf 0 a0
      storeU64 ctxBuf 8 a1
      storeU64 ctxBuf 16 a2
      storeU64 ctxBuf 24 mktArr
      storeU64 ctxBuf 32 reqBuf
      storeU64 ctxBuf 40 k8.toUInt64
      storeU64 ctxBuf 48 curSlot
      f mktArr reqBuf ctxBuf) s = .ok r t) :
    ∃ mktArr reqBuf ctxBuf u, f mktArr reqBuf ctxBuf u = .ok r t ∧
      u.stackSp = ctxBuf ∧ u.cpiHandler = s.cpiHandler ∧
      STACK_MEM_HI.toNat - 576 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      MemBelowBoundOr STACK_MEM_HI.toNat s u (fun _ => False) ∧ u.readU8 (reqBuf + 0) = 2 ∧
      u.readU64 (ctxBuf + 8) = a1 ∧ u.readU64 (ctxBuf + 24) = mktArr ∧ u.readU64 (ctxBuf + 32) = reqBuf ∧
      u.readU64 (ctxBuf + 40) = k8.toUInt64 := by
  have hRoom : StackRoom s 576 := by
    rw [StackRoom, hSp]
    decide
  svm_symexec h
  have hsp : s₁₆.stackSp = ctxBuf ∧ s₁₆.cpiHandler = s₁.cpiHandler := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨mktArr, reqBuf, ctxBuf, s₁₆, h, hsp.1, hsp.2.trans hgetClockSlot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [← hSp]
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals try svm_frame_close
  all_goals
    have e2 : s₂.stackSp.toNat = mktArr.toNat := congrArg (fun t => t.stackSp.toNat) hs₂
    have e3 : s₃.stackSp.toNat = reqBuf.toNat := congrArg (fun t => t.stackSp.toNat) hs₃
    have h1 := hSp ▸ hF₁.spLe
    have h2 := hstack.1
    rw [hsp.1, hSp] at h2
    omega
/-- Op 23 post-CPI header check and fresh context/args setup before `settleMatcherOffersLoop`. -/
theorem op23_tail {α : Type} {s t : SvmState} {r : α} {mc seq a0 mktArr k a3 a4 b0 ctxBuf : Ptr}
    {f : Ptr → SolanaM α} (hRoom : StackRoom s 80) (hCtx : s.stackSp.toNat + 256 = ctxBuf.toNat)
    (hHi : ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (h : (do
      validateMatcherHeader mc seq
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 a0
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 k
      storeU64 freshCtx 24 a3
      storeU64 freshCtx 32 a4
      let argsBuf ← stackAlloc 40
      storeU64 argsBuf 32 freshCtx
      storeU64 ctxBuf 0 b0
      storeU64 ctxBuf 8 mktArr
      storeU64 ctxBuf 16 mc
      storeU64 ctxBuf 24 k
      storeU64 ctxBuf 32 argsBuf
      f argsBuf) s = .ok r t) :
    (MatcherRetHeader.read s mc).magic = MAGIC_MRET ∧ (MatcherRetHeader.read s mc).status = 0 ∧
    (MatcherRetHeader.read s mc).seq = seq ∧
    ∃ argsBuf u, f argsBuf u = .ok r t ∧ u.stackSp.toNat = argsBuf.toNat ∧ argsBuf.toNat + 336 = ctxBuf.toNat ∧
      MemBelowBoundOr (ctxBuf.toNat + 40) s u (fun _ => False) ∧ u.readU64 (ctxBuf + 8) = mktArr ∧
      u.readU64 (ctxBuf + 24) = k ∧ u.readU64 (ctxBuf + 32) = argsBuf := by
  svm_symexec h using [validateMatcherHeader]
  have hSp : s₁₃.stackSp = argsBuf ∧ s₆.stackSp.toNat = freshCtx.toNat := by
    subst_vars
    exact ⟨rfl, rfl⟩
  refine ⟨hreq.1.1, hreq.1.2, hreq.2, argsBuf, s₁₃, h, by rw [hSp.1], by omega, ?_, ?_, ?_, ?_⟩
  · change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  all_goals svm_frame_close
/-- Pre-loop state of an Op 23 (`handleTradeWithMatcher`) run: validated prefix, CPI, and header. -/
structure Op23Cpi {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c metas signers ix) (progId : Pubkey) (sPost : SvmState) where
  k8 : UInt8
  reqSeq : UInt64
  reqBuf : Ptr
  ctxBuf : Ptr
  sPrepCpi : SvmState
  afterCpi : SvmState
  settlePre : SvmState
  hk1 : 1 ≤ k8.toUInt64
  hk8 : k8.toUInt64 ≤ MAX_LEGS
  hMLen : 6 + k8.toUInt64.toNat ≤ metas.length
  dex : Owned (fullBundle hB progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX
  taker : Owned (fullBundle hB progId) ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  lp : Owned (fullBundle hB progId) ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO
  mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) →
    Owned (fullBundle hB progId) ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET
  linkL : (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 1)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩
  linkR : (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩
  hProg4Ne : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ progId
  hNotSpl : (fullBundle hB progId).key ⟨4, by omega⟩ ≠ splTokenProgId
  mcAcct : ChainAcct
  hMcSome : c.accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some mcAcct
  hMcOwnEq : mcAcct.owner = (fullBundle hB progId).key ⟨4, by omega⟩
  hCpiWit : ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4)
      ((fullBundle hB progId).slotPtr 5) extra ((fullBundle hB progId).slotPtr 3) reqBuf
      (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () afterCpi) ∨
    cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
      0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi = .ok () afterCpi)
  hMag : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET
  hStat : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0
  hSeq : (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq
  hSettleMemPre : MemStackOr (fullBundle hB progId).sPre settlePre ((fullBundle hB progId).inDirtySlots [5])

private structure Op23LoopPre {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hB : AgaveTxBounds c metas signers ix} {progId : Pubkey} {sPost : SvmState}
    (r : Op23Cpi hB progId sPost) : Prop where
  hNd5 : (fullBundle hB progId).nonDup ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ = true
  hWr5 : metaIsWritable metas
    ((fullBundle hB progId).key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩) = true
  h5Ge : ACC_MEM_LO.toNat ≤ ((fullBundle hB progId).slotPtr 5).toNat
  h5NW : ((fullBundle hB progId).slotPtr 5).toNat + 88 +
    ((fullBundle hB progId).acct ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩).data.size +
    ABI.maxPermittedDataIncrease.toNat < 2 ^ 64
  hMcSz : 16 + r.k8.toUInt64.toNat * 16 ≤
    ((fullBundle hB progId).acct ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩).data.size
  hLoopPre : ∃ mktArr argsBuf : Ptr,
    argsBuf.toNat + 32 ≤ r.ctxBuf.toNat ∧ r.ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧ r.ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat ∧
    (8 - 0) * 3368 ≤ r.settlePre.stackSp.toNat ∧ r.settlePre.stackSp.toNat ≤ argsBuf.toNat ∧
    r.settlePre.readU64 (r.ctxBuf + 8) = mktArr ∧
    r.settlePre.readU64 (r.ctxBuf + 24) = r.k8.toUInt64 ∧
    r.settlePre.readU64 (r.ctxBuf + 32) = argsBuf ∧
    (∀ j : Nat, j < r.k8.toUInt64.toNat →
      r.settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)) ∧
    MemBelowBoundOr (r.ctxBuf.toNat + 40) r.afterCpi r.settlePre (fun _ => False) ∧
    settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) r.ctxBuf 0 r.settlePre = .ok () sPost

/-- Post-loop decomposition of an Op 23 (`handleTradeWithMatcher`) run. -/
structure Op23Post {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hB : AgaveTxBounds c metas signers ix} {progId : Pubkey} {sPost : SvmState}
    (cpi : Op23Cpi hB progId sPost) : Prop where
  hDOut : DexPres (Dex.read cpi.settlePre ((fullBundle hB progId).dataPtr 0))
    (Dex.read sPost ((fullBundle hB progId).dataPtr 0))
  hP1Out : PflPres cpi.settlePre sPost ((fullBundle hB progId).dataPtr 1)
  hP3Out : PflPres cpi.settlePre sPost ((fullBundle hB progId).dataPtr 3)
  hMktsOut : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    MktPres (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j)))
      (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j)))
  hLoopStack : MemStackOr cpi.settlePre sPost
    ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: (List.range cpi.k8.toUInt64.toNat).map (6 + ·)))
  hLoopCredit : TradeCreditFlow ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
    ((fullBundle hB progId).dataPtr 3) cpi.settlePre sPost 0
  hImTrace : MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
    ((fullBundle hB progId).dataPtr 3) cpi.ctxBuf 0 cpi.settlePre sPost
  hSlot5Magic : ∀ a',
    (commitTx c metas signers sPost).accts
      ((fullBundle hB progId).key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩) = some a' →
    a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET
  hDPreEq : Dex.read cpi.settlePre ((fullBundle hB progId).dataPtr 0) =
    Dex.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 0)
  hLPreEq : PortfolioHeader.read cpi.settlePre ((fullBundle hB progId).dataPtr 1) =
    PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 1)
  hRPreEq : PortfolioHeader.read cpi.settlePre ((fullBundle hB progId).dataPtr 3) =
    PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 3)
  hP1Pre : PflPres (fullBundle hB progId).sPre cpi.settlePre ((fullBundle hB progId).dataPtr 1)
  hP3Pre : PflPres (fullBundle hB progId).sPre cpi.settlePre ((fullBundle hB progId).dataPtr 3)
  hMktPreEq : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j)) =
      Market.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr (6 + j))
  frame : AccountFrame c (commitTx c metas signers sPost) (fun key =>
    key = (fullBundle hB progId).key ⟨1, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩ ∨
    key = (fullBundle hB progId).key ⟨3, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) cpi.hMLen⟩ ∨
    ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a)
  hLoopPre : ∃ mktArr argsBuf : Ptr,
    argsBuf.toNat + 32 ≤ cpi.ctxBuf.toNat ∧ cpi.ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
    mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
    (8 - 0) * 3368 ≤ cpi.settlePre.stackSp.toNat ∧ cpi.settlePre.stackSp.toNat ≤ argsBuf.toNat ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 8) = mktArr ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 24) = cpi.k8.toUInt64 ∧
    cpi.settlePre.readU64 (cpi.ctxBuf + 32) = argsBuf ∧
    (∀ j : Nat, j < cpi.k8.toUInt64.toNat →
      cpi.settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = (fullBundle hB progId).slotPtr (6 + j)) ∧
    settleMatcherOffersLoop ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) cpi.ctxBuf 0 cpi.settlePre = .ok () sPost
  hMktsBadDebt : ∀ j : Nat, j < cpi.k8.toUInt64.toNat →
    (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j))).buffer =
      (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j))).buffer ∧
    (Market.read sPost ((fullBundle hB progId).dataPtr (6 + j))).cumBadDebtPaid =
      (Market.read cpi.settlePre ((fullBundle hB progId).dataPtr (6 + j))).cumBadDebtPaid

private theorem op23_cpi_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ r : Op23Cpi hB progId sPost, Op23LoopPre r := by
  let b := fullBundle hB progId
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix progId hCpi) ACC_MEM_LO
      b.specs (UInt64.ofNat ix.size) := b.validInputWithCpi hCpi
  have hSpLen : b.specs.length = metas.length := txAccSpecs_length c metas signers
  unfold handleTradeWithMatcher at hRun
  svm_symexec hRun
  cases valid.parseIxOnly_valid.symm.trans hparse
  unfold TradeWithMatcherPrefixAccs.unpack unpack6 at hRun
  rw [bind_assoc] at hRun
  svm_peel_prefix hRun with valid
  dsimp only at hRun hreq_1 hreq_2
  svm_symexec hRun 32 using [pubkeyIsZero]
  cases (valid.nextCursor_at (by omega)).symm.trans hcursor
  generalize (serializeTxWithCpi c metas signers ix progId hCpi).readU8
    (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = k8 at hreq_1 hreq_2 hreq_6 hRun
  simp only [serializeTxWithCpi_readU8, serializeTxWithCpi_readU32, serializeTxWithCpi_readU64,
    serializeTxWithCpi_readPubkey, serializeTxWithCpi_accOwner, serializeTxWithCpi_mem] at *
  have hk1Nat : 1 ≤ k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp hreq_1.1
  have hk8Nat : k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp hreq_1.2
  have hB1 := hB.1
  have hNLe := UInt64.le_iff_toNat_le.mp hreq_2
  simp only [hSpLen, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at hNLe
  have hMLen : 6 + k8.toUInt64.toNat ≤ metas.length := by omega
  let programSlot : Fin metas.length := ⟨4, by omega⟩
  let contextSlot : Fin metas.length := ⟨5, by omega⟩
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPre) fun _ _ => rfl
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ h_nd_0) (by decide) hrequireWritable howned howned_1 howned_2
  have taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨1, by omega⟩ h_nd_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨3, by omega⟩ h_nd_3) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have hNd4 := canonical programSlot h_nd_4
  have hNd5 := canonical contextSlot h_nd_5
  have hProg4Ne : b.key programSlot ≠ progId := fun hEq =>
    hkeyNe_1 ((b.lift_read_keyPtr hNd4).trans (hEq.trans b.lift_progId.symm))
  obtain ⟨h5Ge, h5NW, hI5⟩ := b.slot_info hNd5
  have hMcSz : 16 + k8.toUInt64.toNat * 16 ≤ (b.acct contextSlot).data.size := by
    have fit : _ ≤ (UInt64.ofNat (b.acct contextSlot).data.size).toNat :=
      UInt64.le_iff_toNat_le.mp (hI5.2.2.2.2.1 ▸ hreq_6)
    u64_arith
  obtain ⟨mcAcct, hMcSome⟩ : ∃ a, c.accts (b.key contextSlot) = some a :=
    Option.ne_none_iff_exists'.mp fun h => by simp [TxSlotBundle.acct, Chain.acctOrEmpty, h] at hMcSz
  dsimp only [contextSlot] at h5Ge h5NW hMcSz
  have hMcOwnEq : mcAcct.owner = b.key programSlot := by
    rw [← show b.acct contextSlot = mcAcct from AgaveAuto.acctOrEmpty_eq_of_lookup hMcSome, ← hI5.2.2.1,
      ← b.lift_read_keyPtr hNd4]
    exact hkey_4
  rw [hSpLen] at hRun
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiVal : STACK_MEM_HI.toNat = 0x300000000 := by decide
  obtain ⟨mktArr, reqBuf, ctxBuf, sBefore, hBody, hBefSp, hBefHdl, hCtxLo, hCtxReq, hReqMkt, hMktHi,
    hBefMem, hReq, hBefC1, hBefC3, hBefC4, hBefC5⟩ := op23_setup (h := hRun) rfl
  obtain ⟨afterMkts, sPrepCpi, hPrep, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hPrepSp, hPrepHdl, hPrepOut, rfl, hPrepMkts⟩ :=
    prepMatcherOffersLoop_spec hB progId (i := 0) (k := k8.toUInt64) (Nat.zero_le _) hk8Nat hMLen
      hCtxReq hReqMkt hMktHi (fun x hx => hBefMem x (not_or_intro (by omega) id)) hBefC1 hBefC3 hBefC4 hBefC5 hPrep
  have hPSp := congrArg UInt64.toNat (hPrepSp.trans hBefSp)
  have hPrepMem : MemStackOr b.sPre sPrepCpi (b.inDirtySlots []) :=
    fun x hx => (hPrepOut x (.inr (.inl (Nat.le_trans hMktHi (Nat.le_of_not_lt fun h => hx (Or.inl h)))))).trans
      (hBefMem x fun h => hx (h.imp_right False.elim))
  have hPrepReq : sPrepCpi.mem reqBuf = 2 :=
    (hPrepOut _ (Or.inl (by omega))).trans (by simpa only [SvmState.readU8, UInt64.add_zero] using hReq)
  have callCpi {n tag : UInt64} {a1 a2 : AccountView} {i1 i2 : Fin metas.length} {sAfter : SvmState}
      (htag : tag.toNat < 2 ^ 8)
      (hn : n = 1 ∨ n = 3 ∧ (b.nonDup i1 = true ∧ a1 = b.slotPtr i1.val) ∧ b.nonDup i2 = true ∧ a2 = b.slotPtr i2.val)
      (hBr : callExternalSigned (b.slotPtr 4) ⟨reqBuf, (((32 + k8.toUInt64 * 48) <<< 8) ||| tag) >>> 8⟩ n
        (b.slotPtr 5) 1 a1 0 a2 0 sPrepCpi = .ok () sAfter) :=
    matcherCall_spec programSlot contextSlot i1 i2 hn hNd4 hNd5 hPol (hPrepHdl.trans hBefHdl)
      (by omega) (by omega) (by omega) hPrepReq (packedLen_pos hk8Nat htag) hPrepMem hBr
  obtain ⟨afterCpi, hTail, hCpiWit, hCpiSp', hAfterMem, hAfterStack, hNotSpl⟩ : ∃ sAfter,
      (_ : SolanaM Unit) sAfter = .ok () sPost ∧
      ((∃ extra : AccountView, cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) extra (b.slotPtr 3) reqBuf
          (((32 + k8.toUInt64 * 48) <<< 8) ||| 3) sPrepCpi = .ok () sAfter) ∨
        cpiCallMatcher (b.slotPtr 4) (b.slotPtr 5) 0 0 reqBuf (((32 + k8.toUInt64 * 48) <<< 8) ||| 1) sPrepCpi =
          .ok () sAfter) ∧
      sAfter.stackSp = sPrepCpi.stackSp - 256 ∧ MemStackOr b.sPre sAfter (b.inDirtySlots [5]) ∧
      (∀ p len, CallerStackWindow sPrepCpi p len → AccMemUnchanged sPrepCpi sAfter p len) ∧
      b.key programSlot ≠ splTokenProgId := by
    rcases TypedTradeAndLiqSpecs.ifRun hBody with ⟨hExtra, hBody⟩ | ⟨_, hBody⟩
    · svm_symexec hBody using [@isNonDupAcc]
      obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      have h6k := UInt64.le_iff_toNat_le.mp hExtra
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.reduceToNat, Nat.reducePow] at h6k
      refine ⟨sAfter, hJp, Or.inl ⟨_, hBr⟩, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_three] at hBr
      have hNdExtra := nonDup_of_marker_above hB progId (j := 6 + k8.toUInt64.toNat) (by omega)
        (fun x hx => hPrepMem x (fun h => h.elim (fun hStk => by omega) fun ⟨_, hjM, _⟩ => nomatch hjM))
        (by assumption)
      exact callCpi (i1 := ⟨6 + k8.toUInt64.toNat, by omega⟩) (i2 := ⟨3, by omega⟩) (by decide)
        (Or.inr ⟨rfl, ⟨hNdExtra, rfl⟩, lp.nd, rfl⟩) hBr
    · obtain ⟨⟨⟩, sAfter, hBr, hJp⟩ := (bind_ok_iff ..).mp hBody
      refine ⟨sAfter, hJp, Or.inr hBr, ?_⟩
      rw [Percolator.Verify.TypedTradeAndLiqSpecs.matcherCpi_single] at hBr
      exact callCpi (i1 := contextSlot) (i2 := contextSlot) (by decide) (Or.inl rfl) hBr
  have hAfterSpN : afterCpi.stackSp.toNat + 256 = ctxBuf.toNat := by
    have : (256 : UInt64).toNat = 256 := rfl
    rw [hCpiSp', hPrepSp, hBefSp, u64_sub_toNat_noWrap (by omega)]
    omega
  obtain ⟨hMag, hStat, hSeq, argsBuf, settlePre, hTail, hSettleSp, hArgsCtx, hSettleStack, hSettleC1, hSettleC3,
    hSettleC4⟩ := op23_tail ⟨by omega, by omega⟩ hAfterSpN (by omega) hTail
  have hSettleMktArr : ∀ j : Nat, j < k8.toUInt64.toNat →
      settlePre.readU64 (mktArr + UInt64.ofNat (j * 8)) = b.slotPtr (6 + j) := fun j hj => by
    have hmb := u64_add_ofNat_toNat_noWrap (a := mktArr) (k := j * 8) (by omega)
    refine (readU64_eq_of_mem_agree (by omega) fun x hx => ?_).trans (hPrepMkts j (Nat.zero_le _) hj).2.1
    unfold inSpanNat at hx
    exact (hSettleStack x (not_or_intro (by omega) id)).trans
      (hAfterStack mktArr 64 ⟨by omega, hMktHi⟩ x (show inSpanNat mktArr 64 x from ⟨by omega, by omega⟩)).symm
  have hBnd : argsBuf.toNat + 32 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 40 ≤ mktArr.toNat ∧
      ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat ∧ (8 - 0) * 3368 ≤ settlePre.stackSp.toNat ∧
      settlePre.stackSp.toNat ≤ argsBuf.toNat := by omega
  exact ⟨⟨k8, _, reqBuf, ctxBuf, sPrepCpi, afterCpi, settlePre,
    hreq_1.1, hreq_1.2, hMLen, dex, taker, lp, fun j hj => (hPrepMkts j (Nat.zero_le _) hj).2.2,
    checked_portfolio_dex b (i := ⟨1, by omega⟩) dex.nd hkey,
    checked_portfolio_dex b (i := ⟨3, by omega⟩) dex.nd hkey_1,
    hProg4Ne, hNotSpl, mcAcct, hMcSome, hMcOwnEq, hCpiWit, hMag, hStat, hSeq,
    AgaveAuto.CpiFrame.append hAfterMem (hSettleStack.to_memStackOr (by omega))⟩,
    ⟨hNd5, hI5.2.2.2.2.2.2.1.mp hrequireWritable_3, h5Ge, h5NW, hMcSz,
      mktArr, argsBuf, hBnd.1, hBnd.2.1, hMktHi, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2,
      hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hSettleStack, hTail⟩⟩

private theorem op23_slot5_and_frame
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState} {hB : AgaveTxBounds c metas signers ix}
    (r : Op23Cpi hB progId sPost) (lp : Op23LoopPre r)
    (hCtxHi : r.ctxBuf.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hSettleStack : MemBelowBoundOr (r.ctxBuf.toNat + 40) r.afterCpi r.settlePre (fun _ => False))
    (hLoopStack : MemStackOr r.settlePre sPost
      ((fullBundle hB progId).inDirtyDataSlots (0 :: 1 :: 3 :: (List.range r.k8.toUInt64.toNat).map (6 + ·)))) :
    (∀ a', (commitTx c metas signers sPost).accts
      ((fullBundle hB progId).key ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩) = some a' →
      a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) ∧
    AccountFrame c (commitTx c metas signers sPost) (fun key =>
      key = (fullBundle hB progId).key ⟨1, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ ∨
      key = (fullBundle hB progId).key ⟨3, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ ∨
      ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a) := by
  have hMLen := r.hMLen
  have h5Ge := lp.h5Ge
  have h5NW := lp.h5NW
  have hMcSz := lp.hMcSz
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h5DP : ((fullBundle hB progId).dataPtr 5).toNat = ((fullBundle hB progId).slotPtr 5).toNat + 88 :=
    dataPtr_toNat_of_lt (by omega)
  have hMcEnd (x : Ptr) (hx : inSpanNat ((fullBundle hB progId).dataPtr 5) (16 + r.k8.toUInt64.toNat * 16) x) :
      sPost.mem x = r.afterCpi.mem x :=
    (cleanSlotData _ (hLoopStack.weaken fun _ => (fullBundle hB progId).inDirtyDataSlots_sub_inDirtySlots) lp.hNd5
      (by simp +arith) hMcSz hx).trans
        (hSettleStack x (not_or_intro (Nat.not_lt.mpr (Nat.le_trans (by omega) hx.1)) id))
  refine ⟨fun a' hCommit5 => (Nat.lt_or_ge _ 4).imp id fun hGe4 => ?_, ?_⟩
  · have byte (off : Nat) (lt : off < 4) := commitTx_slot_readU8 c metas signers sPost (j := 5) (by omega) rfl
      ((fullBundle hB progId).hNonDup ⟨5, by omega⟩ lp.hNd5) lp.hWr5 hCommit5 off (by omega)
    have four : (4 : UInt64).toNat = 4 := rfl
    have valid : SpanValid ((fullBundle hB progId).dataPtr 5) 4 := ⟨by omega, by omega⟩
    refine (rb_u32_of_mem (s := r.afterCpi) (off := 0) (sz := 4) (fun off lt => ?_) valid (by decide)).trans r.hMag
    have at_ := u64_add_ofNat_toNat_noWrap (a := (fullBundle hB progId).dataPtr 5) (k := off) (by omega)
    exact (byte off lt).trans (hMcEnd ((fullBundle hB progId).dataPtr 5 + UInt64.ofNat off) ⟨by omega, by omega⟩)
  · apply accountFrame_of_avoid hB rfl (r.hSettleMemPre.trans_union hLoopStack)
    apply SlotsAvoid.union
    · apply SlotsAvoid.of_dirtySlots
      intro i hi
      obtain rfl : i = ⟨5, Nat.lt_of_lt_of_le (Nat.lt_add_right _ (by decide)) r.hMLen⟩ :=
        Fin.ext (List.mem_singleton.mp hi)
      exact .inr (.inr ⟨r.mcAcct, r.hMcSome, fun live => r.hProg4Ne (r.hMcOwnEq.symm.trans live.1)⟩)
    · apply SlotsAvoid.of_dirtyDataSlots
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with h | h | h | h
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h]
        exact .inr (.inr (owned_nonPfl r.dex (by decide)))
      · exact .inl (congrArg (fullBundle hB progId).key (Fin.ext h))
      · exact .inr (.inl (congrArg (fullBundle hB progId).key (Fin.ext h)))
      · obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
        rw [show i = ⟨6 + j, by omega⟩ from Fin.ext eq.symm]
        exact .inr (.inr (owned_nonPfl (r.mkts j (List.mem_range.mp hj)) (by decide)))

private theorem op23_pre_reads {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {settlePre : SvmState} {k8 : UInt8} (b : TxSlotBundle c metas signers ix progId metas.length)
    (hMLen : 6 + k8.toUInt64.toNat ≤ metas.length)
    (hMem : MemStackOr b.sPre settlePre (b.inDirtySlots [5]))
    (dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX)
    (taker : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (lp : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (mkts : ∀ j : Nat, (hj : j < k8.toUInt64.toNat) → Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET) :
    Dex.read settlePre (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    PortfolioHeader.read settlePre (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) ∧
    PortfolioHeader.read settlePre (b.dataPtr 3) = PortfolioHeader.read b.sPre (b.dataPtr 3) ∧
    PflPres b.sPre settlePre (b.dataPtr 1) ∧
    PflPres b.sPre settlePre (b.dataPtr 3) ∧
    ∀ j : Nat, j < k8.toUInt64.toNat →
      Market.read settlePre (b.dataPtr (6 + j)) = Market.read b.sPre (b.dataPtr (6 + j)) := by
  have same {j : Fin metas.length} {size : UInt64} {magic : UInt32} (o : Owned b j size magic) (hne : j.val ≠ 5) :
      AccMemUnchanged b.sPre settlePre (b.dataPtr j.val) size :=
    fun _ hx => (cleanSlotData b hMem o.nd (by simpa using hne) o.fits hx).symm
  have hD := Dex.read_eq_of_mem_agree dex.valid (same dex (show 0 ≠ 5 by decide))
  have hL := portfolioReads taker.valid (same taker (show 1 ≠ 5 by decide))
  have hR := portfolioReads lp.valid (same lp (show 3 ≠ 5 by decide))
  have hM (j : Nat) (hj : j < k8.toUInt64.toNat) :=
    Market.read_eq_of_mem_agree (mkts j hj).valid (same (mkts j hj) (show 6 + j ≠ 5 by omega))
  exact ⟨hD, hL.1, hR.1, PflPres.of_reads hL.1 hL.2, PflPres.of_reads hR.1 hR.2, hM⟩

theorem op23_run_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ r : Op23Cpi hB progId sPost, Op23Post r := by
  obtain ⟨r, lp⟩ := op23_cpi_spec hB hPol hRun
  obtain ⟨mktArr, argsBuf, hArgsFit, hCtxMkt, hMktHi, hCtxHi, hSpLo, hSpHi,
    hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hSettleStack, hTail⟩ := lp.hLoopPre
  have hk8Nat : r.k8.toUInt64.toNat ≤ 8 := UInt64.le_iff_toNat_le.mp r.hk8
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopMem, hLoopCredit, hImTrace, hBdOut⟩ :=
    settleMatcherOffersLoop_spec_full (fullBundle hB progId) (i := 0) (k := r.k8.toUInt64) (s := r.settlePre)
      (Nat.zero_le _) hk8Nat r.hMLen hArgsFit hCtxMkt hMktHi hSpLo hSpHi
      hSettleC1 hSettleC3 hSettleC4 r.dex r.taker r.lp r.mkts (fun j _ => hSettleMktArr j) hTail
  have hLoopStack := MemBelowBoundOr.to_memStackOr (by omega) hLoopMem
  obtain ⟨hDPreEq, hLPreEq, hRPreEq, hP1Pre, hP3Pre, hMktPreEq⟩ :=
    op23_pre_reads (fullBundle hB progId) r.hMLen r.hSettleMemPre r.dex r.taker r.lp r.mkts
  obtain ⟨hSlot5Magic, frame⟩ := op23_slot5_and_frame r lp hCtxHi hSettleStack hLoopStack
  exact ⟨r, ⟨hDOut, hP1Out, hP3Out, hMktsOut, hLoopStack, hLoopCredit, hImTrace, hSlot5Magic,
    hDPreEq, hLPreEq, hRPreEq, hP1Pre, hP3Pre, hMktPreEq, frame,
    ⟨mktArr, argsBuf, hArgsFit, hCtxMkt, hMktHi, hSpLo, hSpHi,
      hSettleC1, hSettleC3, hSettleC4, hSettleMktArr, hTail⟩, hBdOut⟩⟩

/-- Shared decomposition of compiled `handleTradeWithMatcher` under `AgaveTxBounds` + `CpiPolicyAgave`:
    drives both `handleTradeWithMatcher_pres` (`StepFacts`) and `handleTradeWithMatcher_h2b_im_enforced`! -/
theorem handleTradeWithMatcher_core_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState)
      (_hM7 : 7 ≤ metas.length),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      (∀ w : TypedWorld, w.progId = progId → w.Inv c → StepFacts w (.live .trade) c (commitTx c metas signers sPost)) ∧
      ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementIm ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
        ((fullBundle hB progId).dataPtr 3) args 0 settlePre sPost ∧
      AccountFrame c (commitTx c metas signers sPost) (fun key =>
        key = (fullBundle hB progId).key ⟨1, by omega⟩ ∨
        key = (fullBundle hB progId).key ⟨3, by omega⟩ ∨
        ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a) := by
  obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
  have hk1Nat : 1 ≤ c0.k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp c0.hk1
  have hMLen := c0.hMLen
  refine ⟨c0.k8.toUInt64, c0.reqSeq, c0.reqBuf, c0.ctxBuf, c0.sPrepCpi, c0.afterCpi, c0.settlePre,
    by omega, c0.hk1, c0.hk8, ?_, c0.hCpiWit, c0.hMag, c0.hStat, c0.hSeq, p0.hImTrace, p0.frame⟩
  rintro w rfl hInv
  obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
  refine commitTx_tradeOps_stepFacts (fullBundle hB w.progId) (cpi := [5])
    (mktSlots := (List.finRange c0.k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩)
    c0.dex c0.taker c0.lp (p0.hDPreEq ▸ p0.hDOut) (p0.hP1Pre.trans p0.hP1Out)
    (p0.hP3Pre.trans p0.hP3Out) ?_ (c0.hSettleMemPre.trans_union p0.hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi) ?_ hInv
  · intro im him
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
    exact ⟨c0.mkts j.val j.isLt, p0.hMktPreEq j.val j.isLt ▸ p0.hMktsOut j.val j.isLt⟩
  · intro i hi
    obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
    refine ⟨fun hEq => ?_, ⟨c0.mcAcct, c0.hMcSome, c0.hMcOwnEq ▸ c0.hProg4Ne⟩, p0.hSlot5Magic⟩
    cases c0.hMcSome.symm.trans (hEq ▸ hv)
    exact c0.hNotSpl (c0.hMcOwnEq.symm.trans hvSpec.1)

theorem handleTradeWithMatcher_credit_spec
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ length : 7 ≤ metas.length,
      TradeCreditEvidence (fullBundle hB progId) sPost
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ := by
  obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
  have hk1Nat : 1 ≤ c0.k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp c0.hk1
  have hMLen := c0.hMLen
  have fullCredit : TradeCreditFlow ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) (fullBundle hB progId).sPre sPost 0 := by
    have credit := p0.hLoopCredit
    unfold TradeCreditFlow at credit ⊢
    rwa [p0.hDPreEq, p0.hLPreEq, p0.hRPreEq] at credit
  have noContext : ∀ a, (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some a →
      ¬ IsPflAcct progId a := by
    intro a lookup live
    rcases p0.hSlot5Magic a lookup with small | magic
    · have size := live.2.1
      change a.data.size = 976 at size
      omega
    · exact (by decide : MAGIC_MRET ≠ MAGIC_PORTFOLIO) (magic.symm.trans live.2.2)
  exact ⟨by omega, credit_evidence_of_memory (fullBundle hB progId) (cpi := [5])
    (markets := (List.finRange c0.k8.toUInt64.toNat).map fun j => ⟨6 + j.val, by omega⟩)
    c0.dex c0.taker c0.lp (by simp [Fin.ext_iff]) (p0.hP1Pre.trans p0.hP1Out) (p0.hP3Pre.trans p0.hP3Out)
    c0.linkL c0.linkR fullCredit
    (fun i hi => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact c0.mkts j.val j.isLt)
    (c0.hSettleMemPre.trans_union p0.hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi)
    (fun i hi => by
      obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
      exact ⟨⟨c0.mcAcct, c0.hMcSome, c0.hMcOwnEq ▸ c0.hProg4Ne⟩, noContext⟩)
    p0.frame⟩

/-- Shared unpacked prefix of `handleTrade` (Op 11): owns slots 0, 1, 2, 4, links portfolios to dex,
and exposes the remaining `tradeCore`/`tradeNettedCore` body. -/
theorem handleTrade_unpacked (progId : Pubkey)
    {c metas signers ix hCpi sPost} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (len : 6 ≤ metas.length) (sMid : SvmState) (args : Ptr),
      Owned (fullBundle hB progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧
      Owned (fullBundle hB progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧
      Owned (fullBundle hB progId) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      Owned (fullBundle hB progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 2)).dex =
        (fullBundle hB progId).key ⟨0, by omega⟩ ∧
      (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 4)).dex =
        (fullBundle hB progId).key ⟨0, by omega⟩ ∧
      SymExec.MemBelowSpOr (fullBundle hB progId).sPre sMid (fun _ => False) ∧
      StackStep (fullBundle hB progId).sPre sMid 88 ∧ sMid.slot = (fullBundle hB progId).sPre.slot ∧
      (tradeNettedCore ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
          ((fullBundle hB progId).dataPtr 2) ((fullBundle hB progId).dataPtr 4) args sMid = .ok () sPost ∨
        tradeCore ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
          ((fullBundle hB progId).dataPtr 2) ((fullBundle hB progId).dataPtr 4) args sMid = .ok () sPost) := by
  let b := fullBundle hB progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ hreq) (by decide) hrequireWritable howned howned_1 howned_2
  have market : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET :=
    .of_checks (canonical ⟨1, by omega⟩ hreq_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨2, by omega⟩ hreq_2) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨4, by omega⟩ hreq_4) (by decide) hrequireWritable_3 howned_5 howned_1_3 howned_2_3
  obtain ⟨_, hRun⟩ := pure_ite_bind hRun
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  svm_symexec +split hRun
  all_goals
    have hm : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have hMem : SymExec.MemBelowSpOr b.sPre s₁₅ (fun _ => False) :=
      fun x hx => (hm x hx).trans (congrFun (b.sPreCpi_mem hCpi) x)
    refine ⟨len, s₁₅, args, dex, market, left, right,
      checked_portfolio_dex_cpi b (i := ⟨2, by omega⟩) dex.nd hkey_1,
      checked_portfolio_dex_cpi b (i := ⟨4, by omega⟩) dex.nd hkey_2,
      hMem, hstack, hframe.slotEq, ?_⟩
    first | exact Or.inl hRun | exact Or.inr hRun

theorem handleTrade_core_spec (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (len : 6 ≤ metas.length) (k : Nat),
      Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧
      Owned (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧
      Owned (fullBundle hB w.progId) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      TradeStep ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
        ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)
        (fullBundle hB w.progId).sPre sPost k := by
  let b := fullBundle hB w.progId
  obtain ⟨len, sMid, args, dex, market, left, right, _, _, hMem, hSt, hSl, hBody⟩ :=
    handleTrade_unpacked w.progId hB hRun
  have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have before := TradeStep.ofStack qf (Nat.le_refl _) hMem hSt hSl
  have room : StackRoom sMid 3368 :=
    ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, Nat.le_trans hSt.2 (Nat.le_refl _)⟩
  rcases hBody with hBody | hBody
  · exact ⟨len, _, dex, market, left, right, before.trans (tradeNettedCore_spec qf room hBody).1⟩
  · exact ⟨len, _, dex, market, left, right, before.trans (tradeCore_spec qf (room.mono (by decide)) hBody).1⟩

theorem handleTrade_credit_spec (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (len : 6 ≤ metas.length) (k : Nat),
      Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧
      Owned (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧
      Owned (fullBundle hB w.progId) ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
      TradeStep ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
        ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)
        (fullBundle hB w.progId).sPre sPost k ∧
      TradeCreditEvidence (fullBundle hB w.progId) sPost
        ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ := by
  let b := fullBundle hB w.progId
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  obtain ⟨_, _, _, _, _, _, _, linkL, linkR, _⟩ := handleTrade_unpacked w.progId hB hRun
  have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
  have frame := trade_account_frame hB len dex market memory
  have evidence := credit_evidence_of_memory b (cpi := []) (markets := [⟨1, by omega⟩])
    dex left right (by simp [Fin.ext_iff]) body.effect.pl body.effect.ps linkL linkR body.credit
    (fun i hi => List.mem_singleton.mp hi ▸ market) (memory.weaken fun _ => Or.inr)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega) (fun _ h => nomatch h) frame
  exact ⟨len, k, dex, market, left, right, body, evidence⟩

/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`. -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ _ hRun _
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  exact commitTx_tradeOps_stepFacts b (mktSlots := [⟨1, by omega⟩]) (cpi := []) dex left right
    body.effect.dex body.effect.pl body.effect.ps (fun _ hm => List.mem_singleton.mp hm ▸ ⟨market, body.effect.mkt⟩)
    ((body.frame.to_memStackOr (Nat.le_refl _)).weaken fun _ h =>
      .inr (dataSlots_wall dex market left right _ h))
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega)
    (fun _ h => nomatch h) hInv
/-- Op 23 chain-step preservation. -/
theorem handleTradeWithMatcher_pres (w : TypedWorld) : HandlerPres w .tradeWithMatcher := by
  intro c metas signers ix hCpi sPost hB hInv hPol _ _hSig hRun _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts, _⟩ := handleTradeWithMatcher_core_spec hB hPol hRun
  obtain ⟨hd, hm, hp, auth⟩ := facts w rfl hInv
  exact ⟨hd, hm, hp, fun _ => auth rfl⟩

/-- **H2b Per-Opening-Leg Intermediate Margin Theorem** on compiled `handleTradeWithMatcher`:
    proves BOTH `mode = 0` (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    AND `mode = 4` (`NettedOpenImEnforced market long short args corePre corePost`)
    are enforced after each opening leg BEFORE entering the next leg `(i + 1)`. -/
theorem handleTradeWithMatcher_h2b_im_enforced
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ (dex taker lp prog ctx : AccountView) (k seq : UInt64)
      (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView, cpiCallMatcher prog ctx extra lp request
          (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher prog ctx 0 0 request
          (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
      (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
      Percolator.Verify.TypedTradeAndLiqSpecs.MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost ∧
      MatcherSettlementIm (AccountView.dataPtr dex) (AccountView.dataPtr taker)
        (AccountView.dataPtr lp) args 0 settlePre sPost := by
  obtain ⟨k, seq, request, args, beforeCpi, afterCpi, settlePre, _hM7, hk1, hk8, _,
    hCpiWit, hMag, hSt, hSeq, hIm, _⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  exact ⟨_, _, _, _, _, k, seq, request, args, beforeCpi, afterCpi, settlePre,
    hk1, hk8, hCpiWit, hMag, hSt, hSeq, hIm.toMatcherSettlement, hIm⟩
#print axioms handleTrade_pres
#print axioms handleTradeWithMatcher_pres
#print axioms handleTradeWithMatcher_h2b_im_enforced
end Op23Matcher
end Percolator.Verify.TypedTradeWire3
