import Percolator.Verify.TypedPoolBucketT1
import Percolator.Verify.TypedMarketSumsT3

/-! Helper step rules and `pb_close` tactic for `DualBucketDelta` in `tradeCore` (Issue #136). -/

namespace Percolator.Verify.TypedPoolBucketTradeRules

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedMarketSumsTransport TypedMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedGenesisNonFlatBacking TypedPoolBucketBase TypedPoolBucketKernels

variable {d m p q : Ptr} {s s' t : SvmState}

/-- Simultaneous `BucketDelta` for both insurance (`kind = 0`) and buffer (`kind = 1`). -/
def DualBucketDelta (s t : SvmState) (d m : Ptr) : Prop :=
  BucketDelta 0 s t d m ∧ BucketDelta 1 s t d m

theorem DualBucketDelta.to_kind {kind : UInt8} (h : DualBucketDelta s t d m) : BucketDelta kind s t d m := by
  unfold DualBucketDelta at h
  unfold BucketDelta dexPoolTotal mktPool at h ⊢
  cases h0 : (kind == 0)
  · simpa only [show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] using h.2
  · simpa only [beq_self_eq_true, ↓reduceIte] using h.1

theorem DualBucketDelta.trans {u : SvmState} (a : DualBucketDelta s t d m) (b : DualBucketDelta t u d m) :
    DualBucketDelta s u d m := ⟨a.1.trans b.1, a.2.trans b.2⟩

theorem DualBucketDelta.of_reads (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m) :
    DualBucketDelta s t d m := ⟨.of_reads hd hm, .of_reads hd hm⟩

/-- `DualBucketDelta` together with the monotone stack pointer. -/
def Bd (s s' : SvmState) (d m : Ptr) : Prop := DualBucketDelta s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat

structure PBQuad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr

abbrev PBQuad.QF (Q : PBQuad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)

theorem _root_.Percolator.Verify.TypedTradeWire3.QuadFrame.pfb' {Q : PBQuad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS

variable {Q : PBQuad} {b : Bool}

theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f

theorem bd_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : DualBucketDelta s s' d m :=
  ⟨stack_bucketDelta pf (f.to_memStackOr hHi), stack_bucketDelta pf (f.to_memStackOr hHi)⟩

theorem bd_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : DualBucketDelta s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))

theorem Bd.of_pair {k : Nat} {d m : Ptr} (h : StackStep s s' k ∧ DualBucketDelta s s' d m) :
    StackStep s s' k ∧ Bd s s' d m := ⟨h.1, h.2, h.1.2⟩

theorem step_clock {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩

theorem oracle_rule {β : Type} {mk cur : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h

theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk cur : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_rule h | exact h

theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ Bd s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb' b) key mid h
  have st : StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, ⟨bd_pfl (qf.pfb' b) hHi mem, st.2⟩, hi⟩

theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    StackStep s s' 0 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb' b) i hi s s' h
  exact ⟨PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb' b) hi h).2.2.2.2.2.2.1, .of_reads hd hm⟩

theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    StackStep s s' 56 ∧ Bd s s' d m :=
  Bd.of_pair ⟨(settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack,
    ⟨settleAndRefreshLeg_bucketDelta pf hi ⟨lo, hHi⟩ h, settleAndRefreshLeg_bucketDelta pf hi ⟨lo, hHi⟩ h⟩⟩

theorem bd_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    DualBucketDelta s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))

theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  have pf := qf.pfL
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals
    first
      | (subst hpost
         exact ⟨StackStep.refl _ _, .of_reads rfl rfl⟩)
      | (refine ⟨hstack, ?_⟩
         obtain ⟨vd, vm, -, dm, -⟩ := pf
         have hd : Dex.read s' Q.d = Dex.read s Q.d := by svm_struct_update
         rw [DualBucketDelta, BucketDelta, BucketDelta, hd, show Market.read s' Q.m = _ from by svm_struct_update]
         simp only [mktPool, and_self])

theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩

theorem sf_bd (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : StackStep s s' k ∧ DualBucketDelta s s' d m :=
  ⟨f.stack, bd_wall pf hHi hW f.toSymFrame⟩

theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb' b
  rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb' b
  rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)

theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_bd (qf.pfb' b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb' b) x) (pfl_wall (qf.pfb' !b) x)) (by svm_step_compose)

theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, ?_⟩
  rw [DualBucketDelta, BucketDelta, BucketDelta,
    show Dex.read s' Q.d = _ from by svm_struct_update,
    show Market.read s' Q.m = _ from by svm_struct_update]
  simp only [dexPoolTotal, mktPool, and_self]

theorem postAdl_rule {a oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : postAdlRawAddU64 a oi raw s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem marginReq_rule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : computeMarginReq eff mark bps s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem sideCap_rule {oi rM rL a r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL a s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)

theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 :=
  have ⟨hFresh, _⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, _⟩ := checkAllLegsFreshLoop_stepB (qf.pfb' b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1⟩

theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩

theorem credit_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : StackStep s s' 40 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := some side) (qf.pfb' b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb' b) hi ⟨lo, hHi⟩ h).stack,
    by simp only [DualBucketDelta, BucketDelta, c.rd, c.rm, mktPool, and_self]⟩

theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : StackStep s s' 40 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := none) (qf.pfb' b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb' b) hi ⟨lo, hHi⟩ h).stack,
    by simp only [DualBucketDelta, BucketDelta, c.rd, c.rm, mktPool, and_self]⟩

theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, StackStep s t 0 ∧ Bd s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, ⟨?_, hstack.2⟩, h⟩
  rw [DualBucketDelta, BucketDelta, BucketDelta,
    show Dex.read s₆ Q.d = _ from by svm_struct_update,
    show Market.read s₆ Q.m = _ from by svm_struct_update]
  simp only [mktPool, dexPoolTotal, and_self]

theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : StackStep s s' 0 ∧ Bd s s' Q.d Q.m :=
  Bd.of_pair ⟨(setCap_sf qf h).2, bd_wall (qf.pfb' b) hHi (pfl_wall (qf.pfb' b)) (setCap_sf qf h).1⟩

theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ Bd s s' Q.d Q.m := by
  refine Bd.of_pair ?_
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, _, _, tail, -⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : StackRoom s 32) h
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨t1, st1, bd1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold StackStep at f1 st1
  have u1 := bd1.2
  obtain ⟨sd1, bd2⟩ := debit_rule qf hi (by omega) (by omega) d1
  unfold StackStep at sd1
  obtain ⟨sd2, bd3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  have m0 : DualBucketDelta s u Q.d Q.m :=
    ⟨stack_bucketDelta qf.pfL (fr.to_memStackOr hHi), stack_bucketDelta qf.pfL (fr.to_memStackOr hHi)⟩
  unfold StackStep at sd2
  refine ⟨?_, ((m0.trans bd1.1).trans bd2.1).trans bd3.1⟩
  unfold StackStep
  omega

#print axioms bilat_rule
end Percolator.Verify.TypedPoolBucketTradeRules
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedPoolBucketTradeRules."
