import Percolator.Verify.TypedMarketSumsT1
import Percolator.Verify.TypedTradeWire3
namespace Percolator.Verify.TypedMarketSumsT3
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TypedTradeWire3
open TxCommitFrame Classical
open TypedTradeWire1 (dmp_dex_mem dmp_mkt_mem)
open TypedMarketSumsTransport TypedMarketSumsT1 Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.TradeAndLiqOps
open TypedKernelInvPfl (closeCap_frame)
variable {d m p q : Ptr} {s s' t : SvmState}
private structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
abbrev Quad.QF (Q : Quad) : Prop := QuadFrame Q.d Q.m (Q.p true) (Q.p false)
private theorem _root_.Percolator.Verify.TypedTradeWire3.QuadFrame.pfb {Q : Quad} (qf : Q.QF) :
    ∀ b, PFrame Q.d Q.m (Q.p b)
  | true => qf.pfL
  | false => qf.pfS
variable {Q : Quad} {b : Bool}
private theorem rule_of {W : Ptr → Prop} {k : Nat} (f : AccountFrameAuto.StepFrame W k s s') :
    SymExec.SymFrame W s s' ∧ StackStep s s' k := AccountFrameAuto.StepFrame.iff_symFrame.mp f
/-- Stack-only steps leave both the DEX and the market credit untouched. -/
private theorem md_stack (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (f : SymExec.SymFrame (fun _ => False) s s') : MktDelta s s' d m := stack_mktDelta pf (f.to_memStackOr hHi)
/-- A write confined to portfolio memory leaves both credits untouched. -/
private theorem md_pfl (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mem : MemBelowSpOr s s' (inSpan p PflOff.size)) : MktDelta s s' d m :=
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.dp) hx hm))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi
      fun _ hx hm => not_inSpan_of_spansDisjoint (spansDisjoint_symm pf.mp) hx hm))
/-- `MktDelta` together with the monotone stack pointer, so chained `omega` side goals close. -/
def Md (s s' : SvmState) (d m : Ptr) : Prop := MktDelta s s' d m ∧ s'.stackSp.toNat ≤ s.stackSp.toNat
private theorem Md.of_pair {k : Nat} {d m : Ptr} (h : StackStep s s' k ∧ MktDelta s s' d m) :
    StackStep s s' k ∧ Md s s' d m := ⟨h.1, h.2, h.1.2⟩
@[local svm_symexec_rule]
private theorem step_clock {α : Type} {k : UInt64 → SolanaM α} {r : α}
    (room : StackRoom s 41) (h : (Percolator.Core.Kernels.getClockSlot >>= k) s = .ok r s') :
    ∃ mid, mid.cpiHandler = s.cpiHandler ∧ mid.callerProgramId = s.callerProgramId ∧
      SymExec.SymFrame (fun _ => False) s mid ∧ StackStep s mid 40 ∧ k s.slot mid = .ok r s' := by
  obtain ⟨slot, mid, clock, rest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, stack, mem, slotEq⟩ := getClockSlot_stepB room clock
  have run := (kernelClock_iff ..).mp clock
  exact ⟨mid, SvmMetaPres.getClockSlot.cpiHandler run, SvmMetaPres.getClockSlot.callerProgramId run,
    ⟨mem, stack.2, slotEq⟩, stack, rest⟩
private theorem oracle_rule {β : Type} {mk cur : UInt64} {f : Unit → SolanaM β} {r : β}
    (h : (checkOracleFresh mk cur >>= f) s = .ok r s') : f () s = .ok r s' :=
  have ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok (hm := ⟨checkOracleFresh_pure _ _⟩) h
  h
private theorem oracle_ite {β : Type} {c : Prop} [Decidable c] {mk cur : UInt64} {k : Unit → SolanaM β} {r : β}
    (h : (if c then checkOracleFresh mk cur >>= k else k ()) s = .ok r s') : k () s = .ok r s' := by
  split at h
  all_goals first | exact oracle_rule h | exact h
private theorem alloc_rule {key : Ptr} {mid i : UInt64} (qf : Q.QF)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i s') :
    StackStep s s' 0 ∧ Md s s' Q.d Q.m ∧ i.toNat < 8 := by
  obtain ⟨hi, _, _, _, _, mem, hsp, _⟩ := findOrAllocLegSlot_pres (qf.pfb b) key mid h
  have st : StackStep s s' 0 := PeelFrameAuto.StackStep.of_sp_eq 0 hsp
  exact ⟨st, ⟨md_pfl (qf.pfb b) hHi mem, st.2⟩, hi⟩
private theorem free_rule {i : UInt64} (qf : Q.QF) (hi : i.toNat < 8) (h : freeLegIfEmpty (Q.p b) i s = .ok () s') :
    StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec (qf.pfb b) i hi s s' h
  exact ⟨PeelFrameAuto.StackStep.of_sp_eq 0 (freeLegIfEmpty_pres (qf.pfb b) hi h).2.2.2.2.2.2.1, .of_reads hd hm⟩
private theorem settle_rule {i cur rr : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) (lo : 56 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg d m p i cur false s = .ok rr s') :
    StackStep s s' 56 ∧ Md s s' d m :=
  Md.of_pair ⟨(settleAndRefreshLeg_frame pf hi ⟨lo, hHi⟩ h).stack, settleAndRefreshLeg_mktDelta pf hi ⟨lo, hHi⟩ h⟩
private theorem md_wall (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x) (f : SymExec.SymFrame W s s') :
    MktDelta s s' d m :=
  have mem : MemBelowSpOr s s' W := f.mem
  .of_reads (Dex.read_eq_of_mem_agree pf.vd (mem.read_eq_of_disj pf.vd pf.vd.1 hHi fun x hx w => (hW x w).1 hx))
    (Market.read_eq_of_mem_agree pf.vm (mem.read_eq_of_disj pf.vm pf.vm.1 hHi fun x hx w => (hW x w).2 hx))
private theorem premium_rule {qty px mark oi : UInt64} (qf : Q.QF)
    (h : updatePremiumEwma Q.m qty px mark oi s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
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
         rw [MktDelta, hd, show Market.read s' Q.m = _ from by svm_struct_update]
         simp only [mc])
private theorem pfl_wall (pf : PFrame d m p) : ∀ x, inSpan p PflOff.size x →
    ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x := fun _ hx =>
  ⟨fun h => not_inSpan_of_spansDisjoint pf.dp hx h, fun h => not_inSpan_of_spansDisjoint pf.mp hx h⟩
private theorem sf_md (pf : PFrame d m p) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} {k : Nat}
    (hW : ∀ x, W x → ¬ inSpan d Dex.size x ∧ ¬ inSpan m Market.size x)
    (f : AccountFrameAuto.StepFrame W k s s') : StackStep s s' k ∧ MktDelta s s' d m :=
  ⟨f.stack, md_wall pf hHi hW f.toSymFrame⟩
private theorem setCap_sf {c : UInt64} (qf : Q.QF) (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_storeU64 h).to_region
    pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem addCap_sf {c r : UInt64} (qf : Q.QF) (h : (PortfolioHeader.add_capital (Q.p b) c) s = .ok r s') :
    SymExec.SymFrame (inSpan (Q.p b) PflOff.size) s s' ∧ StackStep s s' 0 :=
  have pf := qf.pfb b
  rule_of (((AccountFrameAuto.StepFrame.of_addU64AtErr h).to_region
    pf.vp (by decide)).weaken
    fun _ h => h.elim id False.elim)
private theorem spread_rule {qty px : UInt64} {clamp : Bool} (qf : Q.QF)
    (hlo : 16 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px clamp s = .ok () s') :
    StackStep s s' 16 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  unfold applyExecSpread at h
  svm_symexec +split h using [setCap_sf, addCap_sf]
  all_goals
    try subst hpost
    exact sf_md (qf.pfb b) hHi (W := fun x => inSpan (Q.p b) PflOff.size x ∨ inSpan (Q.p !b) PflOff.size x)
      (fun x hx => hx.elim (pfl_wall (qf.pfb b) x) (pfl_wall (qf.pfb !b) x)) (by svm_step_compose)
private theorem fee_rule {c : UInt64} (qf : Q.QF)
    (h : creditTradeFee Q.d Q.m c s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  unfold creditTradeFee at h
  svm_symexec h 3
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  refine ⟨hstack, ?_⟩
  have hr : s₂.readU64 (Q.d + Dex.totalRewardsOff) = s.readU64 (Q.d + Dex.totalRewardsOff) := by svm_pres_close
  have ha : s₁.readU64 (Q.m + Market.rewardAccruedOff) = s.readU64 (Q.m + Market.rewardAccruedOff) := by
    svm_pres_close
  rw [hr] at hadd_1 hs₃
  rw [ha] at hadd hs₂
  rw [MktDelta, show Dex.read s' Q.d = _ from by svm_struct_update,
    show Market.read s' Q.m = _ from by svm_struct_update]
  have e1 : s.readU64 (Q.d + Dex.totalRewardsOff) = (Dex.read s Q.d).totalRewards := rfl
  have e2 : s.readU64 (Q.m + Market.rewardAccruedOff) = (Market.read s Q.m).rewardAccrued := rfl
  rw [e1] at hadd_1
  rw [e2] at hadd
  simp only [dexMarketCredit, mc, e1, e2, u64_add_toNat hadd_1, u64_add_toNat hadd]
  omega
private theorem postAdl_rule {a oi raw r : UInt64} (hlo : 8 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : postAdlRawAddU64 a oi raw s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  have room : StackRoom s 8 := ⟨hlo, hHi⟩
  svm_symexec +split h using [postAdlRawAddU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem marginReq_rule {eff mark bps r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : computeMarginReq eff mark bps s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [computeMarginReq]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem sideCap_rule {oi rM rL a r : UInt64} (hlo : 16 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : sideCapAndRedU64 oi rM rL a s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  have room : StackRoom s 16 := ⟨hlo, hHi⟩
  svm_symexec +split h using [sideCapAndRedU64, proportionalRawRedU64]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem requireIm_rule {fc cur : Ptr} (qf : Q.QF) (hlo : 320 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : requirePortfolioIm (Q.p b) fc cur s = .ok () s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 320 :=
  have ⟨hFresh, _⟩ := TypedTradeAndLiqSpecs.requirePortfolioIm_header h
  have ⟨st, _⟩ := checkAllLegsFreshLoop_stepB (qf.pfb b) fc cur 0 true ⟨hlo, hHi⟩ hFresh
  ⟨⟨st.2.1, st.1.2, st.2.2⟩, st.1⟩
private theorem findLeg_rule {β : Type} {mid : UInt64} {f : UInt64 → SolanaM β} {r : β}
    (h : (findLegLoop p mid 0 >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' :=
  have ⟨v, _, h1, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have ⟨e, _⟩ := findLegLoop_spec _ _ _ _ _ _ h1
  ⟨v, e ▸ h2⟩
private theorem credit_rule {i cur raw : UInt64} {side : UInt8} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : creditLegRaw Q.m (Q.p b) i side raw cur s = .ok () s') : StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := some side) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    simp only [MktDelta, c.rd, c.rm, mc]⟩
private theorem debit_rule {i cur raw : UInt64} (qf : Q.QF) (hi : i.toNat < 8)
    (lo : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : debitLegRaw Q.m (Q.p b) i raw cur s = .ok () s') : StackStep s s' 40 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨_, _, _, c, _⟩ := TypedKernelInvPfl.rawLeg_effect (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h
  exact ⟨(TypedKernelInvPfl.rawLeg_frame (side := none) (qf.pfb b) hi ⟨lo, hHi⟩ h).stack, by
    simp only [MktDelta, c.rd, c.rm, mc]⟩
private theorem mktWrite_rule {β : Type} {oiL oiS rL rS adlL adlS : UInt64} {k : SolanaM β} {r : β}
    (qf : Q.QF) (h : (do
      Market.set_oiLong Q.m oiL
      Market.set_oiShort Q.m oiS
      Market.set_rawBasisLong Q.m rL
      Market.set_rawBasisShort Q.m rS
      Market.set_adlLong Q.m adlL
      Market.set_adlShort Q.m adlS
      k) s = .ok r s') :
    ∃ t, StackStep s t 0 ∧ Md s t Q.d Q.m ∧ k t = .ok r s' := by
  obtain ⟨vd, vm, -, dm, -⟩ := qf.pfL
  svm_symexec h 6
  refine ⟨_, hstack, ?_, h⟩
  refine ⟨?_, hstack.2⟩
  rw [MktDelta, show Dex.read s₆ Q.d = _ from by svm_struct_update,
    show Market.read s₆ Q.m = _ from by svm_struct_update]
  simp only [mc, dexMarketCredit]
private theorem setCap_rule {c : UInt64} (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : PortfolioHeader.set_capital (Q.p b) c s = .ok () s') : StackStep s s' 0 ∧ Md s s' Q.d Q.m :=
  Md.of_pair ⟨(setCap_sf qf h).2, md_wall (qf.pfb b) hHi (pfl_wall (qf.pfb b)) (setCap_sf qf h).1⟩
private theorem bilat_rule {i j qty x y cur : UInt64} {req : Bool} (qf : Q.QF) (hi : i.toNat < 8) (hj : j.toNat < 8)
    (lo : 112 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p b) (Q.p !b) i j qty x y cur req s = .ok () s') :
    StackStep s s' 112 ∧ Md s s' Q.d Q.m := by
  refine Md.of_pair ?_
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, _, _, tail, -⟩ :=
    TypedKernelInvPfl.reduction_prefix (⟨by omega, hHi⟩ : StackRoom s 32) h
  unfold TypedKernelInvPfl.reductionTail at tail
  obtain ⟨t1, st1, md1, rest⟩ := mktWrite_rule qf tail
  obtain ⟨_, t2, d1, d2⟩ := (bind_ok_iff ..).mp rest
  have f1 := fr.stack
  unfold StackStep at f1 st1
  have u1 := md1.2
  obtain ⟨sd1, md2⟩ := debit_rule qf hi (by omega) (by omega) d1
  unfold StackStep at sd1
  obtain ⟨sd2, md3⟩ := debit_rule (b := !b) qf hj (by omega) (by omega) d2
  have m0 : MktDelta s u Q.d Q.m := stack_mktDelta qf.pfL (fr.to_memStackOr hHi)
  unfold StackStep at sd2
  refine ⟨?_, ((m0.trans md1.1).trans md2.1).trans md3.1⟩
  unfold StackStep
  omega
open Lean Elab Tactic Meta in
elab "mkt_close " pf:ident : tactic => withMainContext do
  let empty ← elabTerm (← `(fun (_ : Ptr) => False)) none
  evalTactic (← `(tactic| try simp only [Md] at *))
  let decls := (← getLCtx).decls.toList.filterMap id
  let frames := decls.filter fun decl => decl.type.isAppOfArity ``SymExec.SymFrame 3
  for decl in frames do
    let h := mkIdent decl.userName
    evalTactic (← `(tactic| have bound := ($h).spLe))
  for decl in frames do
    if ← isDefEq decl.type.getAppArgs[0]! empty then
      let h := mkIdent decl.userName
      evalTactic (← `(tactic| have step := md_stack $pf (by omega) $h))
  evalTactic (← `(tactic| simp only [Md, MktDelta, dexMarketCredit, mc] at *))
  evalTactic (← `(tactic| omega))
private theorem open_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, oracle_rule, alloc_rule, settle_rule, spread_rule, postAdl_rule,
    deriveAdl_frame, closeCap_frame, marginReq_rule, setCap_rule, fee_rule, premium_rule, mktWrite_rule,
    credit_rule, requireIm_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close pfL⟩
private theorem close_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec +split h using [step_clock, findLeg_rule, settle_rule, sideCap_rule, bilat_rule, spread_rule,
    requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close pfL⟩
set_option hygiene false in
local macro "m23_body " pf:ident : tactic => `(tactic| (
  have pfL := qf.pfL
  have pfS := qf.pfS
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  replace h := oracle_ite h
  svm_symexec +split h using [findLeg_rule, alloc_rule, settle_rule, sideCap_rule, closeCap_frame, debit_rule,
    spread_rule, marginReq_rule, setCap_rule, fee_rule, premium_rule, credit_rule, requireIm_rule, free_rule]
  all_goals exact ⟨KernelSpecs.stackStep_mono hstack (by omega), by mkt_close $pf⟩))
private theorem m2_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 2) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
private theorem m3_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (hm : s.readU8 (args + TradeArgs.modeOff) = 3) (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  m23_body pfL
private theorem core_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 1056)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  by_cases m0 : s.readU8 (args + TradeArgs.modeOff) = 0
  · exact open_md qf room m0 h
  by_cases m1 : s.readU8 (args + TradeArgs.modeOff) = 1
  · exact close_md qf room m1 h
  by_cases m2 : s.readU8 (args + TradeArgs.modeOff) = 2
  · exact m2_md qf room m2 h
  by_cases m3 : s.readU8 (args + TradeArgs.modeOff) = 3
  · exact m3_md qf room m3 h
  have hHi := room.2
  unfold tradeCore at h
  svm_symexec h using [step_clock]
  cases h
private theorem core_rule {args : Ptr} (qf : Q.QF) (lo : 1056 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) args s = .ok () s') : StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  cases b
  · exact core_md (Q := ⟨Q.d, Q.m, fun c => cond c (Q.p false) (Q.p true)⟩) qf.swap ⟨lo, hHi⟩ h
  · exact core_md qf ⟨lo, hHi⟩ h
private theorem legCap_rule {mid : UInt64} {side : UInt8} {r : UInt64} (hSp : StackRoom s 8)
    (h : legCloseCapU64 m p mid side s = .ok r s') :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [legCloseCapU64, findLeg_rule]
  all_goals first | exact rule_of (.of_eq hpost _ _) | exact rule_of (by svm_step_compose)
private theorem ms_of_mem (qf : Q.QF) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {k : Nat}
    (mem : SymExec.MemBelowSpOr s t (fun _ => False)) (st : StackStep s t k) :
    StackStep s t k ∧ Md s t Q.d Q.m := ⟨st, stack_mktDelta qf.pfL (mem.to_memStackOr hHi), st.2⟩
private theorem MS.trans {k n : Nat} {u : SvmState} (a : StackStep s t k ∧ Md s t Q.d Q.m)
    (b : StackStep t u n ∧ Md t u Q.d Q.m) : StackStep s u (k + n) ∧ Md s u Q.d Q.m :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, Nat.le_trans b.2.2 a.2.2⟩
private theorem MS.mono {k n : Nat} (a : StackStep s t k ∧ Md s t Q.d Q.m) (h : k ≤ n) :
    StackStep s t n ∧ Md s t Q.d Q.m := ⟨KernelSpecs.stackStep_mono a.1 h, a.2⟩
private theorem sub_md {sub : Ptr} {md : UInt8} {q : UInt64} {α : Type} {k : Unit → SolanaM α} {r : α}
    {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat)
    (hR : 1056 ≤ s.stackSp.toNat)
    (run : (TradeArgs.set_mode sub md >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore Q.d Q.m (Q.p b) (Q.p !b) sub >>= k) s = .ok r t) :
    ∃ s', k () s' = .ok r t ∧ StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  svm_symexec run 2
  obtain ⟨_, s', hc, run⟩ := (bind_ok_iff ..).mp run
  have mem : MemBelowBoundOr s0.stackSp.toNat s s₂ (fun _ => False) := by
    change SymExec.MemBelowBoundOr _ _ _ _
    svm_frame_close
  have a : StackStep s s₂ 0 ∧ Md s s₂ Q.d Q.m := ⟨hstack, stack_mktDelta qf.pfL (mem.to_memStackOr h0), hstack.2⟩
  have st := hstack
  unfold StackStep at st
  have c := core_rule (b := b) qf (by omega) (by omega) hc
  exact ⟨s', run, MS.mono (MS.trans a c) (by omega)⟩
private def tailJp (d m pB pS sub : Ptr) (rem2 : UInt64) : SolanaM Unit :=
  if rem2 > 0 then do
    TradeArgs.set_mode sub 0
    TradeArgs.set_qty sub rem2
    tradeCore d m pB pS sub
  else pure ()
private def nettedTail (d m pB pS sub : Ptr) (mid rem1 : UInt64) : SolanaM Unit :=
  if rem1 > 0 then do
    let remS ← legCloseCapU64 m pS mid SIDE_LONG
    let remB ← legCloseCapU64 m pB mid SIDE_SHORT
    if remS > 0 then do
      TradeArgs.set_mode sub 2
      TradeArgs.set_qty sub (if rem1 < remS then rem1 else remS)
      tradeCore d m pS pB sub
      tailJp d m pB pS sub (rem1 - if rem1 < remS then rem1 else remS)
    else if remB > 0 then do
      TradeArgs.set_mode sub 3
      TradeArgs.set_qty sub (if rem1 < remB then rem1 else remB)
      tradeCore d m pB pS sub
      tailJp d m pB pS sub (rem1 - if rem1 < remB then rem1 else remB)
    else tailJp d m pB pS sub rem1
  else tailJp d m pB pS sub rem1
private theorem jp_md {sub : Ptr} {rem2 : UInt64} {s0 : SvmState} (qf : Q.QF) (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat)
    (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 1056 ≤ s.stackSp.toNat)
    (h : tailJp Q.d Q.m (Q.p true) (Q.p false) sub rem2 s = .ok () s') : StackStep s s' 1056 ∧ Md s s' Q.d Q.m := by
  unfold tailJp at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨_, hp, q⟩ := sub_md (k := pure) (b := true) (s0 := s0) qf hSub h0 hs hR
      (by simpa only [bind_pure, Bool.not_true] using h)
    cases hp
    exact q
  · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨StackStep.refl _ _, MktDelta.of_reads rfl rfl, Nat.le_refl _⟩
private theorem tail_md {sub : Ptr} {mid rem1 : UInt64} {s0 : SvmState} (qf : Q.QF)
    (hSub : sub.toNat + 40 ≤ s0.stackSp.toNat) (h0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hs : s.stackSp.toNat ≤ s0.stackSp.toNat) (hR : 2128 ≤ s.stackSp.toNat)
    (h : nettedTail Q.d Q.m (Q.p true) (Q.p false) sub mid rem1 s = .ok () s') :
    StackStep s s' 2128 ∧ Md s s' Q.d Q.m := by
  unfold nettedTail at h
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · have hR3 : StackRoom s 16 := ⟨by omega, by omega⟩
    svm_symexec h 2 using [legCap_rule]
    have q3b := ms_of_mem qf (by omega) hframe.mem hstack
    have a4 := q3b.1
    unfold StackStep at a4
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := false) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · obtain ⟨s4, h, q4⟩ := sub_md (b := true) (s0 := s0) qf hSub h0 (by omega) (by omega) h
      have a5 := q4.1
      unfold StackStep at a5
      exact MS.mono (MS.trans q3b (MS.trans q4 (jp_md qf hSub h0 (by omega) (by omega) h))) (by omega)
    · exact MS.mono (MS.trans q3b (jp_md qf hSub h0 (by omega) (by omega) h)) (by omega)
  · exact MS.mono (jp_md qf hSub h0 hs (by omega) h) (by omega)
private theorem netted_md {args : Ptr} (qf : Q.QF) (room : StackRoom s 3368)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' Q.d Q.m := by
  have hHi := room.2
  unfold tradeNettedCore at h
  svm_symexec h 13 using [legCap_rule]
  have hA : (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  simp only [hA, UInt64.reduceToNat] at halloc hstack
  have hSub : subArgs.toNat + 40 ≤ s.stackSp.toNat := by
    have := hF₁.spLe
    have := hF₂.spLe
    omega
  have q2 := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
  obtain ⟨s3, q3, h⟩ : ∃ s3, (StackStep s s3 1112 ∧ Md s s3 Q.d Q.m) ∧ (_ : SolanaM Unit) s3 = .ok () s' := by
    rcases TypedTradeAndLiqSpecs.ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_symexec h 3
      have q2f := ms_of_mem qf hHi (show SymExec.MemBelowSpOr _ _ _ by svm_frame_close) hstack
      obtain ⟨_, s3, hPos, h⟩ := (bind_ok_iff ..).mp h
      have a2 := hstack
      have r1 := room.1
      unfold StackStep at a2
      have q := core_rule (b := false) qf (by omega) (by omega) hPos
      exact ⟨s3, MS.mono (MS.trans q2f q) (by omega), h⟩
    · exact ⟨s₆, MS.mono q2 (by omega), h⟩
  have r1 := room.1
  have a3 := q3.1
  unfold StackStep at a3
  have q4 := tail_md (sub := subArgs) (s0 := s) qf hSub hHi (by omega) (by omega) h
  exact MS.mono (MS.trans q3 q4) (by omega)
theorem owned_valid {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    {sz : UInt64} {magic : UInt32} (o : Owned b i sz magic) : SpanValid (b.dataPtr i.val) sz :=
  FrameAuto.slot_spanValid (FrameAuto.slot_data_span o.nd (Nat.le_add_right_of_le o.fits)) o.nd
theorem owned_quad {c metas signers ix pid n} {b : TxSlotBundle c metas signers ix pid n}
    {d m l r : Fin n} (dex : Owned b d Dex.size MAGIC_DEX) (mkt : Owned b m Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (dm : d ≠ m) (dl : d ≠ l) (dr : d ≠ r) (ml : m ≠ l) (mr : m ≠ r) (lr : l ≠ r) :
    QuadFrame (b.dataPtr d.val) (b.dataPtr m.val) (b.dataPtr l.val) (b.dataPtr r.val) := by
  have disj {i j : Fin n} {u v : UInt64} {p q : UInt32} (a : Owned b i u p) (z : Owned b j v q) (ne : i ≠ j) :=
    b.lift_disj_data ne a.nd z.nd a.fits z.fits
  exact ⟨⟨owned_valid dex, owned_valid mkt, owned_valid left, disj dex mkt dm, disj dex left dl, disj mkt left ml⟩,
    ⟨owned_valid dex, owned_valid mkt, owned_valid right, disj dex mkt dm, disj dex right dr, disj mkt right mr⟩,
    disj left right lr⟩
private theorem pure_ite_bind' {α β : Type} {c : Prop} [Decidable c] {a b : SolanaM α} [SvmPeel.PureOp a]
    [SvmPeel.PureOp b] {f : α → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if c then a >>= f else b >>= f) s = .ok r s') : ∃ v, f v s = .ok r s' := by
  split at h
  all_goals exact (SvmPeel.bind_pureM_ok h).imp fun _ => And.right
theorem core_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' d m :=
  have c := core_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨by omega, hHi⟩ h
  ⟨KernelSpecs.stackStep_mono c.1 (by decide), c.2⟩
theorem netted_top {d m pL pS args : Ptr} (qf : QuadFrame d m pL pS) (hlo : 3368 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeNettedCore d m pL pS args s = .ok () s') :
    StackStep s s' 3368 ∧ Md s s' d m :=
  netted_md (Q := ⟨d, m, fun b => cond b pL pS⟩) qf ⟨hlo, hHi⟩ h
private theorem trade_md (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (qf : QuadFrame ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1)
      ((fullBundle hB w.progId).dataPtr 2) ((fullBundle hB w.progId).dataPtr 4)) :
    MktDelta ((fullBundle hB w.progId).sPreCpi hCpi) sPost ((fullBundle hB w.progId).dataPtr 0)
      ((fullBundle hB w.progId).dataPtr 1) ∧
    (Market.read ((fullBundle hB w.progId).sPreCpi hCpi) ((fullBundle hB w.progId).dataPtr 1)).dex =
      readPubkey ((fullBundle hB w.progId).sPreCpi hCpi)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (fullBundle hB w.progId).specs 0)) := by
  let b := fullBundle hB w.progId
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
  refine ⟨?_, hkey⟩
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨_, hRun⟩ := pure_ite_bind' hRun
  have qf' : QuadFrame (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 2))
    (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 4)) := qf
  svm_symexec +split hRun using [core_top, netted_top]
  all_goals
    have mem0 : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have p0 : MktDelta (b.sPreCpi hCpi) s₁₅ (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO b.specs 1)) := stack_mktDelta qf'.pfL (mem0.to_memStackOr hHi)
    first
      | exact p0.trans htradeCore_1.1
      | exact p0.trans htradeNettedCore_1.1
section Commit
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {sPost : SvmState}
/-- A trade writes one DEX, one market and two portfolios: only the market's credit can move. -/
private theorem four_update {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i j l r : Fin n)
    (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (left : Owned b l PflOff.size MAGIC_PORTFOLIO) (right : Owned b r PflOff.size MAGIC_PORTFOLIO)
    (inv : w.Inv c) (h : MarketSums w.progId c w.dexKey)
    (mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [i.val, j.val, l.val, r.val]))
    (balance : ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0)) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  have fr := avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [i.val, j.val, l.val, r.val]) (dirty := fun k => k = b.key i ∨ k = b.key j ∨ k = b.key l ∨ k = b.key r)
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e | e | e
      · exact Or.inl (congrArg b.key (Fin.ext e))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem dex.nd)).1
  have rm := (readback_of_header (b := b) ⟨mkt.nd, mkt.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem mkt.nd)).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem left.nd)).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  have szM := mkt.is.2.1
  apply h.of_single_update (key := b.key j)
  · intro k a live
    by_cases eq : k = b.key j
    · exact .inl eq
    · refine .inr ?_
      by_cases eD : k = b.key i
      · subst k
        exact (sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)).2 a live
      by_cases eL : k = b.key l
      · subst k
        exact (sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)).2 a live
      by_cases eR : k = b.key r
      · subst k
        exact (sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)).2 a live
      exact (framed fr (not_or.mpr ⟨eD, not_or.mpr ⟨eq, not_or.mpr ⟨eL, eR⟩⟩⟩)).2 a live
  · intro k ne
    by_cases eD : k = b.key i
    · subst k
      exact (sized dex.old rd.lookup dex.is.2.1 (rd.data_size_eq.trans dex.is.2.1) (by decide)).1
    by_cases eL : k = b.key l
    · subst k
      exact (sized left.old rl.lookup left.is.2.1 (rl.data_size_eq.trans left.is.2.1) (by decide)).1
    by_cases eR : k = b.key r
    · subst k
      exact (sized right.old rr.lookup right.is.2.1 (rr.data_size_eq.trans right.is.2.1) (by decide)).1
    exact (framed fr (not_or.mpr ⟨eD, not_or.mpr ⟨ne, not_or.mpr ⟨eL, eR⟩⟩⟩)).1
  · have localBalance := balance _ rm.lookup (rm.owner_eq.trans rfl) (rm.data_size_eq.trans rfl)
      (rm.readStruct (svm_codec Market) (by simpa only [szM] using Nat.le_refl Market.size.toNat))
    rw [credit_lookup rm.lookup]
    have readD : dexOf ((commitTx c metas signers sPost).acctOrEmpty (b.key i)) =
        Dex.read sPost (b.dataPtr i.val) := rd.readStruct (svm_codec Dex)
          (by simpa only [dex.is.2.1] using Nat.le_refl Dex.size.toNat)
    by_cases eq : w.dexKey = b.key i
    · simpa only [eq, ite_true, readD] using localBalance
    · have ne := TypedChainSums.Transport.key_ne_dex b j inv mkt.old (szM ▸ by decide)
      have neL := TypedChainSums.Transport.key_ne_dex b l inv left.old (left.is.2.1 ▸ by decide)
      have neR := TypedChainSums.Transport.key_ne_dex b r inv right.old (right.is.2.1 ▸ by decide)
      obtain ⟨da, _, hda, live, _⟩ := inv
      obtain ⟨da', hp, _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eq, not_or.mpr ⟨ne, not_or.mpr ⟨neL, neR⟩⟩⟩) hda
      simp only [eq, ite_false] at localBalance
      simpa only [Chain.acctOrEmpty, hp, hda, dexOf, bytes] using localBalance
private theorem trade_balance {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n) (i j : Fin n)
    (dex : Owned b i Dex.size MAGIC_DEX) (mkt : Owned b j Market.size MAGIC_MARKET)
    (md : MktDelta b.sPre sPost (b.dataPtr i.val) (b.dataPtr j.val))
    (link : (Market.read b.sPre (b.dataPtr j.val)).dex = b.key i)
    (mp : MktPres (Market.read b.sPre (b.dataPtr j.val)) (Market.read sPost (b.dataPtr j.val))) :
    ∀ a, (commitTx c metas signers sPost).accts (b.key j) = some a →
      a.owner = (b.acct j).owner → a.data.size = (b.acct j).data.size →
      mktOf a = Market.read sPost (b.dataPtr j.val) →
      (if w.dexKey = b.key i then dexMarketCredit (Dex.read sPost (b.dataPtr i.val))
        else dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) + marketCreditAt w.progId w.dexKey c (b.key j) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey)) +
        (if IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey then marketCredit a else 0) := by
  intro a _ hown hsize hread
  have pd := TxBuilderAuto.readStruct b dex.nd (svm_codec Dex) dex.fits
  have pm := TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
  change Dex.read b.sPre (b.dataPtr i.val) = dexOf (b.acct i) at pd
  change Market.read b.sPre (b.dataPtr j.val) = mktOf (b.acct j) at pm
  have livePre : IsMktAcct w.progId (b.acct j) := ⟨mkt.is.1, mkt.is.2.1, mkt.is.2.2⟩
  have livePost : IsMktAcct w.progId a := ⟨hown.trans mkt.is.1, hsize.trans mkt.is.2.1, by
    change (mktOf a).magic = _
    rw [hread, mp.1, pm]
    exact mkt.is.2.2⟩
  have dexPre : (mktOf (b.acct j)).dex = b.key i := pm ▸ link
  have dexPost : (mktOf a).dex = b.key i := by rw [hread, mp.2.1, pm, dexPre]
  rw [credit_lookup mkt.old]
  by_cases eq : w.dexKey = b.key i
  · simp only [eq, ite_true, livePre, livePost, true_and, dexPre, dexPost]
    rw [show c.acctOrEmpty (b.key i) = b.acct i from AgaveAuto.acctOrEmpty_eq_of_lookup dex.old, ← pd]
    simp only [MktDelta, mc, dexMarketCredit] at md
    simp only [marketCredit, dexMarketCredit, hread, ← pm]
    omega
  · simp only [eq, ite_false, dexPre, dexPost, Ne.symm eq, and_false]
/-- Op 11 (`Trade`) preserves the market-credit sum: fees move DEX rewards and market rewards in lockstep,
and settlement is `MktDelta`-exact. -/
theorem trade_preserves_marketSums (w : TypedWorld) {hCpi : VerifyCpiHandler} (inv : w.Inv c)
    (hB : AgaveTxBounds c metas signers ix)
    (run : LiveOp.trade.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (sums : MarketSums w.progId c w.dexKey) :
    MarketSums w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨len, _, dex, mkt, left, right, body, _⟩ := handleTrade_credit_spec w hB run
  let b := fullBundle hB w.progId
  have qf := owned_quad dex mkt left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨md, link⟩ := trade_md w hB run qf
  obtain ⟨_, mp, _⟩ := body.effect
  have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hd := dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)
  have hm := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
  have same (ptr : Ptr) : readPubkey (b.sPreCpi hCpi) ptr = readPubkey b.sPre ptr :=
    congrArg (memReadPubkey · ptr) (b.sPreCpi_mem hCpi)
  have mdPre : MktDelta b.sPre sPost (b.dataPtr 0) (b.dataPtr 1) := (MktDelta.of_reads hd hm).trans md
  have k0 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)) = b.key ⟨0, by omega⟩ :=
    b.lift_read_keyPtr (i := ⟨0, by omega⟩) dex.nd
  have linkPre : (Market.read b.sPre (b.dataPtr 1)).dex = b.key ⟨0, by omega⟩ := by
    refine (congrArg Market.dex hm.symm).trans ?_
    refine link.trans ?_
    refine (same _).trans ?_
    exact k0
  have bal := trade_balance (sPost := sPost) b ⟨0, by omega⟩ ⟨1, by omega⟩ dex mkt mdPre linkPre mp
  exact four_update b ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ dex mkt left right inv sums memory bal
end Commit
end Percolator.Verify.TypedMarketSumsT3
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketSumsT3."
