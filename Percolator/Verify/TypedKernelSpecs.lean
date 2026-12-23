/-
  Percolator.Verify.TypedKernelSpecs
  Pure-record specifications of `Percolator.Core.Kernels` over `svm_struct` records (`Dex`,
  `Market`, `PortfolioHeader`, `Leg`), `TypedStructArray` leg slots, and `MemStackOr` frames.
-/
import LeanSVM
import LeanSVM.Verify.PeelFrameAuto
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.TypedArrayAuto
import LeanSVM.Verify.HandlerStepAuto
import LeanSVM.Verify.StructUpdateAuto
import Percolator.Layout
import Percolator.Core.Kernels
import Percolator.Verify.TypedChainComposition
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
local instance (p : Ptr) : PureOp (Percolator.Core.Kernels.pubkeyIsZero p) :=
  ⟨fun s b s' h => PeelFrameAuto.pureM_pubkeyIsZero p s b s' h⟩
/-! ### 1. Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`) -/
structure Frame (d m p lp : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PortfolioHeader.size
  vl : SpanValid lp Leg.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PortfolioHeader.size
  dl : spansDisjoint d Dex.size lp Leg.size
  mp : spansDisjoint m Market.size p PortfolioHeader.size
  ml : spansDisjoint m Market.size lp Leg.size
  pl : spansDisjoint p PortfolioHeader.size lp Leg.size
def Wall (d m p lp : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨
  inFieldSpans p PortfolioHeader.fieldSpans x ∨ inFieldSpans lp Leg.fieldSpans x
structure Ctx (s0 s : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  rh : PortfolioHeader.read s p = H
  rl : Leg.read s lp = L
  w : MemStackOr s0 s (Wall d m p lp)
theorem Ctx.init {s : SvmState} {d m p lp : Ptr} :
    Ctx s s d m p lp (Dex.read s d) (Market.read s m) (PortfolioHeader.read s p) (Leg.read s lp) :=
  ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
theorem Ctx.trans {s0 s s' : SvmState} {d m p lp : Ptr} {D D' : Dex} {M M' : Market} {H H' : PortfolioHeader}
    {L L' : Leg} (c : Ctx s0 s d m p lp D M H L) (c' : Ctx s s' d m p lp D' M' H' L') :
    Ctx s0 s' d m p lp D' M' H' L' := ⟨c'.rd, c'.rm, c'.rh, c'.rl, MemStackOr.trans_same c.w c'.w⟩
theorem fit1 {sp : FieldSpan} {n : Nat} (h : sp.off.toNat + sp.size.toNat ≤ n) :
    ∀ g ∈ [sp], g.off.toNat + g.size.toNat ≤ n := fun _ hg => List.mem_singleton.mp hg ▸ h
private theorem wall_upd {s0 s s' : SvmState} {d m p lp base : Ptr} {sp : FieldSpan} {fs : List FieldSpan}
    (hmem : sp ∈ fs) (inj : ∀ {x}, inFieldSpans base fs x → Wall d m p lp x)
    (hw0 : MemStackOr s0 s (Wall d m p lp)) (hw : StructMemWrites base [sp] s s') :
    MemStackOr s0 s' (Wall d m p lp) :=
  hw0.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => inj ⟨_, List.mem_singleton.mp hg ▸ hmem, hx⟩) hw)
theorem Ctx.wD {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {D' : Dex} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Dex.size.toNat) (hmem : sp ∈ Dex.fieldSpans)
    (hr : Dex.read s' d = D') (hw : StructMemWrites d [sp] s s') : Ctx s0 s' d m p lp D' M H L :=
  ⟨hr, (Market.read_eq_of_structMemWrites f.vm f.vd (fit1 hfit) (spansDisjoint_symm f.dm) hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vd (fit1 hfit) (spansDisjoint_symm f.dp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vd (fit1 hfit) (spansDisjoint_symm f.dl) hw).trans c.rl,
   wall_upd hmem Or.inl c.w hw⟩
theorem Ctx.wM {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {M' : Market} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat) (hmem : sp ∈ Market.fieldSpans)
    (hr : Market.read s' m = M') (hw : StructMemWrites m [sp] s s') : Ctx s0 s' d m p lp D M' H L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vm (fit1 hfit) f.dm hw).trans c.rd, hr,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vm (fit1 hfit) (spansDisjoint_symm f.mp) hw).trans c.rh,
   (Leg.read_eq_of_structMemWrites f.vl f.vm (fit1 hfit) (spansDisjoint_symm f.ml) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wH {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {H' : PortfolioHeader} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ PortfolioHeader.size.toNat) (hmem : sp ∈ PortfolioHeader.fieldSpans)
    (hr : PortfolioHeader.read s' p = H') (hw : StructMemWrites p [sp] s s') : Ctx s0 s' d m p lp D M H' L :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vp (fit1 hfit) f.dp hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vp (fit1 hfit) f.mp hw).trans c.rm, hr,
   (Leg.read_eq_of_structMemWrites f.vl f.vp (fit1 hfit) (spansDisjoint_symm f.pl) hw).trans c.rl,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inl) c.w hw⟩
theorem Ctx.wL {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {L' : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) {sp : FieldSpan}
    (hfit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat) (hmem : sp ∈ Leg.fieldSpans)
    (hr : Leg.read s' lp = L') (hw : StructMemWrites lp [sp] s s') : Ctx s0 s' d m p lp D M H L' :=
  ⟨(Dex.read_eq_of_structMemWrites f.vd f.vl (fit1 hfit) f.dl hw).trans c.rd,
   (Market.read_eq_of_structMemWrites f.vm f.vl (fit1 hfit) f.ml hw).trans c.rm,
   (PortfolioHeader.read_eq_of_structMemWrites f.vp f.vl (fit1 hfit) f.pl hw).trans c.rh, hr,
   wall_upd hmem (Or.inr ∘ Or.inr ∘ Or.inr) c.w hw⟩
/-! ### 2. Step macros & O(1) peel tactics -/
set_option hygiene false
macro "bdn " x:rcasesPat s:rcasesPat k:rcasesPat : tactic => `(tactic| (
  obtain ⟨$x, $s, $k, hb⟩ := (bind_ok_iff _ _ _ _ _).mp h
  try clear h
  have h := hb
  clear hb))
macro "bd" : tactic => `(tactic| bdn v _ hk)
macro "fin" : tactic => `(tactic| obtain ⟨_, rfl⟩ := (pure_ok_iff _ _ _ _).mp h)
macro "getX " L:ident r:ident : tactic => `(tactic| (
  replace h := HandlerStepAuto.step_get ($L _) h
  rw [c.$r] at h))
macro "setX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, w⟩ := $L _ _ _ _ f.$v hk
  rw [c.$r] at r
  have c := c.$w f (by decide) (by decide) r w))
macro "adX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "sbX " L:ident v:ident w:ident r:ident : tactic => `(tactic| (
  bd
  obtain ⟨r, rv, rn, ro, w⟩ := $L _ _ _ _ _ _ f.$v hk
  rw [c.$r] at r rv rn ro
  have c := c.$w f (by decide) (by decide) r w))
macro "getD " L:ident : tactic => `(tactic| getX $L rd)
macro "adD " L:ident : tactic => `(tactic| adX $L vd wD rd)
macro "sbD " L:ident : tactic => `(tactic| sbX $L vd wD rd)
macro "getM " L:ident : tactic => `(tactic| getX $L rm)
macro "setM " L:ident : tactic => `(tactic| setX $L vm wM rm)
macro "sbM " L:ident : tactic => `(tactic| sbX $L vm wM rm)
macro "setH " L:ident : tactic => `(tactic| setX $L vp wH rh)
macro "adH " L:ident : tactic => `(tactic| adX $L vp wH rh)
macro "sbH " L:ident : tactic => `(tactic| sbX $L vp wH rh)
macro "getL " L:ident : tactic => `(tactic| getX $L rl)
macro "setL " L:ident : tactic => `(tactic| setX $L vl wL rl)
macro "gtL " L:ident : tactic => `(tactic| getL $L)
macro "gtM " L:ident : tactic => `(tactic| getM $L)

theorem kAddU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl
theorem kSubU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := ((subU64At_ok_iff _ _ _ _ _ _ _).mp h).2.2.2 ▸ rfl

private def peelBindStep (h : Lean.Ident) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let evs (ts : Array (Lean.TSyntax `tactic)) := ts.forM Lean.Elab.Tactic.evalTactic
    let id := Lean.mkIdentFrom h.raw
    let ty0 ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs0, _) := ty0.eq? | throwError "peel: not eq"
    let hd0 := lhs0.appFn!.getAppFn
    if !(hd0.isConstOf ``Bind.bind || hd0.isConstOf ``SolanaM.bind) then
      evs #[← `(tactic| try dsimp only at $h:ident)]
    Lean.Elab.Tactic.withMainContext do
    let ty ← Lean.instantiateMVars (← Lean.Meta.inferType (Lean.mkFVar (← Lean.Elab.Tactic.getFVarId h)))
    let some (_, lhs, _) := ty.eq? | throwError "peel: not eq"
    let (hd, args) := (lhs.appFn!.getAppFn, lhs.appFn!.getAppArgs)
    let act? := if hd.isConstOf ``Bind.bind && args.size ≥ 5 then some args[4]!
      else if hd.isConstOf ``SolanaM.bind && args.size ≥ 3 then some args[2]! else none
    let some nm := (act?.bind (·.getAppFn.constName?)) | throwError "peel: not bind"
    let .str pre s := nm | throwError "peel: non-str"
    let (hg, hn) := (id `hg, id `hn)
    let st? := if pre == ``Dex then some (`vd, `wD, `rd) else if pre == ``Market then some (`vm, `wM, `rm)
      else if pre == ``PortfolioHeader then some (`vp, `wH, `rh) else if pre == ``Leg then some (`vl, `wL, `rl)
      else none
    if let some (v, w, r) := st? then
      if s.startsWith "get_" then
        let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
        let proj := id (``Ctx ++ r)
        let c := id `c
        evs #[← `(tactic| replace $h := HandlerStepAuto.step_get ($lem _) $h),
          ← `(tactic| rw [$proj $c] at $h:ident)]
      else
        let (vId, wId, rId) := (id v, id w, id r)
        let lem := id (Lean.Name.str pre ("read_after_" ++ s))
        if s.startsWith "set_" then evs #[← `(tactic| setX $lem $vId $wId $rId)]
        else if s.startsWith "add_" then evs #[← `(tactic| adX $lem $vId $wId $rId)]
        else if s.startsWith "sub_" then evs #[← `(tactic| sbX $lem $vId $wId $rId)]
        else if s.startsWith "require_" then
          let lem := id (Lean.Name.str pre (s ++ "_ok_iff"))
          evs #[← `(tactic| obtain ⟨$hg, $h⟩ := HandlerStepAuto.step_guard ($lem _ _ _) $h)]
        else throwError "peel: op {nm}"
    else if nm == ``LeanSVM.checkedAdd64 || nm == ``LeanSVM.checkedSub64 then
      let lem := id (if nm == ``LeanSVM.checkedAdd64 then ``SvmPeel.bind_checkedAdd64_ok
        else ``SvmPeel.bind_checkedSub64_ok)
      evs #[← `(tactic| obtain ⟨$hn, $h⟩ := $lem $h)]
    else if nm == ``LeanSVM.SolanaM.require || nm == ``LeanSVM.requireKeyEq then
      let lem := id (if nm == ``LeanSVM.SolanaM.require then ``SvmPeel.bind_require_ok
        else ``PeelFrameAuto.bind_requireKeyEq_ok)
      evs #[← `(tactic| obtain ⟨$hg, $h⟩ := $lem $h)]
    else if nm == ``Percolator.Core.Kernels.pubkeyIsZero then
      evs #[← `(tactic| replace $h := PeelFrameAuto.bind_pubkeyIsZero_ok $h)]
    else if [``LeanSVM.loadU8, ``LeanSVM.loadU64, ``LeanSVM.rawLoadU64, ``LeanSVM.AccountView.dataLen].contains nm then
      let lem := id (`LeanSVM.Verify.SvmPeel ++ Lean.Name.mkSimple ("bind_" ++ s ++ "_ok"))
      evs #[← `(tactic| replace $h := $lem $h)]
    else throwError "peel: unsupported op {nm}"

elab "ctx_peel_step " h:ident : tactic => peelBindStep h
macro "ctx_peel " h:ident : tactic => `(tactic| repeat ctx_peel_step $h)
set_option hygiene true
/-! ### 3. `UInt64` bridges & portfolio-level framing -/
theorem u64_add_toNat {x y : UInt64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := toNat_add_eq h
theorem u64_sub_toNat {x y : UInt64} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := toNat_sub_eq h
theorem u64_pos_iff {x : UInt64} : x > 0 ↔ 0 < x.toNat := gt_iff_lt.trans UInt64.lt_iff_toNat_lt
theorem u64_eq_zero_of_not_pos {x : UInt64} (h : ¬ x > 0) : x = 0 := by u64_arith
def minU (a b : UInt64) : UInt64 := if a < b then a else b
theorem minU_toNat (a b : UInt64) : (minU a b).toNat = min a.toNat b.toNat := by
  unfold minU
  split
  all_goals u64_arith
private theorem ite_lt_max {a b : UInt64} : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  split
  all_goals u64_arith
private theorem ite_lt_min {a b : UInt64} : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  split
  all_goals u64_arith
def bucketSum (D : Dex) : Nat :=
  D.totalCapital.toNat + D.totalInsurance.toNat + D.totalResidual.toNat + D.totalRewards.toNat + D.totalBuffer.toNat
def Cons5 (D : Dex) : Prop := bucketSum D = D.vaultBalance.toNat
theorem memStackOr_false_of_stack {s s' : SvmState}
    (h : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : MemStackOr s s' (fun _ => False) :=
  MemStackOr.of_stack_writes _ h
theorem Ctx.stackOnly {s0 s s' : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (c : Ctx s0 s d m p lp D M H L) (f : Frame d m p lp) (hs : MemStackOr s s' (fun _ => False)) :
    Ctx s0 s' d m p lp D M H L :=
  ⟨(Dex.read_eq_of_memStackOr f.vd hs (fun _ _ h => h)).trans c.rd,
   (Market.read_eq_of_memStackOr f.vm hs (fun _ _ h => h)).trans c.rm,
   (PortfolioHeader.read_eq_of_memStackOr f.vp hs (fun _ _ h => h)).trans c.rh,
   (Leg.read_eq_of_memStackOr f.vl hs (fun _ _ h => h)).trans c.rl,
   MemStackOr.trans_same c.w (MemStackOr.weaken (fun _ => False.elim) hs)⟩
theorem inFieldSpans_inSpan {base sz : UInt64} {fs : List FieldSpan} (hv : SpanValid base sz)
    (hfit : ∀ g ∈ fs, g.off.toNat + g.size.toNat ≤ sz.toNat) {x : UInt64} (h : inFieldSpans base fs x) :
    inSpan base sz x :=
  let ⟨g, hg, hx⟩ := h
  hv.inSpan_sub (hfit g hg) hx
theorem c_max : MAX_LEGS.toNat = 8 := rfl
theorem c_leg : Leg.size.toNat = 104 := rfl
theorem c_hdr : PortfolioHeader.size.toNat = 144 := rfl
theorem c_dex : Dex.size.toNat = 136 := rfl
theorem c_mkt : Market.size.toNat = 464 := rfl
theorem c_pfl : PflOff.size.toNat = 976 := rfl
structure PFrame (d m p : Ptr) : Prop where
  vd : SpanValid d Dex.size
  vm : SpanValid m Market.size
  vp : SpanValid p PflOff.size
  dm : spansDisjoint d Dex.size m Market.size
  dp : spansDisjoint d Dex.size p PflOff.size
  mp : spansDisjoint m Market.size p PflOff.size
/-- The runtime portfolio array, with its certified header size, stride and capacity. -/
def legLayout := TypedArrayAuto.ArrayLayout.ofTypedStructArray portfolioLayout (by decide)

theorem legLayout_ptr (p i : Ptr) : legLayout.elemPtr p i.toNat = legPtrAt p i :=
  legLayout.elemPtr_u64 p i

theorem PFrame.arr {d m p : Ptr} (pf : PFrame d m p) : ArraySlotFrame p PortfolioHeader.size Leg.size MAX_LEGS :=
  TypedArrayAuto.ArrayLayout.Valid.to_arraySlotFrame legLayout (by decide) pf.vp
theorem legPtrAt_eq (p i : UInt64) : legPtrAt p i = arraySlotPtr p PortfolioHeader.size Leg.size i := rfl
theorem legPtrAt_toNat {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    (legPtrAt p i).toNat = p.toNat + 144 + i.toNat * 104 := by
  rw [legPtrAt_eq, pf.arr.slotPtr_toNat (c_max ▸ hi), c_hdr, c_leg]
theorem PFrame.leg {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) :
    Frame d m p (legPtrAt p i) := by
  rw [← legLayout_ptr]
  have elem := legLayout.elemSpan_within_totalSpan pf.vp hi
  have hdr := legLayout.hdrSpan_within_totalSpan (base := p)
  have hd : (legLayout.totalSpan p).Disjoint (d, Dex.size) := spansDisjoint_symm pf.dp
  have hm : (legLayout.totalSpan p).Disjoint (m, Market.size) := spansDisjoint_symm pf.mp
  exact ⟨pf.vd, pf.vm, legLayout.hdrSpan_valid pf.vp, legLayout.elemSpan_valid pf.vp hi, pf.dm,
    (hdr.disjoint hd).symm, (elem.disjoint hd).symm,
    (hdr.disjoint hm).symm, (elem.disjoint hm).symm, legLayout.hdrSpan_disjoint_elemSpan pf.vp hi⟩
theorem legs_disj {d m p : Ptr} (pf : PFrame d m p) {i j : UInt64} (hi : i.toNat < 8) (hj : j.toNat < 8)
    (hne : i ≠ j) : spansDisjoint (legPtrAt p i) Leg.size (legPtrAt p j) Leg.size :=
  pf.arr.arraySlot_disj_other (c_max ▸ hi) (c_max ▸ hj) hne
theorem Ctx.other_leg {s0 s : SvmState} {d m p : Ptr} {i j : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (pf : PFrame d m p) (hi : i.toNat < 8) (hj : j.toNat < 8) (hne : i ≠ j)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) : Leg.read s (legPtrAt p j) = Leg.read s0 (legPtrAt p j) := by
  have fj := pf.leg hj
  refine Leg.read_eq_of_memStackOr fj.vl c.w fun x hx hW => ?_
  rcases hW with h | h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.dl) (inFieldSpans_inSpan fj.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.ml) (inFieldSpans_inSpan fj.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.pl) (inFieldSpans_inSpan fj.vp (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (legs_disj pf hj hi hne.symm)
      (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h) hx
/-! ### 4. Waterfall accounting -/
set_option hygiene false in
local notation "creditedMkt% " M:max c:max =>
    { M with insFronted := M.insFronted - minU c M.insFronted,
             insurance := M.insurance + minU c M.insFronted,
             cumRepaid := M.cumRepaid + minU c M.insFronted,
             realizedPool := M.realizedPool + (c - minU c M.insFronted) }
section Credit
variable {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s')
include f hD hM hH hL h
set_option hygiene false in
local notation "CreditAccounting" =>
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
      D' = { D with totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = creditedMkt% M capDeb ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat

private theorem creditMarketFromLoser_core : CreditAccounting ∧
      M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
      M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have := M.insurance.toNat_lt
  have := M.realizedPool.toNat_lt
  unfold creditMarketFromLoser at h
  ctx_peel h
  have hmin := minU_toNat capDeb M.insFronted
  have hsub := toNat_sub_eq (show (minU capDeb M.insFronted).toNat ≤ capDeb.toNat by omega)
  unfold minU at hmin hsub ⊢
  generalize (if capDeb < M.insFronted then capDeb else M.insFronted) = repay at h hmin hsub ⊢
  by_cases hp : repay > 0
  all_goals
    by_cases hq : capDeb - repay > 0
    all_goals simp only [hp, hq, ↓reduceIte] at h
  all_goals
    ctx_peel h
    fin
    try obtain rfl := u64_eq_zero_of_not_pos hp
    try rw [u64_eq_zero_of_not_pos hq] at hsub ⊢
    simp only [UInt64.add_zero, UInt64.sub_zero, UInt64.toNat_zero] at *
    refine ⟨⟨_, _, c, rfl, rfl, hmin, ?_⟩, ?_, ?_⟩
    all_goals
      try dsimp only
      subst_vars
      omega
theorem creditMarketFromLoser_spec : CreditAccounting :=
  (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).1
end Credit
/-! ### 5. `mulHi64`, `StepOK`, saturating `mulDiv64*` -/
private theorem u32_lo (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
private theorem u32_hi (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := UInt64ArithAuto.toNat_shiftRight x 32
theorem mulHi64_spec (a b : UInt64) : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hp {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 64 :=
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by decide)
  have hA := a.toNat_lt
  have hB := b.toNat_lt
  have ha0 := (Nat.div_add_mod' a.toNat (2 ^ 32)).symm
  have hb0 := (Nat.div_add_mod' b.toNat (2 ^ 32)).symm
  have hP0 := hp (Nat.mod_lt a.toNat (by decide)) (Nat.mod_lt b.toNat (by decide))
  have hP1 := hp (Nat.mod_lt a.toNat (by decide)) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  have hP2 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (Nat.mod_lt b.toNat (by decide))
  have hP3 := hp (by omega : a.toNat / 2 ^ 32 < 2 ^ 32) (by omega : b.toNat / 2 ^ 32 < 2 ^ 32)
  unfold mulHi64
  simp only [UInt64.toNat_add, UInt64.toNat_mul, u32_lo, u32_hi]
  generalize a.toNat % 2 ^ 32 = al at *
  generalize a.toNat / 2 ^ 32 = ah at *
  generalize b.toNat % 2 ^ 32 = bl at *
  generalize b.toNat / 2 ^ 32 = bh at *
  rw [Nat.mod_eq_of_lt hP0, Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt hP2, Nat.mod_eq_of_lt hP3]
  have hprod : a.toNat * b.toNat = (ah * bh) * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by
    rw [ha0, hb0]
    grind
  have hlt := Nat.mul_lt_mul'' hA hB
  rw [hprod] at hlt ⊢
  repeat rw [Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
  omega
def StepOK (s s' : SvmState) (k : Nat) : Prop := StackStep s s' k ∧ MemStackOr s s' (fun _ => False) ∧ s'.slot = s.slot
theorem StepOK.refl (s : SvmState) (k : Nat) : StepOK s s k := ⟨MathSpecs.StackStep.refl s k, MemStackOr.refl _ _, rfl⟩
theorem StepOK.trans {s1 s2 s3 : SvmState} {k1 k2 : Nat} (h1 : StepOK s1 s2 k1) (h2 : StepOK s2 s3 k2) :
    StepOK s1 s3 (k1 + k2) := ⟨h1.1.trans h2.1, MemStackOr.trans_same h1.2.1 h2.2.1, h2.2.2.trans h1.2.2⟩
theorem StepOK.mono {s s' : SvmState} {k1 k2 : Nat} (h : StepOK s s' k1) (hle : k1 ≤ k2) : StepOK s s' k2 :=
  ⟨h.1.mono hle, h.2⟩
theorem StepOK.ofStack {s s' : SvmState} {k : Nat} (h1 : StackStep s s' k)
    (h2 : memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (h3 : s'.slot = s.slot) : StepOK s s' k :=
  ⟨h1, memStackOr_false_of_stack h2, h3⟩
theorem mulDiv64_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64 a b d s = .ok q s') : 0 < d.toNat ∧ q.toNat = a.toNat * b.toNat / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, h5, h6, _, h8⟩ := mulDiv64_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h5 h6 h8⟩
theorem mulDiv64Ceil_step {a b d q : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    0 < d.toNat ∧ q.toNat = (a.toNat * b.toNat + d.toNat - 1) / d.toNat ∧ StepOK s s' 8 :=
  let ⟨h1, h2, _, _, _, h6, h7, _, h9⟩ := mulDiv64Ceil_full_spec a b d q s s' hSp h
  ⟨h1, h2, StepOK.ofStack h6 h7 h9⟩
theorem mulHi_ge {a b d : UInt64} (hd : 0 < d.toNat) (h : d ≤ mulHi64 a b) : 2 ^ 64 ≤ a.toNat * b.toNat / d.toNat := by
  have h1 := mulHi64_spec a b ▸ UInt64.le_iff_toNat_le.mp h
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp h1
theorem mulHi_lt {a b d : UInt64} (h : mulHi64 a b < d) : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
  have h1 := mulHi64_spec a b ▸ UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (2 ^ 64)]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp h1
theorem mulDiv64Sat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64Sat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) (a.toNat * b.toNat / d.toNat) ∧ StepOK s s' 8 := by
  unfold mulDiv64Sat at h
  svm_peel_branches h using hSp
  all_goals
    have : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    try have := mulHi_ge hd hbranch
    try have := mulHi_lt (UInt64.not_le.mp hbranch)
    exact ⟨by u64_arith, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
theorem ceilNat_eq (N d : Nat) (hd : 0 < d) : (N + d - 1) / d = if N % d = 0 then N / d else N / d + 1 :=
  if h : N % d = 0 then by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_of_dvd hd h
  else by simpa [MathSpecs.ceilDiv, h] using ceilDiv_eq_floor_add_one_of_mod_pos hd h
private theorem ka_hab {a b : UInt64} (h : (a ||| b) ≤ 0xFFFFFFFF) : (a * b).toNat = a.toNat * b.toNat := by
  have h1 := UInt64.toNat_or a b ▸ UInt64.le_iff_toNat_le.mp h
  have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  exact toNat_mul_eq (Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' (by omega) (by omega))
    (by decide : 2 ^ 32 * 2 ^ 32 = 2 ^ 64))
theorem mulDiv64CeilSat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s s' 8 := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hdm := Nat.div_add_mod' (a.toNat * b.toNat) d.toNat
  have := Nat.mod_lt (a.toNat * b.toNat) hd
  have := d.toNat_lt
  rw [ceilNat_eq _ _ hd]
  unfold mulDiv64CeilSat at h
  svm_peel_branches h using hSp
  all_goals
    subst hret
    refine ⟨?_, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
    try have := mulHi_ge hd hbranch
    try rw [← hmulDiv_2] at hdm ⊢
    try simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, ka_hab hbranch_2] at hbranch_3
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_zero, UInt64.toNat_add,
      UInt64.toNat_one, eM] at *
    split
    all_goals omega
/-! ### 6. Margin requirements & ADL helpers -/
theorem c_pos_scale : POS_SCALE.toNat = 1000000 := rfl
theorem c_bps_den : BPS_DEN.toNat = 10000 := rfl
theorem c_adl_one : ADL_ONE.toNat = 1000000000 := rfl
def marginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000
theorem computeMarginReq_spec {eff mark bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginReq eff mark bps s = .ok r s') :
    r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginReq at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hbranch
    exact ⟨by simpa only [marginReqNat, hbranch, ↓reduceIte, c_pos_scale, c_bps_den, UInt64.toNat_zero] using hretNat,
      hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
def marginFloorNat (eff mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps)
theorem computeMarginWithFloor_spec {eff mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    r.toNat = marginFloorNat eff.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginWithFloor computeMarginReq at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hbranch
    try rw [ite_lt_max, Nat.max_comm, hnat] at hretNat
    exact ⟨by simpa only [marginFloorNat, marginReqNat, hbranch, ↓reduceIte, c_pos_scale, c_bps_den,
      UInt64.toNat_zero] using hretNat, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
def adlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps + adlDustNat eff oi raw)
theorem adlDustMargin_toNat (eff oi raw : UInt64) :
    (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat := by
  unfold adlDustMargin adlDustNat
  simp only [Bool.or_eq_true, beq_iff_eq, ge_iff_le, UInt64.le_iff_toNat_le, eq_iff_toNat, decide_eq_true_eq,
    UInt64.toNat_zero, or_assoc]
  split
  all_goals first | rfl | u64_arith
theorem computeMarginWithAdlFloor_spec {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    r.toNat = marginAdlFloorNat eff.toNat oi.toNat raw.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  unfold computeMarginWithAdlFloor computeMarginReq at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hbranch
    try rw [ite_lt_max, Nat.max_comm, hnat_1, adlDustMargin_toNat] at hretNat
    exact ⟨by simpa only [marginAdlFloorNat, marginReqNat, hbranch, ↓reduceIte, c_pos_scale, c_bps_den,
      UInt64.toNat_zero] using hretNat, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
theorem deriveAdlU64_spec {oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : deriveAdlU64 oi raw s = .ok r s') :
    r.toNat = (if raw = 0 ∨ raw ≤ oi then 1000000000 else 1000000000 * oi.toNat / raw.toNat) ∧
    r.toNat ≤ 1000000000 ∧ StepOK s s' 8 := by
  unfold deriveAdlU64 at h
  svm_peel_branches h using hSp
  all_goals
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ge_iff_le] at hbranch
    rw [c_adl_one] at hretNat
    refine ⟨by simpa only [hbranch, ↓reduceIte] using hretNat, ?_, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
  · omega
  · exact hretNat ▸ Nat.div_le_of_le_mul (by u64_arith)
theorem deriveAdl_frame {oi raw r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : deriveAdlU64 oi raw s = .ok r t) :
    SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 ∧ r ≤ ADL_ONE := by
  have room : StackRoom s 8 := ⟨lo, hi⟩
  refine and_assoc.mp ⟨?_, UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ (deriveAdlU64_spec room run).2.1)⟩
  svm_symexec +split run using [deriveAdlU64]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
def propClampNat (q a b rLeg : Nat) : Nat := min (max 1 ((q * a + b - 1) / b)) rLeg
private theorem prop_ratio_common {z v x k a b cap r : UInt64} {oi raw : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (hv : v.toNat = min x.toNat k.toNat)
    (h : (if (oi == 0 || raw == 0) = true then pure z else if (oi == raw) = true then pure v
          else mulDiv64Ceil x a b >>= fun c => pure (if (if c == 0 then 1 else c) < cap then
            (if c == 0 then 1 else c) else cap) : SolanaM UInt64) s = .ok r s') :
    r.toNat = (if oi = 0 ∨ raw = 0 then z.toNat else if oi = raw then min x.toNat k.toNat
      else propClampNat x.toNat a.toNat b.toNat cap.toNat) ∧ StepOK s s' 8 := by
  svm_symexec +split h
  all_goals subst hret
  · subst hpost
    exact ⟨by simp [hc], StepOK.refl _ _⟩
  · subst hpost
    exact ⟨by rw [ite_eq_right hc, ite_eq_left hc_1, hv], StepOK.refl _ _⟩
  · refine ⟨?_, hstack, hframe.to_memStackOr hSp.2, hframe.slotEq⟩
    rw [ite_lt_min, ite_eq_right hc, ite_eq_right hc_1, propClampNat, ← hmulDiv_2]
    congr 1
    split
    · simp_all
    · rename_i hz
      have : c.toNat ≠ 0 := fun e => hz (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
      omega
theorem proportionalRawRedU64_spec {qty rawLeg rawSide oiSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalRawRedU64 qty rawLeg rawSide oiSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then rawLeg.toNat
      else if oiSide = rawSide then min qty.toNat rawLeg.toNat
      else propClampNat qty.toNat rawSide.toNat oiSide.toNat rawLeg.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem proportionalOiForRawU64_spec {rawClose oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : proportionalOiForRawU64 rawClose oiSide rawSide s = .ok r s') :
    r.toNat = (if oiSide = 0 ∨ rawSide = 0 then 0 else if oiSide = rawSide then min rawClose.toNat oiSide.toNat
      else propClampNat rawClose.toNat oiSide.toNat rawSide.toNat oiSide.toNat) ∧ StepOK s s' 8 :=
  prop_ratio_common hSp ite_lt_min h
theorem postAdlRawAddU64_spec {qty oiSide rawSide r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : postAdlRawAddU64 qty oiSide rawSide s = .ok r s') :
    r.toNat = (if rawSide = 0 then qty.toNat else if oiSide = rawSide then qty.toNat
      else max qty.toNat (qty.toNat * rawSide.toNat / oiSide.toNat)) ∧
    (rawSide ≠ 0 → 0 < oiSide.toNat ∧ oiSide.toNat ≤ rawSide.toNat) ∧ StepOK s s' 8 := by
  unfold postAdlRawAddU64 at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq] at *
    try rw [ite_lt_max, Nat.max_comm, hmulDiv_2] at hretNat
    exact ⟨by simp_all, fun _ => by first | contradiction | exact ⟨by u64_arith, by u64_arith⟩,
      hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
theorem postAdlRawAddU64_err_wipedOut {qty oiSide rawSide : UInt64} (s : SvmState)
    (hr : rawSide ≠ 0) (ho : oiSide = 0) : postAdlRawAddU64 qty oiSide rawSide s = .err PErr.adlHaircutActive s := by
  subst ho
  simp [postAdlRawAddU64, beq_false_of_ne hr, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail]
theorem postAdlRawAddU64_err_overfull {qty oiSide rawSide : UInt64} (s : SvmState) (hr : rawSide ≠ 0)
    (ho : 0 < oiSide.toNat) (hgt : rawSide.toNat < oiSide.toNat) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.invalidParams s := by
  have h1 : decide (oiSide > 0) = true := by simpa using u64_pos_iff.mpr ho
  have h2 : (oiSide == rawSide) = false := beq_false_of_ne fun e => Nat.lt_irrefl _ (e ▸ hgt)
  have h3 : decide (oiSide < rawSide) = false :=
    decide_eq_false fun hh => Nat.lt_asymm hgt (UInt64.lt_iff_toNat_lt.mp hh)
  simp [postAdlRawAddU64, beq_false_of_ne hr, h1, h2, h3, Bind.bind, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.fail]
/-! ### 7. `legEffectiveQty` -/
private theorem read_mkt_oi {m : Ptr} {s : SvmState} {M : Market} (hM : Market.read s m = M) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd = SIDE_LONG then M.oiLong else M.oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
  subst hM
  by_cases hl : sd = SIDE_LONG
  all_goals simp only [hl, beq_iff_eq, ↓reduceIte]
  all_goals exact ⟨rfl, rfl⟩
private theorem qty_step {rawB oi raw r : UInt64} {s s' : SvmState} {f : Nat} {m : SolanaM UInt64}
    (hm : m s = .ok r s' → r.toNat = f ∧ StepOK s s' 8)
    (h : (if (raw == 0) = true then pure 0 else if oi ≥ raw then pure rawB else m) s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else f) ∧ StepOK s s' 8 := by
  by_cases hz : raw = 0
  all_goals
    by_cases ge : oi ≥ raw
    all_goals simp only [beq_iff_eq, hz, ge, ↓reduceIte] at h ⊢
  all_goals first
    | exact hm h
    | obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
      exact ⟨rfl, StepOK.refl _ _⟩
theorem effQtyCeil_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : effQtyCeil rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧ StepOK s s' 8 :=
  qty_step (fun hk => (mulDiv64Ceil_step hSp hk).2) h
theorem legCloseCap_spec {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') :
    r.toNat = (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat) ∧
    StepOK s s' 8 := qty_step (fun hk => (mulDiv64_step hSp hk).2) h
theorem activeEffQty_spec {isActive : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 8) (h : activeEffQty isActive rawB oi raw s = .ok r s') :
    r.toNat = (if isActive = true then (if raw = 0 then 0 else if oi ≥ raw then rawB.toNat
      else (rawB.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) else 0) ∧ StepOK s s' 8 := by
  unfold activeEffQty at h
  cases isActive
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _⟩
  · exact effQtyCeil_spec hSp h
theorem legEffectiveQty_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {r : UInt64} (c : Ctx s0 s d m p lp D M H L) (hSp : StackRoom s 8)
    (h : legEffectiveQty m lp s = .ok r s') :
    r.toNat = (if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
      let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
      let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
        else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat) ∧
    StepOK s s' 8 ∧ Ctx s0 s' d m p lp D M H L := by
  unfold legEffectiveQty at h
  ctx_peel h
  by_cases hc : L.side = SIDE_FLAT ∨ L.rawBasis = 0
  all_goals simp only [Bool.or_eq_true, beq_iff_eq, hc, ↓reduceIte] at h ⊢
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨rfl, StepOK.refl _ _, c⟩
  · unfold sideEffQty at h
    ctx_peel h
    obtain ⟨hq, hs⟩ := effQtyCeil_spec hSp h
    obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
    rw [e1, e2] at hq
    exact ⟨hq, hs, c.stackOnly f hs.2.1⟩
/-! ### 8. Leg-array loops, `freeLegIfEmpty`, `verifyLegFreshAgainstMkt` -/
theorem lt8_of_not_ge {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : idx.toNat < 8 := by
  exact UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
theorem ge8_of_ge {idx : UInt64} (h : idx ≥ MAX_LEGS) : 8 ≤ idx.toNat := UInt64.le_iff_toNat_le.mp h
theorem succ_toNat {idx : UInt64} (h : idx.toNat < 8) : (idx + 1).toNat = idx.toNat + 1 := by u64_arith
private theorem kb_dec {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : 8 - (idx + 1).toNat < 8 - idx.toNat := by
  have h8 := lt8_of_not_ge h
  have := succ_toNat h8
  omega
def FirstRes (P : UInt64 → Prop) (idx r : UInt64) : Prop :=
  (r.toNat < 8 ∧ idx.toNat ≤ r.toNat ∧ P r ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < r.toNat → ¬ P j) ∨
  (r = MAX_LEGS ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → ¬ P j)
theorem FirstRes.stop {P : UInt64 → Prop} {idx : UInt64} (h : 8 ≤ idx.toNat) : FirstRes P idx MAX_LEGS :=
  Or.inr ⟨rfl, fun _ hj hj8 => by omega⟩
theorem FirstRes.here {P : UInt64 → Prop} {idx : UInt64} (h8 : idx.toNat < 8) (hp : P idx) : FirstRes P idx idx :=
  Or.inl ⟨h8, Nat.le_refl _, hp, fun _ hj hjr => by omega⟩
theorem legRange_step {Q : UInt64 → Prop} {idx : UInt64} {b : Nat} (h8 : idx.toNat < 8) (hq : Q idx)
    (hall : ∀ j : UInt64, (idx + 1).toNat ≤ j.toNat → j.toNat < b → Q j) (j : UInt64) (hj : idx.toNat ≤ j.toNat)
    (hjb : j.toNat < b) : Q j := by
  have := succ_toNat h8
  exact if hje : j.toNat = idx.toNat then UInt64.toNat_inj.mp hje ▸ hq else hall j (by omega) hjb
theorem FirstRes.skip {P : UInt64 → Prop} {idx r : UInt64} (h8 : idx.toNat < 8) (hn : ¬ P idx)
    (hr : FirstRes P (idx + 1) r) : FirstRes P idx r := by
  have hs := succ_toNat h8
  exact hr.imp (fun ⟨h1, h2, h3, h4⟩ => ⟨h1, by omega, h3, legRange_step h8 hn h4⟩)
    fun ⟨h1, h2⟩ => ⟨h1, legRange_step h8 hn h2⟩
def LegMatch (s : SvmState) (p mid j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).marketId = mid
theorem FirstRes.active {p mid r : UInt64} {s : SvmState} (hRes : FirstRes (LegMatch s p mid) 0 r)
    (hLt : r < MAX_LEGS) : (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  rcases hRes with ⟨_, _, hM, _⟩ | ⟨hMax, _⟩
  · exact hM.1
  · exact absurd (hMax ▸ hLt) (by decide)
theorem findLegLoop_spec (p mid idx r : UInt64) (s s' : SvmState) (h : findLegLoop p mid idx s = .ok r s') :
    s' = s ∧ FirstRes (LegMatch s p mid) idx r := by
  rw [findLegLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ FirstRes.stop (P := LegMatch s p mid) (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ FirstRes.here (P := LegMatch s p mid) (lt8_of_not_ge hc) ⟨hc_1, hc_2⟩⟩
    | exact (findLegLoop_spec p mid (idx + 1) r s s' h).imp_right
        (FirstRes.skip (lt8_of_not_ge hc) fun hm => by first | exact hc_2 hm.2 | exact hc_1 hm.1)
termination_by 8 - idx.toNat
decreasing_by all_goals exact kb_dec hc
theorem findEmptySlotLoop_spec (p idx r : UInt64) (s s' : SvmState) (h : findEmptySlotLoop p idx s = .ok r s') :
    s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r := by
  rw [findEmptySlotLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ FirstRes.stop (P := fun j => (Leg.read s (legPtrAt p j)).active = 0) (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ FirstRes.here (P := fun j => (Leg.read s (legPtrAt p j)).active = 0)
        (lt8_of_not_ge hc) hc_1⟩
    | exact (findEmptySlotLoop_spec p (idx + 1) r s s' h).imp_right (FirstRes.skip (lt8_of_not_ge hc) hc_1)
termination_by 8 - idx.toNat
decreasing_by all_goals exact kb_dec hc
theorem checkAllLegsFlatLoop_spec (p idx : UInt64) (s s' : SvmState) (h : checkAllLegsFlatLoop p idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
  rw [checkAllLegsFlatLoop] at h
  svm_symexec +split h
  · exact ⟨hpost, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
  · obtain ⟨rfl, hall⟩ := checkAllLegsFlatLoop_spec p (idx + 1) s s' h
    exact ⟨rfl, legRange_step (lt8_of_not_ge hc) hreq hall⟩
termination_by 8 - idx.toNat
decreasing_by all_goals exact kb_dec hc
theorem checkAllLegsFlatLoop_succeeds (p idx : UInt64) (s : SvmState)
    (hflat : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFlatLoop p idx s = .ok () s := by
  rw [checkAllLegsFlatLoop]
  by_cases hi : idx ≥ MAX_LEGS
  all_goals simp only [hi, ↓reduceDIte]
  · rfl
  · have h8 := lt8_of_not_ge hi
    have := succ_toNat h8
    have hab := hflat idx (Nat.le_refl _) h8
    refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s,
      (require_ok_iff ..).mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hab.1, beq_iff_eq.mpr hab.2⟩, rfl⟩, ?_⟩⟩⟩
    exact checkAllLegsFlatLoop_succeeds p (idx + 1) s fun j hj hj8 => hflat j (by omega) hj8
termination_by 8 - idx.toNat
decreasing_by all_goals exact kb_dec hi
theorem zeroWordsLoop_eq (base : UInt64) : ∀ (n : Nat) (o w : UInt64), w.toNat = n →
    zeroWordsLoop base o w = CPI.zeroWords base o w := by
  intro _ o w hw
  clear hw
  induction o, w using zeroWordsLoop.induct with
  | case1 o w h => rw [zeroWordsLoop, CPI.zeroWords, dite_eq_left h, dite_eq_left h]
  | case2 o w h ih => rw [zeroWordsLoop, CPI.zeroWords, dite_eq_right h, dite_eq_right h, ih]
def zeroLeg : Leg :=
  { active := 0, side := 0, bankruptMark := 0, postOracle := 0, marketId := 0, market := Pubkey.zero,
    rawBasis := 0, entryK := 0, posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }
theorem legSlotFrame {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} (hw : StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s') :
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m :=
  let fi := pf.leg hi
  let hfit := fit1 (sp := ⟨0, Leg.size⟩) (n := Leg.size.toNat) (by decide)
  ⟨fun _ hj hne => Leg.read_eq_of_structMemWrites (pf.leg hj).vl fi.vl hfit (legs_disj pf hj hi hne) hw,
   PortfolioHeader.read_eq_of_structMemWrites fi.vp fi.vl hfit fi.pl hw,
   Dex.read_eq_of_structMemWrites fi.vd fi.vl hfit fi.dl hw,
   Market.read_eq_of_structMemWrites fi.vm fi.vl hfit fi.ml hw⟩
def releasable (l : Leg) : Prop :=
  l.active ≠ 0 ∧ l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ l.posPnl = 0 ∧ l.lockedMm = 0

structure ReleaseEffect (p i : Ptr) (s t : SvmState) : Prop where
  clear : releasable (Leg.read s (legPtrAt p i)) → Leg.read t (legPtrAt p i) = zeroLeg
  keep : ¬releasable (Leg.read s (legPtrAt p i)) → t = s
  memory : memEqOutside t.mem s.mem (inSpan (legPtrAt p i) Leg.size)
  stack : t.stackSp = s.stackSp
  slot : t.slot = s.slot

theorem release_effect {p i : Ptr} {s t : SvmState} (valid : SpanValid (legPtrAt p i) Leg.size)
    (run : freeLegIfEmpty p i s = .ok () t) : ReleaseEffect p i s t := by
  unfold freeLegIfEmpty at run
  svm_symexec +split run
  · rw [zeroWordsLoop_eq _ _ _ _ rfl] at run
    obtain ⟨zero, mem, sp⟩ := Leg.zeroInit _ valid run
    exact ⟨fun _ => zero, fun hn => absurd ⟨hc, hc_1.1.1.1, hc_1.1.1.2, hc_1.1.2, hc_1.2⟩ hn,
      mem, sp, HandlerAuto.zeroWords_slot run⟩
  all_goals
    subst hpost
    refine ⟨fun eligible => ?_, fun _ => rfl, memEqOutside_refl _ _, rfl, rfl⟩
    first
    | exact absurd eligible.1 hc
    | exact (hc_1 ⟨⟨⟨eligible.2.1, eligible.2.2.1⟩, eligible.2.2.2.1⟩, eligible.2.2.2.2⟩).elim

theorem wholeLegWrites {p : Ptr} {s t : SvmState} (mem : memEqOutside t.mem s.mem (inSpan p Leg.size)) :
    StructMemWrites p [⟨0, Leg.size⟩] s t :=
  fun _ hx => mem _ fun hw => hx (.inr ⟨_, List.mem_singleton_self _, by simpa [inFieldSpan] using hw⟩)

theorem freeLegIfEmpty_spec {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    StructMemWrites (legPtrAt p i) [⟨0, Leg.size⟩] s s' ∧
    ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0 → Leg.read s' (legPtrAt p i) = zeroLeg) ∧
    (¬ ((Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0) → s' = s) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m := by
  have release := release_effect (pf.leg hi).vl h
  have writes := wholeLegWrites release.memory
  exact ⟨writes, release.clear, release.keep, legSlotFrame pf hi writes⟩
def VerifyStable : Prop := ∀ (pfl lp fc cur : UInt64) (rl : Bool) (s1 s2 : SvmState),
  verifyLegMktFresh pfl lp fc cur rl s1 = .ok () s2 → MemStackOr s1 s2 (fun _ => False)
def FreshFact (s : SvmState) (p fc cur : UInt64) (rl : Bool) (j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).lastRefreshSlot = cur ∧
  (rl = true → (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
    (Leg.read s (legPtrAt p j)).cachedMm ≤ (Leg.read s (legPtrAt p j)).lockedMm) ∧
  (fc ≠ 0 → ∃ s1 s2, verifyLegMktFresh p (legPtrAt p j) fc cur rl s1 = .ok () s2)
private def kb_All (p fc cur : UInt64) (rl : Bool) (idx : UInt64) (s s' : SvmState) : Prop :=
  MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
    (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT → FreshFact s p fc cur rl j
private theorem fresh_step_fin {d m p : Ptr} (pf : PFrame d m p) {fc cur idx : UInt64} {rl : Bool} {s s2 s' : SvmState}
    (h8 : idx.toNat < 8) (hm : MemStackOr s s2 (fun _ => False)) (ih : kb_All p fc cur rl (idx + 1) s2 s')
    (hidx : (Leg.read s (legPtrAt p idx)).active ≠ 0 → (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl idx) : kb_All p fc cur rl idx s s' := by
  refine ⟨MemStackOr.trans_same hm ih.1, legRange_step h8 hidx fun j hj hj8 => ?_⟩
  have e := Leg.read_eq_of_memStackOr (pf.leg hj8).vl hm (fun _ _ h => h)
  simpa only [FreshFact, e] using ih.2 j hj hj8
private theorem verifyFresh_frame {p lp fc cur : UInt64} {rl : Bool} {s t : SvmState} {f : Unit → SolanaM Unit}
    (stable : VerifyStable) (h : (verifyLegMktFresh p lp fc cur rl >>= f) s = .ok () t) :
    ∃ u, verifyLegMktFresh p lp fc cur rl s = .ok () u ∧ MemStackOr s u (fun _ => False) ∧ f () u = .ok () t := by
  obtain ⟨⟨⟩, u, run, next⟩ := (bind_ok_iff ..).mp h
  exact ⟨u, run, stable p lp fc cur rl s u run, next⟩
theorem checkAllLegsFreshLoop_spec {d m p : Ptr} (pf : PFrame d m p) (hV : VerifyStable) (fc cur idx : UInt64)
    (rl : Bool) (s s' : SvmState) (h : checkAllLegsFreshLoop p fc cur idx rl s = .ok () s') :
    MemStackOr s s' (fun _ => False) ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      FreshFact s p fc cur rl j := by
  rw [checkAllLegsFreshLoop] at h
  svm_symexec +split h using [verifyFresh_frame]
  all_goals first
    | subst hpost
      exact ⟨MemStackOr.refl _ _, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
    | refine fresh_step_fin pf (lt8_of_not_ge hc) (by first | assumption | exact MemStackOr.refl _ _)
        (checkAllLegsFreshLoop_spec pf hV fc cur (idx + 1) rl _ s' h) fun _ _ => ?_
      first
      | contradiction
      | exact ⟨by assumption, fun _ => by first | contradiction | exact hreq_1,
          fun _ => by first | contradiction | exact ⟨_, _, hverifyLegMktFresh⟩⟩
termination_by 8 - idx.toNat
decreasing_by all_goals exact kb_dec hc
def kSideOf (M : Market) (side : UInt8) : UInt64 := if side == SIDE_LONG then M.kLong else M.kShort
private theorem mkt_side_eq (m : Ptr) (s : SvmState) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      kSideOf (Market.read s m) sd ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd == SIDE_LONG then (Market.read s m).oiLong else (Market.read s m).oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd == SIDE_LONG then (Market.read s m).rawBasisLong else (Market.read s m).rawBasisShort) := by
  unfold kSideOf
  cases sd == SIDE_LONG
  all_goals exact ⟨rfl, rfl, rfl⟩
/-- Upstream #389, #404: the price of an ACTIVE market is no older than the market's own `maxStaleness`.
A market that winds down has a fixed price, so its age does not count. -/
def YoungPrice (M : Market) (cur : UInt64) : Prop :=
  M.status = STATUS_ACTIVE → (if cur ≥ M.lastOracleSlot then cur - M.lastOracleSlot else 0) ≤ M.maxStaleness
/-- The price-age check only reads, and it passes exactly on a young price (or when the path is not locked). -/
theorem requireYoungPrice_ok_iff (m cur : UInt64) (rl : Bool) (s t : SvmState) :
    requireYoungPrice m cur rl s = .ok () t ↔ t = s ∧ (rl = true → YoungPrice (Market.read s m) cur) := by
  cases rl
  · exact (pure_ok_iff ..).trans ⟨fun h => ⟨h.2, fun e => Bool.noConfusion e⟩, fun h => ⟨rfl, h.1⟩⟩
  · by_cases ha : (Market.read s m).status = STATUS_ACTIVE
    · have run : requireYoungPrice m cur true s = checkOracleFresh m cur s := by
        change (if ((Market.read s m).status == STATUS_ACTIVE) = true then checkOracleFresh m cur else (pure () : SolanaM Unit)) s = _
        rw [ite_eq_left (beq_iff_eq.mpr ha)]
      rw [run]
      refine Iff.trans (require_ok_iff (decide ((if cur ≥ (Market.read s m).lastOracleSlot then
        cur - (Market.read s m).lastOracleSlot else 0) ≤ (Market.read s m).maxStaleness)) PErr.oracleStale () s t) ?_
      rw [decide_eq_true_iff]
      exact ⟨fun h => ⟨h.2, fun _ _ => h.1⟩, fun h => ⟨h.2 rfl ha, h.1⟩⟩
    · have run : requireYoungPrice m cur true s = (pure () : SolanaM Unit) s := by
        change (if ((Market.read s m).status == STATUS_ACTIVE) = true then checkOracleFresh m cur else (pure () : SolanaM Unit)) s = _
        rw [ite_eq_right (fun e => ha (beq_iff_eq.mp e))]
      rw [run]
      exact (pure_ok_iff ..).trans ⟨fun h => ⟨h.2, fun _ e => absurd e ha⟩, fun h => ⟨rfl, h.1⟩⟩
theorem requireYoungPrice_pure (m cur : UInt64) (rl : Bool) : PureM (requireYoungPrice m cur rl) :=
  fun s _ t h => ((requireYoungPrice_ok_iff m cur rl s t).mp h).1
instance instRequireYoungPrice (m cur : UInt64) (rl : Bool) : PureOp (requireYoungPrice m cur rl) :=
  ⟨requireYoungPrice_pure m cur rl⟩
theorem requireYoungPrice_run {m cur : UInt64} {rl : Bool} {s : SvmState}
    (h : rl = true → YoungPrice (Market.read s m) cur) : requireYoungPrice m cur rl s = .ok () s :=
  (requireYoungPrice_ok_iff m cur rl s s).mpr ⟨rfl, h⟩
@[svm_symexec_rule] theorem step_requireYoungPrice {β : Type} {m cur : UInt64} {rl : Bool} {f : Unit → SolanaM β} {r : β}
    {s s' : SvmState} (h : (requireYoungPrice m cur rl >>= f) s = .ok r s') :
    (rl = true → YoungPrice (Market.read s m) cur) ∧ f () s = .ok r s' := by
  obtain ⟨_, h1, h2⟩ := bind_pureM_ok h
  exact ⟨((requireYoungPrice_ok_iff m cur rl s s).mp h1).2, h2⟩
theorem verifyLegFreshAgainstMkt_spec (pfl lp mkt progId cur : UInt64) (rl : Bool) (s s' : SvmState)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur rl s = .ok () s') :
    let M := Market.read s (AccountView.dataPtr mkt)
    let L := Leg.read s lp
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf M L.side ∧ (M.lastOracleSlot ≠ cur ∨ L.postOracle = 1) ∧ (rl = true → YoungPrice M cur) ∧
      let oiSide := if L.side == SIDE_LONG then M.oiLong else M.oiShort
      let rawSide := if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      ∃ s1 effRaw s2 expMm0, effQtyCeil L.rawBasis oiSide rawSide s = .ok effRaw s1 ∧
        computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.mmBps M.minMm s1 = .ok expMm0 s2 ∧
        (Leg.read s2 lp).cachedMm = (if L.rawBasis > 0 && expMm0 < M.minMm then M.minMm else expMm0) ∧
        (rl = true → ∃ s3 expIm0, computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.imBps M.minMm s2 =
            .ok expIm0 s3 ∧
          (Leg.read s3 lp).cachedIm = (if L.rawBasis > 0 && expIm0 < M.minMm then M.minMm else expIm0))) ∨
    (L.bankruptMark ≠ 0 ∧ rl = false ∧ kSideOf M L.side < L.entryK ∧ ∃ s1 loss,
      mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf M L.side) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
      (Leg.read s1 lp).posPnl.toNat + (PortfolioHeader.read s1 pfl).capital.toNat +
        (Leg.read s1 lp).lockedMm.toNat < loss.toNat) := by
  intro M L
  obtain ⟨hkEq, hoi, hrw⟩ := mkt_side_eq (AccountView.dataPtr mkt) s L.side
  unfold verifyLegFreshAgainstMkt at h
  svm_peel_branches h
  · rw [hkEq] at hreq_3
    obtain ⟨hYoung, h⟩ := step_requireYoungPrice h
    svm_peel_body h
    rw [hoi, hrw] at h
    bdn eff sA hA
    bdn e0 sB hB
    svm_peel_body h
    refine Or.inl ⟨hreq_2, hreq_3, by simpa [bne_iff_ne] using hreq_4, hYoung,
      sA, eff, sB, e0, hA, hB, by assumption, fun hrl => ?_⟩
    rw [ite_eq_left hrl] at h
    bdn i0 sC hC
    svm_symexec h
    refine ⟨sC, i0, hC, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hreq_6
  · rw [hkEq] at h hreq_2
    bdn loss sL hL
    svm_symexec h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbranch
    refine Or.inr ⟨hbranch.1, by simpa using hbranch.2, hreq_2, _, loss, hL, ?_⟩
    have hlt := UInt64.lt_iff_toNat_lt.mp hreq_3
    rwa [toNat_add_eq hadd_1, toNat_add_eq hadd] at hlt
/-! ### 9. Winner realization, shortfall & `writeOffShortfall` -/
def MktPnlSolvent (M : Market) : Prop := M.totalPosPnl.toNat + M.insFronted.toNat ≤ M.realizedPool.toNat
/-- Fields preserved by settlement, including the identifiers used at transaction commit. -/
def settlementKeys (D : Dex) (M : Market) :=
  (D.magic, D.quoteMint, D.vaultPda, M.magic, M.dex, M.maxFrontBps, M.resolvedNum, M.resolvedDen, mktFrozenFields M)

structure MktRel (D D' : Dex) (M M' : Market) (stable : Prop := True) : Prop where
  inv : MktGlobalInv M → MktGlobalInv M'
  keys : settlementKeys D' M' = settlementKeys D M
  status : stable → M'.status = M.status
  badDebt : ∃ sf : UInt64, (stable → sf = 0) ∧
    M'.buffer = M.buffer - minU sf M.buffer ∧
    M'.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer

private theorem minU_zero_l (x : UInt64) : minU 0 x = 0 := by
  apply UInt64.toNat_inj.mp
  rw [minU_toNat]
  simp

theorem MktRel.refl {D : Dex} {M : Market} {stable : Prop} : MktRel D D M M stable :=
  ⟨id, rfl, fun _ => rfl, 0, fun _ => rfl, by simp [minU_zero_l], by simp [minU_zero_l]⟩
theorem MktRel.trans {D D1 D2 : Dex} {M M1 M2 : Market} {stable : Prop}
    (a : MktRel D D1 M M1 stable) (b : MktRel D1 D2 M1 M2) : MktRel D D2 M M2 stable := by
  obtain ⟨sf, hsf, hb1, hc1⟩ := a.badDebt
  obtain ⟨sf2, hsf2, hb2, hc2⟩ := b.badDebt
  have hz : sf2 = 0 := hsf2 trivial
  exact ⟨b.inv ∘ a.inv, b.keys.trans a.keys, fun hs => (b.status trivial).trans (a.status hs),
    sf, hsf, by rw [hb2, hz, minU_zero_l, UInt64.sub_zero, hb1],
    by rw [hc2, hz, minU_zero_l, UInt64.add_zero, hc1]⟩

set_option hygiene false in
local notation "frontedMkt% " M:max pos:max rPool:max =>
    { M with realizedPool := M.realizedPool - minU pos rPool,
             insurance := M.insurance - (pos - minU pos rPool),
             insFronted := M.insFronted + (pos - minU pos rPool),
             cumFronted := M.cumFronted + (pos - minU pos rPool),
             totalPosPnl := M.totalPosPnl - pos }
set_option hygiene false in
local notation "WriteOffOut% " a:max b:max =>
    ∃ D' M', Ctx a b d m p lp D' M' H L ∧
      D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                    totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                    totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                    insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                    insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                    cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                    realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M')
theorem credit_mkt_inv_spec {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv (creditedMkt% M capDeb) := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  refine ⟨h1, h2, h3, ?_, fun hb => by simp [hz hb, minU], h6⟩
  rcases hmx with pool | fronted
  · unfold minU
    split
    all_goals simp [pool]
  · simp [fronted, minU]
theorem realizeFrontedPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') : rPool.toNat + availIns.toNat < 2 ^ 64 ∧
    ((ret = posPnl ∧ s' = s ∧ ¬ (totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat)) ∨
     (ret = 0 ∧ totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
        D' = { D with totalResidual := D.totalResidual - minU posPnl rPool,
                      totalInsurance := D.totalInsurance - (posPnl - minU posPnl rPool),
                      totalCapital := D.totalCapital + posPnl } ∧
        M' = frontedMkt% M posPnl rPool ∧
        H' = { H with capital := H.capital + posPnl } ∧ posPnl.toNat ≤ M.totalPosPnl.toNat ∧
        H'.capital.toNat = H.capital.toNat + posPnl.toNat ∧ bucketSum D' = bucketSum D ∧
        D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeFrontedPnl at h
  ctx_peel h
  refine ⟨hn, ?_⟩
  by_cases hc : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  all_goals simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    have hc1 : totPnl.toNat ≤ rPool.toNat + availIns.toNat := by u64_arith
    have hc2 : posPnl.toNat ≤ totPnl.toNat := by u64_arith
    have hRn := minU_toNat posPnl rPool
    unfold minU at hRn ⊢
    generalize (if posPnl < rPool then posPnl else rPool) = fromR at h hRn ⊢
    have hsub := toNat_sub_eq (show fromR.toNat ≤ posPnl.toNat by omega)
    generalize posPnl - fromR = fromIns at h hsub ⊢
    by_cases h1 : fromR > 0
    all_goals
      by_cases h2 : fromIns > 0
      all_goals simp only [h1, h2, ↓reduceIte] at h
    all_goals
      ctx_peel h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      try obtain rfl := u64_eq_zero_of_not_pos h1
      try obtain rfl := u64_eq_zero_of_not_pos h2
      try simp only at *
      refine ⟨hr0, hc1, hc2, _, _, _, by simpa using c, rfl, rfl, rfl, by omega, ?_, ?_, rfl, ?_⟩
      all_goals
        simp (disch := assumption) only [bucketSum, MktPnlSolvent, toNat_sub_eq, toNat_add_eq, UInt64.sub_zero,
          UInt64.add_zero, UInt64.toNat_zero] at hsub ⊢
        try omega
  · left
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, toNat_add_eq hn] at hc
    exact ⟨rfl, rfl, hc⟩
def WinnerOut (s s' : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader)
    (L : Leg) (pos ret : UInt64) : Prop :=
  (ret = pos ∧ Ctx s s' d m p lp D M H L) ∨ (ret = 0 ∧ pos.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ H'.capital.toNat = H.capital.toNat + pos.toNat ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      ((M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧
        D' = { D with totalResidual := D.totalResidual - pos, totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos }) ∨
       (D' = { D with totalResidual := D.totalResidual - minU pos M.realizedPool,
                      totalInsurance := D.totalInsurance - (pos - minU pos M.realizedPool),
                      totalCapital := D.totalCapital + pos } ∧
        M' = frontedMkt% M pos M.realizedPool ∧ H' = { H with capital := H.capital + pos })))
theorem frontedFinish {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    WinnerOut s s' d m p lp D M H L pos ret := by
  obtain ⟨-, ⟨hr0, rfl, -⟩ | ⟨hr0, -, -, D', M', H', c', hD, hM, hH, hpos, hcap, hb, hv, hsol⟩⟩ :=
    realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s' c.rd c.rm c.rh c.rl h
  · exact Or.inl ⟨hr0, c⟩
  · exact Or.inr ⟨hr0, hpos, D', M', H', c.trans c', hcap, hb, hv, hsol, Or.inr ⟨hD, hM, hH⟩⟩
theorem realizeWinnerPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0.trans (eq_of_beq (by assumption)).symm, c⟩
  ctx_peel h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0, c⟩
  split at h
  · rename_i hc
    ctx_peel h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    simp only at *
    refine Or.inr ⟨hr0, by assumption, _, _, _, c, toNat_add_eq (by assumption), ?_, rfl, ?_,
      Or.inl ⟨UInt64.le_iff_toNat_le.mp hc.1, rfl, rfl, rfl⟩⟩
    all_goals
      simp (disch := assumption) only [bucketSum, MktPnlSolvent, toNat_sub_eq, toNat_add_eq]
      omega
  ctx_peel h
  split at h
  · ctx_peel h
    by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    all_goals bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
      exact frontedFinish f posPnl ret _ c h
    · exact frontedFinish f posPnl ret _ (c.stackOnly f (mulDiv64_step hSp hk).2.2.2.1) h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0, c⟩
theorem realizeWinnerPnl_mf0 {d m p posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hr : ret = 0)
    (hm : (Market.read s m).maxFrontBps = 0) :
    (Market.read s m).totalPosPnl.toNat ≤ (Market.read s m).realizedPool.toNat ∨ posPnl = 0 := by
  have hm' : s.readU16 (m + Market.maxFrontBpsOff) = 0 := hm
  unfold realizeWinnerPnl at h
  svm_symexec +split h
  all_goals first
    | exact Or.inr hc
    | exact Or.inr (hret.symm.trans hr)
    | exact Or.inl (UInt64.le_iff_toNat_le.mp hc_2.1)
    | simp [hm'] at hc_3
theorem minU_zero_left (x : UInt64) : minU 0 x = 0 := by simp [minU]
theorem creditMarketFromLoser_bounds {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
    M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 :=
  (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).2
private theorem creditLoss_solv (rPool insF totPnl cap : UInt64)
    (hbR : rPool.toNat + (cap.toNat - (minU cap insF).toNat) < 2 ^ 64)
    (hs : totPnl.toNat + insF.toNat ≤ rPool.toNat) :
    totPnl.toNat + (insF - minU cap insF).toNat ≤ (rPool + (cap - minU cap insF)).toNat := by
  have hmr := minU_toNat cap insF
  u64_arith
theorem writeOffShortfall_spec {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    ret = sf ∧ ((sf = 0 ∧ Ctx s s' d m p lp D M H L) ∨ (sf ≠ 0 ∧ allowBankrupt = true ∧ WriteOffOut% s s')) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold writeOffShortfall at h
  by_cases hs0 : (sf == 0) = true
  all_goals simp only [hs0, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨hr0.trans (eq_of_beq hs0).symm, Or.inl ⟨eq_of_beq hs0, c⟩⟩
  · cases allowBankrupt
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      have hmin := minU_toNat sf M.buffer
      generalize hcv : (if sf < M.buffer then sf else M.buffer) = cc at h
      rw [show minU sf M.buffer = cc from hcv] at hmin ⊢
      have hne : sf ≠ 0 := fun hz => hs0 (by simp [hz])
      by_cases hcp : cc > 0
      all_goals simp only [hcp, ↓reduceIte] at h
      · ctx_peel h
        bd
        obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, -⟩ := creditMarketFromLoser_core f cc _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        refine ⟨hr0, Or.inr ⟨hne, rfl, _, _, c.trans c2, rfl, rfl, ?_, rfl,
          fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩⟩
        simp (disch := assumption) only [bucketSum, toNat_sub_eq] at hsum ⊢
        omega
      · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        obtain rfl := u64_eq_zero_of_not_pos hcp
        exact ⟨hr0, Or.inr ⟨hne, rfl, _, _, c, by simp [minU_zero_left], by simp [minU_zero_left],
          by simp, by simp, fun hs => by simpa [minU_zero_left] using hs⟩⟩
/-! ### 10. `syncLegMargins` and exact `Σ` invariants -/
def effNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
    let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
    let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
      else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat
def newMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat else marginAdlFloorNat (effNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat M.minMm.toNat
def lockRebal (oldLock newMm cap tlm : UInt64) : UInt64 × UInt64 × UInt64 :=
  if oldLock > newMm then (newMm, cap + (oldLock - newMm), tlm - (oldLock - newMm))
  else if newMm > oldLock then
    (if minU (newMm - oldLock) cap > 0
     then (oldLock + minU (newMm - oldLock) cap, cap - minU (newMm - oldLock) cap, tlm + minU (newMm - oldLock) cap)
     else (oldLock, cap, tlm))
  else (oldLock, cap, tlm)
def LockFacts (oldLock newMm cap tlm : UInt64) : Prop :=
  (lockRebal oldLock newMm cap tlm).2.1.toNat + (lockRebal oldLock newMm cap tlm).2.2.toNat = cap.toNat + tlm.toNat ∧
  (lockRebal oldLock newMm cap tlm).2.2.toNat + oldLock.toNat = tlm.toNat + (lockRebal oldLock newMm cap tlm).1.toNat
theorem newMargin_toNat {L : Leg} {M : Market} {bps eff n0 newMm : UInt64} (heff : eff.toNat = effNat L M)
    (hq : n0.toNat = marginAdlFloorNat eff.toNat (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat M.markPrice.toNat bps.toNat M.minMm.toNat)
    (hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
            then M.minMm else n0) = newMm) : newMm.toNat = newMarginNat L M bps := by
  subst hNM
  unfold newMarginNat
  dsimp only
  rw [← heff, ← hq, UInt64ArithAuto.toNat_ite]
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
theorem tot_nat {tot old new : UInt64} (hn : (if tot ≥ old then tot - old else 0).toNat + new.toNat < 2 ^ 64)
    (hle : old.toNat ≤ tot.toNat) :
    ((if tot ≥ old then tot - old else 0) + new).toNat + old.toNat = tot.toNat + new.toNat := by
  simp only [UInt64.le_iff_toNat_le.mpr hle, ↓reduceIte] at hn ⊢
  u64_arith
theorem syncLegMargins_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ∃ newMm newIm : UInt64, newMm.toNat = newMarginNat L M M.mmBps ∧ newIm.toNat = newMarginNat L M M.imBps ∧
      Ctx s s' d m p (legPtrAt p slotIdx) D M
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm,
                 capital := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).2.2 }
        { L with cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
                 lockedMm := (lockRebal L.lockedMm newMm H.capital H.totalLockedMm).1 } ∧
      LockFacts L.lockedMm newMm H.capital H.totalLockedMm ∧
      (L.cachedMm.toNat ≤ H.totalMm.toNat →
        ((if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + newMm).toNat + L.cachedMm.toNat =
          H.totalMm.toNat + newMm.toNat) ∧
      (L.cachedIm.toNat ≤ H.totalIm.toNat →
        ((if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + newIm).toNat + L.cachedIm.toNat =
          H.totalIm.toNat + newIm.toNat) ∧
      (∃ sm : SvmState, StackStep s sm 40) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  unfold syncLegMargins at h
  ctx_peel h
  bdn eff _ hkEff
  obtain ⟨hqEff, hs⟩ := activeEffQty_spec (hSp.mono (by omega)) hkEff
  have c := c.stackOnly f hs.2.1
  ctx_peel h
  bdn newMm0 _ hkMm
  obtain ⟨hq1, hs1⟩ := computeMarginWithAdlFloor_spec (MathSpecs.StackStep.room_after (hSp.mono (by omega)) hs.1) hkMm
  have c := c.stackOnly f hs1.2.1
  ctx_peel h
  bdn newIm0 _ hkIm
  obtain ⟨hq2, hs2⟩ := computeMarginWithAdlFloor_spec (MathSpecs.StackStep.room_after hSp (hs.1.trans hs1.1)) hkIm
  have c := c.stackOnly f hs2.2.1
  rw [e1, e2] at hqEff hq1 hq2
  have hq0 : eff.toNat = effNat L M := by
    rw [hqEff, effNat]
    by_cases hf : L.side = SIDE_FLAT
    all_goals
      by_cases hr : L.rawBasis = 0
      all_goals simp [hf, hr, UInt64.pos_iff_ne_zero]
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newMm0 < M.minMm)) = true
    then M.minMm else newMm0) = newMm at h
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (newIm0 < M.minMm)) = true
    then M.minMm else newIm0) = newIm at h
  ctx_peel h
  refine ⟨newMm, newIm, newMargin_toNat hq0 hq1 hNM, newMargin_toNat hq0 hq2 hNI, ?_⟩
  rw [← and_assoc]
  refine ⟨?_, tot_nat (by assumption), tot_nat (by assumption), _, (hs.1.trans hs1.1).trans hs2.1⟩
  have hm := minU_toNat (newMm - L.lockedMm) H.capital
  unfold minU at hm
  unfold LockFacts lockRebal minU
  by_cases hA : L.lockedMm > newMm
  all_goals simp only [hA, ↓reduceIte] at h ⊢
  case' neg =>
    by_cases hB : newMm > L.lockedMm
    all_goals simp only [hB, ↓reduceIte] at h ⊢
    case' pos =>
      by_cases hT : (if newMm - L.lockedMm < H.capital then newMm - L.lockedMm else H.capital) > 0
      all_goals simp only [hT, ↓reduceIte] at ⊢
  all_goals
    ctx_peel h
    try simp only [hT, ↓reduceIte] at h
    ctx_peel h
    try fin
    try
      obtain ⟨r, w⟩ := Leg.read_after_set_lockedMm _ _ _ _ f.vl h
      rw [c.rl] at r
      have c := c.wL f (by decide) (by decide) r w
    exact ⟨by simpa using c, by u64_arith, by u64_arith⟩
theorem ceilSat_frame {a b d q : UInt64} {s s' : SvmState}
    (h : mulDiv64CeilSat a b d s = .ok q s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [mulDiv64CeilSat]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
theorem margin_frame {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') (hSp : StackRoom s 16) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 16 := by
  svm_symexec +split h using [computeMarginWithAdlFloor, computeMarginReq]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
private theorem activeEffQty_rule {isAct : Bool} {rawB oi raw r : UInt64} {s s' : SvmState}
    (h : activeEffQty isAct rawB oi raw s = .ok r s') (hSp : StackRoom s 8) :
    SymExec.SymFrame (fun _ => False) s s' ∧ StackStep s s' 8 := by
  svm_symexec +split h using [activeEffQty, effQtyCeil]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by first | exact .of_eq hpost _ _ | svm_step_compose)
theorem syncLegMargins_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx curSlot : UInt64} (hi : slotIdx.toNat < 8)
    {s s' : SvmState} (h : syncLegMargins m p slotIdx curSlot s = .ok () s') (hSp : StackRoom s 40) :
    SymExec.SymFrame (AccountFrameAuto.WallOf [(p, PflOff.size), (legPtrAt p slotIdx, Leg.size)]) s s' ∧
      StackStep s s' 40 := by
  have vp := pf.vp
  have vl := (pf.leg hi).vl
  svm_symexec +split h using [syncLegMargins, activeEffQty_rule, margin_frame]
  all_goals exact AccountFrameAuto.StepFrame.iff_symFrame.mp (by svm_step_compose)
def legSum (f : Leg → UInt64) (s : SvmState) (p : Ptr) : Nat :=
  ((List.range 8).map fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat).sum
abbrev sumCachedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedMm s p
abbrev sumCachedIm (s : SvmState) (p : Ptr) : Nat := legSum Leg.cachedIm s p
abbrev sumLockedMm (s : SvmState) (p : Ptr) : Nat := legSum Leg.lockedMm s p
theorem sum_update (g g' : Nat → Nat) (i : Nat) :
    ∀ n, i < n → (∀ j, j < n → j ≠ i → g' j = g j) →
      ((List.range n).map g').sum + g i = ((List.range n).map g).sum + g' i := by
  intro n hi h
  simpa only [TypedArrayAuto.natSum_eq_list_sum] using TypedArrayAuto.natSum_update g g' hi h
theorem le_sum (g : Nat → Nat) (i : Nat) (hi : i < 8) : g i ≤ ((List.range 8).map g).sum :=
  TypedArrayAuto.natSum_eq_list_sum g 8 ▸ TypedArrayAuto.elem_le_natSum g hi
theorem ofNat_toNat' {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j :=
  UInt64.toNat_ofNat_of_lt' (show j < 2 ^ 64 by omega)
theorem legSum_ge (f : Leg → UInt64) (s : SvmState) (p : Ptr) {i : UInt64} (hi : i.toNat < 8) :
    (f (Leg.read s (legPtrAt p i))).toNat ≤ legSum f s p := by
  simpa only [UInt64.ofNat_toNat, legSum] using
    le_sum (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat hi
theorem ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by rwa [ofNat_toNat' hj]
theorem ofNat_ne {j : Nat} {i : UInt64} (hj : j < 8) (hne : j ≠ i.toNat) : UInt64.ofNat j ≠ i :=
  fun e => hne (by rw [← e, ofNat_toNat' hj])
theorem legSum_upd (f : Leg → UInt64) {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s s' d m p (legPtrAt p i) D M H L) :
    legSum f s' p + (f (Leg.read s (legPtrAt p i))).toNat =
      legSum f s p + (f (Leg.read s' (legPtrAt p i))).toNat := by
  have := sum_update (fun j => (f (Leg.read s (legPtrAt p (UInt64.ofNat j)))).toNat)
    (fun j => (f (Leg.read s' (legPtrAt p (UInt64.ofNat j)))).toNat) i.toNat 8 hi
    (fun j hj hne => by rw [Ctx.other_leg pf hi (ofNat_lt8 hj) (ofNat_ne hj hne).symm c])
  unfold legSum
  simpa only [UInt64.ofNat_toNat] using this
theorem syncLegMargins_sums {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    ((PortfolioHeader.read s p).totalMm.toNat = sumCachedMm s p →
      (PortfolioHeader.read s' p).totalMm.toNat = sumCachedMm s' p) ∧
    ((PortfolioHeader.read s p).totalIm.toNat = sumCachedIm s p →
      (PortfolioHeader.read s' p).totalIm.toNat = sumCachedIm s' p) ∧
    ((PortfolioHeader.read s p).totalLockedMm.toNat = sumLockedMm s p →
      (PortfolioHeader.read s' p).totalLockedMm.toNat = sumLockedMm s' p) ∧
    (PortfolioHeader.read s' p).capital.toNat + (PortfolioHeader.read s' p).totalLockedMm.toNat =
      (PortfolioHeader.read s p).capital.toNat + (PortfolioHeader.read s p).totalLockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨newMm, newIm, -, -, c, hLF, hMt, hIt, -⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  have hsum (gf : Leg → UInt64) (oldTot newTot : UInt64)
      (hNew : newTot.toNat + (gf (Leg.read s (legPtrAt p slotIdx))).toNat =
        oldTot.toNat + (gf (Leg.read s' (legPtrAt p slotIdx))).toNat) (hT : oldTot.toNat = legSum gf s p) :
      newTot.toNat = legSum gf s' p := by
    have := legSum_upd gf pf hi c
    omega
  rw [c.rl] at hsum
  refine ⟨fun hT => c.rh ▸ hsum Leg.cachedMm _ _ (hMt (hT ▸ legSum_ge Leg.cachedMm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.cachedIm _ _ (hIt (hT ▸ legSum_ge Leg.cachedIm s p hi)) hT,
    fun hT => c.rh ▸ hsum Leg.lockedMm _ _ hLF.2 hT, c.rh ▸ hLF.1,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
/-! ### 11. `settleFirewallLoss` -/
theorem ite_bind_unit {β : Type} (c : Prop) [Decidable c] (A : SolanaM Unit) (k : Unit → SolanaM β) :
    ((if c then A else pure ()) >>= k) = (if c then A >>= k else k ()) := by
  split
  all_goals rfl
def burnStep (m : Ptr) (pb : UInt64) : SolanaM Unit :=
  if pb > 0 then (Market.sub_totalPosPnl m pb >>= fun _ => pure ()) else pure ()
def freeStep (p : Ptr) (freeCap fd : UInt64) : SolanaM Unit :=
  if fd > 0 then PortfolioHeader.set_capital p (freeCap - fd) else pure ()
def lockStep (p lp : Ptr) (legLock ld : UInt64) : SolanaM Unit :=
  if ld > 0 then
    (Leg.set_lockedMm lp (legLock - ld) >>= fun _ =>
      PortfolioHeader.sub_totalLockedMm p ld >>= fun _ => pure ())
  else pure ()
def capStep (d m : Ptr) (capDeb : UInt64) : SolanaM Unit :=
  if capDeb > 0 then (Dex.sub_totalCapital d capDeb >>= fun _ => creditMarketFromLoser d m capDeb) else pure ()
def sflModel (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) : SolanaM (UInt64 × UInt64) := do
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let sf ← writeOffShortfall d m (((loss - pb) - fd) - ld) ab
  capStep d m (fd + ld)
  return (posPnl - pb, sf)
theorem sfl_eq_model (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) :
    settleFirewallLoss d m p lp posPnl loss ab = sflModel d m p lp posPnl loss ab := by
  unfold settleFirewallLoss sflModel burnStep freeStep lockStep capStep
  simp only [ite_bind_unit, bind_assoc, pure_bind]
theorem burnStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : burnStep m pb s = .ok () s1) :
    ∃ M', Ctx s0 s1 d m p lp D M' H L ∧ M' = { M with totalPosPnl := M.totalPosPnl - pb } ∧
      pb.toNat ≤ M.totalPosPnl.toNat := by
  unfold burnStep at h
  by_cases hq : pb > 0
  all_goals simp only [hq, ↓reduceIte] at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, c, rfl, by omega⟩
  · exact ⟨_, c, by simp [u64_eq_zero_of_not_pos hq], by simp [u64_eq_zero_of_not_pos hq]⟩
theorem freeStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (freeCap fd : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hfc : freeCap = H.capital) (h : freeStep p freeCap fd s = .ok () s1) :
    ∃ H', Ctx s0 s1 d m p lp D M H' L ∧ H' = { H with capital := H.capital - fd } := by
  unfold freeStep at h
  subst hfc
  by_cases hq : fd > 0
  all_goals simp only [hq, ↓reduceIte] at h
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h
    rw [c.rh] at r
    exact ⟨_, c.wH f (by decide) (by decide) r w, rfl⟩
  · fin
    exact ⟨_, c, by simp [u64_eq_zero_of_not_pos hq]⟩
theorem lockStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (legLock ld : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hll : legLock = L.lockedMm) (h : lockStep p lp legLock ld s = .ok () s1) :
    ∃ H' L', Ctx s0 s1 d m p lp D M H' L' ∧ H' = { H with totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ (ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) := by
  unfold lockStep at h
  subst hll
  by_cases hq : ld > 0
  all_goals simp only [hq, ↓reduceIte] at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, _, c, rfl, rfl, fun _ => by omega⟩
  · exact ⟨_, _, c, by simp [u64_eq_zero_of_not_pos hq], by simp [u64_eq_zero_of_not_pos hq], (absurd · hq)⟩
theorem capStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m capDeb s = .ok () s1) :
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧ capDeb.toNat ≤ D.totalCapital.toNat ∧
      D' = { D with totalCapital := D.totalCapital - capDeb,
                    totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = creditedMkt% M capDeb ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') := by
  unfold capStep at h
  by_cases hq : capDeb > 0
  all_goals simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, -⟩ := creditMarketFromLoser_core f capDeb _ _ c.rd c.rm c.rh c.rl h
    refine ⟨_, _, c.trans c2, by assumption, rfl, rfl, ?_, rfl,
      fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩
    unfold bucketSum
    u64_arith
  · fin
    obtain rfl := u64_eq_zero_of_not_pos hq
    exact ⟨_, _, c, by simp, by simp [minU_zero_left], by simp [minU_zero_left], by simp, by simp,
      fun hs => by simpa [minU_zero_left] using hs⟩
theorem writeOff_unified {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64)
    (allowBankrupt : Bool) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s1) :
    ret = sf ∧ (sf ≠ 0 → allowBankrupt = true) ∧ WriteOffOut% s0 s1 := by
  obtain ⟨hr, ⟨hz, c2⟩ | ⟨hne, hab, D', M', c2, hD, hM, hb, hv, hs⟩⟩ :=
    writeOffShortfall_spec f sf ret allowBankrupt s s1 c.rd c.rm c.rh c.rl h
  · subst hz
    exact ⟨hr, fun h => absurd rfl h, _, _, c.trans c2,
      by simp [minU_zero_left], by simp [minU_zero_left], by simp, rfl, id⟩
  · exact ⟨hr, fun _ => hab, _, _, c.trans c2, hD, hM, hb, hv, hs⟩
section Firewall
variable {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s')
include f hD hM hH hL h
set_option hygiene false in
local notation "FirewallAccounting" =>
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    ret.1 = posPnl - pb ∧ ret.2 = ((loss - pb) - fd) - ld ∧ (ret.2 ≠ 0 → allowBankrupt = true) ∧
    pb.toNat ≤ M.totalPosPnl.toNat ∧ ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧
      H' = { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ D'.totalCapital = D.totalCapital - (fd + ld) ∧
      D'.vaultBalance = D.vaultBalance ∧ D'.totalRewards = D.totalRewards ∧ M'.totalPosPnl = M.totalPosPnl - pb ∧
      bucketSum D' = bucketSum D ∧ (Cons5 D → Cons5 D') ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0)

private theorem firewall_outcome : FirewallAccounting ∧ MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) := by
  let pb := minU loss posPnl
  let fd := minU (loss - pb) H.capital
  let ld := minU ((loss - pb) - fd) L.lockedMm
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < posPnl then loss else posPnl) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, hL3, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨hret, hab, D2, M2, c, hD2, hM2, hb2, hv2, hs2⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd
  obtain ⟨D3, M3, c, _, hD3, hM3, hb3, hv3, hs3⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hr0 hret hD2 hM2 hD3 hM3 hM1 hH2 hH3 hL3
  refine ⟨?_, c.rd ▸ c.rm ▸ ⟨fun hI => credit_mkt_inv_spec (credit_mkt_inv_spec hI), rfl, fun _ => rfl,
    loss - pb - fd - ld, id, rfl, rfl⟩⟩
  refine ⟨rfl, rfl, hab, hpbLe, _, _, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl, hb3.trans hb2,
    fun h5 => (hb3.trans hb2).trans (h5.trans (congrArg UInt64.toNat (hv3.trans hv2)).symm),
    fun hs => hs3 (hs2 ?_), fun hne => ?_⟩
  · unfold MktPnlSolvent at hs ⊢
    dsimp only
    rw [toNat_sub_eq hpbLe]
    omega
  · have h1 : fd.toNat = min (loss - pb).toNat H.capital.toNat := minU_toNat _ _
    have h2 : ld.toNat = min (loss - pb - fd).toNat L.lockedMm.toNat := minU_toNat _ _
    exact ⟨by u64_arith, by u64_arith⟩

theorem settleFirewallLoss_spec : FirewallAccounting :=
  (firewall_outcome f posPnl loss allowBankrupt s s' ret hD hM hH hL h).1
end Firewall
/-! ### 12. `settleAndRefreshLeg` -/
theorem storeU8_sp {q o : UInt64} {v : UInt8} {s s' : SvmState} (h : storeU8 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU8_stackSp h
theorem storeU64_sp {q o v : UInt64} {s s' : SvmState} (h : storeU64 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU64_stackSp h
theorem StackStep.of_sp {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k) (e : s2.stackSp = s1.stackSp) :
    StackStep s s2 k := PeelFrameAuto.StackStep.trans_sp_eq h e
theorem satAddGain_toNat (a pp tp : UInt64) :
    (satAddGain a pp tp).toNat + tp.toNat ≤ 2 ^ 64 - 1 ∧ (satAddGain a pp tp).toNat ≤ a.toNat := by
  unfold satAddGain
  dsimp only
  split
  all_goals
    split
    all_goals u64_arith
theorem creditSatGain_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rawGain r : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditSatGain m posPnl rawGain s = .ok r s') :
    let gain := satAddGain rawGain posPnl M.totalPosPnl
    r = posPnl + gain ∧ s'.stackSp = s.stackSp ∧ gain.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    Ctx s s' d m p lp D { M with totalPosPnl := M.totalPosPnl + gain } H L := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditSatGain at h
  getM Market.get_totalPosPnl_ok_iff
  setM Market.read_after_set_totalPosPnl
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, storeU64_sp hk, (satAddGain_toNat rawGain posPnl M.totalPosPnl).1, c⟩
theorem fronted_mkt_inv_s {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv (frontedMkt% M pos rPool) := by
  rw [hRP] at hg ⊢
  have := minU_toNat pos M.realizedPool
  have := hI.2.2.2.1
  refine ⟨hI.1, hI.2.1, hI.2.2.1, ?_, ?_, hI.2.2.2.2.2⟩
  · u64_arith
  · intro hb
    have := hAv hb
    have := hI.2.2.2.2.1 hb
    u64_arith
theorem winner_norm_rel {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret)
    (hm : ret = 0 → M.maxFrontBps = 0 → M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨ pos = 0) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) ∧
      MktRel D D2 M M2 ∧ (H2.magic, H2.dex) = (H.magic, H.dex) := by
  rcases wo with ⟨-, c⟩ | ⟨hr0, hp, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id, MktRel.refl, rfl⟩
  · rcases hf with ⟨hle, hD, hM, hH⟩ | ⟨hD, hM, hH⟩
    all_goals subst hD hM hH
    · refine ⟨_, _, _, c, rfl, hb, hV, hsol,
        ⟨fun hI => ⟨hI.1, hI.2.1, hI.2.2.1, ?_, hI.2.2.2.2⟩, rfl, fun _ => rfl,
          0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, rfl⟩
      have := hI.2.2.2.1
      have := Nat.le_trans hp hle
      u64_arith
    · refine ⟨_, _, _, c, rfl, hb, hV, hsol, ⟨fun hI => ?_, rfl, fun _ => rfl,
        0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, rfl⟩
      by_cases hmb : M.maxFrontBps = 0
      · rcases hm hr0 hmb with hle | rfl
        · exact fronted_mkt_inv_s hI rfl (fun _ => rfl) ⟨by simpa using Nat.le_trans hp hle, Nat.le_refl _⟩
        · simpa [minU_zero_left] using hI
      · exact fronted_mkt_inv_s (totPnl := pos) (availIns := pos) hI rfl (fun h => absurd h hmb)
          ⟨by omega, Nat.le_refl _⟩
theorem winner_norm {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) := by
  rcases wo with ⟨-, c⟩ | ⟨-, -, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id⟩
  · refine ⟨D2, M2, H2, c, ?_, hb, hV, hsol⟩
    rcases hf with ⟨-, -, -, hH⟩ | ⟨-, -, hH⟩
    all_goals rw [hH]
/-- The selected leg's lock and the header's aggregate lock change by the same amount. -/
structure LockMove (H H' : PortfolioHeader) (L L' : Leg) : Prop where
  identity : (H'.magic, H'.dex, L'.active) = (H.magic, H.dex, L.active)
  balance : L.lockedMm.toNat ≤ H.totalLockedMm.toNat →
    H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat

theorem LockMove.trans {H I J : PortfolioHeader} {L N O : Leg}
    (a : LockMove H I L N) (b : LockMove I J N O) : LockMove H J L O := by
  refine ⟨b.identity.trans a.identity, fun le => ?_⟩
  have := a.balance le
  have := b.balance (by omega)
  omega

theorem LockMove.sum {d m p i : Ptr} {s t : SvmState} {D M H L} (pf : PFrame d m p) (hi : i.toNat < 8)
    (ctx : Ctx s t d m p (legPtrAt p i) D M H L) {pre : PortfolioHeader}
    (move : LockMove pre H (Leg.read s (legPtrAt p i)) L) (eq : pre.totalLockedMm.toNat = sumLockedMm s p) :
    H.totalLockedMm.toNat = sumLockedMm t p := by
  have le := legSum_ge Leg.lockedMm s p hi
  have := move.balance (eq ▸ le)
  have update := legSum_upd Leg.lockedMm pf hi ctx
  rw [ctx.rl] at update
  unfold sumLockedMm at *
  omega

def FinOut (d m p lp : Ptr) (s1 s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r0 r : UInt64) : Prop :=
  r = r0 ∧ ∃ D' M' H' L', Ctx s1 s' d m p lp D' M' H' L' ∧ bucketSum D' = bucketSum D ∧
    D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s1 lp) L' ∧ MktRel D D' M M'
def tailK (d m p slotIdx curSlot pp r0 : UInt64) : SolanaM UInt64 := do
  let x ← realizeWinnerPnl d m p pp
  Leg.set_posPnl (legPtrAt p slotIdx) x
  syncLegMargins m p slotIdx curSlot
  pure r0
private theorem kc_tail {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {curSlot pp r0 r : UInt64} {s1 s2 s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L L2 : Leg}
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (c : Ctx s1 s2 d m p (legPtrAt p slotIdx) D M H L2)
    (hActive : L2.active = L.active) (hlk0 : L2.lockedMm = L.lockedMm) (hSp : StackRoom s2 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : tailK d m p slotIdx curSlot pp r0 s2 = .ok r s') : FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v s3 hk
  obtain ⟨D2, M2, H2, c2, hlk, hb, hV, hsol, hm, keys⟩ :=
    winner_norm_rel (realizeWinnerPnl_spec f pp v _ s3 c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk)
      fun hr hm0 => c.rm ▸ realizeWinnerPnl_mf0 hk hr (c.rm ▸ hm0)
  have c := c.trans c2
  have hst := hRW _ _ _ _ (hSp.mono (by omega)) hk
  setL Leg.read_after_set_posPnl
  have hroom := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hst (storeU64_sp hk))
  bdn v4 s4 hk4
  obtain ⟨_, _, _, _, c', lock, _⟩ := syncLegMargins_spec pf hi curSlot _ s4 c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  unfold FinOut
  rw [hL]
  refine ⟨hr, _, _, _, _, c.trans c', hb, hV, hsol, ⟨?_, fun _ => ?_⟩, hm⟩
  · simp only [Prod.mk.injEq] at keys ⊢
    exact ⟨keys.1, keys.2, hActive⟩
  · simpa only [hlk, hlk0] using lock.2
def finK (d m p slotIdx curSlot kSide pp r0 : UInt64) : SolanaM UInt64 := do
  Leg.set_entryK (legPtrAt p slotIdx) kSide
  tailK d m p slotIdx curSlot pp r0
theorem finK_spec {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot kSide pp r0 r : UInt64) (s1 s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s1 d = D) (hM : Market.read s1 m = M) (hH : PortfolioHeader.read s1 p = H)
    (hL : Leg.read s1 (legPtrAt p slotIdx) = L) (hSp : StackRoom s1 (40 + 8))
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : finK d m p slotIdx curSlot kSide pp r0 s1 = .ok r s') :
    FinOut d m p (legPtrAt p slotIdx) s1 s' D M H r0 r := by
  have f := pf.leg hi
  have c : Ctx s1 s1 d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold finK at h
  setL Leg.read_after_set_entryK
  exact kc_tail pf hi hL c rfl rfl (StackRoom.of_sp_eq hSp (storeU64_sp hk)) hRW h
def PreOut (d m p lp : Ptr) (s s1 : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
    (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg) (g : Nat) : Prop :=
  Ctx s s1 d m p lp D1 M1 H1 L1 ∧ bucketSum D1 = bucketSum D ∧ D1.vaultBalance = D.vaultBalance ∧
  (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤ M1.realizedPool.toNat + g) ∧
  LockMove H H1 L L1
def MainConcl (d m p lp : Ptr) (s s' : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (r : UInt64) : Prop :=
  ∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
    (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
    Ctx s s' d m p lp D' M' H' L' ∧ Ctx s s1 d m p lp D1 M1 H1 L1 ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧
    (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
      M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
    (MktPnlSolvent M1 → MktPnlSolvent M') ∧
    LockMove H H' (Leg.read s lp) L' ∧ MktRel D D' M M' (r = 0)
theorem compose {d m p : Ptr} {slotIdx : UInt64}
    {s s1 s' : SvmState} {D D1 : Dex} {M M1 : Market} {H H1 : PortfolioHeader} {L L1 : Leg} {g : Nat} {r0 r : UInt64}
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hg : g ≤ M1.totalPosPnl.toNat - M.totalPosPnl.toNat)
    (pre : PreOut d m p (legPtrAt p slotIdx) s s1 D M H L D1 M1 H1 L1 g)
    (fin : FinOut d m p (legPtrAt p slotIdx) s1 s' D1 M1 H1 r0 r)
    (hm1 : MktRel D D1 M M1 (r0 = 0) := by exact MktRel.refl) :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H r := by
  obtain ⟨c1, hb1, hV1, hsol1, hlk1⟩ := pre
  obtain ⟨rfl, D', M', H', L', c2, hb2, hV2, hsol2, hlk2, hm2⟩ := fin
  refine ⟨D', M', H', L', s1, D1, M1, H1, L1, c1.trans c2, c1, hb2.trans hb1, hV2.trans hV1,
    fun hs => Nat.le_trans (hsol1 hs) (Nat.add_le_add_left hg _), hsol2, ?_, hm1.trans hm2⟩
  rw [c1.rl] at hlk2
  exact hL ▸ hlk1.trans hlk2
theorem ld_le (a b : UInt64) : (minU a b).toNat ≤ b.toNat := by simp [minU_toNat, Nat.min_le_right]
theorem lockRel_loss (ld lk tot : UInt64) (hld : ld.toNat ≤ lk.toNat) (h : lk.toNat ≤ tot.toNat) :
    (tot - ld).toNat + lk.toNat = tot.toNat + (lk - ld).toNat := by u64_arith
theorem settleFirewallLoss_mktRel {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) :=
  (firewall_outcome f posPnl loss ab s s' ret hD hM hH hL h).2
private theorem mktRel_totPnl {stable : Prop} {D : Dex} {M : Market} {x : UInt64} :
    MktRel D D M { M with totalPosPnl := M.totalPosPnl + x } stable :=
  ⟨fun hI => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩, rfl, fun _ => rfl,
    0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩
section Refresh
variable {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) (s s' : SvmState) (rr : UInt64) {D : Dex} {M : Market} {H : PortfolioHeader}
    {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s (40 + 8 + 8))
    (hSF : ∀ pp ls sa sb x,
      settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb → sb.stackSp = sa.stackSp)
    (hRW : ∀ pp' sa sb x, StackRoom sa 8 → realizeWinnerPnl d m p pp' sa = .ok x sb → StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s')
include pf hi hD hM hH hL hSp hSF hRW h

theorem settleAndRefreshLeg_core :
    MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have zg (hF : FinOut d m p (legPtrAt p slotIdx) s s' D M H 0 rr) :
      MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) :=
    ⟨compose hL (Nat.zero_le _) ⟨c, rfl, rfl, fun hs => hs, rfl, fun _ => rfl⟩ hF, fun hne => absurd hF.1 hne⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  all_goals simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    by_cases hg : kS > L.entryK
    all_goals simp only [hg, ↓reduceIte] at h
    · bdn rg sA hk1
      obtain ⟨-, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨-, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hF := finK_spec pf hi curSlot kS pn 0 rr _ s' c.rd c.rm c.rh c.rl
        (MathSpecs.StackStep.room_after hSp (StackStep.of_sp hstep.1 hspB)) hRW h
      have htp : M.totalPosPnl.toNat + (satAddGain rg L.posPnl M.totalPosPnl).toNat < 2 ^ 64 := by omega
      refine ⟨compose hL (g := (satAddGain rg L.posPnl M.totalPosPnl).toNat) ?_
        ⟨c, rfl, rfl, fun hs => ?_, rfl, fun _ => rfl⟩ hF mktRel_totPnl, fun hne => absurd hF.1 hne⟩
      all_goals
        try unfold MktPnlSolvent at hs
        simp only [toNat_add_eq htp]
        omega
    · by_cases hl : L.entryK > kS
      all_goals simp only [hl, ↓reduceIte] at h
      · bdn loss sA hk1
        obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        obtain ⟨-, -, hab, -, D1, M1, H1, L1, cB, hH1, hL1, -, hV, -, -, hb5, -, hsol, -⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have hm1 := cB.rd ▸ cB.rm ▸ settleFirewallLoss_mktRel f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hst : StackStep s sB 8 := StackStep.of_sp hstep.1 (hSF _ _ _ _ _ hk2)
        have mkFin {sC : SvmState} {Mx : Market} (cC : Ctx s sC d m p (legPtrAt p slotIdx) D1 Mx H1 L1)
            (hmC : MktRel D D1 M Mx (x.snd = 0)) (hstC : StackStep s sC 8) (hsolC : MktPnlSolvent M → MktPnlSolvent Mx)
            (h' : finK d m p slotIdx curSlot kS x.fst x.snd sC = .ok rr s') :
            MainConcl d m p (legPtrAt p slotIdx) s s' D M H rr ∧ (rr ≠ 0 → ab = true) := by
          have hF := finK_spec pf hi curSlot kS x.fst x.snd rr _ s' cC.rd cC.rm cC.rh cC.rl
            (MathSpecs.StackStep.room_after hSp hstC) hRW h'
          refine ⟨compose hL (Nat.zero_le _) ⟨cC, hb5, hV, hsolC, ⟨by rw [hH1, hL1], fun hle => ?_⟩⟩ hF hmC,
            fun hne => hab (hF.1 ▸ hne)⟩
          subst hH1 hL1
          exact lockRel_loss _ _ _ (ld_le _ _) hle
        have rel : MktRel D D1 M M1 (x.snd = 0) := hm1
        by_cases hs : x.snd > 0
        all_goals simp only [hs, ↓reduceIte] at h
        · ctx_peel h
          split at h
          · setM Market.read_after_set_status
            refine mkFin c ⟨fun hI => ?_, rel.keys, fun hz => absurd hz (UInt64.pos_iff_ne_zero.mp hs), rel.badDebt⟩
              (StackStep.of_sp hst (storeU8_sp hk)) hsol h
            have v := rel.inv hI
            exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
              fun hw => absurd (show STATUS_WINDDOWN = STATUS_RESOLVED from hw) (by decide)⟩
          exact mkFin c rel hst hsol h
        exact mkFin c rel hst hsol h
      · exact zg (finK_spec pf hi curSlot kS _ 0 rr s s' hD hM hH hL (hSp.mono (by omega)) hRW h)
  · exact zg (kc_tail pf hi hL c rfl rfl (hSp.mono (by omega)) hRW h)
theorem settleAndRefreshLeg_spec :
    (∃ (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg)
      (s1 : SvmState) (D1 : Dex) (M1 : Market) (H1 : PortfolioHeader) (L1 : Leg),
      Ctx s s' d m p (legPtrAt p slotIdx) D' M' H' L' ∧ Ctx s s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1 ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (Cons5 D → Cons5 D') ∧
      (MktPnlSolvent M → M1.totalPosPnl.toNat + M1.insFronted.toNat ≤
        M1.realizedPool.toNat + (M1.totalPosPnl.toNat - M.totalPosPnl.toNat)) ∧
      (MktPnlSolvent M1 → MktPnlSolvent M') ∧
      (H.totalLockedMm.toNat = sumLockedMm s p → H'.totalLockedMm.toNat = sumLockedMm s' p)) ∧
    (rr ≠ 0 → ab = true) ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) := by
  obtain ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV, hs1, hs2, hlk, _⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  exact ⟨⟨D', M', H', L', s1, D1, M1, H1, L1, c, c1, hb, hV,
    fun h5 => hb.trans (h5.trans (congrArg UInt64.toNat hV).symm), hs1, hs2, hlk.sum pf hi c⟩, hab,
    fun j hj hne => Ctx.other_leg pf hi hj hne.symm c⟩
end Refresh
end Percolator.Core.Kernels.Specs
namespace Percolator.Verify.KernelSpecs
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
def AccMemUnchanged (s s' : SvmState) : Prop := memEqOutside s'.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)
theorem AccMemUnchanged.refl (s : SvmState) : AccMemUnchanged s s := memEqOutside_refl s.mem _
theorem stackStep_mono {s1 s2 : SvmState} {k1 k2 : Nat} (h : MathSpecs.StackStep s1 s2 k1) (hle : k1 ≤ k2) :
    MathSpecs.StackStep s1 s2 k2 := ⟨Nat.le_trans (by omega) h.1, h.2⟩
theorem bind_loadU32_ok {α : Type} {p off : UInt64} {f : UInt32 → SolanaM α} {r : α} {s s' : SvmState}
    (h : (loadU32 p off >>= f) s = .ok r s') : f (s.readU32 (p + off)) s = .ok r s' := SvmPeel.bind_loadU32_ok h
theorem do_if_jp_ok {α : Type} {c : Prop} [Decidable c] {m : SolanaM Unit} {jp : Unit → SolanaM α} {r : α}
    {s s' : SvmState} (h : (if c then (m >>= jp) else jp ()) s = .ok r s') :
    ∃ s1, (if c then m else pure ()) s = .ok () s1 ∧ jp () s1 = .ok r s' := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, bind_ok_iff, pure_ok_iff] at h ⊢
  · rcases h with ⟨⟨⟩, s1, h1, h2⟩
    exact ⟨s1, h1, h2⟩
  · exact ⟨s, ⟨trivial, rfl⟩, h⟩
theorem do_if_val_jp_ok {α β : Type} {c : Prop} [Decidable c] {m1 m2 : SolanaM α} {jp : α → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c then (m1 >>= jp) else (m2 >>= jp)) s = .ok r s') :
    ∃ a s1, (if c then m1 else m2) s = .ok a s1 ∧ jp a s1 = .ok r s' := by
  by_cases hc : c
  all_goals simp only [hc, ↓reduceIte, bind_ok_iff] at h ⊢
  all_goals exact h
end Percolator.Verify.KernelSpecs
