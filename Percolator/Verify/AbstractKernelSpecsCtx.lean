/-
  Percolator.Verify.AbstractKernelSpecsCtx
  Joint typed-record context (`Dex`, `Market`, `PortfolioHeader`, `Leg`), step macros, leg-slot frames.
-/
import LeanSVM.Verify.SymExec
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
  grind [minU]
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
  h.elim fun g ⟨hg, hx⟩ => hv.inSpan_sub (hfit g hg) hx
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
/-
  Credit accounting, `mulHi64` / saturating `mulDiv` specs, margin and ADL arithmetic kernels.
-/
private theorem ite_lt_max {a b : UInt64} : (if a < b then b else a).toNat = max a.toNat b.toNat := by
  grind
private theorem ite_lt_min {a b : UInt64} : (if a < b then a else b).toNat = min a.toNat b.toNat := by
  grind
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
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      (minU capDeb M.insFronted).toNat = min capDeb.toNat M.insFronted.toNat ∧
      D'.totalInsurance.toNat + D'.totalResidual.toNat =
        D.totalInsurance.toNat + D.totalResidual.toNat + capDeb.toNat

theorem creditMarketFromLoser_core : CreditAccounting ∧
      M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
      M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 ∧
      D.totalInsurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 ∧
      D.totalResidual.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have := M.insurance.toNat_lt
  have := M.realizedPool.toNat_lt
  have := D.totalInsurance.toNat_lt
  have := D.totalResidual.toNat_lt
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
    refine ⟨⟨_, _, c, rfl, rfl, hmin, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals
      try dsimp only
      subst_vars
      omega
theorem creditMarketFromLoser_spec : CreditAccounting :=
  (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).1
end Credit

/-- Core DEX internal/kernel bucket-step classification (no catch-all). -/
inductive DexOp where
  | fee | pnl | loser | badDebt | liqFee | sweep
  deriving DecidableEq

/-- Bucket-conserving DEX transitions emitted by Core trade/settlement/sweep/liqFee kernels
    (existential amounts at the Dex-only level: exact fronted-PnL split lives in `realizeFrontedPnl_spec`,
    while liquidation fee-cap coverage relative to existential `maxFee` lives in `AbstractTradeAndLiqSpecs`). -/
inductive DexStep : DexOp → Dex → Dex → Prop
  | chargeFee {D : Dex} (f : UInt64) : 0 < f.toNat → f ≤ D.totalCapital →
      D.totalRewards.toNat + f.toNat < 2 ^ 64 →
      DexStep .fee D { D with totalCapital := D.totalCapital - f, totalRewards := D.totalRewards + f }
  | realizePnl {D : Dex} (fromR fromIns : UInt64) : 0 < fromR.toNat + fromIns.toNat →
      fromR ≤ D.totalResidual → fromIns ≤ D.totalInsurance →
      D.totalCapital.toNat + fromR.toNat + fromIns.toNat < 2 ^ 64 →
      DexStep .pnl D
        { D with totalResidual := D.totalResidual - fromR, totalInsurance := D.totalInsurance - fromIns,
                 totalCapital := D.totalCapital + (fromR + fromIns) }
  | settleLoser {D : Dex} (rep toR : UInt64) : 0 < rep.toNat + toR.toNat →
      rep.toNat + toR.toNat ≤ D.totalCapital.toNat →
      D.totalInsurance.toNat + rep.toNat < 2 ^ 64 → D.totalResidual.toNat + toR.toNat < 2 ^ 64 →
      DexStep .loser D
        { D with totalCapital := D.totalCapital - (rep + toR),
                 totalInsurance := D.totalInsurance + rep, totalResidual := D.totalResidual + toR }
  | badDebtCover {D : Dex} (rep toR : UInt64) : 0 < rep.toNat + toR.toNat →
      rep.toNat + toR.toNat ≤ D.totalBuffer.toNat →
      D.totalInsurance.toNat + rep.toNat < 2 ^ 64 → D.totalResidual.toNat + toR.toNat < 2 ^ 64 →
      DexStep .badDebt D
        { D with totalBuffer := D.totalBuffer - (rep + toR),
                 totalInsurance := D.totalInsurance + rep, totalResidual := D.totalResidual + toR }
  | liqFee {D : Dex} (f : UInt64) : 0 < f.toNat → f ≤ D.totalCapital → f ≤ D.vaultBalance →
      DexStep .liqFee D { D with vaultBalance := D.vaultBalance - f, totalCapital := D.totalCapital - f }
  | sweepDustToIns {D : Dex} (a : UInt64) : 0 < a.toNat → a ≤ D.totalResidual →
      D.totalInsurance.toNat + a.toNat < 2 ^ 64 →
      DexStep .sweep D { D with totalResidual := D.totalResidual - a, totalInsurance := D.totalInsurance + a }
  | sweepDustToFee {D : Dex} (a : UInt64) : 0 < a.toNat → a ≤ D.totalResidual →
      D.totalRewards.toNat + a.toNat < 2 ^ 64 →
      DexStep .sweep D { D with totalResidual := D.totalResidual - a, totalRewards := D.totalRewards + a }
  | sweepOrphanIns {D : Dex} (a : UInt64) : 0 < a.toNat → a ≤ D.totalInsurance →
      D.totalRewards.toNat + a.toNat < 2 ^ 64 →
      DexStep .sweep D { D with totalInsurance := D.totalInsurance - a, totalRewards := D.totalRewards + a }
  | sweepOrphanBufToFee {D : Dex} (a : UInt64) : 0 < a.toNat → a ≤ D.totalBuffer →
      D.totalRewards.toNat + a.toNat < 2 ^ 64 →
      DexStep .sweep D { D with totalBuffer := D.totalBuffer - a, totalRewards := D.totalRewards + a }
  | sweepOrphanBufToIns {D : Dex} (a : UInt64) : 0 < a.toNat → a ≤ D.totalBuffer →
      D.totalInsurance.toNat + a.toNat < 2 ^ 64 →
      DexStep .sweep D { D with totalBuffer := D.totalBuffer - a, totalInsurance := D.totalInsurance + a }

abbrev DexTrace (ok : DexOp → Prop) (D D' : Dex) : Prop :=
  LeanSVM.Verify.Star (fun a b => ∃ k, ok k ∧ DexStep k a b) D D'

theorem DexTrace.mono {P Q : DexOp → Prop} (h : ∀ k, P k → Q k) {D D' : Dex}
    (t : DexTrace P D D') : DexTrace Q D D' :=
  match t with | .refl _ => .refl _ | .snoc h' s => .snoc (mono h h') ⟨s.choose, h _ s.choose_spec.1, s.choose_spec.2⟩

def DexBucketsEq (D D' : Dex) : Prop :=
  (D'.vaultBalance, D'.totalCapital, D'.totalInsurance, D'.totalBuffer, D'.totalResidual, D'.totalRewards) =
    (D.vaultBalance, D.totalCapital, D.totalInsurance, D.totalBuffer, D.totalResidual, D.totalRewards)

def DexBucketsRel (ok : DexOp → Prop) (D D' : Dex) : Prop := ∃ Dm, DexBucketsEq D Dm ∧ DexTrace ok Dm D'

theorem DexBucketsRel.refl {ok : DexOp → Prop} {D : Dex} : DexBucketsRel ok D D := ⟨D, rfl, .refl D⟩
theorem DexBucketsRel.ofEq {ok : DexOp → Prop} {D D' : Dex} (h : DexBucketsEq D D') : DexBucketsRel ok D D' :=
  ⟨D', h, .refl D'⟩
theorem DexBucketsRel.ofTrace {ok : DexOp → Prop} {D D' : Dex} (h : DexTrace ok D D') : DexBucketsRel ok D D' :=
  ⟨D, rfl, h⟩

/-- Residual dust routing stage of `sweepResolvedDust`. -/
def stageResidual (hasIns hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if M.realizedPool > 0 then
    if hasIns then
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalInsurance := D.totalInsurance + M.realizedPool },
       { M with realizedPool := 0, insurance := M.insurance + M.realizedPool })
    else if hasRew then
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalRewards := D.totalRewards + M.realizedPool },
       { M with realizedPool := 0, rewardAccrued := M.rewardAccrued + M.realizedPool })
    else
      ({ D with totalResidual := D.totalResidual - M.realizedPool,
                totalInsurance := D.totalInsurance + M.realizedPool },
       { M with realizedPool := 0, insurance := M.insurance + M.realizedPool })
  else (D, M)

/-- Orphan-insurance routing stage of `sweepResolvedDust` (`status = STATUS_RESOLVED`). -/
def stageOrphanIns (hasIns hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if !hasIns && hasRew then
    if M.insurance > 0 then
      ({ D with totalInsurance := D.totalInsurance - M.insurance, totalRewards := D.totalRewards + M.insurance },
       { M with insFronted := 0, insurance := 0, rewardAccrued := M.rewardAccrued + M.insurance })
    else (D, { M with insFronted := 0 })
  else (D, { M with insFronted := 0 })

/-- Orphan-buffer routing stage of `sweepResolvedDust`. -/
def stageOrphanBuf (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  if !hasBuf && M.buffer > 0 then
    if hasRew then
      ({ D with totalBuffer := D.totalBuffer - M.buffer, totalRewards := D.totalRewards + M.buffer },
       { M with buffer := 0, rewardAccrued := M.rewardAccrued + M.buffer })
    else if hasIns then
      ({ D with totalBuffer := D.totalBuffer - M.buffer, totalInsurance := D.totalInsurance + M.buffer },
       { M with buffer := 0, insurance := M.insurance + M.buffer })
    else (D, M)
  else (D, M)

/-- Exact three-stage specification of `sweepResolvedDust` when `totalPosPnl = 0` and `status = STATUS_RESOLVED`. -/
def dustSweepSpec (hasIns hasBuf hasRew : Bool) (D : Dex) (M : Market) : Dex × Market :=
  let r1 := stageResidual hasIns hasRew D M
  let r2 := stageOrphanIns hasIns hasRew r1.1 r1.2
  stageOrphanBuf hasIns hasBuf hasRew r2.1 r2.2

/-- Status stays identical or flips from `STATUS_ACTIVE` to `STATUS_WINDDOWN`. -/
def BufStatusMonoM (M M' : Market) : Prop :=
  M'.status = M.status ∨ (M.status = STATUS_ACTIVE ∧ M'.status = STATUS_WINDDOWN)

theorem BufStatusMonoM.trans {M M1 M2 : Market} (a : BufStatusMonoM M M1) (b : BufStatusMonoM M1 M2) :
    BufStatusMonoM M M2 := by
  rcases a with e1 | ⟨hA, hW⟩
  · rcases b with e2 | ⟨hA2, hW2⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨e1 ▸ hA2, hW2⟩
  · rcases b with e2 | ⟨hA2, _⟩
    · exact .inr ⟨hA, e2.trans hW⟩
    · exact absurd (hW.symm.trans hA2) (by decide)

/-- Pre-sweep market record reconstructed from pre/post accounts for `resolveMarket` and `claimResolved`. -/
def bufPreSweepM (M M' : Market) : Market :=
  if M.status = STATUS_WINDDOWN then
    { M with
      status := STATUS_RESOLVED
      insFronted := 0
      resolvedNum := min M.realizedPool M.totalPosPnl
      resolvedDen := M.totalPosPnl }
  else
    let claimed := M.totalPosPnl.toNat - M'.totalPosPnl.toNat
    let pay := if M.resolvedDen = 0 then 0 else
      UInt64.ofNat (claimed * M.resolvedNum.toNat / M.resolvedDen.toNat)
    { M with
      totalPosPnl := UInt64.ofNat (M.totalPosPnl.toNat - claimed)
      realizedPool := M.realizedPool - pay }

/-- Exact deterministic resolved-dust routing on market records (`dustSweepSpec`). -/
def BufResolvedRoutingM (M M' : Market) : Prop :=
  let before := bufPreSweepM M M'
  let after := if before.totalPosPnl = 0 then
    (dustSweepSpec
      (decide (before.insuranceAuth ≠ Pubkey.zero))
      (decide (before.bufferAuth ≠ Pubkey.zero))
      (decide (before.rewardRecipient ≠ Pubkey.zero)) (Dex.readBytes ByteArray.empty) before).2
    else before
  M'.totalPosPnl.toNat ≤ M.totalPosPnl.toNat ∧ M' = after

/-- Resolution and subsequent claim-resolved sweep law on market records. -/
def BufResolvedSweepM (M M' : Market) : Prop :=
  (M.status = STATUS_WINDDOWN ∨ M.status = STATUS_RESOLVED) ∧
  M'.status = STATUS_RESOLVED ∧
  (M.status ≠ STATUS_RESOLVED ∨ M.insFronted.toNat = 0 → M'.insFronted.toNat = 0) ∧
  M'.buffer.toNat ≤ M.buffer.toNat ∧ BufResolvedRoutingM M M'

/-- Market buffer relation across non-vault Core ops. -/
structure BufRel (M M' : Market) : Prop where
  st : M.status = STATUS_RESOLVED → M'.status = STATUS_RESOLVED
  mono : BufStatusMonoM M M' ∨ (M.status = STATUS_WINDDOWN ∧ M'.status = STATUS_RESOLVED)
  auth : M'.bufferAuth = M.bufferAuth
  live : M'.status ≠ STATUS_RESOLVED →
    M'.buffer.toNat ≤ M.buffer.toNat ∧ M'.cumBadDebtPaid = M.cumBadDebtPaid + (M.buffer - M'.buffer)
  res : M'.status = STATUS_RESOLVED →
    (M'.status = M.status ∧ M'.buffer = M.buffer ∧ M'.insFronted.toNat ≤ M.insFronted.toNat ∧
      M'.cumBadDebtPaid = M.cumBadDebtPaid) ∨
    BufResolvedSweepM M M'

theorem BufRel.ofEq {M M' : Market}
    (h : (M'.status, M'.bufferAuth, M'.buffer, M'.cumBadDebtPaid, M'.insFronted) =
      (M.status, M.bufferAuth, M.buffer, M.cumBadDebtPaid, M.insFronted)) : BufRel M M' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using h
  exact ⟨fun r => e1.trans r, .inl (.inl e1), e2,
    fun _ => ⟨Nat.le_of_eq (congrArg UInt64.toNat e3), by rw [e3, e4, UInt64.sub_self, UInt64.add_zero]⟩,
    fun _ => .inl ⟨e1, e3, Nat.le_of_eq (congrArg UInt64.toNat e5), e4⟩⟩

theorem BufRel.refl {M : Market} : BufRel M M := .ofEq rfl

theorem BufRel.transLive {M M1 M2 : Market} (a : BufRel M M1) (b : BufRel M1 M2)
    (hNs : M2.status ≠ STATUS_RESOLVED) : BufRel M M2 := by
  have h1 : M1.status ≠ STATUS_RESOLVED := mt b.st hNs
  refine ⟨fun h => absurd hNs (not_not_intro (b.st (a.st h))), ?_, b.auth.trans a.auth, fun _ => ?_,
    fun h => absurd h hNs⟩
  · rcases a.mono with ma | ⟨_, hR1⟩
    · rcases b.mono with mb | ⟨_, hR2⟩
      · exact .inl (ma.trans mb)
      · exact absurd hR2 hNs
    · exact absurd hR1 h1
  · obtain ⟨hL1, hE1⟩ := a.live h1
    obtain ⟨hL2, hE2⟩ := b.live hNs
    have hB : (M.buffer - M1.buffer).toNat + (M1.buffer - M2.buffer).toNat < 2 ^ 64 := by
      rw [toNat_sub_eq hL1, toNat_sub_eq hL2]
      exact Nat.lt_of_le_of_lt (by omega) M.buffer.toNat_lt
    have hSub : (M.buffer - M1.buffer) + (M1.buffer - M2.buffer) = M.buffer - M2.buffer := UInt64.toNat_inj.mp (by
      rw [toNat_add_eq hB, toNat_sub_eq hL1, toNat_sub_eq hL2, toNat_sub_eq (Nat.le_trans hL2 hL1)]
      omega)
    exact ⟨Nat.le_trans hL2 hL1, by rw [hE2, hE1, UInt64.add_assoc, hSub]⟩
/-! ### 5. `mulHi64`, `StepOK`, saturating `mulDiv64*` -/
private theorem u32_lo (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
private theorem u32_hi (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := UInt64ArithAuto.toNat_shiftRight x 32
theorem mulHi64_spec (a b : UInt64) : (mulHi64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have hp {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x * y < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hx hy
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
  have hprod : a.toNat * b.toNat = (ah * bh) * 2 ^ 64 + (ah * bl + al * bh) * 2 ^ 32 + al * bl := by grind
  have hlt := Nat.mul_lt_mul'' hA hB
  rw [hprod] at hlt ⊢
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
  exact (Nat.le_div_iff_mul_le hd).mpr (Nat.mul_comm _ _ ▸ (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mp h1)
theorem mulHi_lt {a b d : UInt64} (h : mulHi64 a b < d) : a.toNat * b.toNat / d.toNat < 2 ^ 64 := by
  have h1 := mulHi64_spec a b ▸ UInt64.lt_iff_toNat_lt.mp h
  have hd : 0 < d.toNat := by omega
  exact (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_comm d.toNat _ ▸ (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mp h1)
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
  have h1 : a.toNat ||| b.toNat ≤ 2 ^ 32 - 1 := UInt64.toNat_or a b ▸ UInt64.le_iff_toNat_le.mp h
  have := @Nat.left_le_or a.toNat b.toNat
  have := @Nat.right_le_or a.toNat b.toNat
  exact toNat_mul_eq (show _ < 2 ^ 32 * 2 ^ 32 from Nat.mul_lt_mul'' (by omega) (by omega))
theorem mulDiv64CeilSat_spec {a b d q : UInt64} {s s' : SvmState} (hd : 0 < d.toNat) (hSp : StackRoom s 8)
    (h : mulDiv64CeilSat a b d s = .ok q s') :
    q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s s' 8 := by
  have eM : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have hdm := Nat.div_add_mod' (a.toNat * b.toNat) d.toNat
  have := Nat.mod_lt (a.toNat * b.toNat) hd
  rw [ceilNat_eq _ _ hd]
  unfold mulDiv64CeilSat at h
  svm_peel_branches h using hSp
  all_goals
    refine ⟨?_, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩
    try have := mulHi_ge hd hbranch
    try simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, ka_hab hbranch_2] at hbranch_3
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_zero, UInt64.toNat_add,
      UInt64.toNat_one, eM] at *
    grind
/-! ### 6. Margin requirements & ADL helpers -/
theorem c_pos_scale : POS_SCALE.toNat = 1000000 := rfl
theorem c_bps_den : BPS_DEN.toNat = 10000 := rfl
theorem c_adl_one : ADL_ONE.toNat = 1000000000 := rfl
def marginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000
set_option hygiene false in
local macro "margin_fin " d:ident " [" u:ident,* "] " r:term,* : tactic => `(tactic| (
  unfold $[$u:ident]* at h
  svm_peel_branches h using hSp
  all_goals
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_zero] at hbranch
    try rw [ite_lt_max, Nat.max_comm, $[$r:term],*] at hretNat
    exact ⟨by simpa only [$d:ident, marginReqNat, hbranch, ↓reduceIte, c_pos_scale, c_bps_den,
      UInt64.toNat_zero] using hretNat, hframe.stack.mono (by decide), hmem, hframe.slotEq⟩))
theorem computeMarginReq_spec {eff mark bps r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginReq eff mark bps s = .ok r s') :
    r.toNat = marginReqNat eff.toNat mark.toNat bps.toNat ∧ StepOK s s' 16 := by
  margin_fin marginReqNat [computeMarginReq]
def marginFloorNat (eff mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps)
theorem computeMarginWithFloor_spec {eff mark bps floor r : UInt64} {s s' : SvmState} (hSp : StackRoom s 16)
    (h : computeMarginWithFloor eff mark bps floor s = .ok r s') :
    r.toNat = marginFloorNat eff.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  margin_fin marginFloorNat [computeMarginWithFloor, computeMarginReq] hnat
def adlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1
def marginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (marginReqNat eff mark bps + adlDustNat eff oi raw)
theorem adlDustMargin_toNat (eff oi raw : UInt64) :
    (adlDustMargin eff oi raw).toNat = adlDustNat eff.toNat oi.toNat raw.toNat := by
  grind [adlDustMargin, adlDustNat]
theorem computeMarginWithAdlFloor_spec {eff oi raw mark bps floor r : UInt64} {s s' : SvmState}
    (hSp : StackRoom s 16) (h : computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r s') :
    r.toNat = marginAdlFloorNat eff.toNat oi.toNat raw.toNat mark.toNat bps.toNat floor.toNat ∧ StepOK s s' 16 := by
  margin_fin marginAdlFloorNat [computeMarginWithAdlFloor, computeMarginReq] hnat_1, adlDustMargin_toNat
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
  refine and_assoc.mp ⟨?_, UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ (deriveAdlU64_spec ⟨lo, hi⟩ run).2.1)⟩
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
  all_goals subst_vars
  any_goals exact ⟨by simp_all, StepOK.refl _ _⟩
  exact ⟨by grind [ite_lt_min, propClampNat], hstack, hframe.to_memStackOr hSp.2, hframe.slotEq⟩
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
  simp [postAdlRawAddU64, beq_false_of_ne hr, ho, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail]
theorem postAdlRawAddU64_err_overfull {qty oiSide rawSide : UInt64} (s : SvmState) (hr : rawSide ≠ 0)
    (ho : 0 < oiSide.toNat) (hgt : rawSide.toNat < oiSide.toNat) :
    postAdlRawAddU64 qty oiSide rawSide s = .err PErr.invalidParams s := by
  have h : oiSide > 0 ∧ oiSide ≠ rawSide ∧ ¬ oiSide < rawSide := by u64_arith
  simp [postAdlRawAddU64, beq_false_of_ne hr, h, Bind.bind, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.fail]
/-! ### 7. `legEffectiveQty` -/
/-
  Effective-quantity kernels, leg search loops, leg release and the freshness loop.
-/
theorem read_mkt_oi {m : Ptr} {s : SvmState} {M : Market} (hM : Market.read s m = M) (sd : UInt8) :
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff) =
      (if sd = SIDE_LONG then M.oiLong else M.oiShort) ∧
    s.readU64 (m + if (sd == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff) =
      (if sd = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
  subst hM
  by_cases hl : sd = SIDE_LONG
  all_goals simp only [hl, beq_iff_eq, ↓reduceIte, Market.read, and_self]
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
  cases isActive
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
    exact ⟨e1 ▸ e2 ▸ hq, hs, c.stackOnly f hs.2.1⟩
/-! ### 8. Leg-array loops, `freeLegIfEmpty`, `verifyLegFreshAgainstMkt` -/
theorem lt8_of_not_ge {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : idx.toNat < 8 :=
  UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
theorem ge8_of_ge {idx : UInt64} (h : idx ≥ MAX_LEGS) : 8 ≤ idx.toNat := UInt64.le_iff_toNat_le.mp h
theorem succ_toNat {idx : UInt64} (h : idx.toNat < 8) : (idx + 1).toNat = idx.toNat + 1 := by u64_arith
private theorem kb_dec {idx : UInt64} (h : ¬ idx ≥ MAX_LEGS) : 8 - (idx + 1).toNat < 8 - idx.toNat := by
  grind [lt8_of_not_ge, succ_toNat]
local macro_rules | `(tactic| decreasing_trivial) => `(tactic| exact kb_dec ‹_›)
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
  grind [succ_toNat]
theorem FirstRes.skip {P : UInt64 → Prop} {idx r : UInt64} (h8 : idx.toNat < 8) (hn : ¬ P idx)
    (hr : FirstRes P (idx + 1) r) : FirstRes P idx r := by
  grind [FirstRes, succ_toNat]
def LegMatch (s : SvmState) (p mid j : UInt64) : Prop :=
  (Leg.read s (legPtrAt p j)).active ≠ 0 ∧ (Leg.read s (legPtrAt p j)).marketId = mid
theorem FirstRes.active {p mid r : UInt64} {s : SvmState} (hRes : FirstRes (LegMatch s p mid) 0 r)
    (hLt : r < MAX_LEGS) : (Leg.read s (legPtrAt p r)).active ≠ 0 := by
  grind [FirstRes, LegMatch]
theorem findLegLoop_spec (p mid idx r : UInt64) (s s' : SvmState) (h : findLegLoop p mid idx s = .ok r s') :
    s' = s ∧ FirstRes (LegMatch s p mid) idx r := by
  rw [findLegLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ .stop (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ .here (lt8_of_not_ge hc) ⟨hc_1, hc_2⟩⟩
    | exact (findLegLoop_spec p mid (idx + 1) r s s' h).imp_right
        (FirstRes.skip (lt8_of_not_ge hc) fun hm => by first | exact hc_2 hm.2 | exact hc_1 hm.1)
termination_by 8 - idx.toNat
theorem findEmptySlotLoop_spec (p idx r : UInt64) (s s' : SvmState) (h : findEmptySlotLoop p idx s = .ok r s') :
    s' = s ∧ FirstRes (fun j => (Leg.read s (legPtrAt p j)).active = 0) idx r := by
  rw [findEmptySlotLoop] at h
  svm_symexec +split h
  all_goals first
    | exact ⟨hpost, hret.symm ▸ .stop (ge8_of_ge hc)⟩
    | exact ⟨hpost, hret.symm ▸ .here (lt8_of_not_ge hc) hc_1⟩
    | exact (findEmptySlotLoop_spec p (idx + 1) r s s' h).imp_right (FirstRes.skip (lt8_of_not_ge hc) hc_1)
termination_by 8 - idx.toNat
theorem checkAllLegsFlatLoop_spec (p idx : UInt64) (s s' : SvmState) (h : checkAllLegsFlatLoop p idx s = .ok () s') :
    s' = s ∧ ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT := by
  rw [checkAllLegsFlatLoop] at h
  svm_symexec +split h
  · exact ⟨hpost, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
  · exact (checkAllLegsFlatLoop_spec p (idx + 1) s s' h).imp_right (legRange_step (lt8_of_not_ge hc) hreq)
termination_by 8 - idx.toNat
theorem checkAllLegsFlatLoop_succeeds (p idx : UInt64) (s : SvmState)
    (hflat : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∧ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFlatLoop p idx s = .ok () s := by
  rw [checkAllLegsFlatLoop]
  split
  · rfl
  · have h8 := lt8_of_not_ge ‹_›
    have hab := hflat idx (Nat.le_refl _) h8
    exact (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s,
      (require_ok_iff ..).mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hab.1, beq_iff_eq.mpr hab.2⟩, rfl⟩,
      checkAllLegsFlatLoop_succeeds p (idx + 1) s fun j hj hj8 => hflat j (by grind [succ_toNat]) hj8⟩⟩⟩
termination_by 8 - idx.toNat
theorem zeroWordsLoop_eq (base : UInt64) : ∀ (n : Nat) (o w : UInt64), w.toNat = n →
    zeroWordsLoop base o w = CPI.zeroWords base o w := by
  rintro _ o w -
  fun_induction zeroWordsLoop base o w
  all_goals grind [CPI.zeroWords]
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
  simpa only [FreshFact, Leg.read_eq_of_memStackOr (pf.leg hj8).vl hm (fun _ _ h => h)] using ih.2 j hj hj8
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
    | exact hpost ▸ ⟨MemStackOr.refl _ _, fun _ hj hj8 => absurd (ge8_of_ge hc) (by omega)⟩
    | exact fresh_step_fin pf (lt8_of_not_ge hc) (by first | assumption | exact MemStackOr.refl _ _)
        (checkAllLegsFreshLoop_spec pf hV fc cur (idx + 1) rl _ s' h) fun _ _ => by
        first
        | contradiction
        | exact ⟨hreq, fun _ => by first | contradiction | exact hreq_1,
            fun _ => by first | contradiction | exact ⟨_, _, hverifyLegMktFresh⟩⟩
termination_by 8 - idx.toNat
end Percolator.Core.Kernels.Specs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
