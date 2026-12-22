/-
  Percolator.Verify.TypedKernelInvPfl
  Portfolio-side shared-kernel invariants proved directly on `Percolator.Core.Kernels`:
  `PflMmExactRead`, `InactiveLegsClean`, `MktGlobalInv`, `mktFrozenFields`, `DexBucketsConserved`,
  and `legSumRead_eq_chainLegSum` bridging `SvmState` leg sums to `TypedChainComposition.PflMmExact`.
-/
import Percolator.Verify.TypedKernelSpecs

namespace Percolator.Verify.TypedKernelInvPfl

open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)

abbrev legSumRead (s : SvmState) (p : Ptr) : Nat := sumLockedMm s p
def PflMmExactRead (s : SvmState) (p : Ptr) : Prop := (PortfolioHeader.read s p).totalLockedMm.toNat = legSumRead s p
def InactiveLegsClean (s : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 → (Leg.read s (legPtrAt p j)).lockedMm = 0
def PflFoot (d m p : Ptr) (x : Ptr) : Prop :=
  inFieldSpans d Dex.fieldSpans x ∨ inFieldSpans m Market.fieldSpans x ∨ inSpan p PflOff.size x
theorem wall_pflFoot {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : PflFoot d m p x :=
  h.imp_right (Or.imp_right fun hp => hp.elim
    (fun hh => legLayout.hdrSpan_sub_totalSpan (inFieldSpans_inSpan (pf.leg hi).vp (by decide) hh))
    fun hl => legLayout.elemSpan_sub_totalSpan pf.vp hi
      ((legLayout_ptr p i).symm ▸ inFieldSpans_inSpan (pf.leg hi).vl (by decide) hl))

/-! ## 1. `syncLegMargins` -/
theorem syncLegMargins_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40) (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (PflFoot d m p) :=
  let ⟨_, _, _, _, c, _⟩ := syncLegMargins_spec pf hi curSlot s s' rfl rfl rfl rfl hSp h
  let ⟨_, _, hLk, _, hoth⟩ := syncLegMargins_sums pf hi curSlot s s' hSp h
  ⟨hLk, c.rd, c.rm, hoth, MemStackOr.weaken (fun _ hx => wall_pflFoot pf hi hx) c.w⟩

/-! ## 2. `freeLegIfEmpty` -/
theorem legSum_congr (f : Leg → UInt64) {s s' : SvmState} {p : Ptr}
    (h : ∀ j : UInt64, j.toNat < 8 → f (Leg.read s' (legPtrAt p j)) = f (Leg.read s (legPtrAt p j))) :
    legSum f s' p = legSum f s p :=
  congrArg List.sum (List.map_congr_left fun j hj =>
    congrArg UInt64.toNat (h (UInt64.ofNat j) (Specs.ofNat_lt8 (List.mem_range.mp hj))))
theorem freeLegIfEmpty_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (s s' : SvmState) (h : freeLegIfEmpty p i s = .ok () s') :
    (PflMmExactRead s p → PflMmExactRead s' p) ∧ (InactiveLegsClean s p → InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧
    PortfolioHeader.read s' p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    MemStackOr s s' (inSpan (legPtrAt p i) Leg.size) := by
  have release := release_effect (pf.leg hi).vl h
  obtain ⟨other, header, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites release.memory)
  by_cases empty : releasable (Leg.read s (legPtrAt p i))
  · refine ⟨?_, ?_, dex, mkt, header, other, fun x hx => release.memory x fun hw => hx (.inr hw)⟩
    · have sum := legSum_congr (s := s) (s' := s') (p := p) Leg.lockedMm fun j hj =>
        if e : j = i then e ▸ (release.clear empty ▸ empty.2.2.2.2.symm) else congrArg Leg.lockedMm (other j hj e)
      simp only [PflMmExactRead, legSumRead, sumLockedMm, header, sum, imp_self]
    · intro clean j hj inactive
      by_cases eq : j = i
      · exact eq ▸ congrArg Leg.lockedMm (release.clear empty)
      · simpa only [other j hj eq] using clean j hj (other j hj eq ▸ inactive)
  · rw [release.keep empty]
    exact ⟨id, id, rfl, rfl, rfl, fun _ _ _ => rfl, MemStackOr.refl _ _⟩

/-! ## 3. `findOrAllocLegSlot` -/
theorem findLegLoop_pure (p mid : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findLegLoop p mid idx s = .ok r s' → s' = s ∧ r.toNat ≤ 8 :=
  fun _ idx r s s' _ h => match findLegLoop_spec p mid idx r s s' h with
  | ⟨hs, .inl ⟨h8, _⟩⟩ => ⟨hs, Nat.le_of_lt h8⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide)⟩
theorem findEmptySlotLoop_pure (p : UInt64) : ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
    (MAX_LEGS - idx).toNat = n → findEmptySlotLoop p idx s = .ok r s' →
    s' = s ∧ r.toNat ≤ 8 ∧ (r.toNat < 8 → (Leg.read s (legPtrAt p r)).active = 0) :=
  fun _ idx r s s' _ h => match findEmptySlotLoop_spec p idx r s s' h with
  | ⟨hs, .inl ⟨h8, _, ha, _⟩⟩ => ⟨hs, Nat.le_of_lt h8, fun _ => ha⟩
  | ⟨hs, .inr ⟨hr, _⟩⟩ => ⟨hs, hr ▸ (by decide), fun hh => absurd hh (hr ▸ (by decide))⟩
theorem legMarket_disj {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {k : Ptr}
    (hK : spansDisjoint k 32 p PflOff.size) : spansDisjoint (legPtrAt p i + Leg.marketOff) 32 k 32 := by
  apply spansDisjoint_sub_left (pf.leg hi).vl (by decide)
  rw [← legLayout_ptr]
  have external : (legLayout.totalSpan p).Disjoint (k, 32) := spansDisjoint_symm hK
  exact (legLayout.elemSpan_within_totalSpan pf.vp hi).disjoint external
structure AllocatedSlot (d m p i : Ptr) (s t : SvmState) : Prop where
  bound : i.toNat < 8
  active : (Leg.read t (legPtrAt p i)).active ≠ 0
  locked : (Leg.read t (legPtrAt p i)).lockedMm =
    if (Leg.read s (legPtrAt p i)).active = 0 then 0 else (Leg.read s (legPtrAt p i)).lockedMm
  others : ∀ j : Ptr, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)
  header : PortfolioHeader.read t p = PortfolioHeader.read s p
  dex : Dex.read t d = Dex.read s d
  market : Market.read t m = Market.read s m
  memory : memEqOutside t.mem s.mem (inSpan p PflOff.size)
  stack : t.stackSp = s.stackSp
  slot : t.slot = s.slot

theorem allocation_effect {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (run : findOrAllocLegSlot p key mid s = .ok i t) : AllocatedSlot d m p i s t := by
  obtain ⟨found, scanned, scan, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hs, result⟩ := findLegLoop_spec _ _ _ _ _ _ scan
  subst scanned
  split at rest
  · rename_i hit
    svm_peel_body rest
    subst i t
    have active := result.active hit
    exact ⟨UInt64.lt_iff_toNat_lt.mp hit, active, (ite_eq_right active).symm, fun _ _ _ => rfl, rfl, rfl, rfl,
      memEqOutside_refl _ _, rfl, rfl⟩
  · obtain ⟨empty, scanned, emptyScan, tail⟩ := (bind_ok_iff ..).mp rest
    obtain ⟨hs, _, unused⟩ := findEmptySlotLoop_pure p _ 0 empty _ _ rfl emptyScan
    subst scanned
    svm_step_one tail
    have hi : empty.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq
    have vl := (pf.leg hi).vl
    svm_symexec tail
    subst i
    have mem : memEqOutside t.mem s.mem (inSpan (legPtrAt p empty) Leg.size) := by svm_frame_close
    obtain ⟨other, hdr, dex, mkt⟩ := legSlotFrame pf hi (wholeLegWrites mem)
    have ⟨act, lock⟩ : (Leg.read t (legPtrAt p empty)).active = 1 ∧
        (Leg.read t (legPtrAt p empty)).lockedMm = 0 := by svm_pres_close
    refine ⟨hi, act ▸ (by decide : (1 : UInt8) ≠ 0), (ite_eq_left (unused hi)).symm ▸ lock, other, hdr, dex, mkt,
      fun x hx => mem x fun hw => hx (legLayout.elemSpan_sub_totalSpan pf.vp hi ((legLayout_ptr p empty).symm ▸ hw)),
      UInt64.toNat_inj.mp (Nat.le_antisymm hstack.2 (by simpa only [Nat.sub_zero] using hstack.1)), hframe.slotEq⟩
/-- A disjoint market key remains readable across allocation, even when a fresh leg copies it. -/
theorem allocation_key_effect {d m p key mid i : Ptr} {s t : SvmState} (pf : PFrame d m p)
    (disj : spansDisjoint key 32 p PflOff.size) (valid : key.toNat + 32 ≤ 2 ^ 64)
    (run : findOrAllocLegSlot p key mid s = .ok i t) :
    AllocatedSlot d m p i s t ∧ readPubkey t key = readPubkey s key :=
  let alloc := allocation_effect pf run
  ⟨alloc, readPubkey_eq_of_memEqRange valid fun x hx => alloc.memory x
    (not_inSpan_of_spansDisjoint (spansDisjoint_symm disj) hx)⟩

theorem findOrAllocLegSlot_preserves_lockedMm {d m p : Ptr} (pf : PFrame d m p) {mktKey : Ptr}
    (hK : spansDisjoint mktKey 32 p PflOff.size) (hKnw : mktKey.toNat + 32 ≤ 2 ^ 64) {mid slot : UInt64}
    (s s' : SvmState) (h : findOrAllocLegSlot p mktKey mid s = .ok slot s') :
    slot.toNat < 8 ∧ (PflMmExactRead s p → InactiveLegsClean s p → PflMmExactRead s' p ∧ InactiveLegsClean s' p) ∧
    Dex.read s' d = Dex.read s d ∧ Market.read s' m = Market.read s m ∧ MemStackOr s s' (PflFoot d m p) := by
  have ⟨alloc, _⟩ := allocation_key_effect pf hK hKnw h
  have locked (clean : InactiveLegsClean s p) := (ite_eq_right_iff.mpr fun ha => (clean slot alloc.bound ha).symm)
  refine ⟨alloc.bound, fun exactPre clean => ⟨?_, fun j hj ha => ?_⟩, alloc.dex, alloc.market,
    fun x hx => alloc.memory x fun hw => hx (.inr (.inr (.inr hw)))⟩
  · have sum := legSum_congr (s := s) (s' := s') (p := p) Leg.lockedMm fun j hj =>
      if e : j = slot then e ▸ alloc.locked.trans (locked clean) else congrArg Leg.lockedMm (alloc.others j hj e)
    simpa only [PflMmExactRead, legSumRead, sumLockedMm, alloc.header, sum] using exactPre
  · by_cases eq : j = slot
    · exact (alloc.active (eq ▸ ha)).elim
    · rw [alloc.others j hj eq] at ha ⊢
      exact clean j hj ha

/-! ## 4. `creditLegRaw` / `debitLegRaw` -/
theorem addU64AtErr_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : addU64AtErr ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kAddU64AtErr_sp h
theorem subU64At_sp {ptr off d err r : UInt64} {s s' : SvmState} (h : subU64At ptr off d err s = .ok r s') :
    s'.stackSp = s.stackSp := Specs.kSubU64At_sp h
set_option hygiene false
macro "stL_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, w⟩ := $t
    rw [c.rl] at r
    have c := c.wL f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stM_tail " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident
    " bysp " spl:ident : tactic =>
  `(tactic| (
    obtain ⟨_, $sn, hk, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨r, rv, rn, ro, w⟩ := $t
    rw [c.rm] at r rv rn ro
    have c := c.wM f (by decide) (by decide) r w
    have $spn : SvmState.stackSp $sn = SvmState.stackSp $sp0 := $spl hk))
macro "stL8 " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU8_sp)
macro "stL " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stL_tail $t as $sn from $sp0 sp $spn bysp storeU64_sp)
macro "aM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.TypedKernelInvPfl.addU64AtErr_sp)
macro "sM " t:term " as " sn:ident " from " sp0:ident " sp " spn:ident : tactic =>
  `(tactic| stM_tail $t as $sn from $sp0 sp $spn bysp Percolator.Verify.TypedKernelInvPfl.subU64At_sp)
set_option hygiene true
theorem pflMm_of_ctx {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L' : Leg} (c : Ctx s s' d m p (legPtrAt p i) D M H L')
    (hHt : H.totalLockedMm = (PortfolioHeader.read s p).totalLockedMm)
    (hL : L'.lockedMm = (Leg.read s (legPtrAt p i)).lockedMm) : PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  have hs := legSum_upd Leg.lockedMm pf hi c
  rw [c.rl, hL] at hs
  unfold PflMmExactRead legSumRead sumLockedMm at *
  rw [c.rh, hHt]
  omega
def PflKernelInv (d m p : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s p → PflMmExactRead s' p) ∧ Dex.read s' d = Dex.read s d ∧
  (∃ a, Market.read s' m = { Market.read s m with activeLegs := a }) ∧ MemStackOr s s' (PflFoot d m p)
theorem PflKernelInv.refl (d m p : Ptr) (s : SvmState) : PflKernelInv d m p s s :=
  ⟨id, rfl, ⟨_, rfl⟩, MemStackOr.refl _ _⟩
theorem PflKernelInv.trans {d m p : Ptr} {s1 s2 s3 : SvmState} (h1 : PflKernelInv d m p s1 s2)
    (h2 : PflKernelInv d m p s2 s3) : PflKernelInv d m p s1 s3 :=
  let ⟨a1, d1, ⟨_, m1⟩, w1⟩ := h1
  let ⟨a2, d2, ⟨_, m2⟩, w2⟩ := h2
  ⟨fun h => a2 (a1 h), d2.trans d1, ⟨_, by rw [m2, m1]⟩, MemStackOr.trans_same w1 w2⟩
theorem mkt_activeLegs_inv (M : Market) (a : UInt64) :
    (MktGlobalInv M → MktGlobalInv { M with activeLegs := a }) ∧
    mktFrozenFields { M with activeLegs := a } = mktFrozenFields M := ⟨id, rfl⟩
theorem PflKernelInv.mkt {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
    mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m) :=
  let ⟨_, _, ⟨_, ha⟩, _⟩ := h
  ha ▸ mkt_activeLegs_inv _ _
theorem PflKernelInv.dex {d m p : Ptr} {s s' : SvmState} (h : PflKernelInv d m p s s') :
    DexBucketsConserved (Dex.read s d) → DexBucketsConserved (Dex.read s' d) := h.2.1 ▸ id
/-- Credit selects a side when opening a leg. Debit can flatten the side when its raw basis reaches zero. -/
def rawLegOp (m p i raw cur : Ptr) : Option UInt8 → SolanaM Unit
  | some side => creditLegRaw m p i side raw cur
  | none => debitLegRaw m p i raw cur

section RawLeg
variable {d m p i raw cur : Ptr} {s t : SvmState} {side : Option UInt8}

theorem rawLeg_effect (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    ∃ a H L, Ctx s t d m p (legPtrAt p i) (Dex.read s d) { Market.read s m with activeLegs := a } H L ∧
      LockMove (PortfolioHeader.read s p) H (Leg.read s (legPtrAt p i)) L := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  cases side <;> simp only [rawLegOp, debitLegRaw, creditLegRaw] at run
  all_goals
    have h := run
    ctx_peel h
    split at h <;> ctx_peel h
    all_goals
      obtain ⟨_, _, _, _, finish, lock, _⟩ := syncLegMargins_spec pf hi cur _ t c.rd c.rm c.rh c.rl
        (StackRoom.of_sp_eq room (by
          simp only [Leg.add_rawBasis, Leg.set_rawBasis, Leg.set_side, Leg.set_entryK,
            Market.add_activeLegs, Market.sub_activeLegs] at *
          grind only [→ storeU8_sp, → storeU64_sp, → addU64AtErr_sp, → subU64At_sp])) h
      exact ⟨_, _, _, c.trans finish, rfl, fun _ => lock.2⟩

theorem rawLeg_frame (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) :
    AccountFrameAuto.StepFrame (fun x => inSpan m Market.size x ∨ inSpan p PflOff.size x) 40 s t := by
  have vm := pf.vm
  have vl := (pf.leg hi).vl
  have := legPtrAt_toNat pf hi
  cases side <;> simp only [rawLegOp, creditLegRaw, debitLegRaw] at run
  all_goals
    svm_symexec +split run using [syncLegMargins_frame]
    all_goals svm_step_compose

private theorem rawLeg_inv (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 40)
    (run : rawLegOp m p i raw cur side s = .ok () t) : PflKernelInv d m p s t :=
  let ⟨a, _, _, c, move⟩ := rawLeg_effect pf hi room run
  ⟨fun h => by simpa only [PflMmExactRead, c.rh] using move.sum pf hi c h, c.rd, ⟨a, c.rm⟩,
    c.w.weaken (fun _ => wall_pflFoot pf hi)⟩
end RawLeg
theorem creditLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : PflKernelInv d m p s s' :=
  rawLeg_inv (side := some targetSide) pf hi hSp h
theorem debitLegRaw_preserves_inv {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : PflKernelInv d m p s s' :=
  rawLeg_inv (side := none) pf hi hSp h
/-! ## 5. Stack budget of `syncLegMargins` -/
theorem syncLegMargins_stack {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (s s' : SvmState) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') : StackStep s s' 40 := (syncLegMargins_frame pf hi h hSp).2
theorem StackStep.of_eq {a s b : SvmState} {k : Nat} (e : a.stackSp = s.stackSp) (h : StackStep a b k) :
    StackStep s b k := by
  unfold StackStep at *
  rwa [← e]
theorem debitLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {rawSub cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : debitLegRaw m p slot rawSub cur s = .ok () s') : StackStep s s' 40 :=
  (rawLeg_frame (side := none) pf hi hSp h).stack
theorem creditLegRaw_stack {d m p : Ptr} (pf : PFrame d m p) {slot : UInt64} (hi : slot.toNat < 8)
    {targetSide : UInt8} {rawAdd cur : UInt64} (s s' : SvmState) (hSp : StackRoom s 40)
    (h : creditLegRaw m p slot targetSide rawAdd cur s = .ok () s') : StackStep s s' 40 :=
  (rawLeg_frame (side := some targetSide) pf hi hSp h).stack
/-! ## 6. `bilateralReduceCore` -/
theorem legCloseCap_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StepOK s s' 8 := (legCloseCap_spec hSp h).2
theorem portfolioReads {p : Ptr} {s t : SvmState} (valid : SpanValid p PflOff.size)
    (agree : AccMemUnchanged s t p PflOff.size) : PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  refine ⟨PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid valid)
    (fun x hx => agree x (legLayout.hdrSpan_sub_totalSpan hx)), fun j hj => ?_⟩
  rw [← legLayout_ptr]
  exact Leg.read_eq_of_mem_agree (legLayout.elemSpan_valid valid hj)
    (fun x hx => agree x (legLayout.elemSpan_sub_totalSpan valid hj hx))

theorem pflMm_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  obtain ⟨hHdr, hLeg⟩ := portfolioReads pf.vp (hW.accMemUnchanged pf.vp hD)
  unfold PflMmExactRead legSumRead sumLockedMm at hx ⊢
  rwa [hHdr, legSum_congr _ fun j hj => congrArg Leg.lockedMm (hLeg j hj)]
theorem pflFoot_disj {d m p q : Ptr} (pfp : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size) :
    ∀ x, inSpan p PflOff.size x → ¬ PflFoot d m q x := fun x hx hF => by
  rcases hF with h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.dp) (inFieldSpans_inSpan pfp.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.mp) (inFieldSpans_inSpan pfp.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint hpq h hx
def BilatInv (d m pL pS : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s pL → PflMmExactRead s' pL) ∧ (PflMmExactRead s pS → PflMmExactRead s' pS) ∧
  Dex.read s' d = Dex.read s d ∧ (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
  mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m)
private theorem store_stack_eq {s t : SvmState} {p o v initialSp : UInt64}
    (run : storeU64 p o v s = .ok () t) (prev : s.stackSp = initialSp) : t.stackSp = initialSp :=
  (storeU64_sp run).trans prev

theorem reduceTail_of_ctx {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {oiL' oiS' rL' rS' adlL' adlS' redL redS cur : UInt64} (s sT s' : SvmState)
    (c : Ctx s sT d m pL (legPtrAt pL slotL) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL slotL)))
    (hSp : StackRoom sT 80) (hA : adlL' ≤ ADL_ONE ∧ adlS' ≤ ADL_ONE)
    (h : (do Market.set_oiLong m oiL'
             Market.set_oiShort m oiS'
             Market.set_rawBasisLong m rL'
             Market.set_rawBasisShort m rS'
             Market.set_adlLong m adlL'
             Market.set_adlShort m adlS'
             debitLegRaw m pL slotL redL cur
             debitLegRaw m pS slotS redS cur) sT = .ok () s') :
    BilatInv d m pL pS s s' := by
  have f := pfL.leg hiL
  ctx_peel h
  have hR6 := StackRoom.of_sp_eq hSp ((storeU64_sp hk).trans (by
    solve_by_elim (maxDepth := 12) only [store_stack_eq, *, rfl]))
  bdn _ s7 hk7
  have d1 := debitLegRaw_preserves_inv pfL hiL _ s7 (hR6.mono (by omega)) hk7
  have d2 := debitLegRaw_preserves_inv pfS hiS s7 s'
    (MathSpecs.StackStep.room_after (need := 40) (k := 40) hR6
      (debitLegRaw_stack pfL hiL _ s7 (hR6.mono (by omega)) hk7)) h
  have hDS := pflFoot_disj pfS (spansDisjoint_symm hLS)
  have hS6 := pflMm_frame pfS (MemStackOr.weaken (fun _ hx => wall_pflFoot pfL hiL hx) c.w) hDS
  refine ⟨fun hx => pflMm_frame pfL d2.2.2.2 (pflFoot_disj pfL hLS) (d1.1 (pflMm_of_ctx pfL hiL c rfl rfl hx)),
    fun hx => d2.1 (pflMm_frame pfS d1.2.2.2 hDS (hS6 hx)), by rw [d2.2.1, d1.2.1, c.rd],
    fun hI => d2.mkt.1 (d1.mkt.1 ?_), ?_⟩
  · rw [c.rm]
    exact ⟨hA.1, hA.2, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
  · rw [d2.mkt.2, d1.mkt.2, c.rm]
    rfl
theorem closeCap_frame {rawB oi raw r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) : SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨lo, hi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals apply AccountFrameAuto.StepFrame.iff_symFrame.mp
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose

def reductionTail (m p q i j x y slot oiL oiS rL rS adlL adlS : UInt64) : SolanaM Unit := do
  Market.set_oiLong m oiL
  Market.set_oiShort m oiS
  Market.set_rawBasisLong m rL
  Market.set_rawBasisShort m rS
  Market.set_adlLong m adlL
  Market.set_adlShort m adlS
  debitLegRaw m p i x slot
  debitLegRaw m q j y slot

/-- What the guards of `bilateralReduceCore` establish about the market writes and the effective
    reductions `x'`/`y'` it debits (#236/#237): `x'` is the requested `x`, or the whole leg
    `rawBasis` when the counterparty closes in full and this remainder has `legCloseCap = 0`. -/
structure ReductionFacts (s : SvmState) (m p q i j qty x y x' y' oiL oiS rL rS : UInt64) : Prop where
  oiL_eq : oiL = s.readU64 (m + Market.oiLongOff) - qty
  oiS_eq : oiS = s.readU64 (m + Market.oiShortOff) - qty
  rL_eq : rL = s.readU64 (m + Market.rawBasisLongOff) - x'
  rS_eq : rS = s.readU64 (m + Market.rawBasisShortOff) - y'
  oiL_le : oiL ≤ rL
  oiS_le : oiS ≤ rS
  x_cases : x' = x ∨ x' = s.readU64 (legPtrAt p i + Leg.rawBasisOff)
  y_cases : y' = y ∨ y' = s.readU64 (legPtrAt q j + Leg.rawBasisOff)
  x_le_leg : x' ≤ s.readU64 (legPtrAt p i + Leg.rawBasisOff)
  y_le_leg : y' ≤ s.readU64 (legPtrAt q j + Leg.rawBasisOff)
  x_le_mkt : x' ≤ s.readU64 (m + Market.rawBasisLongOff)
  y_le_mkt : y' ≤ s.readU64 (m + Market.rawBasisShortOff)

open Lean Meta Elab Tactic in
/-- Search the conjuncts of a hypothesis (up to depth `fuel`) for one defeq to `goal`. -/
def conjFind : Nat → Expr → Expr → Expr → MetaM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, goal, pf, ty => do
    let ty ← whnfR (← instantiateMVars ty)
    if ← isDefEq ty goal then return some pf
    if ty.isAppOfArity ``And 2 then
      let a := ty.appFn!.appArg!
      let b := ty.appArg!
      if let some r ← conjFind fuel goal (mkApp3 (mkConst ``And.left) a b pf) a then
        return some r
      return ← conjFind fuel goal (mkApp3 (mkConst ``And.right) a b pf) b
    return none

open Lean Meta Elab Tactic in
/-- Close the goal with a conjunct of a local hypothesis, whatever the conjunction nesting. -/
elab "conj_assumption" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    if let some pf ← conjFind 12 goal d.toExpr d.type then
      closeMainGoal `conj_assumption pf
      return
  throwError "conj_assumption: no conjunct matches {goal}"

theorem reduction_prefix {m p q i j qty x y slot : UInt64} {req : Bool} {s t : SvmState} (room : StackRoom s 32)
    (run : bilateralReduceCore m p q i j qty x y slot req s = .ok () t) :
    ∃ u oiL oiS rL rS adlL adlS x' y', AccountFrameAuto.StepFrame (fun _ => False) 32 s u ∧
      adlL ≤ ADL_ONE ∧ adlS ≤ ADL_ONE ∧ reductionTail m p q i j x' y' slot oiL oiS rL rS adlL adlS u = .ok () t ∧
      ReductionFacts s m p q i j qty x y x' y' oiL oiS rL rS := by
  unfold bilateralReduceCore at run
  simp only [← reductionTail.eq_def] at run
  svm_symexec +split run using [deriveAdl_frame, closeCap_frame]
  all_goals exact ⟨_, _, _, _, _, _, _, _, _, by svm_step_compose, by assumption, by assumption, run,
    ⟨by rfl, by rfl, by rfl, by rfl, by conj_assumption, by conj_assumption,
     by first | exact Or.inl rfl | exact Or.inr rfl, by first | exact Or.inl rfl | exact Or.inr rfl,
     by first | conj_assumption | exact UInt64.le_refl _, by first | conj_assumption | exact UInt64.le_refl _,
     by conj_assumption, by conj_assumption⟩⟩
theorem bilateralReduceCore_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {qty redL redS cur : UInt64} {req : Bool} (s s' : SvmState) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () s') : BilatInv d m pL pS s s' := by
  obtain ⟨u, _, _, _, _, _, _, _, _, fr, long, short, tail, -⟩ := reduction_prefix (hSp.mono (by decide)) h
  exact reduceTail_of_ctx pfL pfS hLS hiL hiS s u s' (Ctx.init.stackOnly (pfL.leg hiL) (fr.to_memStackOr hSp.2))
    (fr.stack.room_after hSp) ⟨long, short⟩ tail

/-! ## 7. Two-portfolio compositions -/
theorem BilatInv.of_pair {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {s s1 s' : SvmState}
    (h1 : PflKernelInv d m pL s s1) (h2 : PflKernelInv d m pS s1 s') : BilatInv d m pL pS s s' :=
  ⟨fun hx => pflMm_frame pfL h2.2.2.2 (pflFoot_disj pfL hLS) (h1.1 hx),
   fun hx => h2.1 (pflMm_frame pfS h1.2.2.2 (pflFoot_disj pfS (spansDisjoint_symm hLS)) hx),
   h2.2.1.trans h1.2.1, fun hx => h2.mkt.1 (h1.mkt.1 hx), h2.mkt.2.trans h1.mkt.2⟩
/-- Either a debit or a credit on the left, followed by a credit on the right, preserves both portfolios. -/
theorem rawCreditPair_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (debit : Bool) {tL tS : UInt8} {aL aS cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 80)
    (h : ((if debit then debitLegRaw m pL slotL aL cur else creditLegRaw m pL slotL tL aL cur) >>=
      fun _ => creditLegRaw m pS slotS tS aS cur) s = .ok () s') : BilatInv d m pL pS s s' := by
  obtain ⟨_, mid, leftRun, rightRun⟩ := (bind_ok_iff ..).mp h
  let side := if debit then none else some tL
  have left : rawLegOp m pL slotL aL cur side s = .ok () mid := by cases debit <;> exact leftRun
  have room := hSp.mono (show 40 ≤ 80 by decide)
  exact BilatInv.of_pair pfL pfS hLS (rawLeg_inv pfL hiL room left)
    (creditLegRaw_preserves_inv pfS hiS mid s' ((rawLeg_frame pfL hiL room left).stack.room_after hSp) rightRun)

/-! ## 8. Bridge to `TypedChainComposition.PflMmExact` -/
def DataAgrees (s : SvmState) (p : Ptr) (a : ChainAcct) : Prop :=
  ∀ off : Nat, off < PflOff.size.toNat → byteArrayRead a.data off = s.mem (p + UInt64.ofNat off)
theorem portfolio_frame {p : Ptr} (hv : SpanValid p PflOff.size) : portfolioLayout.frame p :=
  portfolioLayout.frame_of_spanValid ((portfolioLayout_totalSize).symm ▸ hv)
theorem chain_leg_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) {j : Nat} (hj : j < 8) :
    TypedChainComposition.legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) :=
  (TypedArrayAuto.StructArrayLens.readElem_eq_readBytes_codec (L := legLayout)
    portfolioLayout.elem hv hj (by decide) hMem).symm
theorem chain_hdr_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) : TypedChainComposition.pflOf a = PortfolioHeader.read s p :=
  portfolioLayout.hdr.readBytes_eq (portfolio_frame hv).hdr_spanValid fun k hk =>
    hMem k (Nat.lt_of_lt_of_le hk (by decide))
theorem legSumRead_eq_chainLegSum {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.legSum Leg.lockedMm a = legSumRead s p :=
  congrArg List.sum (List.map_congr_left fun j hj => by
    have hjLt := List.mem_range.mp hj
    rw [chain_leg_eq_read hv hMem hjLt]
    exact ite_eq_right_iff.mpr fun ha => (congrArg UInt64.toNat (hClean _ (Specs.ofNat_lt8 hjLt) ha)).symm)
theorem pflMmExact_iff_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.PflMmExact a ↔ PflMmExactRead s p := by
  unfold TypedChainComposition.PflMmExact PflMmExactRead
  rw [legSumRead_eq_chainLegSum hv hMem hClean, chain_hdr_eq_read hv hMem]
theorem dataAgrees_readChainAcctFromSlot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    DataAgrees sPost (AccountView.dataPtr q) (readChainAcctFromSlot sPost key q exec) := fun off hoff =>
  byteArrayRead_readByteArray sPost _ _ off (by omega)
theorem legSumRead_eq_chainLegSum_slot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat)
    (hClean : InactiveLegsClean sPost (AccountView.dataPtr q)) :
    TypedChainComposition.legSum Leg.lockedMm (readChainAcctFromSlot sPost key q exec) =
      legSumRead sPost (AccountView.dataPtr q) ∧
    (TypedChainComposition.PflMmExact (readChainAcctFromSlot sPost key q exec) ↔
      PflMmExactRead sPost (AccountView.dataPtr q)) :=
  ⟨legSumRead_eq_chainLegSum hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean,
   pflMmExact_iff_read hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean⟩
end Percolator.Verify.TypedKernelInvPfl
