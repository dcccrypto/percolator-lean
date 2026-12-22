/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeCore — opcode 11 (`Trade`) of `WaveHandlers.trade` and the
  bilateral trade kernels (`tradeCore`, `tradeNettedCore`) reused by opcode 23.
  Defines `Quad`, `QF`, `TR`, `TA`, `TradeAuth`. Proves `dexTrace_rewards_eq`, `dexTrace_noFee_of_rewardsEq`,
  `tradeCore_pres`, `tradeNettedCore_pres`, `quadStep_of_slots`, `trade_both`, `trade_auth_spec`.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTrade
import Percolator.Verify.TypedTradeDslBridge

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeCore

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade
open Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit slotDirty)

/-! ### The trade relation -/
/-- The four records of a bilateral trade: dex, market and portfolios `p true`, `p false`. -/
structure Quad where
  d : Ptr
  m : Ptr
  p : Bool → Ptr
/-- Pairwise separation of `Quad`. -/
structure QF (Q : Quad) : Prop where
  f : ∀ b, PFrame Q.d Q.m (Q.p b)
  pq : ∀ b, spansDisjoint (Q.p b) PflOff.size (Q.p !b) PflOff.size
/-- Every active leg of `p` stays active. -/
def AP (s t : SvmState) (p : Ptr) : Prop :=
  ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read t (legPtrAt p j)).active ≠ 0
/-- Allowed DEX bucket operations inside `tradeCore` / `tradeNettedCore`. -/
def trOk (k : DexOp) : Prop := k = .pnl ∨ k = .loser ∨ k = .fee
/-- Any `DexTrace` using `{pnl, loser}` preserves `Dex.totalRewards`. -/
theorem dexTrace_rewards_eq {D D' : Dex} (h : DexTrace (fun k => k = .pnl ∨ k = .loser) D D') :
    D'.totalRewards = D.totalRewards := by
  induction h with
  | refl => rfl
  | snoc _ s ih =>
    obtain ⟨_, rfl | rfl, hst⟩ := s
    all_goals cases hst
    all_goals exact ih
/-- Any `DexTrace` over `{pnl, loser, fee}` that keeps `totalRewards` uses only `{pnl, loser}`. -/
theorem dexTrace_noFee_of_rewardsEq {D D' : Dex} (ht : DexTrace trOk D D') (hr : D'.totalRewards = D.totalRewards) :
    DexTrace (fun k => k = .pnl ∨ k = .loser) D D' := by
  have step_le {k : DexOp} {a b : Dex} (hk : trOk k) (hs : DexStep k a b) :
      a.totalRewards.toNat ≤ b.totalRewards.toNat ∧ (k = .fee → a.totalRewards.toNat < b.totalRewards.toNat) := by
    rcases hk with rfl | rfl | rfl
    · cases hs
      all_goals exact ⟨Nat.le_refl _, nofun⟩
    · cases hs
      exact ⟨Nat.le_refl _, nofun⟩
    · cases hs with | chargeFee f hp _ hn => exact ⟨MathAuto.toNat_add_eq hn ▸ Nat.le_add_right _ _,
        fun _ => MathAuto.toNat_add_eq hn ▸ Nat.lt_add_of_pos_right hp⟩
  have trace_le : ∀ {A B}, DexTrace trOk A B → A.totalRewards.toNat ≤ B.totalRewards.toNat := fun t => by
    induction t with
    | refl => exact Nat.le_refl _
    | snoc _ s ih => exact Nat.le_trans ih (step_le s.choose_spec.1 s.choose_spec.2).1
  suffices h : ∀ {A B}, (ht' : DexTrace trOk A B) → B.totalRewards.toNat ≤ A.totalRewards.toNat →
      DexTrace (fun k => k = .pnl ∨ k = .loser) A B from h ht (Nat.le_of_eq (congrArg UInt64.toNat hr))
  intro A B ht' hle
  induction ht' with
  | refl => exact .refl _
  | snoc hpre hs ih =>
    have h2 := step_le hs.choose_spec.1 hs.choose_spec.2
    exact .snoc (ih (Nat.le_trans h2.1 hle)) ⟨_, hs.choose_spec.1.elim .inl (·.elim .inr fun hf =>
      absurd (Nat.lt_of_lt_of_le (h2.2 hf) (Nat.le_trans hle (trace_le hpre))) (Nat.lt_irrefl _)), hs.choose_spec.2⟩
/-- **The trade relation.** -/
structure TR (Q : Quad) (s t : SvmState) : Prop where
  dm : DM trOk true true (Dex.read s Q.d) (Dex.read t Q.d) (Market.read s Q.m) (Market.read t Q.m)
  pp : ∀ b, PP s t (Q.p b)
  sp : t.stackSp.toNat ≤ s.stackSp.toNat
/-- Trade relation plus kept leg activity on both portfolios. -/
structure TA (Q : Quad) (s t : SvmState) : Prop extends TR Q s t where
  act : ∀ b, AP s t (Q.p b)
variable {Q : Quad} {b : Bool} {s t u : SvmState} {v : UInt64} {a : Ptr}
theorem TR.refl : TR Q s s := ⟨.refl, fun _ => ⟨rfl, id⟩, Nat.le_refl _⟩
theorem TR.trans (a : TR Q s u) (b : TR Q u t) : TR Q s t :=
  ⟨a.dm.trans b.dm, fun c => ⟨(b.pp c).id.trans (a.pp c).id, (b.pp c).locks ∘ (a.pp c).locks⟩, Nat.le_trans b.sp a.sp⟩
theorem TA.refl : TA Q s s := ⟨.refl, fun _ _ _ h => h⟩
theorem TA.trans (a : TA Q s u) (b : TA Q u t) : TA Q s t :=
  ⟨a.toTR.trans b.toTR, fun c j hj h => b.act c j hj (a.act c j hj h)⟩
theorem TA.at {b : Bool} {i : UInt64} (h : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (a : TA Q s t)
    (hi : i < MAX_LEGS) : (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0 :=
  a.act b i (UInt64.lt_iff_toNat_lt.mp hi) h

/-- A portfolio missed by the writes keeps its header and every leg. -/
theorem reads_keep {d m q : Ptr} (pf : PFrame d m q) {W : Ptr → Prop} (w : MemStackOr s t W)
    (miss : ∀ x, inSpan q PflOff.size x → ¬ W x) : PortfolioHeader.read t q = PortfolioHeader.read s q ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt q j) = Leg.read s (legPtrAt q j) :=
  ⟨PortfolioHeader.read_eq_of_memStackOr (legLayout.hdrSpan_valid pf.vp) w fun x hx =>
      miss x (legLayout.hdrSpan_sub_totalSpan hx),
    fun j hj => Leg.read_eq_of_memStackOr (pf.leg hj).vl w fun x hx =>
      miss x (legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr _ j).symm ▸ hx))⟩

/-- Equal header and legs give the portfolio clause and keep activity. -/
theorem PP.of_eq {p : Ptr} (h : PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) : PP s t p ∧ AP s t p :=
  ⟨⟨by rw [h.1], fun e => h.1 ▸ pflExact_congr (fun j hj => h.2 _ (Specs.ofNat_lt8 hj)) e⟩, fun j hj a => h.2 j hj ▸ a⟩

/-- Records a single-portfolio step may write: dex, market, the header of `P b` and its leg `i`. -/
def SW (Q : Quad) (b : Bool) (i x : Ptr) : Prop :=
  inSpan Q.d Dex.size x ∨ inSpan Q.m Market.size x ∨ inSpan (Q.p b) PortfolioHeader.size x ∨
    inSpan (legPtrAt (Q.p b) i) Leg.size x

/-- **Single-portfolio step.** Writes inside `SW Q b i` lift to the trade relation from the dex/market clause,
    the header identity and the margin/flat balance of leg `i`. If leg `i` also stays active, activity is kept. -/
theorem TR.ofSpans (qf : QF Q) {b : Bool} {i : UInt64} (hi : i.toNat < 8) (w : MemStackOr s t (SW Q b i))
    (dm : DM trOk true true (Dex.read s Q.d) (Dex.read t Q.d) (Market.read s Q.m) (Market.read t Q.m))
    (id : ((PortfolioHeader.read t (Q.p b)).magic, (PortfolioHeader.read t (Q.p b)).dex) =
      ((PortfolioHeader.read s (Q.p b)).magic, (PortfolioHeader.read s (Q.p b)).dex))
    (move : LegMove (PortfolioHeader.read s (Q.p b)) (PortfolioHeader.read t (Q.p b))
      (Leg.read s (legPtrAt (Q.p b) i)) (Leg.read t (legPtrAt (Q.p b) i)))
    (sp : t.stackSp.toNat ≤ s.stackSp.toNat) : TR Q s t ∧
      (((Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0 → (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0) →
        TA Q s t) := by
  obtain ⟨pq, aq⟩ := PP.of_eq (reads_keep (qf.f !b) w fun x hx hw => by
    rcases hw with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (qf.f !b).dp hx h
    · exact not_inSpan_of_spansDisjoint (qf.f !b).mp hx h
    · exact not_inSpan_of_spansDisjoint (qf.pq b) hx (legLayout.hdrSpan_sub_totalSpan h)
    · exact not_inSpan_of_spansDisjoint (qf.pq b) hx (legLayout.elemSpan_sub_totalSpan (qf.f b).vp hi
        ((legLayout_ptr _ i).symm ▸ h)))
  have other (j : UInt64) (hj : j.toNat < 8) (ne : j ≠ i) : Leg.read t (legPtrAt (Q.p b) j) =
      Leg.read s (legPtrAt (Q.p b) j) := by
    have fj := (qf.f b).leg hj
    refine Leg.read_eq_of_memStackOr fj.vl w fun x hx hw => ?_
    rcases hw with h | h | h | h
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.dl) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.ml) h hx
    · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm fj.pl) h hx
    · exact not_inSpan_of_spansDisjoint (legs_disj (qf.f b) hj hi ne) h hx
  have mine : PP s t (Q.p b) := ⟨id, fun h0 => by
    refine pflExact_move hi (fun j hj hne => other _ (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne)) ?_ h0
    simp only [legs, UInt64.ofNat_toNat]
    exact move⟩
  have pick {F : Ptr → Prop} (x : F (Q.p b)) (y : F (Q.p !b)) (c : Bool) : F (Q.p c) := by
    by_cases e : c = b
    · exact e ▸ x
    · have : c = !b := by
        cases c
        all_goals cases b
        all_goals first | rfl | exact absurd rfl e
      exact this ▸ y
  refine ⟨⟨dm, pick mine pq, sp⟩, fun act => ⟨⟨dm, pick mine pq, sp⟩, pick (fun j hj a => ?_) aq⟩⟩
  by_cases e : j = i
  · exact e ▸ act (e ▸ a)
  · exact other j hj e ▸ a

/-- The same step from a typed context `Ctx` of the kernel specs. -/
theorem TA.ofCtx (qf : QF Q) {b : Bool} {i : UInt64} (hi : i.toNat < 8) {D' : Dex} {M' : Market}
    {H' : PortfolioHeader} {L' : Leg} (c : Ctx s t Q.d Q.m (Q.p b) (legPtrAt (Q.p b) i) D' M' H' L')
    (dm : DM trOk true true (Dex.read s Q.d) D' (Market.read s Q.m) M')
    (id : (H'.magic, H'.dex) = ((PortfolioHeader.read s (Q.p b)).magic, (PortfolioHeader.read s (Q.p b)).dex))
    (move : LegMove (PortfolioHeader.read s (Q.p b)) H' (Leg.read s (legPtrAt (Q.p b) i)) L')
    (act : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0 → L'.active ≠ 0) (sp : t.stackSp.toNat ≤ s.stackSp.toNat) :
    TA Q s t := by
  have f := (qf.f b).leg hi
  obtain ⟨rfl, rfl, rfl, rfl, w⟩ := c
  exact (TR.ofSpans qf hi (w.weaken fun x hx => hx.imp (inFieldSpans_inSpan f.vd (by decide)) fun hx =>
    hx.imp (inFieldSpans_inSpan f.vm (by decide)) fun hx => hx.imp (inFieldSpans_inSpan f.vp (by decide))
      (inFieldSpans_inSpan f.vl (by decide))) dm id move sp).2 act

/-- **Field-write step.** Writes inside `SW Q b i` that keep the header identity/totals and the leg's
    activity/side/margins lift to the trade relation, given the dex and market clause. -/
theorem TA.ofW (qf : QF Q) {b : Bool} {i : UInt64} (hi : i.toNat < 8) (w : MemStackOr s t (SW Q b i))
    (dm : DM trOk true true (Dex.read s Q.d) (Dex.read t Q.d) (Market.read s Q.m) (Market.read t Q.m))
    (hh : (PortfolioHeader.read t (Q.p b)).magic = (PortfolioHeader.read s (Q.p b)).magic ∧
      (PortfolioHeader.read t (Q.p b)).dex = (PortfolioHeader.read s (Q.p b)).dex ∧
      (PortfolioHeader.read t (Q.p b)).totalLockedMm = (PortfolioHeader.read s (Q.p b)).totalLockedMm ∧
      (PortfolioHeader.read t (Q.p b)).totalMm = (PortfolioHeader.read s (Q.p b)).totalMm ∧
      (PortfolioHeader.read t (Q.p b)).totalIm = (PortfolioHeader.read s (Q.p b)).totalIm)
    (hl : (Leg.read t (legPtrAt (Q.p b) i)).active = (Leg.read s (legPtrAt (Q.p b) i)).active ∧
      (Leg.read t (legPtrAt (Q.p b) i)).side = (Leg.read s (legPtrAt (Q.p b) i)).side ∧
      (Leg.read t (legPtrAt (Q.p b) i)).lockedMm = (Leg.read s (legPtrAt (Q.p b) i)).lockedMm ∧
      (Leg.read t (legPtrAt (Q.p b) i)).cachedMm = (Leg.read s (legPtrAt (Q.p b) i)).cachedMm ∧
      (Leg.read t (legPtrAt (Q.p b) i)).cachedIm = (Leg.read s (legPtrAt (Q.p b) i)).cachedIm)
    (sp : t.stackSp.toNat ≤ s.stackSp.toNat) : TA Q s t :=
  (TR.ofSpans qf hi w dm (by rw [hh.1, hh.2.1])
    (legMove_of_fields (by rw [hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2])
      (by rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2])) sp).2
    fun a => hl.1 ▸ a

/-- Dex kept and market rewritten to `M2`. -/
theorem DM.ofEq {ok : DexOp → Prop} {bad buf : Bool} {D D' : Dex} {M M' M2 : Market} (hd : D' = D) (hm : M' = M2)
    (x : DM ok bad buf D D M M2) : DM ok bad buf D D' M M' := by
  subst hd hm
  exact x

/-- **Record-free step.** A run that leaves the bytes of the four records unchanged changes no record. -/
theorem TA.ofUnch (qf : QF Q) (ud : AccMemUnchanged s t Q.d Dex.size) (um : AccMemUnchanged s t Q.m Market.size)
    (up : ∀ b, AccMemUnchanged s t (Q.p b) PflOff.size) (sp : t.stackSp.toNat ≤ s.stackSp.toNat) : TA Q s t := by
  have pp (b : Bool) := PP.of_eq (s := s) (t := t) (p := Q.p b)
    ⟨PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid (qf.f b).vp) fun x hx =>
      up b x (legLayout.hdrSpan_sub_totalSpan hx), fun j hj =>
      Leg.read_eq_of_mem_agree ((qf.f b).leg hj).vl fun x hx =>
        up b x (legLayout.elemSpan_sub_totalSpan (qf.f b).vp hj ((legLayout_ptr _ j).symm ▸ hx))⟩
  have hd := Dex.read_eq_of_mem_agree (qf.f true).vd ud
  have hm := Market.read_eq_of_mem_agree (qf.f true).vm um
  exact ⟨⟨hd ▸ hm ▸ .refl, fun b => (pp b).1, sp⟩, fun b => (pp b).2⟩

/-- The same when no account memory is written at all. -/
theorem TA.ofMso (qf : QF Q) (w : MemStackOr s t fun _ => False) (sp : t.stackSp.toNat ≤ s.stackSp.toNat) :
    TA Q s t :=
  TA.ofUnch qf (w.accMemUnchanged (qf.f true).vd fun _ _ => id) (w.accMemUnchanged (qf.f true).vm fun _ _ => id)
    (fun b => w.accMemUnchanged (qf.f b).vp fun _ _ => id) sp

/-- **Stack-only step.** A run whose writes above the stack pointer all lie in stack memory changes no record. -/
theorem TA.ofStk (qf : QF Q) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) {W : Ptr → Prop} (f : SymFrame W s t)
    (below : ∀ x, W x → x.toNat < STACK_MEM_HI.toNat) : TA Q s t :=
  TA.ofMso qf (fun x hx => f.mem.to_memStackOr hH x fun h => hx (h.elim .inl fun hw => .inl (below x hw))) f.spLe

/-- A stack-only step appended to a `TA` run that started with the stack inside stack memory. -/
theorem TA.glue (qf : QF Q) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (a : TA Q s u)
    (f : SymFrame (fun _ => False) u t) : TA Q s t :=
  a.trans (TA.ofStk qf (Nat.le_trans a.sp hH) f fun _ => False.elim)
/-- **Leg-only step.** Writes inside leg `i` of `P b` that preserve `PflExact`. -/
theorem TR.ofLeg (qf : QF Q) {b : Bool} {i : UInt64} (hi : i.toNat < 8)
    (w : MemStackOr s t (inSpan (legPtrAt (Q.p b) i) Leg.size))
    (hEx : PflExact (PortfolioHeader.read s (Q.p b)) (legs s (Q.p b)) →
      PflExact (PortfolioHeader.read t (Q.p b)) (legs t (Q.p b)))
    (sp : t.stackSp.toNat ≤ s.stackSp.toNat) : TR Q s t ∧
      (((Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0 → (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0) →
        TA Q s t) := by
  have f := (qf.f b).leg hi
  have hd := Dex.read_eq_of_memStackOr f.vd w fun _ hx hw => not_inSpan_of_spansDisjoint f.dl hw hx
  have hm := Market.read_eq_of_memStackOr f.vm w fun _ hx hw => not_inSpan_of_spansDisjoint f.ml hw hx
  have hh := PortfolioHeader.read_eq_of_memStackOr f.vp w fun _ hx hw => not_inSpan_of_spansDisjoint f.pl hw hx
  obtain ⟨pq, aq⟩ := PP.of_eq (reads_keep (qf.f !b) w fun x hx hw =>
    not_inSpan_of_spansDisjoint (qf.pq b) hx (legLayout.elemSpan_sub_totalSpan (qf.f b).vp hi
      ((legLayout_ptr _ i).symm ▸ hw)))
  have other (j : UInt64) (hj : j.toNat < 8) (ne : j ≠ i) : Leg.read t (legPtrAt (Q.p b) j) =
      Leg.read s (legPtrAt (Q.p b) j) :=
    Leg.read_eq_of_memStackOr ((qf.f b).leg hj).vl w fun _ hx hw =>
      not_inSpan_of_spansDisjoint (legs_disj (qf.f b) hj hi ne) hw hx
  have mine : PP s t (Q.p b) := ⟨by rw [hh], hEx⟩
  have pick {F : Ptr → Prop} (x : F (Q.p b)) (y : F (Q.p !b)) (c : Bool) : F (Q.p c) := by
    by_cases e : c = b
    · exact e ▸ x
    · have : c = !b := by
        cases c
        all_goals cases b
        all_goals first | rfl | exact absurd rfl e
      exact this ▸ y
  refine ⟨⟨hd ▸ hm ▸ .refl, pick mine pq, sp⟩,
    fun act => ⟨⟨hd ▸ hm ▸ .refl, pick mine pq, sp⟩, pick (fun j hj a => ?_) aq⟩⟩
  by_cases e : j = i
  · exact e ▸ act (e ▸ a)
  · exact other j hj e ▸ a
/-- The quad with its two portfolios exchanged. -/
def Quad.flip (Q : Quad) : Quad := ⟨Q.d, Q.m, fun c => Q.p !c⟩
theorem QF.flip (qf : QF Q) : QF Q.flip :=
  ⟨fun c => qf.f !c, fun c => by simpa only [Quad.flip, Bool.not_not] using qf.pq !c⟩
theorem TR.unflip (x : TR Q.flip s t) : TR Q s t :=
  ⟨x.dm, fun c => by simpa only [Quad.flip, Bool.not_not] using x.pp !c, x.sp⟩
/-- The relation for another market of the same dex whose record the step left unchanged. -/
theorem TR.other {m : Ptr} (x : TR Q s t) (e : Market.read t m = Market.read s m) :
    TR ⟨Q.d, m, Q.p⟩ s t :=
  ⟨⟨x.dm.dex, x.dm.buckets, fun h => e ▸ h, by rw [e], .ofEq (by rw [e]), fun _ => .ofEq (by rw [e]), x.dm.dexStep⟩,
    x.pp, x.sp⟩

/-- An offset-form record bound is a span bound when the record does not wrap. -/
theorem rec_span {p x sz : Ptr} {n : Nat} (v : SpanValid p sz) (hn : n ≤ sz.toNat) (h : (x - p).toNat < n) :
    inSpan p sz x := by
  have := v.2
  have := x.toNat_lt
  rw [UInt64.toNat_sub] at h
  unfold inSpan
  omega

/-! ### Raw field writes -/
set_option hygiene false in
/-- One raw field write on `(d, m, P b, leg i)`: the frame is closed by `svm_dirty_frame`, the kept header and
    leg fields by `svm_struct_update`, and `dm` supplies the dex and market clause. -/
local macro "wr_close " b:term ", " i:term ", " hi:term " with " dm:term : tactic => `(tactic| exact TA.ofW qf
  (b := $b) (i := $i) $hi (by svm_dirty_frame : MemStackOr s _ (fun y => inSpan Q.d Dex.size y ∨
    inSpan Q.m Market.size y ∨ inSpan (Q.p $b) PortfolioHeader.size y ∨ inSpan (legPtrAt (Q.p $b) $i) Leg.size y))
  $dm ⟨by svm_struct_update, by svm_struct_update, by svm_struct_update, by svm_struct_update, by svm_struct_update⟩
  ⟨by svm_struct_update, by svm_struct_update, by svm_struct_update, by svm_struct_update, by svm_struct_update⟩
  (Nat.le_refl _))

/-- A market write that touches no field of `MktGlobalInv` and no frozen field. -/
local macro "wr_mk " f:ident : tactic => `(tactic| wr_close true, 0, (by decide) with DM.ofEq (by svm_struct_update)
  (by svm_struct_update : Market.read _ Q.m = { Market.read s Q.m with $f:ident := v })
  ⟨rfl, id, id, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩)

/-- Writing an open-interest, raw-basis, leg-count or premium field of the market. -/
theorem wr_mkt (qf : QF Q) {off : UInt64} (ok : off ∈ [Market.oiLongOff, Market.oiShortOff, Market.rawBasisLongOff,
    Market.rawBasisShortOff, Market.activeLegsOff, Market.premiumEwmaOff]) :
    TA Q s (s.writeU64 (Q.m + off) v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := (qf.f true).leg (i := 0) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | wr_mk oiLong | wr_mk oiShort | wr_mk rawBasisLong | wr_mk rawBasisShort | wr_mk activeLegs | wr_mk premiumEwma
/-- Writing a derived ADL factor that is at most `ADL_ONE`. -/
theorem wr_adl (qf : QF Q) (hv : v ≤ ADL_ONE) :
    TA Q s (s.writeU64 (Q.m + Market.adlLongOff) v) ∧ TA Q s (s.writeU64 (Q.m + Market.adlShortOff) v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := (qf.f true).leg (i := 0) (by decide)
  constructor
  · wr_close true, 0, (by decide) with DM.ofEq (by svm_struct_update)
      (by svm_struct_update : Market.read _ Q.m = { Market.read s Q.m with adlLong := v })
      ⟨rfl, id, fun i => ⟨hv, i.2⟩, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩
  · wr_close true, 0, (by decide) with DM.ofEq (by svm_struct_update)
      (by svm_struct_update : Market.read _ Q.m = { Market.read s Q.m with adlShort := v })
      ⟨rfl, id, fun i => ⟨i.1, hv, i.2.2⟩, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩
/-- Writing a portfolio's free capital. -/
theorem wr_cap (qf : QF Q) : TA Q s (s.writeU64 (Q.p b + PortfolioHeader.capitalOff) v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := (qf.f b).leg (i := 0) (by decide)
  wr_close b, 0, (by decide) with DM.ofEq (by svm_struct_update) (by svm_struct_update) .refl
/-- Writing a leg's raw basis or entry index. -/
theorem wr_leg (qf : QF Q) {i : UInt64} (hi : i < MAX_LEGS) :
    TA Q s (s.writeU64 (legPtrAt (Q.p b) i + Leg.rawBasisOff) v) ∧
    TA Q s (s.writeU64 (legPtrAt (Q.p b) i + Leg.entryKOff) v) := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := (qf.f b).leg hi'
  constructor
  all_goals wr_close b, i, hi' with DM.ofEq (by svm_struct_update) (by svm_struct_update) .refl

/-! ### The chain tactic -/
open Lean Elab Tactic in
/-- One `ta_chain` step for a goal `TA Q u (x.writeU64 (base + off) v)` (or `writeU8`): peel the write with the
    lemma selected by reading `base` and `off` syntactically, so no address is ever unified against another. -/
elab "ta_wr" : tactic => withMainContext do
  let post := (← instantiateMVars (← getMainTarget)).consumeMData.appArg!
  unless post.isAppOf ``SvmState.writeU64 || post.isAppOf ``SvmState.writeU8 do throwError "ta_wr: not a write"
  let addr := post.getArg! 1
  let (base, off) := (addr.getArg! 4, (addr.getArg! 5).getAppFn.constName?)
  let tac ← if base.isAppOf ``Quad.m then
      if off == some ``Market.adlLongOff then `(tactic| refine TA.trans ?_ (wr_adl ‹QF _› ‹_ ≤ ADL_ONE›).1)
      else if off == some ``Market.adlShortOff then `(tactic| refine TA.trans ?_ (wr_adl ‹QF _› ‹_ ≤ ADL_ONE›).2)
      else `(tactic| refine TA.trans ?_ (wr_mkt ‹QF _› (by decide)))
    else if base.isAppOf ``Quad.p then `(tactic| refine TA.trans ?_ (wr_cap ‹QF _›))
    else if off == some ``Leg.rawBasisOff then `(tactic| refine TA.trans ?_ (wr_leg ‹QF _› ‹_ < MAX_LEGS›).1)
    else `(tactic| refine TA.trans ?_ (wr_leg ‹QF _› ‹_ < MAX_LEGS›).2)
  evalTactic tac

/-- Close `TA Q u x`: follow the kernel steps and raw field writes recorded in the context back to `u`. -/
macro "ta_chain" : tactic => `(tactic| (
  show TA _ _ _
  subst_vars
  repeat first
    | with_reducible exact TA.refl
    | with_reducible refine TA.trans ?_ (by assumption)
    | ta_wr
    | with_reducible refine TA.glue ‹QF _› ‹_ ≤ STACK_MEM_HI.toNat› ?_ ‹SymFrame (fun _ => False) _ _›))

/-! ### Kernel rules -/
/-- `syncLegMargins` on an active leg moves lock & cached margins with header totals and zeroes flat legs. -/
theorem sync_rule {i cur : UInt64} (qf : QF Q) (hi : i < MAX_LEGS)
    (act : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hr : 64 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : syncLegMargins Q.m (Q.p b) i cur s = .ok () t) :
    SymFrame (Rec (Q.p b) 976) s t ∧ StackStep s t 64 ∧ TA Q s t := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨f, st⟩ := syncLegMargins_foot hi hr h
  obtain ⟨newMm, newIm, hNm, hNi, c, lk, hMt, hIt, -⟩ :=
    syncLegMargins_spec (qf.f b) hi' cur s t rfl rfl rfl rfl ⟨by omega, hH⟩ h
  exact ⟨f, st, TA.ofCtx qf hi' c .refl rfl (legMove_of_sync act hNm hNi lk.2 hMt hIt) (fun a => a) st.2⟩

/-- `settleAndRefreshLeg` without bankruptcy write-off, on an active leg (also keeps `Dex.totalRewards`). -/
theorem settle_rule {i cur r : UInt64} (qf : QF Q) (hi : i < MAX_LEGS)
    (act : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hr : 96 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : settleAndRefreshLeg Q.d Q.m (Q.p b) i cur false s = .ok r t) :
    SymFrame (CoreW SolventW Q.d Q.m (Q.p b)) s t ∧ StackStep s t 96 ∧ TA Q s t ∧
      (Dex.read t Q.d).totalRewards = (Dex.read s Q.d).totalRewards := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨f, st⟩ := settleAndRefreshLeg_foot (ab := false) hi hr h
  obtain ⟨D', M', H', L', c, dm, id, a, lock⟩ := settle_dm (ok := fun k => k = .pnl ∨ k = .loser)
    (qf.f b) hi' Ctx.init act ⟨by omega, hH⟩ h (fun _ => rfl) (.inr rfl) (.inl rfl) (.inr rfl) nofun
  exact ⟨f, st, TA.ofCtx qf hi' c (dm.mono fun _ hk => hk.imp_right .inl) id lock (fun _ => a ▸ act) st.2,
    c.rd ▸ dexTrace_rewards_eq dm.dexStep⟩

/-- `debitLegRaw` on an active leg: raw basis, side and leg count, then a margin sync. -/
theorem debit_rule {i sub cur : UInt64} (qf : QF Q) (hi : i < MAX_LEGS)
    (act : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hr : 64 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : debitLegRaw Q.m (Q.p b) i sub cur s = .ok () t) :
    SymFrame (fun x => SolventW Q.m x ∨ Rec (Q.p b) 976 x) s t ∧ StackStep s t 64 ∧ TA Q s t := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨fr, st⟩ := debitLegRaw_foot hi hr h
  refine ⟨fr, st, ?_⟩
  have f := (qf.f b).leg hi'
  have c : Ctx s s Q.d Q.m (Q.p b) (legPtrAt (Q.p b) i) (Dex.read s Q.d) (Market.read s Q.m)
      (PortfolioHeader.read s (Q.p b)) (Leg.read s (legPtrAt (Q.p b) i)) := Ctx.init
  unfold debitLegRaw at h
  iterate 2 ctx_peel_step h
  have e1 := storeU64_sp hk
  split at h
  case' isTrue =>
    ctx_peel_step h
    have e1 := (storeU8_sp hk).trans e1
    ctx_peel_step h
    have e1 := (kSubU64At_sp hk).trans e1
  all_goals
    obtain ⟨newMm, newIm, hNm, hNi, c2, lf, hMt, hIt, -⟩ :=
      syncLegMargins_spec (qf.f b) hi' cur _ _ c.rd c.rm c.rh c.rl ⟨e1 ▸ (by omega), e1 ▸ hH⟩ h
    exact TA.ofCtx qf hi' (c.trans c2) ⟨rfl, id, id, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩ rfl
      (legMove_of_sync act hNm hNi lf.2 hMt hIt) (fun a => a) st.2

/-- `creditLegRaw` on an active leg: side, entry index, leg count and raw basis, then a margin sync. -/
theorem credit_rule {i add cur : UInt64} {sd : UInt8} (qf : QF Q) (hi : i < MAX_LEGS)
    (act : (Leg.read s (legPtrAt (Q.p b) i)).active ≠ 0) (hr : 64 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : creditLegRaw Q.m (Q.p b) i sd add cur s = .ok () t) :
    SymFrame (fun x => SolventW Q.m x ∨ Rec (Q.p b) 976 x) s t ∧ StackStep s t 64 ∧ TA Q s t := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨fr, st⟩ := creditLegRaw_foot hi hr h
  refine ⟨fr, st, ?_⟩
  have f := (qf.f b).leg hi'
  have c : Ctx s s Q.d Q.m (Q.p b) (legPtrAt (Q.p b) i) (Dex.read s Q.d) (Market.read s Q.m)
      (PortfolioHeader.read s (Q.p b)) (Leg.read s (legPtrAt (Q.p b) i)) := Ctx.init
  unfold creditLegRaw at h
  ctx_peel_step h
  have e1 : s.stackSp = s.stackSp := rfl
  split at h
  case' isTrue =>
    ctx_peel_step h
    have e1 := (storeU8_sp hk).trans e1
    ctx_peel_step h
    ctx_peel_step h
    have e1 := (storeU64_sp hk).trans e1
    ctx_peel_step h
    have e1 := (kAddU64AtErr_sp hk).trans e1
  all_goals
    ctx_peel_step h
    have e1 := (kAddU64AtErr_sp hk).trans e1
    obtain ⟨newMm, newIm, hNm, hNi, c2, lf, hMt, hIt, -⟩ :=
      syncLegMargins_spec (qf.f b) hi' cur _ _ c.rd c.rm c.rh c.rl ⟨e1 ▸ (by omega), e1 ▸ hH⟩ h
    exact TA.ofCtx qf hi' (c.trans c2) ⟨rfl, id, id, rfl, .ofEq rfl, fun _ => .ofEq rfl, .refl _⟩ rfl
      (legMove_of_sync act hNm hNi lf.2 hMt hIt) (fun a => a) st.2

/-- `getClockSlot` with the stack bound of its post-state, from which later activity chains start. -/
theorem clock_rule {r : UInt64} (hr : 40 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : getClockSlot s = .ok r t) : SymFrame (fun _ => False) s t ∧ StackStep s t 40 ∧
      t.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
  have x := getClockSlot_foot hr h
  ⟨x.1, x.2, Nat.le_trans x.2.2 hH⟩

/-- `findOrAllocLegSlot` returns an active leg, and a freshly allocated leg carries no lock. -/
theorem alloc_rule {key mid i : UInt64} (qf : QF Q) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : findOrAllocLegSlot (Q.p b) key mid s = .ok i t) : i < MAX_LEGS ∧ SymFrame (Rec (Q.p b) 976) s t ∧
      StackStep s t 0 ∧ TA Q s t ∧ (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0 ∧
      t.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
  obtain ⟨hi, fr, st⟩ := findOrAllocLegSlot_foot h
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  suffices core : TA Q s t ∧ (Leg.read t (legPtrAt (Q.p b) i)).active ≠ 0 from
    ⟨hi, fr, st, core.1, core.2, Nat.le_trans st.2 hH⟩
  obtain ⟨_, _, _, vl, _, _, _, _, _, _⟩ := (qf.f b).leg hi'
  unfold findOrAllocLegSlot at h
  svm_symexec +split h using [findLegLoop_spec, findEmptySlotLoop_spec]
  · subst_vars
    exact ⟨TA.refl, FirstRes.active hfindLegLoop_1 hc⟩
  · subst empty s₂ s₁
    have w : MemStackOr s t (inSpan (legPtrAt (Q.p b) i) Leg.size) :=
      (hframe.mem.to_memStackOr hH).weaken (by svm_wall_sub)
    have a1 : (Leg.read t (legPtrAt (Q.p b) i)).active = 1 := by svm_struct_update
    have l0 : (Leg.read t (legPtrAt (Q.p b) i)).lockedMm = 0 := by svm_struct_update
    have mm0 : (Leg.read t (legPtrAt (Q.p b) i)).cachedMm = 0 := by svm_struct_update
    have im0 : (Leg.read t (legPtrAt (Q.p b) i)).cachedIm = 0 := by svm_struct_update
    have a0 : (Leg.read s (legPtrAt (Q.p b) i)).active = 0 := by grind [FirstRes]
    have f := (qf.f b).leg hi'
    have hh := PortfolioHeader.read_eq_of_memStackOr f.vp w fun _ hx hw => not_inSpan_of_spansDisjoint f.pl hw hx
    have hEx : PflExact (PortfolioHeader.read s (Q.p b)) (legs s (Q.p b)) →
        PflExact (PortfolioHeader.read t (Q.p b)) (legs t (Q.p b)) := fun h0 => by
      rw [hh]
      refine pflExact_move hi' (fun j hj hne => Leg.read_eq_of_memStackOr ((qf.f b).leg (Specs.ofNat_lt8 hj)).vl w
        fun _ hx hw => not_inSpan_of_spansDisjoint (legs_disj (qf.f b) (Specs.ofNat_lt8 hj) hi'
          (Specs.ofNat_ne hj hne)) hw hx) ?_ h0
      simp only [legs, UInt64.ofNat_toNat]
      exact ⟨fun _ => by simp [legVal, a1, l0, a0], fun _ => by simp [legVal, a1, mm0, a0],
        fun _ => by simp [legVal, a1, im0, a0], fun _ _ => ⟨mm0, im0, l0⟩⟩
    exact ⟨(TR.ofLeg qf hi' w hEx st.2).2 fun _ => by simp [a1], by simp [a1]⟩

/-- `freeLegIfEmpty` only zeroes a flat leg (which has zero margins by `PflExact`). Activity is NOT kept. -/
theorem free_rule {i : UInt64} (qf : QF Q) (hi : i < MAX_LEGS) (h : freeLegIfEmpty (Q.p b) i s = .ok () t) :
    SymFrame (Rec (Q.p b) 976) s t ∧ StackStep s t 0 ∧ TR Q s t := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  obtain ⟨f, st⟩ := freeLegIfEmpty_foot hi h
  obtain ⟨w, -, -, -, fl⟩ := free_tail (qf.f b) hi' h
  exact ⟨f, st, (TR.ofLeg qf hi' w fl st.2).1⟩

/-- `creditTradeFee` moves the fee from the capital bucket to the rewards bucket. -/
theorem fee_rule {fee : UInt64} (qf : QF Q) (h : creditTradeFee Q.d Q.m fee s = .ok () t) :
    SymFrame (DMW SolventW Q.d Q.m) s t ∧ StackStep s t 0 ∧ TA Q s t := by
  have f := (qf.f true).leg (i := 0) (by decide)
  have c := Ctx.init (s := s) (d := Q.d) (m := Q.m) (p := Q.p true) (lp := legPtrAt (Q.p true) 0)
  obtain ⟨fr, st⟩ := creditTradeFee_foot h
  unfold creditTradeFee at h
  ctx_peel h
  fin
  have hRew : (Dex.read s Q.d).totalRewards.toNat + fee.toNat < 2 ^ 64 := by assumption
  have hCapN : fee.toNat ≤ (Dex.read s Q.d).totalCapital.toNat := by assumption
  refine ⟨fr, st, TA.ofCtx qf (by decide) c ⟨rfl, fun hb => by
    dsimp only [DexBucketsConserved] at *
    rw [MathAuto.toNat_sub_eq hCapN, MathAuto.toNat_add_eq hRew]
    omega, id, rfl, .ofEq rfl, fun _ => .ofEq rfl, ?_⟩ rfl (legMove_of_fields rfl rfl) id st.2⟩
  by_cases hf : 0 < fee.toNat
  · exact Star.single ⟨.fee, .inr (.inr rfl), DexStep.chargeFee fee hf (UInt64.le_iff_toNat_le.mpr hCapN) hRew⟩
  · have h0 : fee = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos hf)
    subst h0
    simp only [UInt64.sub_zero, UInt64.add_zero]
    exact .refl _

/-- `updatePremiumEwma` writes at most the premium field of the market. -/
theorem premium_rule {qty px mk oi : UInt64} (qf : QF Q) (h : updatePremiumEwma Q.m qty px mk oi s = .ok () t) :
    SymFrame (SolventW Q.m) s t ∧ StackStep s t 0 ∧ TA Q s t := by
  refine ⟨(updatePremiumEwma_foot h).1, (updatePremiumEwma_foot h).2, ?_⟩
  unfold updatePremiumEwma at h
  svm_symexec +split h
  all_goals ta_chain

/-- `applyExecSpread` moves free capital between the two portfolios. -/
theorem spread_rule {qty px : UInt64} {c : Bool} (qf : QF Q) (hr : 16 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : applyExecSpread Q.m (Q.p b) (Q.p !b) qty px c s = .ok () t) :
    SymFrame (fun x => Rec (Q.p b) 976 x ∨ Rec (Q.p !b) 976 x) s t ∧ StackStep s t 16 ∧ TA Q s t := by
  refine ⟨(applyExecSpread_foot hr h).1, (applyExecSpread_foot hr h).2, ?_⟩
  unfold applyExecSpread at h
  svm_symexec +split h
  all_goals ta_chain

/-- `bilateralReduceCore` on two active legs: market totals, derived ADL factors and two leg debits. -/
theorem bilat_rule {i j qty rl rs cur : UInt64} {rq : Bool} (qf : QF Q) (hi : i < MAX_LEGS) (hj : j < MAX_LEGS)
    (ai : (Leg.read s (legPtrAt (Q.p true) i)).active ≠ 0) (aj : (Leg.read s (legPtrAt (Q.p false) j)).active ≠ 0)
    (hr : 160 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : bilateralReduceCore Q.m (Q.p true) (Q.p false) i j qty rl rs cur rq s = .ok () t) :
    SymFrame (fun x => SolventW Q.m x ∨ Rec (Q.p true) 976 x ∨ Rec (Q.p false) 976 x) s t ∧ StackStep s t 160 ∧
      TA Q s t := by
  refine ⟨(bilateralReduceCore_foot hi hj hr h).1, (bilateralReduceCore_foot hi hj hr h).2, ?_⟩
  unfold bilateralReduceCore at h
  svm_symexec +split h using [deriveAdl_frame, legCloseCap_foot, debit_rule]
  all_goals first
    | ta_chain
    | with_reducible exact TA.at ai (by ta_chain) hi
    | with_reducible exact TA.at aj (by ta_chain) hj

/-! ### The two bilateral kernels -/
/-- Close `TR Q s t` after an engine run: peel the trailing leg releases, then chain the rest. -/
local macro "tr_done" : tactic => `(tactic| (
  repeat with_reducible refine TR.trans ?_ (by assumption)
  exact TA.toTR (by ta_chain)))

/-- Close an activity side goal: a leg found or allocated earlier is still active. -/
local macro "act_done" : tactic => `(tactic| first
  | with_reducible exact TA.at (by assumption) (by ta_chain) (by assumption)
  | with_reducible exact TA.at (FirstRes.active (by assumption) (by assumption)) (by ta_chain) (by assumption))

set_option hygiene false in
/-- Run `tradeCore` in the mode fixed by `hm` and close every branch. -/
local macro "mode_run" : tactic => `(tactic| (
  unfold tradeCore at h
  svm_symexec +split h using [clock_rule, checkOracleFresh, findLegLoop_spec, alloc_rule, settle_rule, spread_rule,
    postAdlRawAddU64_foot, deriveAdl_frame, legCloseCap_foot, computeMarginReq_foot, fee_rule, premium_rule,
    credit_rule, debit_rule, requirePortfolioIm_foot, sideCapAndRedU64_foot, bilat_rule, free_rule]
  all_goals first
    | tr_done
    | act_done
    | with_reducible exact TA.at (FirstRes.active hfindLegLoop_1 hreq_2.1) (by ta_chain) hreq_2.1
    | with_reducible exact TA.at (FirstRes.active hfindLegLoop_1_1 hreq_2.2) (by ta_chain) hreq_2.2))

private theorem tradeCore_m0 (qf : QF Q) (hr : 2048 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm : s.readU8 (a + TradeArgs.modeOff) = 0)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by mode_run
private theorem tradeCore_m1 (qf : QF Q) (hr : 2048 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm : s.readU8 (a + TradeArgs.modeOff) = 1)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by mode_run
private theorem tradeCore_m2 (qf : QF Q) (hr : 2048 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm : s.readU8 (a + TradeArgs.modeOff) = 2)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by mode_run
private theorem tradeCore_m3 (qf : QF Q) (hr : 2048 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hm : s.readU8 (a + TradeArgs.modeOff) = 3)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by mode_run

/-- `tradeCore` on `(P true, P false)`, every mode. -/
theorem tradeCore_tf (qf : QF Q) (hr : 2048 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by
  by_cases h0 : s.readU8 (a + TradeArgs.modeOff) = 0
  · exact tradeCore_m0 qf hr hH h0 h
  by_cases h1 : s.readU8 (a + TradeArgs.modeOff) = 1
  · exact tradeCore_m1 qf hr hH h1 h
  by_cases h2 : s.readU8 (a + TradeArgs.modeOff) = 2
  · exact tradeCore_m2 qf hr hH h2 h
  by_cases h3 : s.readU8 (a + TradeArgs.modeOff) = 3
  · exact tradeCore_m3 qf hr hH h3 h
  unfold tradeCore at h
  svm_symexec h using [getClockSlot_foot]
  cases h

/-- **`tradeCore` keeps the trade relation**, in every mode and for either order of the two portfolios. -/
theorem tradeCore_pres (qf : QF Q) (b : Bool) (hr : 2048 ≤ s.stackSp.toNat)
    (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : tradeCore Q.d Q.m (Q.p b) (Q.p !b) a s = .ok () t) :
    TR Q s t := by
  cases b
  · exact (tradeCore_tf qf.flip hr hH h).unflip
  · exact tradeCore_tf qf hr hH h

set_option hygiene false in
/-- One stage of `tradeNettedCore` after an engine run from `u`: the stack-only prefix keeps every record, then
    either the run ended, or the next `tradeCore` call is peeled and the accumulated relation `acc` extended. -/
local macro "net_step" : tactic => `(tactic| first
  | exact (show t = _ from by assumption) ▸ acc
  | (simp only [StackStep, show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at hstack
     have seg := (TA.ofStk qf bu hframe (by foot_sub [UInt64.toNat_sub _ subArgs])).toTR
     first
       | exact acc.trans seg
       | exact (acc.trans seg).trans (tradeCore_pres qf _ (by omega) (by omega) h)
       | (obtain ⟨_, v, hT, h⟩ := (bind_ok_iff ..).mp h
          have stT := (tradeCore_foot (by omega) hT).2
          simp only [StackStep] at stT
          replace acc := (acc.trans seg).trans (tradeCore_pres qf _ (by omega) (by omega) hT)
          replace bu : v.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
          clear hframe)))

/-- **`tradeNettedCore` keeps the trade relation**: up to three `tradeCore` calls on a staged argument buffer. -/
theorem tradeNettedCore_pres (qf : QF Q) (hr : 6400 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore Q.d Q.m (Q.p true) (Q.p false) a s = .ok () t) : TR Q s t := by
  have acc : TR Q s s := .refl
  have bu := hH
  unfold tradeNettedCore at h
  svm_symexec +split h using [legCloseCapU64_foot]
  all_goals
    have := hF₁.spLe
    have := hF₂.spLe
    have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    have top : subArgs.toNat + 40 ≤ STACK_MEM_HI.toNat := by
      rw [show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at halloc
      omega
    net_step
  all_goals
    svm_symexec +split h using [legCloseCapU64_foot]
  all_goals net_step
  all_goals
    svm_symexec +split h
  all_goals net_step

/-- Any successful `tradeCore` run starts on a non-`RESOLVED` market. -/
theorem tradeCore_live {d m p q a : Ptr} {s t : SvmState}
    (h : tradeCore d m p q a s = .ok () t) : (Market.read s m).status ≠ STATUS_RESOLVED := by
  intro hr
  unfold tradeCore at h
  svm_peel_branches h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, h⟩ := (bind_ok_iff ..).mp h
  svm_peel_branches h
  all_goals exact absurd (by simpa [hr] using hreq_1) (by decide)

/-- Any successful `tradeNettedCore` run starts on a non-`RESOLVED` market. -/
theorem tradeNettedCore_live {d m p q a : Ptr} {s t : SvmState} (vm : SpanValid m Market.size)
    (hr : 6400 ≤ s.stackSp.toNat) (hH : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : tradeNettedCore d m p q a s = .ok () t) : (Market.read s m).status ≠ STATUS_RESOLVED := by
  have noPure {x y : UInt64} (hx : x > 0) (hz : ¬(if x < y then x else y) > 0)
      (hd : ¬(x - if x < y then x else y) > 0) : False := by
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte] at hz
      exact hz hx
    · simp only [hxy, ↓reduceIte] at hz hd
      have hy0 : y = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun p => hz (UInt64.lt_iff_toNat_lt.mpr p))
      rw [hy0, UInt64.sub_zero] at hd
      exact hd hx
  have read_stk {W : Ptr → Prop} {u v : SvmState} (f : SymFrame W u v)
      (hu : u.stackSp.toNat ≤ STACK_MEM_HI.toNat) (below : ∀ x, W x → x.toNat < STACK_MEM_HI.toNat) :
      Market.read v m = Market.read u m :=
    Market.read_eq_of_memStackOr vm (f.mem.to_memStackOr hu) fun x hx hw => by
      have := vm.1
      have := hx.1
      have := below x hw
      omega
  unfold tradeNettedCore at h
  svm_symexec +split h using [legCloseCapU64_foot]
  all_goals
    have := hF₁.spLe
    have := hF₂.spLe
    have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
    rw [show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at halloc
    simp only [StackStep, show (TradeArgs.size + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 from rfl] at hstack
    have kMem := read_stk hframe hH (by foot_sub [UInt64.toNat_sub _ subArgs])
    first
      | exact (noPure hreq hc hc_1).elim
      | (obtain ⟨_, _, hT, -⟩ := (bind_ok_iff ..).mp h
         exact kMem ▸ tradeCore_live hT)
      | (svm_symexec +split h using [legCloseCapU64_foot]
         all_goals first
           | exact absurd hc_1 (by assumption)
           | (have k2 := read_stk hframe (by omega) (by foot_sub [UInt64.toNat_sub _ subArgs])
              first | exact fun e => tradeCore_live h (k2 ▸ kMem ▸ e)
                    | (obtain ⟨_, _, hT, -⟩ := (bind_ok_iff ..).mp h
                       exact fun e => tradeCore_live hT (k2 ▸ kMem ▸ e)))
           | (svm_symexec +split h
              all_goals first
                | exact absurd (by assumption : _ > 0) (by assumption)
                | (have k2 := read_stk hframe (by omega) (by foot_sub [UInt64.toNat_sub _ subArgs])
                   exact fun e => tradeCore_live h (k2 ▸ kMem ▸ e))))

/-! ### Opcode 11 -/
section Commit
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}

/-- **Four-record commit lift.** On an `n`-slot bundle with the dex in slot 0, the market in slot 1 and
    portfolios in slots `iL` and `iS`: if the run writes only stack memory and the data of those four slots and
    the typed post-state satisfies the trade relation against the serialized pre-state, the committed chain
    satisfies `StepFacts`. -/
theorem quadStep_of_slots {sPost : SvmState} (hInv : w.Inv c)
    (funded : ExitViewAuto.ExistingFunded c metas) {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}
    (h2 : 2 ≤ n) {iL iS : Fin n} (nd : ∀ i : Fin n, i.val ∈ [0, 1, iL.val, iS.val] → b.nonDup i = true)
    (wr : ∀ i : Fin n, i.val ∈ [0, 1, iL.val, iS.val] → metaIsWritable metas (b.key i) = true) {d m p q : ChainAcct}
    (hd : c.accts (b.key ⟨0, by omega⟩) = some d) (hm : c.accts (b.key ⟨1, by omega⟩) = some m)
    (hp : c.accts (b.key iL) = some p) (hq : c.accts (b.key iS) = some q) (isD : IsDexAcct w.progId d)
    (isM : IsMktAcct w.progId m) (isP : IsPflAcct w.progId p) (isQ : IsPflAcct w.progId q)
    (frame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, iL.val, iS.val]))
    {ok : DexOp → Prop} (hOk : ∀ k, (k = .pnl ∨ k = .loser ∨
      (k = .fee ∧ (Dex.read sPost (b.dataPtr 0)).totalRewards ≠ (Dex.read b.sPre (b.dataPtr 0)).totalRewards)) →
      ok k)
    (post : TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr iL.val) (b.dataPtr iS.val)⟩ b.sPre sPost)
    (hLive : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED) :
    StepBoth (DexBucketsRel ok) InsRel w (keptOf true true true) o c (commitTx c metas signers sPost) := by
  have rb (i : Fin n) (hi : i.val ∈ [0, 1, iL.val, iS.val])
      {a} (old : c.accts (b.key i) = some a) : TxCommitFrame.SlotReadback b sPost i :=
    (TxCommitFrame.readback_of_header ⟨nd i hi, wr i hi⟩ (funded.slot (wr i hi) old)
      (hdr_clean frame (nd i hi))).1
  have m0 : (⟨0, by omega⟩ : Fin n).val ∈ [0, 1, iL.val, iS.val] := by simp
  have dm : DM ok true true (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) := by
    have base := post.dm
    by_cases hRw : (Dex.read sPost (b.dataPtr 0)).totalRewards = (Dex.read b.sPre (b.dataPtr 0)).totalRewards
    · exact ⟨base.dex, base.buckets, base.mktInv, base.mkt, base.ins, base.bufRel,
        (dexTrace_noFee_of_rewardsEq base.dexStep hRw).mono fun _ hk => hOk _ (hk.imp_right .inl)⟩
    · exact base.mono fun _ hk => hOk _ (hk.imp_right (·.imp_right fun hf => ⟨hf, hRw⟩))
  refine commit_slots (fun _ => .refl) hInv (nd _ m0) hd isD (rb _ m0 hd) dm (funded.dataCreditFrame frame ?_)
  intro i hi
  have read {a} (old : c.accts (b.key i) = some a) := rb i hi old
  have canon := nd i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | h | h | h
  · exact .inl (congrArg b.key (Fin.ext h))
  · obtain rfl : i = ⟨1, h2⟩ := Fin.ext h
    exact .inr (.market hInv canon hm isM (read hm) dm dm.ins (dm.bufRel hLive))
  · obtain rfl : i = iL := Fin.ext h
    exact .inr (.portfolio hInv canon hp isP (read hp) (post.pp true))
  · obtain rfl : i = iS := Fin.ext h
    exact .inr (.portfolio hInv canon hq isQ (read hq) (post.pp false))
end Commit

/-- Bilateral trade authorization (`Op 11`): distinct long/short portfolios, each signed by its owner. -/
def TradeAuth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) : Prop :=
  slotKey ms 2 ≠ slotKey ms 4 ∧
  (∃ pL, c.accts (slotKey ms 2) = some pL ∧ IsPflAcct w.progId pL ∧
    (pflOf pL).owner = slotKey ms 3 ∧ slotKey ms 3 ∈ sg) ∧
  (∃ pS, c.accts (slotKey ms 4) = some pS ∧ IsPflAcct w.progId pS ∧
    (pflOf pS).owner = slotKey ms 5 ∧ slotKey ms 5 ∈ sg)

private theorem resolveDup_of_mem {a p q : Ptr} {i : UInt8} {e : UInt64} {s1 s2 : SvmState}
    (hm : ∀ x, s1.mem x = s2.mem x) (h : AccountView.resolveDup a i p e s1 = .ok q s1) :
    AccountView.resolveDup a i p e s2 = .ok q s2 := by
  unfold AccountView.resolveDup at h ⊢
  obtain ⟨v, t1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (rawLoadU8_ok_iff ..).mp h1
  rw [show t1.readU8 a = s2.readU8 a from hm a] at h2
  refine (bind_ok_iff ..).mpr ⟨s2.readU8 a, s2, (rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  by_cases hc : (s2.readU8 a == ABI.nonDupMarker) = true
  · rw [ite_eq_left hc] at h2 ⊢
    exact (pure_ok_iff ..).mpr ⟨((pure_ok_iff ..).mp h2).1, rfl⟩
  · rw [ite_eq_right hc] at h2 ⊢
    obtain ⟨_, _, hr, hp⟩ := (bind_ok_iff ..).mp h2
    exact (bind_ok_iff ..).mpr ⟨(), s2, (require_ok_iff ..).mpr ⟨((require_ok_iff ..).mp hr).1, rfl⟩,
      (pure_ok_iff ..).mpr ⟨((pure_ok_iff ..).mp hp).1, rfl⟩⟩

private theorem pfl_owner_of_slot {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {hCpi : VerifyCpiHandler} (b : TxSlotBundle c ms sg ix pid 6) {i j : Fin 6}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {p : ChainAcct} (hp : c.accts (b.key i) = some p)
    (sp : p.data.size = PflOff.size.toNat)
    (hown : readPubkey (b.sPreCpi hCpi) (b.dataPtr i.val + PortfolioHeader.ownerOff) =
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr j.val))) : (pflOf p).owner = b.key j := by
  have hown' := (b.sPreCpi_readPubkey hCpi _).symm.trans (hown.trans (b.sPreCpi_readPubkey hCpi _))
  have hAc : b.acct i = p := by rw [TxSlotBundle.acct, Chain.acctOrEmpty, hp]
  have oP := congrArg PortfolioHeader.owner (PortfolioHeader.readBytes_eq_read_pre b ni
    (hAc ▸ Nat.le_trans (by decide) (Nat.le_of_eq sp.symm)))
  rw [hAc] at oP
  exact oP.trans (hown'.trans (b.lift_read_keyPtr nj))

private theorem trade_auth_of_checks {w : TypedWorld} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix) (h6 : 6 ≤ ms.length)
    (b : TxSlotBundle c ms sg ix w.progId 6) (hbEq : b = mkCanonBundle (progId := w.progId) hB h6)
    (n2 : b.nonDup 2 = true) (n3 : b.nonDup 3 = true) (n4 : b.nonDup 4 = true) {p q : ChainAcct}
    (hp : c.accts (b.key 2) = some p) (hq : c.accts (b.key 4) = some q)
    (op : p.owner = w.progId) (sp : p.data.size = PflOff.size.toNat) (mp : byteArrayReadU32 p.data 0 = MAGIC_PORTFOLIO)
    (oq : q.owner = w.progId) (sq : q.data.size = PflOff.size.toNat) (mq : byteArrayReadU32 q.data 0 = MAGIC_PORTFOLIO)
    (hne : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 2)) ≠
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 4)))
    (hsigL : (b.sPreCpi hCpi).readU8 (b.slotPtr 3 + ABI.accIsSignerOffset) ≠ 0)
    (hownL : readPubkey (b.sPreCpi hCpi) (b.dataPtr 2 + PortfolioHeader.ownerOff) =
      readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 3)))
    {x : AccountView}
    (hres : AccountView.resolveDup (b.slotPtr 5) 3 (b.slotPtr 3) PErr.aliasedAccounts (b.sPreCpi hCpi) =
      .ok x (b.sPreCpi hCpi))
    (hsigS : (b.sPreCpi hCpi).readU8 (x + ABI.accIsSignerOffset) ≠ 0)
    (hownS : readPubkey (b.sPreCpi hCpi) (b.dataPtr 4 + PortfolioHeader.ownerOff) =
      readPubkey (b.sPreCpi hCpi) x.keyPtr) : TradeAuth w c ms sg := by
  have hMem : ∀ y, (b.sPreCpi hCpi).mem y = b.sPre.mem y := congrFun (b.sPreCpi_mem hCpi)
  obtain ⟨_, idxS, -, hEqS, ndS, kEqS⟩ :=
    LeanSVM.Verify.lift_resolveDup_canon hB (k := 6) h6 ⟨5, by decide⟩ ⟨3, by decide⟩
      (hbEq ▸ resolveDup_of_mem hMem hres)
  rw [← hbEq] at hEqS ndS kEqS
  rw [hEqS] at hsigS hownS
  have sig (j : Fin 6) (nj : b.nonDup j = true)
      (hs : (b.sPreCpi hCpi).readU8 (b.slotPtr j.val + ABI.accIsSignerOffset) ≠ 0) : b.key j ∈ sg :=
    (b.slot_info nj).2.2.2.2.2.2.2.1.mp (by simpa only [SvmState.readU8, hMem] using hs)
  have hNe : b.key 2 ≠ b.key 4 := fun e => hne (by
    have k2 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 := b.lift_read_keyPtr (i := 2) n2
    have k4 : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)) = b.key 4 := b.lift_read_keyPtr (i := 4) n4
    rw [b.sPreCpi_readPubkey hCpi, b.sPreCpi_readPubkey hCpi, k2, k4, e])
  have s2 : slotKey ms 2 = b.key 2 := slotKey_eq b (i := 2)
  have s3 : slotKey ms 3 = b.key 3 := slotKey_eq b (i := 3)
  have s4 : slotKey ms 4 = b.key 4 := slotKey_eq b (i := 4)
  have s5 : slotKey ms 5 = b.key 5 := slotKey_eq b (i := 5)
  unfold TradeAuth
  rw [s2, s3, s4, s5]
  exact ⟨hNe, ⟨p, hp, ⟨op, sp.trans (by decide), mp⟩, pfl_owner_of_slot b n2 n3 hp sp hownL, sig 3 n3 hsigL⟩,
    ⟨q, hq, ⟨oq, sq.trans (by decide), mq⟩, (pfl_owner_of_slot b n4 ndS hq sq hownS).trans kEqS,
      kEqS ▸ sig idxS ndS hsigS⟩⟩

private theorem trade_both_and_auth (w : TypedWorld)
    {c metas signers ix hCpi sPost} (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (funded : ExitViewAuto.ExistingFunded c metas)
    (run : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    StepBoth (DexBucketsRel (opDexOk ix .trade)) InsRel w (keptOf true true true) .trade c
      (commitTx c metas signers sPost) ∧ TradeAuth w c metas signers := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi hB
  unfold handleTrade at run
  simp only [TradePrefixAccs.unpack, bind_assoc, pure_bind] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hv.parse6_ok hParse
  dsimp only at run
  let b : TxSlotBundle c metas signers ix w.progId 6 :=
    mkCanonBundle (progId := w.progId) hB (txAccSpecs_length .. ▸ h6)
  svm_symexec run
  have ndOf {k : Nat} (hk : k < 6) {u : SvmState} (m : requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)
      PErr.aliasedAccounts (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () u) :
      b.nonDup ⟨k, hk⟩ = true := by
    have e := nonDup_of_marker_on_validInput hv (k := k) (by omega) ((AccountView.requireNonDup_ok_iff ..).mp m).1
    exact (congrArg (!·) e).trans rfl
  have nd : ∀ i : Fin 6, i.val ≠ 3 → i.val ≠ 5 → b.nonDup i = true := fun i h3 h5 => by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | i, h⟩
    all_goals first
      | exact ndOf _ hrequireNonDup | exact ndOf _ hrequireNonDup_1
      | exact ndOf _ hrequireNonDup_2 | exact ndOf _ hrequireNonDup_4
      | exact absurd rfl h3 | exact absurd rfl h5 | omega
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = w.progId := (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have acct (i : Fin 6) (h3 : i.val ≠ 3) (h5 : i.val ≠ 5) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i h3 h5) h4 (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 (by decide) (by decide) howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 (by decide) (by decide) howned_3 howned_1_1 howned_2_1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 (by decide) (by decide) howned_4 howned_1_2 howned_2_2
  obtain ⟨q, hq, oq, sq, mq, vq⟩ := acct 4 (by decide) (by decide) howned_5 howned_1_3 howned_2_3
  have wr : ∀ i : Fin 6, i.val ≠ 3 → i.val ≠ 5 → metaIsWritable metas (b.key i) = true := fun i h3 h5 =>
    (b.slot_info (nd i h3 h5)).2.2.2.2.2.2.2.2.1.mp (by
      rcases i with ⟨_ | _ | _ | _ | _ | _ | i, h⟩
      all_goals first
        | exact hrequireWritable | exact hrequireWritable_1
        | exact hrequireWritable_2 | exact hrequireWritable_3
        | exact absurd rfl h3 | exact absurd rfl h5 | omega)
  have dj (i j : Fin 6) (ne : i ≠ j) (hi : b.nonDup i = true) (hj : b.nonDup j = true) {x y : ChainAcct}
      {sx sy : UInt64} (fx : c.accts (b.key i) = some x) (fy : c.accts (b.key j) = some y)
      (ex : x.data.size = sx.toNat) (ey : y.data.size = sy.toNat) :=
    b.lift_disj_data ne hi hj (acctFit b fx ex) (acctFit b fy ey)
  have ⟨n0, n1, n2, n4⟩ :=
    (⟨nd 0 (by decide) (by decide), nd 1 (by decide) (by decide),
      nd 2 (by decide) (by decide), nd 4 (by decide) (by decide)⟩ :
      b.nonDup 0 = true ∧ b.nonDup 1 = true ∧ b.nonDup 2 = true ∧ b.nonDup 4 = true)
  have qf : QF ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ :=
    ⟨fun | false => ⟨vd, vm, vq, dj 0 1 (by decide) n0 n1 hd hm sd sm, dj 0 4 (by decide) n0 n4 hd hq sd sq,
            dj 1 4 (by decide) n1 n4 hm hq sm sq⟩
         | true => ⟨vd, vm, vp, dj 0 1 (by decide) n0 n1 hd hm sd sm, dj 0 2 (by decide) n0 n2 hd hp sd sp,
            dj 1 2 (by decide) n1 n2 hm hp sm sp⟩,
     fun | false => dj 4 2 (by decide) n4 n2 hq hp sq sp | true => dj 2 4 (by decide) n2 n4 hp hq sp sq⟩
  have sel (i : Fin 6) (hi : i.val ∈ [0, 1, 2, 4]) : i.val ≠ 3 ∧ i.val ≠ 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have hi : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have auth : TradeAuth w c metas signers :=
    trade_auth_of_checks hB (txAccSpecs_length .. ▸ h6) b rfl n2 (ndOf (k := 3) (by decide) hrequireNonDup_3) n4
      hp hq op sp mp oq sq mq hkeyNe hrequireSigner hkey_3 hresolveDup hrequireSigner_1 hkey_4
  generalize hS : serializeTxWithCpi c metas signers ix w.progId hCpi = S at run
  have sp0 : S.stackSp.toNat = STACK_MEM_HI.toNat := hS ▸ rfl
  have fin {sK : SvmState} {args : Ptr} (pre : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sK.mem x = S.mem x)
      (le : sK.stackSp.toNat ≤ S.stackSp.toNat) (room : 6400 ≤ sK.stackSp.toNat)
      (run : tradeCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sK = .ok () sPost ∨
        tradeNettedCore (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) args sK = .ok () sPost) :
      StepBoth (DexBucketsRel (opDexOk ix .trade)) InsRel w (keptOf true true true) .trade c
        (commitTx c metas signers sPost) := by
    have still : MemStackOr b.sPre sK fun _ => False := fun x hx =>
      (pre x (Nat.le_of_not_lt fun lt => hx (.inl lt))).trans (hS ▸ congrFun (b.sPreCpi_mem hCpi) x)
    obtain ⟨core, ft, liveK⟩ : TR ⟨b.dataPtr 0, b.dataPtr 1, fun x => cond x (b.dataPtr 2) (b.dataPtr 4)⟩ sK sPost ∧
        SymFrame (TradeW SolventW (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4)) sK sPost ∧
        (Market.read sK (b.dataPtr 1)).status ≠ STATUS_RESOLVED :=
      run.elim (fun r => ⟨tradeCore_pres qf true (by omega) (by omega) r, (tradeCore_foot (by omega) r).1,
          tradeCore_live r⟩)
        fun r => ⟨tradeNettedCore_pres qf (by omega) (by omega) r, (tradeNettedCore_foot (by omega) r).1,
          tradeNettedCore_live (qf.f true).vm (by omega) (by omega) r⟩
    have livePre : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED :=
      (Market.read_eq_of_memStackOr (qf.f true).vm still fun _ _ h => h) ▸ liveK
    refine quadStep_of_slots hInv funded (by decide) (iL := 2) (iS := 4) (fun i hi => nd i (sel i hi).1 (sel i hi).2)
      (fun i hi => wr i (sel i hi).1 (sel i hi).2) hd hm hp hq ⟨od, sd, md⟩ ⟨om, sm, mm⟩ ⟨op, sp, mp⟩ ⟨oq, sq, mq⟩
      (fun x hx => (ft.mem x fun h => hx (h.elim (fun lt => .inl (by omega)) fun h => .inr (by
        simp only [TradeW, SolventW, TxCpiFrameAuto.Rec.iff_sub] at h
        rcases h with h | h | h | h
        · exact slotDirty b n0 (by decide) (acctFit b hd sd) (rec_span vd (by decide) h)
        · exact slotDirty b n1 (by decide) (acctFit b hm sm) (rec_span vm (by decide) h.2.1)
        · exact slotDirty b n2 (by decide) (acctFit b hp sp) (rec_span vp (by decide) h)
        · exact slotDirty b n4 (by decide) (acctFit b hq sq) (rec_span vq (by decide) h)))).trans
        (still x fun h => hx (h.imp_right False.elim)))
      (fun _ hk => hk.elim (· ▸ .inr (.inl rfl)) (·.elim (· ▸ .inr (.inr rfl)) fun ⟨h, _⟩ => .inl h))
      ((TA.ofMso qf still (Nat.le_trans le (Nat.le_of_eq sp0))).toTR.trans core) livePre
  have e (i : Nat) : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) = b.dataPtr i := rfl
  simp only [e] at run
  svm_symexec +split run
  all_goals
    have a2 : freshCtx.toNat + 40 ≤ S.stackSp.toNat := by svm_frame_arith
    have a3 : args.toNat + 40 ≤ S.stackSp.toNat := by svm_frame_arith
    simp only [StackStep] at hstack
    refine ⟨fin (fun x hx => hframe.mem x fun h => absurd (h.elim (fun lt => by omega) (by
      intro h2
      revert x
      foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx, UInt64.toNat_sub _ args]))
      (Nat.not_lt.mpr hx)) hstack.2 (by omega) (by
        with_reducible first | exact .inl run | exact .inr run), auth⟩

/-- **Opcode 11.** The compiled `handleTrade` preserves the invariant, the frozen fields and the vault ledger
    inequalities, in every mode, and keeps `opKept`, `InsRel`, `BufRel` and `DexBucketsRel`. -/
theorem trade_both (w : TypedWorld) : HandlerBoth InsRel w .trade :=
  fun _ _ _ _ _ _ hB hInv _ _ _ run scope =>
    (trade_both_and_auth w hB hInv scope.funds.existing
      (TypedTradeDslBridge.handleTradeDsl_ok_imp_old hB (by rfl) run)).1

/-- Compiled `handleTrade` (`Op 11`) enforces `TradeAuth` on success. -/
theorem trade_auth_spec (w : TypedWorld) {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c)
    (funded : ExitViewAuto.ExistingFunded c ms)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () sPost) :
    TradeAuth w c ms sg :=
  (trade_both_and_auth w hB hInv funded hRun).2

end Percolator.Verify.PromiseCoreWaveHandlersTradeCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeCore."
