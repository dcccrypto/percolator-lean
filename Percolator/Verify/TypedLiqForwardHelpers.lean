import Percolator.Verify.TypedGeneralLiveness
import Percolator.Verify.TypedLiqAdlExports
import LeanSVM.Verify.TxForward

namespace Percolator.Verify.TypedLiqForwardHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open LeanSVM.Verify.WireAuto.CpiBufAuto

private theorem cafl_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → freshCtx ≠ 0 →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot false t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx false s = .ok () t ∧ P (max idx.toNat 8) t := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    exact ⟨s, rfl, (Nat.max_eq_left (ge8_of_ge hi)).symm ▸ initial⟩
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have hn := succ_toNat h8
    have next (t) (ht : P (idx.toNat + 1) t) :=
      cafl_compose p freshCtx curSlot (idx + 1) t P (hn.symm ▸ ht)
        (fun j u hj hj8 hu => skip j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => fresh j u (by omega) hj8 hu)
        (fun j u hj hj8 hu => live j u (by omega) hj8 hu)
    have endIdx : max (idx + 1).toNat 8 = max idx.toNat 8 := by omega
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
      refine ⟨t, ?_, endIdx ▸ post⟩
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        simpa [Leg.read, Leg.activeOff] using ha
      svm_fwd using [run]
    · by_cases hs : (Leg.read s (legPtrAt p idx)).side = SIDE_FLAT
      · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
        refine ⟨t, ?_, endIdx ▸ post⟩
        have hab := bne_iff_ne.mpr (show s.readU8 _ ≠ 0 from ha)
        have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
          simp [show s.readU8 _ = SIDE_FLAT from hs]
        svm_fwd using [run]
      · have stamp := fresh idx s (Nat.le_refl _) h8 initial ha hs
        have hab := bne_iff_ne.mpr (show s.readU8 _ ≠ 0 from ha)
        have hsb := bne_iff_ne.mpr (show s.readU8 _ ≠ SIDE_FLAT from hs)
        have htb := beq_iff_eq.mpr (show s.readU64 _ = curSlot from stamp)
        by_cases hfc : freshCtx = 0
        · obtain ⟨t, run, post⟩ := next s (skip idx s (Nat.le_refl _) h8 initial)
          refine ⟨t, ?_, endIdx ▸ post⟩
          have hcb : ¬ (freshCtx != 0) = true := by simp [hfc]
          svm_fwd using [run]
        · obtain ⟨u, check, hu⟩ := live idx s (Nat.le_refl _) h8 initial ha hs hfc
          obtain ⟨t, run, post⟩ := next u hu
          refine ⟨t, ?_, endIdx ▸ post⟩
          have hcb := bne_iff_ne.mpr hfc
          svm_fwd using [check, run]
termination_by 8 - idx.toNat
decreasing_by
  have h8 := lt8_of_not_ge hi
  have _hn := succ_toNat h8
  omega

/-- Timestamp-only freshness, including open legs. Live market checks require a nonzero context. -/
theorem checkAllLegsFreshLoop_exists (p curSlot idx : UInt64) (s : SvmState)
    (fresh : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      let l := Leg.read s (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot) :
    ∃ t, checkAllLegsFreshLoop p 0 curSlot idx false s = .ok () t ∧ t = s :=
  cafl_compose p 0 curSlot idx s (fun _ t => t = s) rfl (fun _ _ _ _ h => h)
    (fun j _ hj hj8 h => h ▸ fresh j hj hj8) (fun _ _ _ _ _ _ _ nz => absurd rfl nz)

/-- Compose live market checks for every open leg. The indexed invariant transports supplied
market facts and stack room across arithmetic writes. Inactive and flat siblings need no market. -/
theorem checkAllLegsFreshLoop_live_compose (p freshCtx curSlot idx : UInt64) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : freshCtx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = curSlot)
    (live : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT →
      ∃ u, verifyLegMktFresh p (legPtrAt p j) freshCtx curSlot false t = .ok () u ∧ P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p freshCtx curSlot idx false s = .ok () t ∧ P (max idx.toNat 8) t := by
  have _ := nonzero
  exact cafl_compose p freshCtx curSlot idx s P initial skip fresh fun j t lo hi ht ha hs _ =>
    live j t lo hi ht ha hs

/-- The saturating loss calculation is total, even when the mathematical loss exceeds `u64`. -/
theorem mulDiv64CeilSat_exists (a b d : UInt64) (s : SvmState) (hd : 0 < d.toNat)
    (room : StackRoom s 8) :
    ∃ q t, mulDiv64CeilSat a b d s = .ok q t ∧
      q.toNat = min (2 ^ 64 - 1) ((a.toNat * b.toNat + d.toNat - 1) / d.toNat) ∧ StepOK s t 8 := by
  obtain ⟨q, t, run, _, _⟩ := ceil_sat_run (fun h => Nat.ne_of_gt hd (congrArg UInt64.toNat h)) room
  exact ⟨q, t, run, mulDiv64CeilSat_spec hd room run⟩

open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.TxForward LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)

local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n

section StandaloneArithmetic
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
open Core.Kernels in
/-- `computeMarginWithAdlFloor` succeeds when its rounded requirement and ADL dust fit in `u64`. -/
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he]⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by rwa [adlDustMargin_toNat, hq2])) rfl)⟩
/-- `effQtyCeil` always succeeds (its ceiling quotient is at most `rawB`). -/
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h⟩
open Core.Kernels in
/-- Run the same three arithmetic calls used by an active margin sync and its later freshness check. -/
private theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧
      (adjusted L M nM).toNat = newMarginNat L M M.mmBps ∧ (adjusted L M nI).toNat = newMarginNat L M M.imBps := by
  obtain ⟨eff, a, run⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) :=
    cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI,
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩
private theorem afterSet {set : SolanaM Unit} {k : Unit → SolanaM α} {C : SvmState → Prop} {Q : α → SvmState → Prop}
    (write : ∃ t, set s = .ok () t ∧ t.stackSp = s.stackSp ∧ C t)
    (next : ∀ t, C t → ExecAuto.ExecOk (k ()) t Q) : ExecAuto.ExecOk (set >>= k) s Q :=
  match write with | ⟨t, run, _, post⟩ => ExecAuto.ExecOk.bind_of_eq run (next t post)
open Core.Kernels in
/-- `syncLegMargins` on an open leg runs to completion when the margin arithmetic fits. -/
private theorem sync_act (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ b s', syncLegMargins m p i curSlot s = .ok b s' ∧ True := by
  obtain ⟨hE1, _, hDm, _, hDi, hMm, hIm, hlock, hcap⟩ := hF
  have f := pf.leg hi
  unfold syncLegMargins
  refine bind_totP _ (fieldRun Leg.cachedMm c.rl) (bind_totP _ (fieldRun Leg.cachedIm c.rl) ?_)
  refine bind_totP _ (fieldRun Leg.side c.rl) (bind_totP _ (fieldRun Leg.rawBasis c.rl) ?_)
  refine bind_totP _ (load_sideSel s m L.side Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort
    (congrArg Market.oiLong c.rm) (congrArg Market.oiShort c.rm)) ?_
  refine bind_totP _ (load_sideSel s m L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)) ?_
  have hact : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true := by
    simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, hEffStep, hCm1S, hCm2S, mm, im⟩ :=
    openMargins hs hr hSp hE1 hDm hDi
  refine bind_totP eff ((congrFun (ite_eq_left hact) s).trans hEffRun) ?_
  have c := c.stackOnly f hEffStep.2.1
  refine bind_totP _ (fieldRun Market.markPrice c.rm) (bind_totP _ (fieldRun Market.minMm c.rm)
    (bind_totP _ (fieldRun Market.mmBps c.rm) ?_))
  refine bind_totP n0 hCm1 ?_
  have c := c.stackOnly f hCm1S.2.1
  refine bind_totP _ (fieldRun Market.imBps c.rm) (bind_totP n1 hCm2 ?_)
  have c := c.stackOnly f hCm2S.2.1
  refine bind_totP _ (fieldRun PortfolioHeader.totalMm c.rh) (bind_totP _ (fieldRun PortfolioHeader.totalIm c.rh) ?_)
  generalize adjusted L M n0 = nM at mm ⊢
  generalize adjusted L M n1 = nI at im ⊢
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine bind_totP _ (checkedAdd64_succeeds _ _ sC (by omega)) ?_
  refine afterSet (ctx_set_PortfolioHeader_totalMm f c _) fun _ c => ?_
  refine afterSet (ctx_set_PortfolioHeader_totalIm f c _) fun _ c => ?_
  refine afterSet (ctx_set_Leg_cachedMm f c nM) fun _ c => ?_
  refine afterSet (ctx_set_Leg_cachedIm f c nI) fun _ c => ?_
  refine afterSet (ctx_set_Leg_lastRefreshSlot f c curSlot) fun _ c => ?_
  refine afterSet (ctx_set_Leg_bankruptMark f c 0) fun _ c => ?_
  refine bind_totP _ (fieldRun Market.lastOracleSlot c.rm) ?_
  refine afterSet (ctx_set_Leg_postOracle f c _) fun _ c => ?_
  refine bind_totP _ (fieldRun Leg.lockedMm c.rl) ?_
  by_cases hA : L.lockedMm > nM
  all_goals simp only [hA, ↓reduceIte]
  · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    refine afterSet (ctx_set_Leg_lockedMm f c nM) fun _ c => ?_
    obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show _ ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + _ < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩)
  by_cases hB : nM > L.lockedMm
  all_goals simp only [hB, ↓reduceIte]
  · refine bind_totP _ (fieldRun PortfolioHeader.capital c.rh) ?_
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0
    all_goals simp only [hT, ↓reduceIte]
    · refine afterSet (ctx_set_PortfolioHeader_capital f c _) fun _ c => ?_
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + _ < 2 ^ 64 by omega)
      obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), s10, h10, trivial⟩
    exact ⟨(), _, rfl, trivial⟩
  exact ⟨(), _, rfl, trivial⟩
private theorem floor_run {a b d : UInt64} (room : MathSpecs.StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  exact ⟨t, ((UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)) ▸ run,
    memStackOr_false_of_stack mem, stack⟩
private theorem deriveAdl_run (oi r : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8) :
    ∃ t, Core.Kernels.deriveAdlU64 oi r s = .ok (wdAdl oi r) t ∧ MemStackOr s t (fun _ => False) :=
    by
  by_cases stop : r = 0 ∨ oi ≥ r
  · simp only [Core.Kernels.deriveAdlU64, wdAdl, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, stop, ↓reduceIte]
    exact ⟨s, rfl, MemStackOr.refl _ _⟩
  have le := Nat.le_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr (fun h => stop (Or.inr h))))
  have product := Nat.mul_le_mul_right ADL_ONE.toNat le
  rw [Nat.mul_comm oi.toNat ADL_ONE.toNat] at product
  obtain ⟨t, run, mem, _⟩ := floor_run room (fun h => stop (Or.inl h))
    (Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul product) ADL_ONE.toNat_lt)
  exact ⟨t, by simpa [Core.Kernels.deriveAdlU64, wdAdl, stop] using run, mem⟩
private theorem oiRed_run (oi r rawB : UInt64) {s : SvmState} (room : MathSpecs.StackRoom s 8)
    (hr : rawB.toNat ≤ r.toNat) :
    ∃ t, (if oi == 0 || r == 0 then pure 0 else if rawB == r then pure oi
          else LeanSVM.Math.mulDiv64 rawB oi r) s = .ok (wdOiRed oi r rawB) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 ∧ (wdOiRed oi r rawB).toNat ≤ oi.toNat := by
  simp only [wdOiRed, Bool.or_eq_true, beq_iff_eq]
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.zero_le _⟩
  split
  · exact ⟨s, rfl, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _⟩
  have bound := Nat.div_le_of_le_mul (Nat.mul_le_mul_right oi.toNat hr)
  have fit := Nat.lt_of_le_of_lt bound oi.toNat_lt
  obtain ⟨t, run, mem, stack⟩ := floor_run room (fun e => ‹¬ (oi = 0 ∨ r = 0)› (Or.inr e)) fit
  exact ⟨t, run, mem, stack, by simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit] using bound⟩
private theorem close_wd_run (f : Frame d m p lp)
    (c : Ctx s0 s d m p lp D M H L) (side : UInt8) (rawB : UInt64) (hSp : MathSpecs.StackRoom s 16)
    (hr : rawB.toNat ≤ (if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat) :
    ∃ s', (if side == SIDE_LONG then
        Core.Kernels.closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB true
      else
        Core.Kernels.closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB true) s
        = .ok () s' ∧ StackStep s s' 16 ∧ Ctx s0 s' d m p lp D (closeWdM M side rawB) H L := by
  let oi := if side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨a, reduce, fa, sa, le⟩ := oiRed_run oi raw rawB (hSp.mono (by omega)) hr
  have ca := c.stackOnly f fa
  have readOi := load_sideSel s m side Market.oiLongOff Market.oiShortOff _ _ (congrArg Market.oiLong c.rm)
    (congrArg Market.oiShort c.rm)
  have readRaw := load_sideSel s m side Market.rawBasisLongOff Market.rawBasisShortOff _ _
    (congrArg Market.rawBasisLong c.rm) (congrArg Market.rawBasisShort c.rm)
  change _ = SvmStep.ok oi s at readOi
  change _ = SvmStep.ok raw s at readRaw
  by_cases hl : side = SIDE_LONG
  all_goals simp only [closeWdM, beq_iff_eq, hl, ↓reduceIte] at readOi readRaw ⊢
  case' pos =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiLong f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisLong f c₁ (raw - rawB)
  case' neg =>
    obtain ⟨_, putOi, sp₁, c₁⟩ := ctx_set_Market_oiShort f ca (oi - wdOiRed oi raw rawB)
    obtain ⟨_, putRaw, sp₂, c₂⟩ := ctx_set_Market_rawBasisShort f c₁ (raw - rawB)
  all_goals
    have room := (StackStep.room_after (need := 8) (k := 8) hSp sa).of_sp_eq (sp₂.trans sp₁)
    obtain ⟨_, adl, fw⟩ := deriveAdl_run (oi - wdOiRed oi raw rawB) (raw - rawB) room
    have cb := c₂.stackOnly f fw
    let nextAdl := wdAdl (oi - wdOiRed oi raw rawB) (raw - rawB)
  case' pos => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlLong f cb nextAdl
  case' neg => obtain ⟨t, putAdl, _, post⟩ := ctx_set_Market_adlShort f cb nextAdl
  all_goals
    refine ⟨t, ?run, TypedLiqPhases.closeSingleLegSide_stack _ _ _ _ _ _ hSp ?run, ?_⟩
    case run =>
      unfold Core.Kernels.closeSingleLegSide
      refine bind_step readOi (bind_step readRaw ?_)
      rw [ite_eq_right (by decide)]
      refine bind_step (checkedSub64_succeeds _ _ _ _ hr) ?_
      by_cases flat : (oi == 0 || raw == 0) = true
      all_goals simp only [flat, ↓reduceIte] at reduce ⊢
      all_goals try apply HandlerStepAuto.step_if_bind
      all_goals exact bind_step reduce (bind_step (checkedSub64_succeeds _ _ _ a le)
        (bind_step putOi (bind_step putRaw (bind_step adl putAdl))))
    simpa only [nextAdl, oi, raw, hl, ↓reduceIte] using post
end StandaloneArithmetic


private theorem setWindDown {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) :
    ∃ t, Market.set_status m STATUS_WINDDOWN s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D { M with status := STATUS_WINDDOWN } H L := by
  obtain ⟨rd, wr⟩ := Market.read_after_set_status m STATUS_WINDDOWN s _ f.vm rfl
  exact ⟨_, rfl, rfl, c.wM f (by decide) (by decide) (c.rm ▸ rd) wr⟩

/-- Live loss settlement with exhausted victim funds and buffer. The gross loss is returned as
shortfall, insurance is untouched, and the market enters wind-down before refreshing margins. -/
theorem settleAndRefreshLeg_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 48) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat)
    (hk : kSideOf L M < L.entryK) (hp : L.posPnl = 0) (hc : H.capital = 0) (hl : L.lockedMm = 0)
    (hb : M.buffer = 0) (ha : M.status = STATUS_ACTIVE) (fits : SyncFits L M H)
    (lossPos : 0 < min (2 ^ 64 - 1)
      ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
        (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)) :
    ∃ sf t nM nI, settleAndRefreshLeg d m p i curSlot true s = .ok sf t ∧ 0 < sf.toNat ∧
      sf.toNat = min (2 ^ 64 - 1) ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
        (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat) ∧
      Ctx s0 t d m p (legPtrAt p i) D { M with status := STATUS_WINDDOWN }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
                 capital := 0, totalLockedMm := H.totalLockedMm }
        { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
                 lockedMm := 0, lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧
      StackStep s t 48 ∧ nM.toNat = newMarginNat L M M.mmBps ∧
      nI.toNat = newMarginNat L M M.imBps := by
  have f := pf.leg hi
  obtain ⟨q, a, loss, value, step⟩ := mulDiv64CeilSat_exists L.rawBasis (L.entryK - kSideOf L M)
    (POS_SCALE * K_SCALE) s (by decide) (room.mono (by omega))
  have qp : q > 0 := UInt64.lt_iff_toNat_lt.mpr (value ▸ lossPos)
  have ca := c.stackOnly f step.2.1
  have capRead : PortfolioHeader.get_capital p a = .ok H.capital a := fieldRun PortfolioHeader.capital ca.rh
  have lockRead : Leg.get_lockedMm (legPtrAt p i) a = .ok L.lockedMm a := fieldRun Leg.lockedMm ca.rl
  have bufRead : Market.get_buffer m a = .ok M.buffer a := fieldRun Market.buffer ca.rm
  rw [hc] at capRead
  rw [hl] at lockRead
  rw [hb] at bufRead
  have fire : settleFirewallLoss d m p (legPtrAt p i) 0 q true a = .ok (0, q) a := by
    have qn : ¬ q < 0 := fun h => Nat.not_lt_zero _ (UInt64.lt_iff_toNat_lt.mp h)
    have zn : ¬ (0 : UInt64) > 0 := by decide
    have qne : (q == 0) = false := beq_eq_false_iff_ne.mpr
      (fun h => Nat.ne_of_gt (UInt64.lt_iff_toNat_lt.mp qp) (congrArg UInt64.toNat h))
    unfold settleFirewallLoss
    simp only [qn, zn, ↓reduceIte, UInt64.sub_zero]
    refine bind_step capRead ?_
    simp only [qn, zn, ↓reduceIte, UInt64.sub_zero]
    refine bind_step lockRead ?_
    simp only [qn, zn, ↓reduceIte, UInt64.sub_zero]
    have off : writeOffShortfall d m q true a = .ok q a := by
      unfold writeOffShortfall
      simp only [qne, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      refine bind_step bufRead ?_
      simp only [qn, zn, ↓reduceIte]
      rfl
    refine bind_step off ?_
    rfl
  obtain ⟨b, wind, spb, cb⟩ := setWindDown f ca
  obtain ⟨e, entry, spe, ce⟩ := ctx_set_Leg_entryK f cb (kSideOf L M)
  obtain ⟨v, pnl, spv, cv⟩ := ctx_set_Leg_posPnl f ce 0
  have roomV : StackRoom v 40 :=
    ((step.1.room_after room).of_sp_eq spb).of_sp_eq (spv.trans spe)
  obtain ⟨_, t, sync, _⟩ := sync_act pf hi curSlot cv roomV hs hr fits
  obtain ⟨nM, nI, valM, valI, ct, _, _⟩ :=
    syncLegMargins_spec pf hi curSlot v t cv.rd cv.rm cv.rh cv.rl roomV sync
  have raw : loadU64 m (if L.side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s =
      .ok (kSideOf L M) s :=
    load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
      (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)
  have run : settleAndRefreshLeg d m p i curSlot true s = .ok q t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
    refine bind_step raw (bind_step (fieldRun Leg.entryK c.rl) ?_)
    rw [ite_eq_right (UInt64.not_lt.mpr (UInt64.le_of_lt hk)), ite_eq_left hk]
    refine bind_step loss ?_
    rw [hp]
    refine bind_step fire ?_
    dsimp only
    rw [ite_eq_left qp]
    refine bind_step (fieldRun Market.status ca.rm) (bind_step (fieldRun Market.buffer ca.rm) ?_)
    rw [ite_eq_left (by simp [ha, hb])]
    exact bind_step wind (bind_step entry (bind_step (rfl : realizeWinnerPnl d m p 0 e = .ok 0 e)
      (bind_step pnl (bind_step sync rfl))))
  refine ⟨q, t, nM, nI, run, value ▸ lossPos, value, ?_, ?_, valM, valI⟩
  · have final := cv.trans ct
    exact final.cc rfl rfl (by simp [hc, hl, lockRebal, minU]) (by simp [hc, hl, lockRebal, minU])
  · exact (StackStep.of_sp step.1 (spv.trans (spe.trans spb))).trans
      (Percolator.Verify.TypedKernelInvPfl.syncLegMargins_stack pf hi curSlot v t roomV sync)

/- The exact wind-down ADL accounting, reused without an assumed execution result. -/

/-- Construct the Mode 0 wind-down tail: proportional OI removal, derived ADL, and a freed victim leg. -/
theorem liquidate_mode0_windDown_tail_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 56) (status : M.status = STATUS_WINDDOWN) (active : L.active ≠ 0)
    (risk : 0 < L.rawBasis.toNat) (pnl : L.posPnl = 0) (lock : L.lockedMm = 0)
    (rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
    (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.mode0Phase m p i L.side L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m =
        { closeWdM M L.side L.rawBasis with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (Leg.read t (legPtrAt p i)).rawBasis.toNat < L.rawBasis.toNat ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨a, close, step, ca⟩ := close_wd_run f c L.side L.rawBasis (room.mono (by omega)) rawFits
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f ca 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  have fields : (closeWdM M L.side L.rawBasis).activeLegs = M.activeLegs ∧
      (closeWdM M L.side L.rawBasis).minMm = M.minMm := by
    unfold closeWdM
    split
    all_goals exact ⟨rfl, rfl⟩
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 (fields.1 ▸ count)
  have roomV : StackRoom v 40 := (step.room_after room).of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl)
    (fields.2 ▸ mm) (fields.2 ▸ im)
    (by simpa only [lock, UInt64.toNat_zero] using Nat.zero_le H.totalLockedMm.toNat) cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, _, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have z : Leg.read t (legPtrAt p i) = zeroLeg := zero (cu.rl ▸ by simp [active, pnl, lock, lockRebal])
  have run : TypedLiqPhases.mode0Phase m p i L.side L.rawBasis curSlot s = .ok () t := by
    unfold TypedLiqPhases.mode0Phase
    refine bind_step (fieldRun Market.status c.rm) ?_
    rw [ite_eq_left (beq_iff_eq.mpr status)]
    rw [← TypedLiqPhases.ite_bind_solana]
    refine bind_step close ?_
    have db : debitLegRaw m p i L.rawBasis curSlot a = .ok () u := by
      unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis ca.rl) ?_
      simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
      exact bind_step raw (bind_step side (bind_step debit sync))
    exact bind_step db free
  refine ⟨t, run, dex.trans cu.rd, ?_, ?_, z, z ▸ risk, ?_⟩
  · rw [mkt, cu.rm]
    simp only [fields.1]
  · rw [hdr, cu.rh]
    simp [lock, lockRebal]
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)

/-- The zero-fee branch performs no CPI and preserves the entire runtime state. -/
theorem liqFeeBlock_zero (d p lp freeCap legLock tokProg vault mint dest dexKey : Ptr) (s : SvmState) :
    TypedLiqPhases.liqFeeBlock d p lp freeCap legLock 0 tokProg vault mint dest dexKey s = .ok () s := rfl

/-- The exact two stack allocations and six stores in the Mode 0 freshness prefix. -/
def freshSetup (mkt pid trail count : Ptr) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 trail
  storeU64 ctx 32 count
  pure ctx

/-- Concrete state of the freshness prefix, useful for stating data-only supplied-market hypotheses. -/
def freshSetupState (mkt pid trail count : Ptr) (s : SvmState) : SvmState :=
  let arr := s.stackSp - 8
  let ctx := arr - 40
  let a := ({ s with stackSp := arr }).writeU64 arr mkt
  let b := ({ a with stackSp := ctx }).writeU64 ctx pid
  (((b.writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) trail).writeU64 (ctx + 32) count

private theorem freshSetupState_sp (mkt pid trail count : Ptr) (s : SvmState) :
    (freshSetupState mkt pid trail count s).stackSp = s.stackSp - 8 - 40 := by
  simp only [freshSetupState, writeU64_stackSp]

theorem freshSetup_exists (mkt pid trail count : Ptr) (s : SvmState) (room : StackRoom s 49) :
    let t := freshSetupState mkt pid trail count s
    freshSetup mkt pid trail count s = .ok t.stackSp t ∧ t.stackSp ≠ 0 ∧
      StackStep s t 48 ∧ MemStackOr s t (fun _ => False) := by
  let arr := s.stackSp - 8
  let ctx := arr - 40
  have lo := room.1
  have hi := room.2
  change s.stackSp.toNat ≤ 12884901888 at hi
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : (s.stackSp - 8 - 40).toNat = (s.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have wr {st : SvmState} {a v x : Ptr} (ha : a.toNat + 8 ≤ 12884901888) (hx : 12884901888 ≤ x.toNat) :
      (st.writeU64 a v).mem x = st.mem x :=
    mem_writeU64_outside_span st a x v (by omega) fun h => by
      have : x.toNat < a.toNat + 8 := h8 ▸ h.2
      omega
  have off (n : UInt64) (hn : n.toNat ≤ 32) : (ctx + n).toNat + 8 ≤ 12884901888 := by
    have cnb : ctx.toNat = s.stackSp.toNat - 48 := by
      change (s.stackSp - 8 - 40).toNat = _
      omega
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  dsimp only
  rw [freshSetupState_sp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [freshSetup, freshSetupState, storeU64, u64_add_0]
    rfl
  · change ctx ≠ 0
    intro hz
    have := congrArg UInt64.toNat hz
    change (s.stackSp - 8 - 40).toNat = 0 at this
    omega
  · unfold StackStep
    rw [freshSetupState_sp]
    change s.stackSp.toNat - 48 ≤ (s.stackSp - 8 - 40).toNat ∧ (s.stackSp - 8 - 40).toNat ≤ s.stackSp.toNat
    omega
  · refine stackOnly_of_forall fun x hx => ?_
    change (12884901888 : Nat) ≤ x.toNat at hx
    dsimp only [freshSetupState]
    rw [wr (off 32 (by decide)) hx, wr (off 24 (by decide)) hx, wr (off 16 (by decide)) hx,
      wr (off 8 (by decide)) hx, wr (by
        change (s.stackSp - 8 - 40).toNat + 8 ≤ 12884901888
        omega) hx, wr (by omega) hx]


/-- Data sufficient for the ordinary live-market freshness branch. All margin conditions are
mathematical equalities and bounds, rather than assumed successful verifier executions. -/
structure LiveMarketFacts (p lp mkt pid slot : Ptr) (s : SvmState) : Prop where
  legSpan : SpanValid lp Leg.size
  owner : readPubkey s (AccountView.ownerPtr mkt) = readPubkey s pid
  size : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size
  magic : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET
  openSide : (Leg.read s lp).side ≠ SIDE_FLAT
  positive : 0 < (Leg.read s lp).rawBasis.toNat
  bankrupt : (Leg.read s lp).bankruptMark = 0
  entry : (Leg.read s lp).entryK = kSideOf (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))
  oracleFresh : let M := Market.read s (AccountView.dataPtr mkt)
    (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  postOracle : ((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != slot ||
    (Leg.read s lp).postOracle == 1) = true
  mm : (Leg.read s lp).cachedMm.toNat =
    newMarginNat (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))
      (Market.read s (AccountView.dataPtr mkt)).mmBps
  fits : SyncFits (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt)) (PortfolioHeader.read s p)

/-- Construct live freshness, including exact live ADL/margin coherence and same-slot oracle checks. -/
theorem verifyLegFreshAgainstMkt_live_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (h : LiveMarketFacts p lp mkt pid slot s) (room : StackRoom s 40) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot false s = .ok () t ∧ StepOK s t 24 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, _, _, effRun, mmRun, _, effStep, mmStep, _, mm, _⟩ :=
    openMargins h.openSide h.positive room h.fits.1 h.fits.2.2.1 h.fits.2.2.2.2.1
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr h.legSpan
    (effStep.2.1.trans_same mmStep.2.1) (by simp)
  have mmEq := UInt64.toNat_inj.mp (h.mm.trans mm.symm)
  simp only [bne_iff_ne.mpr h.openSide, Bool.true_and] at mmEq
  have k := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  refine ⟨b, ?_, effStep.trans mmStep⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr h.bankrupt
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr h.entry
  have cm := beq_iff_eq.mpr mmEq
  have magic := beq_iff_eq.mpr h.magic
  have size := beq_iff_eq.mpr h.size
  have post := h.postOracle
  repeat' first
    | refine bind_step (requireYoungPrice_run (fun e => Bool.noConfusion e)) ?_
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | (simp only [bk, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
       repeat' first
         | exact guard cm
         | refine bind_step (requireYoungPrice_run (fun e => Bool.noConfusion e)) ?_
         | refine bind_step (guard (by first | assumption | rfl)) ?_
         | refine bind_step (fieldRun Leg.cachedMm lb) ?_
         | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun) ?_
         | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
         | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
         | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
         | exact (rfl : pure () b = .ok () b))
  rfl

/-- Supplied account resolution. Lookup certificates concern only read-only account discovery,
not freshness verification, settlement, liquidation, or dispatch. Array and trailing accounts work. -/
structure SuppliedLiveLeg (p lp ctx slot : Ptr) (s : SvmState) where
  market : AccountView
  hit : Ptr
  array : (if s.readU64 (ctx + 16) > 0 then
    findMktInArrLoop (s.readU64 (ctx + 8)) (lp + Leg.marketOff) 0 (s.readU64 (ctx + 16))
    else pure 0) s = .ok hit s
  supplied : (hit ≠ 0 ∧ market = hit) ∨ (hit = 0 ∧ s.readU64 (ctx + 32) > 0 ∧
    findMktInTrailLoop (s.readU64 (ctx + 24)) (lp + Leg.marketOff) (s.readU64 (ctx + 32)) s =
      .ok market s)
  nonzero : market ≠ 0
  facts : LiveMarketFacts p lp market (s.readU64 ctx) slot s

theorem verifyLegMktFresh_supplied_exists {p lp ctx slot : Ptr} {s : SvmState}
    (h : SuppliedLiveLeg p lp ctx slot s) (room : StackRoom s 40) :
    ∃ t, verifyLegMktFresh p lp ctx slot false s = .ok () t ∧ StepOK s t 24 := by
  obtain ⟨t, run, step⟩ := verifyLegFreshAgainstMkt_live_exists h.facts room
  refine ⟨t, ?_, step⟩
  unfold verifyLegMktFresh
  repeat' refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  simp only [FreshCtx.progIdOff, FreshCtx.mktArrOff, FreshCtx.nArrOff,
    FreshCtx.trailStartOff, FreshCtx.trailCntOff, u64_add_0]
  rw [← TypedLiqPhases.ite_bind_solana]
  refine bind_step h.array ?_
  have hn := bne_iff_ne.mpr h.nonzero
  rcases h.supplied with ⟨_, eq⟩ | ⟨hit, count, lookup⟩
  · rw [← eq, ite_eq_left hn]
    exact bind_step rfl (bind_step (guard hn) run)
  · rw [hit, ite_eq_right (by decide), ite_eq_left count]
    exact bind_step lookup (bind_step (guard hn) run)

/-- Live-context existence from supplied market data for every active open leg. The indexed
invariant accounts for each check's arithmetic stack writes. No successful check is assumed:
`preserve` only transports the invariant after the independently constructed check. Flat or
inactive siblings make the supplied-market obligation vacuous, including single-leg portfolios. -/
theorem checkAllLegsFreshLoop_live_exists (p ctx slot idx : Ptr) (s : SvmState)
    (P : Nat → SvmState → Prop) (initial : P idx.toNat s) (nonzero : ctx ≠ 0)
    (skip : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → P (j.toNat + 1) t)
    (room : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t → StackRoom t 40)
    (fresh : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = slot)
    (supplied : ∀ (j : UInt64) t, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      let l := Leg.read t (legPtrAt p j)
      l.active ≠ 0 → l.side ≠ SIDE_FLAT → Nonempty (SuppliedLiveLeg p (legPtrAt p j) ctx slot t))
    (preserve : ∀ (j : UInt64) t u, idx.toNat ≤ j.toNat → j.toNat < 8 → P j.toNat t →
      verifyLegMktFresh p (legPtrAt p j) ctx slot false t = .ok () u →
      StepOK t u 24 → P (j.toNat + 1) u) :
    ∃ t, checkAllLegsFreshLoop p ctx slot idx false s = .ok () t ∧ P (max idx.toNat 8) t := by
  apply checkAllLegsFreshLoop_live_compose p ctx slot idx s P initial nonzero skip fresh
  intro j t lo hi ht
  dsimp only
  intro ha hs
  obtain ⟨data⟩ := supplied j t lo hi ht ha hs
  obtain ⟨u, run, step⟩ := verifyLegMktFresh_supplied_exists data (room j t lo hi ht)
  exact ⟨u, run, preserve j t u lo hi ht run step⟩

/-- Clean portfolio specialization: only the selected live leg needs a supplied market.
The verifier is constructed from live account data and exact margin arithmetic. -/
theorem checkAllLegsFreshLoop_single_live_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (ctx slot : Ptr) (nonzero : ctx ≠ 0)
    (room : StackRoom s 104) (stamp : L.lastRefreshSlot = slot)
    (other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s0 (legPtrAt p j)).active = 0 ∨ (Leg.read s0 (legPtrAt p j)).side = SIDE_FLAT)
    (supplied : SuppliedLiveLeg p (legPtrAt p i) ctx slot s) :
    ∃ t, checkAllLegsFreshLoop p ctx slot 0 false s = .ok () t ∧
      Ctx s0 t d m p (legPtrAt p i) D M H L ∧ StackRoom t 80 := by
  let P (n : Nat) (t : SvmState) := Ctx s0 t d m p (legPtrAt p i) D M H L ∧
    (n ≤ i.toNat → t = s) ∧ StackRoom t (if n ≤ i.toNat then 104 else 80)
  have initial : P 0 s := ⟨c, fun _ => rfl, by simpa only [Nat.zero_le, ↓reduceIte] using room⟩
  have only (j : UInt64) (t : SvmState) (hj : j.toNat < 8) (ct : Ctx s0 t d m p (legPtrAt p i) D M H L)
      (ha : (Leg.read t (legPtrAt p j)).active ≠ 0)
      (hs : (Leg.read t (legPtrAt p j)).side ≠ SIDE_FLAT) : j = i := by
    by_cases ne : j = i
    · exact ne
    exfalso
    have eq := Ctx.other_leg pf hi hj (Ne.symm ne) ct
    rcases other j hj ne with a | b
    · exact ha (eq ▸ a)
    · exact hs (eq ▸ b)
  obtain ⟨t, run, post⟩ := checkAllLegsFreshLoop_live_compose p ctx slot 0 s P initial nonzero
    (fun j t _ _ ht => ⟨ht.1, fun le => ht.2.1 (by omega), by
      dsimp only [P] at ht ⊢
      split
      · have le : j.toNat ≤ i.toNat := by omega
        simpa only [le, ↓reduceIte] using ht.2.2
      · exact ht.2.2.mono (by
          split
          all_goals omega)⟩)
    (fun j t _ hj ht ha hs => by
      have eq := only j t hj ht.1 ha hs
      subst j
      exact ht.1.rl ▸ stamp)
    (fun j t _ hj ht ha hs => by
      have eq := only j t hj ht.1 ha hs
      subst j
      have ts := ht.2.1 (Nat.le_refl _)
      subst t
      obtain ⟨u, check, step⟩ := verifyLegMktFresh_supplied_exists supplied (room.mono (by omega))
      refine ⟨u, check, c.stackOnly (pf.leg hi) step.2.1, fun le => by omega, ?_⟩
      have le : ¬ i.toNat + 1 ≤ i.toNat := by omega
      simpa only [le, ↓reduceIte] using step.1.room_after room)
  have past : ¬ 8 ≤ i.toNat := by omega
  exact ⟨t, run, post.1, by simpa only [(show (0 : UInt64).toNat = 0 from rfl),
    (Nat.max_eq_right (Nat.zero_le 8)), past, ↓reduceIte] using post.2.2⟩

def settledHeader (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := 0 }
def settledLeg (L : Leg) (M : Market) (slot nM nI : UInt64) : Leg :=
  { L with entryK := kSideOf L M, posPnl := 0, cachedMm := nM, cachedIm := nI,
           lockedMm := 0, lastRefreshSlot := slot, bankruptMark := 0,
           postOracle := if M.lastOracleSlot == slot then 1 else 0 }

/-- Sufficient Mode 0 inputs for an exhausted-capital/buffer liquidation. The wire fields are
read-only ABI/account validations. No signer, successful liquidation, settlement, or tail is assumed.
The clean-portfolio alternative requires live supplied data only for the selected leg. -/
structure Mode0Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok 7 s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 256
  activeMarket : M.status = STATUS_ACTIVE
  activeLeg : L.active ≠ 0
  openLeg : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  loss : kSideOf L M < L.entryK
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noBuffer : M.buffer = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  positiveLoss : 0 < min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).side = SIDE_FLAT
  supplied : ∀ t nM nI, StackRoom t 208 →
    Ctx sIn t (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) D { M with status := STATUS_WINDDOWN }
      (settledHeader H L nM nI) (settledLeg L M slot nM nI) →
    nM.toNat = newMarginNat L M M.mmBps → nI.toNat = newMarginNat L M M.imBps →
    let a := freshSetupState mkt pid 0 0 t
    Nonempty (SuppliedLiveLeg (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)
      a.stackSp slot a)
  parse : Input.parseIxOnly input s = .ok (7, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12


/-- The fee's effective quantity is total and agrees with the margin calculation. -/
theorem sideEffQty_exists {m : Ptr} {s : SvmState} {M : Market} (read : Market.read s m = M)
    (L : Leg) (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 8) :
    ∃ q t, sideEffQty m L.side L.rawBasis s = .ok q t ∧ q.toNat = effNat L M ∧ StepOK s t 8 := by
  obtain ⟨q, t, run⟩ := effQtyCeil_ok L.rawBasis
    (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
    (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) room
  obtain ⟨val, step⟩ := effQtyCeil_spec room run
  refine ⟨q, t, ?_, ?_, step⟩
  · unfold sideEffQty
    exact bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.oiLongOff Market.oiShortOff
      M.oiLong M.oiShort (congrArg Market.oiLong read) (congrArg Market.oiShort read))
      (bind_step (TypedMultiMarketOutageExit.load_sideSel s m L.side Market.rawBasisLongOff
        Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort (congrArg Market.rawBasisLong read)
        (congrArg Market.rawBasisShort read)) run)
  · simpa only [effNat, hs, UInt64.pos_iff_ne_zero.mp hr, or_self, ↓reduceIte] using val

/-- Forward ABI/settlement prefix. This is a composition rule: callers construct the settlement
and the remaining phases separately, so neither a handler nor a dispatch result is a hypothesis. -/
private theorem run_congr {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run

theorem mode0_wire_prefix {input : Ptr} {s : SvmState} (h : Mode0Conditions input s)
    {sf : UInt64} {t post : SvmState} {nM nI : UInt64} (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D
      { h.M with status := STATUS_WINDDOWN } (settledHeader h.H h.L nM nI) (settledLeg h.L h.M h.slot nM nI))
    (next : (do
      let ctx ← freshSetup h.mkt h.pid 0 0
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
          h.i h.L.side h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideBool := bne_iff_ne.mpr h.openLeg
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self,
    (show ((0 : UInt8) == 1) = false from rfl), Bool.false_eq_true, (show ¬ (7 : UInt64) > 7 by decide)]
  refine run_congr ?_ next
  simp only [freshSetup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen,
    TypedLiqPhases.mode0Phase, TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool,
    Bool.true_or, ↓reduceIte, (show ((0 : UInt8) == 1) = false from rfl),
    (show ¬ (0 : UInt64) > 0 by decide), settledHeader, settledLeg,
    TypedLiqPhases.ite_bind_solana]
  all_goals rfl

/-- Data-only hypotheses of the constructive, unsigned Op 13 exit. -/
structure DeadConditions (c : Chain) (pid dexKey mktKey pflKey : Pubkey) where
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx
  distinct : [dexKey, mktKey, pflKey].Nodup
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  hf : c.accts pflKey = some f
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN
  idx : UInt64
  idxLt : idx.toNat < 8
  first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat
  settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0
  zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0
  rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat
  capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64

/-- Pure economic premises, independent of transaction memory. -/
structure Mode0Data (M : Market) (H : PortfolioHeader) (L : Leg) (slot : UInt64) : Prop where
  activeMarket : M.status = STATUS_ACTIVE
  activeLeg : L.active ≠ 0
  openLeg : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  loss : kSideOf L M < L.entryK
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noBuffer : M.buffer = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  positiveLoss : 0 < min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  oracle : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness

/-- Read back the temporary one-market freshness context and its array. -/
theorem freshSetup_reads (mkt pid : Ptr) (t : SvmState) (room : StackRoom t 208) :
    let a := freshSetupState mkt pid 0 0 t
    a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
    a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (t.stackSp - 8) = mkt := by
  let arr := t.stackSp - 8
  let ctx := arr - 40
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have an : arr.toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  have cn : ctx.toNat = arr.toNat - 40 := u64_sub_toNat_noWrap (by omega)
  have off (n : UInt64) (hn : n.toNat ≤ 40) : (ctx + n).toNat = ctx.toNat + n.toNat :=
    u64_add_toNat_noWrap (by omega)
  have disj (s : SvmState) (v x y : UInt64) (hx : x.toNat ≤ 40) (hy : y.toNat ≤ 40)
      (ne : x.toNat + 8 ≤ y.toNat ∨ y.toNat + 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    apply readU64_writeU64_disjoint_span
    · rw [off x hx]
      omega
    · rw [off y hy]
      omega
    · unfold spansDisjoint
      rw [off x hx, off y hy, h8]
      omega
  have d0 (s : SvmState) (v x : UInt64) (hx : x.toNat ≤ 40) (ne : 8 ≤ x.toNat) :
      (s.writeU64 (ctx + x) v).readU64 ctx = s.readU64 ctx := by
    simpa only [u64_add_0] using disj s v x 0 hx (by decide) (Or.inr ne)
  have s0 (s : SvmState) (v y : UInt64) (hy : y.toNat ≤ 40) (ne : 8 ≤ y.toNat) :
      (s.writeU64 ctx v).readU64 (ctx + y) = s.readU64 (ctx + y) := by
    simpa only [u64_add_0] using disj s v 0 y (by decide) hy (Or.inl ne)
  have arrEq : arr = ctx + 40 := UInt64.toNat_inj.mp (by
    rw [off 40 (by decide), h40]
    omega)
  dsimp only
  rw [freshSetupState_sp]
  let b := ({ ({ t with stackSp := arr }).writeU64 arr mkt with stackSp := ctx }).writeU64 ctx pid
  let a := (((b.writeU64 (ctx + 8) arr).writeU64 (ctx + 16) 1).writeU64 (ctx + 24) 0).writeU64 (ctx + 32) 0
  change a.readU64 ctx = pid ∧ a.readU64 (ctx + 8) = arr ∧ a.readU64 (ctx + 16) = 1 ∧ a.readU64 arr = mkt
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [a]
    rw [d0 _ _ 32 (by decide) (by decide), d0 _ _ 24 (by decide) (by decide),
      d0 _ _ 16 (by decide) (by decide), d0 _ _ 8 (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [a]
    rw [disj _ _ 32 8 (by decide) (by decide) (by decide), disj _ _ 24 8 (by decide) (by decide) (by decide),
      disj _ _ 16 8 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · dsimp only [a]
    rw [disj _ _ 32 16 (by decide) (by decide) (by decide), disj _ _ 24 16 (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ _ _
  · rw [arrEq]
    dsimp only [a]
    rw [disj _ _ 32 40 (by decide) (by decide) (by decide), disj _ _ 24 40 (by decide) (by decide) (by decide),
      disj _ _ 16 40 (by decide) (by decide) (by decide), disj _ _ 8 40 (by decide) (by decide) (by decide),
      s0 _ _ 40 (by decide) (by decide), ← arrEq]
    exact SvmState.readU64_writeU64_same _ _ _

/-- Program-id bytes lie beyond every account data allocation. -/
theorem bundle_progId_stable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {s : SvmState} {dirty : List Nat} (fr : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    {i : Fin n} (nd : b.nonDup i = true) : readPubkey s b.progIdPtr = pid := by
  have bounds := b.disj_progId nd
  have info := b.slot_info nd
  have vp : SpanValid b.progIdPtr 32 := ⟨by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega, by change b.progIdPtr.toNat + 32 < 2 ^ 64
              omega⟩
  have eq := fr.readPubkey_outside vp (off := 0) (by decide) (by
    rintro x hx ⟨j, _, nj, hj⟩
    have bj := b.disj_progId nj
    have ij := b.slot_info nj
    have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    simp only [u64_add_0] at hx
    change b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 at hx
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hj
    change (b.dataPtr j.val).toNat = _ at dp
    omega)
  rw [u64_add_0] at eq
  exact eq.trans b.lift_progId

/-- Settlement preserves all arithmetic bounds required by the live freshness verifier. -/
theorem Mode0Data.settledFits {M H L slot} (h : Mode0Data M H L slot) {nM nI : UInt64}
    (mm : nM.toNat = newMarginNat L M M.mmBps) (im : nI.toNat = newMarginNat L M M.imBps) :
    SyncFits (settledLeg L M slot nM nI) { M with status := STATUS_WINDDOWN }
      (settledHeader H L nM nI) := by
  have bm := tot_back (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) nM
    (mm ▸ h.fits.2.2.2.2.2.1)
  have bi := tot_back (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) nI
    (im ▸ h.fits.2.2.2.2.2.2.1)
  refine ⟨h.fits.1, h.fits.2.1, h.fits.2.2.1, h.fits.2.2.2.1, h.fits.2.2.2.2.1,
    bm.symm ▸ h.fits.2.2.2.2.2.1, bi.symm ▸ h.fits.2.2.2.2.2.2.1, Nat.zero_le _, ?_⟩
  simpa only [settledHeader, UInt64.toNat_zero, Nat.zero_add, h.noCapital] using h.fits.2.2.2.2.2.2.2.2

open LeanSVM.Verify.TxCommitFrame

/-- The three typed data regions inherit the canonical bundle's account separation. -/
theorem mode0_bundle_frame {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (ds : Dex.size.toNat ≤ (b.acct 0).data.size)
    (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) :
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
  ⟨(ConstructiveChainAuto.slotFacts b (by decide) (nd 0)).spanValid ds,
    (ConstructiveChainAuto.slotFacts b (by decide) (nd 1)).spanValid ms,
    (ConstructiveChainAuto.slotFacts b (by decide) (nd 2)).spanValid fs,
    b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) ds ms,
    b.lift_disj_data (i := 0) (j := 2) (by decide) (nd 0) (nd 2) ds fs,
    b.lift_disj_data (i := 1) (j := 2) (by decide) (nd 1) (nd 2) ms fs⟩

/-- Account checks for the three typed records, without requiring any signature. -/
theorem mode0_bundle_checks {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (wr : ∀ j : Fin 7, j.val < 3 → metaIsWritable metas (b.key j) = true)
    {d m f : ChainAcct} (hd : c.accts (b.key 0) = some d) (hm : c.accts (b.key 1) = some m)
    (hf : c.accts (b.key 2) = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) :
    TypedLiqMode1.checkDMP (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok () b.sPre := by
  unfold TypedLiqMode1.checkDMP TypedTradeWire1.DMPChecks
  exact bind_step (writable b (i := 0) (nd 0) (wr 0 (by decide)))
    (bind_step (writable b (i := 1) (nd 1) (wr 1 (by decide)))
    (bind_step (writable b (i := 2) (nd 2) (wr 2 (by decide)))
    (bind_step (owned_magic b (i := 0) (nd 0) hd owner.1 size.1 (by decide) magic.1)
    (bind_step (owned_magic b (i := 1) (nd 1) hm owner.2.1 size.2.1 (by decide) magic.2.1)
      (owned_magic b (i := 2) (nd 2) hf owner.2.2 size.2.2 (by decide) magic.2.2)))))

/-- Vault validation uses only the three canonical keys and the DEX's immutable links. -/
theorem mode0_bundle_vault {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) {D : Dex} (rd : Dex.read b.sPre (b.dataPtr 0) = D)
    (mint : D.quoteMint = b.key 4) (vault : D.vaultPda = b.key 5)
    (token : b.key 6 = LeanSVM.Verify.splTokenProgId)
    (mintOwner : (b.acct 4).owner = b.key 6) (vaultOwner : (b.acct 5).owner = b.key 6) :
    checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) b.sPre = .ok () b.sPre := by
  have key (j : Fin 7) := b.lift_read_keyPtr (i := j) (nd j)
  unfold checkDexVaultAndMint
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 6)).2.2.1, rfl⟩) ?_
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 4)).2.2.1, rfl⟩) ?_
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 5)).2.2.1, rfl⟩) ?_
  refine bind_step ((TypedVaultSpecs.kernel_checkToken_iff ..).mpr ⟨Or.inl ((key 6).trans token), rfl⟩) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr
    ⟨(key 4).trans (mint.symm.trans (congrArg Dex.quoteMint rd).symm), rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr
      ⟨(key 5).trans (vault.symm.trans (congrArg Dex.vaultPda rd).symm), rfl⟩) ?_)
  exact bind_step ((requireKeyEq_ok_iff ..).mpr
    ⟨(b.slot_info (nd 4)).2.2.2.2.1.trans (mintOwner.trans (key 6).symm), rfl⟩)
    ((requireKeyEq_ok_iff ..).mpr
      ⟨(b.slot_info (nd 5)).2.2.2.2.1.trans (vaultOwner.trans (key 6).symm), rfl⟩)

/-- Lift the liquidation footprint into the three changed data slots of a seven-account bundle. -/
theorem mode0_wall_slots {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) {idx : UInt64} (hi : idx.toNat < 8)
    {x : Ptr} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  change dirtyData b [0, 1, 2] x
  rcases hx with hd | hm | hp | hl
  · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hd
  · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
  · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
      (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
  · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
    change (legPtrAt (b.dataPtr 2) idx).toNat ≤ x.toNat ∧
      x.toNat < (legPtrAt (b.dataPtr 2) idx).toNat + 104 at hl
    rw [legPtrAt_toNat pf hi] at hl
    change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
    omega

/-- A seven-slot bundle supplies the settled live leg from its one-element stack array. -/
theorem mode0_bundle_supplied {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat = (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size)
    (own : (b.acct 1).owner = pid) {sIn : SvmState}
    (clock : MemStackOr b.sPre sIn (fun _ => False)) {D M H L i slot}
    (hi : i.toNat < 8) (key : L.market = b.key 1) (magic : M.magic = MAGIC_MARKET)
    (h : Mode0Data M H L slot) (t : SvmState) (nM nI : UInt64) (room : StackRoom t 208)
    (ct : Ctx sIn t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i)
      D { M with status := STATUS_WINDDOWN } (settledHeader H L nM nI) (settledLeg L M slot nM nI))
    (mm : nM.toNat = newMarginNat L M M.mmBps) (im : nI.toNat = newMarginNat L M M.imBps) :
    let a := freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t
    Nonempty (SuppliedLiveLeg (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) a.stackSp slot a) := by
  let a := freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t
  change Nonempty (SuppliedLiveLeg (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) a.stackSp slot a)
  have aeq : freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t = a := rfl
  clear_value a
  obtain ⟨_, _, _, amem⟩ := freshSetup_exists (b.slotPtr 1) b.progIdPtr 0 0 t (room.mono (by omega))
  rw [aeq] at amem
  have ca := ct.stackOnly (s' := a) (pf.leg hi) amem
  have writes : MemStackOr b.sPre a (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clock ((op17_wall_of_ctx (pf.leg hi) ca).weaken fun _ =>
      mode0_wall_slots b nd pf ds (Nat.le_of_eq ms) fs hi)
  have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (nd 1))
  have prog := bundle_progId_stable b writes (nd 1)
  have reads := freshSetup_reads (b.slotPtr 1) b.progIdPtr t room
  dsimp only at reads
  rw [aeq] at reads
  obtain ⟨rpid, rarr, rcount, rmarket⟩ := reads
  have nz : b.slotPtr 1 ≠ 0 := by
    intro hz
    have lo := (b.slot_info (nd 1)).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat at lo
    rw [hz] at lo
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) lo
  refine ⟨⟨b.slotPtr 1, b.slotPtr 1, ?_, Or.inl ⟨nz, rfl⟩, nz, ?_⟩⟩
  · rw [rcount, rarr, ite_eq_left (by decide)]
    rw [findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    have eq : readPubkey a (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey a (legPtrAt (b.dataPtr 2) i + Leg.marketOff) :=
      hdr.1.trans (key.symm.trans (congrArg Leg.market ca.rl).symm)
    refine bind_step (a := b.slotPtr 1) (t := a) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x a) rmarket
    · exact bind_step (fwd_pubkeyEq_true _ _ a eq).run rfl
  · have rM : Market.read a (AccountView.dataPtr (b.slotPtr 1)) =
        { M with status := STATUS_WINDDOWN } := ca.rm
    refine ⟨(pf.leg hi).vl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rpid]
      exact hdr.2.1.trans (own.trans prog.symm)
    · exact hdr.2.2.1.trans (ms ▸ UInt64.ofNat_toNat)
    · exact (congrArg Market.magic rM).trans magic
    · rw [ca.rl]
      exact h.openLeg
    · rw [ca.rl]
      exact h.risk
    · rw [ca.rl]
      rfl
    · rw [ca.rl, rM]
      rfl
    · rw [rM]
      exact h.oracle
    · simp only [ca.rl, rM, settledLeg]
      by_cases eq : M.lastOracleSlot = slot
      · simp only [eq, beq_self_eq_true, ↓reduceIte, Bool.or_true]
      · simp only [beq_false_of_ne eq, bne_iff_ne.mpr eq, Bool.true_or]
    · rw [ca.rl, rM]
      exact mm
    · rw [ca.rl, rM, ca.rh]
      exact h.settledFits mm im

end Percolator.Verify.TypedLiqForwardHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqForwardHelpers."
