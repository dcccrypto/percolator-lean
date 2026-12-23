import Percolator.Verify.TypedLiqForwardHelpers

namespace Percolator.Verify.TypedLiqMode1Helpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers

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
theorem ceilAlloc {a b d r : UInt64}
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : t.txDataAllocated = s.txDataAllocated := by
  unfold LeanSVM.Math.mulDiv64Ceil at run
  obtain ⟨_, _, guard, afterGuard⟩ := (bind_ok_iff ..).mp run
  obtain rfl := ((require_ok_iff ..).mp guard).2
  split at afterGuard
  · exact congrArg SvmState.txDataAllocated ((pure_ok_iff ..).mp afterGuard).2
  obtain ⟨q, u, floor, tail⟩ := (bind_ok_iff ..).mp afterGuard
  obtain rfl := SvmPeel.PureOp.pureM _ _ _ tail
  rcases mulDiv64_state_eq _ _ _ _ _ _ floor with rfl | rfl
  all_goals rfl
open Core.Kernels in
/-- `computeMarginWithAdlFloor` succeeds when its intermediate rounded notional and final
requirement-plus-ADL-dust sum both fit in `u64`. -/
theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧ t.txDataAllocated = s.txDataAllocated := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], rfl⟩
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
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl), (ceilAlloc r2).trans (ceilAlloc r1)⟩
/-- `effQtyCeil` always succeeds (its ceiling quotient is at most `rawB`). -/
theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧ s'.txDataAllocated = s.txDataAllocated := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, rfl⟩
  split
  · exact ⟨_, _, rfl, rfl⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h, ceilAlloc h⟩
open Core.Kernels in
/-- Run the same three arithmetic calls used by an active margin sync and its later freshness check. -/
theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧ t.txDataAllocated = s.txDataAllocated ∧
      (adjusted L M nM).toNat = newMarginNat L M M.mmBps ∧ (adjusted L M nI).toNat = newMarginNat L M M.imBps := by
  obtain ⟨eff, a, run, alloc⟩ := effQtyCeil_ok L.rawBasis (oiOf L M) (basisOf L M) (room.mono (by omega))
  obtain ⟨eq, step⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr]
  have margin (bps) (fit : reqOf L M bps + dustOf L M < 2 ^ 64) {st} (r : MathSpecs.StackRoom st 16) := by
    exact cmaf_ok eff (oiOf L M) (basisOf L M) M.markPrice bps M.minMm r (value ▸ notional) (value ▸ fit)
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) step.1
  obtain ⟨nM, b, runM, allocM⟩ := margin M.mmBps mm roomA
  obtain ⟨mVal, stepM⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (step.trans stepM).1
  obtain ⟨nI, t, runI, allocI⟩ := margin M.imBps im roomB
  obtain ⟨iVal, stepI⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, step, stepM, stepI, allocI.trans (allocM.trans alloc),
    newMargin_toNat value mVal rfl, newMargin_toNat value iVal rfl⟩
theorem afterSet {set : SolanaM Unit} {k : Unit → SolanaM α} {C : SvmState → Prop} {Q : α → SvmState → Prop}
    (write : ∃ t, set s = .ok () t ∧ t.stackSp = s.stackSp ∧ C t)
    (next : ∀ t, C t → ExecAuto.ExecOk (k ()) t Q) : ExecAuto.ExecOk (set >>= k) s Q :=
  match write with | ⟨t, run, _, post⟩ => ExecAuto.ExecOk.bind_of_eq run (next t post)
open Core.Kernels in
/-- `syncLegMargins` on an open leg runs to completion when the margin arithmetic fits. -/
theorem sync_act (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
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
  obtain ⟨eff, sA, n0, sB, n1, sC, hEffRun, hCm1, hCm2, hEffStep, hCm1S, hCm2S, _, mm, im⟩ :=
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
end StandaloneArithmetic

/-- The leg after `creditLegRaw` initialises a flat leg's side and entry `K` and adds `rawAdd`. -/
def creditedLeg (L : Leg) (M : Market) (side : UInt8) (rawAdd : UInt64) : Leg :=
  { L with side := side, rawBasis := L.rawBasis + rawAdd, entryK := if side = SIDE_LONG then M.kLong else M.kShort }

/-- Crediting a flat leg: the side and entry `K` are initialised, the market gains one active leg, `rawAdd` is
added, and the margin sync (whose arithmetic must fit) yields the exact `syncLegMargins` post-state. -/
theorem creditLegRaw_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8)
    (curSlot : UInt64) (side : UInt8) (rawAdd : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (room : StackRoom s 40)
    (flat : L.side = SIDE_FLAT) (open' : side ≠ SIDE_FLAT) (cnt : M.activeLegs.toNat + 1 < 2 ^ 64)
    (ovf : L.rawBasis.toNat + rawAdd.toNat < 2 ^ 64) (pos : 0 < L.rawBasis.toNat + rawAdd.toNat)
    (fits : SyncFits (creditedLeg L M side rawAdd) { M with activeLegs := M.activeLegs + 1 } H) :
    ∃ t nM nI, creditLegRaw m p k side rawAdd curSlot s = .ok () t ∧
      nM.toNat = newMarginNat (creditedLeg L M side rawAdd) { M with activeLegs := M.activeLegs + 1 } M.mmBps ∧
      nI.toNat = newMarginNat (creditedLeg L M side rawAdd) { M with activeLegs := M.activeLegs + 1 } M.imBps ∧
      Ctx s0 t d m p (legPtrAt p k) D { M with activeLegs := M.activeLegs + 1 }
        { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
                 totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
                 capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
                 totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
        { creditedLeg L M side rawAdd with
          cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0,
          postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0),
          lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 } := by
  have f := pf.leg hk
  obtain ⟨s1, r1, p1, c1⟩ := ctx_set_Leg_side f c side
  have ek : loadU64 m (if side == SIDE_LONG then Market.kLongOff else Market.kShortOff) s1 =
      .ok (if side = SIDE_LONG then M.kLong else M.kShort) s1 := by
    by_cases h : side = SIDE_LONG
    · simpa [h] using (loadU64_ok_iff m Market.kLongOff M.kLong s1 s1).mpr ⟨congrArg Market.kLong c1.rm.symm, rfl⟩
    · simpa [h] using (loadU64_ok_iff m Market.kShortOff M.kShort s1 s1).mpr ⟨congrArg Market.kShort c1.rm.symm, rfl⟩
  obtain ⟨s2, r2, p2, c2⟩ := ctx_set_Leg_entryK f c1 (if side = SIDE_LONG then M.kLong else M.kShort)
  obtain ⟨a, s3, r3, p3, c3⟩ : ∃ a s3, Market.add_activeLegs m 1 Err.arithmeticOverflow s2 = .ok a s3 ∧
      s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p k) D { M with activeLegs := M.activeLegs + 1 } H
        { L with side := side, entryK := if side = SIDE_LONG then M.kLong else M.kShort } := by
    obtain ⟨a, s3, h⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := Market.activeLegsOff)
      (delta := 1) (s := s2)
      (by
        rw [show s2.readU64 (m + Market.activeLegsOff) = M.activeLegs from congrArg Market.activeLegs c2.rm]
        exact cnt)
    obtain ⟨rd, -, -, -, w⟩ := Market.read_after_add_activeLegs _ _ _ _ _ f.vm h
    exact ⟨a, s3, h, ((addU64AtErr_ok_iff ..).mp h).2.2.2 ▸ rfl, c2.wM f (by decide) (by decide) (c2.rm ▸ rd) w⟩
  obtain ⟨b, s4, r4, p4, c4⟩ : ∃ b s4, Leg.add_rawBasis (legPtrAt p k) rawAdd Err.arithmeticOverflow s3 = .ok b s4 ∧
      s4.stackSp = s3.stackSp ∧
      Ctx s0 s4 d m p (legPtrAt p k) D { M with activeLegs := M.activeLegs + 1 } H
        (creditedLeg L M side rawAdd) := by
    obtain ⟨b, s4, h⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := legPtrAt p k) (off := Leg.rawBasisOff)
      (delta := rawAdd) (s := s3)
      (by
        rw [show s3.readU64 (legPtrAt p k + Leg.rawBasisOff) = L.rawBasis from congrArg Leg.rawBasis c3.rl]
        exact ovf)
    obtain ⟨rd, -, -, -, w⟩ := Leg.read_after_add_rawBasis _ _ _ _ _ f.vl h
    exact ⟨b, s4, h, ((addU64AtErr_ok_iff ..).mp h).2.2.2 ▸ rfl, c3.wL f (by decide) (by decide)
      (rd.trans (congrArg (fun l : Leg => { l with rawBasis := l.rawBasis + rawAdd }) c3.rl)) w⟩
  have room4 : StackRoom s4 40 := room.of_sp_eq (p4.trans (p3.trans (p2.trans p1)))
  obtain ⟨_, u, sync, -⟩ := sync_act pf hk curSlot c4 room4 open'
    (by
      change 0 < (L.rawBasis + rawAdd).toNat
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt ovf]
      exact pos) fits
  obtain ⟨nM, nI, hM, hI, cs, -⟩ := syncLegMargins_spec pf hk curSlot s4 u c4.rd c4.rm c4.rh c4.rl room4 sync
  refine ⟨u, nM, nI, ?_, hM, hI, c4.trans cs⟩
  unfold creditLegRaw
  refine bind_step (fieldRun Leg.side c.rl) ?_
  rw [ite_eq_left (by simp [flat])]
  exact bind_step r1 (bind_step ek (bind_step r2 (bind_step r3 (bind_step r4 sync))))

theorem verifyLegFreshAgainstMkt_locked_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (h : LiveMarketFacts p lp mkt pid slot s) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).imBps) :
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, effStep, mmStep, imStep, -, mm, im⟩ :=
    openMargins h.openSide h.positive room h.fits.1 h.fits.2.2.1 h.fits.2.2.2.2.1
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr h.legSpan
    (effStep.2.1.trans_same mmStep.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr h.legSpan
    ((effStep.2.1.trans_same mmStep.2.1).trans_same imStep.2.1) (by simp)
  have mmEq := UInt64.toNat_inj.mp (h.mm.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr h.openSide, Bool.true_and] at mmEq imE
  have k := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side
    Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  refine ⟨e, ?_, (effStep.trans mmStep).trans imStep⟩
  unfold verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr h.bankrupt
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr h.entry
  have cm := beq_iff_eq.mpr mmEq
  have ci := beq_iff_eq.mpr imE
  have magic := beq_iff_eq.mpr h.magic
  have size := beq_iff_eq.mpr h.size
  have post := h.postOracle
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (requireYoungPrice_run (fun _ _ => h.oracleFresh)) ?_
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)
  simp only [bk, Bool.or_true, ↓reduceIte]
  repeat' first
    | exact guard ci
    | exact guard cm
    | refine bind_step (requireYoungPrice_run (fun _ _ => h.oracleFresh)) ?_
    | refine bind_step (guard (by first | assumption | rfl)) ?_
    | refine bind_step (fieldRun Leg.cachedMm lb) ?_
    | refine bind_step (fieldRun Leg.cachedIm le) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | exact (rfl : pure () e = .ok () e)

theorem verifyLegMktFresh_locked_exists {p lp ctx slot : Ptr} {s : SvmState}
    (h : SuppliedLiveLeg p lp ctx slot s) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr h.market)) (Market.read s (AccountView.dataPtr h.market)).imBps) :
    ∃ t, verifyLegMktFresh p lp ctx slot true s = .ok () t ∧ StepOK s t 40 := by
  obtain ⟨t, run, step⟩ := verifyLegFreshAgainstMkt_locked_exists h.facts room imEq
  refine ⟨t, ?_, step⟩
  unfold verifyLegMktFresh
  repeat' refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  simp only [FreshCtx.progIdOff, FreshCtx.mktArrOff, FreshCtx.nArrOff,
    FreshCtx.trailStartOff, FreshCtx.trailCntOff, u64_add_0]
  rw [← TypedLiqPhases.ite_bind_solana]
  refine bind_step h.array ?_
  have hn := bne_iff_ne.mpr h.nonzero
  rcases h.supplied with ⟨hit, eq⟩ | ⟨hit, count, lookup⟩
  · rw [ite_eq_left (bne_iff_ne.mpr hit)]
    rw [← eq]
    exact bind_step rfl (bind_step (guard hn) run)
  · rw [hit, ite_eq_right (by decide), ite_eq_left count]
    exact bind_step lookup (bind_step (guard hn) run)

/-- With every leg at or after `idx` inactive or flat, the locked freshness scan is a no-op. -/
theorem checkAllLegsLockedLoop_skip (p ctx cur idx : UInt64) (s : SvmState)
    (skip : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) :
    checkAllLegsFreshLoop p ctx cur idx true s = .ok () s := by
  rw [checkAllLegsFreshLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    rfl
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have _hn := succ_toNat h8
    obtain ⟨t, next, ht⟩ : ∃ t, checkAllLegsFreshLoop p ctx cur (idx + 1) true s = .ok () t ∧ t = s :=
      ⟨s, checkAllLegsLockedLoop_skip p ctx cur (idx + 1) s (fun j hj hj8 => skip j (by omega) hj8), rfl⟩
    rw [ht] at next
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · change s.readU8 _ = 0 at ha
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [ha]
        decide
      svm_fwd using [next]
    · have hs := (skip idx (Nat.le_refl _) h8).resolve_left ha
      change s.readU8 _ ≠ 0 at ha
      change s.readU8 _ = SIDE_FLAT at hs
      have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr ha
      have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
        rw [hs]
        decide
      svm_fwd using [next]
termination_by 8 - idx.toNat
decreasing_by
  have h8 := lt8_of_not_ge hi
  have _hn := succ_toNat h8
  omega

/-- Locked freshness scan of a portfolio whose only live leg is `k`, with that leg's market check given as a run. -/
theorem checkAllLegsLockedLoop_single (p ctx cur k idx : UInt64) (hk : k.toNat < 8) (s u : SvmState)
    (le : idx.toNat ≤ k.toNat) (nz : ctx ≠ 0)
    (others : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → j ≠ k →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (same : ∀ j : UInt64, j.toNat < 8 → Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (act : (Leg.read s (legPtrAt p k)).active ≠ 0) (live : (Leg.read s (legPtrAt p k)).side ≠ SIDE_FLAT)
    (stamp : (Leg.read s (legPtrAt p k)).lastRefreshSlot = cur)
    (bk : (Leg.read s (legPtrAt p k)).bankruptMark = 0)
    (lock : (Leg.read s (legPtrAt p k)).cachedMm.toNat ≤ (Leg.read s (legPtrAt p k)).lockedMm.toNat)
    (verify : verifyLegMktFresh p (legPtrAt p k) ctx cur true s = .ok () u) :
    checkAllLegsFreshLoop p ctx cur idx true s = .ok () u := by
  rw [checkAllLegsFreshLoop]
  have h8 : idx.toNat < 8 := by omega
  have hi : ¬ idx ≥ MAX_LEGS := fun h => by
    have := UInt64.le_iff_toNat_le.mp h
    change 8 ≤ idx.toNat at this
    omega
  simp only [hi, ↓reduceDIte]
  have _hn := succ_toNat h8
  by_cases eq : idx = k
  · subst eq
    obtain ⟨t, next, ht⟩ : ∃ t, checkAllLegsFreshLoop p ctx cur (idx + 1) true u = .ok () t ∧ t = u :=
      ⟨u, checkAllLegsLockedLoop_skip p ctx cur (idx + 1) u (fun j hj hj8 => by
        rw [same j hj8]
        exact others j (by omega) hj8 (fun e => by
          subst e
          omega)), rfl⟩
    rw [ht] at next
    change s.readU8 _ ≠ 0 at act
    change s.readU8 _ ≠ SIDE_FLAT at live
    change s.readU64 _ = cur at stamp
    change s.readU8 _ = 0 at bk
    change (s.readU64 (legPtrAt p idx + Leg.cachedMmOff)).toNat ≤ (s.readU64 (legPtrAt p idx + Leg.lockedMmOff)).toNat
      at lock
    have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr act
    have hsb : (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := bne_iff_ne.mpr live
    have hcur : (s.readU64 (legPtrAt p idx + Leg.lastRefreshSlotOff) == cur) = true := beq_iff_eq.mpr stamp
    have hlock : (s.readU8 (legPtrAt p idx + Leg.bankruptMarkOff) == 0 &&
        decide (s.readU64 (legPtrAt p idx + Leg.lockedMmOff) ≥
          s.readU64 (legPtrAt p idx + Leg.cachedMmOff))) = true := by
      simpa [bk, UInt64.le_iff_toNat_le] using lock
    have hn : (ctx != 0) = true := bne_iff_ne.mpr nz
    svm_fwd using [verify, next]
  · have lt : idx.toNat < k.toNat := Nat.lt_of_le_of_ne le (fun h => eq (UInt64.toNat_inj.mp h))
    obtain ⟨t, next, ht⟩ : ∃ t, checkAllLegsFreshLoop p ctx cur (idx + 1) true s = .ok () t ∧ t = u :=
      ⟨u, checkAllLegsLockedLoop_single p ctx cur k (idx + 1) hk s u (by omega) nz
        (fun j hj hj8 ne => others j (by omega) hj8 ne) same act live stamp bk lock verify, rfl⟩
    rw [ht] at next
    have hs := others idx (Nat.le_refl _) h8 eq
    by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
    · change s.readU8 _ = 0 at ha
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [ha]
        decide
      svm_fwd using [next]
    · have hs := hs.resolve_left ha
      change s.readU8 _ ≠ 0 at ha
      change s.readU8 _ = SIDE_FLAT at hs
      have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr ha
      have hsb : ¬ (s.readU8 (legPtrAt p idx + Leg.sideOff) != SIDE_FLAT) = true := by
        rw [hs]
        decide
      svm_fwd using [next]
termination_by k.toNat - idx.toNat
decreasing_by
  have _hn := succ_toNat h8
  omega

/-- The IM gate on a keeper portfolio with one live leg: the supplied market verifies the exact margins, every
other leg is inactive or flat, and `capital + totalLockedMm` covers `totalIm`. -/
theorem requirePortfolioIm_single_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8)
    (ctx : Ptr) (cur : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (nz : ctx ≠ 0) (room : StackRoom s 40)
    (other : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (act : L.active ≠ 0) (live : L.side ≠ SIDE_FLAT) (stamp : L.lastRefreshSlot = cur) (bk : L.bankruptMark = 0)
    (lock : L.cachedMm.toNat ≤ L.lockedMm.toNat) (supplied : SuppliedLiveLeg p (legPtrAt p k) ctx cur s)
    (imEq : L.cachedIm.toNat = newMarginNat L (Market.read s (AccountView.dataPtr supplied.market))
      (Market.read s (AccountView.dataPtr supplied.market)).imBps)
    (fit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (cover : H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) :
    ∃ t, requirePortfolioIm p ctx cur s = .ok () t ∧ Ctx s0 t d m p (legPtrAt p k) D M H L := by
  obtain ⟨u, verify, step⟩ := verifyLegMktFresh_locked_exists supplied room (by
    rw [c.rl]
    exact imEq)
  have cu := c.stackOnly (pf.leg hk) step.2.1
  have same (j : UInt64) (hj : j.toNat < 8) : Leg.read u (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
    by_cases e : j = k
    · subst e
      exact cu.rl.trans c.rl.symm
    · exact (Ctx.other_leg pf hk hj (Ne.symm e) cu).trans (Ctx.other_leg pf hk hj (Ne.symm e) c).symm
  have loop := checkAllLegsLockedLoop_single p ctx cur k 0 hk s u (Nat.zero_le _) nz (fun j _ hj ne => other j hj ne)
    same (c.rl ▸ act) (c.rl ▸ live) (c.rl ▸ stamp) (c.rl ▸ bk) (c.rl ▸ lock) verify
  refine ⟨u, ?_, cu⟩
  unfold requirePortfolioIm
  refine bind_step loop (bind_step (fieldRun PortfolioHeader.capital cu.rh)
    (bind_step (fieldRun PortfolioHeader.totalLockedMm cu.rh) (bind_step (checkedAdd64_succeeds _ _ u fit)
    (bind_step (fieldRun PortfolioHeader.totalIm cu.rh) (guard ?_)))))
  simpa [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt fit] using cover

/-- Mode 1 target-side full close: the debited leg is freed to `zeroLeg`, the market loses one active leg,
and the header drops the leg's cached margins. Siblings, DEX and OI/rawBasis fields are untouched. -/
theorem debitFreeK_settled_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 40) (active : L.active ≠ 0)
    (pnl : L.posPnl = 0) (lock : L.lockedMm = 0) (count : 1 ≤ M.activeLegs.toNat)
    (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
    (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, TypedLiqPhases.debitFreeK m p i L.rawBasis curSlot s = .ok () t ∧
      Dex.read t d = D ∧ Market.read t m = { M with activeLegs := M.activeLegs - 1 } ∧
      PortfolioHeader.read t p =
        { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
                 totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0 } ∧
      Leg.read t (legPtrAt p i) = zeroLeg ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s0 (legPtrAt p j)) ∧
      MemStackOr s0 t (Op17Wall d m p (legPtrAt p i)) := by
  have f := pf.leg hi
  obtain ⟨b, raw, spb, cb⟩ := ctx_set_Leg_rawBasis f c 0
  obtain ⟨e, side, spe, ce⟩ := ctx_set_Leg_side f cb SIDE_FLAT
  obtain ⟨_, v, debit, spv, cv⟩ := ctx_sub_Market_activeLegs f ce 1 count
  have roomV : StackRoom v 40 := room.of_sp_eq (spv.trans (spe.trans spb))
  obtain ⟨u, nM, nI, sync, _, _, _, flat, cu, _⟩ := sync_run pf hi curSlot cv roomV (Or.inl rfl) mm im
    (by simpa only [lock, UInt64.toNat_zero] using Nat.zero_le H.totalLockedMm.toNat) cap
  obtain ⟨rfl, rfl⟩ := flat rfl
  obtain ⟨t, free⟩ := op17_freeLeg_total p i u
  obtain ⟨writes, zero, _, other, hdr, dex, mkt⟩ := freeLegIfEmpty_spec pf i hi u t free
  have z : Leg.read t (legPtrAt p i) = zeroLeg := zero (cu.rl ▸ by simp [active, pnl, lock, lockRebal])
  refine ⟨t, ?_, dex.trans cu.rd, mkt.trans cu.rm, ?_, z, fun j hj ne => ?_, ?_⟩
  · have db : debitLegRaw m p i L.rawBasis curSlot s = .ok () u := by
      unfold debitLegRaw
      refine bind_step (fieldRun Leg.rawBasis c.rl) ?_
      simp only [UInt64.sub_self, beq_self_eq_true, ↓reduceIte]
      exact bind_step raw (bind_step side (bind_step debit sync))
    exact bind_step db free
  · rw [hdr, cu.rh]
    simp [lock, lockRebal]
  · exact (other j hj ne).trans (Ctx.other_leg pf hi hj (Ne.symm ne) cu ▸ rfl)
  · exact (op17_wall_of_ctx f cu).trans_same (MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes)
/-- Settling a freshly allocated flat leg is a no-op on balances: zero shortfall, and only the freshness
stamp, bankrupt mark and post-oracle flag change. -/
theorem settleAndRefreshLeg_flat_exists {d m p : Ptr} (pf : PFrame d m p) {i : UInt64}
    (hi : i.toNat < 8) (curSlot : UInt64) (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (room : StackRoom s 48) (flat : L.side = SIDE_FLAT) (pnl : L.posPnl = 0) (lock : L.lockedMm = 0)
    (cm : L.cachedMm = 0) (ci : L.cachedIm = 0) (mm : H.totalMm.toNat + M.minMm.toNat < 2 ^ 64)
    (im : H.totalIm.toNat + M.minMm.toNat < 2 ^ 64) (cap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, settleAndRefreshLeg d m p i curSlot ab s = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p i) D M H
        { L with lastRefreshSlot := curSlot, bankruptMark := 0,
                 postOracle := if M.lastOracleSlot == curSlot then 1 else 0 } ∧ t.stackSp = s.stackSp := by
  have f := pf.leg hi
  obtain ⟨v, put, spv, cv⟩ := ctx_set_Leg_posPnl f c 0
  obtain ⟨u, nM, nI, sync, spu, _, _, zero, cu, _⟩ := sync_run pf hi curSlot cv (room.mono (by omega) |>.of_sp_eq spv)
    (Or.inl flat) (by simpa [cm] using mm) (by simpa [ci] using im)
    (by simp [lock]) cap
  obtain ⟨rfl, rfl⟩ := zero flat
  refine ⟨u, ?_, ?_, ?_⟩
  · unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    simp only [flat, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [pnl]
    exact bind_step (rfl : realizeWinnerPnl d m p 0 s = .ok 0 s) (bind_step put (bind_step sync rfl))
  · simpa [lock, cm, ci, pnl, lockRebal] using cu
  · exact spu.trans spv
/-- With no active leg of market `mid` at or after `idx`, the lookup scan returns `MAX_LEGS`. -/
theorem findLegLoop_miss (p mid idx : UInt64) (s : SvmState)
    (miss : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid) :
    findLegLoop p mid idx s = .ok MAX_LEGS s := by
  rw [findLegLoop]
  by_cases hi : idx ≥ MAX_LEGS
  · simp only [hi, ↓reduceDIte]
    rfl
  · simp only [hi, ↓reduceDIte]
    have h8 := lt8_of_not_ge hi
    have _hn := succ_toNat h8
    have next := findLegLoop_miss p mid (idx + 1) s (fun j hj hj8 => miss j (by omega) hj8)
    rcases miss idx (Nat.le_refl _) h8 with ha | hm
    · change s.readU8 _ = 0 at ha
      have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
        rw [ha]
        decide
      svm_fwd using [fwd_of_eq next]
    · change s.readU64 _ ≠ mid at hm
      have hmb : ¬ (s.readU64 (legPtrAt p idx + Leg.marketIdOff) == mid) = true := by simpa using hm
      by_cases ha : (Leg.read s (legPtrAt p idx)).active = 0
      · change s.readU8 _ = 0 at ha
        have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := by
          rw [ha]
          decide
        svm_fwd using [fwd_of_eq next]
      · change s.readU8 _ ≠ 0 at ha
        have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) != 0) = true := bne_iff_ne.mpr ha
        svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by
  have h8 := lt8_of_not_ge hi
  have _hn := succ_toNat h8
  omega

/-- With every slot below `k` occupied and slot `k` free, the free-slot scan returns `k`. -/
theorem findEmptySlotLoop_hit (p k idx : UInt64) (s : SvmState) (le : idx.toNat ≤ k.toNat) (hk : k.toNat < 8)
    (occ : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < k.toNat → (Leg.read s (legPtrAt p j)).active ≠ 0)
    (free : (Leg.read s (legPtrAt p k)).active = 0) : findEmptySlotLoop p idx s = .ok k s := by
  rw [findEmptySlotLoop]
  have hi : ¬ idx ≥ MAX_LEGS := fun h => by
    have := UInt64.le_iff_toNat_le.mp h
    change 8 ≤ idx.toNat at this
    omega
  simp only [hi, ↓reduceDIte]
  by_cases eq : idx = k
  · subst eq
    change s.readU8 _ = 0 at free
    have hab : (s.readU8 (legPtrAt p idx + Leg.activeOff) == 0) = true := beq_iff_eq.mpr free
    svm_fwd
  · have lt : idx.toNat < k.toNat := Nat.lt_of_le_of_ne le (fun h => eq (UInt64.toNat_inj.mp h))
    have _hn := succ_toNat (show idx.toNat < 8 by omega)
    have next := findEmptySlotLoop_hit p k (idx + 1) s (by omega) hk
      (fun j hj hjk => occ j (by omega) hjk) free
    have ha := occ idx (Nat.le_refl _) lt
    change s.readU8 _ ≠ 0 at ha
    have hab : ¬ (s.readU8 (legPtrAt p idx + Leg.activeOff) == 0) = true := by simpa using ha
    svm_fwd using [fwd_of_eq next]
termination_by 8 - idx.toNat
decreasing_by
  have _hn := succ_toNat (show idx.toNat < 8 by omega)
  omega

/-- The freshly initialised leg written by `findOrAllocLegSlot`, keeping `bankruptMark` and `postOracle`. -/
def allocLeg (L : Leg) (mid : UInt64) (key : Pubkey) : Leg :=
  { L with active := 1, side := SIDE_FLAT, marketId := mid, market := key, rawBasis := 0, entryK := K_ZERO,
           posPnl := 0, cachedMm := 0, cachedIm := 0, lastRefreshSlot := 0, lockedMm := 0 }

theorem legFieldFits {lp : Ptr} (vl : SpanValid lp Leg.size) (o : UInt64) (n : Nat) (h : o.toNat + n ≤ 104) :
    (lp + o).toNat + n ≤ 2 ^ 64 := by
  have := vl.2
  have h1 : Leg.size.toNat = 104 := rfl
  rw [UInt64.toNat_add]
  omega

/-- Allocation branch: with no leg of market `mid`, slots below `k` occupied and slot `k` free, the first free
slot is initialised (including the market-key copy) and all header, market, DEX and sibling state is kept. -/
theorem findOrAllocLegSlot_alloc_exists {d m p : Ptr} (pf : PFrame d m p) {k : UInt64} (hk : k.toNat < 8)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p k) D M H L) (key : Ptr) (mid : UInt64) (valid : SpanValid key 32)
    (disj : spansDisjoint key 32 p PflOff.size)
    (miss : ∀ j : UInt64, j.toNat < 8 →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).marketId ≠ mid)
    (occ : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read s (legPtrAt p j)).active ≠ 0) (free : L.active = 0) :
    ∃ t, findOrAllocLegSlot p key mid s = .ok k t ∧
      Ctx s0 t d m p (legPtrAt p k) D M H (allocLeg L mid (readPubkey s key)) ∧ t.stackSp = s.stackSp := by
  have f := pf.leg hk
  have scan := findLegLoop_miss p mid 0 s (fun j _ hj => miss j hj)
  have empty := findEmptySlotLoop_hit p k 0 s (Nat.zero_le _) hk (fun j _ hj => occ j hj) (c.rl ▸ free)
  have fit (o : UInt64) (n : Nat) (h : o.toNat + n ≤ 104 := by decide) := legFieldFits f.vl o n h
  have b2 := fit Leg.marketOff 32
  have dj := TypedKernelInvPfl.legMarket_disj pf hk disj
  have djl : spansDisjoint (legPtrAt p k) Leg.size key 32 := by
    rw [← legLayout_ptr]
    have external : (legLayout.totalSpan p).Disjoint (key, 32) := spansDisjoint_symm disj
    exact (legLayout.elemSpan_within_totalSpan pf.vp hk).disjoint external
  have step {a b : SvmState} {X Y : Leg} {g : FieldSpan} (ca : Ctx s0 a d m p (legPtrAt p k) D M H X)
      (u : Leg.read b (legPtrAt p k) = Y) (w : StructMemWrites (legPtrAt p k) [g] a b)
      (h : g.off.toNat + g.size.toNat ≤ 104) (hm : g ∈ Leg.fieldSpans) :
      Ctx s0 b d m p (legPtrAt p k) D M H Y ∧ readPubkey b key = readPubkey a key :=
    ⟨ca.wL f h hm u w, readPubkey_eq_of_structWrites_disj valid f.vl (fit1 h) (spansDisjoint_symm djl) w⟩
  obtain ⟨s1, r1, p1, c1, k1⟩ : ∃ s1, Leg.set_active (legPtrAt p k) 1 s = .ok () s1 ∧ s1.stackSp = s.stackSp ∧
      Ctx s0 s1 d m p (legPtrAt p k) D M H { L with active := 1 } ∧ readPubkey s1 key = readPubkey s key :=
    have ⟨u, w⟩ := Leg.read_after_set_active (legPtrAt p k) 1 s _ f.vl rfl
    ⟨_, rfl, rfl, step c (u.trans (congrArg (fun l : Leg => { l with active := 1 }) c.rl)) w (by decide) (by decide)⟩
  obtain ⟨s2, r2, p2, c2, k2⟩ : ∃ s2, Leg.set_side (legPtrAt p k) SIDE_FLAT s1 = .ok () s2 ∧ s2.stackSp = s1.stackSp ∧
      Ctx s0 s2 d m p (legPtrAt p k) D M H { L with active := 1, side := SIDE_FLAT } ∧
        readPubkey s2 key = readPubkey s1 key :=
    have ⟨u, w⟩ := Leg.read_after_set_side (legPtrAt p k) SIDE_FLAT s1 _ f.vl rfl
    ⟨_, rfl, rfl, step c1 (u.trans (congrArg (fun l : Leg => { l with side := SIDE_FLAT }) c1.rl)) w
      (by decide) (by decide)⟩
  obtain ⟨s3, r3, p3, c3, k3⟩ : ∃ s3, Leg.set_marketId (legPtrAt p k) mid s2 = .ok () s3 ∧ s3.stackSp = s2.stackSp ∧
      Ctx s0 s3 d m p (legPtrAt p k) D M H { L with active := 1, side := SIDE_FLAT, marketId := mid } ∧
        readPubkey s3 key = readPubkey s2 key :=
    have ⟨u, w⟩ := Leg.read_after_set_marketId (legPtrAt p k) mid s2 _ f.vl rfl
    ⟨_, rfl, rfl, step c2 (u.trans (congrArg (fun l : Leg => { l with marketId := mid }) c2.rl)) w
      (by decide) (by decide)⟩
  obtain ⟨_, s4, copy, -⟩ : ExecAuto.ExecOk (pubkeyCopy (legPtrAt p k + Leg.marketOff) key) s3 (fun _ _ => True) := by
    svm_fwd
  have srcFit : key.toNat + 32 ≤ 2 ^ 64 := by
    have h := valid.2
    change key.toNat + 32 < 2 ^ 64 at h
    omega
  have ⟨u4, w4⟩ := Leg.read_after_copy_market (legPtrAt p k) key s3 s4 f.vl dj srcFit copy
  have c4 := c3.wL f (by decide) (by decide) (u4.trans (congrArg (fun l : Leg => { l with market := readPubkey s3 key })
    c3.rl)) w4
  obtain ⟨s5, r5, p5, c5⟩ := ctx_set_Leg_rawBasis f c4 0
  obtain ⟨s6, r6, p6, c6⟩ := ctx_set_Leg_entryK f c5 K_ZERO
  obtain ⟨s7, r7, p7, c7⟩ := ctx_set_Leg_posPnl f c6 0
  obtain ⟨s8, r8, p8, c8⟩ := ctx_set_Leg_cachedMm f c7 0
  obtain ⟨s9, r9, p9, c9⟩ := ctx_set_Leg_cachedIm f c8 0
  obtain ⟨s10, r10, p10, c10⟩ := ctx_set_Leg_lastRefreshSlot f c9 0
  obtain ⟨s11, r11, p11, c11⟩ := ctx_set_Leg_lockedMm f c10 0
  refine ⟨s11, ?_, ?_, ?_⟩
  · unfold findOrAllocLegSlot
    refine bind_step scan ?_
    rw [ite_eq_right (by decide)]
    refine bind_step empty (bind_step (guard (by simpa [UInt64.lt_iff_toNat_lt, MAX_LEGS] using hk)) ?_)
    exact bind_step r1 (bind_step r2 (bind_step r3 (bind_step copy (bind_step r5 (bind_step r6 (bind_step r7
      (bind_step r8 (bind_step r9 (bind_step r10 (bind_step r11 rfl))))))))))
  · have : readPubkey s3 key = readPubkey s key := (k3.trans k2).trans k1
    simpa only [this, allocLeg] using c11
  · rw [p11, p10, p9, p8, p7, p6, p5, PeelFrameAuto.pubkeyCopy_stackSp copy, p3, p2, p1]

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMode1Helpers."

end Percolator.Verify.TypedLiqMode1Helpers
