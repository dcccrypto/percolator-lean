import Percolator.Verify.TypedLiqMode1
import Percolator.Verify.TypedMultiMarketOutageExit
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.HandlerStepAuto
/-! Constructive exits with live open interest, final-claim dust, and stale-oracle withdrawal. -/

namespace Percolator.Verify.TypedGeneralLiveness
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.ChainLiveness LeanSVM.Input
open AccountView (dataPtr keyPtr ownerPtr)
open Core.Kernels (legPtrAt)
open TxForward WireAuto TxCommitFrame HandlerAuto ConstructiveChainAuto
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel findMktInTrailLoop_first)
open Percolator.TypedAccounts Percolator.Core.Kernels.Specs
theorem pubkeyIsZero_eq (p : Ptr) (s : SvmState) :
    Core.Kernels.pubkeyIsZero p s = .ok (decide (readPubkey s p = Pubkey.zero)) s := (fwd_pubkeyIsZero p s).run
local notation "oiOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.oiLong m) (Market.oiShort m)
local notation "basisOf" l:arg m:arg => ite (Leg.side l = SIDE_LONG) (Market.rawBasisLong m) (Market.rawBasisShort m)
local notation "dustOf" l:arg m:arg => adlDustNat (effNat l m) (UInt64.toNat (oiOf l m)) (UInt64.toNat (basisOf l m))
local notation "reqOf" l:arg m:arg b:arg =>
  marginReqNat (effNat l m) (UInt64.toNat (Market.markPrice m)) (UInt64.toNat b)
local notation "notionalOf" l:arg m:arg => ((effNat l m * UInt64.toNat (Market.markPrice m) + 1000000 - 1) / 1000000)

section Kernels
variable {d m p lp : Ptr} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {i : UInt64}
private theorem legWrites_wall (writes : StructMemWrites lp [⟨0, Leg.size⟩] s t) :
    MemStackOr s t (Op17Wall d m p lp) := MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact Or.inr (Or.inr (Or.inr (by simpa only [inFieldSpan, u64_add_0] using hx)))) writes
/-- Supply the exact one-action run to the typed getter and setter rules in `ctx_peel_step`. -/
private theorem afterAction {op : SolanaM α} {k : α → SolanaM β} {Q : β → SvmState → Prop}
    (run : ∃ a t, op s = .ok a t) (next : ∀ a t, (op >>= pure) s = .ok a t → ExecAuto.ExecOk (k a) t Q) :
    ExecAuto.ExecOk (op >>= k) s Q :=
  match run with | ⟨a, t, h⟩ => ExecAuto.ExecOk.bind_of_eq h (next a t (bind_step h rfl))
/-- Run one typed action, transport `c` across it and substitute the resulting state. -/
local macro "ctx_act " h:ident run:term : tactic => `(tactic| (
  refine afterAction $run fun _ _ $h => ?_
  ctx_peel_step $h
  obtain ⟨⟨⟩, ⟨⟩⟩ := (pure_ok_iff ..).mp $h))
/-- `sweepResolvedDust` on a resolved market whose positive PnL is fully claimed: the residual dust moves to
insurance and `insFronted` is cleared. -/
private theorem sweep_run (f : Frame d m p lp)
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hP : M.totalPosPnl = 0) (hSt : M.status = STATUS_RESOLVED)
    (hIA : M.insuranceAuth ≠ Pubkey.zero) (hBA : M.bufferAuth ≠ Pubkey.zero)
    (hRes : M.realizedPool.toNat ≤ D.totalResidual.toNat) (hIns : M.insurance.toNat + M.realizedPool.toNat < 2 ^ 64)
    (hTI : D.totalInsurance.toNat + M.realizedPool.toNat < 2 ^ 64) :
    ∃ r s', Core.Kernels.sweepResolvedDust d m s = .ok r s' ∧ Ctx s s' d m p lp
      { D with totalResidual := D.totalResidual - M.realizedPool, totalInsurance := D.totalInsurance + M.realizedPool }
      { M with realizedPool := 0, insurance := M.insurance + M.realizedPool, insFronted := 0 }
      (PortfolioHeader.read s p) (Leg.read s lp) := by
  have c := (Ctx.init (s := s) (d := d) (m := m) (p := p) (lp := lp)).cc hD hM rfl rfl
  have pz {q : Ptr} {t : SvmState} (h : readPubkey t q ≠ Pubkey.zero) :
      Core.Kernels.pubkeyIsZero q t = .ok false t := by simpa [h] using pubkeyIsZero_eq q t
  unfold Core.Kernels.sweepResolvedDust
  refine bind_totP _ (fieldRun Market.totalPosPnl c.rm) ?_
  rw [ite_eq_left (beq_iff_eq.mpr hP)]
  refine bind_totP false (pz fun h => hIA ((congrArg Market.insuranceAuth c.rm).symm.trans h))
    (bind_totP _ (pubkeyIsZero_eq _ _) (bind_totP _ (fieldRun Market.realizedPool c.rm) ?_))
  by_cases hd : M.realizedPool > 0
  case' pos =>
    rw [ite_eq_left hd]
    ctx_act h ⟨(), _, rfl⟩
    ctx_act h op17_sub_ok (show _ ≤ (Dex.read _ d).totalResidual.toNat from c.rd ▸ hRes)
    rw [ite_eq_left (by simp)]
    ctx_act h op17_add_ok (show (Market.read _ m).insurance.toNat + _ < _ from c.rm ▸ hIns)
    ctx_act h op17_add_ok (show (Dex.read _ d).totalInsurance.toNat + _ < _ from c.rd ▸ hTI)
  case' neg =>
    have h0 := u64_eq_zero_of_not_pos hd
    rw [ite_eq_right hd]
  all_goals
    refine bind_totP _ (fieldRun Market.status c.rm) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hSt)]
    ctx_act h ⟨_, _, rfl⟩
    rw [ite_eq_right (by simp)]
    refine bind_totP false (pz fun h => hBA ((congrArg Market.bufferAuth c.rm).symm.trans h)) ?_
    refine ⟨(), _, rfl, ?_⟩
    first
    | exact c
    | exact c.cc (by simp [h0]) (by
        cases M
        simp_all) rfl rfl
/-- The margin-arithmetic side conditions of a leg refresh (no wrap in `newMargin`, lock rebalance). -/
def SyncFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  notionalOf L M < 2 ^ 64 ∧ reqOf L M M.mmBps < 2 ^ 64 ∧ reqOf L M M.mmBps + dustOf L M < 2 ^ 64 ∧
    reqOf L M M.imBps < 2 ^ 64 ∧ reqOf L M M.imBps + dustOf L M < 2 ^ 64 ∧
    (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
    (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 ∧
    L.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
local notation "adjusted" l:arg m:arg n:arg =>
  ite (Leg.side l != SIDE_FLAT && decide (Leg.rawBasis l > 0) && decide (n < Market.minMm m)) (Market.minMm m) n
private abbrev CeilMeta (s t : SvmState) : Prop :=
  t.txDataAllocated = s.txDataAllocated ∧ t.cpiBaselineMem = s.cpiBaselineMem ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs
private theorem CeilMeta.refl (s : SvmState) : CeilMeta s s := ⟨rfl, rfl, rfl⟩
private theorem CeilMeta.trans {a b c : SvmState} (h2 : CeilMeta b c) (h1 : CeilMeta a b) : CeilMeta a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
private theorem ceilAlloc {a b d r : UInt64}
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : CeilMeta s t := by
  unfold LeanSVM.Math.mulDiv64Ceil at run
  obtain ⟨_, _, guard, afterGuard⟩ := (bind_ok_iff ..).mp run
  obtain rfl := ((require_ok_iff ..).mp guard).2
  split at afterGuard
  · obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp afterGuard
    exact CeilMeta.refl _
  obtain ⟨q, u, floor, tail⟩ := (bind_ok_iff ..).mp afterGuard
  obtain rfl := SvmPeel.PureOp.pureM _ _ _ tail
  rcases mulDiv64_state_eq _ _ _ _ _ _ floor with rfl | rfl
  · exact CeilMeta.refl _
  · exact CeilMeta.refl _
open Core.Kernels in
/-- `computeMarginWithAdlFloor` succeeds when its rounded requirement and ADL dust fit in `u64`. -/
private theorem cmaf_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧ CeilMeta s t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], CeilMeta.refl _⟩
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
private theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (hSp : MathSpecs.StackRoom s 8) :
    ∃ r s', Core.Kernels.effQtyCeil rawB oi raw s = .ok r s' ∧ CeilMeta s s' := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, CeilMeta.refl _⟩
  split
  · exact ⟨_, _, rfl, CeilMeta.refl _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, s', h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using ‹¬ (raw == 0) = true›)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, s', h, ceilAlloc h⟩
open Core.Kernels in
/-- Run the same three arithmetic calls used by an active margin sync and its later freshness check. -/
private theorem openMargins (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : MathSpecs.StackRoom s 40) (notional : notionalOf L M < 2 ^ 64)
    (mm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64) (im : reqOf L M M.imBps + dustOf L M < 2 ^ 64) :
    ∃ eff a nM b nI t, effQtyCeil L.rawBasis (oiOf L M) (basisOf L M) s = .ok eff a ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      computeMarginWithAdlFloor eff (oiOf L M) (basisOf L M) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StepOK s a 8 ∧ StepOK a b 16 ∧ StepOK b t 16 ∧ CeilMeta s t ∧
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
  by_cases hA : L.lockedMm > nM <;> simp only [hA, ↓reduceIte]
  · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    refine afterSet (ctx_set_Leg_lockedMm f c nM) fun _ c => ?_
    obtain ⟨r1, s9, h9, -, c⟩ := ctx_sub_PortfolioHeader_totalLockedMm f c (L.lockedMm - nM)
      (show _ ≤ H.totalLockedMm.toNat by omega)
    obtain ⟨r2, s10, h10, -, -⟩ := ctx_add_PortfolioHeader_capital f c (L.lockedMm - nM)
      (show H.capital.toNat + _ < 2 ^ 64 by omega)
    exact bind_totP r1 h9 (bind_totP r2 h10 ⟨(), s10, rfl, trivial⟩)
  by_cases hB : nM > L.lockedMm <;> simp only [hB, ↓reduceIte]
  · refine bind_totP _ (fieldRun PortfolioHeader.capital c.rh) ?_
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0 <;> simp only [hT, ↓reduceIte]
    · refine afterSet (ctx_set_PortfolioHeader_capital f c _) fun _ c => ?_
      obtain ⟨r1, s9, h9, -, c⟩ := ctx_add_PortfolioHeader_totalLockedMm f c tu
        (show H.totalLockedMm.toNat + _ < 2 ^ 64 by omega)
      obtain ⟨s10, h10, -, -⟩ := ctx_set_Leg_lockedMm f c (L.lockedMm + tu)
      exact bind_totP r1 h9 ⟨(), s10, h10, trivial⟩
    exact ⟨(), _, rfl, trivial⟩
  exact ⟨(), _, rfl, trivial⟩
/-- Wind-down OI reduction of `closeSingleLegSide` (`⌊rawB·oi/r⌋`, snapping to `oi` when `rawB = r`). -/
def wdOiRed (oi r rawB : UInt64) : UInt64 :=
  if oi = 0 ∨ r = 0 then 0 else if rawB = r then oi
  else UInt64.ofNat (rawB.toNat * oi.toNat / r.toNat)
/-- `deriveAdlU64` value. -/
def wdAdl (oi r : UInt64) : UInt64 :=
  if r = 0 ∨ oi ≥ r then ADL_ONE else UInt64.ofNat (ADL_ONE.toNat * oi.toNat / r.toNat)
private theorem floor_run {a b d : UInt64} (room : MathSpecs.StackRoom s 8) (hd : d ≠ 0)
    (fit : a.toNat * b.toNat / d.toNat < 2 ^ 64) :
    ∃ t, LeanSVM.Math.mulDiv64 a b d s = .ok (UInt64.ofNat (a.toNat * b.toNat / d.toNat)) t ∧
      MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  obtain ⟨q, t, run, eq, _, stack, mem, _⟩ := mulDiv64_succeeds_full a b d s hd fit room
  have value : q = UInt64.ofNat _ := (UInt64.ofNat_toNat (x := q)).symm.trans (congrArg UInt64.ofNat eq)
  exact ⟨t, value ▸ run, memStackOr_false_of_stack mem, stack⟩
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
/-- Market record after a wind-down `closeSingleLegSide` of `rawB` on `side`. -/
def closeWdM (M : Market) (side : UInt8) (rawB : UInt64) : Market :=
  if side = SIDE_LONG then
    { M with oiLong := M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB,
             rawBasisLong := M.rawBasisLong - rawB, adlLong := wdAdl (M.oiLong - wdOiRed M.oiLong M.rawBasisLong rawB)
               (M.rawBasisLong - rawB) }
  else
    { M with oiShort := M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB, rawBasisShort := M.rawBasisShort - rawB,
             adlShort := wdAdl (M.oiShort - wdOiRed M.oiShort M.rawBasisShort rawB)
               (M.rawBasisShort - rawB) }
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
private theorem realizeWinner_winddown (d m p : Ptr) (pp : UInt64) (s : SvmState) {M : Market}
    (hM : Market.read s m = M) (hSt : M.status = STATUS_WINDDOWN) :
    Core.Kernels.realizeWinnerPnl d m p pp s = .ok pp s := by
  subst M
  change s.readU8 (m + Market.statusOff) = STATUS_WINDDOWN at hSt
  by_cases hp : pp = 0
  · subst pp
    rfl
  have different : (s.readU8 (m + Market.statusOff) != STATUS_ACTIVE) = true := hSt ▸ rfl
  unfold Core.Kernels.realizeWinnerPnl
  rw [ite_eq_right (by simpa using hp)]
  svm_fwd
/-- Portfolio header after `syncLegMargins` refreshes leg `L` to margins `nM`/`nI`. -/
@[reducible] private def syncH (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
/-- Leg after `syncLegMargins` refreshes it to margins `nM`/`nI` at `curSlot`. -/
@[reducible] private def syncL (L : Leg) (los : UInt64) (H : PortfolioHeader) (curSlot nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := curSlot, bankruptMark := 0
           postOracle := (if (los == curSlot) = true then 1 else 0)
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }
open Core.Kernels in
/-- The settle tail `finK` (stamp `entryK`, wind-down winner realization, store `posPnl`, margin sync). -/
private theorem finK_win (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot kS pp : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 40) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hF : SyncFits L M H) :
    ∃ (s' : SvmState) (nM nI : UInt64), finK d m p i curSlot kS pp 0 s = .ok 0 s' ∧
      nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D M (syncH H L nM nI)
        (syncL { { L with entryK := kS } with posPnl := pp } M.lastOracleSlot H curSlot nM nI) ∧
      LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  obtain ⟨s1, h1, sp1, c1⟩ := ctx_set_Leg_entryK f c kS
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_posPnl f c1 pp
  have room := hSp.of_sp_eq (sp2.trans sp1)
  obtain ⟨_, s', hrun, -⟩ := sync_act pf hi curSlot c2 room hs hr hF
  obtain ⟨nM, nI, a1, a2, cs, hLF, _⟩ := syncLegMargins_spec pf hi curSlot s2 s' c2.rd c2.rm c2.rh c2.rl room hrun
  exact ⟨s', nM, nI, bind_step h1 (bind_step (realizeWinner_winddown d m p pp s1 c1.rm hSt)
    (bind_step h2 (bind_step hrun rfl))), a1, a2, c2.trans cs, hLF⟩
private theorem mulDiv64Sat_ok (a b d : UInt64) (s : SvmState) (hd : d ≠ 0) (hSp : MathSpecs.StackRoom s 8) :
    ∃ q s', Core.Kernels.mulDiv64Sat a b d s = .ok q s' :=
    by
  unfold Core.Kernels.mulDiv64Sat
  split
  · exact ⟨_, _, rfl⟩
  obtain ⟨t, run, -⟩ := floor_run hSp hd (Core.Kernels.Specs.mulHi_lt (UInt64.not_le.mp ‹_›))
  exact ⟨_, _, run⟩
/-- The side's `kSide` seen by a leg. -/
def kSideOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.kLong else M.kShort
/-- Raw (saturating) gain `⌊rawBasis · (kSide - entryK) / (POS_SCALE·K_SCALE)⌋` of a winning leg. -/
def winRawGain (L : Leg) (M : Market) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (kSideOf L M - L.entryK).toNat / (POS_SCALE * K_SCALE).toNat))
/-- Saturated gain credited to `posPnl` and `totalPosPnl` (`0` when `entryK = kSide`). -/
def winGain (L : Leg) (M : Market) : UInt64 :=
  if kSideOf L M > L.entryK then Core.Kernels.satAddGain (winRawGain L M) L.posPnl M.totalPosPnl else 0
private theorem SyncFits.totPnl {L : Leg} {M : Market} {H : PortfolioHeader} (h : SyncFits L M H) (v : UInt64) :
    SyncFits L { M with totalPosPnl := v } H := h
private theorem newMarginNat_totPnl (L : Leg) (M : Market) (v bps : UInt64) :
    newMarginNat L { M with totalPosPnl := v } bps = newMarginNat L M bps := rfl
open Core.Kernels in
/-- `settleAndRefreshLeg` (wind-down) on a non-losing open leg credits `winGain`, then refreshes its margins. -/
private theorem settle_win (pf : PFrame d m p) (hi : i.toNat < 8) (curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : MathSpecs.StackRoom s 48) (hSt : M.status = STATUS_WINDDOWN)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hk : L.entryK ≤ kSideOf L M) (hF : SyncFits L M H) :
    ∃ (b : UInt64) (s' : SvmState), settleAndRefreshLeg d m p i curSlot true s = .ok b s' ∧ b = 0 ∧
      ∃ nM nI : UInt64, nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
      Ctx s0 s' d m p (legPtrAt p i) D { M with totalPosPnl := M.totalPosPnl + winGain L M } (syncH H L nM nI)
        (syncL { { L with entryK := kSideOf L M } with posPnl := L.posPnl + winGain L M } M.lastOracleSlot H curSlot
          nM nI) ∧ LockFacts L.lockedMm nM H.capital H.totalLockedMm := by
  have f := pf.leg hi
  unfold settleAndRefreshLeg
  refine bind_totQ _ (fieldRun Leg.side c.rl) (bind_totQ _ (fieldRun Leg.rawBasis c.rl)
    (bind_totQ _ (fieldRun Leg.posPnl c.rl) ?_))
  rw [ite_eq_left (by simpa [UInt64.lt_iff_toNat_lt] using And.intro hs hr)]
  refine bind_totQ (kSideOf L M) (load_sideSel s m L.side Market.kLongOff Market.kShortOff M.kLong M.kShort
    (congrArg Market.kLong c.rm) (congrArg Market.kShort c.rm)) ?_
  refine bind_totQ _ (fieldRun Leg.entryK c.rl) ?_
  by_cases hg : kSideOf L M > L.entryK
  · rw [ite_eq_left hg]
    obtain ⟨rg, sA, hrg⟩ := mulDiv64Sat_ok L.rawBasis (kSideOf L M - L.entryK) (POS_SCALE * K_SCALE) s
      (by decide) (hSp.mono (by omega))
    obtain ⟨hrgv, hrgS⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by omega)) hrg
    have cA := c.stackOnly f hrgS.2.1
    obtain ⟨pn, sB, hcs⟩ : ∃ r t, creditSatGain m L.posPnl rg sA = .ok r t := ⟨_, _, rfl⟩
    obtain ⟨rfl, spB, -, cB⟩ := creditSatGain_spec f _ _ _ _ _ cA.rd cA.rm cA.rh cA.rl hcs
    have hwin : winGain L M = satAddGain rg L.posPnl M.totalPosPnl := by
      rw [winGain, ite_eq_left hg, winRawGain, ← hrgv, UInt64.ofNat_toNat]
    rw [hwin]
    refine bind_totQ rg hrg (bind_totQ _ hcs ?_)
    have hSpB := (StackStep.room_after (need := 40) (k := 8) (hSp.mono (by omega)) hrgS.1).of_sp_eq spB
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) _ (cA.trans cB) hSpB hSt
      hs hr (hF.totPnl _)
    exact ⟨0, s', hfin, rfl, nM, nI, a1.trans (newMarginNat_totPnl ..), a2.trans (newMarginNat_totPnl ..), cs, hLF⟩
  · rw [ite_eq_right hg, ite_eq_right (UInt64.not_lt.mpr hk)]
    obtain ⟨s', nM, nI, hfin, a1, a2, cs, hLF⟩ := finK_win pf hi curSlot (kSideOf L M) L.posPnl c
      (hSp.mono (by omega)) hSt hs hr hF
    have hw0 : winGain L M = 0 := by rw [winGain, ite_eq_right hg]
    rw [hw0, UInt64.add_zero, UInt64.add_zero]
    exact ⟨0, s', hfin, rfl, nM, nI, a1, a2, cs, hLF⟩
/-- The leg record after `ClearDeadLeg` flattens it and the flat margin sync runs (`lk` = its `lockedMm`). -/
def flatLeg (L : Leg) (curSlot : UInt64) (M : Market) (lk : UInt64) : Leg :=
  { { { L with side := SIDE_FLAT } with rawBasis := 0 } with
    cachedMm := 0, cachedIm := 0, lastRefreshSlot := curSlot, bankruptMark := 0
    postOracle := (if (M.lastOracleSlot == curSlot) = true then 1 else 0)
    lockedMm := lk }
private theorem closeWdM_fields (M : Market) (side : UInt8) (rawB : UInt64) :
    let after := closeWdM M side rawB
    after.minMm = M.minMm ∧ after.lastOracleSlot = M.lastOracleSlot ∧ after.activeLegs = M.activeLegs := by
  unfold closeWdM
  split <;> exact ⟨rfl, rfl, rfl⟩
private theorem newMarginNat_ge_minMm (L : Leg) (M : Market) (bps : UInt64) (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) : M.minMm.toNat ≤ newMarginNat L M bps := by
  unfold newMarginNat
  dsimp only
  generalize marginAdlFloorNat _ _ _ _ _ _ = margin
  split <;> grind
/-- The header after the settle refresh (`nM`/`nI`) and the flat refresh (`0`/`0`) of the same leg. -/
private theorem hdr_final' (H : PortfolioHeader) (L : Leg) (los slot nM nI : UInt64)
    (hMm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + nM.toNat < 2 ^ 64)
    (hIm : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + nI.toNat < 2 ^ 64)
    (hlock : L.lockedMm.toNat ≤ H.totalLockedMm.toNat) (hcap : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (hLF1 : LockFacts L.lockedMm nM H.capital H.totalLockedMm)
    (hLF2 : LockFacts (syncL L los H slot nM nI).lockedMm 0 (syncH H L nM nI).capital (syncH H L nM nI).totalLockedMm) :
    syncH (syncH H L nM nI) (syncL L los H slot nM nI) 0 0 =
    { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0
             totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0
             capital := H.capital + L.lockedMm, totalLockedMm := H.totalLockedMm - L.lockedMm } := by
  unfold LockFacts at hLF1 hLF2
  unfold syncH syncL at hLF2 ⊢
  dsimp only at hLF2 ⊢
  generalize lockRebal L.lockedMm nM H.capital H.totalLockedMm = R at hLF1 hLF2 ⊢
  obtain ⟨f1, f2⟩ := hLF1
  obtain ⟨g1, g2⟩ := hLF2
  simp only [lockRebal_zero_fst, UInt64.toNat_zero] at g2
  have := u64_add_toNat_noWrap (a := H.capital) (b := L.lockedMm) (by omega)
  have := u64_sub_toNat (x := H.totalLockedMm) (y := L.lockedMm) (by omega)
  simp only [tot_back _ nM (by omega), tot_back _ nI (by omega), UInt64.add_zero]
  congr 1
  all_goals exact UInt64.toNat_inj.mp (by omega)
end Kernels

section Transactions
variable (c : Chain) (pid dexKey mktKey pflKey : Pubkey) (d m f : ChainAcct)
local notation "dexBefore" => Dex.readBytes d.data
local notation "marketBefore" => Market.readBytes m.data
local notation "headerBefore" => PortfolioHeader.readBytes f.data
local notation "slotBefore" => portfolioLayout.readSlotBytes f.data
local notation "exitMetas" => op17Metas dexKey mktKey pflKey
local notation "serialized" ix:arg => serializeTx c exitMetas [] ix pid
local notation "payout" i:arg =>
  UInt64.toNat (Leg.posPnl (slotBefore (UInt64.toNat i))) * UInt64.toNat (Market.resolvedNum marketBefore) /
    UInt64.toNat (Market.resolvedDen marketBefore)
local notation "remainingPool" paid:arg => Market.realizedPool marketBefore - paid
theorem op17_claimResolved_final_sweep
    (bounds : AgaveTxBounds c exitMetas [] op17Ix) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexBefore).magic = MAGIC_DEX ∧ (marketBefore).magic = MAGIC_MARKET ∧
      (headerBefore).magic = MAGIC_PORTFOLIO)
    (linked : (marketBefore).dex = dexKey ∧ (headerBefore).dex = dexKey)
    (resolved : (marketBefore).status = STATUS_RESOLVED) (idx : UInt64) (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := slotBefore j
      l.active = 0 ∨ l.marketId ≠ (marketBefore).marketId)
    (target : let l := (slotBefore idx.toNat)
      l.active ≠ 0 ∧ l.marketId = (marketBefore).marketId ∧ l.market = mktKey ∧
        l.side = SIDE_FLAT ∧ l.rawBasis = 0 ∧ 0 < l.posPnl.toNat)
    (den : (marketBefore).resolvedDen ≠ 0) (payFits : (payout idx) < 2 ^ 64)
    (payPool : (payout idx) ≤ (marketBefore).realizedPool.toNat)
    (payResidual : (payout idx) ≤ (dexBefore).totalResidual.toNat)
    (capFits : (headerBefore).capital.toNat + (payout idx) < 2 ^ 64)
    (totalCapFits : (dexBefore).totalCapital.toNat + (payout idx) < 2 ^ 64)
    (final : (slotBefore idx.toNat).posPnl = (marketBefore).totalPosPnl)
    (poolBacked : (marketBefore).realizedPool.toNat ≤ (dexBefore).totalResidual.toNat)
    (insAuth : (marketBefore).insuranceAuth ≠ Pubkey.zero) (bufAuth : (marketBefore).bufferAuth ≠ Pubkey.zero)
    (insFits : (marketBefore).insurance.toNat + (remainingPool (UInt64.ofNat (payout idx))).toNat < 2 ^ 64)
    (totInsFits : (dexBefore).totalInsurance.toNat + (remainingPool (UInt64.ofNat (payout idx))).toNat < 2 ^ 64) :
    ∃ t, Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO (serialized op17Ix) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serialized op17Ix) = .ok () t ∧ let post := commitTx c exitMetas [] t
      let pay : UInt64 := UInt64.ofNat (payout idx)
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = { dexBefore with
          totalResidual := ((dexBefore).totalResidual - pay) - (remainingPool pay)
          totalCapital := (dexBefore).totalCapital + pay
          totalInsurance := (dexBefore).totalInsurance + (remainingPool pay) } ∧
        Market.readBytes m'.data = { marketBefore with
          realizedPool := 0, totalPosPnl := 0
          insurance := (marketBefore).insurance + (remainingPool pay)
          insFronted := 0 } ∧ PortfolioHeader.readBytes f'.data = { headerBefore with
          capital := (headerBefore).capital + pay } ∧ portfolioLayout.readSlotBytes f'.data idx.toNat =
          (if (slotBefore idx.toNat).lockedMm = 0
            then Core.Kernels.Specs.zeroLeg
            else { (slotBefore idx.toNat) with posPnl := 0 }) ∧
        (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = slotBefore j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, flat, empty, positive⟩ := target
  let S := exitSetup (ix := op17Ix) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked idxLt first ⟨active, marketId, marketKey⟩
  have room := S.room (k := 8) (by decide)
  obtain ⟨s1, runQ, fr1, _⟩ := floor_run room den payFits
  have hq : (UInt64.ofNat (payout idx)).toNat = payout idx := Nat.mod_eq_of_lt payFits
  obtain ⟨⟨rD, rM, rH, rL1, _⟩, _⟩ := rd s1 fr1
  obtain ⟨pre, scan⟩ := rd _ (MemStackOr.refl _ _)
  have hcond : ¬ (((marketBefore).resolvedDen == 0 || (slotBefore idx.toNat).posPnl == 0) = true) := by
    simpa only [Bool.or_eq_true, beq_iff_eq, den, false_or] using
      (UInt64.pos_iff_ne_zero.mp (show (slotBefore idx.toNat).posPnl > 0 from positive))
  generalize Dex.readBytes d.data = D0 at *
  generalize Market.readBytes m.data = M0 at *
  generalize PortfolioHeader.readBytes f.data = H0 at *
  generalize portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  subst rD rM rH rL1
  obtain ⟨s7, run, hD7, hM7, hH7, hL7, -, wall7⟩ := op17_before_sweep pf idxLt _ _ positive
    (hq.symm ▸ payPool) (hq.symm ▸ payResidual) (hq.symm ▸ capFits) (hq.symm ▸ totalCapFits)
    (Nat.le_of_eq (congrArg UInt64.toNat final)) active flat empty
  have hsubR := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payPool))
  have hsubRes := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hq.symm ▸ payResidual))
  obtain ⟨_, t, hsw, c8⟩ := sweep_run (pf.leg idxLt) hD7 hM7 (final ▸ UInt64.sub_self _) resolved insAuth bufAuth (by
    dsimp only
    omega) insFits totInsFits
  have hrun : Core.TradeAndLiqOps.handleClaimResolved ACC_MEM_LO S.slots.sPre = .ok () t := by
    unfold Core.TradeAndLiqOps.handleClaimResolved
    have parse := (fwd_parseAccounts_N 3 S (of_decide_eq_true rfl) strict PErr.aliasedAccounts).run
    refine bind_step (bind_step parse rfl) ?_
    refine checks _ _ ?_
    refine bind_step (fieldRun Market.status pre.rm) (bind_step (guard (beq_iff_eq.mpr resolved)) ?_)
    refine scan _ _ (bind_step (fieldRun Leg.side pre.rl) (bind_step (fieldRun Leg.rawBasis pre.rl) ?_))
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr flat, beq_iff_eq.mpr empty⟩)) ?_
    refine bind_step (fieldRun Leg.posPnl pre.rl) (bind_step (fieldRun Market.resolvedNum pre.rm)
      (bind_step (fieldRun Market.resolvedDen pre.rm) ?_))
    rw [ite_eq_right hcond]
    exact bind_step runQ (run _ hsw)
  refine ⟨t, hrun, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  apply epi s1 t fr1 (wall7.trans_same (op17_wall_of_ctx (pf.leg idxLt) c8))
  intro d' m' f' eD eM eH eL eO
  refine ⟨eD.trans c8.rd, ?_, eH.trans (c8.rh.trans hH7), eL.trans (c8.rl.trans hL7), eO⟩
  rw [eM, c8.rm, final, UInt64.sub_self]
theorem op13_clearDeadLeg_winddown_nonlosing
    (bounds : AgaveTxBounds c exitMetas [] clearDeadIx) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexBefore).magic = MAGIC_DEX ∧ (marketBefore).magic = MAGIC_MARKET ∧
      (headerBefore).magic = MAGIC_PORTFOLIO)
    (linked : (marketBefore).dex = dexKey ∧ (headerBefore).dex = dexKey)
    (winddown : (marketBefore).status = STATUS_WINDDOWN)
    (idx : UInt64)
    (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := slotBefore j
      l.active = 0 ∨ l.marketId ≠ (marketBefore).marketId)
    (target : let l := slotBefore idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketBefore).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (notLosing : let l := slotBefore idx.toNat
      l.entryK ≤ kSideOf l marketBefore)
    (rawFits : let l := slotBefore idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (marketBefore).rawBasisLong
        else (marketBefore).rawBasisShort).toNat)
    (legsLeft : 0 < (marketBefore).activeLegs.toNat)
    (marginFits : let l := slotBefore idx.toNat
      let M := marketBefore
      let h := headerBefore
      notionalOf l M < 2 ^ 64 ∧ reqOf l M M.mmBps < 2 ^ 64 ∧ reqOf l M M.mmBps + dustOf l M < 2 ^ 64 ∧
      reqOf l M M.imBps < 2 ^ 64 ∧ reqOf l M M.imBps + dustOf l M < 2 ^ 64 ∧
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat + newMarginNat l M M.mmBps < 2 ^ 64 ∧
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat + newMarginNat l M M.imBps < 2 ^ 64)
    (lockFits : (slotBefore idx.toNat).lockedMm.toNat ≤ (headerBefore).totalLockedMm.toNat)
    (capFits : (headerBefore).capital.toNat + (headerBefore).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧ let post := commitTx c exitMetas [] t
      let l := slotBefore idx.toNat
      let h := headerBefore
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = dexBefore ∧ Market.readBytes m'.data =
          { closeWdM { marketBefore with totalPosPnl := (marketBefore).totalPosPnl + winGain l marketBefore }
              l.side l.rawBasis with activeLegs := (marketBefore).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧ (l.posPnl + winGain l marketBefore = 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
        (l.posPnl + winGain l marketBefore ≠ 0 → portfolioLayout.readSlotBytes f'.data idx.toNat =
            flatLeg { { l with entryK := kSideOf l marketBefore } with
              posPnl := l.posPnl + winGain l marketBefore } c.slot
              marketBefore 0) ∧ (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = slotBefore j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key := by
  obtain ⟨active, marketId, marketKey, openLeg, positive⟩ := target
  let S := exitSetup (ix := clearDeadIx) pid (by decide) distinct hd hm hf size
  obtain ⟨pf, checks, rd, epi⟩ := exitFacts S hd hm hf owner size magic linked
    idxLt first ⟨active, marketId, marketKey⟩
  obtain ⟨clk, clock, clockFrame, hspv⟩ := clock_sample S.slots
  obtain ⟨pre, _⟩ := rd _ (MemStackOr.refl _ _)
  obtain ⟨c0, scan⟩ := rd clk clockFrame
  have room : MathSpecs.StackRoom clk 112 := by
    rw [MathSpecs.StackRoom, hspv]
    decide
  have f0 := pf.leg idxLt
  generalize portfolioLayout.readSlotBytes f.data idx.toNat = L0 at *
  generalize Market.readBytes m.data = M0 at *
  generalize PortfolioHeader.readBytes f.data = H0 at *
  obtain ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN⟩ := marginFits
  obtain ⟨_, sa, hsettle, rfl, nM, nI, a1, a2, cs, lf1⟩ := settle_win pf idxLt c.slot c0 (room.mono (by omega))
    winddown openLeg positive notLosing ⟨hE1, hQm, hDm, hQi, hDi, hMmN, hImN, lockFits, capFits⟩
  have hSpA := StackStep.room_after (need := 56) (k := 8 + (8 + 40)) room
    (Percolator.Verify.TypedLiqMode1.settle_keeps pf idxLt c.slot true (room.mono (by omega)) hsettle).2
  have c1 := (Ctx.init (s := sa)).cc cs.rd cs.rm cs.rh cs.rl
  have hmin1 := newMarginNat_ge_minMm L0 M0 M0.mmBps openLeg positive
  have hmin2 := newMarginNat_ge_minMm L0 M0 M0.imBps openLeg positive
  have hb1 := tot_back (if H0.totalMm ≥ L0.cachedMm then H0.totalMm - L0.cachedMm else 0) nM (by omega)
  have hb2 := tot_back (if H0.totalIm ≥ L0.cachedIm then H0.totalIm - L0.cachedIm else 0) nI (by omega)
  obtain ⟨locked, capital⟩ := lf1
  have ⟨sameMin, sameSlot, sameCount⟩ := closeWdM_fields
    { M0 with totalPosPnl := M0.totalPosPnl + winGain L0 M0 } L0.side L0.rawBasis
  obtain ⟨s1, h1, sp1, c2⟩ := close_wd_run f0 c1 L0.side L0.rawBasis (hSpA.mono (by omega)) rawFits
  obtain ⟨s2, h2, sp2, c2⟩ := ctx_set_Leg_side f0 c2 SIDE_FLAT
  obtain ⟨s3, h3, sp3, c2⟩ := ctx_set_Leg_rawBasis f0 c2 0
  obtain ⟨_, s4, h4, sp4, c2⟩ := ctx_sub_Market_activeLegs f0 c2 1 (sameCount.symm ▸ legsLeft)
  have hSp5 := (StackStep.room_after (need := 40) (k := 16) hSpA sp1).of_sp_eq (sp4.trans (sp3.trans sp2))
  obtain ⟨s5, _, _, hrun5, _, _, _, hflat, cs5, hLF2⟩ := by
    apply sync_run pf idxLt c.slot c2 hSp5 (Or.inl rfl)
    all_goals simp only [sameMin, hb1, hb2]
    all_goals omega
  obtain ⟨rfl, rfl⟩ := hflat rfl
  obtain ⟨s6, h6⟩ := op17_freeLeg_total _ idx s5
  obtain ⟨w7, z7, nz7, -, hh7, dd7, mm7⟩ := freeLegIfEmpty_spec pf idx idxLt _ s6 h6
  have hrun : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok () s6 := by
    unfold Core.TradeAndLiqOps.handleClearDeadLeg
    have parse := (fwd_parseAccounts_N 3 S (of_decide_eq_true rfl) strict PErr.aliasedAccounts).run
    refine bind_step (bind_step parse rfl) ?_
    refine checks _ _ ?_
    refine bind_step (fieldRun Market.status pre.rm) ?_
    refine bind_step (guard ((Bool.or_eq_true _ _).mpr (Or.inr (beq_iff_eq.mpr winddown)))) (bind_step clock ?_)
    refine scan _ _ (bind_step (fieldRun Leg.side c0.rl) (bind_step (fieldRun Leg.rawBasis c0.rl) ?_))
    refine bind_step (guard ((Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr openLeg,
      decide_eq_true (UInt64.lt_iff_toNat_lt.mpr positive)⟩)) (bind_step hsettle ?_)
    rw [ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide), beq_iff_eq.mpr winddown]
    apply HandlerStepAuto.step_if_bind
    exact bind_step h1 (bind_step h2 (bind_step h3 (bind_step h4 (bind_step hrun5 h6))))
  refine ⟨s6, hrun, (route_serialized bounds (by decide)).trans hrun, ?_⟩
  have settleWall := (op17_wall_of_ctx f0 cs).trans_same (op17_wall_of_ctx f0 cs5)
  apply epi clk s6 clockFrame (settleWall.trans_same (legWrites_wall w7))
  intro d' m' f' eD eM eH eL eO
  refine ⟨eD.trans (dd7.trans cs5.rd), ?_, ?_, fun hp => ?_, fun hp => ?_, eO⟩
  · rw [eM, mm7, cs5.rm, sameCount]
  · rw [eH, hh7, cs5.rh]
    exact hdr_final' H0 L0 M0.lastOracleSlot c.slot nM nI (by omega) (by omega) lockFits capFits ⟨locked, capital⟩ hLF2
  · rw [eL, z7 (cs5.rl ▸ ⟨active, rfl, rfl, hp, lockRebal_zero_fst _ _ _⟩)]
  · rw [eL, nz7 (fun h => hp (cs5.rl ▸ h).2.2.2.1), cs5.rl, lockRebal_zero_fst]
    simp only [flatLeg, sameSlot]
theorem op13_clearDeadLeg_winddown_nonzero_oi
    (bounds : AgaveTxBounds c exitMetas [] clearDeadIx) (distinct : [dexKey, mktKey, pflKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m) (hf : c.accts pflKey = some f)
    (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexBefore).magic = MAGIC_DEX ∧ (marketBefore).magic = MAGIC_MARKET ∧
      (headerBefore).magic = MAGIC_PORTFOLIO)
    (linked : (marketBefore).dex = dexKey ∧ (headerBefore).dex = dexKey)
    (winddown : (marketBefore).status = STATUS_WINDDOWN)
    (_stale : (marketBefore).lastOracleSlot.toNat + (marketBefore).maxStaleness.toNat < c.slot.toNat) (idx : UInt64)
    (idxLt : idx.toNat < 8)
    (first : ∀ j < idx.toNat, let l := slotBefore j
      l.active = 0 ∨ l.marketId ≠ (marketBefore).marketId)
    (target : let l := slotBefore idx.toNat
      l.active ≠ 0 ∧ l.marketId = (marketBefore).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat)
    (_liveOi : let l := slotBefore idx.toNat
      0 < (if l.side = SIDE_LONG then (marketBefore).oiLong else (marketBefore).oiShort).toNat)
    (notLosing : let l := slotBefore idx.toNat
      l.entryK ≤ kSideOf l marketBefore)
    (rawFits : let l := slotBefore idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (marketBefore).rawBasisLong
        else (marketBefore).rawBasisShort).toNat)
    (legsLeft : 0 < (marketBefore).activeLegs.toNat)
    (marginFits : let l := slotBefore idx.toNat
      let M := marketBefore
      let h := headerBefore
      notionalOf l M < 2 ^ 64 ∧ reqOf l M M.mmBps < 2 ^ 64 ∧ reqOf l M M.mmBps + dustOf l M < 2 ^ 64 ∧
      reqOf l M M.imBps < 2 ^ 64 ∧ reqOf l M M.imBps + dustOf l M < 2 ^ 64 ∧
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat + newMarginNat l M M.mmBps < 2 ^ 64 ∧
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat + newMarginNat l M M.imBps < 2 ^ 64)
    (lockFits : (slotBefore idx.toNat).lockedMm.toNat ≤ (headerBefore).totalLockedMm.toNat)
    (capFits : (headerBefore).capital.toNat + (headerBefore).totalLockedMm.toNat < 2 ^ 64) :
    ∃ t, Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧
      Core.dispatch ACC_MEM_LO (serialized clearDeadIx) = .ok () t ∧ let post := commitTx c exitMetas [] t
      let l := slotBefore idx.toNat
      let h := headerBefore
      (∃ d' m' f', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        post.accts pflKey = some f' ∧ d'.owner = pid ∧ m'.owner = pid ∧ f'.owner = pid ∧
        d'.data.size = d.data.size ∧ m'.data.size = m.data.size ∧ f'.data.size = f.data.size ∧
        Dex.readBytes d'.data = dexBefore ∧ Market.readBytes m'.data =
          { closeWdM { marketBefore with totalPosPnl := (marketBefore).totalPosPnl + winGain l marketBefore }
              l.side l.rawBasis with activeLegs := (marketBefore).activeLegs - 1 } ∧ PortfolioHeader.readBytes f'.data =
          { h with totalMm := if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0
                   totalIm := if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0
                   capital := h.capital + l.lockedMm
                   totalLockedMm := h.totalLockedMm - l.lockedMm } ∧ (l.posPnl + winGain l marketBefore = 0 →
          portfolioLayout.readSlotBytes f'.data idx.toNat = Core.Kernels.Specs.zeroLeg) ∧
        (l.posPnl + winGain l marketBefore ≠ 0 → portfolioLayout.readSlotBytes f'.data idx.toNat =
            flatLeg { { l with entryK := kSideOf l marketBefore } with
              posPnl := l.posPnl + winGain l marketBefore } c.slot
              marketBefore 0) ∧ (∀ j, j < 8 → j ≠ idx.toNat → portfolioLayout.readSlotBytes f'.data j = slotBefore j)) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → key ≠ pflKey → post.accts key = c.accts key :=
  op13_clearDeadLeg_winddown_nonlosing c pid dexKey mktKey pflKey d m f bounds distinct hd hm hf owner size
    magic linked winddown idx idxLt
    first target notLosing rawFits legsLeft marginFits lockFits capFits
end Transactions
/-- The exact margin of an open leg dominates its rounded requirement plus ADL dust, so a `u64`-sized cached
margin (`cachedIm`) bounds both intermediate sums of its `computeMarginWithAdlFloor` recomputation. -/
theorem marginReq_dust_le_newMargin (L : Leg) (M : Market) (bps : UInt64) :
    reqOf L M bps + dustOf L M ≤ newMarginNat L M bps := by
  by_cases he : effNat L M = 0
  · simp [he, marginReqNat, adlDustNat]
  · unfold newMarginNat marginAdlFloorNat
    simp only [he, ↓reduceIte]
    repeat' split
    all_goals omega
theorem vlfam_total (pflData lp mkt progId curSlot : UInt64) {s : SvmState} {L : Leg} {M : Market}
    (hvL : SpanValid lp Leg.size) (hL : Leg.read s lp = L) (hM : Market.read s (dataPtr mkt) = M)
    (hOwn : readPubkey s (ownerPtr mkt) = readPubkey s progId)
    (hLen : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (hMagic : M.magic = MAGIC_MARKET)
    (hs : L.side ≠ SIDE_FLAT) (hr : 0 < L.rawBasis.toNat) (hbk : L.bankruptMark = 0) (hK : L.entryK = kSideOf L M)
    (hStale : M.lastOracleSlot ≠ curSlot) (hCm : L.cachedMm.toNat = newMarginNat L M M.mmBps)
    (hCi : L.cachedIm.toNat = newMarginNat L M M.imBps) (hSp : MathSpecs.StackRoom s 40) (hE1 : notionalOf L M < 2 ^ 64)
    (hQm : reqOf L M M.mmBps < 2 ^ 64) (hDm : reqOf L M M.mmBps + dustOf L M < 2 ^ 64)
    (hYoung : Core.Kernels.Specs.YoungPrice M curSlot) :
    ∃ s', Core.Kernels.verifyLegFreshAgainstMkt pflData lp mkt progId curSlot true s = .ok () s' ∧
      StepOK s s' 40 ∧ CeilMeta s s' := by
  have di := marginReq_dust_le_newMargin L M M.imBps
  have fit : reqOf L M M.imBps + dustOf L M < 2 ^ 64 := Nat.lt_of_le_of_lt di (hCi ▸ L.cachedIm.toNat_lt)
  obtain ⟨eff, sA, n0, sB, i0, sC, hEffRun, hCmRun, hCiRun, hEffStep, hCmStep, hCiStep, alloc, mm, im⟩ :=
    openMargins hs hr hSp hE1 hDm fit
  refine ⟨sC, ?_, ((hEffStep.trans hCmStep).trans hCiStep).mono (by omega), alloc⟩
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mm im
  have hLB := (Leg.read_eq_of_memStackOr hvL (hEffStep.2.1.trans_same hCmStep.2.1) (by simp)).trans hL
  have hLC := (Leg.read_eq_of_memStackOr hvL hCiStep.2.1 (by simp)).trans hLB
  subst hL hM
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  have k := load_sideSel s (dataPtr mkt) (Leg.read s lp).side Market.kLongOff Market.kShortOff _ _ rfl rfl
  have oi := load_sideSel s (dataPtr mkt) (Leg.read s lp).side Market.oiLongOff Market.oiShortOff _ _ rfl rfl
  have raw := load_sideSel s (dataPtr mkt) (Leg.read s lp).side
    Market.rawBasisLongOff Market.rawBasisShortOff _ _ rfl rfl
  have mmOk := beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCm.trans mm.symm))
  have imOk := beq_iff_eq.mpr (UInt64.toNat_inj.mp (hCi.trans im.symm))
  have stale : ((Market.read s (dataPtr mkt)).lastOracleSlot != curSlot || (Leg.read s lp).postOracle == 1) = true :=
    (Bool.or_eq_true _ _).mpr (Or.inl (bne_iff_ne.mpr hStale))
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hOwn, rfl⟩) ?_
  repeat' first
    | exact guard imOk
    | refine bind_step (Core.Kernels.Specs.requireYoungPrice_run (fun _ => hYoung)) ?_
    | refine bind_step (guard (by first | assumption | exact beq_iff_eq.mpr ‹_›)) ?_
    | refine bind_step (fieldRun Leg.cachedMm hLB) ?_
    | refine bind_step (fieldRun Leg.cachedIm hLC) ?_
    | refine bind_step (by first | exact k | exact oi | exact raw | exact hEffRun | exact hCmRun | exact hCiRun) ?_
    | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
    | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
    | rw [ite_eq_left (by simp)]

section Op7Open
variable
    {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {amount : UInt64} {trailStart : Ptr} {s : SvmState}
local notation "legAt" j:arg => Leg.read s (legPtrAt (dataPtr pfl) j)
local notation "trailMarket" => Market.read s (dataPtr trailStart)
local notation "capitalAt" st:arg => SvmState.readU64 st (dataPtr pfl + PflOff.capital)
local notation "lockedCapital" => UInt64.toNat (SvmState.readU64 s (dataPtr pfl + PflOff.totalLockedMm))
local notation "accountLen" a:arg => SvmState.readU64 s (a + ABI.accDataLenOffset)
/-- Once the leg's market is winding down, a withdrawal works however old that market's price is.
(In an ACTIVE market it needs a price no older than `maxStaleness`: #389, #404.) -/
theorem op7_withdraw_open_leg_stale_oracle
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s =
      .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg, trailStart, 1, ix, progId) s)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hVaultCallerW : SplTokenSpecs.accCallerWritable s vaultPda = true)
    (hDestCallerW : SplTokenSpecs.accCallerWritable s destTok = true)
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 1024 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTxAlloc : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (hCallerL : s.callerProgramId.length = 32) (hDexHi : STACK_MEM_HI.toNat ≤ dex.toNat)
    (hDexNW : dex.toNat + 88 + DexOff.size.toNat ≤ 2 ^ 64) (hPflHi : STACK_MEM_HI.toNat ≤ pfl.toNat)
    (hPflNW : pfl.toNat + 88 + PflOff.size.toNat ≤ 2 ^ 64) (hTokHi : STACK_MEM_HI.toNat ≤ tokProg.toNat)
    (hTokNW : tokProg.toNat + 88 < 2 ^ 64) (hVaultHi : STACK_MEM_HI.toNat ≤ vaultPda.toNat)
    (hVaultNW : vaultPda.toNat + 88 + 165 < 2 ^ 64) (hMintHi : STACK_MEM_HI.toNat ≤ mint.toNat)
    (hMintNW : mint.toNat + 88 + 82 < 2 ^ 64) (hDestHi : STACK_MEM_HI.toNat ≤ destTok.toNat)
    (hDestNW : destTok.toNat + 88 + 165 < 2 ^ 64)
    (hDisjDP : spansDisjoint dex (88 + DexOff.size) pfl (88 + PflOff.size))
    (hDisjDV : spansDisjoint dex (88 + DexOff.size) vaultPda (88 + 165))
    (hDisjDM : spansDisjoint dex (88 + DexOff.size) mint (88 + 82))
    (hDisjDD : spansDisjoint dex (88 + DexOff.size) destTok (88 + 165))
    (hDisjDT : spansDisjoint dex (88 + DexOff.size) tokProg 88)
    (hDisjPV : spansDisjoint pfl (88 + PflOff.size) vaultPda (88 + 165))
    (hDisjPM : spansDisjoint pfl (88 + PflOff.size) mint (88 + 82))
    (hDisjPD : spansDisjoint pfl (88 + PflOff.size) destTok (88 + 165))
    (hDisjPT : spansDisjoint pfl (88 + PflOff.size) tokProg 88)
    (hDisjVD : spansDisjoint (dataPtr vaultPda + 64) 8 (dataPtr destTok + 64) 8) (hIxLen : ix.len ≥ 9)
    (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : accountLen dex = DexOff.size) (hDexMagic : s.readU32 (dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId) (hPflLen : accountLen pfl = PflOff.size)
    (hPflMagic : s.readU32 (dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (dataPtr pfl + PflOff.owner)) (hTokND : s.mem tokProg = ABI.nonDupMarker)
    (hMintND : s.mem mint = ABI.nonDupMarker) (hVaultND : s.mem vaultPda = ABI.nonDupMarker)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hMintNeV : accKey s mint ≠ accKey s vaultPda)
    (hSpAlign : s.stackSp.toNat % 8 = 0) (jA : UInt64) (hjA : jA.toNat < 8)
    (hProgHi : STACK_MEM_HI.toNat ≤ progId.toNat) (hProgNW : progId.toNat + 32 ≤ 2 ^ 64)
    (hTrHi : STACK_MEM_HI.toNat ≤ trailStart.toNat) (hTrNW : trailStart.toNat + 88 + Market.size.toNat < 2 ^ 64)
    (hLegSpan : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt (dataPtr pfl) j) Leg.size)
    (hSkip : ∀ j : UInt64, j.toNat < 8 → j ≠ jA → (legAt j).active = 0 ∨ (legAt j).side = SIDE_FLAT)
    (hActive : (legAt jA).active ≠ 0) (hOpen : (legAt jA).side ≠ SIDE_FLAT) (hRawPos : 0 < (legAt jA).rawBasis.toNat)
    (hRefreshed : (legAt jA).lastRefreshSlot = s.slot) (hBkZero : (legAt jA).bankruptMark = 0)
    (hLocked : (legAt jA).cachedMm ≤ (legAt jA).lockedMm) (hTrND : s.mem trailStart = ABI.nonDupMarker)
    (hTrKey : accKey s trailStart = readPubkey s (legPtrAt (dataPtr pfl) jA + Leg.marketOff))
    (hTrOwn : accOwner s trailStart = readPubkey s progId) (hTrLen : accountLen trailStart = Market.size)
    (hTrMagic : (trailMarket).magic = MAGIC_MARKET)
    (hWindDown : (trailMarket).status = STATUS_WINDDOWN)
    (hStale : (trailMarket).lastOracleSlot.toNat + (trailMarket).maxStaleness.toNat < s.slot.toNat)
    (hEntryK : (legAt jA).entryK = kSideOf (legAt jA) trailMarket)
    (hCachedMm : (legAt jA).cachedMm.toNat = newMarginNat (legAt jA) trailMarket (trailMarket).mmBps)
    (hCachedIm : (legAt jA).cachedIm.toNat = newMarginNat (legAt jA) trailMarket (trailMarket).imBps)
    (hE1 : notionalOf (legAt jA) trailMarket < 2 ^ 64) (hQm : reqOf (legAt jA) trailMarket (trailMarket).mmBps < 2 ^ 64)
    (hDm : reqOf (legAt jA) trailMarket (trailMarket).mmBps + dustOf (legAt jA) trailMarket < 2 ^ 64)
    (hCapGe : amount.toNat ≤ (capitalAt s).toNat)
    (hNoOvTot : ((capitalAt s).toNat - amount.toNat) + lockedCapital < 2 ^ 64)
    (hImOk : (s.readU64 (dataPtr pfl + PflOff.totalIm)).toNat ≤ ((capitalAt s).toNat - amount.toNat) + lockedCapital)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId) (hVaultSz : accountLen vaultPda = 165)
    (hMintSz : accountLen mint = 82) (hDestSz : accountLen destTok = 165) (hMintInit : s.mem (dataPtr mint + 45) = 1)
    (hMintDec : s.mem (dataPtr mint + 44) = s.mem (dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (dataPtr vaultPda + 108) = 1) (hDestSt : s.mem (dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (dataPtr destTok) = accKey s mint) (hVaultNN : s.readU32 (dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (vaultPda.dataPtr + 72) = 1 →
      readPubkey s (vaultPda.dataPtr + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ s', Core.VaultOps.handleWithdrawCollateral input s = .ok () s' ∧ capitalAt s' = capitalAt s - amount ∧
      s'.readU64 (dataPtr dex + DexOff.totalCapital) = s.readU64 (dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (dataPtr dex + DexOff.vaultBalance) = s.readU64 (dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧ splBalance s' destTok = splBalance s destTok + amount ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (dataPtr pfl + PflOff.capital) 8 x →
        ¬ inSpan (dataPtr dex + DexOff.totalCapital) 8 x → ¬ inSpan (dataPtr dex + DexOff.vaultBalance) 8 x →
        ¬ inSpan (dataPtr vaultPda + 64) 8 x → ¬ inSpan (dataPtr destTok + 64) 8 x → s'.mem x = s.mem x) := by
  apply TypedMultiMarketOutageExit.op7_core_withdraw_open hParse
  all_goals try with_reducible assumption
  intro freshCtx sFc5 hFcNat hFcHiEq hR0 hR8 hR16 hR24 hR32 hFc5Sp _ _ _ _ _ _
  have frame := memStackOr_false_of_stack fun x hx => hFcHiEq x (Nat.le_of_not_lt hx)
  have trail : SpanValid trailStart (88 + Market.size) :=
    ⟨hTrHi, (Nat.add_assoc .. ▸ hTrNW : trailStart.toNat + (88 + Market.size.toNat) < _)⟩
  have hLegEq (j) (hj : j.toNat < 8) := Leg.read_eq_of_memStackOr (hLegSpan j hj) frame (by simp)
  have hMktEq := Market.read_eq_of_memStackOr (trail.subspan (off := 88) (by decide)) frame (by simp)
  have hFcN := congrArg UInt64.toNat hFc5Sp
  have hSpFc5 : MathSpecs.StackRoom sFc5 320 := ⟨by omega, by omega⟩
  have owner := frame.readPubkey_outside trail (off := ABI.accOwnerOffset) (by decide) (by simp)
  have len := frame.readU64_outside trail (off := ABI.accDataLenOffset) (by decide) (by simp)
  have key := frame.readPubkey_outside trail (off := ABI.accKeyOffset) (by decide) (by simp)
  have legKey := frame.readPubkey_outside (hLegSpan jA hjA) (off := Leg.marketOff) (by decide) (by simp)
  have hStaleNe : (trailMarket).lastOracleSlot ≠ s.slot := fun h => absurd (congrArg UInt64.toNat h) (by omega)
  obtain ⟨sV, hv, hstepV, htxV⟩ := vlfam_total (dataPtr pfl)
    (legPtrAt (dataPtr pfl) jA) trailStart progId s.slot (hLegSpan jA hjA) (hLegEq jA hjA)
    hMktEq (owner.trans (hTrOwn.trans (op7_readPubkey_of_eqHi hFcHiEq hProgHi hProgNW).symm)) (len.trans hTrLen)
    hTrMagic hOpen hRawPos hBkZero hEntryK hStaleNe hCachedMm hCachedIm (hSpFc5.mono (by omega)) hE1 hQm hDm
    (fun h => absurd (hWindDown.symm.trans h) (by decide))
  have hND := (hFcHiEq _ hTrHi).trans hTrND
  have hKey := key.trans (hTrKey.trans legKey.symm)
  have hVer : Core.Kernels.verifyLegMktFresh (dataPtr pfl) (legPtrAt (dataPtr pfl) jA) freshCtx s.slot true sFc5 =
      .ok () sV := by
    unfold Core.Kernels.verifyLegMktFresh
    repeat' apply op7_ld64
    simp only [Core.Kernels.FreshCtx.progIdOff, Core.Kernels.FreshCtx.nArrOff,
      Core.Kernels.FreshCtx.trailStartOff, Core.Kernels.FreshCtx.trailCntOff, hR0, hR16, hR24, hR32,
      UInt64.lt_irrefl, ↓reduceIte]
    refine bind_step (a := (0 : UInt64)) (t := sFc5) rfl ?_
    rw [ite_eq_right (show ¬ ((0 : UInt64) != 0) = true by decide), ite_eq_left (show (1 : UInt64) > 0 by decide)]
    exact bind_step (findMktInTrailLoop_first _ _ sFc5 hND hKey)
      (bind_step (guard (bne_iff_ne.mpr fun h => absurd (h ▸ hTrHi) (by decide))) hv)
  have ctxOpen := bne_iff_ne.mpr (show freshCtx ≠ 0 from fun h => by
    simp only [h, UInt64.toNat_zero] at hFcNat
    omega)
  rw [← hLegEq jA hjA] at hActive hOpen hRefreshed hBkZero hLocked
  let start (i : UInt64) := if i.toNat ≤ jA.toNat then sFc5 else sV
  have run (i : UInt64) :
      Core.Kernels.checkAllLegsFreshLoop (dataPtr pfl) freshCtx s.slot i true (start i) = .ok () sV := by
    induction i using Core.Kernels.checkAllLegsFreshLoop.induct (dataPtr pfl) with
    | case1 i done =>
      have past := ge8_of_ge done
      rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left done, show start i = sV from ite_eq_right (by omega)]
      rfl
    | case2 i more next =>
      have hi := lt8_of_not_ge more
      have succ := succ_toNat hi
      rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right more]
      by_cases hit : i = jA
      · subst i
        rw [show start jA = sFc5 from ite_eq_left (Nat.le_refl _)]
        rw [show start (jA + 1) = sV from ite_eq_right (by omega)] at next
        have active := bne_iff_ne.mpr hActive
        have side := bne_iff_ne.mpr hOpen
        have stamp := beq_iff_eq.mpr hRefreshed
        have safe := (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBkZero, decide_eq_true hLocked⟩
        svm_fwd using [hVer, next]
      have ne : i.toNat ≠ jA.toNat := mt UInt64.toNat_inj.mp hit
      have bound : (i + 1).toNat ≤ jA.toNat ↔ i.toNat ≤ jA.toNat := by omega
      rw [show start (i + 1) = start i by simp only [start, bound]] at next
      have frame : MemStackOr sFc5 (start i) (fun _ => False) := by
        unfold start
        split <;> first | exact hstepV.2.1 | exact MemStackOr.refl _ _
      have read := Leg.read_eq_of_memStackOr (hLegSpan i hi) frame (by simp)
      have skip := (read.trans (hLegEq i hi)).symm ▸ hSkip i hi hit
      apply op7_ld8
      split
      · rename_i active
        apply op7_ld8
        split
        · exact False.elim ((bne_iff_ne.mp ‹_›) (skip.resolve_left (bne_iff_ne.mp active)))
        exact next
      exact next
  have hLoop := run 0
  have kept := TypedLiqMeta.mp_cafl (dataPtr pfl) freshCtx s.slot true 8 0 (by decide)
  have priv := TypedLiqMeta.pp_cafl (dataPtr pfl) freshCtx s.slot true 8 0 (by decide) _ _ _ hLoop
  obtain ⟨lo, hi⟩ := hstepV.1
  rw [hFc5Sp] at lo hi
  exact ⟨sV, hLoop, by omega, hi, fun x hx => hstepV.2.1 x (not_or.mpr ⟨Nat.not_lt_of_ge hx, id⟩),
    kept.cpiHandler hLoop, kept.callerProgramId hLoop, htxV.1, priv, htxV.2.1, htxV.2.2⟩
end Op7Open
end Percolator.Verify.TypedGeneralLiveness

#print axioms Percolator.Verify.TypedGeneralLiveness.op17_claimResolved_final_sweep
#print axioms Percolator.Verify.TypedGeneralLiveness.op13_clearDeadLeg_winddown_nonlosing
#print axioms Percolator.Verify.TypedGeneralLiveness.op13_clearDeadLeg_winddown_nonzero_oi
#print axioms Percolator.Verify.TypedGeneralLiveness.op7_withdraw_open_leg_stale_oracle
