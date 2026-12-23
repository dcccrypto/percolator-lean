import Percolator.Verify.TypedVaultCpiDischarge
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedWithdrawOpenMultiLeg
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.Hygiene
/-! # Open-Portfolio Live Leg Margin & Freshness Step (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenMargin
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open LeanSVM.Verify.DispatchFrameTactic Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedVaultWithdrawFull Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto

/-- Non-memory execution environment tuple preserved by pure/read-only freshness kernels. -/
abbrev CpiEnv (s : SvmState) :=
  (s.cpiHandler, s.callerProgramId, s.txDataAllocated, s.callerSlotPrivileges,
    s.cpiBaselineMem, s.linkedCalleeProgs, s.cpiBaselineSlots)

private abbrev EnvPres {α : Type} (m : SolanaM α) : Prop := ∀ s r t, m s = .ok r t → CpiEnv t = CpiEnv s

private theorem EnvPres.pureM {α : Type} {m : SolanaM α} (h : PureM m) : EnvPres m :=
  fun s r t run => (h s r t run) ▸ rfl

private theorem EnvPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : EnvPres m) (hf : ∀ a, EnvPres (f a)) : EnvPres (m >>= f) := fun s r t run => by
  obtain ⟨a, u, h, g⟩ := (bind_ok_iff ..).mp run
  exact (hf a u r t g).trans (hm s a u h)

private theorem EnvPres.ite {α : Type} (q : Prop) [Decidable q] {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  split
  · exact ha
  · exact hb

private theorem EnvPres.cond {α : Type} (q : Bool) {a b : SolanaM α}
    (ha : EnvPres a) (hb : EnvPres b) : EnvPres (if q then a else b) := by
  cases q
  · exact hb
  · exact ha

private theorem EnvPres.mdc (a b d : UInt64) : EnvPres (LeanSVM.Math.mulDiv64Ceil a b d) := by
  have md : ∀ x y z, EnvPres (LeanSVM.Math.mulDiv64 x y z) := fun x y z s r t run => by
    rcases mulDiv64_state_eq x y z r s t run with rfl | rfl
    all_goals rfl
  unfold LeanSVM.Math.mulDiv64Ceil
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM | exact md _ _ _
    | apply EnvPres.bind | apply EnvPres.ite | apply EnvPres.cond | intro _

/-- `verifyLegFreshAgainstMkt` preserves all non-memory CPI environment fields. -/
theorem liveEnv (p lp m pid slot : UInt64) :
    EnvPres (Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true) := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt Core.Kernels.effQtyCeil
    Core.Kernels.computeMarginWithAdlFloor Core.Kernels.computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact EnvPres.pureM SvmPeel.PureOp.pureM | exact EnvPres.mdc _ _ _
    | apply EnvPres.bind | apply EnvPres.ite | apply EnvPres.cond | intro _

/-- `verifyLegFreshAgainstMkt` writes only within 40 bytes of stack. -/
theorem liveFrame {p lp m pid slot : UInt64} {s t : SvmState} (room : StackRoom s 40)
    (run : Core.Kernels.verifyLegFreshAgainstMkt p lp m pid slot true s = .ok () t) :
    AccountFrameAuto.StepFrame (fun _ => False) 40 s t := by
  unfold Core.Kernels.verifyLegFreshAgainstMkt at run
  svm_symexec +split run using [Core.Kernels.effQtyCeil, margin_frame]
  all_goals exact ⟨hframe.mem, hstack.mono (by decide), hframe.slotEq⟩

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  split
  · exact ⟨_, _, rfl, StackStep.refl _ _, MemStackOr.refl _ _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, step, memStackOr_false_of_stack mem⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StackStep s t 16 ∧ MemStackOr s t (fun _ => False) := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StackStep.refl _ _, MemStackOr.refl _ _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, -⟩ :=
    mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1 (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, -⟩ :=
    mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2' (StackStep.room_after (need := 8) (k := 8) hSp hs1)
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  refine ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, (computeMarginReq_spec hSp hReq).1])) rfl),
    (hs1.trans hs2).mono (by omega), (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2)⟩

private theorem openMargins_clean {L : Leg} {M : Market} {s : SvmState} (hs : L.side ≠ SIDE_FLAT)
    (hr : 0 < L.rawBasis.toNat) (room : StackRoom s 40)
    (notional : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (mm : marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64)
    (im : marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
      adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64) :
    ∃ eff a nM b nI t,
      Core.Kernels.effQtyCeil L.rawBasis (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) s = .ok eff a ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.mmBps M.minMm a = .ok nM b ∧
      Core.Kernels.computeMarginWithAdlFloor eff (if L.side = SIDE_LONG then M.oiLong else M.oiShort)
        (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) M.markPrice M.imBps M.minMm b = .ok nI t ∧
      StackStep s t 40 ∧ MemStackOr s t (fun _ => False) ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, stA, memA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  have value : eff.toNat = effNat L M := by
    simp [(effQtyCeil_spec (room.mono (by omega)) run).1, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA
  obtain ⟨nM, b, runM, stB, memB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stA.trans stB)
  obtain ⟨nI, t, runI, stC, memC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((stA.trans stB).trans stC).mono (by omega),
    (memA.trans_same memB).trans_same memC,
    newMargin_toNat value (computeMarginWithAdlFloor_spec roomA runM).1 rfl,
    newMargin_toNat value (computeMarginWithAdlFloor_spec roomB runI).1 rfl⟩

set_option hygiene false in
local macro "live_steps" : tactic => `(tactic| repeat' first
  | exact guard ci
  | exact guard cm
  | refine bind_step (Core.Kernels.Specs.requireYoungPrice_run (fun _ => young)) ?_
  | refine bind_step (guard (by first | assumption | rfl)) ?_
  | refine bind_step (fieldRun Leg.cachedMm lb) ?_
  | refine bind_step (fieldRun Leg.cachedIm le) ?_
  | refine bind_step (by first | exact k | exact oi | exact raw | exact effRun | exact mmRun | exact imRun) ?_
  | refine bind_step (a := s.readU64 _) (t := s) rfl ?_
  | refine bind_step (a := s.readU8 _) (t := s) rfl ?_
  | refine bind_step (a := s.readU32 _) (t := s) rfl ?_
  | exact (rfl : pure () e = .ok () e))

/-- Constructive discharge of `Core.Kernels.verifyLegFreshAgainstMkt` for one live open leg. -/
theorem liveAgainst_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (span : SpanValid lp Leg.size) (owner : accOwner s mkt = readPubkey s pid)
    (size : s.readU64 (mkt + ABI.accDataLenOffset) = Market.size)
    (magic : (Market.read s (AccountView.dataPtr mkt)).magic = MAGIC_MARKET)
    (hs : (Leg.read s lp).side ≠ SIDE_FLAT) (hr : 0 < (Leg.read s lp).rawBasis.toNat)
    (bk : (Leg.read s lp).bankruptMark = 0)
    (entry : (Leg.read s lp).entryK = (if (Leg.read s lp).side = SIDE_LONG then
      (Market.read s (AccountView.dataPtr mkt)).kLong else (Market.read s (AccountView.dataPtr mkt)).kShort))
    (post : ((Market.read s (AccountView.dataPtr mkt)).lastOracleSlot != slot ||
      (Leg.read s lp).postOracle == 1) = true)
    (mmEq : (Leg.read s lp).cachedMm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).mmBps)
    (fits : LiveMarginFits (Leg.read s lp) (Market.read s (AccountView.dataPtr mkt))) (room : StackRoom s 40)
    (imEq : (Leg.read s lp).cachedIm.toNat = newMarginNat (Leg.read s lp)
      (Market.read s (AccountView.dataPtr mkt)) (Market.read s (AccountView.dataPtr mkt)).imBps)
    (young : Core.Kernels.Specs.YoungPrice (Market.read s (AccountView.dataPtr mkt)) slot) :
    ∃ t, Core.Kernels.verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, step, mem, mm, im⟩ :=
    openMargins_clean hs hr room fits.1 fits.2.1 fits.2.2
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr span (by
    have stA := (effQtyCeil_spec (room.mono (by omega)) effRun).2
    have stB := (computeMarginWithAdlFloor_spec
      (StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA.1) mmRun).2
    exact stA.2.1.trans_same stB.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr span mem (by simp)
  have mmEq := UInt64.toNat_inj.mp (mmEq.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmEq imE
  have sel := fun oL oS vL vS => TypedMultiMarketOutageExit.load_sideSel s (AccountView.dataPtr mkt) L.side oL oS vL vS
  have k := sel Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := sel Market.oiLongOff Market.oiShortOff M.oiLong M.oiShort rfl rfl
  have raw := sel Market.rawBasisLongOff Market.rawBasisShortOff M.rawBasisLong M.rawBasisShort rfl rfl
  suffices run : Core.Kernels.verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () e from
    ⟨e, run, ⟨step, mem, (liveFrame room run).slotEq⟩⟩
  unfold Core.Kernels.verifyLegFreshAgainstMkt
  refine bind_step ((requireKeyEq_ok_iff ..).mpr ⟨owner, rfl⟩) ?_
  have bk := beq_iff_eq.mpr bk
  change (s.readU8 (lp + Leg.bankruptMarkOff) == 0) = true at bk
  have entry := beq_iff_eq.mpr entry
  have cm := beq_iff_eq.mpr mmEq
  have ci := beq_iff_eq.mpr imE
  have magic := beq_iff_eq.mpr magic
  have size := beq_iff_eq.mpr size
  live_steps
  simp only [bk, Bool.or_true, ↓reduceIte]
  live_steps

end Percolator.Verify.AbstractVaultOpenMargin

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenMargin."
