/-
  Percolator.Verify.TypedWithdrawOpenMultiLeg -- Issue #110:
  constructive Op 7 collateral withdrawal from a live multi-leg portfolio. Every open leg
  sits on a live trailing market, and the requested amount keeps the post-withdrawal IM gate.
-/
import Percolator.Verify.TypedMultiMarketOutageExit
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedWindDownLosingLeg
import LeanSVM.Verify.ConstructiveChainAuto
import LeanSVM.Verify.MultiAccountFrameAuto
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.DispatchFrameTactic

namespace Percolator.Verify.TypedWithdrawOpenMultiLeg

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Verify.MultiAccountFrameAuto LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownLosingLeg (nextCursor_of_hdrUnchanged)
open Percolator.Verify.TypedMultiMarketOutageExit (load_sideSel)
open Percolator.Verify.TypedLiqMultiLegExists (witSparseBytes witSparseBytes_size witU32 witU64 witPubkey)

private abbrev SameEnv (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
  t.txDataAllocated = s.txDataAllocated ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
  t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private def Plain (s t : SvmState) : Prop :=
  (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x) ∧ SameEnv s t

private theorem Plain.refl (s : SvmState) : Plain s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Plain.trans {s t u : SvmState} (le : t.stackSp.toNat ≤ s.stackSp.toNat)
    (h : Plain s t) (g : Plain t u) : Plain s u :=
  ⟨fun x hx => (g.1 x (Nat.le_trans le hx)).trans (h.1 x hx),
   g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.1.trans h.2.2.2.1,
   g.2.2.2.2.1.trans h.2.2.2.2.1, g.2.2.2.2.2.1.trans h.2.2.2.2.2.1,
   g.2.2.2.2.2.2.trans h.2.2.2.2.2.2⟩

private theorem Plain.sameEnv {s t : SvmState} (h : Plain s t) : SameEnv s t := h.2

private theorem findMktInTrailLoop_step7 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 7 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨7 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    ∀ rem k : Nat, k + rem = trailing.length → k ≤ r.val →
      Core.Kernels.findMktInTrailLoop (b.slotPtr (7 + k)) lpKey (UInt64.ofNat rem) s =
        .ok (b.slotPtr (7 + r.val)) s
  | 0, _, _, _ => by omega
  | rem' + 1, k, hSum, hLe => by
    have hkLt : k < trailing.length := by omega
    have h64 : 7 + trailing.length < 2 ^ 64 :=
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, hmLen] using hLen : b.specs.length = _) ▸
        b.validInput.lenLt64
    have hfit1 : rem' + 1 < 2 ^ 64 := by omega
    let idxFin : Fin n := ⟨7 + k, by omega⟩
    have sb := slot_basic b (hNd idxFin)
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hMark : s.readU8 (b.slotPtr (7 + k)) = ABI.nonDupMarker :=
      (hHdr idxFin (b.slotPtr idxFin.val) ⟨Nat.le_refl _, by omega⟩).symm.trans sb.2.2.1
    have hKeyAt : readPubkey s (AccountView.keyPtr (b.slotPtr (7 + k))) = trailing[k] :=
      (b.slot_hdr_info_of_unchanged (hNd idxFin) (hHdr idxFin)).1.trans (hKeys ⟨k, hkLt⟩)
    have hrk : UInt64.ofNat (rem' + 1) > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit1, UInt64.toNat_zero]
      omega)
    rw [Core.Kernels.findMktInTrailLoop, dite_eq_left hrk]
    refine bind_step ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩) ?_
    rw [ite_eq_left (beq_iff_eq.mpr hMark)]
    by_cases heq : k = r.val
    · subst heq
      exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true (hKeyAt.trans hMatch.symm)).symm, rfl⟩) rfl
    · have hNePk : trailing[k] ≠ trailing[r.val] :=
        (List.pairwise_iff_getElem.mp hTrailNd) k r.val hkLt r.isLt (Nat.lt_of_le_of_ne hLe heq)
      have hNext := nextCursor_of_hdrUnchanged (i := idxFin) (by omega) (hNd idxFin) (hHdr idxFin)
      rw [show (7 + k) + 1 = 7 + (k + 1) from by omega] at hNext
      have hSub : UInt64.ofNat (rem' + 1) - 1 = UInt64.ofNat rem' :=
        (UInt64.ofNat_sub (show 1 ≤ rem' + 1 by omega)).symm
      rw [hSub]
      exact bind_step ((pubkeyEq_ok_iff ..).mpr
          ⟨(decide_eq_false fun e => hNePk (hKeyAt.symm.trans (e.trans hMatch))).symm, rfl⟩)
        (by
          rw [ite_eq_right (by decide)]
          exact bind_step hNext (findMktInTrailLoop_step7 trailing hLen hmLen hNd hHdr hKeys hTrailNd lpKey r hMatch
            rem' (k + 1) (by omega) (by omega)))

/-- `findMktInTrailLoop` resolves any market key present in `trailing` to its exact slot pointer. -/
private theorem findMktInTrailLoop_mem7 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {s : SvmState}
    (trailing : List Pubkey) (hLen : n = 7 + trailing.length) (hmLen : metas.length = n)
    (hNd : ∀ i : Fin n, b.nonDup i = true)
    (hHdr : ∀ i : Fin n, AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (hKeys : ∀ r : Fin trailing.length, b.key ⟨7 + r.val, by omega⟩ = trailing[r.val])
    (hTrailNd : trailing.Nodup) (lpKey : Ptr)
    (r : Fin trailing.length) (hMatch : readPubkey s lpKey = trailing[r.val]) :
    Core.Kernels.findMktInTrailLoop (b.slotPtr 7) lpKey (UInt64.ofNat trailing.length) s =
      .ok (b.slotPtr (7 + r.val)) s := by
  simpa only [Nat.add_zero] using findMktInTrailLoop_step7 trailing hLen hmLen hNd hHdr hKeys hTrailNd
    lpKey r hMatch trailing.length 0 (Nat.zero_add _) (Nat.zero_le _)

/-- The arithmetic bounds needed to recompute live MM and IM, including the ADL dust cushion. -/
def LiveMarginFits (L : Leg) (M : Market) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.mmBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64 ∧
  marginReqNat (effNat L M) M.markPrice.toNat M.imBps.toNat +
    adlDustNat (effNat L M) (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
      (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat < 2 ^ 64

private theorem mulDiv64Ceil_plain {a b d q : UInt64} {s t : SvmState} (hSp : 8 ≤ s.stackSp.toNat)
    (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q t) : Plain s t := by
  unfold LeanSVM.Math.mulDiv64Ceil at h
  by_cases hd : (d != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h
      cases h
      exact Plain.refl _
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : Math.mulDiv64 a b d s with
      | err _ _ =>
        rw [hmd] at h
        cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have p1 : Plain s s1 := by
          rcases mulDiv64_state_eq a b d q0 s s1 hmd with rfl | rfl
          · exact Plain.refl _
          · have h8 : (8 : UInt64).toNat = 8 := rfl
            have := s.stackSp.toNat_lt
            have hsub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
            refine ⟨fun x hx => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hx' : ¬ inSpan (s.stackSp - 8) 8 x := fun hin => by
              unfold inSpan at hin
              omega
            exact mem_writeU64_outside_span { s with stackSp := s.stackSp - 8 } (s.stackSp - 8) x q0
              (by omega) hx'
        split at h
        all_goals split at h
        all_goals first
          | (cases h
             exact p1)
          | (have ht := PureM.checkedAdd64 q0 1 s1 q t h
             subst ht
             exact p1)
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h

private theorem effQtyCeil_exists_clean (rawB oi raw : UInt64) {s : SvmState} (hSp : StackRoom s 8) :
    ∃ r t, Core.Kernels.effQtyCeil rawB oi raw s = .ok r t ∧
      StepOK s t 8 ∧ Plain s t := by
  unfold Core.Kernels.effQtyCeil
  split
  · exact ⟨_, _, rfl, StepOK.refl _ _, Plain.refl _⟩
  split
  · exact ⟨_, _, rfl, StepOK.refl _ _, Plain.refl _⟩
  rename_i hge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge)))
  obtain ⟨q, t, run, -, -, step, mem, sl⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s
    (by simpa using ‹¬ (raw == 0) = true›) (Nat.lt_of_le_of_lt le rawB.toNat_lt) hSp
  exact ⟨q, t, run, ⟨step, memStackOr_false_of_stack mem, sl⟩, mulDiv64Ceil_plain hSp.1 run⟩

private theorem cmaf_exists_clean (eff oi raw mark bps floor : UInt64) {s : SvmState} (hSp : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h3 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, Core.Kernels.computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t ∧
      StepOK s t 16 ∧ Plain s t := by
  unfold Core.Kernels.computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, by simp [he], StepOK.refl _ _, Plain.refl _⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, hm1, sl1⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (hSp.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h3
  have hRoom1 := StackStep.room_after (need := 8) (k := 8) hSp hs1
  obtain ⟨q2, s2, r2, -, -, hs2, hm2, sl2⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    hRoom1
  have hReq : Core.Kernels.computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [Core.Kernels.computeMarginReq, ite_eq_right he]
    exact bind_step r1 r2
  have hq2 := (computeMarginReq_spec hSp hReq).1
  exact ⟨_, s2, bind_step hReq (bind_step (checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2])) rfl),
    ⟨(hs1.trans hs2).mono (by omega), (memStackOr_false_of_stack hm1).trans_same (memStackOr_false_of_stack hm2),
      sl2.trans sl1⟩,
    (mulDiv64Ceil_plain (Nat.le_trans (by decide) (Nat.le_of_lt hSp.1)) r1).trans hs1.2
      (mulDiv64Ceil_plain hRoom1.1 r2)⟩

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
      StepOK s t 40 ∧ Plain s t ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nM < M.minMm)) = true
        then M.minMm else nM).toNat = newMarginNat L M M.mmBps ∧
      (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (nI < M.minMm)) = true
        then M.minMm else nI).toNat = newMarginNat L M M.imBps := by
  let oi := if L.side = SIDE_LONG then M.oiLong else M.oiShort
  let raw := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
  obtain ⟨eff, a, run, okA, plA⟩ := effQtyCeil_exists_clean L.rawBasis oi raw (room.mono (by omega))
  obtain ⟨eq, _⟩ := effQtyCeil_spec (room.mono (by omega)) run
  have value : eff.toNat = effNat L M := by simp [eq, effNat, hs, UInt64.pos_iff_ne_zero.mp hr, oi, raw]
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) okA.1
  obtain ⟨nM, b, runM, okB, plB⟩ := cmaf_exists_clean eff oi raw M.markPrice M.mmBps M.minMm roomA
    (value ▸ notional) (value ▸ mm)
  obtain ⟨mVal, _⟩ := computeMarginWithAdlFloor_spec roomA runM
  have roomB := StackStep.room_after (need := 16) (k := 24) room (okA.1.trans okB.1)
  obtain ⟨nI, t, runI, okC, plC⟩ := cmaf_exists_clean eff oi raw M.markPrice M.imBps M.minMm roomB
    (value ▸ notional) (value ▸ im)
  obtain ⟨iVal, _⟩ := computeMarginWithAdlFloor_spec roomB runI
  exact ⟨eff, a, nM, b, nI, t, run, runM, runI, ((okA.trans okB).trans okC).mono (by omega),
    (plA.trans okA.1.2 plB).trans (Nat.le_trans okB.1.2 okA.1.2) plC, newMargin_toNat value mVal rfl,
    newMargin_toNat value iVal rfl⟩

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

open Core.Kernels in
private theorem liveAgainst_exists {p lp mkt pid slot : Ptr} {s : SvmState}
    (span : SpanValid lp Leg.size)
    (owner : accOwner s mkt = readPubkey s pid)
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
    ∃ t, verifyLegFreshAgainstMkt p lp mkt pid slot true s = .ok () t ∧ StepOK s t 40 ∧ Plain s t := by
  let L := Leg.read s lp
  let M := Market.read s (AccountView.dataPtr mkt)
  obtain ⟨eff, a, nM, b, nI, e, effRun, mmRun, imRun, okE, plE, mm, im⟩ :=
    openMargins_clean hs hr room fits.1 fits.2.1 fits.2.2
  have lb : Leg.read b lp = L := Leg.read_eq_of_memStackOr span
    (by
      have stA := (effQtyCeil_spec (room.mono (by omega)) effRun).2
      have stB := (computeMarginWithAdlFloor_spec
        (StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stA.1) mmRun).2
      exact stA.2.1.trans_same stB.2.1) (by simp)
  have le : Leg.read e lp = L := Leg.read_eq_of_memStackOr span okE.2.1 (by simp)
  have mmEq := UInt64.toNat_inj.mp (mmEq.trans mm.symm)
  have imE := UInt64.toNat_inj.mp (imEq.trans im.symm)
  simp only [bne_iff_ne.mpr hs, Bool.true_and] at mmEq imE
  have k := load_sideSel s (AccountView.dataPtr mkt) L.side Market.kLongOff Market.kShortOff M.kLong M.kShort rfl rfl
  have oi := load_sideSel s (AccountView.dataPtr mkt) L.side Market.oiLongOff Market.oiShortOff
    M.oiLong M.oiShort rfl rfl
  have raw := load_sideSel s (AccountView.dataPtr mkt) L.side Market.rawBasisLongOff Market.rawBasisShortOff
    M.rawBasisLong M.rawBasisShort rfl rfl
  refine ⟨e, ?_, okE, plE⟩
  unfold verifyLegFreshAgainstMkt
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

private def LiveTrailFacts (p progId trailStart trailCnt slot : UInt64) (t : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
      (Leg.read t (Core.Kernels.legPtrAt p j)).active = 0 ∨
        (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_FLAT ∨
      ∃ (mkt : UInt64) (M : Market),
        Core.Kernels.findMktInTrailLoop trailStart (Core.Kernels.legPtrAt p j + Leg.marketOff)
            trailCnt t = .ok mkt t ∧
        mkt ≠ 0 ∧ Market.read t (AccountView.dataPtr mkt) = M ∧
        readPubkey t (AccountView.keyPtr mkt) = (Leg.read t (Core.Kernels.legPtrAt p j)).market ∧
        accOwner t mkt = readPubkey t progId ∧
        t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ M.magic = MAGIC_MARKET ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).active ≠ 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).side ≠ SIDE_FLAT ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).lastRefreshSlot = slot ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).bankruptMark = 0 ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat ≤
          (Leg.read t (Core.Kernels.legPtrAt p j)).lockedMm.toNat ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedMm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.mmBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).cachedIm.toNat =
          newMarginNat (Leg.read t (Core.Kernels.legPtrAt p j)) M M.imBps ∧
        (Leg.read t (Core.Kernels.legPtrAt p j)).entryK =
          (if (Leg.read t (Core.Kernels.legPtrAt p j)).side = SIDE_LONG then M.kLong else M.kShort) ∧
        (M.lastOracleSlot ≠ slot ∨ (Leg.read t (Core.Kernels.legPtrAt p j)).postOracle = 1) ∧
        0 < (Leg.read t (Core.Kernels.legPtrAt p j)).rawBasis.toNat ∧
        LiveMarginFits (Leg.read t (Core.Kernels.legPtrAt p j)) M ∧
        (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
        M.status = STATUS_ACTIVE

private theorem freshLoop_multi {p ctx progId trailStart trailCnt slot : UInt64} {s : SvmState}
    (hTrailCnt : trailCnt > 0)
    (c0 : s.readU64 (ctx + 0) = progId) (c16 : s.readU64 (ctx + 16) = 0)
    (c24 : s.readU64 (ctx + 24) = trailStart) (c32 : s.readU64 (ctx + 32) = trailCnt)
    (hFc : ctx ≠ 0) (hCtx : ctx = s.stackSp) (hCtxHi : ctx.toNat + 40 < 2 ^ 64)
    (room : StackRoom s 832)
    (span : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (hLeg : ∀ t : SvmState, (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) →
      LiveTrailFacts p progId trailStart trailCnt slot t) :
    ∃ t, Core.Kernels.checkAllLegsFreshLoop p ctx slot 0 true s = .ok () t ∧
      512 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ ctx.toNat ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) ∧ SameEnv s t := by
  suffices go : ∀ (j : UInt64) (t : SvmState),
      StepOK s t (40 * j.toNat) → Plain s t →
      ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot j true t = .ok () u ∧
        StepOK s u (40 * max j.toNat 8) ∧ Plain s u by
    obtain ⟨u, run, okU, plU⟩ := go 0 s (StepOK.refl s 0) (Plain.refl s)
    have hMax : 40 * max (0 : UInt64).toNat 8 = 320 := rfl
    rw [hMax] at okU
    have hSpU := okU.1.1
    have hRm := room.1
    exact ⟨u, run, by omega, hCtx ▸ okU.1.2,
      fun x hx => okU.2.1 x (fun h => h.elim (Nat.not_lt.mpr hx) id), plU.sameEnv⟩
  intro j
  induction j using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 j hj =>
    intro t okT plT
    refine ⟨t, ?_, okT.mono (by omega), plT⟩
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left hj]
    rfl
  | case2 j hj next =>
    intro t okT plT
    have hj8 : j.toNat < 8 := Nat.lt_of_not_le fun e => hj (UInt64.le_iff_toNat_le.mpr e)
    have c1 : (1 : UInt64).toNat = 1 := rfl
    have hn : (j + 1).toNat = j.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have high (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : t.mem x = s.mem x :=
      okT.2.1 x (fun h => h.elim (Nat.not_lt.mpr hx) id)
    have rd (o : UInt64) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
      have nw : (ctx + o).toNat = ctx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => plT.1 x (by
        unfold inSpan at hx
        have : (8 : UInt64).toNat = 8 := rfl
        rw [← hCtx]
        omega)
    have roomT : StackRoom t 40 := ⟨by
      have := okT.1.1
      have := room.1
      omega, Nat.le_trans okT.1.2 room.2⟩
    have finish (v : SvmState) (ov : StepOK t v 40) (pv : Plain t v) :
        ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot (j + 1) true v = .ok () u ∧
          StepOK s u (40 * max j.toNat 8) ∧ Plain s u := by
      have hBnd : 40 * (j.toNat + 1) ≤ 40 * (j + 1).toNat := by
        rw [hn]
        exact Nat.le_refl _
      obtain ⟨u, runNext, ou, pu⟩ := next v ((okT.trans ov).mono (by omega)) (plT.trans okT.1.2 pv)
      have hMax : 40 * max (j + 1).toNat 8 = 40 * max j.toNat 8 := by
        rw [hn]
        omega
      exact ⟨u, runNext, hMax ▸ ou, pu⟩
    have skip := finish t (StepOK.refl _ _) (Plain.refl _)
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right hj]
    rcases hLeg t high j hj8 with hFlat | hFlat | ⟨mkt, M, hFind, hmNe, hM, _, hOwn, hSz, hMag,
      hAct, hSide, hFresh, hBk, hLock, hCm, hCi, hK, hOra, hRaw, hFits, hAge, _⟩
    · obtain ⟨u, run, ou, pu⟩ := skip
      refine ⟨u, bind_step rfl ?_, ou, pu⟩
      change t.readU8 _ = 0 at hFlat
      rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
      exact run
    · obtain ⟨u, run, ou, pu⟩ := skip
      refine ⟨u, bind_step rfl ?_, ou, pu⟩
      by_cases hA : (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step rfl ?_
        change t.readU8 _ = SIDE_FLAT at hFlat
        rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
        exact run
      · rw [ite_eq_right hA]
        exact run
    · obtain ⟨v, against, okV, plV⟩ := liveAgainst_exists (p := p) (span j hj8) hOwn hSz (hM ▸ hMag) hSide hRaw hBk
        (by simpa [hM] using hK)
        (by
          rw [hM]
          exact (Bool.or_eq_true _ _).mpr (hOra.imp bne_iff_ne.mpr beq_iff_eq.mpr))
        (by simpa [hM] using hCm) (by simpa [hM] using hFits) roomT (by simpa [hM] using hCi)
        (hM ▸ fun _ => hAge)
      have verify : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p j) ctx slot true t = .ok () v := by
        unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId
          Core.Kernels.FreshCtx.get_mktArr Core.Kernels.FreshCtx.get_nArr
          Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
        refine bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))
        rw [(rd 0 (by decide)).trans c0, (rd 16 (by decide)).trans c16,
          (rd 24 (by decide)).trans c24, (rd 32 (by decide)).trans c32,
          ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
        refine bind_step (a := (0 : UInt64)) rfl ?_
        dsimp only
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true), ite_eq_left hTrailCnt]
        exact bind_step hFind (bind_step (guard (bne_iff_ne.mpr hmNe)) against)
      obtain ⟨u, run, ou, pu⟩ := finish v okV plV
      refine ⟨u, bind_step rfl ?_, ou, pu⟩
      rw [ite_eq_left (bne_iff_ne.mpr hAct :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true)]
      refine bind_step rfl ?_
      rw [ite_eq_left (bne_iff_ne.mpr hSide :
        (t.readU8 (Core.Kernels.legPtrAt p j + Leg.sideOff) != SIDE_FLAT) = true)]
      refine bind_step rfl (bind_step (guard (beq_iff_eq.mpr hFresh))
        (bind_step rfl (bind_step rfl (bind_step rfl (bind_step (guard
          ((Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr hBk,
            decide_eq_true (UInt64.le_iff_toNat_le.mpr hLock)⟩)) ?_)))))
      rw [ite_eq_left (bne_iff_ne.mpr hFc)]
      exact bind_step verify run

/-- Op 7 account metas: the seven base accounts followed by one read-only trailing
    market account per open leg. -/
def withdrawMultiMetas (dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (trailKeys : List Pubkey) : List TxAccMeta :=
  withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey ++
    trailKeys.map fun k => ⟨k, false⟩

private theorem serialized_liveTrailFacts {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {trailKeys : List Pubkey}
    (b : TxSlotBundle c metas sg ix pid (7 + trailKeys.length)) (mktAcct : Nat → ChainAcct)
    (hLenM : metas.length = 7 + trailKeys.length)
    (nd : ∀ i : Fin (7 + trailKeys.length), b.nonDup i = true)
    (fs : (b.acct ⟨1, by omega⟩).data.size = portfolioLayout.totalSize.toNat)
    (hAcctM : ∀ r (hr : r < trailKeys.length), b.acct ⟨7 + r, by omega⟩ = mktAcct r)
    (hKeyM : ∀ r (hr : r < trailKeys.length), b.key ⟨7 + r, by omega⟩ = trailKeys[r])
    (trailNd : trailKeys.Nodup)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = b.sPre.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ b.sPre.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if b.sPre.slot ≥ M.lastOracleSlot then b.sPre.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (sF0 : SvmState) (hAg : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = b.sPre.mem x) :
    LiveTrailFacts (b.dataPtr 1) b.progIdPtr (b.slotPtr 7) (UInt64.ofNat trailKeys.length) b.sPre.slot sF0 := by
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt (nd i)
  have g1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size := Nat.le_of_eq fs.symm
  obtain ⟨_, preL, _⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) g1
  have gM (r : Nat) (hr : r < trailKeys.length) :
      Market.size.toNat ≤ (b.acct ⟨7 + r, by omega⟩).data.size := by
    rw [hAcctM r hr, mktSz r hr]
    exact Nat.le_refl _
  have frame : MemStackOr b.sPre sF0 (fun _ => False) := fun x h => hAg x (Nat.le_of_not_gt (h ∘ Or.inl))
  have fSpan : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
    rwa [fs] at v
  have hL (j : UInt64) (hj : j.toNat < 8) :
      Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j) =
        portfolioLayout.readSlotBytes (b.acct ⟨1, by omega⟩).data j.toNat :=
    (leg_read_of_frame fSpan hj frame).trans
      (by simpa only [UInt64.ofNat_toNat] using (preL j.toNat hj).symm)
  have hHdr : ∀ i : Fin (7 + trailKeys.length), AccMemUnchanged b.sPre sF0 (b.slotPtr i.val) 88 :=
    fun i x hx => (hAg x (Nat.le_trans (fF i).above hx.1)).symm
  intro j hj8
  have hLj := hL j hj8
  rcases openLegs ⟨j.toNat, hj8⟩ with hFlat | hFlat | ⟨r, hOpen⟩
  · exact Or.inl ((congrArg Leg.active hLj).trans hFlat)
  · exact Or.inr (Or.inl ((congrArg Leg.side hLj).trans hFlat))
  · right
    right
    let rf : Fin (7 + trailKeys.length) := ⟨7 + r.val, by omega⟩
    have preMR : Market.readBytes (mktAcct r.val).data = Market.read b.sPre (b.dataPtr (7 + r.val)) := by
      have h := Market.readBytes_eq_read_pre b (nd rf) (gM r.val r.isLt)
      rwa [hAcctM r.val r.isLt] at h
    have hMatch : readPubkey sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j + Leg.marketOff) =
        trailKeys[r.val] := (congrArg Leg.market hLj).trans hOpen.2.2.1
    have hFind := findMktInTrailLoop_mem7 trailKeys rfl hLenM nd hHdr (fun q => hKeyM q.val q.isLt) trailNd
      (Core.Kernels.legPtrAt (b.dataPtr 1) j + Leg.marketOff) r hMatch
    have hNe : b.slotPtr (7 + r.val) ≠ 0 := fun e => absurd (e ▸ (fF rf).above) (by decide)
    have hMktRead : Market.read sF0 (AccountView.dataPtr (b.slotPtr (7 + r.val))) =
        Market.readBytes (mktAcct r.val).data :=
      (Market.read_eq_of_memStackOr ((fF rf).spanValid (gM r.val r.isLt)) frame (fun _ _ h => h)).trans preMR.symm
    have spanJ : SpanValid (b.slotPtr (7 + r.val)) 88 := by
      have sJ := (b.slot_spanValid (nd rf)).2
      rw [hAcctM r.val r.isLt, mktSz r.val r.isLt] at sJ
      exact SpanValid.mono (by decide) sJ
    have hdrJ := CpiBufAuto.HdrEq.of_unchanged spanJ (fun x hx => (hAg x (Nat.le_trans spanJ.1 hx.1)).symm)
    have disP := b.disj_progId (nd rf)
    have hiPJ : STACK_MEM_HI.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 ≤ 2 ^ 64 :=
      ⟨Nat.le_trans (fF rf).above (by omega), by omega⟩
    have hOwnEq : accOwner sF0 (b.slotPtr (7 + r.val)) = readPubkey sF0 b.progIdPtr :=
      hdrJ.owner.trans (((fF rf).owner.trans ((congrArg ChainAcct.owner (hAcctM r.val r.isLt)).trans
        ((mktOwn r.val r.isLt).trans b.lift_progId.symm))).trans (op7_readPubkey_of_eqHi hAg hiPJ.1 hiPJ.2).symm)
    have hLenEq : sF0.readU64 (b.slotPtr (7 + r.val) + ABI.accDataLenOffset) = Market.size :=
      hdrJ.dataLen.trans ((fF rf).dataLen.trans (congrArg UInt64.ofNat
        ((congrArg (·.data.size) (hAcctM r.val r.isLt)).trans (mktSz r.val r.isLt))))
    have hKeyEq : readPubkey sF0 (AccountView.keyPtr (b.slotPtr (7 + r.val))) =
        (Leg.read sF0 (Core.Kernels.legPtrAt (b.dataPtr 1) j)).market :=
      (hdrJ.key.trans (fF rf).key).trans ((hKeyM r.val r.isLt).trans
        (hOpen.2.2.1.symm.trans (congrArg Leg.market hLj).symm))
    refine ⟨b.slotPtr (7 + r.val), Market.readBytes (mktAcct r.val).data, hFind, hNe, hMktRead,
      hKeyEq, hOwnEq, hLenEq, mktMagic r.val r.isLt, ?_⟩
    rw [hLj]
    exact ⟨hOpen.1, hOpen.2.1, hOpen.2.2.2⟩

private theorem op7_core_withdraw_open_multiLeg {input : Ptr} {dex pfl owner destTok mint vaultPda tokProg :
    AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64} {trailStart trailCnt : Ptr} {s : SvmState}
    (hParse : parseStrict7Trail input PErr.aliasedAccounts s = .ok (dex, pfl, owner, destTok, mint, vaultPda, tokProg,
      trailStart, trailCnt, ix, progId) s)
    (hBase : s.cpiBaselineMem = none) (hLinked : s.linkedCalleeProgs = [])
    (hSlots : ∀ a ∈ [vaultPda, mint, destTok], CallerAccount s a)
    (hVD : spansDisjoint vaultPda 253 destTok 253)
    (hVM : spansDisjoint vaultPda 253 mint 170) (hDM : spansDisjoint destTok 253 mint 170)
    (hVaultCallerW : accCallerWritable s vaultPda = true) (hDestCallerW : accCallerWritable s destTok = true)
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
    (hDisjVD : spansDisjoint (AccountView.dataPtr vaultPda + 64) 8 (AccountView.dataPtr destTok + 64) 8)
    (hIxLen : ix.len ≥ 9) (hAmtLoad : s.readU64 (ix.ptr + 1) = amount) (hAmtPos : amount > 0)
    (hOwnerSig : s.mem (owner + ABI.accIsSignerOffset) ≠ 0) (hDexWr : s.mem (dex + ABI.accIsWritableOffset) ≠ 0)
    (hPflWr : s.mem (pfl + ABI.accIsWritableOffset) ≠ 0) (_hVaultWr : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0)
    (_hDestWr : s.mem (destTok + ABI.accIsWritableOffset) ≠ 0) (hDexOwn : accOwner s dex = readPubkey s progId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hDexMagic : s.readU32 (AccountView.dataPtr dex + DexOff.magic) = MAGIC_DEX)
    (hPflOwn : accOwner s pfl = readPubkey s progId)
    (hPflLen : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (hPflMagic : s.readU32 (AccountView.dataPtr pfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (hPflDex : accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex))
    (hPflOwner : accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner))
    (hTokND : s.mem tokProg = ABI.nonDupMarker) (hMintND : s.mem mint = ABI.nonDupMarker)
    (hVaultND : s.mem vaultPda = ABI.nonDupMarker) (hTokId : accKey s tokProg = splTokenProgId)
    (hDexMint : accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint))
    (hDexVault : accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda))
    (hDestNeV : accKey s destTok ≠ accKey s vaultPda) (hMintNeD : accKey s mint ≠ accKey s destTok)
    (hMintNeV : accKey s mint ≠ accKey s vaultPda)
    (hSpAlign : s.stackSp.toNat % 8 = 0) (hTrailCnt : trailCnt > 0)
    (hLoop : ∀ (fc : Ptr) (sF0 : SvmState), fc.toNat = s.stackSp.toNat - 80 →
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF0.mem x = s.mem x) →
      sF0.readU64 (fc + 0) = progId → sF0.readU64 (fc + 8) = 0 → sF0.readU64 (fc + 16) = 0 →
      sF0.readU64 (fc + 24) = trailStart → sF0.readU64 (fc + 32) = trailCnt →
      sF0.stackSp = fc → SameEnv s sF0 →
      ∃ sF : SvmState, Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) fc s.slot 0 true sF0 = .ok () sF ∧
        512 ≤ sF.stackSp.toNat ∧ sF.stackSp.toNat ≤ fc.toNat ∧
        (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sF.mem x = sF0.mem x) ∧ SameEnv sF0 sF)
    (hCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat)
    (hNoOvTot : ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
      (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64)
    (hImOk : (s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
      ((s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat) +
        (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat)
    (hTotCapGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital)).toNat)
    (hVaultBalGe : amount.toNat ≤ (s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance)).toNat)
    (hVaultOwn : accOwner s vaultPda = splTokenProgId) (hMintOwn : accOwner s mint = splTokenProgId)
    (hDestOwn : accOwner s destTok = splTokenProgId)
    (hVaultSz : s.readU64 (vaultPda + ABI.accDataLenOffset) = 165)
    (hMintSz : s.readU64 (mint + ABI.accDataLenOffset) = 82)
    (hDestSz : s.readU64 (destTok + ABI.accDataLenOffset) = 165)
    (hMintInit : s.mem (AccountView.dataPtr mint + 45) = 1)
    (hMintDec : s.mem (AccountView.dataPtr mint + 44) = s.mem (AccountView.dataPtr dex + DexOff.decimals))
    (hVaultSt : s.mem (AccountView.dataPtr vaultPda + 108) = 1)
    (hDestSt : s.mem (AccountView.dataPtr destTok + 108) = 1)
    (hVaultMint : readPubkey s (AccountView.dataPtr vaultPda) = accKey s mint)
    (hDestMint : readPubkey s (AccountView.dataPtr destTok) = accKey s mint)
    (hVaultNN : s.readU32 (AccountView.dataPtr vaultPda + 109) = 0)
    (hDestNN : s.readU32 (AccountView.dataPtr destTok + 109) = 0)
    (hVaultDelegate : s.readU32 (AccountView.dataPtr vaultPda + 72) = 1 →
      readPubkey s (AccountView.dataPtr vaultPda + 76) ≠ accKey s vaultPda)
    (hVaultAuth : readPubkey s (AccountView.dataPtr vaultPda + 32) = accKey s vaultPda)
    (hSplBal : amount.toNat ≤ (splBalance s vaultPda).toNat)
    (hSplNoOv : (splBalance s destTok).toNat + amount.toNat < 2 ^ 64)
    (hPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s dex) (s.mem (AccountView.dataPtr dex + DexOff.vaultBump)))
      s.callerProgramId = pubkeyToBytes (accKey s vaultPda))
    (hPdaOffCurve : ConcreteIsOffCurvePda (accKey s vaultPda)) :
    ∃ t, Core.VaultOps.handleWithdrawCollateral input s = .ok () t ∧
      t.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      t.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      t.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance t vaultPda = splBalance s vaultPda - amount ∧
      splBalance t destTok = splBalance s destTok + amount ∧
      WritesOnlyRanges s t
        [(AccountView.dataPtr pfl + PflOff.capital, 8), (AccountView.dataPtr dex + DexOff.totalCapital, 8),
         (AccountView.dataPtr dex + DexOff.vaultBalance, 8), (AccountView.dataPtr vaultPda + 64, 8),
         (AccountView.dataPtr destTok + 64, 8)] := by
  have ⟨c0, c8, c16, c24, c32, c40, c64, c80, c88, cHi⟩ :
      (0 : UInt64).toNat = 0 ∧ (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧
      (24 : UInt64).toNat = 24 ∧ (32 : UInt64).toNat = 32 ∧ (40 : UInt64).toNat = 40 ∧
      (64 : UInt64).toNat = 64 ∧ (80 : UInt64).toNat = 80 ∧ (88 : UInt64).toNat = 88 ∧
      STACK_MEM_HI.toNat = 0x300000000 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have c176 : PflOff.capital.toNat = 88 := rfl
  have c184 : DexOff.totalCapital.toNat = 96 := rfl
  have cVbOff : DexOff.vaultBalance.toNat = 88 := rfl
  have c136 : DexOff.size.toNat = 136 := rfl
  have c976 : PflOff.size.toNat = 976 := rfl
  have c88D : (88 + DexOff.size).toNat = 224 := by
    rw [u64_add_toNat_noWrap (by omega)]
    rfl
  have c88P : (88 + PflOff.size).toNat = 1064 := by
    rw [u64_add_toNat_noWrap (by omega)]
    rfl
  have c253 : (88 + (165 : UInt64)).toNat = 253 := rfl
  have c170 : (88 + (82 : UInt64)).toNat = 170 := rfl
  have c88z : (88 + (0 : UInt64)).toNat = 88 := rfl
  have ⟨dDex, dPfl, dVlt, dDst⟩ := And.intro (dataPtr_toNat_of_lt (a := dex) (by omega)) (And.intro
    (dataPtr_toNat_of_lt (a := pfl) (by omega)) (And.intro (dataPtr_toNat_of_lt (a := vaultPda) (by omega))
      (dataPtr_toNat_of_lt (a := destTok) (by omega))))
  have uDj {t : SvmState} {a p v : UInt64} (h : a.toNat + 8 ≤ 2 ^ 64 ∧ p.toNat + 8 ≤ 2 ^ 64 ∧
      (a.toNat + 8 ≤ p.toNat ∨ p.toNat + 8 ≤ a.toNat)) : (t.writeU64 a v).readU64 p = t.readU64 p :=
    readU64_writeU64_disjoint_span t a p v h.1 h.2.1 h.2.2
  obtain ⟨sClk, hClkOk, hClkSp, hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked, hClkHi⟩ :=
    op7_clock s (by omega) hSpHi hSpAlign
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 :=
    (congrArg UInt64.toNat hClkSp).trans ((u64_sub_toNat_noWrap (by omega)).trans (by omega))
  obtain ⟨fc, hfc⟩ : ∃ p, p = sClk.stackSp - 40 := ⟨_, rfl⟩
  have hFcNat : fc.toNat = s.stackSp.toNat - 80 := by
    rw [hfc]
    exact (u64_sub_toNat_noWrap (by omega)).trans (by omega)
  obtain ⟨sFc0, hsFc0⟩ : ∃ t : SvmState, t = { sClk with stackSp := fc } := ⟨_, rfl⟩
  obtain ⟨sFc5, hsFc5⟩ : ∃ t, t = ((((sFc0.writeU64 (fc + 0) progId).writeU64 (fc + 8) 0).writeU64
      (fc + 16) 0).writeU64 (fc + 24) trailStart).writeU64 (fc + 32) trailCnt := ⟨_, rfl⟩
  have fOff (o : UInt64) (ho : o.toNat + 8 ≤ 40) : (fc + o).toNat = fc.toNat + o.toNat ∧
      (fc + o).toNat + 8 ≤ STACK_MEM_HI.toNat :=
    ⟨u64_add_toNat_noWrap (by omega), by
      rw [u64_add_toNat_noWrap (by omega)]
      omega⟩
  have freshFr : MemStackOr sFc0 sFc5 (fun _ => False) := by
    rw [hsFc5]
    exact (CpiBufAuto.stackOnly_writeU64 progId (fOff 0 (by decide)).2).trans_same
      ((CpiBufAuto.stackOnly_writeU64 0 (fOff 8 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 0
        (fOff 16 (by decide)).2).trans_same ((CpiBufAuto.stackOnly_writeU64 trailStart
          (fOff 24 (by decide)).2).trans_same (CpiBufAuto.stackOnly_writeU64 trailCnt (fOff 32 (by decide)).2))))
  have ⟨r0, r8, r16, r24, r32⟩ : sFc5.readU64 (fc + 0) = progId ∧ sFc5.readU64 (fc + 8) = 0 ∧
      sFc5.readU64 (fc + 16) = 0 ∧ sFc5.readU64 (fc + 24) = trailStart ∧ sFc5.readU64 (fc + 32) = trailCnt := by
    have ⟨a0, a8, a16, a24, a32⟩ := And.intro (fOff 0 (by decide)) (And.intro (fOff 8 (by decide))
      (And.intro (fOff 16 (by decide)) (And.intro (fOff 24 (by decide)) (fOff 32 (by decide)))))
    rw [hsFc5]
    exact ⟨(uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans
        (SvmState.readU64_writeU64_same ..)))),
      (uDj (by omega)).trans ((uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))),
      (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)),
      (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..), SvmState.readU64_writeU64_same ..⟩
  have hF0Sp : sFc5.stackSp = fc := by
    rw [hsFc5, hsFc0]
    rfl
  have hFc (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) :=
    ((CpiBufAuto.stackOnly_iff.mp freshFr x hx).trans (by rw [hsFc0])).trans (hClkHi x hx)
  have env0 : SameEnv s sFc5 := by
    rw [hsFc5, hsFc0]
    exact ⟨hClkCpi, hClkCid, hClkAl, hClkPriv, hClkBase, hClkLinked⟩
  obtain ⟨sF, hFreshOk, hFSpLo, hFSpHi, hFHi, hFEnv⟩ :=
    hLoop fc sFc5 hFcNat hFc r0 r8 r16 r24 r32 hF0Sp env0
  have hF (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sF.mem x = s.mem x := (hFHi x hx).trans (hFc x hx)
  let cap := AccountView.dataPtr pfl + PflOff.capital
  let tc := AccountView.dataPtr dex + DexOff.totalCapital
  let vb := AccountView.dataPtr dex + DexOff.vaultBalance
  have ⟨hCapN, hTcN, hVbN, dDP⟩ : cap.toNat = pfl.toNat + 176 ∧ tc.toNat = dex.toNat + 184 ∧
      vb.toNat = dex.toNat + 176 ∧ (pfl.toNat + 1064 ≤ dex.toNat ∨ dex.toNat + 224 ≤ pfl.toNat) :=
    ⟨(u64_add_toNat_noWrap (by omega)).trans (by omega), (u64_add_toNat_noWrap (by omega)).trans (by omega),
      (u64_add_toNat_noWrap (by omega)).trans (by omega), by
        unfold spansDisjoint at hDisjDP
        omega⟩
  obtain ⟨sW1, hsW1⟩ : ∃ t, t = sF.writeU64 cap (s.readU64 cap - amount) := ⟨_, rfl⟩
  obtain ⟨sW2, hsW2⟩ : ∃ t, t = sW1.writeU64 tc (sW1.readU64 tc - amount) := ⟨_, rfl⟩
  obtain ⟨sW3, hsW3⟩ : ∃ t, t = sW2.writeU64 vb (sW2.readU64 vb - amount) := ⟨_, rfl⟩
  have tcEq : sW1.readU64 tc = s.readU64 tc := by
    rw [hsW1]
    exact (uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega))
  have vbEq : sW2.readU64 vb = s.readU64 vb := by
    rw [hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (op7_readU64_of_eqHi hF (by omega) (by omega)))
  have capW : sW3.readU64 cap = s.readU64 cap - amount := by
    rw [hsW3, hsW2, hsW1]
    exact (uDj (by omega)).trans ((uDj (by omega)).trans (SvmState.readU64_writeU64_same ..))
  have tcW : sW3.readU64 tc = s.readU64 tc - amount := by
    rw [hsW3, hsW2, tcEq]
    exact (uDj (by omega)).trans (SvmState.readU64_writeU64_same ..)
  have hW : MemStackOr s sW3 (fun x => ((False ∨ inSpan cap 8 x) ∨ inSpan tc 8 x) ∨ inSpan vb 8 x) := by
    rw [hsW3, hsW2, hsW1]
    exact (((CpiBufAuto.stackOnly_of_forall hF).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans
      (CpiBufAuto.memStackOr_writeU64 _ (by omega))).trans (CpiBufAuto.memStackOr_writeU64 _ (by omega))
  have unch {a : AccountView} (sz : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat) (hi : a.toNat + 88 + sz.toNat < 2 ^ 64)
      (dD : spansDisjoint dex (88 + DexOff.size) a (88 + sz))
      (dP : spansDisjoint pfl (88 + PflOff.size) a (88 + sz)) :
      CpiBufAuto.HdrEq s sW3 a ∧ AccMemUnchanged s sW3 (AccountView.dataPtr a) sz ∧
        SpanValid (AccountView.dataPtr a) sz := by
    have nw : (88 + sz).toNat = 88 + sz.toNat := u64_add_toNat_noWrap (by omega)
    have hu : AccMemUnchanged s sW3 a (88 + sz) := hW.accMemUnchanged ⟨lo, by omega⟩ fun x hx hh => by
      unfold spansDisjoint at dD dP
      simp only [inSpan, false_or] at hx hh
      rw [nw] at hx
      omega
    have dpA := dataPtr_toNat_of_lt (a := a) (by omega)
    exact ⟨CpiBufAuto.HdrEq.of_unchanged ⟨lo, by omega⟩
      (by simpa only [u64_add_0] using hu.subspan ⟨lo, by omega⟩ (off := 0) (subSz := 88) (by simp [nw])),
      hu.subspan ⟨lo, by omega⟩ (off := 88) (subSz := sz) (by simp [nw]), ⟨by omega, by omega⟩⟩
  have uX : AccMemUnchanged s sW3 dex 88 := hW.accMemUnchanged ⟨hDexHi, by omega⟩ fun x hx hh => by
    simp only [inSpan, false_or] at hx hh
    omega
  obtain ⟨hV, dV, vV⟩ := unch 165 hVaultHi hVaultNW hDisjDV hDisjPV
  obtain ⟨hT, dT, vT⟩ := unch 165 hDestHi hDestNW hDisjDD hDisjPD
  obtain ⟨hM, dM, vM⟩ := unch 82 hMintHi hMintNW hDisjDM hDisjPM
  obtain ⟨hK, -, -⟩ := unch 0 hTokHi (by simpa using hTokNW) hDisjDT hDisjPT
  have ⟨hW3Cpi, hW3Cid, hW3Al, hW3Priv, hW3Base, hW3Linked⟩ :
      sW3.cpiHandler = s.cpiHandler ∧ sW3.callerProgramId = s.callerProgramId ∧
        sW3.txDataAllocated = s.txDataAllocated ∧ sW3.callerSlotPrivileges = s.callerSlotPrivileges ∧
        sW3.cpiBaselineMem = s.cpiBaselineMem ∧ sW3.linkedCalleeProgs = s.linkedCalleeProgs := by
    rw [hsW3, hsW2, hsW1]
    exact ⟨hFEnv.1.trans env0.1, hFEnv.2.1.trans env0.2.1, hFEnv.2.2.1.trans env0.2.2.1,
      hFEnv.2.2.2.1.trans env0.2.2.2.1, hFEnv.2.2.2.2.1.trans env0.2.2.2.2.1,
      hFEnv.2.2.2.2.2.trans env0.2.2.2.2.2⟩
  have balV : splBalance sW3 vaultPda = splBalance s vaultPda := (dV.readU64 vV (off := 64) (by decide)).symm
  have balT : splBalance sW3 destTok = splBalance s destTok := (dT.readU64 vT (off := 64) (by decide)).symm
  have dexKey : accKey sW3 dex = accKey s dex :=
    (uX.readPubkey ⟨hDexHi, by omega⟩ (off := ABI.accKeyOffset) (by decide)).symm
  have vmV : readPubkey sW3 (AccountView.dataPtr vaultPda) = accKey s mint := by
    have := (dV.readPubkey vV (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hVaultMint
  have dmT : readPubkey sW3 (AccountView.dataPtr destTok) = accKey s mint := by
    have := (dT.readPubkey vT (off := 0) (by decide)).symm
    simp only [u64_add_0] at this
    exact this.trans hDestMint
  obtain ⟨sCpi, hCpiRun, hCpiVBal, hCpiDBal, hCpiFrame⟩ :=
    tokenTransferCheckedSigned_succeeds_agave (tokProg := tokProg) (vaultPda := vaultPda) (mint := mint)
      (destTok := destTok) (dex := dex) (amount := amount)
      (dec := s.mem (AccountView.dataPtr dex + DexOff.decimals))
      (bump := s.mem (AccountView.dataPtr dex + DexOff.vaultBump)) (tagU32 := TAG_DEX_VAULT) (s := sW3)
      (hW3Cpi.trans hCpi) (hW3Base.trans hBase) (hW3Linked.trans hLinked)
      (fun a ha => by
        obtain ⟨lo, nw, slot⟩ := hSlots a ha
        exact ⟨lo, nw, by simpa only [hW3Priv] using slot⟩)
      (by
        rw [hsW3, hsW2, hsW1]
        exact hFSpLo)
      (by
        rw [hsW3, hsW2, hsW1]
        exact Nat.le_trans hFSpHi (by omega))
      (hW3Al ▸ hTxAlloc) (hW3Cid ▸ hCallerL) hDexHi (by omega)
      hTokHi hTokNW hVaultHi hVaultNW hMintHi hMintNW hDestHi hDestNW
      ((op7_callerWritable_eq hW3Priv hV.isWritable).trans hVaultCallerW)
      ((op7_callerWritable_eq hW3Priv hT.isWritable).trans hDestCallerW)
      (hK.key.trans hTokId) (hV.owner.trans hVaultOwn) (hM.owner.trans hMintOwn) (hT.owner.trans hDestOwn)
      (hV.dataLen.trans hVaultSz) (hM.dataLen.trans hMintSz) (hT.dataLen.trans hDestSz)
      ((dM.readU8 vM (off := 45) (by decide)).symm.trans hMintInit)
      ((dM.readU8 vM (off := 44) (by decide)).symm.trans hMintDec)
      ((dV.readU8 vV (off := 108) (by decide)).symm.trans hVaultSt)
      ((dT.readU8 vT (off := 108) (by decide)).symm.trans hDestSt)
      (vmV.trans hM.key.symm) (dmT.trans hM.key.symm)
      ((dV.readU32 vV (off := 109) (by decide)).symm.trans hVaultNN)
      ((dT.readU32 vT (off := 109) (by decide)).symm.trans hDestNN)
      (fun tag eq => hVaultDelegate ((dV.readU32 vV (off := 72) (by decide)).trans tag)
        ((dV.readPubkey vV (off := 76) (by decide)).trans (eq.trans hV.key)))
      ((dV.readPubkey vV (off := 32) (by decide)).symm.trans (hVaultAuth.trans hV.key.symm))
      (fun e => hDestNeV (hT.key.symm.trans (e.symm.trans hV.key)))
      (fun e => hMintNeD (hM.key.symm.trans (e.trans hT.key)))
      (fun e => hMintNeV (hM.key.symm.trans (e.trans hV.key))) hDisjVD hVD hVM hDM
      (balV.symm ▸ hSplBal) (balT.symm ▸ hSplNoOv)
      (by
        rw [dexKey, hV.key, hW3Cid]
        exact hPda) (hV.key.symm ▸ hPdaOffCurve)
  have cpiRd (a : AccountView) (n p : UInt64) (lo : STACK_MEM_HI.toNat ≤ a.toNat)
      (hV' : spansDisjoint a n vaultPda (88 + 165)) (hD' : spansDisjoint a n destTok (88 + 165))
      (sub : a.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ a.toNat + n.toNat) (hi : p.toNat + 8 ≤ 2 ^ 64) :
      sCpi.readU64 p = sW3.readU64 p := by
    have c253 : ((88 : UInt64) + 165).toNat = 253 := rfl
    have v64 := u64_add_toNat_noWrap (a := AccountView.dataPtr vaultPda) (b := 64) (by omega)
    have d64 := u64_add_toNat_noWrap (a := AccountView.dataPtr destTok) (b := 64) (by omega)
    unfold spansDisjoint at hV' hD'
    exact readU64_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx
      refine hCpiFrame x (by omega) ?_ ?_
      · unfold inSpan
        omega
      · unfold inSpan
        omega
  refine ⟨sCpi, ?_, (cpiRd pfl _ cap hPflHi hDisjPV hDisjPD ⟨by omega, by omega⟩ (by omega)).trans capW,
    (cpiRd dex _ tc hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans tcW,
    (cpiRd dex _ vb hDexHi hDisjDV hDisjDD ⟨by omega, by omega⟩ (by omega)).trans (by
      rw [hsW3, vbEq]
      exact SvmState.readU64_writeU64_same ..),
    hCpiVBal.trans (congrArg (· - amount) balV), hCpiDBal.trans (congrArg (· + amount) balT),
    fun x hx hOut => by
      simp only [inAnyRange_cons, inAnyRange_nil, inSpanNat, not_or, not_false_eq_true, and_true] at hOut
      have h8 : (8 : UInt64).toNat = 8 := rfl
      refine (hCpiFrame x hx ?_ ?_).trans (hW x ?_)
      · unfold inSpan
        rw [h8]
        exact hOut.2.2.2.1
      · unfold inSpan
        rw [h8]
        exact hOut.2.2.2.2
      · intro h
        unfold stackOrRegion inSpan at h
        rw [h8] at h
        rcases h with h | (((h | h) | h) | h)
        · exact absurd h (Nat.not_lt.mpr hx)
        · exact h
        · exact hOut.1 h
        · exact hOut.2.1 h
        · exact hOut.2.2.1 h⟩
  unfold Core.VaultOps.handleWithdrawCollateral
  refine bind_step hParse (op7_req (by simp [hIxLen]) (bind_step ((requireSigner_ok_iff ..).mpr ⟨hOwnerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨hDexWr, rfl⟩) (bind_step ((requireWritable_ok_iff ..).mpr
    ⟨hPflWr, rfl⟩) (bind_step (op7_checkOwnedMagic hDexOwn hDexLen (by simpa [DexOff.magic, u64_add_0] using hDexMagic))
    (bind_step (op7_checkOwnedMagic hPflOwn hPflLen (by simpa [PflOff.magic, u64_add_0] using hPflMagic)) (bind_step
    ((requireKeyEq_ok_iff ..).mpr ⟨hPflDex, rfl⟩) (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨hPflOwner, rfl⟩) (bind_step
    (op7_checkDexVault hTokND hMintND hVaultND hTokId hDexMint hDexVault hMintOwn hVaultOwn)
    (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨hDestNeV, rfl⟩) (op7_ld64 ?_)))))))))))
  rw [hAmtLoad]
  refine op7_req (by simpa using hAmtPos) (bind_step hClkOk (bind_step ((stackAlloc_ok_iff 40 fc sClk sFc0).mpr
    ⟨hfc, hsFc0⟩) ?_))
  unfold Core.Kernels.FreshCtx.set_progId Core.Kernels.FreshCtx.set_mktArr Core.Kernels.FreshCtx.set_nArr
    Core.Kernels.FreshCtx.set_trailStart Core.Kernels.FreshCtx.set_trailCnt
  rw [ite_eq_left hTrailCnt]
  refine op7_st64 (op7_st64 (op7_st64 (op7_st64 (op7_st64 ?_))))
  rw [← hsFc5]
  refine bind_step hFreshOk (op7_ld64 ?_)
  have rdP (off : UInt64) (fit : off.toNat + 8 ≤ 976) :
      sF.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr pfl) (b := off) (by omega)
    exact op7_readU64_of_eqHi hF (by omega) (by omega)
  have ⟨rCap, rLm, rIm, remN⟩ := And.intro (rdP PortfolioHeader.capitalOff (by decide)) (And.intro
    (rdP PortfolioHeader.totalLockedMmOff (by decide)) (And.intro (rdP PortfolioHeader.totalImOff (by decide))
      (u64_sub_toNat_noWrap hCapGe)))
  rw [rCap]
  refine bind_step (checkedSub64_succeeds _ amount _ sF (rCap ▸ hCapGe)) ?_
  unfold PortfolioHeader.get_totalLockedMm PortfolioHeader.get_totalIm PortfolioHeader.set_capital
    Dex.get_decimals Dex.get_vaultBump
  refine op7_ld64 (bind_step (checkedAdd64_succeeds _ _ _ (rLm.symm ▸ remN.symm ▸ hNoOvTot)) (op7_ld64 (op7_req (by
    rw [rLm, rIm]
    simpa [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (remN ▸ hNoOvTot), remN] using hImOk) ?_)))
  have dexByte (off : UInt64) (fit : off.toNat < 8) :
      sW3.readU8 (AccountView.dataPtr dex + off) = s.mem (AccountView.dataPtr dex + off) := hW _ fun h => by
    have := u64_add_toNat_noWrap (a := AccountView.dataPtr dex) (b := off) (by omega)
    simp only [stackOrRegion, inSpan, false_or] at h
    omega
  refine op7_st64 ?_
  rw [← hsW1]
  refine bind_step (fwd_subU64AtErr _ DexOff.totalCapital amount Err.arithmeticOverflow sW1
    (tcEq.symm ▸ hTotCapGe) (by omega : tc.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW2]
  refine bind_step (fwd_subU64AtErr _ DexOff.vaultBalance amount Err.arithmeticOverflow sW2
    (vbEq.symm ▸ hVaultBalGe) (by omega : vb.toNat + 8 ≤ 2 ^ 64)).run ?_
  rw [← hsW3]
  refine op7_ld8 (op7_ld8 ?_)
  rw [dexByte DexOff.decimals (by decide), dexByte DexOff.vaultBump (by decide)]
  exact hCpiRun

/-- Withdrawing excess collateral from a live multi-leg portfolio. For a portfolio
    with arbitrary occupied slots and `k` live trailing markets (`1 ≤ k ≤ 8`),
    matched by key in any order, any amount
    keeping the post-withdrawal IM gate is paid out exactly by Op 7, both through
    `handleWithdrawCollateral` and through `Core.dispatch`, with every leg preserved. -/
theorem op7_withdraw_open_multiLeg_live_constructive (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey
    vaultKey tokKey : Pubkey) (trailKeys : List Pubkey) (d f dst mnt vlt : ChainAcct)
    (mktAcct : Nat → ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] ix)
    (distinct : (dexKey :: pflKey :: ownerKey :: destKey :: mintKey :: vaultKey :: tokKey :: trailKeys).Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst)
    (hmnt : c.accts mintKey = some mnt) (hvlt : c.accts vaultKey = some vlt)
    (hmkt : ∀ r (hr : r < trailKeys.length), c.accts trailKeys[r] = some (mktAcct r))
    (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat)
    (owner : d.owner = pid ∧ f.owner = pid)
    (mktOwn : ∀ r, r < trailKeys.length → (mktAcct r).owner = pid)
    (mktSz : ∀ r, r < trailKeys.length → (mktAcct r).data.size = Market.size.toNat)
    (mktMagic : ∀ r, r < trailKeys.length → (Market.readBytes (mktAcct r).data).magic = MAGIC_MARKET)
    (hk1 : 1 ≤ trailKeys.length) (hk8 : trailKeys.length ≤ 8)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (PortfolioHeader.readBytes f.data).magic =
      MAGIC_PORTFOLIO)
    (linked : (PortfolioHeader.readBytes f.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).owner =
      ownerKey)
    (tokId : tokKey = splTokenProgId) (dexMint : (Dex.readBytes d.data).quoteMint = mintKey)
    (dexVault : (Dex.readBytes d.data).vaultPda = vaultKey)
    (openLegs : ∀ i : Fin 8,
      let l := portfolioLayout.readSlotBytes f.data i.val
      l.active = 0 ∨ l.side = SIDE_FLAT ∨ ∃ r : Fin trailKeys.length,
      let M := Market.readBytes (mktAcct r.val).data
      l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.market = trailKeys[r.val] ∧ l.lastRefreshSlot = c.slot ∧
      l.bankruptMark = 0 ∧ l.cachedMm.toNat ≤ l.lockedMm.toNat ∧ l.cachedMm.toNat = newMarginNat l M M.mmBps ∧
      l.cachedIm.toNat = newMarginNat l M M.imBps ∧ l.entryK = (if l.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ c.slot ∨ l.postOracle = 1) ∧ 0 < l.rawBasis.toNat ∧
      LiveMarginFits l M ∧
      (if c.slot ≥ M.lastOracleSlot then c.slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE)
    (capGe : amount.toNat ≤ (PortfolioHeader.readBytes f.data).capital.toNat)
    (noOv : ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (PortfolioHeader.readBytes f.data).totalIm.toNat ≤
      ((PortfolioHeader.readBytes f.data).capital.toNat - amount.toNat) +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (Dex.readBytes d.data).totalCapital.toNat)
    (vaultBalGe : amount.toNat ≤ (Dex.readBytes d.data).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165)
    (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (Dex.readBytes d.data).decimals)
    (vaultSt : byteArrayRead vlt.data 108 = 1) (destSt : byteArrayRead dst.data 108 = 1)
    (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey)
    (vaultNN : byteArrayReadU32 vlt.data 109 = 0) (destNN : byteArrayReadU32 dst.data 109 = 0)
    (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat)
    (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (Dex.readBytes d.data).vaultBump)
      (pubkeyToBytes pid) = pubkeyToBytes vaultKey)
    (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) :
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey
      vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO (serializeTx c (withdrawMultiMetas dexKey pflKey
      ownerKey destKey mintKey vaultKey tokKey trailKeys) [ownerKey] ix pid) = .ok () t ∧
    (∀ (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
      (matcherIxGuard : ByteArray → Prop), allowedSigners ownerKey ∧ ¬ isOffCurve ownerKey →
      ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard c (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
        trailKeys) [ownerKey] t) [ownerKey]) ∧
    (∀ key, key ≠ dexKey → key ≠ pflKey → key ≠ destKey → key ≠ vaultKey →
      (commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys)
        [ownerKey] t).accts key = c.accts key) ∧
    (let post := commitTx c (withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey
      trailKeys) [ownerKey] t
    ∃ d' f' vlt' dst', post.accts dexKey = some d' ∧ post.accts pflKey = some f' ∧
      post.accts vaultKey = some vlt' ∧ post.accts destKey = some dst' ∧ d'.owner = pid ∧
      f'.owner = pid ∧ vlt'.owner = vlt.owner ∧ dst'.owner = dst.owner ∧ d'.data.size = d.data.size ∧
      f'.data.size = f.data.size ∧ vlt'.data.size = vlt.data.size ∧ dst'.data.size = dst.data.size ∧
      (Dex.readBytes d'.data).totalCapital = (Dex.readBytes d.data).totalCapital - amount ∧
      (Dex.readBytes d'.data).vaultBalance = (Dex.readBytes d.data).vaultBalance - amount ∧
      (PortfolioHeader.readBytes f'.data).capital = (PortfolioHeader.readBytes f.data).capital - amount ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount ∧
      (∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes f'.data j.toNat =
        portfolioLayout.readSlotBytes f.data j.toNat)) := by
  let metas := withdrawMultiMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey trailKeys
  have hKeysNodup : (metas.map TxAccMeta.key).Nodup := by
    have hEq : metas.map TxAccMeta.key =
        [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey] ++ trailKeys := by
      simp [metas, withdrawMultiMetas, withdrawMetas, List.map_map, Function.comp_def]
    rw [hEq]
    exact distinct
  have hLenM : metas.length = 7 + trailKeys.length := by
    simp only [metas, withdrawMultiMetas, withdrawMetas, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
  have hl {k : Nat} (hk : k < 7 + trailKeys.length) : k < metas.length := hLenM.symm ▸ hk
  let b : TxSlotBundle c metas [ownerKey] ix pid (7 + trailKeys.length) :=
    ⟨bounds, Nat.le_of_eq hLenM.symm, fun _ => true, fun i _ =>
      ChainLiveness.txAccSpecs_all_nonDup_of_nodup c metas [ownerKey] hKeysNodup i.val (hl i.isLt)⟩
  have nd (i : Fin (7 + trailKeys.length)) : b.nonDup i = true := rfl
  have fF (i : Fin (7 + trailKeys.length)) := slotFacts b i.isLt rfl
  have hKeyM (r : Nat) (hr : r < trailKeys.length) : b.key ⟨7 + r, by omega⟩ = trailKeys[r]'hr := by
    have h2 : metas[7 + r]'(hl (by omega)) = (⟨trailKeys[r]'hr, false⟩ : TxAccMeta) := by
      simp only [metas, withdrawMultiMetas, List.getElem_append_right (show (withdrawMetas dexKey pflKey ownerKey
        destKey mintKey vaultKey tokKey).length ≤ 7 + r from by simp [withdrawMetas])]
      simp [withdrawMetas, List.getElem_map]
    exact congrArg TxAccMeta.key h2
  have hAcctM (r : Nat) (hr : r < trailKeys.length) : b.acct ⟨7 + r, by omega⟩ = mktAcct r :=
    slot_acct b (by simpa [hKeyM r hr] using hmkt r hr)
  obtain ⟨hAcct0, hAcct1, hAcct3, hAcct4, hAcct5⟩ : b.acct ⟨0, by omega⟩ = d ∧
      b.acct ⟨1, by omega⟩ = f ∧ b.acct ⟨3, by omega⟩ = dst ∧ b.acct ⟨4, by omega⟩ = mnt ∧
      b.acct ⟨5, by omega⟩ = vlt :=
    ⟨slot_acct b hd, slot_acct b hf, slot_acct b hdst, slot_acct b hmnt, slot_acct b hvlt⟩
  simp only [← hAcct0] at owner size magic dexMint dexVault totCapGe vaultBalGe mintDec pda
  simp only [← hAcct1] at owner size magic linked capGe noOv imOk openLegs
  simp only [← hAcct3] at splOwn splSz destSt destMint destNN splNoOv
  simp only [← hAcct4] at splOwn splSz mintInit mintDec
  simp only [← hAcct5] at splOwn splSz vaultSt vaultMint vaultNN vaultAuth splBal vaultDelegate
  have wr (i : Fin (7 + trailKeys.length))
      (hi : (metas[i.val]'(hl i.isLt)).isWritable = true := by rfl) :
      metaIsWritable metas (b.key i) = true :=
    metaIsWritable_of_getElem metas (hl i.isLt) hi
  have g0 : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size := Nat.le_of_eq size.1.symm
  have g1 : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨1, by omega⟩).data.size := Nat.le_of_eq size.2.symm
  have g3 : 165 ≤ (b.acct ⟨3, by omega⟩).data.size := Nat.le_of_eq splSz.2.2.symm
  have g4 : 82 ≤ (b.acct ⟨4, by omega⟩).data.size := Nat.le_of_eq splSz.2.1.symm
  have g5 : 165 ≤ (b.acct ⟨5, by omega⟩).data.size := Nat.le_of_eq splSz.1.symm
  have preD := Dex.readBytes_eq_read_pre b (nd ⟨0, by omega⟩) g0
  obtain ⟨preH, preL, -⟩ := portfolioLayout.readBytes_pre b (nd ⟨1, by omega⟩) g1
  change PortfolioHeader.readBytes (b.acct ⟨1, by omega⟩).data = PortfolioHeader.read b.sPre (b.dataPtr 1) at preH
  have k0 : accKey b.sPre (b.slotPtr 0) = dexKey := (fF ⟨0, by omega⟩).key
  have k5 : accKey b.sPre (b.slotPtr 5) = vaultKey := (fF ⟨5, by omega⟩).key
  simp only [preD, preH] at magic linked dexMint dexVault capGe noOv imOk totCapGe vaultBalGe
  simp only [preD, dex_decimals_eq, dex_bump_eq] at mintDec pda
  rw [← k0, ← k5] at pda
  have hb := bounds.2.2
  have hIx : (ixSlice b).len.toNat = ix.size := Nat.mod_eq_of_lt (by omega)
  have keys : destKey ≠ vaultKey ∧ mintKey ≠ destKey ∧ mintKey ≠ vaultKey := by
    have h := distinct
    simp only [List.nodup_cons] at h
    exact ⟨fun e => h.2.2.2.1 (e.symm ▸ (by simp : vaultKey ∈ mintKey :: vaultKey :: tokKey :: trailKeys)),
      fun e => h.2.2.2.1 (e ▸ (by simp : mintKey ∈ mintKey :: vaultKey :: tokKey :: trailKeys)),
      fun e => h.2.2.2.2.1 (e ▸ (by simp : vaultKey ∈ vaultKey :: tokKey :: trailKeys))⟩
  have trailNd : trailKeys.Nodup := by
    have h := distinct
    simp only [List.nodup_cons] at h
    exact h.2.2.2.2.2.2.2
  let b7 : TxSlotBundle c metas [ownerKey] ix pid 7 :=
    ⟨bounds, by omega, fun _ => true, fun i _ => b.hNonDup ⟨i.val, by omega⟩ rfl⟩
  have hparse : parseStrict7Trail ACC_MEM_LO PErr.aliasedAccounts b.sPre = .ok (b.slotPtr 0, b.slotPtr 1,
      b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6, b.slotPtr 7,
      UInt64.ofNat trailKeys.length, ixSlice b, b.progIdPtr) b.sPre := by
    have hp := parse7_exists b7 (fun _ => rfl)
    have hLenSub : UInt64.ofNat (metas.length - 7) = UInt64.ofNat trailKeys.length := by
      rw [hLenM]
      simp
    rwa [hLenSub] at hp
  have hTrailPos : (0 : UInt64) < UInt64.ofNat trailKeys.length := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hk1
  have fitOf {k n m : Nat} (h2 : n ≤ m) (h1 : k ≤ n := by decide) : k ≤ m := Nat.le_trans h1 h2
  have dis (i j : Nat) (hi : i < 7 + trailKeys.length) (hj : j < 7 + trailKeys.length) (hne : i ≠ j)
      {u v : UInt64} (hu : u.toNat ≤ (b.acct ⟨i, hi⟩).data.size) (hv : v.toNat ≤ (b.acct ⟨j, hj⟩).data.size) :=
    slot_disj88 b (fun e => hne (congrArg Fin.val e)) (nd _) (nd _) hu hv
  have hCA (i : Fin (7 + trailKeys.length)) := op7_callerAccount b (nd i)
  have hCW (i : Fin (7 + trailKeys.length)) (h : metaIsWritable metas (b.key i) = true) :=
    op7_callerWritable b (nd i) h
  have fitS (i : Nat) (hi : i < 7 + trailKeys.length) :
      (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have h := (fF ⟨i, hi⟩).fits
    dsimp only at h
    exact h
  have fitS0 (i : Nat) (hi : i < 7 + trailKeys.length) : (b.slotPtr i).toNat + 88 < 2 ^ 64 := by
    have := fitS i hi
    omega
  have dp (i : Nat) (hi : i < 7 + trailKeys.length) : (b.dataPtr i).toNat = (b.slotPtr i).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr i) (fitS0 i hi)
  have hSp : b.sPre.stackSp = 0x300000000 := rfl
  have hSz136 : DexOff.size.toNat = 136 := rfl
  have hSz136' : Dex.size.toNat = 136 := rfl
  have hSz976 : PflOff.size.toNat = 976 := rfl
  have hSz976' : portfolioLayout.totalSize.toNat = 976 := rfl
  obtain ⟨t, run, capOut, totalOut, vaultOut, srcOut, dstOut, hPostW⟩ := op7_core_withdraw_open_multiLeg
    hparse rfl rfl (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hCA ⟨5, by omega⟩
      · exact hCA ⟨4, by omega⟩
      · exact hCA ⟨3, by omega⟩)
    (dis 5 3 (by omega) (by omega) (by decide) (u := 165) (v := 165) g5 g3)
    (dis 5 4 (by omega) (by omega) (by decide) (u := 165) (v := 82) g5 g4)
    (dis 3 4 (by omega) (by omega) (by decide) (u := 165) (v := 82) g3 g4)
    (hCW ⟨5, by omega⟩ (wr ⟨5, by omega⟩)) (hCW ⟨3, by omega⟩ (wr ⟨3, by omega⟩)) rfl
    (hSp ▸ by decide) (hSp ▸ by decide) (show (0 : UInt64) ≤ MAX_TX_DATA_ALLOC by decide)
    (show (pubkeyToBytes pid).length = 32 by simp [pubkeyToBytes, u64ToLeBytes])
    (fF ⟨0, by omega⟩).above (by
      have := fitS 0 (by omega)
      omega)
    (fF ⟨1, by omega⟩).above (by
      have := fitS 1 (by omega)
      omega)
    (fF ⟨6, by omega⟩).above (fitS0 6 (by omega))
    (fF ⟨5, by omega⟩).above (by
      have := fitS 5 (by omega)
      omega)
    (fF ⟨4, by omega⟩).above (by
      have := fitS 4 (by omega)
      omega)
    (fF ⟨3, by omega⟩).above (by
      have := fitS 3 (by omega)
      omega)
    (dis 0 1 (by omega) (by omega) (by decide) g0 g1)
    (dis 0 5 (by omega) (by omega) (by decide) g0 g5)
    (dis 0 4 (by omega) (by omega) (by decide) g0 g4)
    (dis 0 3 (by omega) (by omega) (by decide) g0 g3)
    (dis 0 6 (by omega) (by omega) (by decide) (v := 0) g0 (Nat.zero_le _))
    (dis 1 5 (by omega) (by omega) (by decide) g1 g5)
    (dis 1 4 (by omega) (by omega) (by decide) g1 g4)
    (dis 1 3 (by omega) (by omega) (by decide) g1 g3)
    (dis 1 6 (by omega) (by omega) (by decide) (v := 0) g1 (Nat.zero_le _))
    (data_field_disj b (i := ⟨5, by omega⟩) (j := ⟨3, by omega⟩)
      (fun e => (by decide : (5 : Nat) ≠ 3) (congrArg Fin.val e)) (nd _) (nd _) (fitOf g5) (fitOf g3))
    (UInt64.le_iff_toNat_le.mpr (hIx ▸ ixLen)) ((readIxWord b 1 ixLen).trans ixAmt)
    (UInt64.lt_iff_toNat_lt.mpr amtPos) ((fF ⟨2, by omega⟩).signer_ne (List.mem_singleton_self _))
    ((fF ⟨0, by omega⟩).writable_ne (wr ⟨0, by omega⟩))
    ((fF ⟨1, by omega⟩).writable_ne (wr ⟨1, by omega⟩))
    ((fF ⟨5, by omega⟩).writable_ne (wr ⟨5, by omega⟩))
    ((fF ⟨3, by omega⟩).writable_ne (wr ⟨3, by omega⟩))
    ((fF ⟨0, by omega⟩).owned owner.1) ((fF ⟨0, by omega⟩).dataLen.trans (congrArg _ size.1)) magic.1
    ((fF ⟨1, by omega⟩).owned owner.2) ((fF ⟨1, by omega⟩).dataLen.trans (congrArg _ size.2)) magic.2
    (k0.trans linked.1.symm) ((fF ⟨2, by omega⟩).key.trans linked.2.symm)
    (fF ⟨6, by omega⟩).marker (fF ⟨4, by omega⟩).marker (fF ⟨5, by omega⟩).marker
    ((fF ⟨6, by omega⟩).key.trans tokId) ((fF ⟨4, by omega⟩).key.trans dexMint.symm)
    (k5.trans dexVault.symm) (fun e => keys.1 ((fF ⟨3, by omega⟩).key.symm.trans (e.trans k5)))
    (fun e => keys.2.1 ((fF ⟨4, by omega⟩).key.symm.trans (e.trans (fF ⟨3, by omega⟩).key)))
    (fun e => keys.2.2 ((fF ⟨4, by omega⟩).key.symm.trans (e.trans k5)))
    (hSp ▸ by decide) hTrailPos
    (fun fc sInit hfc hAgInit r0 _ r16 r24 r32 hsp _ => by
      have hfcNe : fc ≠ 0 := fun e => by
        rw [e, hSp] at hfc
        simp at hfc
      have roomInit : StackRoom sInit 832 := by
        unfold StackRoom
        rw [hsp, hfc, hSp]
        exact ⟨by decide, by decide⟩
      have ctxHi : fc.toNat + 40 < 2 ^ 64 := by
        rw [hfc, hSp]
        decide
      have spanInit (j : UInt64) (hj : j.toNat < 8) : SpanValid (Core.Kernels.legPtrAt (b.dataPtr 1) j) Leg.size := by
        have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
        rw [size.2] at v
        exact portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid v) hj
      exact freshLoop_multi hTrailPos r0 r16 r24 r32 hfcNe hsp.symm ctxHi roomInit spanInit (fun sF0 high =>
        serialized_liveTrailFacts b mktAcct hLenM nd size.2 hAcctM hKeyM trailNd mktOwn mktSz mktMagic
          openLegs sF0 (fun x hx => (high x hx).trans (hAgInit x hx))))
    capGe noOv imOk totCapGe vaultBalGe
    ((fF ⟨5, by omega⟩).owner.trans splOwn.1) ((fF ⟨4, by omega⟩).owner.trans splOwn.2.1)
    ((fF ⟨3, by omega⟩).owner.trans splOwn.2.2)
    ((fF ⟨5, by omega⟩).dataLen.trans (congrArg _ splSz.1))
    ((fF ⟨4, by omega⟩).dataLen.trans (congrArg _ splSz.2.1))
    ((fF ⟨3, by omega⟩).dataLen.trans (congrArg _ splSz.2.2))
    (((fF ⟨4, by omega⟩).readU8 45 (fitOf g4)).trans mintInit)
    (((fF ⟨4, by omega⟩).readU8 44 (fitOf g4)).trans mintDec)
    (((fF ⟨5, by omega⟩).readU8 108 (fitOf g5)).trans vaultSt)
    (((fF ⟨3, by omega⟩).readU8 108 (fitOf g3)).trans destSt)
    (by
      have h := ((fF ⟨5, by omega⟩).readPubkey 0 (fitOf g5)).trans
        (vaultMint.trans (fF ⟨4, by omega⟩).key.symm)
      simpa only [u64_add_0] using h)
    (by
      have h := ((fF ⟨3, by omega⟩).readPubkey 0 (fitOf g3)).trans
        (destMint.trans (fF ⟨4, by omega⟩).key.symm)
      simpa only [u64_add_0] using h)
    (((fF ⟨5, by omega⟩).readU32 109 (fitOf g5)).trans vaultNN)
    (((fF ⟨3, by omega⟩).readU32 109 (fitOf g3)).trans destNN)
    (fun tag eq => vaultDelegate (((fF ⟨5, by omega⟩).readU32 72 (fitOf g5)).symm.trans tag)
      (((fF ⟨5, by omega⟩).readPubkey 76 (fitOf g5)).symm.trans (eq.trans k5)))
    (((fF ⟨5, by omega⟩).readPubkey 32 (fitOf g5)).trans (vaultAuth.trans k5.symm))
    ((fF ⟨5, by omega⟩).splAmount (fitOf g5) ▸ splBal)
    ((fF ⟨3, by omega⟩).splAmount (fitOf g3) ▸ splNoOv) pda (k5 ▸ offCurve)
  have disp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    refine (route_serialized bounds (by omega)).trans ?_
    rw [ixOp]
    exact run
  have hSub : ∀ r ∈ [(b.dataPtr 1 + PflOff.capital, 8), (b.dataPtr 0 + DexOff.totalCapital, 8),
      (b.dataPtr 0 + DexOff.vaultBalance, 8), (b.dataPtr 5 + 64, 8), (b.dataPtr 3 + 64, 8)],
      ∃ i ∈ [0, 1, 3, 5], ∃ (hi : i < metas.length),
        (slotDataPtr c metas [ownerKey] i).toNat ≤ r.1.toNat ∧
        r.1.toNat + r.2 ≤ (slotDataPtr c metas [ownerKey] i).toNat +
          (c.acctOrEmpty (metas[i]'hi).key).data.size := by
    have dP0 := dp 0 (by omega)
    have dP1 := dp 1 (by omega)
    have dP3 := dp 3 (by omega)
    have dP5 := dp 5 (by omega)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, by simp, by omega, ?_⟩
      have : PflOff.capital.toNat = 88 := rfl
      have hnw := u64_add_toNat_noWrap (a := b.dataPtr 1) (b := PflOff.capital)
        (by
          have := fitS 1 (by omega)
          omega)
      dsimp only
      change (b.dataPtr 1).toNat ≤ _ ∧ _ ≤ (b.dataPtr 1).toNat + (b.acct ⟨1, by omega⟩).data.size
      omega
    · refine ⟨0, by simp, by omega, ?_⟩
      have : DexOff.totalCapital.toNat = 96 := rfl
      have hnw := u64_add_toNat_noWrap (a := b.dataPtr 0) (b := DexOff.totalCapital)
        (by
          have := fitS 0 (by omega)
          omega)
      dsimp only
      change (b.dataPtr 0).toNat ≤ _ ∧ _ ≤ (b.dataPtr 0).toNat + (b.acct ⟨0, by omega⟩).data.size
      omega
    · refine ⟨0, by simp, by omega, ?_⟩
      have : DexOff.vaultBalance.toNat = 88 := rfl
      have hnw := u64_add_toNat_noWrap (a := b.dataPtr 0) (b := DexOff.vaultBalance)
        (by
          have := fitS 0 (by omega)
          omega)
      dsimp only
      change (b.dataPtr 0).toNat ≤ _ ∧ _ ≤ (b.dataPtr 0).toNat + (b.acct ⟨0, by omega⟩).data.size
      omega
    · refine ⟨5, by simp, by omega, ?_⟩
      have : (64 : UInt64).toNat = 64 := rfl
      have hnw := u64_add_toNat_noWrap (a := b.dataPtr 5) (b := 64) (by
        have := fitS 5 (by omega)
        omega)
      dsimp only
      change (b.dataPtr 5).toNat ≤ _ ∧ _ ≤ (b.dataPtr 5).toNat + (b.acct ⟨5, by omega⟩).data.size
      omega
    · refine ⟨3, by simp, by omega, ?_⟩
      have : (64 : UInt64).toNat = 64 := rfl
      have hnw := u64_add_toNat_noWrap (a := b.dataPtr 3) (b := 64) (by
        have := fitS 3 (by omega)
        omega)
      dsimp only
      change (b.dataPtr 3).toNat ≤ _ ∧ _ ≤ (b.dataPtr 3).toNat + (b.acct ⟨3, by omega⟩).data.size
      omega
  have hDirtyV : DirtySlotsValid c metas [ownerKey] [0, 1, 3, 5] := fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨hl (by omega), b.hNonDup ⟨0, by omega⟩ rfl, wr ⟨0, by omega⟩⟩
    · exact ⟨hl (by omega), b.hNonDup ⟨1, by omega⟩ rfl, wr ⟨1, by omega⟩⟩
    · exact ⟨hl (by omega), b.hNonDup ⟨3, by omega⟩ rfl, wr ⟨3, by omega⟩⟩
    · exact ⟨hl (by omega), b.hNonDup ⟨5, by omega⟩ rfl, wr ⟨5, by omega⟩⟩
  have hCleanKeys : ∀ k, k ≠ dexKey → k ≠ pflKey → k ≠ destKey → k ≠ vaultKey →
      k ∉ dirtyKeysOfMetas metas [0, 1, 3, 5] := by
    intro k h0 h1 h3 h5 hk
    simp only [dirtyKeysOfMetas, metas, withdrawMultiMetas, withdrawMetas, List.filterMap,
      List.cons_append, List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.map_some, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact h0 rfl
    · exact h1 rfl
    · exact h3 rfl
    · exact h5 rfl
  have hAbsent : DirtyCoversAbsent c metas [0, 1, 3, 5] := fun k hk _ => by
    unfold metaIsWritable
    rw [List.any_eq_false]
    intro m hm
    show ¬(m.key == k && m.isWritable)
    intro hb
    have hEq : m.key = k := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hb).1
    have hWr : m.isWritable = true := ((Bool.and_eq_true _ _).mp hb).2
    simp only [metas, withdrawMultiMetas, List.mem_append, List.mem_map] at hm
    rcases hm with hm | ⟨_, _, rfl⟩
    · simp only [withdrawMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact Bool.noConfusion hWr
        | exact hk (hEq ▸ by simp [dirtyKeysOfMetas, metas, withdrawMultiMetas, withdrawMetas])
    · exact Bool.noConfusion hWr
  have fr := commitTx_multiSlot_frame_ranges bounds rfl hPostW hSub hDirtyV hAbsent
  have rb0 := fr.modified 0 (by simp) (hl (by omega))
  have rb1 := fr.modified 1 (by simp) (hl (by omega))
  have rb3 := fr.modified 3 (by simp) (hl (by omega))
  have rb5 := fr.modified 5 (by simp) (hl (by omega))
  have mk0 : (metas[0]'(hl (by omega))).key = dexKey := rfl
  have mk1 : (metas[1]'(hl (by omega))).key = pflKey := rfl
  have mk3 : (metas[3]'(hl (by omega))).key = destKey := rfl
  have mk5 : (metas[5]'(hl (by omega))).key = vaultKey := rfl
  have dDisj : ∀ j : Nat, j < 8 →
      SpanDisjointRanges (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) Leg.size.toNat
        [(b.dataPtr 1 + PflOff.capital, 8), (b.dataPtr 0 + DexOff.totalCapital, 8),
         (b.dataPtr 0 + DexOff.vaultBalance, 8), (b.dataPtr 5 + 64, 8), (b.dataPtr 3 + 64, 8)] := by
    intro j hj r hr
    have f0 := fitS 0 (by omega)
    have f1 := fitS 1 (by omega)
    have f3 := fitS 3 (by omega)
    have f5 := fitS 5 (by omega)
    have dp0 := dp 0 (by omega)
    have dp1 := dp 1 (by omega)
    have dp3 := dp 3 (by omega)
    have dp5 := dp 5 (by omega)
    have h104 : Leg.size.toNat = 104 := rfl
    have hCapO : PflOff.capital.toNat = 88 := rfl
    have hTcO : DexOff.totalCapital.toNat = 96 := rfl
    have hVbO : DexOff.vaultBalance.toNat = 88 := rfl
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h88p : (88 + portfolioLayout.totalSize).toNat = 1064 := rfl
    have h88d : (88 + Dex.size).toNat = 224 := rfl
    have h88s : (88 + (165 : UInt64)).toNat = 253 := rfl
    have d10 := slot_disj88 b (fun e => (by decide : (1 : Nat) ≠ 0) (congrArg Fin.val e)) (nd _) (nd _)
      (szi := portfolioLayout.totalSize) (szj := Dex.size) g1 g0
    have d15 := slot_disj88 b (fun e => (by decide : (1 : Nat) ≠ 5) (congrArg Fin.val e)) (nd _) (nd _)
      (szi := portfolioLayout.totalSize) (szj := 165) g1 g5
    have d13 := slot_disj88 b (fun e => (by decide : (1 : Nat) ≠ 3) (congrArg Fin.val e)) (nd _) (nd _)
      (szi := portfolioLayout.totalSize) (szj := 165) g1 g3
    unfold spansDisjoint at d10 d15 d13
    dsimp only at d10 d15 d13
    rw [h88p, h88d] at d10
    rw [h88p, h88s] at d15 d13
    have hLegEq : (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat =
        (b.slotPtr 1).toNat + 88 + 144 + j * 104 := by
      have hjN : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have h144 : PortfolioHeader.size.toNat = 144 := rfl
      have hMul : ((UInt64.ofNat j) * Leg.size).toNat = j * 104 := by
        rw [UInt64.toNat_mul, hjN, h104, Nat.mod_eq_of_lt (by omega)]
      unfold Core.Kernels.legPtrAt slotAddr
      have h144NW : (b.dataPtr 1 + PortfolioHeader.size).toNat = (b.dataPtr 1).toNat + 144 :=
        u64_add_toNat_noWrap (by omega)
      have hLegNW :
          (b.dataPtr 1 + PortfolioHeader.size).toNat + ((UInt64.ofNat j) * Leg.size).toNat <
            2 ^ 64 := by
        rw [h144NW, dp1, hMul]
        omega
      rw [u64_add_toNat_noWrap hLegNW, h144NW, dp1, hMul]
    have hCapN : (b.dataPtr 1 + PflOff.capital).toNat = (b.slotPtr 1).toNat + 176 := by
      rw [u64_add_toNat_noWrap (by omega), dp1, hCapO]
    have hTcN : (b.dataPtr 0 + DexOff.totalCapital).toNat = (b.slotPtr 0).toNat + 184 := by
      rw [u64_add_toNat_noWrap (by omega), dp0, hTcO]
    have hVbN : (b.dataPtr 0 + DexOff.vaultBalance).toNat = (b.slotPtr 0).toNat + 176 := by
      rw [u64_add_toNat_noWrap (by omega), dp0, hVbO]
    have h5N : (b.dataPtr 5 + 64).toNat = (b.slotPtr 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), dp5, h64]
    have h3N : (b.dataPtr 3 + 64).toNat = (b.slotPtr 3).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by omega), dp3, h64]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals dsimp only
    all_goals omega
  have hFrame : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 3, 5]) := fun x hx => by
    apply hPostW x (Nat.le_of_not_gt fun hLt => hx (Or.inl hLt))
    rintro ⟨r, hr, hIn⟩
    obtain ⟨i, hiM, hiLt, hLo, hHi⟩ := hSub r hr
    have hiLt7 : i < 7 + trailKeys.length := hLenM ▸ hiLt
    have hSzEq : (c.acctOrEmpty (metas[i]'hiLt).key).data.size =
        (b.acct ⟨i, hiLt7⟩).data.size := rfl
    refine hx (Or.inr ⟨⟨i, hiLt7⟩, hiM, nd _, ?_⟩)
    unfold inSpanNat at hIn ⊢
    dsimp only
    change (b.dataPtr i).toNat ≤ r.1.toNat at hLo
    change r.1.toNat + r.2 ≤ (b.dataPtr i).toNat + (c.acctOrEmpty (metas[i]'hiLt).key).data.size at hHi
    rw [hSzEq] at hHi
    omega
  obtain ⟨fP, hfP, -, -, -, _, readL, -⟩ := portfolioLayout.readBytes_commitTx b rfl hFrame
    (nd ⟨1, by omega⟩) (hf : c.accts (b.key ⟨1, by omega⟩) = some f) (hAcct1 ▸ g1) (wr ⟨1, by omega⟩)
  refine ⟨t, disp, run, fun _ _ _ _ _ h => AgaveConstructiveStep.target_of_ok b
      (fun _ hk => (List.mem_singleton.mp hk) ▸ h) disp,
    fun k h0 h1 h3 h5 => fr.untouched k (hCleanKeys k h0 h1 h3 h5),
    _, _, _, _, mk0 ▸ rb0.lookup, mk1 ▸ rb1.lookup, mk5 ▸ rb5.lookup, mk3 ▸ rb3.lookup,
    (mk0 ▸ rb0.owner_eq).trans (by
      change (b.acct ⟨0, by omega⟩).owner = pid
      exact owner.1),
    (mk1 ▸ rb1.owner_eq).trans (by
      change (b.acct ⟨1, by omega⟩).owner = pid
      exact owner.2),
    (mk5 ▸ rb5.owner_eq).trans (by
      change (b.acct ⟨5, by omega⟩).owner = _
      exact congrArg ChainAcct.owner hAcct5),
    (mk3 ▸ rb3.owner_eq).trans (by
      change (b.acct ⟨3, by omega⟩).owner = _
      exact congrArg ChainAcct.owner hAcct3),
    (mk0 ▸ rb0.data_size_eq).trans (by
      change (b.acct ⟨0, by omega⟩).data.size = _
      exact congrArg (·.data.size) hAcct0),
    (mk1 ▸ rb1.data_size_eq).trans (by
      change (b.acct ⟨1, by omega⟩).data.size = _
      exact congrArg (·.data.size) hAcct1),
    (mk5 ▸ rb5.data_size_eq).trans (by
      change (b.acct ⟨5, by omega⟩).data.size = _
      exact congrArg (·.data.size) hAcct5),
    (mk3 ▸ rb3.data_size_eq).trans (by
      change (b.acct ⟨3, by omega⟩).data.size = _
      exact congrArg (·.data.size) hAcct3),
    ?_, ?_, ?_, ?_, ?_, fun j hj => by
      have hfEq : (commitTx c metas [ownerKey] t).acctOrEmpty pflKey = fP :=
        Option.some.inj ((mk1 ▸ rb1.lookup).symm.trans hfP)
      have hvLeg : SpanValid (Core.Kernels.legPtrAt (b.dataPtr 1) (UInt64.ofNat j.toNat)) Leg.size := by
        have v := (b.slot_spanValid (nd ⟨1, by omega⟩)).1
        dsimp only at v
        rw [size.2] at v
        exact portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid v)
          (by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            exact hj)
      rw [hfEq, readL j.toNat hj]
      exact (hPostW.readStruct_eq (svm_codec Leg) hvLeg (dDisj j.toNat hj)).trans
        (hAcct1 ▸ (preL j.toNat hj).symm)⟩
  · have hrb := mk0 ▸ rb0.readU64 96 (fitOf g0)
    change byteArrayReadU64 _ 96 = t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) at hrb
    have hPre := serializeTx_slot_readU64 c metas [ownerKey] ix pid bounds (j := 0) (hl (by omega))
      (b.hNonDup ⟨0, by omega⟩ rfl) 96 (fitOf g0)
    change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.totalCapital) =
      byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 96 at hPre
    change byteArrayReadU64 _ 96 = byteArrayReadU64 _ 96 - amount
    rw [hrb, totalOut, hPre, hAcct0]
  · have hrb := mk0 ▸ rb0.readU64 88 (fitOf g0)
    change byteArrayReadU64 _ 88 = t.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) at hrb
    have hPre := serializeTx_slot_readU64 c metas [ownerKey] ix pid bounds (j := 0) (hl (by omega))
      (b.hNonDup ⟨0, by omega⟩ rfl) 88 (fitOf g0)
    change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + DexOff.vaultBalance) =
      byteArrayReadU64 (b.acct ⟨0, by omega⟩).data 88 at hPre
    change byteArrayReadU64 _ 88 = byteArrayReadU64 _ 88 - amount
    rw [hrb, vaultOut, hPre, hAcct0]
  · have hrb := mk1 ▸ rb1.readU64 88 (fitOf g1)
    change byteArrayReadU64 _ 88 = t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) at hrb
    have hPre := serializeTx_slot_readU64 c metas [ownerKey] ix pid bounds (j := 1) (hl (by omega))
      (b.hNonDup ⟨1, by omega⟩ rfl) 88 (fitOf g1)
    change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + PflOff.capital) =
      byteArrayReadU64 (b.acct ⟨1, by omega⟩).data 88 at hPre
    change byteArrayReadU64 _ 88 = byteArrayReadU64 _ 88 - amount
    rw [hrb, capOut, hPre, hAcct1]
  · have hrb := mk5 ▸ rb5.readU64 64 (fitOf g5)
    change ((commitTx c metas [ownerKey] t).acctOrEmpty vaultKey).splAmount = splBalance t (b.slotPtr 5) at hrb
    have hPre := serializeTx_slot_splAmount c metas [ownerKey] ix pid bounds (j := 5) (hl (by omega))
      (b.hNonDup ⟨5, by omega⟩ rfl) hvlt (fitOf (hAcct5 ▸ g5))
    change splBalance b.sPre (b.slotPtr 5) = vlt.splAmount at hPre
    rw [hrb, srcOut, hPre]
  · have hrb := mk3 ▸ rb3.readU64 64 (fitOf g3)
    change ((commitTx c metas [ownerKey] t).acctOrEmpty destKey).splAmount = splBalance t (b.slotPtr 3) at hrb
    have hPre := serializeTx_slot_splAmount c metas [ownerKey] ix pid bounds (j := 3) (hl (by omega))
      (b.hNonDup ⟨3, by omega⟩ rfl) hdst (fitOf (hAcct3 ▸ g3))
    change splBalance b.sPre (b.slotPtr 3) = dst.splAmount at hPre
    rw [hrb, dstOut, hPre]

/-! A concrete long/short cross with two live markets. Token amounts are in the mint's
smallest unit. Slots 0 and 2 hold market IDs 1 and 2, slot 1 is closed, and the
trailing accounts list market 2 before market 1. The vault PDA is the SHA-256 derivation
at bump 254, checked by the kernel. -/

private def twoPid : Pubkey := ⟨10, 0, 0, 0⟩
private def twoDex : Pubkey := ⟨1, 0, 0, 0⟩
private def twoPfl : Pubkey := ⟨2, 0, 0, 0⟩
private def twoOwner : Pubkey := ⟨3, 0, 0, 0⟩
private def twoDest : Pubkey := ⟨4, 0, 0, 0⟩
private def twoMint : Pubkey := ⟨5, 0, 0, 0⟩
private def twoVault : Pubkey :=
  ⟨0x3ffd13eaa3485ed9, 0xc83130eb0316a5b3, 0xc3d9fabf0407cf2e, 0x1cda065669377044⟩
private def twoM0 : Pubkey := ⟨7, 0, 0, 0⟩
private def twoM1 : Pubkey := ⟨8, 0, 0, 0⟩
private def twoMarkets : List Pubkey := [twoM1, twoM0]

private def twoDexData : ByteArray :=
  witSparseBytes 136 (witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat twoMint ++ witPubkey Dex.vaultPdaOff.toNat twoVault ++
    [(Dex.vaultBumpOff.toNat, 254)] ++ witU64 Dex.vaultBalanceOff.toNat 200 ++
    witU64 Dex.totalCapitalOff.toNat 100)

private def twoMarketData (marketId price : UInt64) : ByteArray :=
  witSparseBytes 464 (witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witPubkey Market.dexOff.toNat twoDex ++ witU64 Market.marketIdOff.toNat marketId ++
    witU64 Market.markPriceOff.toNat price ++
    witU64 Market.lastOracleSlotOff.toNat 100 ++ witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++ witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++ witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++ witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.kLongOff.toNat K_ZERO ++ witU64 Market.kShortOff.toNat K_ZERO ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++ witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.activeLegsOff.toNat 1 ++ witU64 Market.minMmOff.toNat 1)

private def twoLegCells (base : Nat) (key : Pubkey) (marketId : UInt64) (side : UInt8) (mm im : UInt64) :
    List (Nat × UInt8) :=
  [(base + Leg.activeOff.toNat, 1), (base + Leg.sideOff.toNat, side),
    (base + Leg.postOracleOff.toNat, 1)] ++ witPubkey (base + Leg.marketOff.toNat) key ++
    witU64 (base + Leg.marketIdOff.toNat) marketId ++ witU64 (base + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (base + Leg.entryKOff.toNat) K_ZERO ++
    witU64 (base + Leg.cachedMmOff.toNat) mm ++ witU64 (base + Leg.cachedImOff.toNat) im ++
    witU64 (base + Leg.lockedMmOff.toNat) mm ++ witU64 (base + Leg.lastRefreshSlotOff.toNat) 100

private def twoPortfolioData : ByteArray :=
  witSparseBytes 976 (witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++ witPubkey PortfolioHeader.dexOff.toNat twoDex ++
    witPubkey PortfolioHeader.ownerOff.toNat twoOwner ++ witU64 PortfolioHeader.capitalOff.toNat 100 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 30 ++ witU64 PortfolioHeader.totalMmOff.toNat 30 ++
    witU64 PortfolioHeader.totalImOff.toNat 60 ++ twoLegCells 144 twoM0 1 SIDE_LONG 10 20 ++
    twoLegCells 352 twoM1 2 SIDE_SHORT 20 40)

private def twoTokenData (auth : Pubkey) (amount : UInt64) : ByteArray :=
  witSparseBytes 165 (witPubkey 0 twoMint ++ witPubkey 32 auth ++ witU64 64 amount ++ [(108, 1)])

private def twoMintData : ByteArray := witSparseBytes 82 [(45, 1)]

private def twoAccount (key : Pubkey) : ChainAcct :=
  WitnessAuto.mkAcct key
    (if key = twoDex ∨ key = twoPfl ∨ key = twoM0 ∨ key = twoM1 then twoPid else splTokenProgId) 1
    (if key = twoDex then twoDexData
     else if key = twoPfl then twoPortfolioData
     else if key = twoDest then twoTokenData twoOwner 10
     else if key = twoMint then twoMintData
     else if key = twoVault then twoTokenData twoVault 200
     else if key = twoM0 then twoMarketData 1 1000
     else if key = twoM1 then twoMarketData 2 2000
     else ByteArray.empty)

private def twoKeys : List Pubkey :=
  [twoDex, twoPfl, twoOwner, twoDest, twoMint, twoVault, splTokenProgId, twoM0, twoM1]
private def twoChain : Chain :=
  { slot := 100
    accts := fun key => if key ∈ twoKeys then some (twoAccount key) else none
    keysConsistent := by
      intro key a h
      split at h
      · cases Option.some.inj h
        rfl
      · cases h }
private def twoMetas :=
  withdrawMultiMetas twoDex twoPfl twoOwner twoDest twoMint twoVault splTokenProgId twoMarkets
private def twoIx : ByteArray := ⟨#[7, 5, 0, 0, 0, 0, 0, 0, 0]⟩
private def twoMktAcct (j : Nat) := twoAccount (if j = 0 then twoM1 else twoM0)

private theorem twoLookup (key : Pubkey) (h : key ∈ twoKeys) :
    twoChain.accts key = some (twoAccount key) := by simp [twoChain, h]

private theorem twoSetup : LocalTxSetup twoChain twoMetas [twoOwner] twoIx twoPid := by
  have dataBound (key : Pubkey) : (twoAccount key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    dsimp only [twoAccount, WitnessAuto.mkAcct]
    repeat' split
    all_goals simp [twoDexData, twoPortfolioData, twoTokenData, twoMintData,
      twoMarketData, witSparseBytes_size, MAX_PERMITTED_DATA_LENGTH]
  refine LocalTxSetup.ofLookups ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro m _ a ha
  dsimp only [twoChain] at ha
  split at ha
  · cases Option.some.inj ha
    exact dataBound m.key
  · cases ha

private theorem twoBump : (Dex.readBytes (twoAccount twoDex).data).vaultBump = 254 := by decide +kernel
private theorem twoPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT twoDex 254)
    (pubkeyToBytes twoPid) = pubkeyToBytes twoVault := by decide +kernel
private theorem twoOffCurve : ConcreteIsOffCurvePda twoVault := by
  change ed25519IsOffCurve twoVault = true
  decide +kernel

/-- Non-vacuity through the general constructive theorem and real Op 7 dispatch:
    nine accounts, two non-contiguous refreshed live legs with reversed trailing markets,
    distinct nonzero market IDs, nonzero OI and basis, non-floor MM and IM,
    and an exact five-unit SPL payment. -/
theorem op7_withdraw_two_leg_live_witness :
    twoMetas.length = 9 ∧
    (portfolioLayout.readSlotBytes (twoAccount twoPfl).data 1).active = 0 ∧
    (∀ j : Fin 2, let M := Market.readBytes (twoMktAcct j.val).data
      let L := portfolioLayout.readSlotBytes (twoAccount twoPfl).data (if j.val = 0 then 2 else 0)
      0 < M.oiLong ∧ 0 < M.oiShort ∧ 0 < M.rawBasisLong ∧ 0 < M.rawBasisShort ∧
      M.marketId = (if j.val = 0 then 2 else 1) ∧ L.marketId = M.marketId ∧
      L.market = (if j.val = 0 then twoM1 else twoM0) ∧ 0 < L.rawBasis ∧ M.status = STATUS_ACTIVE ∧
      M.lastOracleSlot = twoChain.slot ∧
      L.lastRefreshSlot = twoChain.slot ∧ M.minMm < L.cachedMm ∧ M.minMm < L.cachedIm) ∧
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
        (serializeTx twoChain twoMetas [twoOwner] twoIx twoPid) = .ok () t ∧
      (let post := commitTx twoChain twoMetas [twoOwner] t
      (PortfolioHeader.readBytes (post.acctOrEmpty twoPfl).data).capital = 95 ∧
      (post.acctOrEmpty twoVault).splAmount = 195 ∧ (post.acctOrEmpty twoDest).splAmount = 15 ∧
      ∀ j : UInt64, j.toNat < 8 → portfolioLayout.readSlotBytes (post.acctOrEmpty twoPfl).data j.toNat =
        portfolioLayout.readSlotBytes (twoAccount twoPfl).data j.toNat) := by
  have r2 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ r, r < twoMarkets.length → P r := fun r hr => by
    change r < 2 at hr
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1
  have result := op7_withdraw_open_multiLeg_live_constructive twoChain twoPid twoDex twoPfl twoOwner
    twoDest twoMint twoVault splTokenProgId twoMarkets (twoAccount twoDex) (twoAccount twoPfl)
    (twoAccount twoDest) (twoAccount twoMint) (twoAccount twoVault) twoMktAcct twoIx 5
    twoSetup.bounds (by decide +kernel) (twoLookup _ (by decide +kernel))
    (twoLookup _ (by decide +kernel)) (twoLookup _ (by decide +kernel))
    (twoLookup _ (by decide +kernel)) (twoLookup _ (by decide +kernel))
    (fun r hr => by
      change r < 2 at hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      all_goals
        simp only [twoMarkets, List.getElem_cons_zero, List.getElem_cons_succ]
        exact twoLookup _ (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (r2 (by decide +kernel) (by decide +kernel))
    (r2 (by decide +kernel) (by decide +kernel)) (r2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun i => by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine Or.inr (Or.inr ⟨⟨1, by decide⟩, ?_⟩)
        unfold LiveMarginFits
        decide +kernel
      · exact Or.inl (by decide +kernel)
      · refine Or.inr (Or.inr ⟨⟨0, by decide⟩, ?_⟩)
        unfold LiveMarginFits
        decide +kernel
      all_goals exact Or.inl (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by
      rw [twoBump]
      exact twoPda)
    twoOffCurve (by decide +kernel)
  obtain ⟨t, dispatch, handler, _, _, d, f, v, u, hd, hf, hv, hu, _, _, _, _, _, _, _, _, _, _, cap,
    vault, user, legs⟩ := result
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, t, dispatch, handler, ?_⟩
  dsimp only
  simp only [Chain.acctOrEmpty, twoMetas, hf, hv, hu]
  exact ⟨cap.trans (by decide +kernel), vault.trans (by decide +kernel),
    user.trans (by decide +kernel), legs⟩

end Percolator.Verify.TypedWithdrawOpenMultiLeg

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWithdrawOpenMultiLeg."
