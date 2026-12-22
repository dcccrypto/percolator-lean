/-
  Percolator.Verify.PromiseCoreKernelFwd
  Core kernel forward layer: SUCCESS (`.ok`) of the compiled leg kernels from typed premises, each with its typed
  post-state, write footprint (`Ctx.w`) and a `StackStep` bound on the real post-state.
  * Stepping kit: `seq` (over LeanSVM `ExecOk.bind` / `ExecOk.bind_of_eq`) with `ka` / `ks` run one action forward
    and reuse the backward `ctx_peel_step` rules on the exact run to carry the typed context `Ctx`. `kt` / `ktr` /
    `ktx` also carry the stack pointer.
  * One portfolio: `freeLegIfEmpty_fwd`, `syncLegMargins_fwd` (general, side conditions `SyncFits`),
    `settleAndRefreshLeg_fwd` (a settled leg), `debitLegRaw_fwd` (general), `findLegLoop_fwd` (first hit).
    `refHdr` / `refLeg` give the records after a sync as functions of the records before it.
  * Two portfolios (`QFrame`, `Duo`): `bilateralReduceCore_fwd`, a reduce by `0 < qty ≤ rawBasis` on each side
    (partial or full) on UNREDUCED sides (`oi = rawBasis`), with `SyncFits.reduce` carrying the fits to the
    debit-sync. `applyExecSpread_fwd` (UNCLAMPED, both directions) and `payer_gate` (the IM gate of a payer with no
    open slot).
  NOT proved here: ADL-reduced sides, unsettled legs, the clamped spread, the IM gate of a portfolio that keeps an
  open leg.
-/
import Percolator.Verify.AbstractKernelSpecs

namespace Percolator.Verify.PromiseCoreKernelFwd

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ExecAuto Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs

/-! ## 1. Forward stepping kit -/
/-- Run `m`, then continue from its exact run (stated on `m >>= pure` so the backward peel rules apply). -/
theorem seq {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState} {Q : β → SvmState → Prop}
    (run : ∃ a t, m s = .ok a t) (next : ∀ a t, (m >>= pure) s = .ok a t → ∃ b u, f a t = .ok b u ∧ Q b u) :
    ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  let ⟨a, t, h⟩ := run
  ExecOk.bind ⟨a, t, h, (bind_ok_iff ..).mpr ⟨a, t, h, rfl⟩⟩ next
set_option hygiene false in
/-- Run one action with the success proof `run`, then transport the context `c` (frame `f`) across it. -/
macro "ka " run:term : tactic => `(tactic| (
  refine seq $run fun _ _ h => ?_
  ctx_peel_step h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  clear h))
/-- A total action (typed getter or setter, raw load). -/
macro "ks" : tactic => `(tactic| ka ⟨_, _, rfl⟩)
/-- A checked in-place subtraction succeeds when the stored word covers `d`. -/
theorem subOk {p off d err sz : UInt64} {s : SvmState} (v : SpanValid p sz) (fit : off.toNat + 8 ≤ sz.toNat)
    (h : d.toNat ≤ (s.readU64 (p + off)).toNat) : ∃ a t, subU64At p off d err s = .ok a t :=
  ⟨_, _, (TxForward.fwd_subU64AtErr p off d err s h (v.field_noWrap fit).2.1).run⟩
/-- A checked in-place addition succeeds when the sum fits in `u64`. -/
theorem addOk {p off d err sz : UInt64} {s : SvmState} (v : SpanValid p sz) (fit : off.toNat + 8 ≤ sz.toNat)
    (h : (s.readU64 (p + off)).toNat + d.toNat < 2 ^ 64) : ∃ a t, addU64AtErr p off d err s = .ok a t :=
  ⟨_, _, (TxForward.fwd_addU64AtErr p off d err s h (v.field_noWrap fit).2.1).run⟩
/-- Transport a bound to a word read through a typed-record equation. -/
theorem leRead {a b c : Nat} (h : a ≤ b) (e : c = b) : a ≤ c := e ▸ h
theorem ltRead {a b c : Nat} (e : a = b) (h : b < c) : a < c := e ▸ h
/-- A stack bound measured from a state with the same stack pointer. -/
theorem stepFrom {s x u : SvmState} {k : Nat} (e : x.stackSp = s.stackSp) (h : StackStep x u k) : StackStep s u k := by
  unfold StackStep at *
  rwa [← e]

/-! ## 2. `freeLegIfEmpty` -/
/-- `freeLegIfEmpty` always succeeds: it zeroes a releasable slot, else is a no-op (`ReleaseEffect`). -/
theorem freeLegIfEmpty_fwd {d m p : Ptr} (pf : PFrame d m p) (i : UInt64) (hi : i.toNat < 8) (s : SvmState) :
    ∃ t, freeLegIfEmpty p i s = .ok () t ∧ ReleaseEffect p i s t := by
  have f := pf.leg hi
  suffices h : ∃ b t, freeLegIfEmpty p i s = .ok b t ∧ True from
    let ⟨⟨⟩, t, run, _⟩ := h
    ⟨t, run, release_effect f.vl run⟩
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  have fit : (legPtrAt p i).toNat + (0 : UInt64).toNat + (Leg.size >>> 3).toNat * 8 < 2 ^ 64 := f.vl.2
  unfold freeLegIfEmpty
  ks
  split
  · repeat ks
    split
    · rw [zeroWordsLoop_eq _ _ _ _ rfl]
      obtain ⟨_, t, cert, -⟩ := TxForward.fwd_zeroWords (legPtrAt p i) 0 (Leg.size >>> 3) _ fit
      exact ⟨_, t, cert.run, trivial⟩
    · exact ⟨_, _, rfl, trivial⟩
  · exact ⟨_, _, rfl, trivial⟩

/-! ## 3. `syncLegMargins` (general) -/
abbrev oiOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.oiLong else M.oiShort
abbrev rawOf (L : Leg) (M : Market) : UInt64 := if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort
/-- No-wrap side conditions of one sync: notional, requirements, new totals, lock ≤ total, capital + locks. -/
def SyncFits (L : Leg) (M : Market) (H : PortfolioHeader) : Prop :=
  (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  (∀ bps : UInt64, bps = M.mmBps ∨ bps = M.imBps → marginReqNat (effNat L M) M.markPrice.toNat bps.toNat +
    adlDustNat (effNat L M) (oiOf L M).toNat (rawOf L M).toNat < 2 ^ 64) ∧
  (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + newMarginNat L M M.mmBps < 2 ^ 64 ∧
  (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + newMarginNat L M M.imBps < 2 ^ 64 ∧
  L.lockedMm.toNat ≤ H.totalLockedMm.toNat ∧ H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64
/-- `effQtyCeil` always succeeds: its ceiling quotient is at most `rawB`. -/
theorem effQtyCeil_ok (rawB oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, effQtyCeil rawB oi raw s = .ok r t := by
  unfold effQtyCeil
  split
  · exact ⟨_, _, rfl⟩
  split
  · exact ⟨_, _, rfl⟩
  rename_i nz ge
  have le := UInt64ArithAuto.mulDivCeil_le_left (a := rawB.toNat)
    (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ge)))
  obtain ⟨q, t, h, -⟩ := mulDiv64Ceil_succeeds_full rawB oi raw s (by simpa using nz)
    (Nat.lt_of_le_of_lt le rawB.toNat_lt) room
  exact ⟨q, t, h⟩
theorem activeEff_ok (b : Bool) (rawB oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, activeEffQty b rawB oi raw s = .ok r t := by
  cases b
  · exact ⟨_, _, rfl⟩
  · exact effQtyCeil_ok rawB oi raw room
/-- `computeMarginWithAdlFloor` succeeds when the notional and the requirement plus ADL dust fit in `u64`. -/
theorem marginAdlFloor_ok (eff oi raw mark bps floor : UInt64) {s : SvmState} (room : StackRoom s 16)
    (h1 : (eff.toNat * mark.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (h2 : marginReqNat eff.toNat mark.toNat bps.toNat + adlDustNat eff.toNat oi.toNat raw.toNat < 2 ^ 64) :
    ∃ r t, computeMarginWithAdlFloor eff oi raw mark bps floor s = .ok r t := by
  unfold computeMarginWithAdlFloor
  by_cases he : (eff == 0) = true
  · exact ⟨0, s, congrFun (ite_eq_left he) s⟩
  rw [ite_eq_right he]
  obtain ⟨q1, s1, r1, hq1, -, hs1, -⟩ := mulDiv64Ceil_succeeds_full eff mark POS_SCALE s (by decide) h1
    (room.mono (by omega))
  have hne : eff.toNat ≠ 0 := fun e => he (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
  have hmr : marginReqNat eff.toNat mark.toNat bps.toNat = (q1.toNat * bps.toNat + 10000 - 1) / 10000 := by
    rw [marginReqNat, ite_eq_right hne, hq1]
    rfl
  have h2' : (q1.toNat * bps.toNat + 10000 - 1) / 10000 < 2 ^ 64 := hmr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2
  obtain ⟨q2, s2, r2, -⟩ := mulDiv64Ceil_succeeds_full q1 bps BPS_DEN s1 (by decide) h2'
    (StackStep.room_after (need := 8) (k := 8) room hs1)
  have hReq : computeMarginReq eff mark bps s = .ok q2 s2 := by
    rw [computeMarginReq, ite_eq_right he]
    exact (bind_ok_iff ..).mpr ⟨_, _, r1, r2⟩
  have hq2 := (computeMarginReq_spec room hReq).1
  exact ⟨_, s2, (bind_ok_iff ..).mpr ⟨_, _, hReq, (bind_ok_iff ..).mpr ⟨_, _, checkedAdd64_succeeds _ _ s2 (by
    rwa [adlDustMargin_toNat, hq2]), rfl⟩⟩⟩
private theorem sync_ok {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H) :
    ∃ b u, syncLegMargins m p i cur s = .ok b u ∧ True := by
  obtain ⟨fN, fR, fMm, fIm, fLk, fCap⟩ := fit
  have f := pf.leg hi
  obtain ⟨e1, e2⟩ := read_mkt_oi c.rm L.side
  unfold syncLegMargins
  repeat ks
  rw [e1, e2]
  obtain ⟨eff, a, runE⟩ := activeEff_ok (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) L.rawBasis (oiOf L M)
    (rawOf L M) (room.mono (by omega))
  obtain ⟨vE, stE⟩ := activeEffQty_spec (room.mono (by omega)) runE
  have hE : eff.toNat = effNat L M := by grind [effNat, UInt64.pos_iff_ne_zero]
  refine ExecOk.bind_of_eq runE ?_
  have c := c.stackOnly f stE.2.1
  repeat ks
  have roomA := StackStep.room_after (need := 16) (k := 8) (room.mono (by omega)) stE.1
  obtain ⟨n0, b, runM⟩ := marginAdlFloor_ok eff (oiOf L M) (rawOf L M) M.markPrice M.mmBps M.minMm roomA
    (hE ▸ fN) (hE ▸ fR _ (.inl rfl))
  obtain ⟨vM, stM⟩ := computeMarginWithAdlFloor_spec roomA runM
  refine ExecOk.bind_of_eq runM ?_
  have c := c.stackOnly f stM.2.1
  repeat ks
  have roomB := StackStep.room_after (need := 16) (k := 24) room (stE.1.trans stM.1)
  obtain ⟨n1, b', runI⟩ := marginAdlFloor_ok eff (oiOf L M) (rawOf L M) M.markPrice M.imBps M.minMm roomB
    (hE ▸ fN) (hE ▸ fR _ (.inr rfl))
  obtain ⟨vI, -, stI, -⟩ := computeMarginWithAdlFloor_spec roomB runI
  refine ExecOk.bind_of_eq runI ?_
  have c := c.stackOnly f stI
  repeat ks
  generalize hNM : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n0 < M.minMm)) = true
    then M.minMm else n0) = nM
  generalize hNI : (if (L.side != SIDE_FLAT && decide (L.rawBasis > 0) && decide (n1 < M.minMm)) = true
    then M.minMm else n1) = nI
  have vNM := newMargin_toNat hE vM hNM
  have vNI := newMargin_toNat hE vI hNI
  ka ⟨_, _, checkedAdd64_succeeds _ _ _ (vNM ▸ fMm)⟩
  ka ⟨_, _, checkedAdd64_succeeds _ _ _ (vNI ▸ fIm)⟩
  repeat ks
  dsimp only
  by_cases hA : L.lockedMm > nM
  · have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hA)
    rw [ite_eq_left hA]
    ks
    ka subOk f.vp (by decide) (leRead (b := H.totalLockedMm.toNat) (by omega)
      (congrArg (fun h : PortfolioHeader => h.totalLockedMm.toNat) c.rh))
    ka addOk f.vp (by decide) (ltRead (b := H.capital.toNat + (L.lockedMm - nM).toNat)
      (congrArg (fun h : PortfolioHeader => h.capital.toNat + (L.lockedMm - nM).toNat) c.rh) (by omega))
    exact ⟨_, _, rfl, trivial⟩
  rw [ite_eq_right hA]
  by_cases hB : nM > L.lockedMm
  · rw [ite_eq_left hB]
    ks
    dsimp only
    generalize hTU : (if nM - L.lockedMm < H.capital then nM - L.lockedMm else H.capital) = tu
    have htu : tu.toNat ≤ H.capital.toNat := hTU ▸ ld_le _ _
    by_cases hT : tu > 0
    · rw [ite_eq_left hT]
      ks
      ka addOk f.vp (by decide) (ltRead (b := H.totalLockedMm.toNat + tu.toNat)
        (congrArg (fun h : PortfolioHeader => h.totalLockedMm.toNat + tu.toNat) c.rh) (by omega))
      exact ⟨_, _, rfl, trivial⟩
    · rw [ite_eq_right hT]
      exact ⟨_, _, rfl, trivial⟩
  · rw [ite_eq_right hB]
    exact ⟨_, _, rfl, trivial⟩
/-- Header and leg after a margin sync to `(nM, nI)` at slot `cur` (the lock rebalance is `lockRebal`). -/
def syncHdr (H : PortfolioHeader) (L : Leg) (nM nI : UInt64) : PortfolioHeader :=
  { H with totalMm := (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM,
           totalIm := (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI,
           capital := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1,
           totalLockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2 }
def syncLeg (H : PortfolioHeader) (L : Leg) (M : Market) (cur nM nI : UInt64) : Leg :=
  { L with cachedMm := nM, cachedIm := nI, lastRefreshSlot := cur, bankruptMark := 0,
           postOracle := (if (M.lastOracleSlot == cur) = true then 1 else 0),
           lockedMm := (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1 }
/-- Post-state of a sync `s → t`: exact margins, totals and lock move, footprint `Ctx.w`, stack within 40 bytes. -/
def Synced (d m p i cur : UInt64) (s0 s t : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  ∃ nM nI : UInt64, StackStep s t 40 ∧ nM.toNat = newMarginNat L M M.mmBps ∧ nI.toNat = newMarginNat L M M.imBps ∧
    Ctx s0 t d m p (legPtrAt p i) D M (syncHdr H L nM nI) (syncLeg H L M cur nM nI) ∧
    LockFacts L.lockedMm nM H.capital H.totalLockedMm
/-- **`syncLegMargins`, forward.** Under `SyncFits` it SUCCEEDS in every lock-rebalance branch, ending `Synced`. -/
theorem syncLegMargins_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H) :
    ∃ t, syncLegMargins m p i cur s = .ok () t ∧ Synced d m p i cur s0 s t D M H L := by
  obtain ⟨⟨⟩, t, run, -⟩ := sync_ok pf hi cur c room fit
  obtain ⟨nM, nI, hM, hI, cs, lf, -⟩ := syncLegMargins_spec pf hi cur s t c.rd c.rm c.rh c.rl room run
  exact ⟨t, run, nM, nI, (syncLegMargins_frame pf hi run room).2, hM, hI, c.trans cs, lf⟩
/-- A word is determined by its value. -/
theorem ofNat_of {n : UInt64} {k : Nat} (h : n.toNat = k) : n = .ofNat k :=
  UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat h)
/-- The margin word a sync stores, and the header and leg after a sync at slot `cur`, as functions of the records
    before it (`Synced.ref`). -/
def marginOf (L : Leg) (M : Market) (bps : UInt64) : UInt64 := .ofNat (newMarginNat L M bps)
def refHdr (H : PortfolioHeader) (L : Leg) (M : Market) : PortfolioHeader :=
  syncHdr H L (marginOf L M M.mmBps) (marginOf L M M.imBps)
def refLeg (H : PortfolioHeader) (L : Leg) (M : Market) (cur : UInt64) : Leg :=
  syncLeg H L M cur (marginOf L M M.mmBps) (marginOf L M M.imBps)
theorem Synced.ref {d m p i cur : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (h : Synced d m p i cur s0 s t D M H L) :
    StackStep s t 40 ∧ Ctx s0 t d m p (legPtrAt p i) D M (refHdr H L M) (refLeg H L M cur) := by
  obtain ⟨nM, nI, st, hM, hI, c, -⟩ := h
  obtain rfl := ofNat_of hM
  obtain rfl := ofNat_of hI
  exact ⟨st, c⟩

/-! ## 4. `settleAndRefreshLeg` on a settled leg -/
/-- A typed leg write that restores the record `L` (the written field already had that value). -/
private theorem set_same {d m p lp : Ptr} (f : Frame d m p lp) {s0 s t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L L' : Leg} {off v : UInt64} {sp : FieldSpan} (c : Ctx s0 s d m p lp D M H L)
    (run : storeU64 lp off v s = .ok () t) (fit : sp.off.toNat + sp.size.toNat ≤ Leg.size.toNat)
    (mem : sp ∈ Leg.fieldSpans) (post : Leg.read t lp = L' ∧ StructMemWrites lp [sp] s t) (e : L' = L)
    (room : StackRoom s 40) : Ctx s0 t d m p lp D M H L ∧ StackRoom t 40 ∧ t.stackSp = s.stackSp :=
  ⟨c.wL f fit mem (post.1.trans e) post.2, StackRoom.of_sp_eq room (storeU64_sp run), storeU64_sp run⟩
/-- **`settleAndRefreshLeg`, forward, settled case.** A leg with `posPnl = 0` whose open position (if any) sits
    at the live side index (`entryK = kSide`) settles nothing: the kernel SUCCEEDS with shortfall `0` for either
    `allowBankrupt`, and its post-state is exactly that of the margin sync (`Synced`). -/
theorem settleAndRefreshLeg_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    (ab : Bool) {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40) (fit : SyncFits L M H)
    (hK : L.side ≠ SIDE_FLAT → 0 < L.rawBasis.toNat → L.entryK = kSideOf M L.side) (hP : L.posPnl = 0) :
    ∃ t, settleAndRefreshLeg d m p i cur ab s = .ok 0 t ∧ Synced d m p i cur s0 s t D M H L := by
  have f := pf.leg hi
  have tail : ∀ x : SvmState, Ctx s0 x d m p (legPtrAt p i) D M H L → StackRoom x 40 → x.stackSp = s.stackSp →
      ∃ b u, (do
        let y ← realizeWinnerPnl d m p L.posPnl
        Leg.set_posPnl (legPtrAt p i) y
        syncLegMargins m p i cur
        pure (0 : UInt64)) x = .ok b u ∧ b = 0 ∧ Synced d m p i cur s0 s u D M H L := by
    intro x cx rx ex
    rw [hP]
    refine ExecOk.bind_of_eq (a := 0) (s' := x) rfl ?_
    obtain ⟨x1, h1⟩ : ∃ x1, Leg.set_posPnl (legPtrAt p i) 0 x = .ok () x1 := ⟨_, rfl⟩
    obtain ⟨c1, r1, e1⟩ := set_same f cx h1 (by decide) (by decide)
      (Leg.read_after_set_posPnl _ _ _ _ f.vl h1) (by rw [cx.rl, ← hP]) rx
    obtain ⟨u, run, nM, nI, st, hM, hI, cu, lf⟩ := syncLegMargins_fwd pf hi cur c1 r1 fit
    exact ExecOk.bind_of_eq h1
      (ExecOk.bind_of_eq run ⟨0, u, rfl, rfl, nM, nI, stepFrom (e1.trans ex) st, hM, hI, cu, lf⟩)
  suffices h : ∃ b u, settleAndRefreshLeg d m p i cur ab s = .ok b u ∧ b = 0 ∧ Synced d m p i cur s0 s u D M H L from
    let ⟨_, u, run, e, post⟩ := h
    ⟨u, e ▸ run, post⟩
  have ek : s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
      kSideOf M L.side := by
    rw [← c.rm]
    delta kSideOf
    by_cases hl : (L.side == SIDE_LONG) = true
    all_goals simp only [hl, ↓reduceIte]
    all_goals rfl
  unfold settleAndRefreshLeg
  by_cases act : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · have eK := hK (bne_iff_ne.mp (Bool.and_eq_true_iff.mp act).1)
      (UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp act).2))
    repeat ks
    rw [ite_eq_left act]
    repeat ks
    rw [ek, ← eK, ite_eq_right (UInt64.lt_irrefl _), ite_eq_right (UInt64.lt_irrefl _)]
    refine ExecOk.bind (P := fun _ x1 => Ctx s0 x1 d m p (legPtrAt p i) D M H L ∧ StackRoom x1 40 ∧ x1.stackSp = _)
      ⟨(), _, rfl, set_same f c rfl (by decide) (by decide) (Leg.read_after_set_entryK _ _ _ _ f.vl rfl)
        (by rw [c.rl]) room⟩ fun _ x1 r => tail x1 r.1 r.2.1 r.2.2
  · repeat ks
    rw [ite_eq_right act]
    exact tail _ c room rfl

/-! ## 5. Stack-tracking step and `debitLegRaw` -/
/-- The stack pointer is unchanged by one stack-neutral action. -/
theorem spOf {α : Type} {m : SolanaM α} {s t : SvmState} {a : α} (h : (m >>= pure) s = .ok a t)
    (k : ∀ a t, m s = .ok a t → t.stackSp = s.stackSp) : t.stackSp = s.stackSp := by
  obtain ⟨b, u, hm, hp⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp hp
  exact k _ _ hm
/-- `seq` for an action that runs by computation, also exporting its (computed) stack neutrality. -/
theorem seqT {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t0 : SvmState} {a0 : α}
    {Q : β → SvmState → Prop} (run : m s = .ok a0 t0) (sp : t0.stackSp = s.stackSp)
    (next : ∀ a t, (m >>= pure) s = .ok a t → t.stackSp = s.stackSp → ∃ b u, f a t = .ok b u ∧ Q b u) :
    ∃ b u, (m >>= f) s = .ok b u ∧ Q b u :=
  ExecOk.bind (P := fun a t => (m >>= pure) s = .ok a t ∧ t.stackSp = s.stackSp)
    ⟨a0, t0, run, (bind_ok_iff ..).mpr ⟨a0, t0, run, rfl⟩, sp⟩ fun a t r => next a t r.1 r.2
set_option hygiene false in
/-- Shared tail of the stack-tracking steps: transport `c`, `sp0 : _.stackSp = _` and `room : StackRoom _ _`. -/
macro "ktail" : tactic => `(tactic| (
  ctx_peel_step h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
  replace sp0 := sp.trans sp0
  replace room := StackRoom.of_sp_eq room sp
  clear h sp))
set_option hygiene false in
/-- A total typed getter, setter or raw load, with stack tracking. -/
macro "kt" : tactic => `(tactic| (
  refine seqT rfl rfl fun _ _ h sp => ?_
  ktail))
set_option hygiene false in
/-- A `require` whose condition holds by `pf`, with stack tracking. -/
macro "ktr " pf:term : tactic => `(tactic| (
  refine seqT (require_succeeds _ _ _ $pf) rfl fun _ _ h sp => ?_
  ktail))
set_option hygiene false in
/-- A checked action with success proof `run` and stack-neutrality lemma `k`, with stack tracking. -/
macro "ktx " run:term " with " k:term : tactic => `(tactic| (
  refine seq $run fun _ _ h => ?_
  have sp := spOf h fun _ _ e => $k e
  ktail))
/-- A leg is debited to zero exactly when the debit is its whole raw basis. -/
theorem sub_eq_zero (r q : UInt64) : (r - q = 0) = (r = q) :=
  propext ⟨fun h => by simpa using congrArg (· + q) h, fun h => h ▸ UInt64.sub_self _⟩
/-- Leg and market after `debitLegRaw` by `rawSub`: the leg flattens, and leaves the market's active-leg count,
    exactly when the debit is its whole raw basis. -/
def debitLeg (L : Leg) (rawSub : UInt64) : Leg :=
  if L.rawBasis = rawSub then { L with rawBasis := L.rawBasis - rawSub, side := SIDE_FLAT }
  else { L with rawBasis := L.rawBasis - rawSub }
def debitMkt (M : Market) (L : Leg) (rawSub : UInt64) : Market :=
  { M with activeLegs := M.activeLegs - (if L.rawBasis = rawSub then 1 else 0) }
/-- The raw `activeLegs` word of a market record. -/
theorem rdActive {m : Ptr} {x : SvmState} {M : Market} (h : Market.read x m = M) :
    x.readU64 (m + Market.activeLegsOff) = M.activeLegs := h ▸ ((Market.get_activeLegs_ok_iff m _ x x).mp rfl).1
/-- A `Unit` run found with an existential result. -/
theorem unitRun {m : SolanaM Unit} {s : SvmState} {Q : SvmState → Prop} (h : ∃ b u, m s = .ok b u ∧ Q u) :
    ∃ u, m s = .ok () u ∧ Q u :=
  let ⟨⟨⟩, u, r⟩ := h
  ⟨u, r⟩
/-- **`debitLegRaw`, forward (general).** The debited leg is re-synced against the market `M`, whose margin
    inputs the debit leaves alone (it only moves `activeLegs`). -/
theorem debitLegRaw_fwd {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) (cur rawSub : UInt64)
    {s0 s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 40)
    (hA : L.rawBasis = rawSub → 1 ≤ M.activeLegs.toNat) (fit : SyncFits (debitLeg L rawSub) M H) :
    ∃ t, debitLegRaw m p i rawSub cur s = .ok () t ∧ StackStep s t 40 ∧ Ctx s0 t d m p (legPtrAt p i) D
      (debitMkt M L rawSub) (refHdr H (debitLeg L rawSub) M) (refLeg H (debitLeg L rawSub) M cur) := by
  have f := pf.leg hi
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  refine unitRun ?_
  unfold debitLegRaw
  kt
  kt
  unfold debitLeg debitMkt at *
  by_cases z : L.rawBasis = rawSub
  · simp only [ite_eq_left z] at fit ⊢
    rw [ite_eq_left (beq_iff_eq.mpr ((sub_eq_zero _ _).mpr z))]
    kt
    ktx subOk f.vm (by decide) (leRead (hA z) (congrArg UInt64.toNat (rdActive c.rm))) with kSubU64At_sp
    obtain ⟨u, run, sy⟩ := syncLegMargins_fwd pf hi cur c room fit
    exact ⟨(), u, run, stepFrom (sp0.trans spE.symm) sy.ref.1, sy.ref.2⟩
  · simp only [ite_eq_right z, UInt64.sub_zero] at fit ⊢
    rw [ite_eq_right (fun h => z ((sub_eq_zero _ _).mp (beq_iff_eq.mp h)))]
    obtain ⟨u, run, sy⟩ := syncLegMargins_fwd pf hi cur c room fit
    exact ⟨(), u, run, stepFrom (sp0.trans spE.symm) sy.ref.1, sy.ref.2⟩
/-- A flat leg has no effective quantity and no margin requirement. -/
theorem flat_margin {L : Leg} (h : L.side = SIDE_FLAT) (K : Market) (b : UInt64) :
    effNat L K = 0 ∧ newMarginNat L K b = 0 := by simp [effNat, newMarginNat, marginAdlFloorNat, h]
/-- Header after a FULL close of a leg (its whole lock back in capital): the post-state of the leg-crank leaves. -/
def closedHdr (H : PortfolioHeader) (L : Leg) : PortfolioHeader :=
  { H with totalMm := if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0,
           totalIm := if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0,
           capital := H.capital + L.lockedMm, totalLockedMm := H.totalLockedMm - L.lockedMm }

/-! ## 6. Two portfolios -/
/-- A leg slot lies inside its portfolio account. -/
theorem leg_in_pfl {d m p : Ptr} (pf : PFrame d m p) {j : UInt64} (hj : j.toNat < 8) {x : Ptr}
    (h : inSpan (legPtrAt p j) Leg.size x) : inSpan p PflOff.size x :=
  legLayout.elemSpan_sub_totalSpan pf.vp hj ((legLayout_ptr p j).symm ▸ h)
/-- The typed-record wall of portfolio `p` (leg `i`) stays inside the three account spans. -/
theorem wall_sub {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8) {x : Ptr}
    (h : Wall d m p (legPtrAt p i) x) : inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x := by
  have f := pf.leg hi
  rcases h with h | h | h | h
  · exact .inl (inFieldSpans_inSpan f.vd (by decide) h)
  · exact .inr (.inl (inFieldSpans_inSpan f.vm (by decide) h))
  · have k := inFieldSpans_inSpan f.vp (by decide) h
    exact .inr (.inr ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.add_le_add_left (by decide) _)⟩)
  · exact .inr (.inr (leg_in_pfl pf hi (inFieldSpans_inSpan f.vl (by decide) h)))
/-- A run whose footprint `W` lies in the DEX, the market and portfolio `p` leaves the header and every leg of a
    disjoint portfolio `q`. -/
theorem other_of {d m p q : Ptr} (qf : PFrame d m q)
    (dis : spansDisjoint p PflOff.size q PflOff.size) {W : Ptr → Prop} {s t : SvmState}
    (sub : ∀ x, W x → inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x)
    (w : MemStackOr s t W) : PortfolioHeader.read t q = PortfolioHeader.read s q ∧
      ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt q j) = Leg.read s (legPtrAt q j) := by
  have out : ∀ x, inSpan q PflOff.size x → ¬ W x := fun x hq hW => by
    rcases sub x hW with h | h | h
    · exact not_inSpan_of_spansDisjoint qf.dp hq h
    · exact not_inSpan_of_spansDisjoint qf.mp hq h
    · exact not_inSpan_of_spansDisjoint dis hq h
  have hi0 : (0 : UInt64).toNat < 8 := by decide
  exact ⟨PortfolioHeader.read_eq_of_memStackOr (qf.leg hi0).vp w fun x hx hW => out x
    ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩ hW, fun j hj =>
    Leg.read_eq_of_memStackOr (qf.leg hj).vl w fun x hx hW => out x (leg_in_pfl qf hj hx) hW⟩
/-- Frames of a two-portfolio trade: both portfolios framed against the DEX and market, and disjoint. -/
structure QFrame (d m pL pS : Ptr) : Prop where
  l : PFrame d m pL
  s : PFrame d m pS
  ls : spansDisjoint pL PflOff.size pS PflOff.size
/-- Joint write footprint of the two sides. -/
def Wall2 (d m pL pS iL iS : UInt64) (x : Ptr) : Prop :=
  Wall d m pL (legPtrAt pL iL) x ∨ Wall d m pS (legPtrAt pS iS) x
/-- Typed state of both sides of a trade at `s`, with the joint write footprint since `s0`. -/
structure Duo (d m pL pS iL iS : UInt64) (s0 s : SvmState) (D : Dex) (M : Market) (HL : PortfolioHeader) (LL : Leg)
    (HS : PortfolioHeader) (LS : Leg) : Prop where
  rd : Dex.read s d = D
  rm : Market.read s m = M
  hl : PortfolioHeader.read s pL = HL
  ll : Leg.read s (legPtrAt pL iL) = LL
  hs : PortfolioHeader.read s pS = HS
  ls : Leg.read s (legPtrAt pS iS) = LS
  w : MemStackOr s0 s (Wall2 d m pL pS iL iS)
  ol : ∀ j : UInt64, j.toNat < 8 → j ≠ iL → Leg.read s (legPtrAt pL j) = Leg.read s0 (legPtrAt pL j)
  os : ∀ j : UInt64, j.toNat < 8 → j ≠ iS → Leg.read s (legPtrAt pS j) = Leg.read s0 (legPtrAt pS j)
namespace Duo
variable {d m pL pS iL iS : UInt64} {s0 s t : SvmState} {D D' : Dex} {M M' : Market} {HL HS H' : PortfolioHeader}
  {LL LS L' : Leg}
theorem cl (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Ctx s s d m pL (legPtrAt pL iL) D M HL LL :=
  ⟨u.rd, u.rm, u.hl, u.ll, MemStackOr.refl _ _⟩
theorem cs (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Ctx s s d m pS (legPtrAt pS iS) D M HS LS :=
  ⟨u.rd, u.rm, u.hs, u.ls, MemStackOr.refl _ _⟩
/-- Advance the long side by a run confined to its wall. -/
theorem onL (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (c : Ctx s t d m pL (legPtrAt pL iL) D' M' H' L') :
    Duo d m pL pS iL iS s0 t D' M' H' L' HS LS :=
  let o := other_of q.s q.ls (fun _ => wall_sub q.l hiL) c.w
  ⟨c.rd, c.rm, c.rh, c.rl, o.1.trans u.hs, (o.2 iS hiS).trans u.ls, u.w.trans_same (c.w.weaken fun _ => .inl),
    fun j hj ne => (Ctx.other_leg q.l hiL hj ne.symm c).trans (u.ol j hj ne),
    fun j hj ne => (o.2 j hj).trans (u.os j hj ne)⟩
/-- Advance the short side by a run confined to its wall. -/
theorem onS (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (c : Ctx s t d m pS (legPtrAt pS iS) D' M' H' L') :
    Duo d m pL pS iL iS s0 t D' M' HL LL H' L' :=
  let o := other_of q.l (spansDisjoint_symm q.ls) (fun _ => wall_sub q.s hiS) c.w
  ⟨c.rd, c.rm, o.1.trans u.hl, (o.2 iL hiL).trans u.ll, c.rh, c.rl, u.w.trans_same (c.w.weaken fun _ => .inr),
    fun j hj ne => (o.2 j hj).trans (u.ol j hj ne),
    fun j hj ne => (Ctx.other_leg q.s hiS hj ne.symm c).trans (u.os j hj ne)⟩
/-- A stack-only run keeps the typed state. -/
theorem stack (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (hs : MemStackOr s t (fun _ => False)) :
    Duo d m pL pS iL iS s0 t D M HL LL HS LS := u.onL q hiL hiS (u.cl.stackOnly (q.l.leg hiL) hs)
end Duo

/-! ## 7. Reduce on unreduced sides: post-debit fits, close cap, `bilateralReduceCore` -/
/-- `deriveAdlU64` on an unreduced side is `ADL_ONE` and leaves the state. -/
theorem deriveAdl_one (oi raw : UInt64) (s : SvmState) (h : raw = 0 ∨ oi ≥ raw) :
    deriveAdlU64 oi raw s = .ok ADL_ONE s := by
  unfold deriveAdlU64
  exact congrFun (ite_eq_left (by simpa using h)) s
/-- After a sync the leg's lock is covered by the portfolio total, and capital plus locks still fit. -/
theorem lock_ok {o n c t : UInt64} (lf : LockFacts o n c t) (h1 : o.toNat ≤ t.toNat) (h2 : c.toNat + t.toNat < 2 ^ 64) :
    (lockRebal o n c t).1.toNat ≤ (lockRebal o n c t).2.2.toNat ∧
      (lockRebal o n c t).2.1.toNat + (lockRebal o n c t).2.2.toNat < 2 ^ 64 := by
  unfold LockFacts at lf
  omega
/-- The lock rebalance conserves `capital + totalLockedMm` and the other legs' locks, for any target margin. -/
theorem lockFacts {o n c t : UInt64} (h1 : o.toNat ≤ t.toNat) (h2 : c.toNat + t.toNat < 2 ^ 64) :
    LockFacts o n c t := by
  simp only [LockFacts, lockRebal, minU]
  grind
/-- After a sync under `SyncFits`, the leg's lock is covered by the lock total and capital plus locks still fit. -/
theorem SyncFits.lock {L : Leg} {M : Market} {H : PortfolioHeader} (fit : SyncFits L M H) :
    (refLeg H L M 0).lockedMm.toNat ≤ (refHdr H L M).totalLockedMm.toNat ∧
      (refHdr H L M).capital.toNat + (refHdr H L M).totalLockedMm.toNat < 2 ^ 64 :=
  lock_ok (lockFacts fit.2.2.2.2.1 fit.2.2.2.2.2) fit.2.2.2.2.1 fit.2.2.2.2.2
/-- The margin requirement is monotone in the effective quantity. -/
theorem marginReq_mono {e e' : Nat} (h : e' ≤ e) (mark bps : Nat) :
    marginReqNat e' mark bps ≤ marginReqNat e mark bps := by
  by_cases z : e' = 0
  · rw [marginReqNat, ite_eq_left z]
    exact Nat.zero_le _
  rw [marginReqNat, marginReqNat, ite_eq_right z, ite_eq_right (by omega)]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _))) _) _)
/-- Market after both sides lose `qty` of open interest and raw basis (unreduced sides stay unreduced). -/
def sideMkt (M : Market) (qty : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty, rawBasisLong := M.rawBasisLong - qty,
           rawBasisShort := M.rawBasisShort - qty, adlLong := ADL_ONE, adlShort := ADL_ONE }
/-- A leg's margin does not grow when its effective quantity shrinks and the new side carries no ADL dust. -/
theorem newMargin_mono {L L' : Leg} {M K : Market} {bps : UInt64} (sd : L.side ≠ SIDE_FLAT) (e0 : 0 < effNat L M)
    (rb : 0 < L.rawBasis.toNat) (d : adlDustNat (effNat L' K) (oiOf L' K).toNat (rawOf L' K).toNat = 0)
    (mr : marginReqNat (effNat L' K) K.markPrice.toNat bps.toNat ≤
      marginReqNat (effNat L M) M.markPrice.toNat bps.toNat) (mn : K.minMm = M.minMm) :
    newMarginNat L' K bps ≤ newMarginNat L M bps := by
  unfold newMarginNat marginAdlFloorNat
  dsimp only
  rw [show adlDustNat (effNat L' K) _ _ = 0 from d, mn]
  grind
/-- **Post-debit fits.** On an unreduced side, the `SyncFits` of an open leg carry over to the debit-sync of a
    reduce by `qty ≤ rawBasis`: the leg after the first sync, debited by `qty`, against the reduced market. -/
theorem SyncFits.reduce {L : Leg} {M : Market} {H : PortfolioHeader} {qty : UInt64} (fit : SyncFits L M H)
    (sd : L.side ≠ SIDE_FLAT) (un : oiOf L M = rawOf L M) (le : qty ≤ L.rawBasis ∧ L.rawBasis ≤ rawOf L M)
    (pos : 0 < qty) (cur : UInt64) :
    SyncFits (debitLeg (refLeg H L M cur) qty) (sideMkt M qty) (refHdr H L M) := by
  have lk := fit.lock
  obtain ⟨fN, fR, fMm, fIm, -, -⟩ := fit
  generalize hK : sideMkt M qty = K
  generalize hL : debitLeg (refLeg H L M cur) qty = L'
  have hq : qty.toNat ≤ L.rawBasis.toNat := UInt64.le_iff_toNat_le.mp le.1
  have rb : 0 < L.rawBasis.toNat := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp pos) hq
  have e0 : effNat L M = L.rawBasis.toNat := by grind [effNat]
  have s' : L'.rawBasis = L.rawBasis - qty ∧ L'.cachedMm = marginOf L M M.mmBps ∧
      L'.cachedIm = marginOf L M M.imBps ∧
      L'.lockedMm = (lockRebal L.lockedMm (marginOf L M M.mmBps) H.capital H.totalLockedMm).1 ∧
      (L'.side = SIDE_FLAT ∨ L'.side = L.side) := by
    subst hL
    unfold debitLeg
    split
    all_goals simp_all [refLeg, syncLeg]
  have e1 : effNat L' K ≤ effNat L M ∧ adlDustNat (effNat L' K) (oiOf L' K).toNat (rawOf L' K).toNat = 0 := by
    subst hK
    grind [effNat, sideMkt, adlDustNat]
  have nm : ∀ bps : UInt64, newMarginNat L' K bps ≤ newMarginNat L M bps := fun bps =>
    newMargin_mono sd (e0 ▸ rb) rb e1.2 (hK ▸ marginReq_mono e1.1 _ _) (hK ▸ rfl)
  have tot : ∀ (x : UInt64) (k k' : Nat), x.toNat + k < 2 ^ 64 → k' ≤ k →
      (if x + .ofNat k ≥ .ofNat k then x + .ofNat k - .ofNat k else 0).toNat + k' < 2 ^ 64 := fun x k k' h le => by
    have v : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (by omega))
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (leRead (Nat.le_add_left _ _) (u64_add_toNat (v.symm ▸ h)))),
      UInt64.add_sub_cancel]
    omega
  subst hK
  refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ e1.1) _) _)) fN, fun b hb => ?_, ?_, ?_, s'.2.2.2.1 ▸ lk.1, lk.2⟩
  · rw [e1.2]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (marginReq_mono e1.1 _ _) (Nat.le_add_right _ _)) (fR b hb)
  · rw [s'.2.1]
    exact tot _ _ _ fMm (nm _)
  · rw [s'.2.2.1]
    exact tot _ _ _ fIm (nm _)
/-- `sideCapAndRedU64` on an unreduced side (`oi = raw`): any `0 < qty ≤ rLeg` is within the leg's close cap and
    reduces the raw basis by exactly `qty` (a partial close, or the whole leg when `qty = rLeg`). -/
theorem sideCapAndRed_fwd (oi rLeg qty : UInt64) (s : SvmState) (pos : 0 < qty) (hq : qty ≤ rLeg) (le : rLeg ≤ oi) :
    sideCapAndRedU64 oi oi rLeg qty s = .ok qty s := by
  have posL : 0 < rLeg := UInt64.lt_of_lt_of_le pos hq
  have pos' : 0 < oi := UInt64.lt_of_lt_of_le posL le
  have hc : (if rLeg < oi then rLeg else oi) = rLeg := by
    split
    · rfl
    · exact UInt64.le_antisymm (UInt64.not_lt.mp ‹_›) le
  have hr : (if (qty == rLeg) = true then rLeg else if qty < rLeg then qty else rLeg) = qty := by
    by_cases e : qty = rLeg
    · simp [e]
    · simp [e, UInt64.lt_of_le_of_ne hq e]
  have nz : (oi == 0 || oi == 0) = false := by simpa using UInt64.pos_iff_ne_zero.mp pos'
  unfold sideCapAndRedU64 proportionalRawRedU64
  refine (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s (by simp [UInt64.le_trans hq le, posL, pos']), ?_⟩
  simp only [beq_self_eq_true, ↓reduceIte, nz, Bool.false_eq_true, hc]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s (by simp [hq]), ?_⟩⟩
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨(), s, require_succeeds _ _ s
    (by simp only [hr]
        simp [pos, hq, UInt64.le_trans hq le]), congrArg (SvmStep.ok · s) hr⟩⟩
/-- A bind whose first action runs to a known result. -/
theorem bindRun {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} (h : m s = .ok a t) :
    (m >>= f) s = f a t := by
  change SolanaM.bind m f s = _
  unfold SolanaM.bind
  rw [h]
/-- On an unreduced side (`oi = raw`), the `#237` remainder check/sweep leaves `red = qty` unchanged with 0 stack. -/
theorem remRed_unreduced (r o o' qty rOther : UInt64) (K : UInt64 → SolanaM Unit) (x : SvmState)
    (e : o = o') (hq : qty ≤ r) (le : r ≤ o) :
    (if (true && decide (r - qty > 0)) = true then do
        let cap ← legCloseCap (r - qty) (o - qty) (o' - qty)
        if rOther > 0 then do
          SolanaM.require (decide (cap > 0)) PErr.invalidParams
          let red' ← pure qty
          K red'
        else if (cap == 0) = true then do
          let red' ← pure r
          K red'
        else do
          let red' ← pure qty
          K red'
      else do
        let red' ← pure qty
        K red') x = K qty x := by
  subst e
  by_cases pos : r - qty > 0
  · have nz : ¬ (o - qty == 0) = true := by grind
    have run : legCloseCap (r - qty) (o - qty) (o - qty) x = .ok (r - qty) x := by
      unfold legCloseCap
      rw [ite_eq_right nz, ite_eq_left (UInt64.le_refl _)]
      rfl
    have nzCap : ¬ (r - qty == 0) = true := by grind
    rw [ite_eq_left (by simp [pos]), bindRun run]
    by_cases hr : rOther > 0
    · rw [ite_eq_left hr]
      exact (bindRun (require_succeeds _ _ x (decide_eq_true pos))).trans (bindRun (m := pure qty) rfl)
    · rw [ite_eq_right hr, ite_eq_right nzCap]
      exact bindRun (m := pure qty) rfl
  · rw [ite_eq_right (by simp [pos])]
    exact bindRun (m := pure qty) rfl
/-- Market after a bilateral reduce by `qty` on unreduced sides: each side loses `qty` of open interest and raw
    basis, and `activeLegs` drops by one for each leg closed in full (`rawBasis = qty`). -/
def bilatMkt (M : Market) (LL LS : Leg) (qty : UInt64) : Market := debitMkt (debitMkt (sideMkt M qty) LL qty) LS qty
/-- **`bilateralReduceCore`, forward, unreduced sides.** A reduce of both legs by `qty` (partial or full, each side
    on its own) SUCCEEDS: the market becomes `bilatMkt`, and each side ends as its debited leg re-synced against
    the reduced market. `deriveAdlU64` stays `ADL_ONE`. An ADL-reduced side is NOT proved here. -/
theorem bilateralReduceCore_fwd {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) (cur qty : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS)
    (room : StackRoom s 80) (pos : 0 < qty) (hL : qty ≤ LL.rawBasis ∧ LL.rawBasis ≤ M.rawBasisLong)
    (hS : qty ≤ LS.rawBasis ∧ LS.rawBasis ≤ M.rawBasisShort)
    (un : M.oiLong = M.rawBasisLong ∧ M.oiShort = M.rawBasisShort)
    (act : (if LL.rawBasis = qty then 1 else 0) + (if LS.rawBasis = qty then 1 else 0) ≤ M.activeLegs.toNat)
    (fitL : SyncFits (debitLeg LL qty) (sideMkt M qty) HL) (fitS : SyncFits (debitLeg LS qty) (sideMkt M qty) HS) :
    ∃ t, bilateralReduceCore m pL pS iL iS qty qty qty cur true s = .ok () t ∧ StackStep s t 80 ∧
      Duo d m pL pS iL iS s0 t D (bilatMkt M LL LS qty) (refHdr HL (debitLeg LL qty) (sideMkt M qty))
        (refLeg HL (debitLeg LL qty) (sideMkt M qty) cur) (refHdr HS (debitLeg LS qty) (sideMkt M qty))
        (refLeg HS (debitLeg LS qty) (sideMkt M qty) cur) := by
  have f := q.l.leg hiL
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  have c := u.cl
  refine unitRun ?_
  have rS : s.readU64 (legPtrAt pS iS + Leg.rawBasisOff) = LS.rawBasis :=
    ((Leg.get_rawBasis_ok_iff _ _ s s).mp rfl).1.trans (congrArg Leg.rawBasis u.ls)
  unfold bilateralReduceCore
  repeat kt
  ktr (by simp [un.1, un.2, UInt64.le_trans hL.1 hL.2, UInt64.le_trans hS.1 hS.2, pos])
  kt
  refine ExecOk.bind_of_eq rfl ?_
  rw [rS]
  ktr (by simp [hL.1, hL.2, hS.1, hS.2])
  ktr (by simp [un.1, un.2])
  rw [remRed_unreduced _ _ _ _ _ _ _ un.1 hL.1 (un.1 ▸ hL.2)]
  rw [remRed_unreduced _ _ _ _ _ _ _ un.2 hS.1 (un.2 ▸ hS.2)]
  change ExecOk _ _ _
  ktr (by simp [un.1, un.2])
  refine ExecOk.bind_of_eq (deriveAdl_one _ _ _ (.inr (un.1 ▸ UInt64.le_refl _))) ?_
  refine ExecOk.bind_of_eq (deriveAdl_one _ _ _ (.inr (un.2 ▸ UInt64.le_refl _))) ?_
  repeat kt
  have c : Ctx _ _ d m pL (legPtrAt pL iL) D (sideMkt M qty) HL LL := c
  obtain ⟨t1, run1, st1, c1⟩ := debitLegRaw_fwd q.l hiL cur qty c (room.mono (by omega))
    (fun z => Nat.le_trans (by simp [z]) act) fitL
  refine ExecOk.bind_of_eq run1 ?_
  have u1 := u.onL q hiL hiS c1
  obtain ⟨t2, run2, st2, c2⟩ := debitLegRaw_fwd q.s hiS cur qty u1.cs
    (StackStep.room_after (need := 40) (k := 40) room st1) (fun z => by
      rw [ite_eq_left z] at act
      show 1 ≤ (M.activeLegs - (if LL.rawBasis = qty then 1 else 0)).toNat
      split
      · rw [ite_eq_left ‹_›] at act
        rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) act))]
        exact Nat.le_sub_of_add_le act
      · rw [UInt64.sub_zero]
        exact Nat.le_trans (Nat.le_add_left _ _) act) fitS
  exact ⟨(), t2, run2, stepFrom (sp0.trans spE.symm) (st1.trans st2), u1.onS q hiL hiS c2⟩

/-! ## 8. `findLegLoop` (first hit) -/
private theorem find_from (p mid i : UInt64) (s : SvmState) (hi : i.toNat < 8) (hit : LegMatch s p mid i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch s p mid j) (idx : UInt64) (le : idx.toNat ≤ i.toNat) :
    findLegLoop p mid idx s = .ok i s := by
  have lt : ¬ idx ≥ MAX_LEGS := fun h => absurd (ge8_of_ge h) (by omega)
  rw [findLegLoop, dite_eq_right lt]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  by_cases e : idx = i
  · subst e
    refine (congrFun (ite_eq_left (bne_iff_ne.mpr hit.1)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
    exact congrFun (ite_eq_left (beq_iff_eq.mpr hit.2)) s
  have ne : idx.toNat ≠ i.toNat := fun h => e (UInt64.toNat_inj.mp h)
  have next := find_from p mid i s hi hit first (idx + 1)
    (Nat.le_trans (Nat.le_of_eq (succ_toNat (by omega))) (by omega))
  have miss := first idx (by omega)
  by_cases act : (Leg.read s (legPtrAt p idx)).active = 0
  · exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h act)) s).trans next
  refine (congrFun (ite_eq_left (bne_iff_ne.mpr act)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
  exact (congrFun (ite_eq_right (fun h => miss ⟨act, beq_iff_eq.mp h⟩)) s).trans next
termination_by 8 - idx.toNat
decreasing_by
  rw [succ_toNat (by omega)]
  omega
/-- `findLegLoop` returns slot `i` when it is the FIRST active leg of market `mid`. The state is unchanged. -/
theorem findLegLoop_fwd (p mid i : UInt64) (s : SvmState) (hi : i.toNat < 8) (hit : LegMatch s p mid i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch s p mid j) : findLegLoop p mid 0 s = .ok i s :=
  find_from p mid i s hi hit first 0 (Nat.zero_le _)

/-! ## 9. `applyExecSpread` (unclamped, both directions) -/
theorem QFrame.swap {d m pL pS : Ptr} (q : QFrame d m pL pS) : QFrame d m pS pL :=
  ⟨q.s, q.l, spansDisjoint_symm q.ls⟩
theorem Duo.swap {d m pL pS iL iS : UInt64} {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) : Duo d m pS pL iS iL s0 s D M HS LS HL LL :=
  ⟨u.rd, u.rm, u.hs, u.ls, u.hl, u.ll, u.w.weaken fun _ => Or.symm, u.os, u.ol⟩
/-- Move `a` of free capital from the first portfolio to the second (the write tail of `applyExecSpread`). -/
theorem transfer_fwd {d m pP pR iP iR : UInt64} (q : QFrame d m pP pR) (hiP : iP.toNat < 8) (hiR : iR.toNat < 8)
    (a : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HP HR : PortfolioHeader} {LP LR : Leg} {k : Nat}
    (u : Duo d m pP pR iP iR s0 s D M HP LP HR LR) (room : StackRoom s k) (le : a.toNat ≤ HP.capital.toNat)
    (fit : HR.capital.toNat + a.toNat < 2 ^ 64) :
    ∃ b t, (do
      let c ← PortfolioHeader.get_capital pP
      SolanaM.require (c >= a) PErr.insufficientFunds
      PortfolioHeader.set_capital pP (c - a)
      let _ ← PortfolioHeader.add_capital pR a
      pure ()) s = .ok b t ∧ t.stackSp = s.stackSp ∧
      Duo d m pP pR iP iR s0 t D M { HP with capital := HP.capital - a } LP { HR with capital := HR.capital + a }
        LR := by
  have f := q.l.leg hiP
  have fR := q.s.leg hiR
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have spE := sp0
  have c := u.cl
  kt
  ktr (decide_eq_true (UInt64.le_iff_toNat_le.mpr le))
  kt
  have u2 := u.onL q hiP hiR c
  refine seq (addOk fR.vp (by decide) (ltRead (congrArg (fun h : PortfolioHeader => h.capital.toNat + a.toNat)
    u2.hs) fit)) fun r t h => ?_
  obtain ⟨_, _, run, hp⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hp
  obtain ⟨rd, -, -, -, wr⟩ := PortfolioHeader.read_after_add_capital _ _ _ _ _ fR.vp run
  exact ⟨(), _, rfl, (kAddU64AtErr_sp run).trans (sp0.trans spE.symm),
    u2.onS q hiP hiR (u2.cs.wH fR (by decide) (by decide) (u2.hs ▸ rd) wr)⟩
/-- The spread of `qty` at `px` against the mark: `⌈qty · |px − mark| / 10^6⌉`, zero when no price is given. -/
def spreadNat (qty px mark : UInt64) : Nat :=
  if px = 0 then 0 else ceilMulDiv qty.toNat (if px > mark then px - mark else mark - px).toNat 1000000
theorem applyExecSpread_fwd {d m pA pB iA iB : UInt64} (q : QFrame d m pA pB) (hiA : iA.toNat < 8)
    (hiB : iB.toNat < 8) (qty px : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HA HB : PortfolioHeader}
    {LA LB : Leg} (u : Duo d m pA pB iA iB s0 s D M HA LA HB LB) (room : StackRoom s 8)
    (fit : spreadNat qty px M.markPrice < 2 ^ 64)
    (pay : if px > M.markPrice then spreadNat qty px M.markPrice ≤ HA.capital.toNat ∧
        HB.capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64
      else spreadNat qty px M.markPrice ≤ HB.capital.toNat ∧
        HA.capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64) :
    ∃ t, applyExecSpread m pA pB qty px false s = .ok () t ∧ StackStep s t 8 ∧ ∃ a : UInt64,
      a.toNat = spreadNat qty px M.markPrice ∧
      Duo d m pA pB iA iB s0 t D M
        (if px > M.markPrice then { HA with capital := HA.capital - a } else { HA with capital := HA.capital + a }) LA
        (if px > M.markPrice then { HB with capital := HB.capital + a } else { HB with capital := HB.capital - a })
        LB := by
  have c := u.cl
  refine unitRun ?_
  have noop : ∀ {x : SvmState}, Duo d m pA pB iA iB s0 x D M HA LA HB LB → Duo d m pA pB iA iB s0 x D M
      (if px > M.markPrice then { HA with capital := HA.capital - 0 } else { HA with capital := HA.capital + 0 }) LA
      (if px > M.markPrice then { HB with capital := HB.capital + 0 } else { HB with capital := HB.capital - 0 })
      LB := fun h => by
    simp only [UInt64.sub_zero, UInt64.add_zero, ite_self]
    exact h
  unfold applyExecSpread
  by_cases p0 : px = 0
  · exact ⟨(), s, congrFun (ite_eq_left (beq_iff_eq.mpr p0)) s, StackStep.refl _ _, 0, by simp [spreadNat, p0], noop u⟩
  rw [ite_eq_right (fun h => p0 (beq_iff_eq.mp h))]
  ks
  by_cases pm : px = M.markPrice
  · exact ⟨(), _, congrFun (ite_eq_left (beq_iff_eq.mpr pm)) _, StackStep.refl _ _, 0,
      by simp [spreadNat, pm, ceilMulDiv, ceilDiv], noop u⟩
  rw [ite_eq_right (fun h => pm (beq_iff_eq.mp h))]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hsn : spreadNat qty px M.markPrice = ceilMulDiv qty.toNat
      (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat 1000000 := by
    rw [spreadNat, ite_eq_right p0]
  rw [hsn] at fit pay ⊢
  obtain ⟨a, s1, run, ha, -, st, mem, -⟩ := mulDiv64Ceil_succeeds_full qty _ POS_SCALE _ (by decide) fit room
  refine ExecOk.bind_of_eq run ?_
  have u1 := u.stack q hiA hiB (memStackOr_false_of_stack mem)
  have r1 := StackStep.room_after (need := 0) (k := 8) room st
  have ha' : a.toNat = ceilMulDiv qty.toNat
      (if px > M.markPrice then px - M.markPrice else M.markPrice - px).toNat 1000000 := ha
  by_cases pos : a > 0
  · rw [ite_eq_left pos]
    by_cases dir : px > M.markPrice
    · simp only [dir, ↓reduceIte] at pay ha' ⊢
      obtain ⟨b, t, runT, spT, uT⟩ := transfer_fwd q hiA hiB a u1 r1 (ha' ▸ pay.1) (ha' ▸ pay.2)
      exact ⟨b, t, runT, StackStep.of_sp st spT, a, ha', uT⟩
    · simp only [dir, ↓reduceIte] at pay ha' ⊢
      obtain ⟨b, t, runT, spT, uT⟩ := transfer_fwd q.swap hiB hiA a u1.swap r1 (ha' ▸ pay.1) (ha' ▸ pay.2)
      exact ⟨b, t, runT, StackStep.of_sp st spT, a, ha', uT.swap⟩
  · rw [ite_eq_right pos]
    obtain rfl := u64_eq_zero_of_not_pos pos
    exact ⟨(), s1, rfl, st, 0, ha', noop u1⟩

/-! ## 10. `requirePortfolioIm` with no open leg, and glue for the trade composition -/
/-- The freshness loop is a no-op when every slot is inactive or flat (it never reaches the market lookup). -/
theorem freshLoop_skip (p fc cur : UInt64) (rl : Bool) (s : SvmState)
    (flat : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).side = SIDE_FLAT) (idx : UInt64) :
    checkAllLegsFreshLoop p fc cur idx rl s = .ok () s := by
  rw [checkAllLegsFreshLoop]
  split
  · rfl
  · have h8 := lt8_of_not_ge ‹_›
    have next := freshLoop_skip p fc cur rl s flat (idx + 1)
    refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
    by_cases act : (Leg.read s (legPtrAt p idx)).active = 0
    · exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h act)) s).trans next
    refine (congrFun (ite_eq_left (bne_iff_ne.mpr act)) s).trans ((bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩)
    exact (congrFun (ite_eq_right (fun h => bne_iff_ne.mp h ((flat idx h8).resolve_left act))) s).trans next
termination_by 8 - idx.toNat
decreasing_by
  rw [succ_toNat (lt8_of_not_ge ‹_›)]
  omega
/-- **`requirePortfolioIm`, forward, no open leg.** With every slot inactive or flat the gate reduces to
    `capital + totalLockedMm ≥ totalIm`. It SUCCEEDS and leaves the state untouched (no `FreshCtx` is read). -/
theorem requirePortfolioIm_fwd (p fc cur : UInt64) (s : SvmState) {H : PortfolioHeader}
    (hH : PortfolioHeader.read s p = H)
    (flat : ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0 ∨
      (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (fit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (im : H.totalIm.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat) : requirePortfolioIm p fc cur s = .ok () s := by
  subst hH
  unfold requirePortfolioIm
  refine (bind_ok_iff ..).mpr ⟨(), s, freshLoop_skip p fc cur true s flat 0, (bind_ok_iff ..).mpr ⟨_, s, rfl,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, (bind_ok_iff ..).mpr ⟨_, s, checkedAdd64_succeeds _ _ s fit,
    (bind_ok_iff ..).mpr ⟨_, s, rfl, require_succeeds _ _ s (decide_eq_true (UInt64.le_iff_toNat_le.mpr ?_))⟩⟩⟩⟩⟩
  exact leRead im (u64_add_toNat fit)
/-- The Core clock kernel runs exactly like the library `getClockSlot` (they differ only in the error code). -/
theorem clock_eq {s t : SvmState} {r : UInt64} (h : LeanSVM.getClockSlot s = .ok r t) :
    Core.Kernels.getClockSlot s = .ok r t := by
  unfold LeanSVM.getClockSlot at h
  obtain ⟨buf, s1, h1, k1⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, h2, k2⟩ := (bind_ok_iff ..).mp k1
  obtain ⟨_, s3, h3, k3⟩ := (bind_ok_iff ..).mp k2
  obtain ⟨hc, rfl⟩ := (require_ok_iff ..).mp h3
  obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp k3
  exact (bind_ok_iff ..).mpr ⟨buf, s1, h1, (bind_ok_iff ..).mpr ⟨rc, _, h2, (bind_ok_iff ..).mpr ⟨(), _,
    require_succeeds _ _ _ hc, by
      show SvmStep.ok _ _ = _
      rw [u64_add_0]⟩⟩⟩
/-- Stack room left after the 40-byte clock buffer. -/
theorem room_sub40 {s t : SvmState} (room : StackRoom s 256) (e : t.stackSp = s.stackSp - 40) : StackRoom t 216 := by
  have h40 : (40 : UInt64).toNat = 40 := rfl
  unfold StackRoom at *
  rw [e, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h40]
  omega
/-- Leg matching only reads account memory. -/
theorem legMatch_stack {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState} (hs : MemStackOr s t (fun _ => False))
    (mid : UInt64) {j : UInt64} (hj : j.toNat < 8) : LegMatch t p mid j ↔ LegMatch s p mid j := by
  unfold LegMatch
  rw [Leg.read_eq_of_memStackOr (pf.leg hj).vl hs (fun _ _ h => h)]
/-- The joint typed-record wall lies inside the four account spans. -/
theorem wall2_sub {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (x : Ptr) (h : Wall2 d m pL pS iL iS x) :
    inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨ inSpan pS PflOff.size x :=
  h.elim (fun h => (wall_sub q.l hiL h).elim .inl fun k => .inr (k.elim .inl fun k => .inr (.inl k)))
    fun h => (wall_sub q.s hiS h).elim .inl fun k => .inr (k.elim .inl fun k => .inr (.inr k))
/-- The IM gate of a spread payer whose leg `i` is flat after the reduce and whose other slots were inactive or flat
    at `s`: it passes when the IM kept by the header `H` fits under total capital net of the spread `a`. -/
theorem payer_gate (p i fc cur : UInt64) (s t : SvmState) {H : PortfolioHeader} {a : UInt64}
    (hH : PortfolioHeader.read t p = { H with capital := H.capital - a }) (le : a.toNat ≤ H.capital.toNat)
    (fit : H.capital.toNat + H.totalLockedMm.toNat < 2 ^ 64)
    (im : H.totalIm.toNat + a.toNat ≤ H.capital.toNat + H.totalLockedMm.toNat)
    (flat : (Leg.read t (legPtrAt p i)).side = SIDE_FLAT)
    (rest : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT)
    (os : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) :
    requirePortfolioIm p fc cur t = .ok () t := by
  have sub : (H.capital - a).toNat = H.capital.toNat - a.toNat := u64_sub_toNat le
  refine requirePortfolioIm_fwd p fc cur t hH (fun j hj => ?_) ?_ ?_
  · by_cases e : j = i
    · exact .inr (e ▸ flat)
    · exact (os j hj e).symm ▸ rest j hj e
  · show (H.capital - a).toNat + H.totalLockedMm.toNat < 2 ^ 64
    omega
  · show H.totalIm.toNat ≤ (H.capital - a).toNat + H.totalLockedMm.toNat
    omega
/-- A leg slot after `freeLegIfEmpty`: zeroed when the leg was closed in `full` (no basis left, flat, no lock),
    untouched while it keeps basis. -/
theorem released {p i : UInt64} {s t : SvmState} (r : ReleaseEffect p i s t) {L : Leg} {full : Prop}
    [Decidable full] (hL : Leg.read s (legPtrAt p i) = L) (act : L.active ≠ 0) (pnl : L.posPnl = 0)
    (raw : L.rawBasis = 0 ↔ full) (flat : full → L.side = SIDE_FLAT ∧ L.lockedMm = 0) :
    Leg.read t (legPtrAt p i) = if full then zeroLeg else L := by
  subst hL
  split
  · exact r.clear ⟨act, (flat ‹_›).1, raw.mpr ‹_›, pnl, (flat ‹_›).2⟩
  · rw [r.keep fun h => ‹¬ _› (raw.mp h.2.2.1)]

/-! ## 11. `#236` / `#237` ADL full-close forward existence, 0-cap auto-sweep & `(4,4,1)` vs `(4,6,3)` witness -/
def deriveAdlVal (oi raw : UInt64) : UInt64 :=
  if raw = 0 ∨ oi ≥ raw then ADL_ONE else .ofNat (floorMulDiv ADL_ONE.toNat oi.toNat raw.toNat)
/-- `deriveAdlU64` succeeds for any `(oi, raw)` (including ADL-reduced `oi < raw`) within 8 stack bytes. -/
theorem deriveAdl_fwd (oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ a t, deriveAdlU64 oi raw s = .ok a t ∧ a = deriveAdlVal oi raw ∧ StackStep s t 8 ∧
      MemStackOr s t (fun _ => False) := by
  unfold deriveAdlU64 deriveAdlVal
  by_cases h : raw = 0 ∨ oi ≥ raw
  · exact ⟨ADL_ONE, s, congrFun (ite_eq_left (by simpa using h)) s, (ite_eq_left h).symm, .refl _ _, .refl _ _⟩
  rw [ite_eq_right (by simpa using h), ite_eq_right h]
  obtain ⟨q, t, run, hq, -, st, mem, -⟩ := mulDiv64_succeeds_full ADL_ONE oi raw s (not_or.mp h).1 (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (Nat.mul_comm ADL_ONE.toNat raw.toNat ▸ Nat.mul_le_mul_left _ (Nat.le_of_lt
      (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp (not_or.mp h).2))))) ADL_ONE.toNat_lt) room
  exact ⟨q, t, run, ofNat_of hq, st, memStackOr_false_of_stack mem⟩
def legCloseCapVal (rawB oi raw : UInt64) : UInt64 :=
  if raw = 0 then 0 else if oi ≥ raw then rawB else .ofNat (floorMulDiv rawB.toNat oi.toNat raw.toNat)
/-- `legCloseCap` succeeds for any `(rawB, oi, raw)` within 8 stack bytes and returns `legCloseCapVal`. -/
theorem legCloseCap_fwd (rawB oi raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ c t, legCloseCap rawB oi raw s = .ok c t ∧ c = legCloseCapVal rawB oi raw ∧ StackStep s t 8 ∧
      MemStackOr s t (fun _ => False) := by
  unfold legCloseCap legCloseCapVal
  by_cases h0 : raw = 0
  · exact ⟨0, s, congrFun (ite_eq_left (beq_iff_eq.mpr h0)) s, (ite_eq_left h0).symm, .refl _ _, .refl _ _⟩
  rw [ite_eq_right (fun h => h0 (beq_iff_eq.mp h)), ite_eq_right h0]
  by_cases hge : oi ≥ raw
  · exact ⟨rawB, s, congrFun (ite_eq_left hge) s, (ite_eq_left hge).symm, .refl _ _, .refl _ _⟩
  rw [ite_eq_right hge, ite_eq_right hge]
  obtain ⟨q, t, run, hq, -, st, mem, -⟩ := mulDiv64_succeeds_full rawB oi raw s h0 (Nat.lt_of_le_of_lt
    (Nat.div_le_of_le_mul (Nat.mul_comm rawB.toNat raw.toNat ▸ Nat.mul_le_mul_left _ (Nat.le_of_lt
      (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hge))))) rawB.toNat_lt) room
  exact ⟨q, t, run, ofNat_of hq, st, memStackOr_false_of_stack mem⟩
/-- `#237` algebra: a positive 0-cap residual (`floor((rLeg - red) * oi' / (rMkt - red)) = 0`) satisfies
    `oi' ≤ rMkt - rLeg`, so auto-sweeping the dead residual always preserves `oi' ≤ rMkt'`. -/
theorem sweep_preserves_oi_le_raw (rLeg red oi' rMkt : UInt64) (hred : red ≤ rLeg) (hle : rLeg ≤ rMkt)
    (hpos : rLeg - red > 0) (hcap : legCloseCapVal (rLeg - red) oi' (rMkt - red) = 0) :
    oi' ≤ rMkt - rLeg := by
  have hrm : (rMkt - red).toNat = rMkt.toNat - red.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hred hle)
  have hrl : (rLeg - red).toNat = rLeg.toNat - red.toNat := UInt64.toNat_sub_of_le _ _ hred
  have hposN : 0 < (rLeg - red).toNat := UInt64.lt_iff_toNat_lt.mp hpos
  have hleN : rLeg.toNat ≤ rMkt.toNat := UInt64.le_iff_toNat_le.mp hle
  have hredN : red.toNat ≤ rLeg.toNat := UInt64.le_iff_toNat_le.mp hred
  have hrmNz : rMkt - red ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    have h0z : (0 : UInt64).toNat = 0 := rfl
    omega
  have hnePos : rLeg - red ≠ 0 := by grind
  have hlt : oi' < rMkt - red := by
    by_cases hge : oi' ≥ rMkt - red
    · unfold legCloseCapVal at hcap
      rw [ite_eq_right hrmNz, ite_eq_left hge] at hcap
      exact absurd hcap hnePos
    · exact UInt64.not_le.mp hge
  unfold legCloseCapVal at hcap
  rw [ite_eq_right hrmNz, ite_eq_right (UInt64.not_le.mpr hlt)] at hcap
  have hdiv : (rLeg - red).toNat * oi'.toNat / (rMkt - red).toNat = 0 := by
    have hlt2 : (rLeg - red).toNat * oi'.toNat / (rMkt - red).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_of_le_mul (Nat.mul_comm (rLeg - red).toNat (rMkt - red).toNat ▸
        Nat.mul_le_mul_left (rLeg - red).toNat (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))))
        (rLeg - red).toNat_lt
    have := congrArg UInt64.toNat hcap
    simpa [floorMulDiv, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hlt2] using this
  have hprod : (rLeg - red).toNat * oi'.toNat < (rMkt - red).toNat := by
    by_cases hge : (rMkt - red).toNat ≤ (rLeg - red).toNat * oi'.toNat
    · have h1 : 1 ≤ (rLeg - red).toNat * oi'.toNat / (rMkt - red).toNat :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
    · omega
  apply UInt64.le_iff_toNat_le.mpr
  rw [UInt64.toNat_sub_of_le _ _ hle]
  by_cases ho0 : oi'.toNat = 0
  · omega
  · obtain ⟨a', ha⟩ := Nat.exists_eq_add_of_le' hposN
    obtain ⟨b', hb⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero ho0)
    have hexp : (a' + 1) * (b' + 1) = a' * b' + a' + b' + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hmul : (rLeg - red).toNat + oi'.toNat ≤ (rLeg - red).toNat * oi'.toNat + 1 := by
      rw [ha, hb, hexp]
      omega
    omega
/-- Effective reduction under `#237` auto-sweep: when the opposite leg closes in full and this side's
    positive residual has `legCloseCapVal = 0`, folds the dead residual into `rLeg`. -/
def sweepRed (otherFull : Bool) (rLeg red oi' rMkt : UInt64) : UInt64 :=
  if otherFull && decide (rLeg - red > 0) && (legCloseCapVal (rLeg - red) oi' (rMkt - red) == 0) then rLeg else red
/-- Evaluating one side's `#237` remainder check/sweep when at least one side closes in full. -/
theorem sweepStep_fwd (rLeg red oi' rMkt rOther : UInt64) (K : UInt64 → SolanaM Unit) {s : SvmState}
    (room : StackRoom s 8) (hfull : rLeg - red = 0 ∨ rOther = 0) :
    ∃ s1, StackStep s s1 8 ∧ MemStackOr s s1 (fun _ => False) ∧
      (if (true && decide (rLeg - red > 0)) = true then do
          let cap ← legCloseCap (rLeg - red) oi' (rMkt - red)
          if rOther > 0 then do
            SolanaM.require (decide (cap > 0)) PErr.invalidParams
            let red' ← pure red
            K red'
          else if (cap == 0) = true then do
            let red' ← pure rLeg
            K red'
          else do
            let red' ← pure red
            K red'
        else do
          let red' ← pure red
          K red') s = K (sweepRed (rOther == 0) rLeg red oi' rMkt) s1 := by
  by_cases pos : rLeg - red > 0
  · have hne : rLeg - red ≠ 0 := by grind
    have ho0 : rOther = 0 := hfull.resolve_left hne
    have hnotPos : ¬ rOther > 0 := by
      rw [ho0]
      decide
    obtain ⟨c, s1, runC, rfl, stC, memC⟩ := legCloseCap_fwd (rLeg - red) oi' (rMkt - red) room
    refine ⟨s1, stC, memC, ?_⟩
    rw [ite_eq_left (by simp [pos]), bindRun runC, ite_eq_right hnotPos]
    unfold sweepRed
    by_cases hc : legCloseCapVal (rLeg - red) oi' (rMkt - red) = 0
    · rw [ite_eq_left (beq_iff_eq.mpr hc), ite_eq_left (by simp [ho0, pos, hc])]
      exact bindRun (m := pure rLeg) rfl
    · rw [ite_eq_right (fun h => hc (beq_iff_eq.mp h)), ite_eq_right (by simp [ho0, pos, hc])]
      exact bindRun (m := pure red) rfl
  · refine ⟨s, .refl _ _, .refl _ _, ?_⟩
    rw [ite_eq_right (by simp [pos])]
    unfold sweepRed
    rw [ite_eq_right (by simp [pos])]
    exact bindRun (m := pure red) rfl
theorem sweepRed_le (otherFull : Bool) (rLeg red oi' rMkt : UInt64) (hred : red ≤ rLeg) :
    sweepRed otherFull rLeg red oi' rMkt ≤ rLeg := by
  unfold sweepRed
  split
  · exact UInt64.le_refl _
  · exact hred
theorem sweepRed_inv (otherFull : Bool) (rLeg red oi' rMkt : UInt64) (hred : red ≤ rLeg) (hle : rLeg ≤ rMkt)
    (hinv : oi' ≤ rMkt - red) : oi' ≤ rMkt - sweepRed otherFull rLeg red oi' rMkt := by
  unfold sweepRed
  split
  · rename_i h
    have ⟨⟨_, hpos⟩, hcap⟩ : (otherFull = true ∧ rLeg - red > 0) ∧
        legCloseCapVal (rLeg - red) oi' (rMkt - red) = 0 := by simpa using h
    exact sweep_preserves_oi_le_raw rLeg red oi' rMkt hred hle hpos hcap
  · exact hinv
def bilatSideMkt (M : Market) (qty redL redS : UInt64) : Market :=
  { M with oiLong := M.oiLong - qty, oiShort := M.oiShort - qty, rawBasisLong := M.rawBasisLong - redL,
           rawBasisShort := M.rawBasisShort - redS, adlLong := deriveAdlVal (M.oiLong - qty) (M.rawBasisLong - redL),
           adlShort := deriveAdlVal (M.oiShort - qty) (M.rawBasisShort - redS) }
def bilatMktGen (M : Market) (LL LS : Leg) (qty redL redS : UInt64) : Market :=
  debitMkt (debitMkt (bilatSideMkt M qty redL redS) LL redL) LS redS
/-- **`bilateralReduceCore` `#236`/`#237` full-close liveness + 0-cap auto-sweep:** succeeds with NO `oi = raw`
    or remainder `legCloseCap > 0`, and folds any 0-cap residual on the counterparty directly into `rLeg`! -/
theorem bilateralReduceCore_full_close_fwd {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) (cur qty redL redS : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (room : StackRoom s 112)
    (hOi : qty ≤ M.oiLong ∧ qty ≤ M.oiShort) (hL : 0 < redL ∧ redL ≤ LL.rawBasis ∧ LL.rawBasis ≤ M.rawBasisLong)
    (hS : 0 < redS ∧ redS ≤ LS.rawBasis ∧ LS.rawBasis ≤ M.rawBasisShort)
    (hInv : M.oiLong - qty ≤ M.rawBasisLong - redL ∧ M.oiShort - qty ≤ M.rawBasisShort - redS)
    (full : LL.rawBasis = redL ∨ LS.rawBasis = redS)
    (act : (if LL.rawBasis = sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong
        then 1 else 0) +
      (if LS.rawBasis = sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty) M.rawBasisShort
        then 1 else 0) ≤ M.activeLegs.toNat)
    (fitL : SyncFits (debitLeg LL (sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong))
      (bilatSideMkt M qty (sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong)
        (sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty) M.rawBasisShort)) HL)
    (fitS : SyncFits (debitLeg LS (sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty)
        M.rawBasisShort))
      (bilatSideMkt M qty (sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong)
        (sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty) M.rawBasisShort)) HS) :
    let redL' := sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong
    let redS' := sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty) M.rawBasisShort
    ∃ t, bilateralReduceCore m pL pS iL iS qty redL redS cur true s = .ok () t ∧ StackStep s t 112 ∧
      Duo d m pL pS iL iS s0 t D (bilatMktGen M LL LS qty redL' redS') (refHdr HL (debitLeg LL redL')
        (bilatSideMkt M qty redL' redS')) (refLeg HL (debitLeg LL redL') (bilatSideMkt M qty redL' redS') cur)
        (refHdr HS (debitLeg LS redS') (bilatSideMkt M qty redL' redS'))
        (refLeg HS (debitLeg LS redS') (bilatSideMkt M qty redL' redS') cur) := by
  have f := q.l.leg hiL
  obtain ⟨rfl, rfl, rfl⟩ : Market.read s m = M ∧ Leg.read s _ = LL ∧ Leg.read s _ = LS := ⟨u.rm, u.ll, u.ls⟩
  have hInvL0 := sweepRed_inv ((Leg.read s (legPtrAt pS iS)).rawBasis - redS == 0)
    (Leg.read s (legPtrAt pL iL)).rawBasis redL ((Market.read s m).oiLong - qty) (Market.read s m).rawBasisLong
    hL.2.1 hL.2.2 hInv.1
  have hInvS0 := sweepRed_inv ((Leg.read s (legPtrAt pL iL)).rawBasis - redL == 0)
    (Leg.read s (legPtrAt pS iS)).rawBasis redS ((Market.read s m).oiShort - qty) (Market.read s m).rawBasisShort
    hS.2.1 hS.2.2 hInv.2
  have hfullSub : (Leg.read s (legPtrAt pL iL)).rawBasis - redL = 0 ∨
      (Leg.read s (legPtrAt pS iS)).rawBasis - redS = 0 :=
    full.elim (fun h => .inl (by simp [h])) (fun h => .inr (by simp [h]))
  dsimp only
  refine unitRun ?_
  unfold bilateralReduceCore
  rw [bindRun (m := Market.get_oiLong m) (a := (Market.read s m).oiLong) rfl, bindRun (m := Market.get_oiShort m)
    (a := (Market.read s m).oiShort) rfl, bindRun (m := Market.get_rawBasisLong m) (a := (Market.read s m).rawBasisLong)
    rfl, bindRun (m := Market.get_rawBasisShort m) (a := (Market.read s m).rawBasisShort) rfl, bindRun (require_succeeds
      _ _ s (by simp [hOi.1, hOi.2, hL.1, hS.1, UInt64.le_trans hL.2.1 hL.2.2, UInt64.le_trans hS.2.1 hS.2.2])),
    bindRun (m := Leg.get_rawBasis _) (a := (Leg.read s (legPtrAt pL iL)).rawBasis) rfl, bindRun (m := Leg.get_rawBasis
      _) (a := (Leg.read s (legPtrAt pS iS)).rawBasis) rfl, bindRun (require_succeeds _ _ s (by
        simp [hL.2.1, hL.2.2, hS.2.1, hS.2.2])), bindRun (require_succeeds _ _ s (by simp [hInv.1, hInv.2]))]
  obtain ⟨sA, stA, memA, eqA⟩ := sweepStep_fwd (Leg.read s (legPtrAt pL iL)).rawBasis redL
    ((Market.read s m).oiLong - qty) (Market.read s m).rawBasisLong ((Leg.read s (legPtrAt pS iS)).rawBasis - redS)
    _ (room.mono (by omega)) hfullSub
  rw [eqA]
  have rA := StackStep.room_after (need := 104) (k := 8) room stA
  obtain ⟨sB, stB, memB, eqB⟩ := sweepStep_fwd (Leg.read s (legPtrAt pS iS)).rawBasis redS
    ((Market.read s m).oiShort - qty) (Market.read s m).rawBasisShort ((Leg.read s (legPtrAt pL iL)).rawBasis - redL)
    _ (rA.mono (by omega)) hfullSub.symm
  rw [eqB]
  have rB := StackStep.room_after (need := 96) (k := 8) rA stB
  generalize sweepRed ((Leg.read s (legPtrAt pS iS)).rawBasis - redS == 0) (Leg.read s (legPtrAt pL iL)).rawBasis redL
    ((Market.read s m).oiLong - qty) (Market.read s m).rawBasisLong = rL' at hInvL0 act fitL fitS ⊢
  generalize sweepRed ((Leg.read s (legPtrAt pL iL)).rawBasis - redL == 0) (Leg.read s (legPtrAt pS iS)).rawBasis redS
    ((Market.read s m).oiShort - qty) (Market.read s m).rawBasisShort = rS' at hInvS0 act fitL fitS ⊢
  rw [bindRun (require_succeeds _ _ sB (by simp [hInvL0, hInvS0]))]
  obtain ⟨_, s1, runL, rfl, stL, memL⟩ := deriveAdl_fwd ((Market.read s m).oiLong - qty)
    ((Market.read s m).rawBasisLong - rL') (rB.mono (by omega))
  have r1 := StackStep.room_after (need := 88) (k := 8) rB stL
  obtain ⟨_, s2, runS, rfl, stS, memS⟩ := deriveAdl_fwd ((Market.read s m).oiShort - qty)
    ((Market.read s m).rawBasisShort - rS') (r1.mono (by omega))
  rw [bindRun runL, bindRun runS]
  have u2 := (((u.stack q hiL hiS memA).stack q hiL hiS memB).stack q hiL hiS memL).stack q hiL hiS memS
  change ExecOk _ _ _
  obtain ⟨v, sp0, spE, c, room⟩ : ∃ v, s2.stackSp = v ∧ s2.stackSp = v ∧ Ctx s2 s2 d m pL (legPtrAt pL iL) D _ HL _ ∧
    StackRoom s2 80 := ⟨_, rfl, rfl, u2.cl, StackStep.room_after (need := 80) (k := 8) r1 stS⟩
  repeat kt
  obtain ⟨t1, run1, st1, c1⟩ := debitLegRaw_fwd q.l hiL cur rL' c (room.mono (by omega))
    (fun z => Nat.le_trans (by simp [z]) act) fitL
  have u3 := u2.onL q hiL hiS c1
  obtain ⟨t2, run2, st2, c2⟩ := debitLegRaw_fwd q.s hiS cur rS' u3.cs (StackStep.room_after (need := 40) (k := 40)
    room st1) (fun z => by
      rw [ite_eq_left z] at act
      show 1 ≤ ((Market.read s m).activeLegs - (if (Leg.read s (legPtrAt pL iL)).rawBasis = rL' then 1 else 0)).toNat
      split
      · rw [ite_eq_left ‹_›] at act
        rw [UInt64.toNat_sub_of_le _ 1 (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) act))]
        exact Nat.le_sub_of_add_le act
      · rw [UInt64.sub_zero]
        exact Nat.le_trans (Nat.le_add_left _ _) act) fitS
  exact ExecOk.bind_of_eq run1 ⟨(), t2, run2, stA.trans (stB.trans (stL.trans (stS.trans
    (stepFrom (sp0.trans spE.symm) (st1.trans st2))))), u3.onS q hiL hiS c2⟩
/-- **`#237` auto-sweep corollary:** when long closes in full (`LL.rawBasis = redL`) and short's positive residual
    has `legCloseCap = 0`, `bilateralReduceCore ... true` clears short to `rawBasis = 0, side = SIDE_FLAT,
    lockedMm = 0` and writes `M.rawBasisShort = M.rawBasisShort - LS.rawBasis` in the same instruction. -/
theorem bilateralReduceCore_full_close_sweeps_zero_cap {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS)
    (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (cur qty redL redS : UInt64) {s0 s : SvmState} {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (room : StackRoom s 112)
    (hOi : qty ≤ M.oiLong ∧ qty ≤ M.oiShort) (hL : 0 < redL ∧ LL.rawBasis = redL ∧ LL.rawBasis ≤ M.rawBasisLong)
    (hS : 0 < redS ∧ redS < LS.rawBasis ∧ LS.rawBasis ≤ M.rawBasisShort)
    (hInv : M.oiLong - qty ≤ M.rawBasisLong - redL ∧ M.oiShort - qty ≤ M.rawBasisShort - redS)
    (hCap0 : legCloseCapVal (LS.rawBasis - redS) (M.oiShort - qty) (M.rawBasisShort - redS) = 0)
    (act : 2 ≤ M.activeLegs.toNat)
    (fitL : SyncFits (debitLeg LL redL) (bilatSideMkt M qty redL LS.rawBasis) HL)
    (fitS : SyncFits (debitLeg LS LS.rawBasis) (bilatSideMkt M qty redL LS.rawBasis) HS) :
    ∃ t, bilateralReduceCore m pL pS iL iS qty redL redS cur true s = .ok () t ∧ StackStep s t 112 ∧
      (Market.read t m).oiShort = M.oiShort - qty ∧
      (Market.read t m).rawBasisShort = M.rawBasisShort - LS.rawBasis ∧
      (Leg.read t (legPtrAt pL iL)).rawBasis = 0 ∧ (Leg.read t (legPtrAt pL iL)).side = SIDE_FLAT ∧
      (Leg.read t (legPtrAt pS iS)).rawBasis = 0 ∧ (Leg.read t (legPtrAt pS iS)).side = SIDE_FLAT ∧
      (Leg.read t (legPtrAt pS iS)).lockedMm = 0 := by
  have hSpos : LS.rawBasis - redS > 0 := by grind
  have hredL' : sweepRed (LS.rawBasis - redS == 0) LL.rawBasis redL (M.oiLong - qty) M.rawBasisLong = redL := by
    unfold sweepRed
    simp [hL.2.1]
  have hredS' : sweepRed (LL.rawBasis - redL == 0) LS.rawBasis redS (M.oiShort - qty) M.rawBasisShort =
      LS.rawBasis := by
    unfold sweepRed
    simp [hL.2.1, hSpos, hCap0]
  obtain ⟨t, run, st, uPost⟩ := bilateralReduceCore_full_close_fwd q hiL hiS cur qty redL redS u room hOi
    ⟨hL.1, hL.2.1 ▸ UInt64.le_refl _, hL.2.2⟩ ⟨hS.1, UInt64.le_of_lt hS.2.1, hS.2.2⟩ hInv (.inl hL.2.1)
    (by
      rw [hredL', hredS']
      simp [hL.2.1, act])
    (by
      rw [hredL', hredS']
      exact fitL)
    (by
      rw [hredL', hredS']
      exact fitS)
  rw [hredL', hredS'] at uPost
  refine ⟨t, run, st, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [uPost.rm, bilatMktGen, debitMkt, bilatSideMkt]
  · simp [uPost.rm, bilatMktGen, debitMkt, bilatSideMkt]
  · simp [uPost.ll, refLeg, syncLeg, debitLeg, hL.2.1]
  · simp [uPost.ll, refLeg, syncLeg, debitLeg, hL.2.1]
  · simp [uPost.ls, refLeg, syncLeg, debitLeg]
  · simp [uPost.ls, refLeg, syncLeg, debitLeg]
  · simp only [uPost.ls, refLeg, syncLeg, debitLeg, marginOf, newMarginNat, effNat, marginAdlFloorNat, lockRebal]
    grind
/-- Concrete `#236`/`#237` witness `(4,4,1)` vs `(4,6,3)` at `qty = 1`: `redL=1, redS=2, legCloseCap 1 3 4 = 0`,
    succeeds AND auto-sweeps short to `M.oiShort = 3, M.rawBasisShort = 3, LS.rawBasis = 0, LS.side = SIDE_FLAT`. -/
theorem witness_236_adl_full_close {d m pL pS iL iS : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) (cur : UInt64) {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader}
    {LL LS : Leg} (u : Duo d m pL pS iL iS s0 s D M HL LL HS LS) (room : StackRoom s 112)
    (hM : M.oiLong = 4 ∧ M.oiShort = 4 ∧ M.rawBasisLong = 4 ∧ M.rawBasisShort = 6 ∧ 2 ≤ M.activeLegs.toNat)
    (hLL : LL.rawBasis = 1) (hLS : LS.rawBasis = 3) (fitL : SyncFits (debitLeg LL 1) (bilatSideMkt M 1 1 3) HL)
    (fitS : SyncFits (debitLeg LS 3) (bilatSideMkt M 1 1 3) HS) :
    sideCapAndRedU64 4 4 1 1 s = .ok 1 s ∧ (∃ tS, sideCapAndRedU64 4 6 3 1 s = .ok 2 tS) ∧
    (∃ tC, legCloseCap 1 3 4 s = .ok 0 tC) ∧
    (∃ t, bilateralReduceCore m pL pS iL iS 1 1 2 cur true s = .ok () t ∧ StackStep s t 112 ∧
      (Market.read t m).oiShort = 3 ∧ (Market.read t m).rawBasisShort = 3 ∧
      (Leg.read t (legPtrAt pL iL)).rawBasis = 0 ∧ (Leg.read t (legPtrAt pS iS)).rawBasis = 0 ∧
      (Leg.read t (legPtrAt pS iS)).side = SIDE_FLAT ∧ (Leg.read t (legPtrAt pS iS)).lockedMm = 0) := by
  have hCap0 : legCloseCapVal (LS.rawBasis - 2) (M.oiShort - 1) (M.rawBasisShort - 2) = 0 := by
    rw [hLS, hM.2.1, hM.2.2.2.1]
    decide
  refine ⟨sideCapAndRed_fwd 4 1 1 s (by decide) (by decide) (by decide), ?_, ?_, ?_⟩
  · obtain ⟨q1, s1, r1, hq1, -, st1, -⟩ := mulDiv64_succeeds_full 3 4 6 s (by decide) (by decide) (room.mono (by omega))
    obtain ⟨q2, s2, r2, hq2, -⟩ := mulDiv64Ceil_succeeds_full 1 6 4 s1 (by decide) (by decide)
      (StackStep.room_after (need := 8) (k := 8) (room.mono (by omega)) st1)
    obtain ⟨rfl, rfl⟩ : q1 = 2 ∧ q2 = 2 := ⟨ofNat_of hq1, ofNat_of hq2⟩
    have hred : proportionalRawRedU64 1 3 6 4 s1 = .ok 2 s2 := by
      unfold proportionalRawRedU64
      rw [ite_eq_right (by decide), ite_eq_right (by decide), bindRun r2]
      rfl
    refine ⟨s2, by
      unfold sideCapAndRedU64
      rw [bindRun (require_succeeds _ _ s (by decide)), ite_eq_right (by decide), bindRun r1]
      dsimp only
      rw [bindRun (m := pure _) rfl, bindRun (require_succeeds _ _ s1 (by decide)), bindRun hred,
        bindRun (require_succeeds _ _ s2 (by decide))]
      rfl⟩
  · obtain ⟨q0, t0, r0, hq0, -⟩ := mulDiv64_succeeds_full 1 3 4 s (by decide) (by decide) (room.mono (by omega))
    obtain rfl : q0 = 0 := ofNat_of hq0
    exact ⟨t0, r0⟩
  · obtain ⟨t, run, st, hoi, hraw, hll0, -, hls0, hsflat, hslock⟩ :=
      bilateralReduceCore_full_close_sweeps_zero_cap q hiL hiS cur 1 1 2 u room
        (by simp [hM.1, hM.2.1]) ⟨by decide, hLL, by simp [hLL, hM.2.2.1]⟩
        ⟨by decide, by simp [hLS], by simp [hLS, hM.2.2.2.1]⟩
        (by simp [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1]) hCap0 hM.2.2.2.2 (hLS ▸ fitL) (hLS ▸ fitS)
    exact ⟨t, run, st, by simp [hoi, hM.2.1], by simp [hraw, hLS, hM.2.2.2.1], hll0, hls0, hsflat, hslock⟩

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
