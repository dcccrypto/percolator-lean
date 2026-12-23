import Percolator.Verify.AbstractVaultOpenMargin
import LeanSVM.Verify.Hygiene
/-! # Open-Portfolio Freshness Loop & Market Trail Lookup (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenFresh
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open LeanSVM.Verify.DispatchFrameTactic Percolator.Verify.TypedWithdrawOpenMultiLeg
open Percolator.Verify.TypedCoreCpiDischarge Percolator.Verify.TypedVaultWithdrawFull Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto Percolator.Verify.AbstractVaultOpenMargin

/-- Per-leg trailing freshness facts required by `checkAllLegsFreshLoop`. -/
def LiveTrailFacts (p progId trailStart trailCnt slot : UInt64) (t : SvmState) : Prop :=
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

/-- Constructive discharge of `Core.Kernels.checkAllLegsFreshLoop` from `LiveTrailFacts`. -/
theorem freshLoop_multi {p ctx progId trailStart trailCnt slot : UInt64} {s : SvmState}
    (hTrailCnt : trailCnt > 0)
    (c0 : s.readU64 (ctx + 0) = progId) (c16 : s.readU64 (ctx + 16) = 0)
    (c24 : s.readU64 (ctx + 24) = trailStart) (c32 : s.readU64 (ctx + 32) = trailCnt)
    (hFc : ctx ≠ 0) (hCtx : ctx = s.stackSp) (hCtxHi : ctx.toNat + 40 < 2 ^ 64)
    (room : StackRoom s 832)
    (span : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size)
    (hLeg : ∀ t : SvmState, (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → t.mem x = s.mem x) →
      LiveTrailFacts p progId trailStart trailCnt slot t) :
    ∃ t, Core.Kernels.checkAllLegsFreshLoop p ctx slot 0 true s = .ok () t ∧
      AccountFrameAuto.StepFrame (fun _ => False) 320 s t ∧ CpiEnv t = CpiEnv s := by
  suffices go : ∀ (j : UInt64) (t : SvmState),
      AccountFrameAuto.StepFrame (fun _ => False) (40 * j.toNat) s t → CpiEnv t = CpiEnv s →
      ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot j true t = .ok () u ∧
        AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ CpiEnv u = CpiEnv s by
    simpa using go 0 s (AccountFrameAuto.StepFrame.refl _ _ _) rfl
  intro j
  induction j using Core.Kernels.checkAllLegsFreshLoop.induct p with
  | case1 j hj =>
    intro t fr he
    refine ⟨t, ?_, fr.mono (by simp) (by omega), he⟩
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_left hj]
    rfl
  | case2 j hj next =>
    intro t fr he
    have hj8 : j.toNat < 8 := Nat.lt_of_not_le fun e => hj (UInt64.le_iff_toNat_le.mpr e)
    have hn : (j + 1).toNat = j.toNat + 1 := by
      rw [UInt64.toNat_add]
      change (j.toNat + 1) % 2 ^ 64 = j.toNat + 1
      omega
    have high (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : t.mem x = s.mem x :=
      fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans room.2 hx), id⟩)
    have rd (o : UInt64) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
      have nw : (ctx + o).toNat = ctx.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx =>
        fr.mem x (not_or.mpr ⟨Nat.not_lt.mpr (by
          have := hx.1
          rw [nw, hCtx] at this
          omega), id⟩)
    have roomT : StackRoom t 40 :=
      ⟨by
        have := fr.stack.1
        have := room.1
        omega, Nat.le_trans fr.stack.2 room.2⟩
    have finish (v : SvmState) (fv : AccountFrameAuto.StepFrame (fun _ => False) 40 t v) (ev : CpiEnv v = CpiEnv t) :
        ∃ u, Core.Kernels.checkAllLegsFreshLoop p ctx slot (j + 1) true v = .ok () u ∧
          AccountFrameAuto.StepFrame (fun _ => False) (40 * max j.toNat 8) s u ∧ CpiEnv u = CpiEnv s := by
      obtain ⟨u, runNext, fu, eu⟩ := next v ((fr.trans_same fv).mono (fun _ h => h) (by
        rw [hn]
        omega)) (ev.trans he)
      exact ⟨u, runNext, (by
        rw [hn]
        omega : 40 * max (j + 1).toNat 8 = 40 * max j.toNat 8) ▸ fu, eu⟩
    have skip := finish t (AccountFrameAuto.StepFrame.refl _ _ _) rfl
    rw [Core.Kernels.checkAllLegsFreshLoop, dite_eq_right hj]
    rcases hLeg t high j hj8 with hFlat | hFlat | ⟨mkt, M, hFind, hmNe, hM, hKey, hOwn, hSz, hMag,
      hAct, hSide, hFresh, hBk, hLock, hCm, hCi, hK, hOra, hRaw, hFits, hAge, _⟩
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      change t.readU8 _ = 0 at hFlat
      rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
      exact run
    · obtain ⟨u, run, fu, eu⟩ := skip
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
      by_cases hA : (t.readU8 (Core.Kernels.legPtrAt p j + Leg.activeOff) != 0) = true
      · rw [ite_eq_left hA]
        refine bind_step rfl ?_
        change t.readU8 _ = SIDE_FLAT at hFlat
        rw [ite_eq_right (fun e => bne_iff_ne.mp e hFlat)]
        exact run
      · rw [ite_eq_right hA]
        exact run
    · obtain ⟨v, against, _⟩ := liveAgainst_exists (p := p) (span j hj8) hOwn hSz (hM ▸ hMag) hSide hRaw hBk
        (by simpa [hM] using hK)
        (by rw [hM]
            exact (Bool.or_eq_true _ _).mpr (hOra.imp bne_iff_ne.mpr beq_iff_eq.mpr))
        (by simpa [hM] using hCm) (by simpa [hM] using hFits) roomT (by simpa [hM] using hCi)
        (hM ▸ fun _ => hAge)
      have verify : Core.Kernels.verifyLegMktFresh p (Core.Kernels.legPtrAt p j) ctx slot true t = .ok () v := by
        unfold Core.Kernels.verifyLegMktFresh Core.Kernels.FreshCtx.get_progId
          Core.Kernels.FreshCtx.get_mktArr Core.Kernels.FreshCtx.get_nArr
          Core.Kernels.FreshCtx.get_trailStart Core.Kernels.FreshCtx.get_trailCnt
        refine bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl (bind_step rfl ?_))))
        rw [(rd 0 (by decide)).trans c0, (rd 16 (by decide)).trans c16,
          (rd 24 (by decide)).trans c24, (rd 32 (by decide)).trans c32]
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) > 0))]
        refine bind_step (a := (0 : UInt64)) rfl ?_
        dsimp only
        rw [ite_eq_right (by decide : ¬ ((0 : UInt64) != 0) = true), ite_eq_left hTrailCnt]
        exact bind_step hFind (bind_step (guard (bne_iff_ne.mpr hmNe)) against)
      obtain ⟨u, run, fu, eu⟩ := finish v (liveFrame roomT against) (liveEnv _ _ _ _ _ t () v against)
      refine ⟨u, bind_step rfl ?_, fu, eu⟩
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

/-- Resolve a present market by key, independent of its position in the trailing accounts. -/
theorem findMktInTrailLoop_exists {s : SvmState} {cur key count : UInt64}
    (mkts : List AccountView) (hc : TrailCursors cur mkts s) (hlen : count.toNat = mkts.length)
    (nd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (present : ∃ m ∈ mkts, accKey s m = readPubkey s key) :
    ∃ m ∈ mkts, accKey s m = readPubkey s key ∧
      Core.Kernels.findMktInTrailLoop cur key count s = .ok m s := by
  induction mkts generalizing cur count with
  | nil =>
    obtain ⟨m, hm, _⟩ := present
    simp at hm
  | cons m rest ih =>
    have positive : count > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      rw [hlen]
      simp)
    have curEq : cur = m := by
      cases rest
      · exact hc
      · exact hc.1
    subst cur
    by_cases eq : accKey s m = readPubkey s key
    · refine ⟨m, by simp, eq, ?_⟩
      rw [Core.Kernels.findMktInTrailLoop, dite_eq_left positive]
      refine bind_step (a := s.readU8 m) rfl ?_
      rw [nd m (by simp), ite_eq_left (by rfl)]
      exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true eq).symm, rfl⟩) rfl
    · cases rest with
      | nil =>
        obtain ⟨x, hx, he⟩ := present
        exact False.elim (eq ((List.mem_singleton.mp hx) ▸ he))
      | cons m' rest =>
        have sub : (count - 1).toNat = (m' :: rest).length := by
          have one : (1 : UInt64).toNat = 1 := rfl
          rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (by
            rw [hlen, one]
            simp)), hlen, one]
          simp
        have tailPresent : ∃ x ∈ m' :: rest, accKey s x = readPubkey s key := by
          obtain ⟨x, hx, he⟩ := present
          exact ⟨x, (List.mem_cons.mp hx).resolve_left (fun r => eq (r ▸ he)), he⟩
        obtain ⟨x, hx, he, run⟩ := ih hc.2.2 sub (fun x hx => nd x (List.mem_cons_of_mem _ hx)) tailPresent
        refine ⟨x, List.mem_cons_of_mem _ hx, he, ?_⟩
        rw [Core.Kernels.findMktInTrailLoop, dite_eq_left positive]
        refine bind_step (a := s.readU8 m) rfl ?_
        rw [nd m (by simp), ite_eq_left (by rfl)]
        exact bind_step ((pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false eq).symm, rfl⟩) (bind_step hc.2.1 run)

/-- Read-level live-leg conditions. Core recomputes both MM and IM. -/
def OpenLegFacts (p progId slot : Ptr) (mkts : List AccountView) (s : SvmState) : Prop :=
  ∀ j : UInt64, j.toNat < 8 →
    let L := Leg.read s (Core.Kernels.legPtrAt p j)
    L.active = 0 ∨ L.side = SIDE_FLAT ∨
    ∃ m ∈ mkts,
      let M := Market.read s (AccountView.dataPtr m)
      m ≠ 0 ∧ accKey s m = L.market ∧ accOwner s m = readPubkey s progId ∧
      s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧ M.magic = MAGIC_MARKET ∧
      L.active ≠ 0 ∧ L.side ≠ SIDE_FLAT ∧ L.lastRefreshSlot = slot ∧ L.bankruptMark = 0 ∧
      L.cachedMm.toNat ≤ L.lockedMm.toNat ∧ L.cachedMm.toNat = newMarginNat L M M.mmBps ∧
      L.cachedIm.toNat = newMarginNat L M M.imBps ∧
      L.entryK = (if L.side = SIDE_LONG then M.kLong else M.kShort) ∧
      (M.lastOracleSlot ≠ slot ∨ L.postOracle = 1) ∧ 0 < L.rawBasis.toNat ∧ LiveMarginFits L M ∧
      (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness ∧
      M.status = STATUS_ACTIVE

/-- Lift `OpenLegFacts` to `LiveTrailFacts` using positional market resolution. -/
theorem liveTrailFacts_of_openLegFacts {p progId cur count slot : Ptr} {s : SvmState}
    {mkts : List AccountView} (hc : TrailCursors cur mkts s) (hlen : count.toNat = mkts.length)
    (nd : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker)
    (keys : ∀ x ∈ mkts, ∀ y ∈ mkts, accKey s x = accKey s y → x = y)
    (facts : OpenLegFacts p progId slot mkts s) : LiveTrailFacts p progId cur count slot s := by
  intro j hj
  rcases facts j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · obtain ⟨found, hfound, foundKey, run⟩ := findMktInTrailLoop_exists mkts hc hlen nd ⟨m, hm, key⟩
    have same : found = m := keys found hfound m hm (foundKey.trans key.symm)
    subst found
    exact Or.inr (Or.inr ⟨m, Market.read s (AccountView.dataPtr m), run, ne, rfl, key, own, sz, mag, rest⟩)

/-- Account data and key premises for Core freshness, before its clock/context stack writes. -/
structure OpenPortfolioFresh (p progId start count slot : Ptr) (mkts : List AccountView)
    (s : SvmState) : Prop where
  nonempty : count > 0
  countEq : count.toNat = mkts.length
  cursors : TrailCursors start mkts s
  headers : ∀ m ∈ mkts, inAccMem m 88
  markets : ∀ m ∈ mkts, SpanValid (AccountView.dataPtr m) Market.size
  legs : ∀ j : UInt64, j.toNat < 8 → SpanValid (Core.Kernels.legPtrAt p j) Leg.size
  program : inAccMem progId 32
  nondup : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  keys : ∀ x ∈ mkts, ∀ y ∈ mkts, accKey s x = accKey s y → x = y
  fresh : OpenLegFacts p progId slot mkts s

/-- Stack-only memory framing preserves `OpenPortfolioFresh`. -/
theorem OpenPortfolioFresh.frame {p progId start count slot : Ptr} {mkts : List AccountView}
    {s t : SvmState} (h : OpenPortfolioFresh p progId start count slot mkts s)
    (fr : MemStackOr s t (fun _ => False)) : OpenPortfolioFresh p progId start count slot mkts t := by
  have hdr (m : AccountView) (hm : m ∈ mkts) : CpiBufAuto.HdrEq s t m :=
    CpiBufAuto.HdrEq.of_avoids fr (h.headers m hm) (fun _ _ bad => bad)
  have prog : readPubkey t progId = readPubkey s progId :=
    CpiBufAuto.readPubkey_outside_writes fr h.program (fun _ _ bad => bad)
  refine ⟨h.nonempty, h.countEq, h.cursors.mem_frame fr mkts h.headers (fun _ _ _ _ bad => bad),
    h.headers, h.markets, h.legs, h.program, fun m hm => (CpiBufAuto.readU8_outside_writes fr
      ⟨(h.headers m hm).1, by
        have := (h.headers m hm).2
        omega⟩ (fun _ _ bad => bad)).trans (h.nondup m hm),
    fun x hx y hy eq => h.keys x hx y hy (by rwa [← (hdr x hx).key, ← (hdr y hy).key]), fun j hj => ?_⟩
  have le : Leg.read t (Core.Kernels.legPtrAt p j) = Leg.read s (Core.Kernels.legPtrAt p j) :=
    Leg.read_eq_of_memStackOr (h.legs j hj) fr (fun _ _ bad => bad)
  dsimp only
  rw [le]
  rcases h.fresh j hj with inactive | flat | ⟨m, hm, ne, key, own, sz, mag, rest⟩
  · exact Or.inl inactive
  · exact Or.inr (Or.inl flat)
  · have me := Market.read_eq_of_memStackOr (h.markets m hm) fr (fun _ _ bad => bad)
    refine Or.inr (Or.inr ⟨m, hm, ?_⟩)
    rw [me, (hdr m hm).key, (hdr m hm).owner, (hdr m hm).dataLen, prog]
    exact ⟨ne, key, own, sz, mag, rest⟩

end Percolator.Verify.AbstractVaultOpenFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenFresh."
