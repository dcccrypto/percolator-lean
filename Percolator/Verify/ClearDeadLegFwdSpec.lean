import Percolator.Verify.ClearDeadLegDslSpec
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Verify.ClearDeadLegFwdSpec

Compact (`< 180L`), kernel-pure forward execution leaf for `Core.Impl.clearDeadLegCloseHandler`
(Op 13 `IxOp.clearDeadLeg`) when the dead side has zero open interest (`oi = 0`), used by
`PromiseCoreCranksFwd.lean`.
-/
namespace Percolator.Verify.ClearDeadLegFwdSpec

open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslBranch LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.SymExec LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.ClearDeadLegDslSpec

private theorem bind_eq {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β}
    {s s1 s2 : SvmState} (h1 : m s = .ok a s1) (h2 : f a s1 = .ok b s2) :
    (m >>= f) s = .ok b s2 :=
  (bind_ok_iff ..).mpr ⟨a, s1, h1, h2⟩

/-- Forward execution of `Core.Impl.clearDeadLegCloseHandler` when the leg's side has zero open
    interest (`oi = 0`), `L.rawBasis ≤ raw`, and `1 ≤ M.activeLegs`. -/
theorem clearDeadLegClose_fwd {mkt pfl : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    {st : UInt8} {s0 s : SvmState} {d slotIdx : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hi : slotIdx.toNat < 8)
    (hFind : findLegLoop pfl.dataPtr M.marketId 0 s = .ok slotIdx s)
    (f : Frame d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx))
    (c : Ctx s0 s d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx) D M H L)
    (room : MathSpecs.StackRoom s 16)
    (hOi0 : (if L.side = SIDE_LONG then M.oiLong else M.oiShort) = 0)
    (hRawLe : L.rawBasis ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort))
    (hActLe : 1 ≤ M.activeLegs) :
    ∃ sMid : SvmState,
      clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64) ⟨slot2 mkt pfl, ix, pid⟩ s = .ok () sMid ∧
      MathSpecs.StackStep s sMid 16 ∧
      Ctx s0 sMid d mkt.dataPtr pfl.dataPtr (legPtrAt pfl.dataPtr slotIdx) D
        (if L.side = SIDE_LONG then
          { M with oiLong := 0, rawBasisLong := M.rawBasisLong - L.rawBasis,
                   adlLong := if M.rawBasisLong - L.rawBasis = 0 then ADL_ONE else 0,
                   activeLegs := M.activeLegs - 1 }
         else
          { M with oiShort := 0, rawBasisShort := M.rawBasisShort - L.rawBasis,
                   adlShort := if M.rawBasisShort - L.rawBasis = 0 then ADL_ONE else 0,
                   activeLegs := M.activeLegs - 1 })
        H { L with side := SIDE_FLAT, rawBasis := 0 } := by
  have hReq0 : SolanaM.require (ix.len >= 0) Err.invalidInstructionData s = .ok () s := by
    simp [SolanaM.require, UInt64.zero_le, SolanaM.pure]
  let cur : Query.Cursor (Fin 2) := ⟨slot2 mkt pfl, ix, pid⟩
  let raw0 := if (L.side == SIDE_LONG) = true then M.rawBasisLong else M.rawBasisShort
  have hOi0' : (if (L.side == SIDE_LONG) = true then M.oiLong else M.oiShort) = 0 := by
    by_cases hL : L.side = SIDE_LONG
    · simpa [hL] using hOi0
    · simpa [hL] using hOi0
  have hRawLe' : L.rawBasis ≤ raw0 := by
    dsimp only [raw0]
    by_cases hL : L.side = SIDE_LONG
    · simpa [hL] using hRawLe
    · simpa [hL] using hRawLe
  have hRd : (guardedRead (l := 0) [] PErr.aliasedAccounts [] clearDeadLegCloseHandler.read).run cur s =
      .ok ((L.side == SIDE_LONG, slotIdx * Leg.size, s.readU64 (legPtrAt pfl.dataPtr slotIdx), L.rawBasis),
           (0, raw0, M.activeLegs)) s := by
    change clearDeadLegCloseHandler.read.run cur s = _
    dsimp only [clearDeadLegCloseHandler]
    have hMid : (Query.word (l := 0) 0 Market.marketIdOff).run cur s = .ok M.marketId s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, SvmStep.ok.injEq, and_true]
      exact congrArg Market.marketId c.rm
    refine bind_eq hMid ?_
    refine bind_eq ((findLegIdx2_run_iff M.marketId cur s slotIdx s).mpr ⟨rfl, hi, hFind⟩) ?_
    have hSide : (Query.byte (l := 0) 1 (slotIdx * Leg.size + (PflOff.headerSize + Leg.sideOff))).run cur s =
        .ok L.side s := by
      simp only [Query.byte, loadU8, rawLoadU8, cur, slot2, leg_ptr_eq2, SvmStep.ok.injEq, and_true]
      exact congrArg Leg.side c.rl
    refine bind_eq hSide ?_
    have hW0 : (Query.word (l := 0) 1 (slotIdx * Leg.size + (PflOff.headerSize + Leg.activeOff))).run cur s =
        .ok (s.readU64 (legPtrAt pfl.dataPtr slotIdx)) s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, SvmStep.ok.injEq, and_true]
      rw [leg_ptr_eq2, show Leg.activeOff = 0 from rfl, UInt64.add_zero]
    refine bind_eq hW0 ?_
    have hRawB : (Query.word (l := 0) 1 (slotIdx * Leg.size + (PflOff.headerSize + Leg.rawBasisOff))).run cur s =
        .ok L.rawBasis s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, leg_ptr_eq2, SvmStep.ok.injEq, and_true]
      exact congrArg Leg.rawBasis c.rl
    refine bind_eq hRawB ?_
    have hOi : (Query.word (l := 0) 0
        (if (L.side == SIDE_LONG) = true then Market.oiLongOff else Market.oiShortOff)).run cur s = .ok 0 s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, SvmStep.ok.injEq, and_true]
      rw [← hOi0']
      cases hSL : (L.side == SIDE_LONG)
      · exact congrArg Market.oiShort c.rm
      · exact congrArg Market.oiLong c.rm
    refine bind_eq hOi ?_
    have hRaw : (Query.word (l := 0) 0
        (if (L.side == SIDE_LONG) = true then Market.rawBasisLongOff else Market.rawBasisShortOff)).run cur s =
        .ok raw0 s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, SvmStep.ok.injEq, and_true]
      dsimp only [raw0]
      cases hSL : (L.side == SIDE_LONG)
      · exact congrArg Market.rawBasisShort c.rm
      · exact congrArg Market.rawBasisLong c.rm
    refine bind_eq hRaw ?_
    have hAl : (Query.word (l := 0) 0 Market.activeLegsOff).run cur s = .ok M.activeLegs s := by
      simp only [Query.word, loadU64, rawLoadU64, cur, slot2, SvmStep.ok.injEq, and_true]
      exact congrArg Market.activeLegs c.rm
    refine bind_eq hAl rfl
  let isWd := st.toUInt64 == STATUS_WINDDOWN.toUInt64
  let r' := raw0 - L.rawBasis
  have hDivEx : ∃ divV sDiv,
      (if (if !isWd then (raw0 != 0 && (0 : UInt64) < raw0)
           else ((0 : UInt64) != 0 && raw0 != 0 && L.rawBasis != raw0)) = true
       then mulDiv64 L.rawBasis 0 raw0 else SolanaM.pure 0) s = .ok divV sDiv ∧
      divV = 0 ∧ MathSpecs.StackStep s sDiv 8 := by
    by_cases hN : (if !isWd then (raw0 != 0 && (0 : UInt64) < raw0)
        else ((0 : UInt64) != 0 && raw0 != 0 && L.rawBasis != raw0)) = true
    · rw [ite_eq_left hN]
      have hRNe : raw0 ≠ 0 := by
        by_cases hW : isWd = true
        · simp [hW] at hN
        · simp only [hW, Bool.not_false, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hN
          exact hN.1
      obtain ⟨q, sDiv, hMul, hq, -, hSp, -, -⟩ :=
        MathSpecs.mulDiv64_succeeds_full L.rawBasis 0 raw0 s hRNe (by simp [MathSpecs.floorMulDiv])
          (room.mono (by omega))
      exact ⟨q, sDiv, hMul, UInt64.toNat_inj.mp (by simpa [MathSpecs.floorMulDiv] using hq), hSp⟩
    · rw [ite_eq_right hN]
      exact ⟨0, s, rfl, rfl, MathSpecs.StackStep.refl _ _⟩
  obtain ⟨divV, sDiv, hDiv, rfl, hSpDiv⟩ := hDivEx
  have roomDiv : MathSpecs.StackRoom sDiv 8 := MathSpecs.StackStep.room_after room hSpDiv
  have hAdlEx : ∃ adl' sAdl,
      (if (r' == 0 || r' <= 0) = true then SolanaM.pure ADL_ONE else mulDiv64 ADL_ONE 0 r') sDiv = .ok adl' sAdl := by
    by_cases hC : (r' == 0 || r' <= 0) = true
    · rw [ite_eq_left hC]
      exact ⟨ADL_ONE, sDiv, rfl⟩
    · rw [ite_eq_right hC]
      have hRNe : r' ≠ 0 := fun h0 => hC (by simp [h0])
      obtain ⟨q, sAdl, hMul, -⟩ :=
        MathSpecs.mulDiv64_succeeds_full ADL_ONE 0 r' sDiv hRNe (by simp [MathSpecs.floorMulDiv]) roomDiv
      exact ⟨q, sAdl, hMul⟩
  obtain ⟨adl', sAdl, hAdl⟩ := hAdlEx
  let w0' := (s.readU64 (legPtrAt pfl.dataPtr slotIdx) &&& ~~~((0xFF : UInt64) <<< (Leg.sideOff * 8))) |||
    (SIDE_FLAT.toUInt64 <<< (Leg.sideOff * 8))
  have hComp : (clearCloseCompute
      ((L.side == SIDE_LONG, slotIdx * Leg.size, s.readU64 (legPtrAt pfl.dataPtr slotIdx), L.rawBasis),
       (0, raw0, M.activeLegs)) st.toUInt64).run s = .ok (0, r', adl', M.activeLegs - 1, w0') sAdl := by
    change ((if (if !isWd then (raw0 != 0 && (0 : UInt64) < raw0)
          else ((0 : UInt64) != 0 && raw0 != 0 && L.rawBasis != raw0)) = true
        then mulDiv64 L.rawBasis 0 raw0 else SolanaM.pure 0) >>= fun divV =>
      let cap := if raw0 == 0 then 0 else if (0 : UInt64) >= raw0 then L.rawBasis else divV
      SolanaM.require (isWd || (0 : UInt64) == 0 || cap == 0) PErr.nonzeroOi >>= fun _ =>
      checkedSub64 raw0 L.rawBasis >>= fun r1 =>
      let oiRed := if (0 : UInt64) == 0 || raw0 == 0 then 0 else if L.rawBasis == raw0 then 0 else divV
      checkedSub64 0 (if isWd then oiRed else 0) >>= fun oi1 =>
      (if (r1 == 0 || r1 <= oi1) = true then SolanaM.pure ADL_ONE else mulDiv64 ADL_ONE oi1 r1) >>= fun adl1 =>
      checkedSub64 M.activeLegs 1 >>= fun al1 =>
      SolanaM.pure (oi1, r1, adl1, al1, w0')) s = _
    refine bind_eq hDiv ?_
    have hReqNz : SolanaM.require (isWd || (0 : UInt64) == 0 ||
        (if raw0 == 0 then 0 else if (0 : UInt64) >= raw0 then L.rawBasis else 0) == 0)
        PErr.nonzeroOi sDiv = .ok () sDiv := by
      simp [SolanaM.require, SolanaM.pure]
    refine bind_eq hReqNz ?_
    have hSubR' : (checkedSub64 raw0 L.rawBasis) sDiv = .ok r' sDiv := by
      unfold checkedSub64
      simp only [SolanaM.require, decide_eq_true hRawLe', ↓reduceIte, Bind.bind, SolanaM.bind,
        Pure.pure, SolanaM.pure]
      rfl
    refine bind_eq hSubR' ?_
    have hSub0 : (checkedSub64 0 (if isWd = true then 0 else 0)) sDiv = .ok 0 sDiv := by
      unfold checkedSub64
      simp only [ite_self, SolanaM.require, show (0 : UInt64) ≥ 0 by decide,
        Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, UInt64.sub_zero]
      rfl
    refine bind_eq (by simpa using hSub0) ?_
    refine bind_eq hAdl ?_
    have hSubAl : (checkedSub64 M.activeLegs 1) sAdl = .ok (M.activeLegs - 1) sAdl := by
      unfold checkedSub64
      simp only [SolanaM.require, decide_eq_true hActLe, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
    refine bind_eq hSubAl rfl
  have hWrEx : ∀ (ps : Fin 2 → Ptr) (fs : Fin 2 → Contract.Words) (st0 : SvmState),
      ∃ t, wordStoresN 2 ps fs DeclEvent.silent.emit st0 = .ok () t := by
    intro ps fs st0
    have hW : ∀ (p0 : Ptr) (ws : Contract.Words) (tail : SolanaM Unit) (st1 : SvmState),
        (∃ t, tail (Contract.writeWords p0 st1 ws) = .ok () t) → ∃ t, wordStores p0 ws tail st1 = .ok () t := by
      intro p0 ws tail st1 hT
      induction ws generalizing st1 with
      | nil => exact hT
      | cons w rest ihW =>
        dsimp only [wordStores, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
        exact ihW (st1.writeU64 (p0 + w.1) w.2) hT
    exact hW (ps 0) (fs 0) _ st0 (hW (ps 1) (fs 1) _ _ ⟨_, rfl⟩)
  obtain ⟨sMid, hWr⟩ := hWrEx (fun i => (slot2 mkt pfl (id i)).dataPtr)
    (fun i => (clearDeadLegCloseHandler.fields i
      ((L.side == SIDE_LONG, slotIdx * Leg.size, s.readU64 (legPtrAt pfl.dataPtr slotIdx), L.rawBasis),
       (0, raw0, M.activeLegs)) st.toUInt64 (0, r', adl', M.activeLegs - 1, w0')).words) sAdl
  have hRun : clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64) cur s = .ok () sMid := by
    change (do
      SolanaM.require (ix.len >= 0) Err.invalidInstructionData
      let a ← (guardedRead [] PErr.aliasedAccounts [] clearDeadLegCloseHandler.read).run cur
      let clk ← SolanaM.pure st.toUInt64
      let b ← (clearCloseCompute a clk).run
      wordStoresN 2 (fun i => (slot2 mkt pfl (id i)).dataPtr)
        (fun i => (clearDeadLegCloseHandler.fields i a clk b).words) DeclEvent.silent.emit) s = _
    refine bind_eq hReq0 (bind_eq hRd (bind_eq rfl (bind_eq hComp hWr)))
  obtain ⟨oi1, r1, adl1, _, _, _, hR1, hOi1, hAdl1, hStepMid, cMid⟩ :=
    clearDeadLegClose_ctx hRun hi hFind f c room
  have hOi1Z : oi1 = 0 := by
    rw [hOi1]
    by_cases hL : L.side = SIDE_LONG
    all_goals
      simp only [hL, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at hOi0 ⊢
      split
      · exact hOi0
      · simp [hOi0]
  have hAdl1Eq : adl1 = if r1 = 0 then ADL_ONE else 0 := by
    rw [hOi1Z] at hAdl1
    apply UInt64.toNat_inj.mp
    by_cases hRz : r1 = 0
    · simpa [hRz] using hAdl1
    · have hNLe : ¬ (r1 ≤ 0) := fun hLe => hRz (UInt64.le_antisymm hLe UInt64.zero_le)
      simpa [hRz, hNLe] using hAdl1
  refine ⟨sMid, hRun, hStepMid, ?_⟩
  rw [hOi1Z, hAdl1Eq, hR1] at cMid
  by_cases hL : L.side = SIDE_LONG
  · simpa [hL] using cMid
  · simpa [hL] using cMid

/-- `settleAndRefreshLeg` preserves the leg's `(side, marketId, rawBasis)` triple. -/
theorem settle_keeps_leg_meta {d m p : Ptr} (pf : PFrame d m p)
    {slotIdx curSlot sf : UInt64} {ab : Bool} (hi : slotIdx.toNat < 8) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p (legPtrAt p slotIdx) D M H L)
    (hSp : MathSpecs.StackRoom s (40 + 8 + 8))
    (hSFsp : ∀ pp ls sa sb x, settleFirewallLoss d m p (legPtrAt p slotIdx) pp ls ab sa = .ok x sb →
      sb.stackSp = sa.stackSp)
    (hRWsp : ∀ pp sa sb r, MathSpecs.StackRoom sa 8 →
      realizeWinnerPnl d m p pp sa = .ok r sb → MathSpecs.StackStep sa sb 8)
    (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok sf s') :
    let L' := Leg.read s' (legPtrAt p slotIdx)
    L'.side = L.side ∧ L'.marketId = L.marketId ∧ L'.rawBasis = L.rawBasis := by
  have f := pf.leg hi
  have hFin : ∀ {sA : SvmState} {DA : Dex} {MA : Market} {HA : PortfolioHeader} {LA : Leg}
      {posPnlA sfA : UInt64},
      Ctx s0 sA d m p (legPtrAt p slotIdx) DA MA HA LA → MathSpecs.StackRoom sA 48 →
      LA.side = L.side ∧ LA.marketId = L.marketId ∧ LA.rawBasis = L.rawBasis →
      (do
        let posPnl ← realizeWinnerPnl d m p posPnlA
        Leg.set_posPnl (legPtrAt p slotIdx) posPnl
        syncLegMargins m p slotIdx curSlot
        return sfA) sA = .ok sf s' →
      (Leg.read s' (legPtrAt p slotIdx)).side = L.side ∧
      (Leg.read s' (legPtrAt p slotIdx)).marketId = L.marketId ∧
      (Leg.read s' (legPtrAt p slotIdx)).rawBasis = L.rawBasis := by
    intro sA DA MA HA LA posPnlA sfA cA hSpA hMeta hF
    obtain ⟨pn, sB, hRw, hF⟩ := (bind_ok_iff ..).mp hF
    have hRwSp := hRWsp _ _ _ _ (hSpA.mono (by decide)) hRw
    have hWin := realizeWinnerPnl_spec f posPnlA pn sA sB cA.rd cA.rm cA.rh cA.rl (hSpA.mono (by decide)) hRw
    obtain ⟨DB, MB, HB, cB⟩ : ∃ DB MB HB, Ctx s0 sB d m p (legPtrAt p slotIdx) DB MB HB LA := by
      rcases hWin with ⟨_, cW⟩ | ⟨_, _, DB, MB, HB, cW, _⟩
      · exact ⟨DA, MA, HA, cA.trans cW⟩
      · exact ⟨DB, MB, HB, cA.trans cW⟩
    obtain ⟨_, sC, hSetPnl, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨rPnl, wPnl⟩ := Leg.read_after_set_posPnl (legPtrAt p slotIdx) pn sB sC f.vl hSetPnl
    rw [cB.rl] at rPnl
    have cC := cB.wL f (by decide) (by decide) rPnl wPnl
    obtain ⟨_, sD, hSync, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hF
    have hSpC := MathSpecs.StackRoom.of_sp_eq (MathSpecs.StackStep.room_after hSpA hRwSp) (storeU64_sp hSetPnl)
    obtain ⟨_, _, _, _, cSync, _⟩ := syncLegMargins_spec pf hi curSlot sC s' cC.rd cC.rm cC.rh cC.rl hSpC hSync
    rw [cSync.rl]
    exact hMeta
  have hFinK : ∀ {sA : SvmState} {DA : Dex} {MA : Market} {HA : PortfolioHeader} {LA : Leg}
      {kS posPnlA sfA : UInt64},
      Ctx s0 sA d m p (legPtrAt p slotIdx) DA MA HA LA → MathSpecs.StackRoom sA 48 →
      LA.side = L.side ∧ LA.marketId = L.marketId ∧ LA.rawBasis = L.rawBasis →
      (do
        Leg.set_entryK (legPtrAt p slotIdx) kS
        let posPnl ← realizeWinnerPnl d m p posPnlA
        Leg.set_posPnl (legPtrAt p slotIdx) posPnl
        syncLegMargins m p slotIdx curSlot
        return sfA) sA = .ok sf s' →
      (Leg.read s' (legPtrAt p slotIdx)).side = L.side ∧
      (Leg.read s' (legPtrAt p slotIdx)).marketId = L.marketId ∧
      (Leg.read s' (legPtrAt p slotIdx)).rawBasis = L.rawBasis := by
    intro sA DA MA HA LA kS posPnlA sfA cA hSpA hMeta hF
    obtain ⟨_, sB, hSetK, hF⟩ := (bind_ok_iff ..).mp hF
    obtain ⟨rK, wK⟩ := Leg.read_after_set_entryK (legPtrAt p slotIdx) kS sA sB f.vl hSetK
    rw [cA.rl] at rK
    exact hFin (cA.wL f (by decide) (by decide) rK wK)
      (MathSpecs.StackRoom.of_sp_eq hSpA (storeU64_sp hSetK)) hMeta hF
  unfold settleAndRefreshLeg at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = kS at h
    split at h
    · obtain ⟨rg, s1, hk1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨-, hst1⟩ := mulDiv64Sat_spec (by decide) (hSp.mono (by decide)) hk1
      have c := c.stackOnly f hst1.2.1
      obtain ⟨pn, s2, hk2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨-, hsp2, -, c2⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have hSp2 := MathSpecs.StackRoom.of_sp_eq (MathSpecs.StackStep.room_after hSp hst1.1) hsp2
      exact hFinK (c.trans c2) hSp2 ⟨rfl, rfl, rfl⟩ h
    · split at h
      · obtain ⟨ls, s1, hk1, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨-, hst1⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by decide)) hk1
        have c := c.stackOnly f hst1.2.1
        obtain ⟨x, s2, hk2, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, _, _, _, D2, M2, H2, L2, c2, _, hL2Eq, _⟩ :=
          settleFirewallLoss_spec f _ _ ab _ s2 x c.rd c.rm c.rh c.rl hk2
        have c := c.trans c2
        have hSp2 := MathSpecs.StackStep.room_after hSp (Specs.StackStep.of_sp hst1.1 (hSFsp _ _ _ _ _ hk2))
        have hMeta2 : L2.side = L.side ∧ L2.marketId = L.marketId ∧ L2.rawBasis = L.rawBasis := by
          rw [hL2Eq]
          exact ⟨rfl, rfl, rfl⟩
        dsimp only at h
        split at h
        · ctx_peel h
          split at h
          · obtain ⟨_, s3, hSetSt, h⟩ := (bind_ok_iff ..).mp h
            obtain ⟨rSt, wSt⟩ := Market.read_after_set_status m STATUS_WINDDOWN s2 s3 f.vm hSetSt
            rw [c.rm] at rSt
            exact hFinK (c.wM f (by decide) (by decide) rSt wSt)
              (MathSpecs.StackRoom.of_sp_eq hSp2 (storeU8_sp hSetSt)) hMeta2 h
          · exact hFinK c hSp2 hMeta2 h
        · exact hFinK c hSp2 hMeta2 h
      · exact hFinK c (hSp.mono (by decide)) ⟨rfl, rfl, rfl⟩ h
  · exact hFin c (hSp.mono (by decide)) ⟨rfl, rfl, rfl⟩ h

end Percolator.Verify.ClearDeadLegFwdSpec

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.ClearDeadLegFwdSpec."
