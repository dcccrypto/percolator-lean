/-
  Percolator.Verify.PromiseCoreBackwardSafety
  Three backward safety facts about the compiled Core handlers (`#200` items 3, 4 and 7), each consuming a run.
  1. Mode-4 `handleTrade` (`#159`, not Op 23): after netting, a residual that is OPENED passes IM on both
     portfolios, and a hand-off that uses up the rest passes IM on its receiver. Both are read at `post`.
  2. Liquidation no-loop (`#137`, `#161`): a second `handleLiquidate` on a state carrying the post-state summary
     `SettledHealthy` fails. The summary is a HYPOTHESIS about that state. It is not derived from the first run.
  3. Winner payout (`#184`): `handleClaimResolved` credits exactly `resolvedPayout` to the capital read at `post`.
  ASSUMED where stated: account layout (`PFrame`, `Pair`) and stack room (`StackRoom`). An IM check writes stack
  scratch, so an inequality checked before a later IM check is carried to `post` under that check's 320 bytes.
-/
import Percolator.Verify.PromiseCoreLiqAndAdl
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.PromiseCoreKernelFootprints

namespace Percolator.Verify.PromiseCoreBackwardSafety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator.Core.TradeAndLiqOps Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.PromiseCoreKernelFootprints (checkAllLegsFreshLoop_foot settleAndRefreshLeg_foot)
open Percolator.Verify.PromiseCoreLiqAndAdl (Selected legEquity healthy_position_immune_to_liquidation)

/-! ## 1. Mode-4 flip: initial margin at `post` (compiled `handleTrade`) -/

private theorem mode_after_qty (s : SvmState) (sub : Ptr) (k : UInt8) (q : UInt64) :
    ((s.writeU8 (sub + TradeArgs.modeOff) k).writeU64 (sub + TradeArgs.qtyOff) q).readU8
      (sub + TradeArgs.modeOff) = k := by
  simp [TradeArgs.modeOff, TradeArgs.qtyOff, SvmState.readU8, SvmState.writeU64, SvmState.writeU32,
    SvmState.writeU16, SvmState.writeU8, UInt64.add_assoc]

/-- The open step ended in `post` through the seller's IM check, started at `mid` where the buyer had just passed
    its own. The seller's inequality holds at `post`. The buyer's holds at `mid`, and at `post` too when the
    seller's check had its 320 bytes of stack at `mid`. -/
def BothIm (buyer seller : Ptr) (post : SvmState) : Prop :=
  ∃ (ctx slot : UInt64) (mid : SvmState), ImOk mid buyer ∧ requirePortfolioIm seller ctx slot mid = .ok () post ∧
    ImOk post seller ∧ (StackRoom mid 320 → ImOk post buyer)

/-- **Compiled.** The open step of `tradeNettedCore` (stage mode `0` and the residual, then `tradeCore`). -/
theorem nettedOpen_bothIm {d m buyer seller sub : Ptr} {rem : UInt64} {s post : SvmState} (pr : Pair seller buyer)
    (h : (TradeArgs.set_mode sub 0 >>= fun _ => TradeArgs.set_qty sub rem >>= fun _ =>
      tradeCore d m buyer seller sub) s = .ok () post) : BothIm buyer seller post := by
  svm_symexec h 2
  have mode : s₂.readU8 (sub + TradeArgs.modeOff) = 0 := by rw [hs₂, hs₁, mode_after_qty]
  obtain ⟨ctx, slot, _, mid, hL, hS⟩ := tradeCore_openImChecks mode h
  have im := (requirePortfolioIm_header hL).2
  exact ⟨ctx, slot, mid, im, hS, (requirePortfolioIm_header hS).2, fun room => im_after_check pr hS room im⟩

/-- The hand-off was the last step. The receiving portfolio `to` passed its IM check at `after`, and the handler
    freed `giver`'s slot `i` from `freed` to `post`. Either nothing ran in between and `to`'s inequality holds at
    `post`, or the IM check of `giver` ran (it paid a spread) and `to`'s inequality holds at `post` when that
    check had its 320 bytes of stack at `after`. -/
def HandOffIm (to giver : Ptr) (post : SvmState) : Prop :=
  ∃ (i : UInt64) (after freed : SvmState), ImOk after to ∧ freeLegIfEmpty giver i freed = .ok () post ∧
    ((freed = after ∧ ImOk post to) ∨ ∃ ctx slot : UInt64,
      requirePortfolioIm giver ctx slot after = .ok () freed ∧ (StackRoom after 320 → ImOk post to))

/-- **Compiled.** A hand-off step of `tradeNettedCore` (stage mode `2` or `3` and the quantity, then `tradeCore`). -/
theorem nettedHandOff_im {d m giver to sub : Ptr} {k : UInt8} {q : UInt64} {s post : SvmState} (pr : Pair giver to)
    (hk : k = 2 ∨ k = 3) (h : (TradeArgs.set_mode sub k >>= fun _ => TradeArgs.set_qty sub q >>= fun _ =>
      tradeCore d m giver to sub) s = .ok () post) : HandOffIm to giver post := by
  svm_symexec h 2
  have mode : s₂.readU8 (sub + TradeArgs.modeOff) = 2 ∨ s₂.readU8 (sub + TradeArgs.modeOff) = 3 := by
    rwa [hs₂, hs₁, mode_after_qty]
  obtain ⟨ctx, slot, i, _, after, freed, hi, hTo, hGiver, hFree⟩ := tradeCore_handOffImCheck mode h
  have im := (requirePortfolioIm_header hTo).2
  refine ⟨i, after, freed, im, hFree, ?_⟩
  rcases hGiver with rfl | hGiver
  · exact .inl ⟨rfl, im_after_free pr hi hFree im⟩
  · exact .inr ⟨ctx, slot, hGiver, fun room => im_after_free pr hi hFree (im_after_check pr hGiver room im)⟩

/-- Flip rule of a netted trade of `qty` on market id `mid` from `s` to `post`. `closeB`, `closeS` are the
    handler's entry probes, `netted` is the state after its close phase, `remS`, `remB` are its probes there.
    If a residual is left after the close and the hand-off it is opened, and both portfolios pass IM (`BothIm`).
    If the hand-off uses up the rest, its receiver passes IM (`HandOffIm`): the buyer when it takes over the
    seller's long (`remS > 0`), else the seller taking over the buyer's short. -/
def NettedFlipIm (d m buyer seller args : Ptr) (qty mid : UInt64) (s post : SvmState) : Prop :=
  ∃ (closeB closeS : UInt64) (sB sS netted : SvmState), legCloseCapU64 m buyer mid SIDE_SHORT s = .ok closeB sB ∧
    legCloseCapU64 m seller mid SIDE_LONG sB = .ok closeS sS ∧
    nettedClose d m buyer seller args (nettedBoth qty closeB closeS) s sS = .ok () netted ∧
    (qty - nettedBoth qty closeB closeS > 0 → ∃ (remS remB : UInt64) (sRS sRB : SvmState),
      legCloseCapU64 m seller mid SIDE_LONG netted = .ok remS sRS ∧
      legCloseCapU64 m buyer mid SIDE_SHORT sRS = .ok remB sRB ∧
      (qty - nettedBoth qty closeB closeS - nettedHandOff (qty - nettedBoth qty closeB closeS) remS remB > 0 →
        BothIm buyer seller post) ∧
      (qty - nettedBoth qty closeB closeS - nettedHandOff (qty - nettedBoth qty closeB closeS) remS remB = 0 →
        HandOffIm (if remS > 0 then buyer else seller) (if remS > 0 then seller else buyer) post))

/-- **Compiled (`tradeNettedCore`).** Every successful netted trade satisfies the flip rule. -/
theorem tradeNettedCore_flip_bothIm {d m buyer seller args : Ptr} {s post : SvmState} (pr : Pair seller buyer)
    (h : tradeNettedCore d m buyer seller args s = .ok () post) : NettedFlipIm d m buyer seller args
      (s.readU64 (args + TradeArgs.qtyOff)) (s.readU64 (m + Market.marketIdOff)) s post := by
  unfold tradeNettedCore at h
  svm_symexec h
  peel h with closeB sB hB
  peel h with closeS sS hS
  bdn sub _ k
  iterate 2 bdn _ _ k
  bdn _ s4 k
  obtain ⟨netted, hClose, h⟩ : ∃ netted, nettedClose d m buyer seller args
      (nettedBoth (s.readU64 (args + TradeArgs.qtyOff)) closeB closeS) s sS = .ok () netted ∧ _ := by
    unfold nettedClose nettedBoth
    rcases ifRun h with ⟨hc, h⟩ | ⟨hc, h⟩
    · iterate 3 bdn _ _ k
      bdn _ s8 k
      exact ⟨s8, by grind [bind_ok_iff, pure_ok_iff], h⟩
    · exact ⟨s4, by grind [bind_ok_iff, pure_ok_iff], h⟩
  refine ⟨closeB, closeS, sB, sS, netted, hB, hS, hClose, fun pos => ?_⟩
  unfold nettedBoth at pos
  unfold nettedBoth nettedHandOff
  dsimp only at h
  rw [ite_eq_left pos] at h
  peel h with remS sRS hRS
  peel h with remB sRB hRB
  refine ⟨remS, remB, sRS, sRB, hRS, hRB, ?_⟩
  rcases ifRun h with ⟨hs, h⟩ | ⟨hs, h⟩
  case' inr => rcases ifRun h with ⟨hb, h⟩ | ⟨hb, h⟩
  case inr.inr =>
    simp only [hs, hb, ↓reduceIte, UInt64.sub_zero] at h ⊢
    refine ⟨fun flip => ?_, fun zero => absurd (zero ▸ pos) (by decide)⟩
    rw [ite_eq_left flip] at h
    exact nettedOpen_bothIm pr h
  all_goals
    obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h3, h⟩ := (bind_ok_iff ..).mp h
    first
    | simp only [hs, hb, ↓reduceIte] at h ⊢
    | simp only [hs, ↓reduceIte] at h ⊢
    refine ⟨fun flip => ?_, fun zero => ?_⟩
    · rw [ite_eq_left flip] at h
      exact nettedOpen_bothIm pr h
    · rw [ite_eq_right (zero ▸ UInt64.lt_irrefl 0)] at h
      obtain ⟨-, rfl⟩ := (pure_ok_iff ..).mp h
      first
      | exact nettedHandOff_im pr (.inl rfl)
          ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2, h3⟩⟩)
      | exact nettedHandOff_im pr.symm (.inr rfl)
          ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2, h3⟩⟩)

/-- **Promise (compiled Op 11).** Take the accounts this input parses to, under the ASSUMED layout `Pair` of its
    two portfolios (`pflL` buys, `pflS` sells). If its mode byte (instruction byte 1) is `4`, the handler stages
    `args` by `tradeStage` on `parsed` with the instruction's own quantity (bytes 2..9) and optional price, runs
    `tradeNettedCore` from the staged state `entry` to `post`, and that run obeys the flip rule `NettedFlipIm`. -/
theorem handleTrade_bothIm {input : Ptr} {s post : SvmState}
    (layout : ∀ (dex mkt pflL ownerL pflS ownerS : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed : SvmState), TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid)
        parsed → Pair pflS.dataPtr pflL.dataPtr)
    (h : handleTrade input s = .ok () post) :
    ∃ (dex mkt pflL ownerL pflS ownerS : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      TradePrefixAccs.unpack input s = .ok (dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid) parsed ∧
      (parsed.readU8 (slice.ptr + 1) = 4 → ∃ (args : Ptr) (entry : SvmState),
        tradeStage input mkt pflS pid 4 (parsed.readU64 (slice.ptr + 2))
          (if slice.len ≥ 18 then parsed.readU64 (slice.ptr + 10) else 0) parsed = .ok args entry ∧
        tradeNettedCore dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr args entry = .ok () post ∧
        NettedFlipIm dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr args (parsed.readU64 (slice.ptr + 2))
          (entry.readU64 (mkt.dataPtr + Market.marketIdOff)) entry post) := by
  unfold handleTrade at h
  peel h with ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid⟩ parsed hParse
  svm_symexec h
  replace h := conditionalRead h rfl rfl
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  refine ⟨dex, mkt, pflL, ownerL, pflS, ownerS, slice, pid, _, hParse, fun mode4 => ?_⟩
  rw [mode4] at h
  have h : (tradeStage input mkt pflS pid 4 (parsed.readU64 (slice.ptr + 2))
      (if slice.len ≥ 18 then parsed.readU64 (slice.ptr + 10) else 0) >>=
      tradeNettedCore dex.dataPtr mkt.dataPtr pflL.dataPtr pflS.dataPtr) parsed = .ok () post := by
    obtain ⟨n, counted, hN, h⟩ := (bind_ok_iff ..).mp h
    unfold tradeStage
    simp only [bind_assoc]
    refine (bind_ok_iff ..).mpr ⟨n, counted, hN, ?_⟩
    by_cases c : (if n > 6 then n - 6 else 0) > 0
    all_goals simpa only [c, ↓reduceIte, bind_assoc, pure_bind, beq_self_eq_true] using h
  peel h with args entry hStage
  exact ⟨args, entry, hStage, h,
    tradeStage_qty hStage ▸ tradeNettedCore_flip_bothIm (layout _ _ _ _ _ _ _ _ _ hParse) h⟩

/-! ## 2. Liquidation no-loop: the second attempt is refused (compiled `handleLiquidate`) -/

/-- Post-state summary of a partial liquidation, as the next attempt meets leg `i`: disjoint account layout and
    stack room (ASSUMED), an open remainder already settled to the market's side `K`, capital + own locked margin
    covering the maintenance margin recomputed at the current mark (`newMarginNat`), and every other open leg
    non-bankrupt with `cachedMm ≤ lockedMm`. -/
structure SettledHealthy (d m p : Ptr) (i : UInt64) (s : SvmState) : Prop where
  layout : PFrame d m p
  room : StackRoom s 592
  remainder : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT ∧ (Leg.read s (legPtrAt p i)).rawBasis > 0
  settled : (Leg.read s (legPtrAt p i)).entryK = s.readU64 (m +
    if ((Leg.read s (legPtrAt p i)).side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff)
  healthy : newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps ≤
    (PortfolioHeader.read s p).capital.toNat + (Leg.read s (legPtrAt p i)).lockedMm.toNat
  siblingsHealthy : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
    (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
      (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤ (Leg.read s (legPtrAt p j)).lockedMm.toNat

/-- **Compiled (`settleAndRefreshLeg`).** On a `SettledHealthy` portfolio the settle is a no-op for health: no
    shortfall, leg `i` is non-bankrupt with `cachedMm ≤ capital + lockedMm`, and all sibling legs stay healthy. -/
theorem settle_noop {d m p : Ptr} {i slot sf : UInt64} {ab : Bool} {s t : SvmState} (hi : i.toNat < 8)
    (q : SettledHealthy d m p i s) (h : settleAndRefreshLeg d m p i slot ab s = .ok sf t) :
    sf = 0 ∧
    (legAt t p i).bankruptMark = 0 ∧
    (legAt t p i).cachedMm.toNat ≤
      (PortfolioHeader.read t p).capital.toNat + (legAt t p i).lockedMm.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (legAt t p j).active ≠ 0 → (legAt t p j).side ≠ SIDE_FLAT →
      (legAt t p j).bankruptMark = 0 ∧ (legAt t p j).cachedMm.toNat ≤ (legAt t p j).lockedMm.toNat) ∧
    StackRoom t 496 := by
  have hSetRoom : StackRoom t 496 := by
    have hSp := (settleAndRefreshLeg_foot (UInt64.lt_iff_toNat_lt.mpr hi) (by
      have := q.room.1
      omega) h).2
    exact ⟨by have := hSp.1
              have := q.room.1
              omega, Nat.le_trans hSp.2 q.room.2⟩
  have f := q.layout.leg hi
  have c : Ctx s s d m p (legPtrAt p i) _ _ _ _ := Ctx.init
  unfold settleAndRefreshLeg at h
  ctx_peel h
  rw [ite_eq_left (by simpa using q.remainder)] at h
  ctx_peel h
  rw [← q.settled] at h
  simp only [gt_iff_lt, UInt64.lt_irrefl, ↓reduceIte] at h
  setL Leg.read_after_set_entryK
  have r1 := StackRoom.of_sp_eq q.room (storeU64_sp hk)
  bdn pnl realized hWin
  have out := realizeWinnerPnl_spec f _ pnl _ realized c.rd c.rm c.rh c.rl (r1.mono (by omega)) hWin
  have r2 := (realizeWinnerPnl_stack (r1.mono (by omega)) hWin).room_after r1
  obtain ⟨rfl, c2⟩ | ⟨rfl, -, _, _, _, c2, hcap, -, -, -, ⟨-, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, -⟩⟩ := out
  all_goals
    have c := c.trans c2
    setL Leg.read_after_set_posPnl
    bdn _ _ hSync
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h
    have r3 := StackRoom.of_sp_eq r2 (storeU64_sp hk)
    obtain ⟨newMm, _, hMm, _, c', ⟨l1, l2⟩, _⟩ := syncLegMargins_spec q.layout hi slot _ _
      c.rd c.rm c.rh c.rl (r3.mono (by omega)) hSync
    have cAll := c.trans c'
    refine ⟨rfl, ?_, ?_, ?_, hSetRoom⟩
    · change (Leg.read t (legPtrAt p i)).bankruptMark = 0
      rw [c'.rl]
    · change (Leg.read t (legPtrAt p i)).cachedMm.toNat ≤
        (PortfolioHeader.read t p).capital.toNat + (Leg.read t (legPtrAt p i)).lockedMm.toNat
      rw [c'.rl, c'.rh]
      have hm : newMm.toNat = newMarginNat (Leg.read s (legPtrAt p i)) (Market.read s m) (Market.read s m).mmBps := hMm
      have healthy := q.healthy
      dsimp only at *
      omega
    · intro j hj hne hAct hSd
      have hOth : Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
        Ctx.other_leg q.layout hi hj hne.symm cAll
      change (Leg.read t (legPtrAt p j)).active ≠ 0 at hAct
      change (Leg.read t (legPtrAt p j)).side ≠ SIDE_FLAT at hSd
      change (Leg.read t (legPtrAt p j)).bankruptMark = 0 ∧
        (Leg.read t (legPtrAt p j)).cachedMm.toNat ≤ (Leg.read t (legPtrAt p j)).lockedMm.toNat
      rw [hOth] at hAct hSd ⊢
      exact q.siblingsHealthy j hj hne hAct hSd

private theorem satAdd64_toNat_eq (a b : UInt64) :
    (Percolator.Core.Kernels.satAdd64 a b).toNat = min (a.toNat + b.toNat) (2 ^ 64 - 1) := by
  unfold Percolator.Core.Kernels.satAdd64
  have hSub : (0xFFFFFFFFFFFFFFFF - b).toNat = 2 ^ 64 - 1 - b.toNat := by
    have hLe : b ≤ 0xFFFFFFFFFFFFFFFF := UInt64.le_iff_toNat_le.mpr (by
      have := b.toNat_lt
      change b.toNat ≤ 2 ^ 64 - 1
      omega)
    rw [UInt64.toNat_sub_of_le _ _ hLe]
    rfl
  by_cases hOv : a > 0xFFFFFFFFFFFFFFFF - b
  · rw [ite_eq_left hOv]
    have hLt := UInt64.lt_iff_toNat_lt.mp hOv
    rw [hSub] at hLt
    change 2 ^ 64 - 1 = min (a.toNat + b.toNat) (2 ^ 64 - 1)
    omega
  · rw [ite_eq_right hOv]
    have hLe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hOv)
    rw [hSub] at hLe
    have := a.toNat_lt
    have := b.toNat_lt
    have hNoOv : a.toNat + b.toNat < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]
    omega

private theorem resolveLegMkt_state_eq_bs {lp fc m : UInt64} {s t : SvmState}
    (h : resolveLegMkt lp fc s = .ok m t) : t = s := by
  unfold resolveLegMkt at h
  svm_symexec +split h using [findMktInArrLoop_pure, findMktInTrailLoop_readback]
  all_goals first | exact hpost | (subst_vars
                                   rfl)

private theorem creditedLegPnl_frame_bs {mData posPnl slot res : UInt64} {s t : SvmState}
    (_hSp : StackRoom s 8) (h : creditedLegPnl mData posPnl slot s = .ok res t) :
    MemStackOr s t (fun _ => False) ∧ StackStep s t 8 := by
  unfold creditedLegPnl at h
  svm_symexec +split h
  all_goals
    subst_vars
    exact ⟨MemStackOr.refl _ _, StackStep.refl _ _⟩

private theorem mmLoop_ge_acc {p idx acc totMm : UInt64} {s : SvmState}
    (h : sumPortfolioMmLoop p idx acc s = .ok totMm s) :
    acc.toNat ≤ totMm.toNat := by
  rw [sumPortfolioMmLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp h
    exact Nat.le_refl _
  · rw [dite_eq_right hGe] at h
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    svm_symexec +split h
    · subst_vars
      have hRec := mmLoop_ge_acc h
      have hAdd := u64_add_toNat ‹_›
      omega
    · subst_vars
      exact mmLoop_ge_acc h
    · subst_vars
      exact mmLoop_ge_acc h
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

private theorem mmLoop_ge_add_target {p idx acc totMm i : UInt64} {s : SvmState}
    (hi : i.toNat < 8) (hLe : idx.toNat ≤ i.toNat)
    (hActI : (Leg.read s (legPtrAt p i)).active ≠ 0)
    (hSideI : (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT)
    (h : sumPortfolioMmLoop p idx acc s = .ok totMm s) :
    acc.toNat + (Leg.read s (legPtrAt p i)).cachedMm.toNat ≤ totMm.toNat := by
  rw [sumPortfolioMmLoop] at h
  have hNotGe : ¬ (idx ≥ MAX_LEGS) := fun hGe => by
    have h8 : MAX_LEGS.toNat = 8 := rfl
    have := UInt64.le_iff_toNat_le.mp hGe
    omega
  rw [dite_eq_right hNotGe] at h
  have hNext : (idx + 1).toNat = idx.toNat + 1 := nextIndex (by omega)
  by_cases hEq : idx = i
  · subst hEq
    svm_symexec +split h
    · subst_vars
      have hRec := mmLoop_ge_acc h
      have hAdd := u64_add_toNat ‹_›
      change acc.toNat + (s.readU64 (legPtrAt p idx + Leg.cachedMmOff)).toNat ≤ totMm.toNat
      omega
    · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSideI
    · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hActI
  · have hLt : idx.toNat < i.toNat := by
      have : idx.toNat ≠ i.toNat := fun e => hEq (UInt64.toNat_inj.mp e)
      omega
    svm_symexec +split h
    · subst_vars
      have hRec := mmLoop_ge_add_target hi (by omega) hActI hSideI h
      have hAdd := u64_add_toNat ‹_›
      omega
    · subst_vars
      exact mmLoop_ge_add_target hi (by omega) hActI hSideI h
    · subst_vars
      exact mmLoop_ge_add_target hi (by omega) hActI hSideI h
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

/-- The equity loop writes only below the stack pointer. -/
private theorem eqLoop_mso_bs {p fc slot idx acc res : UInt64} {s t : SvmState}
    (hSp : StackRoom s (8 * (8 - idx.toNat)))
    (h : sumPortfolioEqLoop p fc slot idx acc s = .ok res t) :
    MemStackOr s t (fun _ => False) := by
  rw [sumPortfolioEqLoop] at h
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at h
    obtain ⟨_, hSt⟩ := (pure_ok_iff ..).mp h
    rw [hSt]
    exact MemStackOr.refl _ _
  · rw [dite_eq_right hGe] at h
    have hLt : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have hNext : (idx + 1).toNat = idx.toNat + 1 := nextIndex hLt
    have hSp8 : StackRoom s 8 := hSp.mono (by omega)
    svm_symexec +split h
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_state_eq_bs h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst s2g
      obtain ⟨hM1, hS1⟩ := creditedLegPnl_frame_bs hSp8 h2f
      have hSpNext : StackRoom s2f (8 * (8 - (idx + 1).toNat)) :=
        ⟨by have := hS1.1
            have := hSp.1
            omega, Nat.le_trans hS1.2 hSp.2⟩
      exact hM1.trans_same (eqLoop_mso_bs hSpNext h)
    · exact eqLoop_mso_bs (hSp.mono (by omega)) h
    · exact eqLoop_mso_bs (hSp.mono (by omega)) h
    · obtain ⟨mF, s2e, h2e, h⟩ := (bind_ok_iff ..).mp h
      have hS2e := resolveLegMkt_state_eq_bs h2e
      subst s2e
      obtain ⟨cPnl, s2f, h2f, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨acc', s2g, h2g, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, hS2g⟩ := (pure_ok_iff ..).mp h2g
      subst s2g
      obtain ⟨hM1, hS1⟩ := creditedLegPnl_frame_bs hSp8 h2f
      have hSpNext : StackRoom s2f (8 * (8 - (idx + 1).toNat)) :=
        ⟨by have := hS1.1
            have := hSp.1
            omega, Nat.le_trans hS1.2 hSp.2⟩
      exact hM1.trans_same (eqLoop_mso_bs hSpNext h)
    all_goals exact eqLoop_mso_bs (hSp.mono (by omega)) h
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

private theorem sumPortfolioEqLoop_ge_mm {p fc slot idx accMm accEq totMm portEq i : UInt64}
    {s sEq : SvmState}
    (hLegSp : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt p j) Leg.size) (hi : i.toNat < 8)
    (hSp : StackRoom s (8 * (8 - idx.toNat)))
    (hInv : (idx.toNat ≤ i.toNat →
      accMm.toNat +
        (if (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT
         then (Leg.read s (legPtrAt p i)).cachedMm.toNat - (Leg.read s (legPtrAt p i)).lockedMm.toNat
         else 0) ≤ accEq.toNat) ∧
      (i.toNat < idx.toNat → accMm.toNat ≤ accEq.toNat))
    (hBkI : (Leg.read s (legPtrAt p i)).bankruptMark = 0)
    (hSib : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read s (legPtrAt p j)).active ≠ 0 → (Leg.read s (legPtrAt p j)).side ≠ SIDE_FLAT →
      (Leg.read s (legPtrAt p j)).bankruptMark = 0 ∧
        (Leg.read s (legPtrAt p j)).cachedMm.toNat ≤ (Leg.read s (legPtrAt p j)).lockedMm.toNat)
    (hMm : sumPortfolioMmLoop p idx accMm s = .ok totMm s)
    (hEq : sumPortfolioEqLoop p fc slot idx accEq s = .ok portEq sEq) :
    totMm ≤ portEq := by
  rw [sumPortfolioMmLoop] at hMm
  rw [sumPortfolioEqLoop] at hEq
  by_cases hGe : idx ≥ MAX_LEGS
  · rw [dite_eq_left hGe] at hMm hEq
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hMm
    obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hEq
    have hGe8 : 8 ≤ idx.toNat := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have := UInt64.le_iff_toNat_le.mp hGe
      omega
    exact UInt64.le_iff_toNat_le.mpr (hInv.2 (by omega))
  · rw [dite_eq_right hGe] at hMm hEq
    have hLt8 : idx.toNat < 8 := by
      have h8 : MAX_LEGS.toNat = 8 := rfl
      have : ¬ (MAX_LEGS.toNat ≤ idx.toNat) := fun hle => hGe (UInt64.le_iff_toNat_le.mpr hle)
      omega
    have hNext : (idx + 1).toNat = idx.toNat + 1 := nextIndex hLt8
    have hMmTransfer : ∀ {s1 : SvmState} {k a r : UInt64},
        MemStackOr s s1 (fun _ => False) →
        sumPortfolioMmLoop p k a s = .ok r s →
        sumPortfolioMmLoop p k a s1 = .ok r s1 := by
      intro s1 k a r hMso hk
      have hLegEq (j : UInt64) (hj : j.toNat < 8) :
          Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
        Leg.read_eq_of_memStackOr (hLegSp j hj) hMso fun _ _ h => h
      induction hN : (MAX_LEGS.toNat - k.toNat) generalizing k a with
      | zero =>
        have hkGe : k ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by
          have h8 : MAX_LEGS.toNat = 8 := rfl
          omega)
        rw [sumPortfolioMmLoop, dite_eq_left hkGe] at hk ⊢
        obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp hk
        rfl
      | succ d ih =>
        have hkLt : k.toNat < 8 := by
          have h8 : MAX_LEGS.toNat = 8 := rfl
          omega
        have hkNotGe : ¬ (k ≥ MAX_LEGS) := fun hg => by
          have h8 : MAX_LEGS.toNat = 8 := rfl
          have := UInt64.le_iff_toNat_le.mp hg
          omega
        rw [sumPortfolioMmLoop, dite_eq_right hkNotGe] at hk ⊢
        have hL := hLegEq k hkLt
        have hA : s1.readU8 (legPtrAt p k + Leg.activeOff) = s.readU8 (legPtrAt p k + Leg.activeOff) :=
          congrArg Leg.active hL
        have hS : s1.readU8 (legPtrAt p k + Leg.sideOff) = s.readU8 (legPtrAt p k + Leg.sideOff) :=
          congrArg Leg.side hL
        have hM : s1.readU64 (legPtrAt p k + Leg.cachedMmOff) = s.readU64 (legPtrAt p k + Leg.cachedMmOff) :=
          congrArg Leg.cachedMm hL
        have hNextK : (k + 1).toNat = k.toNat + 1 := nextIndex hkLt
        svm_symexec +split hk
        · subst_vars
          rw [bind_ok (show Leg.get_active (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU8 _) s1 = _
                rw [hA]),
              ite_eq_left (bne_iff_ne.mpr hc),
              bind_ok (show Leg.get_side (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU8 _) s1 = _
                rw [hS]),
              ite_eq_left (bne_iff_ne.mpr hc_1),
              bind_ok (show Leg.get_cachedMm (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU64 _) s1 = _
                rw [hM]),
              bind_ok ((checkedAdd64_ok_iff ..).mpr ⟨‹_›, rfl, u64_add_toNat ‹_›, rfl⟩)]
          exact ih hk (by
            have h8 : MAX_LEGS.toNat = 8 := rfl
            omega)
        · subst_vars
          rw [bind_ok (show Leg.get_active (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU8 _) s1 = _
                rw [hA]),
              ite_eq_left (bne_iff_ne.mpr hc),
              bind_ok (show Leg.get_side (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU8 _) s1 = _
                rw [hS]),
              ite_eq_right (by simpa [bne_iff_ne] using hc_1)]
          exact ih hk (by
            have h8 : MAX_LEGS.toNat = 8 := rfl
            omega)
        · subst_vars
          rw [bind_ok (show Leg.get_active (legPtrAt p k) s1 = .ok _ s1 from by
                change SvmStep.ok (s1.readU8 _) s1 = _
                rw [hA]),
              ite_eq_right (by simpa [bne_iff_ne] using hc)]
          exact ih hk (by
            have h8 : MAX_LEGS.toNat = 8 := rfl
            omega)
    have hTotU64 : totMm.toNat ≤ 2 ^ 64 - 1 := by
      have := totMm.toNat_lt
      omega
    have hSp8 : StackRoom s 8 := hSp.mono (by omega)
    by_cases hAct : (Leg.read s (legPtrAt p idx)).active ≠ 0
    · by_cases hSide : (Leg.read s (legPtrAt p idx)).side ≠ SIDE_FLAT
      · have hBkIdx : (Leg.read s (legPtrAt p idx)).bankruptMark = 0 := by
          by_cases hEqI : idx = i
          · exact hEqI ▸ hBkI
          · exact (hSib idx hLt8 hEqI hAct hSide).1
        have hMmStep :
            ∃ accMm', accMm'.toNat = accMm.toNat + (Leg.read s (legPtrAt p idx)).cachedMm.toNat ∧
              sumPortfolioMmLoop p (idx + 1) accMm' s = .ok totMm s := by
          svm_symexec +split hMm
          · subst_vars
            exact ⟨_, u64_add_toNat ‹_›, hMm⟩
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        obtain ⟨accMm', hAccMm', hMm'⟩ := hMmStep
        have hMmTotLe : accMm'.toNat ≤ totMm.toNat := mmLoop_ge_acc hMm'
        have hEqStep :
            ∃ accEq' s1,
              MemStackOr s s1 (fun _ => False) ∧ StackStep s s1 8 ∧
              min (accEq.toNat + (Leg.read s (legPtrAt p idx)).lockedMm.toNat) (2 ^ 64 - 1) ≤ accEq'.toNat ∧
              sumPortfolioEqLoop p fc slot (idx + 1) accEq' s1 = .ok portEq sEq := by
          svm_symexec +split hEq
          · obtain ⟨mF, s2e, h2e, hEq⟩ := (bind_ok_iff ..).mp hEq
            have hS2e := resolveLegMkt_state_eq_bs h2e
            subst s2e
            obtain ⟨cPnl, s2f, h2f, hEq⟩ := (bind_ok_iff ..).mp hEq
            obtain ⟨acc', s2g, h2g, hEq⟩ := (bind_ok_iff ..).mp hEq
            obtain ⟨rfl, hS2g⟩ := (pure_ok_iff ..).mp h2g
            subst s2g
            obtain ⟨hM1, hS1⟩ := creditedLegPnl_frame_bs hSp8 h2f
            refine ⟨_, _, hM1, hS1, ?_, hEq⟩
            rw [satAdd64_toNat_eq, satAdd64_toNat_eq]
            change min (accEq.toNat + (Leg.read s (legPtrAt p idx)).lockedMm.toNat) (2 ^ 64 - 1) ≤
              min (min (accEq.toNat + (Leg.read s (legPtrAt p idx)).lockedMm.toNat) (2 ^ 64 - 1) +
                cPnl.toNat) (2 ^ 64 - 1)
            omega
          · subst_vars
            refine ⟨_, _, MemStackOr.refl _ _, StackStep.refl _ _, ?_, hEq⟩
            rw [satAdd64_toNat_eq]
            change min (accEq.toNat + (Leg.read s (legPtrAt p idx)).lockedMm.toNat) (2 ^ 64 - 1) ≤
              min (accEq.toNat + (Leg.read s (legPtrAt p idx)).lockedMm.toNat) (2 ^ 64 - 1)
            exact Nat.le_refl _
          · exact absurd (by simpa [Leg.read, Leg.bankruptMarkOff] using hBkIdx) hc_2
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        obtain ⟨accEq', s1, hM1, hS1, hAccEq', hEq'⟩ := hEqStep
        have hLegEq (j : UInt64) (hj : j.toNat < 8) :
            Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
          Leg.read_eq_of_memStackOr (hLegSp j hj) hM1 fun _ _ h => h
        refine sumPortfolioEqLoop_ge_mm hLegSp hi
          ⟨by have := hS1.1
              have := hSp.1
              omega, Nat.le_trans hS1.2 hSp.2⟩
          ⟨fun hLeI => by
            rw [hLegEq i hi]
            have hNeI : idx ≠ i := fun e => by
              subst e
              omega
            have hSibLe := (hSib idx hLt8 hNeI hAct hSide).2
            have hInv1 := hInv.1 (by omega)
            by_cases hOpenI : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side ≠ SIDE_FLAT
            · rw [ite_eq_left hOpenI] at hInv1 ⊢
              have hTgtLe := mmLoop_ge_add_target hi hLeI hOpenI.1 hOpenI.2 hMm'
              omega
            · rw [ite_eq_right hOpenI] at hInv1 ⊢
              omega,
           fun hGtI => by
            by_cases hEqI : idx = i
            · subst hEqI
              have hInv1 := hInv.1 (Nat.le_refl _)
              rw [ite_eq_left ⟨hAct, hSide⟩] at hInv1
              omega
            · have hSibLe := (hSib idx hLt8 hEqI hAct hSide).2
              have hInv2 := hInv.2 (by
                have : idx.toNat ≠ i.toNat := fun e => hEqI (UInt64.toNat_inj.mp e)
                omega)
              omega⟩
          (by rw [hLegEq i hi]
              exact hBkI)
          (fun j hj hne hA hS => by
            rw [hLegEq j hj] at hA hS ⊢
            exact hSib j hj hne hA hS)
          (hMmTransfer hM1 hMm') hEq'
      · have hMm' : sumPortfolioMmLoop p (idx + 1) accMm s = .ok totMm s := by
          svm_symexec +split hMm
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · subst_vars
            exact hMm
          · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        have hEqStep :
            ∃ accEq' s1, MemStackOr s s1 (fun _ => False) ∧ StackStep s s1 8 ∧
              accEq.toNat ≤ accEq'.toNat ∧
              sumPortfolioEqLoop p fc slot (idx + 1) accEq' s1 = .ok portEq sEq := by
          svm_symexec +split hEq
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · exact absurd (by simpa [Leg.read, Leg.sideOff] using hc_1) hSide
          · obtain ⟨mF, s2e, h2e, hEq⟩ := (bind_ok_iff ..).mp hEq
            have hS2e := resolveLegMkt_state_eq_bs h2e
            subst s2e
            obtain ⟨cPnl, s2f, h2f, hEq⟩ := (bind_ok_iff ..).mp hEq
            obtain ⟨acc', s2g, h2g, hEq⟩ := (bind_ok_iff ..).mp hEq
            obtain ⟨rfl, hS2g⟩ := (pure_ok_iff ..).mp h2g
            subst s2g
            obtain ⟨hM1, hS1⟩ := creditedLegPnl_frame_bs hSp8 h2f
            refine ⟨_, _, hM1, hS1, ?_, hEq⟩
            rw [satAdd64_toNat_eq]
            have := accEq.toNat_lt
            omega
          · subst_vars
            exact ⟨_, _, MemStackOr.refl _ _, StackStep.refl _ _, Nat.le_refl _, hEq⟩
          · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        obtain ⟨accEq', s1, hM1, hS1, hGeEq, hEq'⟩ := hEqStep
        have hLegEq (j : UInt64) (hj : j.toNat < 8) :
            Leg.read s1 (legPtrAt p j) = Leg.read s (legPtrAt p j) :=
          Leg.read_eq_of_memStackOr (hLegSp j hj) hM1 fun _ _ h => h
        refine sumPortfolioEqLoop_ge_mm hLegSp hi
          ⟨by have := hS1.1
              have := hSp.1
              omega, Nat.le_trans hS1.2 hSp.2⟩
          ⟨fun hle => by
            rw [hLegEq i hi]
            have := hInv.1 (by omega)
            omega,
           fun hgt => by
            by_cases hEqI : idx = i
            · subst hEqI
              have := hInv.1 (Nat.le_refl _)
              omega
            · have : idx.toNat ≠ i.toNat := fun e => hEqI (UInt64.toNat_inj.mp e)
              have := hInv.2 (by omega)
              omega⟩
          (by rw [hLegEq i hi]
              exact hBkI)
          (fun j hj hne hA hS => by
            rw [hLegEq j hj] at hA hS ⊢
            exact hSib j hj hne hA hS)
          (hMmTransfer hM1 hMm') hEq'
    · have hMm' : sumPortfolioMmLoop p (idx + 1) accMm s = .ok totMm s := by
        svm_symexec +split hMm
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · subst_vars
          exact hMm
      have hEq' : sumPortfolioEqLoop p fc slot (idx + 1) accEq s = .ok portEq sEq := by
        svm_symexec +split hEq
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · exact absurd (by simpa [Leg.read, Leg.activeOff] using hc) hAct
        · subst_vars
          exact hEq
      refine sumPortfolioEqLoop_ge_mm hLegSp hi (hSp.mono (by omega))
        ⟨fun hle => hInv.1 (by omega), fun hgt => by
          by_cases hEqI : idx = i
          · subst hEqI
            have := hInv.1 (Nat.le_refl _)
            omega
          · have : idx.toNat ≠ i.toNat := fun e => hEqI (UInt64.toNat_inj.mp e)
            exact hInv.2 (by omega)⟩
        hBkI hSib hMm' hEq'
termination_by (MAX_LEGS - idx).toNat
decreasing_by all_goals svm_u64_arith

/-- **Promise (compiled Op 12).** `post` is any state a second liquidation attempt runs on, for instance the
    first attempt's post-state. If the portfolio its own input parses to, at its own clock sample and selected
    leg `i`, carries the summary `SettledHealthy`, the attempt fails. The summary is assumed, and the refusal is
    proved through the handler's own settle, freshness loop, and portfolio-level liquidatable guard. -/
theorem handleLiquidate_partial_second_errors_of_post {input : Ptr} {post : SvmState}
    (summary : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed pre : SvmState) (i slot : UInt64),
      LiquidateBaseAccs.unpack input post = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) parsed →
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot pre → Selected mkt victim parsed pre i →
      SettledHealthy dex.dataPtr mkt.dataPtr victim.dataPtr i pre)
    (post2 : SvmState) : handleLiquidate input post ≠ .ok () post2 :=
  healthy_position_immune_to_liquidation (fun dex mkt victim liqTok mint vault tokProg slice pid trail
      parsed pre settled afterFresh i slot shortfall trailCnt hParse hClock hSel hSettle _ hFresh => by
    have q := summary dex mkt victim liqTok mint vault tokProg slice pid parsed pre i slot hParse hClock hSel
    have hi : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hSel.2
    obtain ⟨rfl, hBkI, hLeI, hSib, hSetRoom⟩ := settle_noop hi q hSettle
    have hFreshSp : (liqFreshState settled mkt pid trail trailCnt).stackSp.toNat =
        settled.stackSp.toNat - 48 := by
      unfold liqFreshState liqArrState
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hLo := hSetRoom.1
      have h1 : (settled.stackSp - 8).toNat = settled.stackSp.toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      change ((settled.stackSp - 8) - 40).toNat = settled.stackSp.toNat - 48
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, h40]
      omega
    have hFreshRoom : StackRoom (liqFreshState settled mkt pid trail trailCnt) 448 :=
      ⟨by have := hSetRoom.1
          omega,
       by have := hSetRoom.2
          omega⟩
    have hFreshMso1 : MemStackOr settled (liqFreshState settled mkt pid trail trailCnt) (fun _ => False) := by
      unfold liqFreshState liqArrState
      have hWr (st : SvmState) (addr v : UInt64)
          (hSt : st.stackSp.toNat ≤ STACK_MEM_HI.toNat)
          (hHi : addr.toNat + 8 ≤ STACK_MEM_HI.toNat) :
          MemStackOr st (st.writeU64 addr v) (fun _ => False) := fun x hNot => by
        have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt fun hLt => hNot (.inl hLt)
        have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        exact (SymFrame.of_writeU64 st addr v).mem x fun hW => hW.elim
          (fun hLt => by omega)
          (fun hSpan => by
            have hSub := hSpan
            simp only [WSpan] at hSub
            have hxN := x.toNat_lt
            have haN := addr.toNat_lt
            omega)
      have hLo := hSetRoom.1
      have hTop := hSetRoom.2
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h40 : (40 : UInt64).toNat = 40 := rfl
      have hS1 : (settled.stackSp - 8).toNat = settled.stackSp.toNat - 8 :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
      have hS2 : (settled.stackSp - 8 - 40).toNat = settled.stackSp.toNat - 48 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hS1, h40]
        omega
      have hOff (o : UInt64) (ho : o.toNat ≤ 32) :
          (settled.stackSp - 8 - 40 + o).toNat = settled.stackSp.toNat - 48 + o.toNat := by
        have hAdd := u64_add_toNat_noWrap (a := settled.stackSp - 8 - 40) (b := o) (by
          have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
          omega)
        omega
      let ctx := settled.stackSp - 8 - 40
      let sArr := withStackSp settled (settled.stackSp - 8)
      let sFr0 := withStackSp (sArr.writeU64 (settled.stackSp - 8) mkt) ctx
      let sFr1 := sFr0.writeU64 ctx pid
      let sFr2 := sFr1.writeU64 (ctx + 8) (settled.stackSp - 8)
      let sFr3 := sFr2.writeU64 (ctx + 16) 1
      let sFr4 := sFr3.writeU64 (ctx + 24) trail
      have h0 : MemStackOr settled sArr (fun _ => False) := fun _ _ => rfl
      have h1 := hWr sArr (settled.stackSp - 8) mkt
        (by
          change (settled.stackSp - 8).toNat ≤ STACK_MEM_HI.toNat
          omega) (by omega)
      have h2 : MemStackOr (sArr.writeU64 (settled.stackSp - 8) mkt) sFr0 (fun _ => False) := fun _ _ => rfl
      have hCtx : ctx.toNat = settled.stackSp.toNat - 48 := hS2
      have hSp48 : ctx.toNat ≤ STACK_MEM_HI.toNat := by omega
      have h3 := hWr sFr0 ctx pid hSp48 (by omega)
      have h4 := hWr sFr1 (ctx + 8) (settled.stackSp - 8) hSp48 (by
        rw [hOff 8 (by decide)]
        omega)
      have h5 := hWr sFr2 (ctx + 16) 1 hSp48 (by
        rw [hOff 16 (by decide)]
        have : (16 : UInt64).toNat = 16 := rfl
        omega)
      have h6 := hWr sFr3 (ctx + 24) trail hSp48 (by
        rw [hOff 24 (by decide)]
        have : (24 : UInt64).toNat = 24 := rfl
        omega)
      have h7 := hWr sFr4 (ctx + 32) trailCnt hSp48 (by
        rw [hOff 32 (by decide)]
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
      exact h0.trans_same (h1.trans_same (h2.trans_same
        (h3.trans_same (h4.trans_same (h5.trans_same (h6.trans_same h7))))))
    obtain ⟨hFrF, hFrS⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by
      have := hFreshRoom.1
      have : (0 : UInt64).toNat = 0 := rfl
      omega) hFresh
    have hAfterMso : MemStackOr settled afterFresh (fun _ => False) :=
      hFreshMso1.trans_same (hFrF.mem.to_memStackOr hFreshRoom.2)
    have hAfterRoom : StackRoom afterFresh 64 :=
      ⟨by have := hFrS.1
          have := hFreshRoom.1
          have : (0 : UInt64).toNat = 0 := rfl
          omega,
       Nat.le_trans hFrS.2 hFreshRoom.2⟩
    have hLegSp : ∀ j : UInt64, j.toNat < 8 → SpanValid (legPtrAt victim.dataPtr j) Leg.size :=
      fun j hj => (q.layout.leg hj).vl
    have hLegAfter (j : UInt64) (hj : j.toNat < 8) :
        Leg.read afterFresh (legPtrAt victim.dataPtr j) = Leg.read settled (legPtrAt victim.dataPtr j) :=
      Leg.read_eq_of_memStackOr (hLegSp j hj) hAfterMso fun _ _ h => h
    refine ⟨rfl, fun totMm portEq sEq hMm hEq => ⟨?_, fun hNoWrap hNear => ?_⟩⟩
    rotate_left
    · obtain ⟨_, tgtMm, hT, hLtNear⟩ := hNear
      have hMso := eqLoop_mso_bs (idx := 0) (hAfterRoom.mono (Nat.le_refl _)) hEq
      have hLeg : Leg.read sEq (legPtrAt victim.dataPtr i) = Leg.read settled (legPtrAt victim.dataPtr i) :=
        (Leg.read_eq_of_memStackOr (hLegSp i hi) hMso fun _ _ h => h).trans (hLegAfter i hi)
      have hTgt : tgtMm = (Leg.read settled (legPtrAt victim.dataPtr i)).cachedMm := by
        rw [← hLeg]
        exact ((loadU64_ok_iff ..).mp hT).1
      have hNat := UInt64.lt_iff_toNat_lt.mp hLtNear
      rw [satAdd64_toNat_eq, hTgt, UInt64.toNat_div] at hNat
      change min (((PortfolioHeader.read settled victim.dataPtr).capital +
            (Leg.read settled (legPtrAt victim.dataPtr i)).lockedMm).toNat +
          (Leg.read settled (legPtrAt victim.dataPtr i)).posPnl.toNat) (2 ^ 64 - 1) <
        (Leg.read settled (legPtrAt victim.dataPtr i)).cachedMm.toNat / 2 at hNat
      change (PortfolioHeader.read settled victim.dataPtr).capital.toNat +
        (Leg.read settled (legPtrAt victim.dataPtr i)).lockedMm.toNat < 2 ^ 64 at hNoWrap
      change (Leg.read settled (legPtrAt victim.dataPtr i)).cachedMm.toNat ≤
        (PortfolioHeader.read settled victim.dataPtr).capital.toNat +
        (Leg.read settled (legPtrAt victim.dataPtr i)).lockedMm.toNat at hLeI
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hNoWrap] at hNat
      have := (Leg.read settled (legPtrAt victim.dataPtr i)).cachedMm.toNat_lt
      omega
    exact sumPortfolioEqLoop_ge_mm hLegSp hi
      (by have : (0 : UInt64).toNat = 0 := rfl
          exact hAfterRoom.mono (by omega))
      ⟨fun _ => by
        rw [hLegAfter i hi]
        have : (0 : UInt64).toNat = 0 := rfl
        change (Leg.read settled (legPtrAt victim.dataPtr i)).cachedMm.toNat ≤
          (PortfolioHeader.read settled victim.dataPtr).capital.toNat +
          (Leg.read settled (legPtrAt victim.dataPtr i)).lockedMm.toNat at hLeI
        split
        · change (0 : UInt64).toNat + _ ≤ (PortfolioHeader.read settled victim.dataPtr).capital.toNat
          omega
        · change (0 : UInt64).toNat + 0 ≤ (PortfolioHeader.read settled victim.dataPtr).capital.toNat
          omega, fun hLt => by
        have : (0 : UInt64).toNat = 0 := rfl
        omega⟩
      (by rw [hLegAfter i hi]
          exact hBkI)
      (fun j hj hne hA hS => by
        rw [hLegAfter j hj] at hA hS ⊢
        exact hSib j hj hne hA hS)
      hMm hEq) post2

/-! ## 3. Winner payout: the exact pro-rata credit (compiled `handleClaimResolved`) -/

/-- **Promise (compiled Op 17).** Take the accounts this input parses to and the leg `i` its `findLegLoop`
    selects on the resolved market. Under the ASSUMED layout and 8 bytes of stack, the portfolio's capital at
    `post` is its capital at entry plus exactly `resolvedPayout` (`posPnl * resolvedNum / resolvedDen`, the
    haircut ratio stored at resolution), and the claimed leg's `posPnl` is zeroed at `post` (no double claim:
    `resolvedPayout` at `post` is `0`). The handler's final dust sweep is included: it keeps the portfolio. -/
theorem handleClaimResolved_exact_payout {input : Ptr} {s post : SvmState}
    (layout : ∀ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed →
      PFrame dex.dataPtr mkt.dataPtr pfl.dataPtr ∧ StackRoom parsed 8)
    (h : handleClaimResolved input s = .ok () post) :
    ∃ (dex mkt pfl : AccountView) (slice : LeanSVM.ByteSlice) (pid : Ptr) (parsed : SvmState) (i : UInt64),
      DexMarketPortfolioAccs.unpack input s = .ok (dex, mkt, pfl, slice, pid) parsed ∧
      findLegLoop pfl.dataPtr (Market.read parsed mkt.dataPtr).marketId 0 parsed = .ok i parsed ∧ i.toNat < 8 ∧
      (Market.read parsed mkt.dataPtr).status = STATUS_RESOLVED ∧
      (PortfolioHeader.read post pfl.dataPtr).capital.toNat =
        (PortfolioHeader.read parsed pfl.dataPtr).capital.toNat +
          resolvedPayout (Market.read parsed mkt.dataPtr) (legAt parsed pfl.dataPtr i) ∧
      (legAt post pfl.dataPtr i).posPnl = 0 ∧
      resolvedPayout (Market.read post mkt.dataPtr) (legAt post pfl.dataPtr i) = 0 := by
  obtain ⟨dex, mkt, pfl, slice, pid, parsed, i, hParse, hFind, hi, hRes, -, -, hPay⟩ := handleClaimResolved_spec h
  obtain ⟨pf, room⟩ := layout _ _ _ _ _ _ hParse
  exact ⟨dex, mkt, pfl, slice, pid, parsed, i, hParse, hFind, hi, hRes, (hPay pf room).2⟩

end Percolator.Verify.PromiseCoreBackwardSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreBackwardSafety."
