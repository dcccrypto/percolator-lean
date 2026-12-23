import Percolator.Verify.TypedOp23SettledSpMeta

/-!
Unconditional `SpMeta` (`slot` + 8-byte `stackSp` alignment) for reducing-close Core kernels
(`settleAndRefreshLeg`, `bilateralReduceCore`, `applyExecSpread`, `requirePortfolioIm`,
and `tradeCore` mode 1).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23SettledSpMeta2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedOp23SettledSpMeta

private theorem psm_ite {α : Type} {c : Prop} [Decidable c] {a b : SolanaM α}
    (ha : PresSpMeta a) (hb : PresSpMeta b) : PresSpMeta (if c then a else b) :=
  PresSpMeta.ite (fun _ => ha) (fun _ => hb)

local macro "spmeta_struct" : tactic => `(tactic|
  first
  | with_reducible apply PresSpMeta.bind
  | with_reducible apply psm_ite
  | intro _
  | with_reducible apply PresSpMeta.pure
  | with_reducible apply PresSpMeta.solPure
  | with_reducible apply PresSpMeta.req
  | with_reducible apply PresSpMeta.fail)

local macro "spmeta_mem" : tactic => `(tactic|
  first
  | apply spMeta_loadU64
  | apply spMeta_storeU64
  | apply spMeta_loadU8
  | apply spMeta_storeU8)

private theorem spMeta_legRequireMarket (lp mk err : UInt64) :
    PresSpMeta (Leg.require_market lp mk err) := by
  unfold Leg.require_market
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_requireKeyEq
    | with_reducible apply spMeta_rawLoadU8
    | with_reducible apply spMeta_rawLoadU64
    | spmeta_mem

private theorem spMeta_syncLegMargins (m p sl cs : UInt64) :
    PresSpMeta (syncLegMargins m p sl cs) := by
  unfold syncLegMargins activeEffQty
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_effQtyCeil
    | with_reducible apply spMeta_computeMarginWithAdlFloor
    | with_reducible apply spMeta_checkedAdd64
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_creditMarketFromLoser (d m c : UInt64) :
    PresSpMeta (creditMarketFromLoser d m c) := by
  unfold creditMarketFromLoser
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_checkedAdd64
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | spmeta_mem

private theorem spMeta_writeOffShortfall (d m sf : UInt64) (ab : Bool) :
    PresSpMeta (writeOffShortfall d m sf ab) := by
  unfold writeOffShortfall
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_creditMarketFromLoser
    | apply spMeta_subU64At
    | spmeta_mem

private theorem spMeta_settleFirewallLoss (d m p lp pp l : UInt64) (ab : Bool) :
    PresSpMeta (settleFirewallLoss d m p lp pp l ab) := by
  unfold settleFirewallLoss
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_creditMarketFromLoser
    | with_reducible apply spMeta_writeOffShortfall
    | apply spMeta_subU64At
    | spmeta_mem

private theorem spMeta_realizeFrontedPnl (d m f pp rp tp ai : UInt64) :
    PresSpMeta (realizeFrontedPnl d m f pp rp tp ai) := by
  unfold realizeFrontedPnl
  refine .bind (spMeta_checkedAdd64 ..) fun _ => psm_ite ?_ (.pure _)
  dsimp only
  refine psm_ite (.bind (spMeta_subU64At ..) fun _ => .bind (spMeta_subU64At ..) fun _ => ?_) ?_
  all_goals
    exact psm_ite (.bind (spMeta_subU64At ..) fun _ => .bind (spMeta_subU64At ..) fun _ =>
      .bind (spMeta_addU64At ..) fun _ => .bind (spMeta_loadU64 ..) fun _ =>
      .bind (spMeta_storeU64 ..) fun _ => .bind (spMeta_addU64At ..) fun _ =>
      .bind (spMeta_addU64At ..) fun _ => .bind (spMeta_subU64At ..) fun _ => .pure _)
      (.bind (spMeta_addU64At ..) fun _ => .bind (spMeta_addU64At ..) fun _ =>
        .bind (spMeta_subU64At ..) fun _ => .pure _)

private theorem spMeta_realizeWinnerPnl (d m f pp : UInt64) :
    PresSpMeta (realizeWinnerPnl d m f pp) := by
  unfold realizeWinnerPnl
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_realizeFrontedPnl
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_checkedAdd64
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU16
    | spmeta_mem

private theorem spMeta_settleAndRefreshLeg (d m p sl cs : UInt64) (ab : Bool) :
    PresSpMeta (settleAndRefreshLeg d m p sl cs ab) := by
  unfold settleAndRefreshLeg creditSatGain
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_mulDiv64Sat
    | with_reducible apply spMeta_mulDiv64CeilSat
    | with_reducible apply spMeta_settleFirewallLoss
    | with_reducible apply spMeta_realizeWinnerPnl
    | with_reducible apply spMeta_syncLegMargins
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_sideCapAndRedU64 (a b c d : UInt64) :
    PresSpMeta (sideCapAndRedU64 a b c d) := by
  unfold sideCapAndRedU64 proportionalRawRedU64
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_mulDiv64Ceil

/-- The straight-line write tail of `bilateralReduceCore` (`TypedKernelInvPfl.reductionTail`). -/
private theorem spMeta_reductionTail (m p q i j x y slot oiL oiS rL rS adlL adlS : UInt64) :
    PresSpMeta (TypedKernelInvPfl.reductionTail m p q i j x y slot oiL oiS rL rS adlL adlS) := by
  unfold TypedKernelInvPfl.reductionTail debitLegRaw
  repeat
    first
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_legCloseCap
    | with_reducible apply spMeta_syncLegMargins
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_checkedSub64
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_bilateralReduceCore (m pL pS sL sS q rL rS cs : UInt64) (ab : Bool) :
    PresSpMeta (bilateralReduceCore m pL pS sL sS q rL rS cs ab) := by
  unfold bilateralReduceCore
  simp only [← TypedKernelInvPfl.reductionTail.eq_def]
  unfold deriveAdlU64
  repeat
    first
    | with_reducible apply spMeta_reductionTail
    | with_reducible apply PresSpMeta.bind
    | with_reducible apply psm_ite
    | intro _
    | with_reducible apply spMeta_legCloseCap
    | with_reducible apply spMeta_syncLegMargins
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_checkedSub64
    | with_reducible apply PresSpMeta.pure
    | with_reducible apply PresSpMeta.solPure
    | with_reducible apply PresSpMeta.req
    | apply spMeta_addU64At
    | apply spMeta_subU64At
    | apply spMeta_loadU8
    | apply spMeta_loadU64
    | apply spMeta_storeU8
    | apply spMeta_storeU64

private theorem spMeta_applyExecSpread (m pL pS q px : UInt64) (cl : Bool) :
    PresSpMeta (applyExecSpread m pL pS q px cl) := by
  unfold applyExecSpread
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_mulDiv64
    | with_reducible apply spMeta_mulDiv64Ceil
    | apply spMeta_addU64At
    | spmeta_mem

private theorem spMeta_verifyLegMktFresh (p lp fc cs : UInt64) (rl : Bool) :
    PresSpMeta (verifyLegMktFresh p lp fc cs rl) := by
  unfold verifyLegMktFresh verifyLegFreshAgainstMkt requireYoungPrice checkOracleFresh
  repeat
    first
    | spmeta_struct
    | with_reducible apply spMeta_findMktInArrLoop
    | with_reducible apply spMeta_findMktInTrailLoop
    | with_reducible apply spMeta_requireKeyEq
    | with_reducible apply spMeta_pubkeyEq
    | with_reducible apply spMeta_effQtyCeil
    | with_reducible apply spMeta_computeMarginWithAdlFloor
    | with_reducible apply spMeta_mulDiv64CeilSat
    | with_reducible apply spMeta_checkedAdd64
    | with_reducible apply spMeta_rawLoadU8
    | with_reducible apply spMeta_rawLoadU64
    | apply spMeta_loadU16
    | apply spMeta_loadU32
    | spmeta_mem

private theorem spMeta_checkAllLegsFreshLoop (p fc cs idx : UInt64) (rl : Bool) :
    PresSpMeta (checkAllLegsFreshLoop p fc cs idx rl) := by
  induction hn : (MAX_LEGS - idx).toNat generalizing idx with
  | zero =>
    unfold checkAllLegsFreshLoop
    exact .ite (fun _ => .pure _) (fun h => by
      exfalso
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
      have hsub := UInt64.toNat_sub_of_le MAX_LEGS idx (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      omega)
  | succ k ih =>
    unfold checkAllLegsFreshLoop
    refine .ite (fun _ => .pure _) (fun h => ?_)
    have hStep : PresSpMeta (checkAllLegsFreshLoop p fc cs (idx + 1) rl) := ih (idx + 1) (by
      have hlt : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hge => h (UInt64.le_iff_toNat_le.mpr hge))
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hmax : MAX_LEGS.toNat = 8 := rfl
      have hadd : (idx + 1).toNat = idx.toNat + 1 := u64_add_toNat_noWrap (by omega)
      have hs1 := UInt64.toNat_sub_of_le MAX_LEGS idx (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt))
      have hs2 := UInt64.toNat_sub_of_le MAX_LEGS (idx + 1) (UInt64.le_iff_toNat_le.mpr (by omega))
      omega)
    repeat
      first
      | spmeta_struct
      | exact hStep
      | with_reducible apply spMeta_verifyLegMktFresh
      | spmeta_mem

theorem spMeta_requirePortfolioIm (p fc cs : UInt64) : PresSpMeta (requirePortfolioIm p fc cs) := by
  unfold requirePortfolioIm
  exact .bind (spMeta_checkAllLegsFreshLoop ..) fun _ =>
    .bind (spMeta_loadU64 ..) fun _ => .bind (spMeta_loadU64 ..) fun _ =>
    .bind (spMeta_checkedAdd64 ..) fun _ => .bind (spMeta_loadU64 ..) fun _ => .req ..

theorem spMeta_settleAndRefreshLeg_pub (d m p sl cs : UInt64) (ab : Bool) :
    PresSpMeta (settleAndRefreshLeg d m p sl cs ab) := spMeta_settleAndRefreshLeg d m p sl cs ab
theorem spMeta_sideCapAndRedU64_pub (a b c d : UInt64) :
    PresSpMeta (sideCapAndRedU64 a b c d) := spMeta_sideCapAndRedU64 a b c d
theorem spMeta_bilateralReduceCore_pub (m pL pS sL sS q rL rS cs : UInt64) (ab : Bool) :
    PresSpMeta (bilateralReduceCore m pL pS sL sS q rL rS cs ab) :=
  spMeta_bilateralReduceCore m pL pS sL sS q rL rS cs ab
theorem spMeta_applyExecSpread_pub (m pL pS q px : UInt64) (cl : Bool) :
    PresSpMeta (applyExecSpread m pL pS q px cl) := spMeta_applyExecSpread m pL pS q px cl
theorem spMeta_legRequireMarket_pub (lp mk err : UInt64) :
    PresSpMeta (Leg.require_market lp mk err) := spMeta_legRequireMarket lp mk err

end Percolator.Verify.TypedOp23SettledSpMeta2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23SettledSpMeta2."
