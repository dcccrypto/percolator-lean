/- Runtime metadata preserved before the liquidation fee CPI. -/
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.MonadPres
namespace Percolator.Verify.TypedLiqMeta
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.TradeAndLiqOps
theorem mp_addErr (b o d e : UInt64) : SvmMetaPres (addU64AtErr b o d e) := fun _ _ _ h =>
  (addU64AtErr_ok_iff _ _ _ _ _ _ _).mp h |>.2.2.2 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem mp_trail (c k n : Ptr) : SvmMetaPres (findMktInTrailLoop c k n) :=
  SvmMetaPres.of_pureM fun _ _ _ h => (TypedTradeAndLiqSpecs.findMktInTrailLoop_readback h).1
/-! ### Caller-privilege preservation (parallel to `SvmMetaPres`) -/
def PrivPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.callerSlotPrivileges = s.callerSlotPrivileges
namespace PrivPres
theorem of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : PrivPres m :=
  fun s a s' h => by rw [hp s a s' h]
theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : PrivPres m) (hf : ∀ a, PrivPres (f a)) : PrivPres (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hf a s1 b s' h2).trans (hm s a s1 h1)
theorem ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : PrivPres a) (hb : PrivPres b) : PrivPres (if p then a else b) := by
  split
  · exact ha
  · exact hb
theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : PrivPres t) (he : PrivPres e) : PrivPres (if b then t else e) := by
  cases b
  · exact he
  · exact ht
theorem dite {α : Type} (p : Prop) [Decidable p] {a : p → SolanaM α} {b : ¬p → SolanaM α}
    (ha : ∀ h, PrivPres (a h)) (hb : ∀ h, PrivPres (b h)) : PrivPres (if h : p then a h else b h) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›
theorem st8 (p o : UInt64) (v : UInt8) : PrivPres (storeU8 p o v) := fun _ _ _ h => by
  rw [(storeU8_ok_iff ..).mp h]
  rfl
theorem st32 (p o : UInt64) (v : UInt32) : PrivPres (storeU32 p o v) := fun _ _ _ h => by
  rw [(storeU32_ok_iff ..).mp h]
  rfl
theorem st64 (p o v : UInt64) : PrivPres (storeU64 p o v) := fun _ _ _ h => by
  rw [(storeU64_ok_iff ..).mp h]
  rfl
theorem add64 (b o d : UInt64) : PrivPres (addU64At b o d) := fun _ _ _ h => by
  rcases (addU64At_ok_iff ..).mp h with ⟨-, -, -, rfl⟩
  rfl
theorem addErr (b o d e : UInt64) : PrivPres (addU64AtErr b o d e) := fun _ _ _ h => by
  rcases (addU64AtErr_ok_iff ..).mp h with ⟨-, -, -, rfl⟩
  rfl
theorem sub64 (b o d e : UInt64) : PrivPres (subU64At b o d e) := fun _ _ _ h => by
  rcases (subU64At_ok_iff ..).mp h with ⟨-, -, -, rfl⟩
  rfl
theorem stackAlloc (n : UInt64) : PrivPres (LeanSVM.stackAlloc n) := fun _ _ _ h => by
  cases h
  rfl
theorem sysGetClock (o : UInt64) : PrivPres (LeanSVM.sysGetClock o) := by
  intro s r s' h
  unfold LeanSVM.sysGetClock at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
    · cases h
      rfl
theorem clockSlot (err : UInt64) : PrivPres (LeanSVM.Verify.getClockSlotWithErr err) :=
  .bind (stackAlloc 40) fun _ => .bind (sysGetClock _) fun _ =>
    .bind (of_pureM (PureM.require _ _)) fun _ => of_pureM (PureM.rawLoadU64 _)
theorem md (a b d : UInt64) : PrivPres (Math.mulDiv64 a b d) := by
  intro s q s' h
  rcases mulDiv64_state_eq a b d q s s' h with rfl | rfl
  · rfl
  · rfl
theorem mdc (a b denom : UInt64) : PrivPres (Math.mulDiv64Ceil a b denom) := by
  intro s q s' h
  unfold Math.mulDiv64Ceil at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h
      cases h
      rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : Math.mulDiv64 a b denom s with
      | err c st =>
        rw [hmd] at h
        cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have first := md a b denom s q0 s1 hmd
        split at h
        · split at h
          · cases h
            exact first
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h
            subst hs'
            exact first
        · split at h
          · cases h
            exact first
          · have hs' := PureM.checkedAdd64 q0 1 s1 q s' h
            subst hs'
            exact first
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
end PrivPres
set_option hygiene false in
local macro "meta_rule" : tactic => `(tactic| with_reducible first
  | exact SvmMetaPres.of_pureM SvmPeel.PureOp.pureM
  | apply SvmMetaPres.bind | apply SvmMetaPres.ite | apply SvmMetaPres.cond | apply SvmMetaPres.dite
  | exact SvmMetaPres.st64 _ _ _ | exact SvmMetaPres.st8 _ _ _ | exact SvmMetaPres.st32 _ _ _
  | exact mp_addErr _ _ _ _ | exact SvmMetaPres.add64 _ _ _ | exact SvmMetaPres.sub64 _ _ _ _
  | exact SvmMetaPres.md _ _ _ | exact SvmMetaPres.mdc _ _ _ | exact SvmMetaPres.stackAlloc _
  | exact mp_eqc _ _ _ | exact mp_cmaf _ _ _ _ _ _ | exact mp_sEff _ _ _ | exact mp_lcc _ _ _
  | exact SvmMetaPres.of_pureM (TypedTradeWire3.findMktInArrLoop_pure ..)
  | exact mp_trail _ _ _
  | exact SvmMetaPres.sysGetClock _ | exact hrec | intro _)
theorem mp_eqc (a b c : UInt64) : SvmMetaPres (effQtyCeil a b c) := by
  unfold effQtyCeil
  ikunf
  repeat' meta_rule
theorem mp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : SvmMetaPres (sideEffQty m s r) := by
  unfold sideEffQty
  ikunf
  repeat' meta_rule
theorem mp_cmaf (a b c d e f : UInt64) : SvmMetaPres (computeMarginWithAdlFloor a b c d e f) := by
  unfold computeMarginWithAdlFloor computeMarginReq
  ikunf
  repeat' meta_rule
theorem mp_lcc (a b c : UInt64) : SvmMetaPres (legCloseCap a b c) := by
  unfold legCloseCap
  ikunf
  repeat' meta_rule
theorem mp_clock : SvmMetaPres Core.Kernels.getClockSlot := by
  simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, UInt64.add_zero]
    using SvmMetaPres.getClockSlotWithErr Err.invalidAccountData
theorem mp_settle (d m p i c : UInt64) (ab : Bool) : SvmMetaPres (settleAndRefreshLeg d m p i c ab) := by
  unfold settleAndRefreshLeg mulDiv64Sat creditSatGain mulDiv64CeilSat settleFirewallLoss writeOffShortfall
    creditMarketFromLoser realizeWinnerPnl realizeFrontedPnl syncLegMargins activeEffQty
  ikunf
  repeat' meta_rule
theorem mp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → SvmMetaPres (checkAllLegsFreshLoop p c cs idx rl) := by
  rintro - idx -
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [checkAllLegsFreshLoop, dite_eq_left h]
    exact SvmMetaPres.pure _
  | case2 idx _ hrec =>
    rw [checkAllLegsFreshLoop]
    unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart
      FreshCtx.get_trailCnt verifyLegFreshAgainstMkt requireYoungPrice checkOracleFresh requireKeyEq pubkeyEq mulDiv64CeilSat
    ikunf
    repeat' meta_rule
private theorem pp_trail (c k n : Ptr) : PrivPres (findMktInTrailLoop c k n) :=
  PrivPres.of_pureM fun _ _ _ h => (TypedTradeAndLiqSpecs.findMktInTrailLoop_readback h).1
set_option hygiene false in
local macro "priv_rule" : tactic => `(tactic| with_reducible first
  | exact PrivPres.of_pureM SvmPeel.PureOp.pureM
  | apply PrivPres.bind | apply PrivPres.ite | apply PrivPres.cond | apply PrivPres.dite
  | exact PrivPres.st64 _ _ _ | exact PrivPres.st8 _ _ _ | exact PrivPres.st32 _ _ _
  | exact PrivPres.addErr _ _ _ _ | exact PrivPres.add64 _ _ _ | exact PrivPres.sub64 _ _ _ _
  | exact PrivPres.md _ _ _ | exact PrivPres.mdc _ _ _ | exact PrivPres.stackAlloc _
  | exact pp_eqc _ _ _ | exact pp_cmaf _ _ _ _ _ _ | exact pp_sEff _ _ _ | exact pp_lcc _ _ _
  | exact PrivPres.of_pureM (TypedTradeWire3.findMktInArrLoop_pure ..)
  | exact pp_trail _ _ _
  | exact PrivPres.sysGetClock _ | exact hrec | intro _)
theorem pp_eqc (a b c : UInt64) : PrivPres (effQtyCeil a b c) := by
  unfold effQtyCeil
  ikunf
  repeat' priv_rule
theorem pp_sEff (m : UInt64) (s : UInt8) (r : UInt64) : PrivPres (sideEffQty m s r) := by
  unfold sideEffQty
  ikunf
  repeat' priv_rule
theorem pp_cmaf (a b c d e f : UInt64) : PrivPres (computeMarginWithAdlFloor a b c d e f) := by
  unfold computeMarginWithAdlFloor computeMarginReq
  ikunf
  repeat' priv_rule
theorem pp_lcc (a b c : UInt64) : PrivPres (legCloseCap a b c) := by
  unfold legCloseCap
  ikunf
  repeat' priv_rule
theorem pp_clock : PrivPres Core.Kernels.getClockSlot := by
  simpa only [Core.Kernels.getClockSlot, getClockSlotWithErr, getClock, loadU64, UInt64.add_zero]
    using PrivPres.clockSlot Err.invalidAccountData
theorem pp_settle (d m p i c : UInt64) (ab : Bool) : PrivPres (settleAndRefreshLeg d m p i c ab) := by
  unfold settleAndRefreshLeg mulDiv64Sat creditSatGain mulDiv64CeilSat settleFirewallLoss writeOffShortfall
    creditMarketFromLoser realizeWinnerPnl realizeFrontedPnl syncLegMargins activeEffQty
  ikunf
  repeat' priv_rule
theorem pp_cafl (p c cs : UInt64) (rl : Bool) :
    ∀ (n : Nat) (idx : UInt64), (MAX_LEGS - idx).toNat = n → PrivPres (checkAllLegsFreshLoop p c cs idx rl) := by
  rintro - idx -
  induction idx using checkAllLegsFreshLoop.induct p with
  | case1 idx h =>
    rw [checkAllLegsFreshLoop, dite_eq_left h]
    exact PrivPres.of_pureM (PureM.pure _)
  | case2 idx _ hrec =>
    rw [checkAllLegsFreshLoop]
    unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr FreshCtx.get_trailStart
      FreshCtx.get_trailCnt verifyLegFreshAgainstMkt requireYoungPrice checkOracleFresh requireKeyEq pubkeyEq mulDiv64CeilSat
    ikunf
    repeat' priv_rule
structure MPq (s s' : SvmState) : Prop where
  cpi : s'.cpiHandler = s.cpiHandler
  caller : s'.callerProgramId = s.callerProgramId
  priv : s'.callerSlotPrivileges = s.callerSlotPrivileges
theorem MPq.trans {s1 s2 s3 : SvmState} (h1 : MPq s1 s2) (h2 : MPq s2 s3) : MPq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3⟩
theorem MPq.of_pres {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) (hq : PrivPres m) {s s' : SvmState} {a : α}
    (h : m s = .ok a s') : MPq s s' := ⟨hp.cpiHandler h, hp.callerProgramId h, hq s a s' h⟩
end Percolator.Verify.TypedLiqMeta
