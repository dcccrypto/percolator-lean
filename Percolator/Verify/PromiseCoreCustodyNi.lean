/-
  Percolator.Verify.PromiseCoreCustodyNi
  Owner-scoped custody and non-interference promises of the Core model (`PromiseCoreWorld`):
  * `other_users_cannot_reduce_flat_cash`: no history of actions that `u` did not sign can lower a
    flat user's cash, open a position for them, or bind a matcher to them.
  * `withdrawal_requires_owner_signature`: a withdraw from `u`'s portfolio is signed by `u`, in any state.
  * `hostile_sibling_cannot_touch_locked_mm`: an action on market `m₂` leaves every `m₁` leg's locked margin.
  * `hostile_counterparty_cannot_unilaterally_modify_flat`: one unsigned action cannot open, close,
    reprice or debit a flat portfolio. `trade_requires_signature_or_opt_in` is the non-flat variant.
-/
import Percolator.Verify.PromiseCoreWorld

namespace Percolator.Verify.PromiseCoreCustodyNi

open LeanSVM LeanSVM.Verify Percolator.Verify.AbstractWorld Percolator.Verify.PromiseCoreWorld

/-! ## 1. Flat portfolios and the frame relation -/

theorem flat_legs_nil {p : Portfolio} (h : p.Flat) : p.legs = [] := List.eq_nil_of_length_eq_zero h.1

/-- A flat portfolio has no leg on any market, so no leg-scoped action can target it. -/
theorem flat_no_leg {p : Portfolio} (h : p.Flat) (m : Pubkey) : ¬ p.HasLeg m := by
  rintro ⟨l, hl, -⟩
  rw [flat_legs_nil h] at hl
  exact List.not_mem_nil hl

/-- `u` is still registered, with the same legs and matcher, and at least as much cash. -/
def Kept (u : Pubkey) (w w' : CoreWorld) : Prop :=
  u ∈ w'.users ∧ (w'.pfl u).legs = (w.pfl u).legs ∧
  (w'.pfl u).delegatedMatcher = (w.pfl u).delegatedMatcher ∧ (w.pfl u).cash ≤ (w'.pfl u).cash

theorem kept_of_eq {u : Pubkey} {w w' : CoreWorld} (hU : u ∈ w'.users) (hP : w'.pfl u = w.pfl u) : Kept u w w' :=
  ⟨hU, congrArg _ hP, congrArg _ hP, Nat.le_of_eq (congrArg Portfolio.cash hP).symm⟩

theorem Kept.flat {u : Pubkey} {w w' : CoreWorld} (hK : Kept u w w') (hFlat : (w.pfl u).Flat) : (w'.pfl u).Flat := by
  unfold Portfolio.Flat Portfolio.openPositions Portfolio.lockedMm at hFlat ⊢
  rw [hK.2.1, hK.2.2.1]
  exact hFlat

/-- Settling another portfolio does not touch `u`'s portfolio. -/
theorem settle_pfl_other {w : CoreWorld} {u v m to : Pubkey} {mk : CoreMarket} {o : Outcome} {out : Nat}
    (hne : u ≠ v) : (w.settle v m mk o out to).pfl u = w.pfl u := by
  simp [CoreWorld.settle, put, hne]

/-! ## 2. One unsigned action cannot modify a flat portfolio -/

/-- PROMISE: if `u` did not sign action `a` and `u`'s portfolio is flat (no positions, no locked
    margin, no delegated matcher), then `a` cannot open, close or reprice anything for `u`, cannot
    bind a matcher, and cannot debit `u`'s cash. Covers every broad action, keepers included. -/
theorem hostile_counterparty_cannot_unilaterally_modify_flat {a : CoreAction} {w w' : CoreWorld} {u : Pubkey}
    (hStep : CoreStep a w w') (hSig : u ∉ a.signers) (hReg : u ∈ w.users) (hFlat : (w.pfl u).Flat) :
    Kept u w w' := by
  cases hStep with
  | initPortfolio v _ _ =>
    have hne : u ≠ v := fun h => hSig (by simp [CoreAction.signers, h])
    exact kept_of_eq (List.mem_cons_of_mem _ hReg) (by simp [put, hne])
  | deposit s v amt _ _ =>
    by_cases hv : u = v
    · subst hv
      exact ⟨hReg, by simp [put], by simp [put], by simp [put]⟩
    · exact kept_of_eq hReg (by simp [put, hv])
  | withdraw s v amt hOwner _ _ _ _ _ _ =>
    have hne : u ≠ v := fun h => hSig (by simp [CoreAction.signers, hOwner, h])
    exact kept_of_eq hReg (by simp [put, hne])
  | trade taker maker m makerSigned mk o₁ o₂ hAuth _ _ _ _ _ _ =>
    have hT : u ≠ taker := by
      rintro rfl
      cases makerSigned
      all_goals simp [CoreAction.signers] at hSig
    have hM : u ≠ maker := by
      rintro rfl
      rcases hAuth with rfl | hDel
      · simp [CoreAction.signers] at hSig
      · exact hDel hFlat.2.2
    exact kept_of_eq hReg ((settle_pfl_other hM).trans (settle_pfl_other hT))
  | liquidate keeper target m payout mk o _ _ hUnhealthy _ =>
    have hne : u ≠ target := by
      rintro rfl
      obtain ⟨l, hl, hm, -⟩ := hUnhealthy
      exact flat_no_leg hFlat m ⟨l, hl, hm⟩
    exact kept_of_eq hReg (settle_pfl_other hne)
  | refreshLeg s v m mk o hLeg _ =>
    have hne : u ≠ v := by
      rintro rfl
      rcases hLeg with hLeg | rfl
      · exact flat_no_leg hFlat m hLeg
      · simp [CoreAction.signers] at hSig
    exact kept_of_eq hReg (settle_pfl_other hne)
  | clearDeadLeg s v m mk o hLeg _ =>
    exact kept_of_eq hReg (settle_pfl_other fun h => flat_no_leg hFlat m (h ▸ hLeg))
  | claimResolved s v m mk o _ hLeg _ =>
    exact kept_of_eq hReg (settle_pfl_other fun h => flat_no_leg hFlat m (h ▸ hLeg))
  | closePortfolio s v hOwner _ _ _ =>
    have hne : u ≠ v := fun h => hSig (by simp [CoreAction.signers, hOwner, h])
    exact kept_of_eq ((List.mem_erase_of_ne hne).mpr hReg) rfl
  | setDelegate s v matcher hOwner _ =>
    have hne : u ≠ v := fun h => hSig (by simp [CoreAction.signers, hOwner, h])
    exact kept_of_eq hReg (by simp [put, hne])
  | _ => exact kept_of_eq hReg rfl

/-- PROMISE (non-flat variant): a trade changes portfolio `u` only if `u` signed it or `u` has opted
    in by delegating a matcher. A hostile counterparty cannot trade against anyone else. -/
theorem trade_requires_signature_or_opt_in {taker maker m u : Pubkey} {makerSigned : Bool} {w w' : CoreWorld}
    (hStep : CoreStep (.trade taker maker m makerSigned) w w') (hChanged : w'.pfl u ≠ w.pfl u) :
    u ∈ (CoreAction.trade taker maker m makerSigned).signers ∨ (w.pfl u).delegatedMatcher ≠ none := by
  cases hStep with
  | trade _ _ _ _ mk o₁ o₂ hAuth _ _ _ _ _ _ =>
    by_cases hT : u = taker
    · subst hT
      cases makerSigned
      all_goals simp [CoreAction.signers]
    · by_cases hM : u = maker
      · subst hM
        rcases hAuth with rfl | hDel
        · simp [CoreAction.signers]
        · exact .inr hDel
      · exact absurd ((settle_pfl_other hM).trans (settle_pfl_other hT)) hChanged

/-! ## 3. Other users cannot reduce a flat user's cash -/

/-- Histories in which `u` signs nothing: other users, keepers, authorities and external noise. -/
abbrev OtherUsersTrace (u : Pubkey) : CoreWorld → CoreWorld → Prop :=
  AbstractTrace fun w w' => ∃ a, u ∉ a.signers ∧ CoreStep a w w'

theorem OtherUsersTrace.toCoreTrace {u : Pubkey} {w w' : CoreWorld} (hTr : OtherUsersTrace u w w') :
    CoreTrace w w' := by
  induction hTr with
  | refl => exact .refl _
  | step _ hStep ih => exact .step ih (hStep.elim fun a h => ⟨a, h.2⟩)

/-- PROMISE: across ANY sequence of actions not signed by `u`, a flat user stays registered and flat,
    and their cash never goes down. Nobody else can spend, lock or steal a flat user's funds. -/
theorem other_users_cannot_reduce_flat_cash {u : Pubkey} {w w' : CoreWorld} (hTr : OtherUsersTrace u w w')
    (hReg : u ∈ w.users) (hFlat : (w.pfl u).Flat) :
    u ∈ w'.users ∧ (w'.pfl u).Flat ∧ (w.pfl u).cash ≤ (w'.pfl u).cash := by
  induction hTr with
  | refl => exact ⟨hReg, hFlat, Nat.le_refl _⟩
  | step _ hStep ih =>
    obtain ⟨hReg₂, hFlat₂, hCash₂⟩ := ih
    obtain ⟨a, hSig, hS⟩ := hStep
    have hK := hostile_counterparty_cannot_unilaterally_modify_flat hS hSig hReg₂ hFlat₂
    exact ⟨hK.1, hK.flat hFlat₂, Nat.le_trans hCash₂ hK.2.2.2⟩

/-! ## 4. Withdrawals need the owner's signature -/

/-- PROMISE: in ANY state (oracle outage and wind-down included) a successful withdraw from `u`'s
    portfolio was signed by `u`. -/
theorem withdrawal_requires_owner_signature {s u : Pubkey} {amt : Nat} {w w' : CoreWorld}
    (hStep : CoreStep (.withdraw s u amt) w w') : s = u := by
  cases hStep with
  | withdraw _ _ _ hOwner _ _ _ _ _ _ => exact hOwner

/-- Contrapositive: a third party has no successful withdraw step against `u`. -/
theorem third_party_cannot_withdraw {s u : Pubkey} {amt : Nat} {w : CoreWorld} (hne : s ≠ u) :
    ¬ ∃ w', CoreStep (.withdraw s u amt) w w' :=
  fun ⟨_, hStep⟩ => hne (withdrawal_requires_owner_signature hStep)

/-! ## 5. Sibling markets cannot touch a leg's locked margin -/

/-- The market an action is scoped to, if any. -/
def marketOf : CoreAction → Option Pubkey
  | .trade _ _ m _ | .liquidate _ _ m _ | .refreshLeg _ _ m | .clearDeadLeg _ _ m | .claimResolved _ _ m => some m
  | .updateOracle _ m _ _ | .startWindDown _ m | .resolveMarket _ m => some m
  | _ => none

/-- A settlement on market `m` keeps every portfolio's locked margin on any other market `m₁`. -/
theorem settle_lockedMmOn {w : CoreWorld} {u m to m₁ : Pubkey} {mk : CoreMarket} {o : Outcome} {out : Nat}
    (h : SettleOk w u m mk o out) (hne : m₁ ≠ m) (v : Pubkey) :
    ((w.settle u m mk o out to).pfl v).lockedMmOn m₁ = (w.pfl v).lockedMmOn m₁ := by
  by_cases hv : v = u
  · subst hv
    simp only [CoreWorld.settle, put, ↓reduceIte, Portfolio.lockedMmOn, h.otherLegsKept m₁ hne]
  · rw [settle_pfl_other hv]

/-- PROMISE: an action on market `m₂` (trade, liquidation with its ADL and bad-debt waterfall, refresh,
    dead-leg clear, resolved claim, oracle update, wind-down, resolve) cannot mutate or reduce the
    margin locked in ANY portfolio's leg on a different market `m₁`. -/
theorem hostile_sibling_cannot_touch_locked_mm {a : CoreAction} {w w' : CoreWorld} {m₁ m₂ : Pubkey}
    (hStep : CoreStep a w w') (hMkt : marketOf a = some m₂) (hne : m₁ ≠ m₂) (u : Pubkey) :
    (w'.pfl u).lockedMmOn m₁ = (w.pfl u).lockedMmOn m₁ := by
  cases hStep with
  | trade _ _ _ _ _ _ _ _ _ _ _ hTaker hMaker _ =>
    cases hMkt
    exact (settle_lockedMmOn hMaker hne u).trans (settle_lockedMmOn hTaker hne u)
  | liquidate _ _ _ _ _ _ _ _ _ hSettle =>
    cases hMkt
    exact settle_lockedMmOn hSettle hne u
  | refreshLeg _ _ _ _ _ _ hSettle =>
    cases hMkt
    exact settle_lockedMmOn hSettle hne u
  | clearDeadLeg _ _ _ _ _ _ hSettle =>
    cases hMkt
    exact settle_lockedMmOn hSettle hne u
  | claimResolved _ _ _ _ _ _ _ hSettle =>
    cases hMkt
    exact settle_lockedMmOn hSettle hne u
  | _ =>
    first
      | rfl
      | cases hMkt

end Percolator.Verify.PromiseCoreCustodyNi

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCustodyNi."
