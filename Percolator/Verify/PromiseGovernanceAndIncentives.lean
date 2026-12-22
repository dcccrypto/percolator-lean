/-
Governance and incentives. The exit strategy is proved on the escrow model.
The handler conjuncts describe checks and writes on a successful execution.
-/
import Percolator.Verify.AbstractExitGame
import Percolator.Verify.AbstractIncentivesSpecs

namespace Percolator.Verify.PromiseGovernanceAndIncentives

open Percolator.Verify.AbstractExitGame Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs

/-! ## 1. Governance escrow as an exit game -/

/-- One voter's escrow as the owner sees it: locked `amount`, its `unlockSlot`, the cluster `slot`, and `paid`,
    the coins already returned to the owner. -/
structure Escrow where
  (amount unlockSlot slot paid : Nat)

/-- A vote by the owner (`VoteCast`): it is only accepted while the proposal is open (`slot < votingEnd`, the
    compiled guard), principal and payouts are untouched, the slot does not move, and the lock moves to exactly
    `max(unlockSlot, votingEnd)`. So right after a vote the escrow is LOCKED: `t.slot < t.unlockSlot`. -/
def Voted (votingEnd : Nat) (s t : Escrow) : Prop :=
  s.slot < votingEnd ∧ t.amount = s.amount ∧ t.paid = s.paid ∧ t.slot = s.slot ∧
    t.unlockSlot = max s.unlockSlot votingEnd

/-- Waiting out the lock: the clock moves forward from `t.slot` to a slot at or past the lock, and nothing else
    in the escrow changes. This is the only step between a vote and the exit game. -/
def AdvanceSlot (t u : Escrow) : Prop :=
  u.amount = t.amount ∧ u.paid = t.paid ∧ u.unlockSlot = t.unlockSlot ∧ t.slot ≤ u.slot ∧ t.unlockSlot ≤ u.slot

/-- Exit game of an escrow whose lock has expired.
    - `env`: any transactions the owner did not sign. By `WritesOnly.escrow_kept` and the owner-signature checks
      of `Locked`, `VoteCast` and `Unlocked` they change neither `amount` nor `unlockSlot`, so only time passes.
    - owner command: unlock the whole observed amount. `ready` is the guard of `Unlocked` (positive amount within
      the escrow, lock expired), `result` is the exact debit of `Exited`, and the fee is zero.
    - `goal`: the escrow is empty, which is the precondition of `CloseVoteEscrow`. -/
def govExit : Game Escrow Nat Nat where
  inv := fun s => s.unlockSlot ≤ s.slot
  goal := fun s => s.amount = 0
  observe := fun s => s.amount
  choose := id
  rank := fun s => s.amount
  env := fun s t => t.amount = s.amount ∧ t.unlockSlot = s.unlockSlot ∧ t.paid = s.paid ∧ s.slot ≤ t.slot
  ready := fun s a => 0 < a ∧ a ≤ s.amount ∧ s.unlockSlot ≤ s.slot
  result := fun t a u fee => u = { t with amount := t.amount - a, paid := t.paid + a } ∧ fee = 0
  cap := 0

/-- The owner can always move: whatever unsigned transactions interleave, the unlock is enabled, costs nothing
    and empties the escrow in one turn. -/
theorem govExit_contract : Contract govExit where
  zero := fun _ _ h => h
  available := fun s ok live => ⟨Nat.pos_of_ne_zero live, Nat.le_refl _, ok⟩
  quiet := fun _ _ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩
  closed := fun s t ok env => by
    simp only [govExit] at ok env ⊢
    omega
  sticky := fun s t _ done env => by
    simp only [govExit] at done env ⊢
    omega
  decision := fun _ _ _ _ _ => ⟨_, 0, .mk ⟨rfl, rfl⟩⟩
  decrease := fun s t u fee ok _ env step => by
    simp only [govExit, id] at ok env step ⊢
    obtain ⟨rfl, rfl⟩ := step
    refine ⟨?_, Nat.le_refl _, Or.inl ?_⟩
    all_goals dsimp only
    all_goals omega

/-- Non-confiscation: `paid + amount` (everything the owner has received or can still withdraw) never drops,
    and at the goal it has all been paid. -/
theorem govExit_value : ValueContract govExit (fun s => s.paid) (fun s => s.paid + s.amount) where
  env_lb := fun s t _ env => by
    simp only [govExit] at env
    omega
  step_lb := fun s t u fee _ _ env step => by
    simp only [govExit, id] at env step
    obtain ⟨rfl, -⟩ := step
    dsimp only
    omega
  goal_val := fun s _ done => by
    simp only [govExit] at done
    omega

/-- **Unlock liveness with full principal.** Three connected steps: a vote `s → t` cast while the proposal is
    open, a wait `t → u` until the lock set by that vote, then the exit game from `u`. The wait is strictly
    necessary (`t.slot < u.slot`, because the vote guard gives `t.slot < votingEnd ≤ t.unlockSlot`). From `u`
    the owner has a play, against any interleaving of unsigned transactions, that ends with an empty escrow,
    zero fees, and every coin that was in the escrow before the vote (plus everything paid before) paid out. -/
theorem gov_vote_then_full_exit {votingEnd : Nat} {s t u : Escrow} (vote : Voted votingEnd s t)
    (wait : AdvanceSlot t u) : ∃ z cost, Play govExit u u.amount z cost ∧ z.amount = 0 ∧ cost = 0 ∧
      s.paid + s.amount ≤ z.paid ∧ t.slot < u.slot := by
  obtain ⟨isOpen, amountKept, paidKept, slotKept, lock⟩ := vote
  obtain ⟨amountSame, paidSame, lockSame, -, reached⟩ := wait
  have expired : u.unlockSlot ≤ u.slot := lockSame ▸ reached
  obtain ⟨z, cost, play, -, -⟩ := playable_at_rank govExit govExit_contract u expired
  obtain ⟨done, fee, floor⟩ := valued_play_bound govExit govExit_contract govExit_value play expired
    (Nat.le_refl _)
  exact ⟨z, cost, play, done, Nat.le_zero.mp (Nat.mul_zero u.amount ▸ fee), by omega, by omega⟩

/-- A vote can only postpone the exit to the end of the voting window it joined, never beyond. -/
theorem gov_vote_lock_bounded {votingEnd : Nat} {s t : Escrow} (vote : Voted votingEnd s t)
    (wasOpen : s.unlockSlot ≤ s.slot) : t.unlockSlot ≤ max t.slot votingEnd := by
  obtain ⟨-, -, -, slotKept, lock⟩ := vote
  omega

/-! ## 2. Non-vacuous witnesses -/

/-- A concrete escrow history, every step starting from the state the previous one ended in: 30 coins with an
    open lock at slot 2, a vote on a proposal ending at slot 5 (allowed, `2 < 5`, and it locks until 5), a wait
    from slot 2 to slot 9, then the one-turn exit play returns all 30 coins at zero fee. The first two conjuncts
    are exactly the hypotheses of `gov_vote_then_full_exit`, so that theorem is not vacuous. Voting at slot 9
    is refused, and without the wait the voted escrow is still locked. -/
theorem gov_exit_witness :
    Voted 5 ⟨30, 0, 2, 0⟩ ⟨30, 5, 2, 0⟩ ∧ AdvanceSlot ⟨30, 5, 2, 0⟩ ⟨30, 5, 9, 0⟩ ∧
    Play govExit ⟨30, 5, 9, 0⟩ 30 ⟨0, 5, 9, 30⟩ 0 ∧ govExit.goal ⟨0, 5, 9, 30⟩ ∧
    (¬ ∃ t, Voted 5 ⟨30, 0, 9, 0⟩ t) ∧ ¬ govExit.inv ⟨30, 5, 2, 0⟩ := by
  refine ⟨by simp [Voted], by simp [AdvanceSlot], ?_, rfl, fun ⟨_, late, _⟩ => absurd late (by decide),
    by simp [govExit]⟩
  exact .turn (g := govExit) (s := .mk 30 5 9 0) (t := .mk 30 5 9 0) (u := .mk 0 5 9 30) (fee := 0) (n := 29)
    (rest := 0) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (by simp [govExit]) (.stop _ 29 rfl)

/-- A concrete realm ledger (`EscrowTrace`): two voters lock 30 and 12, the first unlocks 20. The vault then
    holds 22 and covers both remaining escrows (10 and 12) at once. -/
theorem gov_escrow_ledger_witness : ∃ ledger : Nat → Nat, EscrowTrace 22 ledger ∧ ledger 0 = 10 ∧ ledger 1 = 12 ∧
    sumTo ledger 2 ≤ 22 :=
  have trace := (((EscrowTrace.genesis 0).lock 0 30).lock 1 12).unlock 0 20 (by decide)
  ⟨_, trace, by decide, by decide, (gov_escrow_solvency_trace trace).1 2⟩

/-- A concrete incentives claim history (`TargetClaimTrace`): targets 0 and 1 with caps 60 and 40 claim 50, 40
    and 10. The running total is exactly 100, each target sits at or below its cap, and a further atom for
    target 1 exceeds its cap. -/
theorem inc_claim_ledger_witness : ∃ minted : Nat → Nat,
    TargetClaimTrace [0, 1] (fun t => if t = 0 then 60 else 40) minted 100 ∧ minted 0 = 60 ∧ minted 1 = 40 ∧
    ¬ minted 1 + 1 ≤ 40 :=
  have trace := ((TargetClaimTrace.nil (keys := [0, 1]) (cap := fun t => if t = 0 then 60 else 40)).claim 0 50
    (by decide) (by decide)).claim 1 40 (by decide) (by decide) |>.claim 0 10 (by decide) (by decide)
  ⟨_, trace, by decide, by decide, by decide⟩

/-! ## 3. The three promises -/

/-- Escrow owners can exit the model with full principal after the voting deadline.
    The compiled lock and unlock claims require successful calls and the stated transfer contracts. -/
story_theorem gov_lock_vote_unlock_promise := govExit_contract ∧ govExit_value ∧ gov_vote_then_full_exit ∧
  gov_vote_lock_bounded ∧ gov_lock_credits_exact_amount ∧ gov_lock_fresh_escrow_requires_escrow_signer ∧
  gov_castVote_no_double_vote_and_locks_past_end ∧ gov_unlock_owner_only_and_disjoint_from_voting ∧
  gov_closeVoteEscrow_owner_signed_and_drains ∧ gov_escrow_solvency_trace ∧ gov_no_mint_authority_or_treasury

/-- A vote consumes its record once and extends the lock. The veto and tally
    conjuncts specify the authorities and proposal states accepted by the handlers. -/
story_theorem gov_vote_weight_and_veto_sound := gov_castVote_no_double_vote_and_locks_past_end ∧
  canonicalPda_unique ∧ gov_finalize_requires_strict_majority_and_window ∧ strictMajority_iff ∧
  gov_veto_requires_strict_veto_majority_and_window ∧ strictVetoMajority_iff ∧ gov_participation_risk_free

/-- Allocation and closure rules for vote records, proposals and escrows.
    These are single-call checks. The model exit theorem above addresses progress. -/
story_theorem gov_record_lifecycle_sound := gov_allocVoteRecord_system_only_and_canonical_pda ∧
  gov_closeVoteRecord_owner_signed_and_drains ∧ gov_closeVoteRecord_later_slots_cannot_cast ∧
  gov_closeProposal_drains_after_finalize_window ∧ gov_closeProposal_later_slots_cannot_finalize

/-- Incentives mint against an issuance schedule. The ledger caps issuance per target.
    Handler checks cover registry updates, receipt eligibility, checkpoints and claims.
    The mint CPI and the ledger interpretation retain their individual premises. -/
story_theorem inc_registry_claim_conserved := incentives_target_indexed_global_issuance ∧
  incentives_registry_trace_global_cap ∧ incentives_cumulative_issuance_bounded ∧
  incentives_claimEpoch_strictly_bounded ∧ incentives_initEpochPool_cap_within_schedule ∧
  incentives_receipt_no_fake_and_no_double_spend ∧ submitReceipt_requires_owner_signer ∧
  incentives_submitReceipt_readonly_and_anti_double_count ∧
  incentives_only_cpi_is_capped_mint ∧ incentives_applyGov_cpi_free_timelocked_and_schedule_immutable ∧
  incentives_applyGov_rejects_vetoed ∧ incentives_closeAppliedProposal_later_slots_cannot_reapply

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovernanceAndIncentives."

end Percolator.Verify.PromiseGovernanceAndIncentives
