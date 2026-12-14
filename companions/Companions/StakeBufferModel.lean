/-
  Stake-buffer: pure model of the buffer-pool share accounting (spec stake-buffer-pool.md).

  There is NO on-chain program of ours in this lane: staking is Toly's InsuranceModule buffer pool (kind 1), unmodified
  (percolator-lean d8dee78). This file is a pure `Nat` MODEL of the formulas Toly's pool applies, with the theorems that the
  stake product relies on. It compiles into no ELF and moves no money. The match between the model and the program is
  ASSUMED from the cited lines and is TESTED by `stake-buffer/e2e/stake-e2e.ts` (the e2e asserts the same formulas on chain).

  Formulas modelled (InsuranceModule.lean @ d8dee78):
    live payout        floor(burn * I / totalShares)                       IM:718 (`mulDiv64 burnShares ins totSh`), buffer pool: I := Market.buffer
    queued exit        payout = min(live, floor(burn * exitCap / pending)) IM:615-624, IM:719
    bad-debt charge    c = min(sf, buffer); buffer' = buffer - c           Core/Kernels.lean:697-707 (`writeOffShortfall`)
    donation           buffer' = buffer + d, shares unchanged              Core op 24 DepositBuffer (depositor != pool)
  0 `sorry`, 0 custom axioms (see logs/axioms-stake.log).
-/
namespace Companions.StakeBufferModel

/-- Cash value of `s` pool shares when the pool holds `buf` quote atoms and `tot` shares are outstanding (IM:718). -/
def value (s buf tot : Nat) : Nat := s * buf / tot

/-- Core `writeOffShortfall` buffer debit for a shortfall `sf` (Kernels.lean:697-707): never more than the buffer holds. -/
def charge (sf buf : Nat) : Nat := min sf buf

/-- A queued exit pays the live value, capped by the value the request snapshotted (IM:719). -/
def queuedPayout (live cap : Nat) : Nat := min live cap

/-- **T1 (`donation_never_hurts`)**: a donation to the buffer never lowers any staker's cash value
    (cash per share is non-decreasing while shares stay constant). -/
theorem donation_never_hurts (s buf d tot : Nat) : value s buf tot ≤ value s (buf + d) tot := by
  unfold value
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s (Nat.le_add_right buf d))

/-- **T2 (`loss_never_helps`)**: a bad-debt charge never raises any staker's cash value, and the buffer never goes below 0. -/
theorem loss_never_helps (s sf buf tot : Nat) : value s (buf - charge sf buf) tot ≤ value s buf tot := by
  unfold value
  exact Nat.div_le_div_right (Nat.mul_le_mul_left s (Nat.sub_le buf _))

/-- the charge never exceeds the shortfall nor the buffer (so stakers lose at most the buffer, never more). -/
theorem charge_bounded (sf buf : Nat) : charge sf buf ≤ sf ∧ charge sf buf ≤ buf := by
  unfold charge; exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- **T3 (`loss_is_pro_rata`)**: one staker's loss from a charge `c ≤ buf` is the exact pro-rata share of `c`, up to one atom
    of floor rounding: `value(buf) − value(buf − c) ≤ s·c/tot + 1`. -/
theorem loss_is_pro_rata (s c buf tot : Nat) (hc : c ≤ buf) (ht : 0 < tot) :
    value s buf tot ≤ value s (buf - c) tot + s * c / tot + 1 := by
  unfold value
  have h : s * buf = s * (buf - c) + s * c := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hc]
  rw [h, Nat.add_div ht]
  split <;> omega

private theorem sum_floor_le (D b : Nat) (xs : List Nat) :
    (xs.map (fun x => x * b / D)).sum ≤ xs.sum * b / D := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : x * b / D * D ≤ x * b := Nat.div_mul_le_self _ _
      have h2 : tl.sum * b / D * D ≤ tl.sum * b := Nat.div_mul_le_self _ _
      have h3 : (x * b / D + tl.sum * b / D) * D ≤ (x + tl.sum) * b := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      have h4 : x * b / D + tl.sum * b / D ≤ (x + tl.sum) * b / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      have h5 : tl.sum * b / D ≤ tl.sum * b / D := Nat.le_refl _
      calc x * b / D + (tl.map (fun y => y * b / D)).sum
          ≤ x * b / D + tl.sum * b / D := by omega
        _ ≤ (x + tl.sum) * b / D := h4

/-- **T4 (`stakers_never_overpaid`)**: whatever set of holders exits, the sum of their floors is at most the buffer, as long as
    their shares sum to at most `tot` (the dead shares make it strictly less): the pool can never owe more than `Market.buffer`. -/
theorem stakers_never_overpaid (holders : List Nat) (buf tot : Nat) (h : holders.sum ≤ tot) :
    (holders.map (fun s => value s buf tot)).sum ≤ buf := by
  unfold value
  have h1 := sum_floor_le tot buf holders
  have h2 : holders.sum * buf / tot ≤ buf := by
    by_cases ht : tot = 0
    · subst ht; simp
    · have hpos : 0 < tot := Nat.pos_of_ne_zero ht
      have : holders.sum * buf ≤ tot * buf := Nat.mul_le_mul_right buf h
      calc holders.sum * buf / tot ≤ tot * buf / tot := Nat.div_le_div_right this
        _ = buf := Nat.mul_div_cancel_left buf hpos
  omega

/-- **T5 (`queued_exit_takes_loss`)**: a queued exit cannot dodge a loss: if the buffer shrinks (bad debt) between the request and
    the withdraw, the payout is no larger than it would have been, and it never exceeds the request's snapshot cap nor the live value. -/
theorem queued_exit_takes_loss (s buf buf' tot cap : Nat) (h : buf' ≤ buf) :
    queuedPayout (value s buf' tot) cap ≤ queuedPayout (value s buf tot) cap ∧
    queuedPayout (value s buf' tot) cap ≤ cap ∧ queuedPayout (value s buf' tot) cap ≤ value s buf' tot := by
  unfold queuedPayout value
  refine ⟨?_, Nat.min_le_right _ _, Nat.min_le_left _ _⟩
  have : s * buf' / tot ≤ s * buf / tot := Nat.div_le_div_right (Nat.mul_le_mul_left s h)
  omega

/-- **T6 (`queued_exit_loss_exact`)**: with the request taken at the pre-loss value (`cap = value s buf tot`), after a charge
    `c = charge sf buf` the leaver is paid exactly the post-loss live value (the cap does not bind), i.e. it bears its pro-rata loss. -/
theorem queued_exit_loss_exact (s sf buf tot : Nat) :
    queuedPayout (value s (buf - charge sf buf) tot) (value s buf tot) = value s (buf - charge sf buf) tot := by
  have h := loss_never_helps s sf buf tot
  unfold queuedPayout
  exact Nat.min_eq_left h

end Companions.StakeBufferModel
