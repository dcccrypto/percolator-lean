import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.DslArith
import Percolator.Reward.Proofs.Market
import Percolator.Reward.Proofs.StartEpochCall

/-!
# Percolator.Reward.Proofs.StartEpochChecks

Op 1 `StartEpoch`: what the checks of a successful run say about the accounts.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff add_ok mulDiv_ok)
open Percolator.Reward.Proofs.Market (Live market_ok)

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open scoped LeanSVM.Verify LeanSVM.Verify.Query
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records

/-- The bid that keeps the pot: the quotient, plus one if something is left over. -/
theorem ceil_ok {pot rate q : UInt64} (h : (Query.Scalar.mulDiv pot rate 1000000).eval = .ok q)
    (small : (pot.toNat * rate.toNat + 999999) / 1000000 < 2 ^ 64) :
    (if q * 1000000 = pot * rate then q else q + 1).toNat = (pot.toNat * rate.toNat + 999999) / 1000000 := by
  have quotient : q.toNat = pot.toNat * rate.toNat / 1000000 := mulDiv_ok h
  have exact : (q * 1000000 = pot * rate) ↔ pot.toNat * rate.toNat % 1000000 = 0 := by
    have left : (q * 1000000).toNat = q.toNat * 1000000 % 2 ^ 64 := UInt64.toNat_mul ..
    have right : (pot * rate).toNat = pot.toNat * rate.toNat % 2 ^ 64 := UInt64.toNat_mul ..
    rw [← UInt64.toNat_inj, left, right, quotient]
    generalize pot.toNat * rate.toNat = n
    omega
  split
  · next yes =>
    have rem := exact.mp yes
    rw [quotient]
    omega
  · next no =>
    have rem : pot.toNat * rate.toNat % 1000000 ≠ 0 := fun h => no (exact.mpr h)
    rw [UInt64.toNat_add]
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [one, quotient]
    omega

/-- All of the pot's arithmetic, in natural numbers. -/
structure Priced (held pending minBatch rate slot slots previous : UInt64) (over : Bool) (b : StartPlan) :
    Prop where
  covered : pending.toNat ≤ held.toNat
  enough : 0 < held.toNat - pending.toNat ∧ (minBatch.toNat ≤ held.toNat - pending.toNat ∨ over = true)
  positive : 0 < b.pot.toNat
  pot : b.pot.toNat =
    if (over = true ∧ (held.toNat - pending.toNat < minBatch.toNat ∨ held.toNat - pending.toNat = 1)) ∨
      rate.toNat < 250000 then held.toNat - pending.toNat
    else Nat.min (held.toNat - pending.toNat) (MAX_VIRT_BIDS.toNat * 1000000 / rate.toNat)
  less : b.pot.toNat ≤ held.toNat - pending.toNat
  virt : b.virtBids.toNat =
    if over = true ∧ (held.toNat - pending.toNat < minBatch.toNat ∨ held.toNat - pending.toNat = 1) then 0
    else (b.pot.toNat * rate.toNat + 999999) / 1000000
  virtSmall : b.virtBids.toNat ≤ MAX_VIRT_BIDS.toNat
  floor : b.pot.toNat * rate.toNat / 1000000 < 2 ^ 64
  endSlot : b.endSlot.toNat = slot.toNat + slots.toNat
  epochId : b.epochId.toNat = previous.toNat + 1

theorem priced {a : StartRead} {slot : UInt64} {b : StartPlan} (h : (startPlan a slot).eval = .ok b) :
    Priced a.held a.pending a.minBatch a.rate slot a.slots a.previous a.over b := by
  dsl_unpack startPlan at h
  obtain ⟨total, hTotal, enough, cap, hCap, positive, floor, hFloor, endSlot, hEnd, epochId, hId, rfl⟩ := h
  obtain ⟨least, rfl⟩ := hTotal
  have covered : a.pending.toNat ≤ a.held.toNat := UInt64.le_iff_toNat_le.mp least
  have hT : (a.held - a.pending).toNat = a.held.toNat - a.pending.toNat := UInt64.toNat_sub_of_le _ _ least
  generalize a.held - a.pending = total at *
  have hE := add_ok hEnd
  have hI := add_ok hId
  have pot : (if total ≤ cap then total else cap).toNat = Nat.min total.toNat cap.toNat := by
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp le)).symm
    · rw [ite_eq_right le]
      exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))).symm
  have dusty : (a.over && (decide (total < a.minBatch) || total == 1)) = true ↔
      a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
        a.held.toNat - a.pending.toNat = 1) := by
    rw [← hT]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt]
    rw [← UInt64.toNat_inj]
    rfl
  have low : (a.rate < 250000) ↔ a.rate.toNat < 250000 := UInt64.lt_iff_toNat_lt
  have chosen : (a.over && (decide (total < a.minBatch) || total == 1) || decide (a.rate < 250000)) = true ↔
      (a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
        a.held.toNat - a.pending.toNat = 1)) ∨ a.rate.toNat < 250000 := by
    rw [Bool.or_eq_true, dusty, decide_eq_true_eq, low]
  have capped : (if total ≤ cap then total else cap).toNat =
      if (a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
          a.held.toNat - a.pending.toNat = 1)) ∨ a.rate.toNat < 250000 then a.held.toNat - a.pending.toNat
      else Nat.min (a.held.toNat - a.pending.toNat) (MAX_VIRT_BIDS.toNat * 1000000 / a.rate.toNat) := by
    rw [pot, ← hT]
    split at hCap
    · next yes =>
      cases hCap
      rw [ite_eq_left (hT ▸ chosen.mp yes)]
      exact Nat.min_self _
    · next no =>
      rw [ite_eq_right (hT ▸ fun h => no (chosen.mpr h)), mulDiv_ok hCap]
      rfl
  generalize hPot : (if total ≤ cap then total else cap) = won at capped positive hFloor ⊢
  have most : won.toNat < 2 ^ 64 := won.toNat_lt
  have bound : ¬ (a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
      a.held.toNat - a.pending.toNat = 1)) →
      (won.toNat * a.rate.toNat + 999999) / 1000000 ≤ MAX_VIRT_BIDS.toNat := by
    intro wet
    have top : MAX_VIRT_BIDS.toNat = 4611686018427387903 := by decide
    rw [top]
    by_cases slow : a.rate.toNat < 250000
    · have le : won.toNat * a.rate.toNat ≤ (2 ^ 64 - 1) * 249999 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · have le : won.toNat ≤ 4611686018427387903 * 1000000 / a.rate.toNat := by
        rw [capped, ite_eq_right (fun h => h.elim wet slow), top]
        exact Nat.min_le_right _ _
      have product := Nat.le_trans (Nat.mul_le_mul_right a.rate.toNat le) (Nat.div_mul_le_self _ _)
      omega
  have virt : (if (a.over && (decide (total < a.minBatch) || total == 1)) = true then (0 : UInt64)
      else if floor * 1000000 = won * a.rate then floor else floor + 1).toNat =
      if a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
        a.held.toNat - a.pending.toNat = 1) then 0 else (won.toNat * a.rate.toNat + 999999) / 1000000 := by
    by_cases dry : (a.over && (decide (total < a.minBatch) || total == 1)) = true
    · rw [ite_eq_left dry, ite_eq_left (dusty.mp dry)]
      rfl
    · have wet := fun h => dry (dusty.mpr h)
      rw [ite_eq_right dry, ite_eq_right wet]
      exact ceil_ok hFloor (Nat.lt_of_le_of_lt (bound wet) MAX_VIRT_BIDS.toNat_lt)
  have less : won ≤ total := by
    rw [← hPot]
    by_cases le : total ≤ cap
    · rw [ite_eq_left le]
      exact UInt64.le_refl _
    · rw [ite_eq_right le]
      exact UInt64.le_iff_toNat_le.mpr
        (Nat.le_of_lt (Nat.lt_of_not_le fun h => le (UInt64.le_iff_toNat_le.mpr h)))
  refine ⟨covered, ?_, UInt64.lt_iff_toNat_lt.mp positive, capped, ?_, virt, ?_,
    mulDiv_ok hFloor ▸ floor.toNat_lt, hE.1, hI.1⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at enough
    rw [← hT]
    exact ⟨UInt64.lt_iff_toNat_lt.mp enough.1, enough.2.imp (fun h => UInt64.le_iff_toNat_le.mp h) id⟩
  · rw [← hT]
    exact UInt64.le_iff_toNat_le.mp less
  · rw [virt]
    split
    · exact Nat.zero_le _
    · next wet => exact bound wet

/-- What the read of a successful run checked, and what it returned. -/
structure Checked (x : Query.Inputs (Fin 6)) (a : StartRead) : Prop where
  active : byteArrayReadU64 (x.acct Start.config).data Rec.Reward.activeQuoteOff.toNat = 0
  market : x.key Start.market = rewMarket (x.acct Start.config).data
  quoteVault : x.key Start.quoteVault = rewQuoteVault (x.acct Start.config).data
  token : x.key Start.token = splTokenProgId
  collected : Live Start.config Start.market Start.authority x →
    byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.rewardAccruedOff.toNat = 0
  over : a.over = true ↔ ¬ Live Start.config Start.market Start.authority x ∨
    (byteArrayRead (x.acct Start.market).data Percolator.Rec.Market.statusOff.toNat = STATUS_RESOLVED ∧
      byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.totalPosPnlOff.toNat = 0 ∧
      byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.rewardAccruedOff.toNat = 0)
  held : a.held = byteArrayReadU64 (x.acct Start.quoteVault).data 64
  pending : a.pending = rewPending (x.acct Start.config).data
  minBatch : a.minBatch = rewMinBatch (x.acct Start.config).data
  rate : a.rate = rewRate (x.acct Start.config).data
  slots : a.slots = rewEpochSlots (x.acct Start.config).data
  previous : a.previous = rewActiveEpochId (x.acct Start.config).data
  configKey : a.configKey = x.key Start.config
  epochKey : a.epochKey = x.key Start.epoch

theorem checked {x : Query.Inputs (Fin 6)} {a : StartRead} (h : startRead.eval x = .ok a)
    (size : (x.acct Start.market).data.size < 2 ^ 64) : Checked x a := by
  dsl_unpack startRead at h
  obtain ⟨active, market, quoteVault, token, m, hm, none, rfl⟩ := h
  have hM := market_ok _ _ _ hm size
  have collected : Live Start.config Start.market Start.authority x →
      byteArrayReadU64 (x.acct Start.market).data Percolator.Rec.Market.rewardAccruedOff.toNat = 0 := fun live =>
    ((ite_eq_left live).symm.trans hM.1.symm).trans none
  exact ⟨active, market, quoteVault, (DslArith.pubkeyEq4_eq_true_iff _ _).mp token, collected, hM.2, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

end Percolator.Reward.Proofs.StartEpoch
