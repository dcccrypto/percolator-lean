import Percolator.Reward.Proofs.HistoryStart
import Percolator.Reward.Proofs.HistoryRest

/-!
# Percolator.Reward.Proofs.HistoryBlank

No instruction hands the program an account that looks like one of its records (`Blank`). For an instruction of another
program this is a rule of the runtime; for the program's own instructions it follows from what they change, and for
`Collect`, which calls the core, from the rule that a called program hands over blank accounts only.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Reward

variable {pid k : Pubkey} {c c' : Chain}

theorem marker_zero {data : ByteArray} (zeros : ∀ i, i < data.size → i < 10240 → byteArrayRead data i = 0) :
    byteArrayReadU32 data 0 = 0 := by
  have each : ∀ i, i < 4 → byteArrayRead data i = 0 := fun i small => by
    by_cases inside : i < data.size
    · exact zeros i inside (by omega)
    · unfold byteArrayRead
      exact dite_eq_right inside
  unfold byteArrayReadU32
  simp only [Nat.zero_add, each 0 (by decide), each 1 (by decide), each 2 (by decide), each 3 (by decide)]
  rfl

/-- An account whose owner did not change was not handed over. -/
theorem blank_of_owner (notOurs : (c.acctOrEmpty k).owner ≠ pid)
    (same : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner) (ours : (c'.acctOrEmpty k).owner = pid) :
    byteArrayReadU32 (c'.acctOrEmpty k).data 0 = 0 :=
  absurd (same.symm.trans ours) notOurs

theorem other_blank {p : Pubkey} {isOffCurve : IsOffCurvePda} {isProgPda signs : Pubkey → Prop}
    (notSystem : pid ≠ systemProgId) (notOurs : p ≠ pid)
    (rules : AgaveExternalIxStep p isOffCurve isProgPda signs c c') : Blank pid c c' := fun k before own => by
  cases get : c'.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, get] at own
    exact absurd own.symm notSystem
  | some a =>
    have now : c'.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
    rw [now] at own ⊢
    refine marker_zero fun i inside _ => rules.assignZeroInit pid k a (Ne.symm notOurs) ?_ get own i inside
    cases was : c.accts k with
    | none => exact .inl rfl
    | some b =>
      have : c.acctOrEmpty k = b := by simp only [Chain.acctOrEmpty, was]
      exact .inr ⟨b, rfl, this ▸ before⟩

theorem init_blank (d : Audit.InitReward.Call) (ok : d.ok) : Blank d.pid d.c d.committed := fun k before own => by
  have isConfig : k ≠ d.config.key := fun h => before (h ▸ (InitReward.setUpOnce d ok).2.2.1)
  refine blank_of_owner before (congrArg ChainAcct.owner ?_) own
  exact (InitReward.nothingElseChanges d ok).2.1 k fun listed => isConfig (List.mem_singleton.mp listed)

theorem bid_blank (d : Audit.SubmitBid.Call) (ok : d.ok) : Blank d.pid d.c d.committed := fun k before own => by
  have allowed := SubmitBid.onlyIf.1 d ok
  have moved := SubmitBid.tokensArrive d ok
  have isEpoch : k ≠ d.epoch.key := fun h => before (h ▸ allowed.epoch.1.2.1)
  have isReceipt : k ≠ d.receipt.key := fun h => before (by
    rcases allowed.receipt with r | r
    · exact h ▸ r.1.2.1
    · exact h ▸ r.1.2.1)
  refine blank_of_owner before ?_ own
  by_cases isSource : k = d.source.key
  · exact isSource ▸ moved.sourceBytes.1
  by_cases isEscrow : k = d.escrow.key
  · exact isEscrow ▸ moved.destinationBytes.1
  refine congrArg ChainAcct.owner (SubmitBid.nothingElseChanges d ok k fun listed => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with h | h | h | h
  · exact isEpoch h
  · exact isReceipt h
  · exact isSource h
  · exact isEscrow h

theorem settle_blank (d : Audit.SettleEpoch.Call) (ok : d.ok) : Blank d.pid d.c d.committed := fun k before own => by
  have allowed := SettleEpoch.onlyIf d ok
  have changes := SettleEpoch.nothingElseChanges d ok
  have isConfig : k ≠ d.config.key := fun h => before (h ▸ allowed.config.1.2.1)
  have isEpoch : k ≠ d.epoch.key := fun h => before (h ▸ allowed.epoch.1.2.1)
  have records : k ∉ [d.config.key, d.epoch.key] := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact h.elim isConfig isEpoch
  refine blank_of_owner before ?_ own
  by_cases bids : d.epoch.before.totalBids = 0
  · refine congrArg ChainAcct.owner (changes.2.2.2 k fun listed => ?_)
    rw [ite_eq_left bids, List.append_nil] at listed
    exact records listed
  have burned := SettleEpoch.tokensAreBurned d ok bids
  by_cases isEscrow : k = d.escrow.key
  · subst isEscrow
    have alive : (d.after.acctOrEmpty d.escrow.key).lamports ≠ 0 :=
      fun zero => allowed.escrow.1 (burned.lamports.1.symm.trans zero)
    rw [← d.after_survivor ok alive]
    exact burned.sourceBytes.1
  by_cases isMint : k = d.mint.key
  · subst isMint
    have alive : (d.after.acctOrEmpty d.mint.key).lamports ≠ 0 :=
      fun zero => allowed.mintLive bids (burned.lamports.2.symm.trans zero)
    rw [← d.after_survivor ok alive]
    exact burned.mintBytes.1
  refine congrArg ChainAcct.owner (changes.2.2.2 k fun listed => ?_)
  rw [ite_eq_right bids] at listed
  rcases List.mem_append.mp listed with h | h
  · exact records h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim isEscrow isMint

theorem claim_blank (d : Audit.ClaimQuote.Call) (ok : d.ok) : Blank d.pid d.c d.committed := fun k before own => by
  have allowed := ClaimQuote.onlyIf.1 d ok
  have closes := ClaimQuote.closesTheReceipt d ok
  have isConfig : k ≠ d.config.key := fun h => before (h ▸ allowed.config.2.1)
  have isReceipt : k ≠ d.receipt.key := fun h => before (h ▸ allowed.receipt.1.2.1)
  refine blank_of_owner before ?_ own
  by_cases isBidder : k = d.bidder.key
  · subst isBidder
    have more := closes.2.1
    have funded : d.receipt.old.lamports ≠ 0 := allowed.receipt.1.1
    have positive : d.receipt.old.lamports.toNat ≠ 0 := fun zero => funded (UInt64.toNat_inj.mp zero)
    have alive : d.bidder.new.lamports ≠ 0 := fun zero => by
      rw [zero] at more
      change 0 = _ at more
      omega
    have now : d.committed.acctOrEmpty d.bidder.key = d.bidder.new := (d.after_survivor ok alive).symm
    rw [now]
    have same := congrArg ChainAcct.owner closes.2.2
    exact same
  have unlisted : k ∉ [d.config.key, d.receipt.key, d.bidder.key] := fun h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · exact isConfig h
    · exact isReceipt h
    · exact isBidder h
  by_cases some_ : d.pay = 0
  · refine congrArg ChainAcct.owner (ClaimQuote.nothingElseChanges d ok k fun listed => ?_)
    rw [ite_eq_left some_, List.append_nil] at listed
    exact unlisted listed
  have moved := ClaimQuote.tokensArrive d ok some_
  by_cases isVault : k = d.vault.key
  · exact isVault ▸ moved.sourceBytes.1
  by_cases isToken : k = d.bidderTok.key
  · exact isToken ▸ moved.destinationBytes.1
  refine congrArg ChainAcct.owner (ClaimQuote.nothingElseChanges d ok k fun listed => ?_)
  rw [ite_eq_right some_] at listed
  rcases List.mem_append.mp listed with h | h
  · exact unlisted h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim isVault isToken

theorem start_blank (d : Audit.StartEpoch.Call) (ok : d.ok) : Blank d.pid d.c d.committed := fun k before own => by
  have allowed := StartEpoch.onlyIf.1 d ok
  have isConfig : k ≠ d.config.key := fun h => before (h ▸ allowed.config.1.2.1)
  have isEpoch : k ≠ d.epoch.key := fun h => before (h ▸ allowed.blank.2.1)
  refine blank_of_owner before (congrArg ChainAcct.owner ((StartEpoch.nothingElseChanges d ok).2.2.2.2.1 k ?_)) own
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨isConfig, isEpoch⟩

theorem collect_blank (d : Audit.Collect.Call) (ok : d.ok) (inv : Inv d.pid d.c) :
    Blank d.pid d.c d.committed := fun k before own => by
  have allowed := Collect.onlyIf.1 d ok
  have other : d.core.key ≠ d.pid := by
    rw [allowed.accounts.1]
    exact ((inv d.config.key).2 ⟨allowed.config.2.1, allowed.config.2.2⟩).core
  obtain ⟨x, a, b, r⟩ := Collect.ran d ok
  obtain ⟨count, v, new, -, -, kept⟩ := Handler.ran_signed_ours (fun _ now => (collect now).toVerifiedHandlerN) (fun _ => Collect.safe _)
    (fun _ => Collect.bounded _) Collect.claim_sized (unsigned := fun _ _ _ => rfl) d.fits (collect_ran d ok)
  have inputs := r.isInputs count
  have program : x.key collectCall.progSlot = d.core.key := r.named.core
  obtain ⟨c₁, wrote, -, zero⟩ := kept (inputs ▸ program.symm ▸ other)
  have same : c₁.acctOrEmpty k = d.c.acctOrEmpty k := wrote.others k fun listed => by simp at listed
  refine marker_zero fun i inside small => ?_
  have byte := zero k (same.symm ▸ before) own i inside small
  unfold byteArrayRead
  rw [dite_eq_left inside]
  exact (getElem!_pos (d.committed.acctOrEmpty k).data.data i inside).symm.trans byte

end Percolator.Reward.Proofs.History
