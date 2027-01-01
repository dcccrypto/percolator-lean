import Percolator.Reward.Proofs.HistoryVault
import LeanSVM.Verify.PromiseHistory

/-!
# Proofs of `SettledEpochStays` and `ClaimsWithinPot` (`Audit/History.lean`)

A settled epoch keeps its record, and its open receipts only go. So the receipts that claims close are receipts that
the epoch counted when it was settled, each once, and their shares of the pot, each rounded down, fit in it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Audit.History
open LeanSVM LeanSVM.Verify
open Percolator.Reward Percolator.Reward.Audit

/-- Numbers only: shares of a pot, each rounded down, add up to at most the pot. -/
theorem shares_fit (pot bids reserve : Nat) (offers : List Nat) (fit : offers.sum ≤ bids) :
    (offers.map fun b => pot * b / (bids + reserve)).sum ≤ pot := by
  have h1 :
    (offers.map fun b => pot * b / (bids + reserve)).sum ≤ pot * offers.sum / (bids + reserve) := by
    apply Percolator.Reward.Proofs.History.sum_parts
  have h2 : pot * offers.sum / (bids + reserve) ≤ pot * bids / (bids + reserve) :=
    by
    apply Nat.div_le_div_right
    apply Nat.mul_le_mul_left
    simp_all only
  have h3 : pot * bids / (bids + reserve) ≤ pot :=
    by
    set_option tactic.hygienic false in cases h_case_7 : bids + reserve
    ·
      simp_all only [Nat.div_zero, Nat.le_zero_eq, Std.le_refl, Nat.add_eq_zero_iff, Nat.mul_zero,
        Nat.zero_le]
    · simp_all only
      apply Nat.div_le_of_le_mul
      simp_all only [Nat.mul_comm]
      apply Nat.mul_le_mul_left
      (omega)
  simp_all only [ge_iff_le]
  (omega)

private theorem settled_outside {pid : Pubkey} {c c' : Chain} {written : List Pubkey} {e : Pubkey}
    (out : Percolator.Reward.Proofs.History.Outside pid c c' written)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c pid e)
    (eFree : e ∉ written)
    (rFree : ∀ r, Percolator.Reward.Proofs.History.IsBid c' pid r → (bidAt c' r).epochAcc = e → r ∉ written) :
    Percolator.Reward.Proofs.History.IsEpoch c' pid e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' pid r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c pid r ∧ bidAt c' r = bidAt c r) := by
  have h_use := out.epoch eFree
  simp_all only [iff_true, forall_const, true_and]
  intro r a a_1
  subst a_1
  obtain ⟨left, right⟩ := h_use
  have fwd :
    (Proofs.History.IsBid c' pid (bidAt c' r).epochAcc ↔
        Proofs.History.IsBid c pid (bidAt c' r).epochAcc) ∧
      (Proofs.History.IsBid c pid (bidAt c' r).epochAcc →
        bidAt c' (bidAt c' r).epochAcc = bidAt c (bidAt c' r).epochAcc) :=
    Proofs.History.Outside.bid out eFree
  obtain ⟨left_1, right_1⟩ := fwd
  (grind [Percolator.Reward.Proofs.History.Outside.bid])

private theorem settled_reap {pid : Pubkey} (notSystem : pid ≠ systemProgId)
    {c : Chain} {e : Pubkey}
    (inv : Percolator.Reward.Proofs.History.Inv pid c)
    (books : Percolator.Reward.Proofs.History.Books pid c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c pid e) :
    Percolator.Reward.Proofs.History.Inv pid (reapZeroLamportAccounts c) ∧
    Percolator.Reward.Proofs.History.Books pid (reapZeroLamportAccounts c) ∧
    Percolator.Reward.Proofs.History.IsEpoch (reapZeroLamportAccounts c) pid e ∧
    epochAt (reapZeroLamportAccounts c) e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid (reapZeroLamportAccounts c) pid r →
      (bidAt (reapZeroLamportAccounts c) r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c pid r ∧ bidAt (reapZeroLamportAccounts c) r = bidAt c r) := by
  have out : Percolator.Reward.Proofs.History.Outside pid c (reapZeroLamportAccounts c) [] :=
    by
    have h_use := Percolator.Reward.Proofs.History.reap_calm notSystem books
    have h_use_1 := books.live
    simp_all only [ne_eq]
    (grind [Percolator.Reward.Proofs.History.Outside.mk])
  have h_use := settled_outside out isE
  have h_use_1 :=
    Percolator.Reward.Proofs.History.inv_of_fine inv
      (Percolator.Reward.Proofs.History.reap_fine notSystem c)
  have h_use_2 := Percolator.Reward.Proofs.History.reap_books notSystem books
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, implies_true, forall_const, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_time {pid : Pubkey} {c c' : Chain} {e : Pubkey}
    (accts : c'.accts = c.accts)
    (inv : Percolator.Reward.Proofs.History.Inv pid c)
    (books : Percolator.Reward.Proofs.History.Books pid c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c pid e) :
    Percolator.Reward.Proofs.History.Inv pid c' ∧
    Percolator.Reward.Proofs.History.Books pid c' ∧
    Percolator.Reward.Proofs.History.IsEpoch c' pid e ∧
    epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' pid r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c pid r ∧ bidAt c' r = bidAt c r) := by
  have out : Percolator.Reward.Proofs.History.Outside pid c c' [] :=
    by
    have h_use := Percolator.Reward.Proofs.History.same_accts accts
    have h_use_1 := books.live
    simp_all only [ne_eq]
    (grind [Percolator.Reward.Proofs.History.Outside.mk, Percolator.Reward.Proofs.History.Only.calm,
        Percolator.Reward.Proofs.History.Only.same])
  have h_use := settled_outside out isE
  have h_use_1 :=
    Percolator.Reward.Proofs.History.inv_of_fine inv
      (fun k =>
        Percolator.Reward.Proofs.History.fine_same
          (Percolator.Reward.Proofs.History.same_accts accts k))
  have h_use_2 :=
    Percolator.Reward.Proofs.History.books_calm books
      (fun k =>
        (Percolator.Reward.Proofs.History.Only.same
              (Percolator.Reward.Proofs.History.same_accts accts k)).calm
          (books.live k))
  simp_all only [List.not_mem_nil, not_false_eq_true, implies_true, forall_const, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem other_only {pid p k : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda signs : Pubkey → Prop} {c c' : Chain}
    (notSystem : pid ≠ systemProgId) (notOurs : p ≠ pid)
    (rules : AgaveExternalIxStep p isOffCurve isProgPda signs c c')
    (own : (c.acctOrEmpty k).owner = pid) :
    Percolator.Reward.Proofs.History.Only c c' k := by
  have h_use := rules.ownerRule
  set_option tactic.hygienic false in cases h_case_2 : c.accts k
  · subst own
    simp_all only [ne_eq, Chain.acctOrEmpty, systemProgId, not_true_eq_false]
  · subst own
    simp_all only [ne_eq, Chain.acctOrEmpty, systemProgId, Proofs.History.Only]
    (grind [Chain.acctOrEmpty, Percolator.Reward.Proofs.History.Only, systemProgId])

private theorem settled_other_rules {pid p e : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda signs : Pubkey → Prop} {c c' : Chain}
    (notSystem : pid ≠ systemProgId) (notOurs : p ≠ pid)
    (rules : AgaveExternalIxStep p isOffCurve isProgPda signs c c')
    (books : Percolator.Reward.Proofs.History.Books pid c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c pid e) :
    Percolator.Reward.Proofs.History.IsEpoch c' pid e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' pid r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c pid r ∧ bidAt c' r = bidAt c r) := by
  have out : Percolator.Reward.Proofs.History.Outside pid c c' [] :=
    by
    have h_use :
      ∀ {x_0 : List Pubkey},
        (∀ (k : Pubkey), ¬k ∈ x_0 → (c.acctOrEmpty k).owner = pid → Proofs.History.Only c c' k) →
          Proofs.History.Outside pid c c' x_0 :=
      Percolator.Reward.Proofs.History.outside books
        (Percolator.Reward.Proofs.History.other_blank notSystem notOurs rules)
    have h_use_1 :
      ∀ {x_0 : Pubkey}, (c.acctOrEmpty x_0).owner = pid → Proofs.History.Only c c' x_0 :=
      other_only notSystem notOurs rules
    simp_all only [ne_eq, implies_true, forall_const]
  have h_use := settled_outside out isE
  simp_all only [ne_eq, List.not_mem_nil, not_false_eq_true, implies_true, forall_const, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_other {dep : Deployment} (notSystem : dep.progId ≠ systemProgId)
    {c c' : Chain} {p e : Pubkey} (run : EntryStep dep c (.other p) c')
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e) :
    Percolator.Reward.Proofs.History.IsEpoch c' dep.progId e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' dep.progId r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c dep.progId r ∧ bidAt c' r = bidAt c r) := by
  set_option tactic.hygienic false in cases h_case_7 : run
  subst h_case_7
  (grind [settled_other_rules])

private theorem settled_init (d : InitReward.Call) (ok : d.ok)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out : Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [d.config.key] :=
    by
    have h_use :
      ∀ {x_0 : List Pubkey},
        (∀ (k : Pubkey),
            ¬k ∈ x_0 →
              (d.c.acctOrEmpty k).owner = d.pid → Proofs.History.Only d.c (Attempt.committed d) k) →
          Proofs.History.Outside d.pid d.c (Attempt.committed d) x_0 :=
      Percolator.Reward.Proofs.History.outside books
        (Percolator.Reward.Proofs.History.init_blank d ok)
    have h_use_1 := (Percolator.Reward.Proofs.InitReward.nothingElseChanges d ok).2.1
    apply h_use
    intro k a a_1
    simp_all only [List.mem_cons, List.not_mem_nil, or_false]
    apply Percolator.Reward.Proofs.History.Only.same
    apply h_use_1
    simp_all only [List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true]
  have hblank : byteArrayReadU32 (d.c.acctOrEmpty d.config.key).data 0 = 0 :=
    by
    have h_use := (Percolator.Reward.Proofs.InitReward.setUpOnce d ok).2.2.2.2
    exact h_use
  have hfreeE : e ∉ [d.config.key] :=
    by
    simp_all only [IsRecord, ne_eq, Rec.Epoch.marker, List.mem_cons, List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := isE
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    apply Not.intro
    intro a
    subst a
    simp_all
  have hrew : IsReward d.committed d.pid d.config.key :=
    by
    have h_use :=
      (Percolator.Reward.Proofs.History.init_record d ok
          (Percolator.Reward.Proofs.InitReward.configRecords d ok).choose
          (Percolator.Reward.Proofs.InitReward.configRecords d ok).choose_spec.2).1
    simp_all only [List.mem_cons, List.not_mem_nil, or_false]
  have hfreeR :
    ∀ r,
      Percolator.Reward.Proofs.History.IsBid d.committed d.pid r →
        (bidAt d.committed r).epochAcc = e → r ∉ [d.config.key] :=
    by
    intro r
    intro _
    intro _
    rename_i a a_1
    subst a_1
    simp_all only [IsReward, IsRecord, ne_eq, Rec.Reward.marker, Rec.Bid.marker, List.mem_cons,
      List.not_mem_nil, or_false]
    obtain ⟨left, right⟩ := hrew
    obtain ⟨left_1, right_1⟩ := a
    obtain ⟨left_2, right_2⟩ := isE
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_2⟩ := right_2
    apply Not.intro
    intro a
    subst a
    simp_all [not_false_eq_true]
  have h_use := settled_outside out isE hfreeE hfreeR
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_start (d : StartEpoch.Call) (ok : d.ok)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out : Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    Percolator.Reward.Proofs.History.outside books (Percolator.Reward.Proofs.History.start_blank d ok)
      fun k free _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
        exact Percolator.Reward.Proofs.History.start_rest d ok k free.1 free.2
  have hcfg_old : d.config.old = d.c.acctOrEmpty d.config.key := by rfl
  have hepo_old : d.epoch.old = d.c.acctOrEmpty d.epoch.key := by rfl
  have hcfg_new : d.config.new = d.committed.acctOrEmpty d.config.key :=
    by
    have h_use :=
      d.after_survivor ok (Percolator.Reward.Proofs.StartEpoch.nothingElseChanges d ok).2.2.1.1
    simp_all only [Fin.val_zero]
    exact h_use
  have hepo_new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key :=
    by
    have h_use :=
      d.after_survivor ok (Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch d ok).2.1
    simp_all only [Fin.val_one]
    exact h_use
  have hfreeE : e ∉ [d.config.key, d.epoch.key] :=
    by
    have h_use := (Percolator.Reward.Proofs.StartEpoch.onlyIf.1 d ok).config.1
    have h_use_1 := (Percolator.Reward.Proofs.StartEpoch.onlyIf.1 d ok).blank
    simp_all only [IsRecord, ne_eq, Rec.Epoch.marker, Rec.Reward.marker, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := isE
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_use_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_2⟩ := right_2
    (grind [IsRecord, MAGIC_REWARD, MAGIC_EPOCH])
  have hfreeR :
    ∀ r,
      Percolator.Reward.Proofs.History.IsBid d.committed d.pid r →
        (bidAt d.committed r).epochAcc = e → r ∉ [d.config.key, d.epoch.key] :=
    by
    intro r
    intro _
    intro _
    have h_use := (Percolator.Reward.Proofs.StartEpoch.nothingElseChanges d ok).2.2.1
    have h_use_1 := (Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch d ok).2
    rename_i a a_1
    subst a_1
    simp_all only [IsRecord, ne_eq, Rec.Bid.marker, Rec.Reward.marker, Rec.Epoch.marker,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_use_1
    obtain ⟨left_3, right_3⟩ := isE
    obtain ⟨left_4, right_4⟩ := hfreeE
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    obtain ⟨left_8, right_3⟩ := right_3
    obtain ⟨left_9, right⟩ := right
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_2⟩ := right_2
    obtain ⟨left_12, right_3⟩ := right_3
    (grind [IsRecord, MAGIC_REWARD, MAGIC_EPOCH, MAGIC_BID])
  have h_use := settled_outside out isE hfreeE hfreeR
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_bid (d : SubmitBid.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e)
    (settled : (epochAt d.c e).settled = 1) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out :
    Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [d.epoch.key, d.receipt.key] :=
    by
    have h_use :
      ∀ {x_0 : List Pubkey},
        (∀ (k : Pubkey),
            ¬k ∈ x_0 →
              (d.c.acctOrEmpty k).owner = d.pid → Proofs.History.Only d.c (Attempt.committed d) k) →
          Proofs.History.Outside d.pid d.c (Attempt.committed d) x_0 :=
      Percolator.Reward.Proofs.History.outside books
        (Percolator.Reward.Proofs.History.bid_blank d ok)
    have h_use_1 := Percolator.Reward.Proofs.History.bid_rest d ok program
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      implies_true]
  have hrec_old : d.receipt.old = d.c.acctOrEmpty d.receipt.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hbef : d.epoch.before = epochAt d.c d.epoch.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hneE : e ≠ d.epoch.key :=
    by
    have h_use := (Percolator.Reward.Proofs.SubmitBid.onlyIf.1 d ok).epoch.2.2.1
    simp_all only [ne_eq]
    apply Not.intro
    intro a
    subst a
    simp_all
  have hfreeE : e ∉ [d.epoch.key, d.receipt.key] :=
    by
    have h_use := (Percolator.Reward.Proofs.SubmitBid.onlyIf.1 d ok).receipt
    simp_all only [ne_eq, IsRecord, Rec.Epoch.marker, SubmitBid.Call.OwnReceipt, Rec.Bid.marker,
      List.mem_cons, List.not_mem_nil, or_false, false_or]
    obtain ⟨left, right⟩ := isE
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    apply Not.intro
    intro a
    subst a
    simp_all [not_false_eq_true, and_false, false_and, or_self]
  have hepo_new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key :=
    by
    have h_use :=
      d.after_survivor ok (Percolator.Reward.Proofs.SubmitBid.countsTheBid d ok).2.2.2.2.2.1
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, false_or, Fin.val_one]
    exact h_use
  have hrec_after : d.receipt.after = Rec.Bid.readBytes d.receipt.new.data :=
    by
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, false_or]
    rfl
  have hrec_new : d.receipt.new = d.committed.acctOrEmpty d.receipt.key :=
    by
    have h_use := d.after_survivor ok (Percolator.Reward.Proofs.SubmitBid.countsTheBid d ok).2.2.1.1
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, false_or, Fin.val_two]
    exact h_use
  have hrec_eq : (bidAt d.committed d.receipt.key).epochAcc = d.epoch.key :=
    by
    have h_use := (Percolator.Reward.Proofs.SubmitBid.countsTheBid d ok).1
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, false_or, UInt64.ofNat_add,
      bidAt]
    (grind [bidAt])
  have hfreeR :
    ∀ r,
      Percolator.Reward.Proofs.History.IsBid d.committed d.pid r →
        (bidAt d.committed r).epochAcc = e → r ∉ [d.epoch.key, d.receipt.key] :=
    by
    intro r
    intro _
    intro _
    have h_use := (Percolator.Reward.Proofs.SubmitBid.countsTheBid d ok).2.2.2.2.2
    rename_i a a_1
    subst a_1
    simp_all only [ne_eq, IsRecord, Rec.Bid.marker, Rec.Epoch.marker, List.mem_cons,
      List.not_mem_nil, or_false, false_or, not_or]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := isE
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_2⟩ := right_2
    (grind [IsRecord, MAGIC_EPOCH, MAGIC_BID])
  have h_use := settled_outside out isE hfreeE hfreeR
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, false_or, not_or, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_settle (d : SettleEpoch.Call) (ok : d.ok) (program : d.pid ≠ splTokenProgId)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e)
    (settled : (epochAt d.c e).settled = 1) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out :
    Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [d.config.key, d.epoch.key] :=
    by
    have h_use :
      ∀ {x_0 : List Pubkey},
        (∀ (k : Pubkey),
            ¬k ∈ x_0 →
              (d.c.acctOrEmpty k).owner = d.pid → Proofs.History.Only d.c (Attempt.committed d) k) →
          Proofs.History.Outside d.pid d.c (Attempt.committed d) x_0 :=
      Percolator.Reward.Proofs.History.outside books
        (Percolator.Reward.Proofs.History.settle_blank d ok)
    have h_use_1 := Percolator.Reward.Proofs.History.settle_rest d ok program
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      implies_true]
  have hcfg_old : d.config.old = d.c.acctOrEmpty d.config.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hbef : d.epoch.before = epochAt d.c d.epoch.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hcfg_new : d.config.new = d.committed.acctOrEmpty d.config.key :=
    by
    have h_use :=
      d.after_survivor ok (Percolator.Reward.Proofs.SettleEpoch.nothingElseChanges d ok).2.2.1.1
    simp_all only [ne_eq, Fin.val_zero]
    exact h_use
  have hepo_new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key :=
    by
    have h_use :=
      d.after_survivor ok (Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch d ok).2.2.1
    simp_all only [ne_eq, Fin.val_one]
    exact h_use
  have hfreeE : e ∉ [d.config.key, d.epoch.key] :=
    by
    have h_use := (Percolator.Reward.Proofs.SettleEpoch.onlyIf d ok).config.1
    have h_use_1 := (Percolator.Reward.Proofs.SettleEpoch.onlyIf d ok).epoch.2.2.1
    simp_all only [ne_eq, IsRecord, Rec.Epoch.marker, Rec.Reward.marker, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := isE
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    (grind [IsRecord, MAGIC_REWARD, MAGIC_EPOCH])
  have hfreeR :
    ∀ r,
      Percolator.Reward.Proofs.History.IsBid d.committed d.pid r →
        (bidAt d.committed r).epochAcc = e → r ∉ [d.config.key, d.epoch.key] :=
    by
    intro r
    intro _
    intro _
    have h_use := (Percolator.Reward.Proofs.SettleEpoch.nothingElseChanges d ok).2.2.1
    have h_use_1 := (Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch d ok).2.2
    rename_i a a_1
    subst a_1
    simp_all only [ne_eq, IsRecord, Rec.Bid.marker, Rec.Reward.marker, Rec.Epoch.marker,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_use_1
    obtain ⟨left_3, right_3⟩ := isE
    obtain ⟨left_4, right_4⟩ := hfreeE
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    obtain ⟨left_8, right_3⟩ := right_3
    obtain ⟨left_9, right⟩ := right
    obtain ⟨left_10, right_1⟩ := right_1
    obtain ⟨left_11, right_2⟩ := right_2
    obtain ⟨left_12, right_3⟩ := right_3
    (grind [IsRecord, MAGIC_REWARD, MAGIC_EPOCH, MAGIC_BID])
  have h_use := settled_outside out isE hfreeE hfreeR
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_claim (d : ClaimQuote.Call) (ok : d.ok)
    (program : d.pid ≠ splTokenProgId) (notSystem : d.pid ≠ systemProgId)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out :
    Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [d.config.key, d.receipt.key] :=
    by
    have h_use :
      ∀ {x_0 : List Pubkey},
        (∀ (k : Pubkey),
            ¬k ∈ x_0 →
              (d.c.acctOrEmpty k).owner = d.pid → Proofs.History.Only d.c (Attempt.committed d) k) →
          Proofs.History.Outside d.pid d.c (Attempt.committed d) x_0 :=
      Percolator.Reward.Proofs.History.outside books
        (Percolator.Reward.Proofs.History.claim_blank d ok)
    have h_use_1 := Percolator.Reward.Proofs.History.claim_rest d ok program
    simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      implies_true]
  have hcfg_old : d.config.old = d.c.acctOrEmpty d.config.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hrec_old : d.receipt.old = d.c.acctOrEmpty d.receipt.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hcfg_new : d.config.new = d.committed.acctOrEmpty d.config.key :=
    by
    have h_use := d.after_survivor ok (Percolator.Reward.Proofs.ClaimQuote.owesLess d ok).2.2.1
    simp_all only [ne_eq, Fin.val_zero]
    exact h_use
  have hrec_comm : d.receipt.committed = d.committed.acctOrEmpty d.receipt.key :=
    by
    simp_all only [ne_eq]
    rfl
  have hfreeE : e ∉ [d.config.key, d.receipt.key] :=
    by
    have h_use := (Percolator.Reward.Proofs.ClaimQuote.onlyIf.1 d ok).config
    have h_use_1 := (Percolator.Reward.Proofs.ClaimQuote.onlyIf.1 d ok).receipt.1
    simp_all only [ne_eq, IsRecord, Rec.Epoch.marker, Rec.Reward.marker, Rec.Bid.marker,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := isE
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := h_use_1
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right_1⟩ := right_1
    obtain ⟨left_5, right_2⟩ := right_2
    obtain ⟨left_6, right⟩ := right
    obtain ⟨left_7, right_1⟩ := right_1
    obtain ⟨left_8, right_2⟩ := right_2
    (grind [IsRecord, MAGIC_REWARD, MAGIC_EPOCH, MAGIC_BID])
  have hfreeR :
    ∀ r,
      Percolator.Reward.Proofs.History.IsBid d.committed d.pid r →
        (bidAt d.committed r).epochAcc = e → r ∉ [d.config.key, d.receipt.key] :=
    by
    intro r
    intro _
    intro _
    have h_use := (Percolator.Reward.Proofs.ClaimQuote.owesLess d ok).2.2
    have h_use_1 := (Percolator.Reward.Proofs.ClaimQuote.closesTheReceipt d ok).1.2.2
    rename_i a a_1
    subst a_1
    simp_all only [ne_eq, IsRecord, Rec.Bid.marker, Rec.Reward.marker, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := a
    obtain ⟨left_1, right_1⟩ := h_use
    obtain ⟨left_2, right_2⟩ := isE
    obtain ⟨left_3, right_3⟩ := hfreeE
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right_1⟩ := right_1
    obtain ⟨left_6, right_2⟩ := right_2
    obtain ⟨left_7, right⟩ := right
    obtain ⟨left_8, right_1⟩ := right_1
    obtain ⟨left_9, right_2⟩ := right_2
    (grind [IsRecord, MAGIC_REWARD, MAGIC_BID])
  have h_use := settled_outside out isE hfreeE hfreeR
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, true_and]
  intro r a a_1
  subst a_1
  simp_all only [and_self]

private theorem settled_collect (d : Collect.Call) (ok : d.ok)
    (inv : Percolator.Reward.Proofs.History.Inv d.pid d.c)
    (books : Percolator.Reward.Proofs.History.Books d.pid d.c) {e : Pubkey}
    (isE : Percolator.Reward.Proofs.History.IsEpoch d.c d.pid e) :
    Percolator.Reward.Proofs.History.IsEpoch d.committed d.pid e ∧ epochAt d.committed e = epochAt d.c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid d.committed d.pid r → (bidAt d.committed r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid d.c d.pid r ∧ bidAt d.committed r = bidAt d.c r) := by
  have out : Percolator.Reward.Proofs.History.Outside d.pid d.c d.committed [] :=
    Percolator.Reward.Proofs.History.outside books (Percolator.Reward.Proofs.History.collect_blank d ok inv)
      fun k _ own => Percolator.Reward.Proofs.History.collect_rest d ok inv k own
  exact settled_outside out isE List.not_mem_nil fun _ _ _ => List.not_mem_nil

private theorem settled_ours {dep : Deployment}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    {c c' : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall}
    {e : Pubkey} (run : EntryStep dep c (.ours ms sg ix calls) c')
    (inv : Percolator.Reward.Proofs.History.Inv dep.progId c)
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e)
    (settled : (epochAt c e).settled = 1) :
    Percolator.Reward.Proofs.History.IsEpoch c' dep.progId e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' dep.progId r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c dep.progId r ∧ bidAt c' r = bidAt c r) := by
  revert inv books isE settled
  refine Percolator.Reward.Proofs.History.ours_cases (P := fun c c' =>
    Percolator.Reward.Proofs.History.Inv dep.progId c → Percolator.Reward.Proofs.History.Books dep.progId c →
      Percolator.Reward.Proofs.History.IsEpoch c dep.progId e → (epochAt c e).settled = 1 →
        Percolator.Reward.Proofs.History.IsEpoch c' dep.progId e ∧ epochAt c' e = epochAt c e ∧
          (∀ r, Percolator.Reward.Proofs.History.IsBid c' dep.progId r → (bidAt c' r).epochAcc = e →
            Percolator.Reward.Proofs.History.IsBid c dep.progId r ∧ bidAt c' r = bidAt c r))
    same (entryStepWhere_true.mpr run) fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d _ is ok _ books isE _
    rw [← is] at books isE ⊢
    exact settled_init d ok books isE
  · intro d _ is ok inv books isE _
    rw [← is] at inv books isE ⊢
    exact settled_start d ok books isE
  · intro d _ is _ ok _ books isE settled
    rw [← is] at books isE program ⊢
    exact settled_bid d ok program books isE settled
  · intro d _ is ok _ books isE settled
    rw [← is] at books isE program ⊢
    exact settled_settle d ok program books isE settled
  · intro d _ is _ ok _ books isE _
    rw [← is] at books isE program notSystem ⊢
    exact settled_claim d ok program notSystem books isE
  · intro d _ is _ _ ok inv books isE _
    rw [← is] at inv books isE ⊢
    exact settled_collect d ok inv books isE

private theorem settled_step {dep : Deployment}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    {c c' : Chain} {tx : TxEntry} {e : Pubkey} (run : EntryStep dep c tx c')
    (inv : Percolator.Reward.Proofs.History.Inv dep.progId c)
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e)
    (settled : (epochAt c e).settled = 1) :
    Percolator.Reward.Proofs.History.IsEpoch c' dep.progId e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' dep.progId r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c dep.progId r ∧ bidAt c' r = bidAt c r) := by
  set_option tactic.hygienic false in cases h_case_99 : tx
  · subst h_case_99
    simp_all only [ne_eq]
    (grind [settled_ours, settled_other])
  · subst h_case_99
    simp_all only [ne_eq]
    (grind [settled_ours, settled_other])

private theorem settled_history {dep : Deployment}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    {c c' : Chain} {es : List TxEntry} {e : Pubkey} (path : HistoryPath (EntryStep dep) c es c')
    (inv : Percolator.Reward.Proofs.History.Inv dep.progId c)
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e)
    (settled : (epochAt c e).settled = 1) :
    Percolator.Reward.Proofs.History.Inv dep.progId c' ∧
    Percolator.Reward.Proofs.History.Books dep.progId c' ∧
    Percolator.Reward.Proofs.History.IsEpoch c' dep.progId e ∧ epochAt c' e = epochAt c e ∧
    (∀ r, Percolator.Reward.Proofs.History.IsBid c' dep.progId r → (bidAt c' r).epochAcc = e →
      Percolator.Reward.Proofs.History.IsBid c dep.progId r ∧ bidAt c' r = bidAt c r) := by
  set_option tactic.hygienic false in induction path
  · simp_all only [ne_eq, and_self, implies_true]
  · simp_all only [ne_eq]
    have fwd : Proofs.History.Fine dep.progId c_1 c'_1 e :=
      Proofs.History.step_fine same notSystem program step inv e
    (grind [settled_step, settled_reap, settled_time, Percolator.Reward.Proofs.History.inv_of_fine,
        Percolator.Reward.Proofs.History.step_fine, Percolator.Reward.Proofs.History.step_books])
  · simp_all only [ne_eq]
    (grind [settled_step, settled_reap, settled_time, Percolator.Reward.Proofs.History.inv_of_fine,
        Percolator.Reward.Proofs.History.step_fine, Percolator.Reward.Proofs.History.step_books])
  · simp_all only [ne_eq]
    (grind [settled_step, settled_reap, settled_time, Percolator.Reward.Proofs.History.inv_of_fine,
        Percolator.Reward.Proofs.History.step_fine, Percolator.Reward.Proofs.History.step_books])

theorem settledEpochStays : SettledEpochStays := by
  intro dep c c' history cfg e began path epoch settled
  have h_use :=
    settled_history began.1 began.2.1 began.2.2.1 path
      (Percolator.Reward.Proofs.History.kept_of_began began).1
      (Percolator.Reward.Proofs.History.kept_of_began began).2 epoch.1 settled
  simp_all only [IsEpochOf, and_self]

private theorem claim_receipt_info {dep : Deployment} {d : ClaimQuote.Call} {e : Pubkey}
    (notSystem : dep.progId ≠ systemProgId) (pid : d.pid = dep.progId) (ok : d.ok) (eqE : d.epoch.key = e) :
    Percolator.Reward.Proofs.History.IsEpoch d.c dep.progId e ∧ (epochAt d.c e).settled = 1 ∧
    Percolator.Reward.Proofs.History.IsBid d.c dep.progId d.receipt.key ∧
    (bidAt d.c d.receipt.key).epochAcc = e ∧ d.receipt.before = bidAt d.c d.receipt.key ∧
    ¬ Percolator.Reward.Proofs.History.IsBid d.committed dep.progId d.receipt.key := by
  have h_use := (Percolator.Reward.Proofs.ClaimQuote.onlyIf.1 d ok).epoch
  have h_use_1 := (Percolator.Reward.Proofs.ClaimQuote.onlyIf.1 d ok).receipt
  have h_use_2 := (Percolator.Reward.Proofs.ClaimQuote.closesTheReceipt d ok).1.2.2
  have h1 : d.epoch.before = epochAt d.c d.epoch.key :=
    by
    subst eqE
    simp_all only [ne_eq, IsRecord]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left, right_2⟩ := left
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    obtain ⟨left_8, right_3⟩ := right_3
    obtain ⟨left_9, right_1⟩ := right_1
    rfl
  have h2 : d.receipt.before = bidAt d.c d.receipt.key :=
    by
    subst eqE
    simp_all only [ne_eq, IsRecord]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left, right_2⟩ := left
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    obtain ⟨left_8, right_3⟩ := right_3
    obtain ⟨left_9, right_1⟩ := right_1
    rfl
  have h3 : d.receipt.committed = d.committed.acctOrEmpty d.receipt.key :=
    by
    subst eqE
    simp_all only [ne_eq, IsRecord]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left, right_2⟩ := left
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left_3, right_1⟩ := right_1
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_1⟩ := right_1
    obtain ⟨left_7, right_2⟩ := right_2
    obtain ⟨left_8, right_3⟩ := right_3
    obtain ⟨left_9, right_1⟩ := right_1
    rfl
  subst eqE
  simp_all only [ne_eq, IsRecord, not_and, true_and]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right_1⟩ := h_use_1
  obtain ⟨left, right_2⟩ := left
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_1, right_3⟩ := left_1
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_3⟩ := right_3
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_3⟩ := right_3
  obtain ⟨left_9, right_1⟩ := right_1
  apply And.intro
  · apply And.intro
    · exact left
    · apply And.intro
      · exact left_4
      · apply And.intro
        · exact left_7
        · exact right_2
  · apply And.intro
    · apply And.intro
      · exact left_1
      · apply And.intro
        · exact left_5
        · apply And.intro
          · exact left_8
          · exact right_3
    · intro a a_1 a_2
      simp_all only [not_true_eq_false]

private theorem settled_history_epoch {dep : Deployment}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    {c c' : Chain} {es : List TxEntry} {e : Pubkey} (path : HistoryPath (EntryStep dep) c es c')
    (inv : Percolator.Reward.Proofs.History.Inv dep.progId c)
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e)
    (settled : (epochAt c e).settled = 1) :
    epochAt c' e = epochAt c e := by
  have h_use := settled_history same notSystem program path inv books isE settled
  simp_all only [ne_eq]

private theorem row_receipts {dep : Deployment} {c' : Chain} {e : Pubkey}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    (ds : List ClaimQuote.Call) (c : Chain)
    (inv : Percolator.Reward.Proofs.History.Inv dep.progId c)
    (books : Percolator.Reward.Proofs.History.Books dep.progId c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c dep.progId e)
    (settled : (epochAt c e).settled = 1)
    (row : InRow dep c ds c') (all : ∀ d ∈ ds, d.ok ∧ d.epoch.key = e) :
    (ds.map fun d => d.receipt.key).Nodup ∧
    (∀ d ∈ ds, Percolator.Reward.Proofs.History.IsBid c dep.progId d.receipt.key ∧
      (bidAt c d.receipt.key).epochAcc = e ∧
      d.receipt.before = bidAt c d.receipt.key ∧ epochAt d.c e = epochAt c' e) ∧
    epochAt c' e = epochAt c e := by
  set_option tactic.hygienic false in induction ds generalizing c inv books isE settled
  · simp_all only [ne_eq, InRow, List.not_mem_nil, false_implies, implies_true, List.map_nil,
      List.nodup_nil, true_and]
    obtain ⟨w, h⟩ := row
    have fwd : epochAt c' e = epochAt c e :=
      settled_history_epoch same notSystem program h inv books isE settled
    simp_all only
  · simp_all only [ne_eq, List.mem_cons, or_true, and_self, implies_true, forall_const, InRow,
      Stepped, forall_eq_or_imp, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    obtain ⟨left, right⟩ := row
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_2⟩ := left_1
    obtain ⟨left, right_3⟩ := left
    subst right_2
    have fwd : epochAt head.c head.epoch.key = epochAt c head.epoch.key :=
      settled_history_epoch same notSystem program h inv books isE settled
    simp_all only
    (grind [InRow, Stepped, settled_history_epoch, settled_history, settled_step,
        claim_receipt_info, Percolator.Reward.Proofs.History.inv_of_fine,
        Percolator.Reward.Proofs.History.step_fine, Percolator.Reward.Proofs.History.step_books])

private theorem pay_one_le (d : ClaimQuote.Call) (c' : Chain) (e : Pubkey)
    (key : d.epoch.key = e) (same : epochAt d.c e = epochAt c' e) :
    d.pay ≤ (epochAt c' e).pot.toNat * d.receipt.before.amount.toNat /
      ((epochAt c' e).totalBids.toNat + (epochAt c' e).virtBids.toNat) := by
  have h : d.epoch.before = epochAt d.c d.epoch.key :=
    by
    subst key
    simp_all only
    exact same
  subst key
  simp_all only [ClaimQuote.Call.pay, ClaimQuote.Call.share, ge_iff_le]
  (grind [ClaimQuote.Call.pay, ClaimQuote.Call.share])

private theorem pay_sum_le (ds : List ClaimQuote.Call) (c' : Chain) (e : Pubkey)
    (same : ∀ d ∈ ds, d.epoch.key = e ∧ epochAt d.c e = epochAt c' e) :
    (ds.map ClaimQuote.Call.pay).sum ≤
    (ds.map fun d =>
      (epochAt c' e).pot.toNat * d.receipt.before.amount.toNat /
        ((epochAt c' e).totalBids.toNat + (epochAt c' e).virtBids.toNat)).sum := by
  set_option tactic.hygienic false in induction ds
  ·
    simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
      Std.le_refl]
  · simp_all only [List.mem_cons, or_true, and_self, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons, List.sum_cons]
    obtain ⟨left, right⟩ := same
    obtain ⟨left, right_1⟩ := left
    subst left
    have fwd :
      head.pay ≤
        (epochAt c' head.epoch.key).pot.toNat * head.receipt.before.amount.toNat /
          ((epochAt c' head.epoch.key).totalBids.toNat +
            (epochAt c' head.epoch.key).virtBids.toNat) :=
      Eq.mp
        (forall_congr (p := fun (a : ClaimQuote.Call) =>
          ∀ (a_1 : Chain) (a_2 : Pubkey),
            a.epoch.key = a_2 →
              epochAt a.c a_2 = epochAt a_1 a_2 →
                a.pay ≤
                  (epochAt a_1 a_2).pot.toNat * a.receipt.before.amount.toNat /
                    ((epochAt a_1 a_2).totalBids.toNat + (epochAt a_1 a_2).virtBids.toNat))
          (q := fun (a : ClaimQuote.Call) =>
          ∀ (a_1 : Chain),
            epochAt a.c a.epoch.key = epochAt a_1 a.epoch.key →
              a.pay ≤
                (epochAt a_1 a.epoch.key).pot.toNat * a.receipt.before.amount.toNat /
                  ((epochAt a_1 a.epoch.key).totalBids.toNat +
                    (epochAt a_1 a.epoch.key).virtBids.toNat))
          fun (d : ClaimQuote.Call) =>
          forall_congr (p := fun (a : Chain) =>
            ∀ (a_1 : Pubkey),
              d.epoch.key = a_1 →
                epochAt d.c a_1 = epochAt a a_1 →
                  d.pay ≤
                    (epochAt a a_1).pot.toNat * d.receipt.before.amount.toNat /
                      ((epochAt a a_1).totalBids.toNat + (epochAt a a_1).virtBids.toNat))
            (q := fun (a : Chain) =>
            epochAt d.c d.epoch.key = epochAt a d.epoch.key →
              d.pay ≤
                (epochAt a d.epoch.key).pot.toNat * d.receipt.before.amount.toNat /
                  ((epochAt a d.epoch.key).totalBids.toNat +
                    (epochAt a d.epoch.key).virtBids.toNat))
            fun (c' : Chain) =>
            forall_eq'._simp_1 (p := fun (a : Pubkey) =>
              epochAt d.c a = epochAt c' a →
                d.pay ≤
                  (epochAt c' a).pot.toNat * d.receipt.before.amount.toNat /
                    ((epochAt c' a).totalBids.toNat + (epochAt c' a).virtBids.toNat)))
        pay_one_le head c' right_1
    (omega)

private theorem offers_le_bids {pid : Pubkey} {c : Chain} {e : Pubkey} (ds : List ClaimQuote.Call)
    (books : Percolator.Reward.Proofs.History.Books pid c)
    (isE : Percolator.Reward.Proofs.History.IsEpoch c pid e)
    (nodup : (ds.map fun d => d.receipt.key).Nodup)
    (each : ∀ d ∈ ds, Percolator.Reward.Proofs.History.IsBid c pid d.receipt.key ∧
      (bidAt c d.receipt.key).epochAcc = e ∧ d.receipt.before = bidAt c d.receipt.key) :
    (ds.map fun d => d.receipt.before.amount.toNat).sum ≤ (epochAt c e).totalBids.toNat := by
  have hsum :
    (ds.map fun d => d.receipt.before.amount.toNat).sum = said c (ds.map fun d => d.receipt.key) :=
    by
    simp_all only [said, List.map_map]
    (grind [said, List.map_map, List.map_congr_left, Percolator.Reward.Proofs.History.said_le,
        Nat.le_trans])
  have h_use := books.counted e isE
  simp_all only [ge_iff_le]
  obtain ⟨w, h⟩ := h_use
  obtain ⟨left, right⟩ := h
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  apply Nat.le_trans
  apply Percolator.Reward.Proofs.History.said_le
  · simp_all only
  intro r a
  (rotate_left 2;
    (focus { exact left_2
      });
    rotate_right 2)
  simp_all only [List.mem_map]
  obtain ⟨w_1, h⟩ := a
  obtain ⟨left_3, right_1⟩ := h
  subst right_1
  simp_all only [and_self]

private theorem claims_cons {dep : Deployment} {c₀ c' : Chain} {head : ClaimQuote.Call}
    {tail : List ClaimQuote.Call} {e : Pubkey}
    (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId)
    (row : InRow dep c₀ (head :: tail) c')
    (all : ∀ d ∈ head :: tail, d.ok ∧ d.epoch.key = e) :
    ((head :: tail).map ClaimQuote.Call.pay).sum ≤ (epochAt c' e).pot.toNat := by
  have hkb :
    Percolator.Reward.Proofs.History.Inv dep.progId head.c ∧
      Percolator.Reward.Proofs.History.Books dep.progId head.c :=
    by
    simp_all only [ne_eq, InRow, List.mem_cons, forall_eq_or_imp]
    obtain ⟨left, right⟩ := row
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_2⟩ := left_1
    subst right_2
    (grind [InRow, Began, Percolator.Reward.Proofs.History.kept_of_began])
  have hinfo :
    Percolator.Reward.Proofs.History.IsEpoch head.c dep.progId e ∧ (epochAt head.c e).settled = 1 :=
    by
    simp_all only [ne_eq, InRow, Stepped, List.mem_cons, forall_eq_or_imp]
    obtain ⟨left, right⟩ := row
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_2, right_2⟩ := hkb
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_3⟩ := left_1
    obtain ⟨left, right_4⟩ := left
    subst right_3
    (grind [InRow, Stepped, claim_receipt_info])
  have hrow : InRow dep head.c (head :: tail) c' :=
    by
    simp_all only [ne_eq, InRow, List.mem_cons, forall_eq_or_imp, and_self, and_true]
    obtain ⟨left, right⟩ := row
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_2, right_2⟩ := hkb
    obtain ⟨left_3, right_3⟩ := hinfo
    obtain ⟨w, h⟩ := left
    obtain ⟨left, right⟩ := right
    obtain ⟨left_1, right_4⟩ := left_1
    subst right_4
    apply Exists.intro
    · apply LeanSVM.Verify.HistoryPath.nil
  have hrec :
    ((head :: tail).map fun d => d.receipt.key).Nodup ∧
      (∀ d ∈ head :: tail,
          Percolator.Reward.Proofs.History.IsBid head.c dep.progId d.receipt.key ∧
            (bidAt head.c d.receipt.key).epochAcc = e ∧
              d.receipt.before = bidAt head.c d.receipt.key ∧ epochAt d.c e = epochAt c' e) ∧
        epochAt c' e = epochAt head.c e :=
    by
    have h_use :=
      row_receipts same notSystem program (head :: tail) head.c hkb.1 hkb.2 hinfo.1 hinfo.2 hrow all
    obtain ⟨left, right⟩ := hkb
    obtain ⟨left_1, right_1⟩ := hinfo
    obtain ⟨left_2, right_2⟩ := h_use
    obtain ⟨left_3, right_2⟩ := right_2
    (grind [])
  have hpay1 :
    ((head :: tail).map ClaimQuote.Call.pay).sum ≤
      ((head :: tail).map fun d =>
          (epochAt c' e).pot.toNat * d.receipt.before.amount.toNat /
            ((epochAt c' e).totalBids.toNat + (epochAt c' e).virtBids.toNat)).sum :=
    by
    have h_use := pay_sum_le (head :: tail) c' e
    obtain ⟨left, right⟩ := hkb
    obtain ⟨left_1, right_1⟩ := hinfo
    obtain ⟨left_2, right_2⟩ := hrec
    obtain ⟨left_3, right_2⟩ := right_2
    (grind [])
  have hmap :
    (((head :: tail).map fun d => d.receipt.before.amount.toNat).map fun b =>
        (epochAt c' e).pot.toNat * b /
          ((epochAt c' e).totalBids.toNat + (epochAt c' e).virtBids.toNat)) =
      ((head :: tail).map fun d =>
        (epochAt c' e).pot.toNat * d.receipt.before.amount.toNat /
          ((epochAt c' e).totalBids.toNat + (epochAt c' e).virtBids.toNat)) :=
    by
    obtain ⟨left, right⟩ := hkb
    obtain ⟨left_1, right_1⟩ := hinfo
    obtain ⟨left_2, right_2⟩ := hrec
    obtain ⟨left_3, right_2⟩ := right_2
    ext i a : 2
    (grind [List.map_map])
  have hoff :
    ((head :: tail).map fun d => d.receipt.before.amount.toNat).sum ≤
      (epochAt c' e).totalBids.toNat :=
    by
    have h_use := offers_le_bids (head :: tail) hkb.2 hinfo.1 hrec.1
    obtain ⟨left, right⟩ := hkb
    obtain ⟨left_1, right_1⟩ := hinfo
    obtain ⟨left_2, right_2⟩ := hrec
    obtain ⟨left_3, right_2⟩ := right_2
    (grind [])
  have h_use :=
    shares_fit (epochAt c' e).pot.toNat (epochAt c' e).totalBids.toNat (epochAt c' e).virtBids.toNat
      ((head :: tail).map fun d => d.receipt.before.amount.toNat) hoff
  obtain ⟨left, right⟩ := hkb
  obtain ⟨left_1, right_1⟩ := hinfo
  obtain ⟨left_2, right_2⟩ := hrec
  obtain ⟨left_3, right_2⟩ := right_2
  (grind [])

theorem claimsWithinPot : ClaimsWithinPot := by
  intro dep
  intro c₀
  intro c'
  intro ds
  intro e
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in cases h_case_62 : ds
  · subst h_case_62
    simp_all only [ne_eq, List.not_mem_nil, false_implies, implies_true, List.map_nil, List.sum_nil,
      Nat.zero_le]
  · rename_i a a_1 a_2 a_3 a_4 a_5
    subst h_case_62
    simp_all only [ne_eq, List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons]
    obtain ⟨left, right⟩ := a_5
    obtain ⟨left, right_1⟩ := left
    subst right_1
    apply
      (by simpa [ClaimsWithinPot] using @claims_cons :
        ∀ {dep : Deployment} {c₀ c' : Chain} {head : ClaimQuote.Call} {tail : List ClaimQuote.Call}
          {e : Pubkey},
          dep.entrypoint = Handlers.dispatch →
            ¬dep.progId = systemProgId →
              ¬dep.progId = splTokenProgId →
                (∀ (k : Pubkey), ¬(c₀.acctOrEmpty k).owner = dep.progId) →
                  InRow dep c₀ (head :: tail) c' →
                    Attempt.ok head →
                      head.epoch.key = e →
                        (∀ (a : ClaimQuote.Call), a ∈ tail → Attempt.ok a ∧ a.epoch.key = e) →
                          head.pay + (List.map ClaimQuote.Call.pay tail).sum ≤
                            (epochAt c' e).pot.toNat)
    · (omega)
    · simp_all only [not_false_eq_true]
    · simp_all only [not_false_eq_true]
    intro k
    (rotate_left 1;
      (focus { exact a_4
        });
      rotate_right 1)
    simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only
    · intro a_5 a_6
      simp_all only [and_self]

/-- The whole page. -/
theorem all : Promises :=
  open Percolator.Reward.Proofs.History in
  ⟨rewardFixed, escrowNeverHanded, bidsCounted, sharesCovered, vaultCoversDebts, escrowHoldsBids, neverStuck,
    claimNeverStuck, settledEpochStays, claimsWithinPot, rateStaysInBounds⟩

end Percolator.Reward.Audit.History
