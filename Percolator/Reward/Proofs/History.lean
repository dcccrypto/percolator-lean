import Percolator.Reward.Proofs.HistoryStart
import Percolator.Reward.Proofs.StartEpochWorks
import Percolator.Reward.Proofs.CollectPromises
import Percolator.Reward.Proofs.HistoryRest
import Percolator.Reward.Proofs.HistoryReceipts
import Percolator.Reward.Proofs.HistoryBlank

/-!
# Percolator.Reward.Proofs.History

The first four sentences of `Percolator.Reward.Audit.History`: each instruction, the removal of empty accounts and
time keep the invariant, the books and every reward's fixed fields, so histories do.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

/-- No instruction of a history hands the program a record. -/
theorem step_blank {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) {c c' : Chain} {e : TxEntry} (run : EntryStep dep c e c')
    (inv : Inv dep.progId c) : Blank dep.progId c c' := by
  cases e with
  | ours ms sg ix calls =>
    revert inv
    refine ours_cases (P := fun c c' => Inv dep.progId c → Blank dep.progId c c') same
      (entryStepWhere_true.mpr run) fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok _
      rw [← is]
      exact init_blank d ok
    · intro d _ is ok _
      rw [← is]
      exact start_blank d ok
    · intro d _ is _ ok _
      rw [← is]
      exact bid_blank d ok
    · intro d _ is ok _
      rw [← is]
      exact settle_blank d ok
    · intro d _ is _ ok _
      rw [← is]
      exact claim_blank d ok
    · intro d _ is _ _ ok inv
      rw [← is] at inv ⊢
      exact collect_blank d ok inv
  | other p =>
    cases run with
    | other notOurs rules _ => exact other_blank notSystem notOurs rules

/-- One instruction of the history treats every account as `Fine` says. -/
theorem step_fine {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {c c' : Chain} {e : TxEntry}
    (run : EntryStep dep c e c') (inv : Inv dep.progId c) (k : Pubkey) : Fine dep.progId c c' k := by
  by_cases own : (c.acctOrEmpty k).owner = dep.progId
  case neg => exact fine_foreign own (step_blank same notSystem run inv)
  cases e with
  | ours ms sg ix calls =>
    revert inv own
    refine ours_cases (P := fun c c' => Inv dep.progId c → (c.acctOrEmpty k).owner = dep.progId →
      Fine dep.progId c c' k) same (entryStepWhere_true.mpr run) fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok inv own
      rw [← is] at inv ⊢
      exact init_fine d ok inv k
    · intro d _ is ok _ _
      rw [← is]
      exact start_fine d ok k
    · intro d _ is _ ok inv own
      rw [← is] at inv own program ⊢
      exact bid_fine d ok program k own
    · intro d _ is ok inv own
      rw [← is] at inv own program ⊢
      exact settle_fine d ok program k own
    · intro d _ is _ ok inv own
      rw [← is] at inv own program notSystem ⊢
      exact claim_fine d ok program notSystem k own
    · intro d _ is _ _ ok inv own
      rw [← is] at inv own ⊢
      exact collect_fine d ok inv k own
  | other p =>
    cases run with
    | other notOurs rules _ =>
      cases get : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at own
        exact absurd own.symm notSystem
      | some a =>
        have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [before] at own
        obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get fun h => notOurs (h.symm.trans own)
        refine fine_lamports (l := lamports) ?_ (before ▸ more)
        rw [before]
        simp only [Chain.acctOrEmpty, now]

/-- Removing the accounts without lamports. -/
theorem reap_fine {pid : Pubkey} (notSystem : pid ≠ systemProgId) (c : Chain) (k : Pubkey) :
    Fine pid c (reapZeroLamportAccounts c) k := by
  cases get : c.accts k with
  | none =>
    have after : (reapZeroLamportAccounts c).accts k = none := by
      cases now : (reapZeroLamportAccounts c).accts k with
      | none => rfl
      | some a => exact absurd ((reapZeroLamportAccounts_accts_some.mp now).1.symm.trans get) (by simp)
    exact fine_same (by simp only [Chain.acctOrEmpty, get, after])
  | some a =>
    by_cases empty : a.lamports = 0
    · have after := reapZeroLamportAccounts_accts_none_of_zero get empty
      have gone : ((reapZeroLamportAccounts c).acctOrEmpty k).owner = systemProgId ∧
          ((reapZeroLamportAccounts c).acctOrEmpty k).data.size = 0 := by
        simp only [Chain.acctOrEmpty, after]
        exact ⟨rfl, rfl⟩
      have old : (c.acctOrEmpty k).lamports = 0 := by simpa only [Chain.acctOrEmpty, get] using empty
      refine ⟨fun is => absurd old is.1, fun is => ?_, fun _ own => ?_⟩
      · exact absurd (is.1.symm.trans gone.1) notSystem
      · exact absurd (own.symm.trans gone.1) notSystem
    · have after := reapZeroLamportAccounts_accts_some.mpr ⟨get, empty⟩
      exact fine_same (by simp only [Chain.acctOrEmpty, get, after])

theorem inv_of_fine {pid : Pubkey} {c c' : Chain} (inv : Inv pid c) (fine : ∀ k, Fine pid c c' k) : Inv pid c' := by
  intro k
  refine ⟨(fine k).dex (inv k).1, fun looks => ?_⟩
  rcases (fine k).new looks with ⟨before, same, rate⟩ | sound
  · exact ((inv k).2 before).same same (rate ((inv k).2 before).rate)
  · exact sound

/-- One instruction keeps the books. -/
theorem step_books {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {c c' : Chain} {e : TxEntry}
    (run : EntryStep dep c e c') (inv : Inv dep.progId c) (books : Books dep.progId c) : Books dep.progId c' := by
  cases e with
  | ours ms sg ix calls =>
    revert inv books
    refine ours_cases (P := fun c c' => Inv dep.progId c → Books dep.progId c → Books dep.progId c') same
      (entryStepWhere_true.mpr run) fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok inv books
      rw [← is] at books ⊢
      exact books_init d ok books (init_blank d ok)
    · intro d _ is ok _ books
      rw [← is] at books ⊢
      exact books_start d ok books (start_blank d ok)
    · intro d _ is _ ok inv books
      rw [← is] at books program ⊢
      exact books_bid d ok program books (bid_blank d ok)
    · intro d _ is ok inv books
      rw [← is] at books program ⊢
      exact books_settle d ok program books (settle_blank d ok)
    · intro d _ is _ ok inv books
      rw [← is] at books program notSystem ⊢
      exact books_claim d ok program notSystem books (claim_blank d ok)
    · intro d _ is _ _ ok inv books
      rw [← is] at inv books notSystem ⊢
      exact books_collect d ok inv books (collect_blank d ok inv)
  | other p =>
    cases run with
    | other notOurs rules _ =>
      have blank := other_blank notSystem notOurs rules
      refine books_calm books fun k => ?_
      by_cases own : (c.acctOrEmpty k).owner = dep.progId
      case neg => exact calm_foreign own blank
      refine Only.calm ?_ (books.live k)
      cases get : c.accts k with
      | none =>
        simp only [Chain.acctOrEmpty, get] at own
        exact absurd own.symm notSystem
      | some a =>
        have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [before] at own
        obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get fun h => notOurs (h.symm.trans own)
        refine ⟨lamports, before ▸ more, ?_⟩
        rw [before]
        simp only [Chain.acctOrEmpty, now]

theorem reap_calm {pid : Pubkey} (notSystem : pid ≠ systemProgId) {c : Chain} (books : Books pid c) (k : Pubkey) :
    Calm pid c (reapZeroLamportAccounts c) k := by
  have stays : ∀ a, c.accts k = some a → a.lamports ≠ 0 →
      (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := fun a get alive => by
    have after := reapZeroLamportAccounts_accts_some.mpr ⟨get, alive⟩
    simp only [Chain.acctOrEmpty, get, after]
  have back : Tagged (reapZeroLamportAccounts c) pid k → Tagged c pid k := fun is => by
    cases now : (reapZeroLamportAccounts c).accts k with
    | none =>
      have := is.1
      simp only [Chain.acctOrEmpty, now] at this
      exact absurd this.symm notSystem
    | some a =>
      obtain ⟨get, alive⟩ := reapZeroLamportAccounts_accts_some.mp now
      have same := stays a get alive
      unfold Tagged at is ⊢
      rwa [same] at is
  refine ⟨fun is => ?_, back⟩
  have alive := books.live k is
  cases get : c.accts k with
  | none =>
    simp only [Chain.acctOrEmpty, get] at alive
    exact absurd rfl alive
  | some a =>
    have same := stays a get (by simpa only [Chain.acctOrEmpty, get] using alive)
    unfold Tagged at is ⊢
    rw [same]
    exact ⟨is, rfl, alive⟩

theorem reap_books {pid : Pubkey} (notSystem : pid ≠ systemProgId) {c : Chain} (books : Books pid c) :
    Books pid (reapZeroLamportAccounts c) :=
  books_calm books (reap_calm notSystem books)

/-- What holds at both ends of a stretch of history: the invariant, and each reward of the start as it was. -/
structure Kept (pid : Pubkey) (c c' : Chain) : Prop where
  inv : Inv pid c'
  books : Books pid c'
  rewards : ∀ k, IsReward c pid k → IsReward c' pid k ∧ SameReward (rewardAt c k) (rewardAt c' k)

theorem Kept.of_fine {pid : Pubkey} {a b c : Chain} (first : Kept pid a b) (books : Books pid c)
    (fine : ∀ k, Fine pid b c k) : Kept pid a c := by
  refine ⟨inv_of_fine first.inv fine, books, fun k is => ?_⟩
  obtain ⟨there, same⟩ := first.rewards k is
  obtain ⟨still, more⟩ := (fine k).keep there
  exact ⟨still, same.trans more⟩

theorem same_accts {c c' : Chain} (same : c'.accts = c.accts) (k : Pubkey) : c'.acctOrEmpty k = c.acctOrEmpty k := by
  unfold Chain.acctOrEmpty
  rw [same]

theorem kept_of_history {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId) {a b c : Chain}
    {es : List TxEntry} (path : HistoryPath (EntryStep dep) b es c) (before : Kept dep.progId a b) :
    Kept dep.progId a c := by
  induction path with
  | nil => exact before
  | entry step _ ih =>
    exact ih (before.of_fine (step_books same notSystem program step before.inv before.books)
      fun k => step_fine same notSystem program step before.inv k)
  | reap _ ih => exact ih (before.of_fine (reap_books notSystem before.books) fun k => reap_fine notSystem _ k)
  | time slot accts _ ih =>
    have books := books_calm before.books fun k => (Only.same (same_accts accts k)).calm (before.books.live k)
    exact ih (before.of_fine books fun k => fine_same (same_accts accts k))

theorem kept_of_began {dep : Deployment} {c : Chain} (began : Began dep c) :
    Inv dep.progId c ∧ Books dep.progId c := by
  obtain ⟨same, notSystem, program, c₀, history, fresh, path⟩ := began
  have none : ∀ k, ¬ Tagged c₀ dep.progId k := fun k is => fresh k is.1
  have inv : Inv dep.progId c₀ := fun k =>
    ⟨fun own => absurd own (fresh k), fun looks => absurd looks.1 (fresh k)⟩
  have books : Books dep.progId c₀ :=
    ⟨fun k is => absurd is (none k), fun r is => absurd is.2.1 (fresh r), fun e is => absurd is.2.1 (fresh e),
      fun e is => absurd is.2.1 (fresh e), fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun r is => absurd is.2.1 (fresh r)⟩
  have kept := kept_of_history same notSystem program path (a := c₀) ⟨inv, books, fun k is => absurd is.2.1 (fresh k)⟩
  exact ⟨kept.inv, kept.books⟩

theorem inv_of_began {dep : Deployment} {c : Chain} (began : Began dep c) : Inv dep.progId c :=
  (kept_of_began began).1

theorem rewardFixed : RewardFixed := by
  intro dep c c' history cfg began path is
  obtain ⟨inv, books⟩ := kept_of_began began
  obtain ⟨same, notSystem, program, -⟩ := began
  exact (kept_of_history same notSystem program path (a := c) ⟨inv, books, fun _ is => ⟨is, .refl _⟩⟩).rewards cfg is

theorem rateStaysInBounds : RateStaysInBounds := by
  intro dep c cfg began is
  exact ((inv_of_began began cfg).2 ((isReward_iff ..).mp is).2).rate

theorem bidsCounted : BidsCounted := by
  intro dep c cfg e began _ epoch
  have books := (kept_of_began began).2
  obtain ⟨is, ofCfg⟩ := epoch
  obtain ⟨rs, nodup, exact_, most, all⟩ := books.counted e is
  have receipt : ∀ r, IsReceiptOf c dep.progId cfg e r ↔ r ∈ rs := fun r => by
    rw [exact_]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    have home := (books.home r h.1).2
    rw [h.2] at home
    exact home.symm.trans ofCfg
  refine ⟨fun others once each => Nat.le_trans (said_le once fun r member => ?_) most, fun open_ => ?_⟩
  · exact (receipt r).mp (each r member)
  obtain ⟨current, -, room⟩ := books.running e is open_
  rw [ofCfg] at current
  exact ⟨current, ⟨rs, nodup, fun r => (receipt r).symm, all open_⟩, room⟩

theorem escrowNeverHanded : EscrowNeverHanded := by
  intro dep d began program is ok call member writable signer has
  have allowed := Collect.onlyIf.1 d ok
  have sound : Sound d.pid d.config.key d.config.before := by
    rw [program]
    exact (inv_of_began began d.config.key).2 ⟨is.2.1, is.2.2.1, is.2.2.2⟩
  have escrow : (rewardAt d.c d.config.key).targetEscrow = d.config.before.targetEscrow := rfl
  rw [escrow] at has
  have claims := Collect.claimsWhatAccrued d ok
  split at claims
  · rw [claims] at member
    exact nomatch member
  obtain ⟨made, calls, -, accounts, -⟩ := claims
  rw [calls, List.mem_singleton] at member
  subst member
  unfold CpiCall.hasAccount at has
  rw [accounts] at has
  obtain ⟨a, listed, same⟩ := List.mem_map.mp has
  have key : a.1 = d.config.before.targetEscrow := pubkeyToBytes_injective (congrArg Prod.fst same)
  simp only [Audit.Collect.Call.coreAccounts, List.mem_cons, List.not_mem_nil, or_false] at listed
  obtain ⟨-, dex, market, quoteMint, quoteVault, token⟩ := allowed.accounts
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sound.dex (key.symm.trans dex)
  · exact sound.market (key.symm.trans market)
  · exact allowed.notEscrow.2 key
  · exact sound.quoteMint (key.symm.trans quoteMint)
  · exact allowed.notEscrow.1 key
  · exact sound.quoteVault (key.symm.trans quoteVault)
  · exact sound.token (key.symm.trans token)

theorem sharesCovered : SharesCovered := by
  intro dep c cfg began reward rs nodup each
  have books := (kept_of_began began).2
  refine books.owed cfg reward rs ⟨nodup, fun r member => ?_⟩
  obtain ⟨e, receipt, epoch, settled⟩ := each r member
  have at_ : (bidAt c r).epochAcc = e := receipt.2.2
  refine ⟨receipt.1, receipt.2.1, ?_, ?_⟩
  · rw [at_]
    exact epoch.1
  · rw [at_]
    exact settled

end Percolator.Reward.Proofs.History
