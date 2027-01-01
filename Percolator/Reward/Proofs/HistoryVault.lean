import Percolator.Reward.Proofs.HistoryMoney
import Percolator.Reward.Proofs.HistoryMoneyClaim
import Percolator.Reward.Proofs.SettleEpochWorks
import Percolator.Reward.Proofs.ClaimQuoteWorks

/-!
# Percolator.Reward.Proofs.HistoryVault

Every instruction, the removal of empty accounts and time keep the money of a reward in order, so histories do:
`VaultCoversDebts` and `EscrowHoldsBids`, and with them all sentences about histories.

`OwnAuthority` is assumed of the chain at the end. A reward stays, with its bump, so it holds at every chain before.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

variable {cfg : Pubkey} {pid : Pubkey}

/-- Where nothing but lamports changed, and no record. -/
theorem funds_quiet {c c' : Chain} (books : Books pid c)
    (calm : ∀ k, Calm pid c c' k) (funds : IsReward c pid cfg → Funds pid cfg c)
    (tokens : ∀ k mint auth, IsAuthority c pid cfg auth → Held (c.acctOrEmpty k) mint auth →
      Grows (c.acctOrEmpty k) (c'.acctOrEmpty k))
    (reward : IsReward c' pid cfg) : Funds pid cfg c' := by
  have out : Outside pid c c' [] := ⟨fun k _ => calm k, books.live⟩
  have record := out.reward (k := cfg) List.not_mem_nil
  have was := record.1.mp reward
  have known := funds was
  obtain ⟨auth, is, heldV, heldE⟩ := known.accounts
  refine known.mono (record.2 was) (fun e isE _ _ => ?_) (tokens _ _ _ is heldV) (tokens _ _ _ is heldE)
  have at_ := out.epoch (k := e) List.not_mem_nil
  exact ⟨at_.1.mp isE, at_.2 (at_.1.mp isE)⟩

/-- An instruction of the history treats the money as it should. -/
theorem step_funds {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (addresses : ProgramAddresses dep) {c c' : Chain} {e : TxEntry}
    (run : MoneyStep dep cfg c e c')
    (inv : Inv dep.progId c) (start : Before dep.progId cfg c) (reward : IsReward c' dep.progId cfg) :
    Funds dep.progId cfg c' := by
  cases e with
  | ours ms sg ix calls =>
    suffices Inv dep.progId c → Before dep.progId cfg c → IsReward c' dep.progId cfg → Funds dep.progId cfg c' from
      this inv start reward
    clear inv start reward
    refine ours_cases (P := fun c c' => Inv dep.progId c → Before dep.progId cfg c → IsReward c' dep.progId cfg →
      Funds dep.progId cfg c') same run fun signed => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d _ is ok inv start reward
      rw [← is] at start reward ⊢
      exact init_money d ok start (init_blank d ok) reward
    · intro d _ is ok _ start reward
      rw [← is] at start reward ⊢
      exact start_money d ok start (start_blank d ok) reward
    · intro d _ is signers ok inv start reward
      rw [← is] at start reward ⊢
      refine bid_money d ok start (bid_blank d ok) (fun auth h => ?_) reward
      rw [is] at h
      rw [signers]
      exact not_signed addresses h signed
    · intro d _ is ok inv start reward
      rw [← is] at start reward ⊢
      exact settle_money d ok start (settle_blank d ok) reward
    · intro d _ is signers ok inv start reward
      rw [← is] at start reward ⊢
      refine claim_money d ok start (claim_blank d ok) (fun auth h => ?_) reward
      rw [is] at h
      rw [signers]
      exact not_signed addresses h signed
    · intro d _ is _ good ok inv start reward
      rw [← is] at inv start reward ⊢
      refine collect_money d ok start inv (collect_blank d ok inv) good (fun auth h => ?_) reward
      rw [is] at h
      exact not_external addresses h
  | other p =>
    have entry : EntryStep dep c (.other p) c' := run
    cases entry with
    | other notOurs rules _ =>
      have blank := other_blank notSystem notOurs rules
      have calm : ∀ k, Calm dep.progId c c' k := fun k => by
        by_cases own : (c.acctOrEmpty k).owner = dep.progId
        case neg => exact calm_foreign own blank
        refine Only.calm ?_ (start.books.live k)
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
      refine funds_quiet start.books calm start.funds (fun k mint auth is held => ?_) reward
      cases get : c.accts k with
      | none =>
        have live := held.live
        simp only [Chain.acctOrEmpty, get] at live
        exact absurd rfl live
      | some a =>
        have before : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [before] at held ⊢
        by_cases token : p = splTokenProgId
        · obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
          have ruled := rule k a get held.token
          have unsigned : a.splOwner ∉ signers := fun member => by
            rw [held.owner] at member
            exact valid auth member (not_external addresses is)
          obtain ⟨b, after⟩ : ∃ b, c'.accts k = some b := by
            rcases ruled with ⟨b, after, -⟩ | h | ⟨nz, -⟩ | ⟨nz, -⟩
            · exact ⟨b, after⟩
            · exact absurd h unsigned
            · exact absurd held.noDelegate nz
            · exact absurd held.noClose nz
          have now : c'.acctOrEmpty k = b := by simp only [Chain.acctOrEmpty, after]
          rw [after] at ruled
          rw [now]
          exact Grows.rule ruled unsigned
        · have notTheirs : a.owner ≠ p := fun h => token (h.symm.trans held.token.1)
          obtain ⟨lamports, more, now⟩ := rules.ownerRule k a get notTheirs
          exact Grows.lamports (l := lamports) (by simp only [Chain.acctOrEmpty, now]) more

theorem reap_funds {c : Chain} (books : Books pid c) (notSystem : pid ≠ systemProgId)
    (funds : IsReward c pid cfg → Funds pid cfg c) (reward : IsReward (reapZeroLamportAccounts c) pid cfg) :
    Funds pid cfg (reapZeroLamportAccounts c) := by
  refine funds_quiet books (reap_calm notSystem books) funds (fun k mint auth _ held => ?_) reward
  have same : (reapZeroLamportAccounts c).acctOrEmpty k = c.acctOrEmpty k := by
    have live := held.live
    cases get : c.accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at live
      exact absurd rfl live
    | some a =>
      simp only [Chain.acctOrEmpty, get] at live
      have after := reapZeroLamportAccounts_accts_some.mpr ⟨get, live⟩
      simp only [Chain.acctOrEmpty, get, after]
  exact .same same

/-- What the money of the reward `cfg` needs of a chain on the way to `last`. -/
structure Way (pid cfg : Pubkey) (last c : Chain) : Prop where
  inv : Inv pid c
  books : Books pid c
  funds : IsReward c pid cfg → Funds pid cfg c

/-- Every reward of the chain is still a reward of the last one, with its bump. -/
theorem alone_before {pid cfg : Pubkey} {c last : Chain} (alone : OwnAuthority last pid cfg)
    (stays : ∀ k, IsReward c pid k → IsReward last pid k ∧ SameReward (rewardAt c k) (rewardAt last k))
    (reward : IsReward c pid cfg) : OwnAuthority c pid cfg := by
  have bump : ∀ r, IsReward c pid r → (rewardAt last r).pdaBump = (rewardAt c r).pdaBump := fun r h => by
    rw [(stays r h).2]
  have carried : ∀ r, IsReward c pid r → ∀ k, IsAuthority c pid r k → IsAuthority last pid r k := fun r h k is => by
    unfold IsAuthority at is ⊢
    rwa [bump r h]
  exact ⟨fun g k is theirs mine => alone.1 g k (stays g is).1 (carried g is k theirs) (carried cfg reward k mine),
    fun g k is mine => alone.2 g k (stays g is).1 (carried cfg reward k mine)⟩

theorem path_of_money {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (path : HistoryPath (MoneyStep dep cfg) a es b) : HistoryPath (EntryStep dep) a es b := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih => exact .entry step.step ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

theorem way_of_history {dep : Deployment} (same : dep.entrypoint = Percolator.Reward.Handlers.dispatch)
    (notSystem : dep.progId ≠ systemProgId) (program : dep.progId ≠ splTokenProgId)
    (addresses : ProgramAddresses dep) {b c : Chain} {es : List TxEntry}
    (path : HistoryPath (MoneyStep dep cfg) b es c) (alone : OwnAuthority c dep.progId cfg)
    (before : Way dep.progId cfg c b) : Way dep.progId cfg c c := by
  induction path with
  | nil => exact before
  | @entry x y z e es step rest ih =>
    have plain : EntryStep dep x e y := step.step
    have kept : Kept dep.progId x y :=
      (Kept.of_fine ⟨before.inv, before.books, fun _ is => ⟨is, .refl _⟩⟩
        (step_books same notSystem program plain before.inv before.books)
        (step_fine same notSystem program plain before.inv) : Kept dep.progId x y)
    refine ih alone ⟨kept.inv, kept.books, fun reward => ?_⟩
    have onward := kept_of_history same notSystem program (path_of_money rest) (a := y)
      ⟨kept.inv, kept.books, fun _ is => ⟨is, .refl _⟩⟩
    refine step_funds same notSystem addresses step before.inv
      ⟨before.books, before.funds, fun was => ?_, fun was => ?_, program⟩ reward
    · refine alone_before alone (fun k is => ?_) was
      obtain ⟨there, first⟩ := kept.rewards k is
      obtain ⟨last, then_⟩ := onward.rewards k there
      exact ⟨last, first.trans then_⟩
    · exact (before.inv cfg).2 ⟨was.2.1, was.2.2⟩
  | reap _ ih =>
    exact ih alone ⟨inv_of_fine before.inv (reap_fine notSystem _), reap_books notSystem before.books,
      reap_funds before.books notSystem before.funds⟩
  | time slot accts _ ih =>
    have calm := fun k => (Only.same (same_accts accts k)).calm (before.books.live k)
    exact ih alone ⟨inv_of_fine before.inv fun k => fine_same (same_accts accts k), books_calm before.books calm,
      funds_quiet before.books calm before.funds fun k _ _ _ _ => .same (same_accts accts k)⟩

theorem funds_of_backed {dep : Deployment} {c : Chain} (backed : Backed dep cfg c) (addresses : ProgramAddresses dep)
    (reward : IsReward c dep.progId cfg) (alone : OwnAuthority c dep.progId cfg) :
    Funds dep.progId cfg c ∧ Books dep.progId c ∧ Inv dep.progId c := by
  obtain ⟨same, notSystem, program, c₀, history, fresh, path⟩ := backed
  have none : ∀ k, ¬ Tagged c₀ dep.progId k := fun k is => fresh k is.1
  have inv : Inv dep.progId c₀ := fun k =>
    ⟨fun own => absurd own (fresh k), fun looks => absurd looks.1 (fresh k)⟩
  have books : Books dep.progId c₀ :=
    ⟨fun k is => absurd is (none k), fun r is => absurd is.2.1 (fresh r), fun e is => absurd is.2.1 (fresh e),
      fun e is => absurd is.2.1 (fresh e), fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun g is => absurd is.2.1 (fresh g), fun e is => absurd is.2.1 (fresh e),
      fun r is => absurd is.2.1 (fresh r)⟩
  have way := way_of_history same notSystem program addresses path alone
    ⟨inv, books, fun is => absurd is.2.1 (fresh cfg)⟩
  exact ⟨way.funds reward, way.books, way.inv⟩

theorem vaultCoversDebts : VaultCoversDebts := fun _ _ _ backed addresses reward alone =>
  (funds_of_backed backed addresses reward alone).1.owed

theorem escrowHoldsBids : EscrowHoldsBids := fun _ _ _ e backed addresses reward alone epoch open_ =>
  ((funds_of_backed backed addresses reward alone).1.bids e epoch.1 epoch.2 open_).1

theorem neverStuck : NeverStuck := by
  intro dep d backed addresses self reward alone running current over count distinct writable escrowAt mintAt token
    authority mintLive grants ready
  obtain ⟨funds, books, inv⟩ := funds_of_backed backed addresses reward alone
  have config : IsReward d.c d.pid d.config.key := self.symm ▸ reward
  obtain ⟨epoch, ofCfg, open_⟩ := books.current _ reward running
  change IsEpoch d.c dep.progId d.config.before.activeEpochAcc at epoch
  change (epochAt d.c d.config.before.activeEpochAcc).cfg = d.config.key at ofCfg
  change (epochAt d.c d.config.before.activeEpochAcc).settled = 0 at open_
  rw [current] at epoch ofCfg open_
  have sound := (inv d.config.key).2 ((isReward_iff ..).mp reward).2
  have quote : 0 < d.config.before.activeQuote.toNat := Nat.pos_of_ne_zero fun zero =>
    running (UInt64.toNat_inj.mp zero)
  have room := (books.running _ epoch open_).2.2
  have covered : d.config.before.pendingClaims.toNat + d.config.before.activeQuote.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt funds.owed (UInt64.toNat_lt _)
  have pot : d.epoch.before.pot.toNat ≤ d.config.before.activeQuote.toNat :=
    (funds.bids _ epoch ofCfg open_).2
  have paid : d.paid ≤ d.epoch.before.pot.toNat := by
    unfold Audit.SettleEpoch.Call.paid
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (_ + _)]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  obtain ⟨auth, -, -, held⟩ := funds.accounts
  change Held (d.c.acctOrEmpty d.config.before.targetEscrow) d.config.before.targetMint auth at held
  have escrow : Held d.escrow.old d.config.before.targetMint auth := by
    rw [← escrowAt] at held
    exact held
  refine Percolator.Reward.Proofs.SettleEpoch.works d ⟨count, distinct, writable, ⟨config, quote, current⟩,
    ⟨self.symm ▸ epoch, ofCfg, open_, over⟩, ⟨escrowAt, mintAt, token⟩,
    ⟨escrow.live, escrow.token.1, Nat.le_of_eq escrow.token.2.1.symm⟩, mintLive, authority,
    ⟨room, by omega⟩⟩ grants ready

theorem claimNeverStuck : ClaimNeverStuck := by
  intro dep d backed addresses self reward alone epoch settled receipt bidder count distinct signed writable vaultAt
    mintAt token room grants ready
  obtain ⟨funds, books, -⟩ := funds_of_backed backed addresses reward alone
  rw [← self] at books epoch receipt
  have rewardD : IsReward d.c d.pid d.config.key := self.symm ▸ reward
  have open_ : IsBid d.c d.pid d.receipt.key := receipt.1
  have mine : Payable d.c d.pid d.config.key d.receipt.key := by
    have at_ : (bidAt d.c d.receipt.key).epochAcc = d.epoch.key := receipt.2.2
    refine ⟨open_, receipt.2.1, ?_, ?_⟩
    · rw [at_]
      exact epoch.1
    · rw [at_]
      exact settled
  have covered := books.owed _ rewardD [d.receipt.key] ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
    fun r member => List.mem_singleton.mp member ▸ mine⟩
  have part : d.pay ≤ share d.c d.receipt.key := by
    have is : share d.c d.receipt.key = d.share := by
      unfold share Audit.ClaimQuote.Call.share
      dsimp only
      rw [show (bidAt d.c d.receipt.key).epochAcc = d.epoch.key from receipt.2.2]
      rfl
    unfold Audit.ClaimQuote.Call.pay
    rw [is]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  change share d.c d.receipt.key + 0 ≤ d.config.before.pendingClaims.toNat at covered
  obtain ⟨auth, -, held, -⟩ := funds.accounts
  change Held (d.c.acctOrEmpty d.config.before.quoteVault) d.config.before.quoteMint auth at held
  have vault : Held d.vault.old d.config.before.quoteMint auth := by
    rw [← vaultAt] at held
    exact held
  have stamped := books.stamped _ open_
  rw [show (bidAt d.c d.receipt.key).epochAcc = d.epoch.key from receipt.2.2] at stamped
  refine Percolator.Reward.Proofs.ClaimQuote.works d ⟨count, distinct, signed, writable, rewardD,
    ⟨epoch.1, epoch.2, settled⟩, ⟨open_, receipt.2.1, receipt.2.2, bidder, stamped⟩, ⟨vaultAt, mintAt, token⟩,
    ⟨vault.live, token ▸ vault.token.1, Nat.le_of_eq vault.token.2.1.symm⟩,
    ⟨books.fits _ epoch.1, by omega⟩, room⟩ grants (ready ?_)
  have all := vaultCoversDebts dep d.c d.config.key backed addresses reward alone
  have holds : vaultHolds d.c d.config.key = d.vault.old.splAmount.toNat := by
    unfold vaultHolds
    rw [show (rewardAt d.c d.config.key).quoteVault = d.vault.key from vaultAt.symm]
    rfl
  have owes : (rewardAt d.c d.config.key).pendingClaims = d.config.before.pendingClaims := rfl
  rw [holds, owes] at all
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.History."

end Percolator.Reward.Proofs.History
