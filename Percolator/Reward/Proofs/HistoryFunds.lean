import Percolator.Core.Audit.Plain
import Percolator.Reward.Proofs.History

/-!
# Percolator.Reward.Proofs.HistoryFunds

The money of one reward. Its quote vault and its escrow are token accounts that only the reward's address can take
from; the vault covers what the reward records, the escrow the bids of the epoch that is not settled.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History

/-- A classic token account of `mint` that only `auth` can take from. -/
structure Held (a : ChainAcct) (mint auth : Pubkey) : Prop where
  token : a.isInitSplTokenV1
  live : a.lamports ≠ 0
  mint_ : a.splMint = mint
  owner : a.splOwner = auth
  noDelegate : a.splDelegateOpt = 0
  noClose : a.splCloseAuthOpt = 0
  plain : a.splIsNative = 0

/-- A token account stays one of the same kind and owner, with no fewer tokens. -/
def Grows (a b : ChainAcct) : Prop := ∀ mint auth, Held a mint auth →
  Held b mint auth ∧ a.splAmount.toNat ≤ b.splAmount.toNat

theorem Grows.same {a b : ChainAcct} (same : b = a) : Grows a b := by
  subst same
  exact fun _ _ held => ⟨held, Nat.le_refl _⟩

/-- Where only the balance changed. -/
theorem Held.balance {a b : ChainAcct} {mint auth : Pubkey} (held : Held a mint auth)
    (only : Percolator.Core.Audit.OnlyBalance a b) : Held b mint auth := by
  obtain ⟨owner, size, lamports, bytes⟩ := only
  have byte (i : Nat) (out : i < 64 ∨ 72 ≤ i) : byteArrayRead b.data i = byteArrayRead a.data i := bytes i out
  have word (o : Nat) (out : o + 4 ≤ 64 ∨ 72 ≤ o) : byteArrayReadU32 b.data o = byteArrayReadU32 a.data o := by
    unfold byteArrayReadU32
    rw [byte o (by omega), byte (o + 1) (by omega), byte (o + 2) (by omega), byte (o + 3) (by omega)]
  have key (o : Nat) (out : o + 32 ≤ 64 ∨ 72 ≤ o) : byteArrayReadPubkey b.data o = byteArrayReadPubkey a.data o := by
    have long (q : Nat) (inside : o ≤ q ∧ q + 8 ≤ o + 32) :
        byteArrayReadU64 b.data q = byteArrayReadU64 a.data q := by
      unfold byteArrayReadU64
      rw [word q (by omega), word (q + 4) (by omega)]
    unfold byteArrayReadPubkey
    rw [long o (by omega), long (o + 8) (by omega), long (o + 16) (by omega), long (o + 24) (by omega)]
  obtain ⟨⟨program, sized, state⟩, live, mint_, owned, delegate, close, plain⟩ := held
  refine ⟨⟨owner.trans program, size.trans sized, (byte 108 (by omega)).trans state⟩, ?_,
    (key 0 (by omega)).trans mint_, (key 32 (by omega)).trans owned, (word 72 (by omega)).trans delegate,
    (word 129 (by omega)).trans close, (word 109 (by omega)).trans plain⟩
  rw [lamports plain]
  exact live

theorem Grows.balance {a b : ChainAcct} (only : Percolator.Core.Audit.OnlyBalance a b)
    (more : a.splAmount.toNat ≤ b.splAmount.toNat) : Grows a b :=
  fun _ _ held => ⟨held.balance only, more⟩

/-- Where only the lamports changed, and did not fall. -/
theorem Grows.lamports {a b : ChainAcct} {l : UInt64} (same : b = { a with lamports := l })
    (more : a.lamports.toNat ≤ l.toNat) : Grows a b := by
  subst same
  intro mint auth held
  obtain ⟨token, live, mint_, owned, delegate, close, plain⟩ := held
  refine ⟨⟨token, fun zero => ?_, mint_, owned, delegate, close, plain⟩, Nat.le_refl _⟩
  apply live
  apply UInt64.toNat_inj.mp
  rw [show l = 0 from zero] at more
  exact Nat.le_zero.mp more

/-- The token program's rule, where the account's owner did not sign. -/
theorem Grows.rule {signers : List Pubkey} {a b : ChainAcct} (rule : SplTokenV1AcctRuleFull signers a (some b))
    (unsigned : a.splOwner ∉ signers) (mint auth : Pubkey) (held : Held a mint auth) :
    Held b mint auth ∧ a.splAmount.toNat ≤ b.splAmount.toNat := by
  rcases rule with ⟨b', is, token, mint_, owned, delegate, -, close, -, more, lamports, plain⟩ | h | ⟨nz, -⟩ | ⟨nz, -⟩
  · cases is
    obtain ⟨_, live, mint', owned', delegate', close', plain'⟩ := held
    refine ⟨⟨token, fun zero => ?_, mint_.trans mint', owned.trans owned', delegate.trans delegate',
      close.trans close', plain.trans plain'⟩, more⟩
    apply live
    apply UInt64.toNat_inj.mp
    rw [zero] at lamports
    exact Nat.le_zero.mp lamports
  · exact absurd h unsigned
  · exact absurd held.noDelegate nz
  · exact absurd held.noClose nz

/-- What the money of the reward `cfg` is when it is in order. -/
structure Funds (pid cfg : Pubkey) (c : Chain) : Prop where
  accounts : ∃ auth, IsAuthority c pid cfg auth ∧
    Held (c.acctOrEmpty (rewardAt c cfg).quoteVault) (rewardAt c cfg).quoteMint auth ∧
    Held (c.acctOrEmpty (rewardAt c cfg).targetEscrow) (rewardAt c cfg).targetMint auth
  owed : (rewardAt c cfg).pendingClaims.toNat + (rewardAt c cfg).activeQuote.toNat ≤ vaultHolds c cfg
  bids : ∀ e, IsEpoch c pid e → (epochAt c e).cfg = cfg → (epochAt c e).settled = 0 →
    (epochAt c e).totalBids.toNat ≤ escrowHolds c cfg ∧ (epochAt c e).pot.toNat ≤ (rewardAt c cfg).activeQuote.toNat

variable {pid cfg : Pubkey} {c c' : Chain}

/-- Where the reward's record and its open epochs stay and its token accounts only grow. -/
theorem Funds.mono (funds : Funds pid cfg c) (same : rewardAt c' cfg = rewardAt c cfg)
    (epochs : ∀ e, IsEpoch c' pid e → (epochAt c' e).cfg = cfg → (epochAt c' e).settled = 0 →
      IsEpoch c pid e ∧ epochAt c' e = epochAt c e)
    (vault : Grows (c.acctOrEmpty (rewardAt c cfg).quoteVault) (c'.acctOrEmpty (rewardAt c cfg).quoteVault))
    (escrow : Grows (c.acctOrEmpty (rewardAt c cfg).targetEscrow) (c'.acctOrEmpty (rewardAt c cfg).targetEscrow)) :
    Funds pid cfg c' := by
  obtain ⟨auth, is, heldV, heldE⟩ := funds.accounts
  obtain ⟨newV, moreV⟩ := vault _ _ heldV
  obtain ⟨newE, moreE⟩ := escrow _ _ heldE
  refine ⟨⟨auth, ?_, ?_, ?_⟩, ?_, fun e isE ofCfg open_ => ?_⟩
  · unfold IsAuthority at is ⊢
    rwa [same]
  · rw [same]
    exact newV
  · rw [same]
    exact newE
  · unfold vaultHolds
    rw [same]
    exact Nat.le_trans funds.owed moreV
  · obtain ⟨was, at_⟩ := epochs e isE ofCfg open_
    rw [at_] at ofCfg open_ ⊢
    unfold escrowHolds
    rw [same]
    have old := funds.bids e was ofCfg open_
    exact ⟨Nat.le_trans old.1 moreE, old.2⟩

/-- Nobody but the program signs for a reward's address. -/
theorem authority_alone {dep : Deployment} (addresses : ProgramAddresses dep) {auth : Pubkey}
    (is : IsAuthority c dep.progId cfg auth) :
    dep.isProgPda auth ∧ dep.isOffCurve auth ∧ ¬ dep.pdaSigns auth :=
  addresses _ _ is

theorem not_signed {dep : Deployment} (addresses : ProgramAddresses dep) {auth : Pubkey} {sg : List Pubkey}
    (is : IsAuthority c dep.progId cfg auth)
    (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns sg) : auth ∉ sg := by
  intro member
  obtain ⟨-, off, never⟩ := authority_alone addresses is
  rcases signed auth member with h | h
  · exact h.2 off
  · exact never h.1

theorem not_external {dep : Deployment} (addresses : ProgramAddresses dep) {auth : Pubkey}
    (is : IsAuthority c dep.progId cfg auth) :
    ExternalCannotSign dep.isOffCurve dep.isProgPda dep.userSigns auth :=
  have facts := authority_alone addresses is
  .inl ⟨facts.2.1, facts.1⟩

/-- An account that the reward's address can take from is none of the program's. -/
theorem Held.foreign {a : ChainAcct} {mint auth : Pubkey} (held : Held a mint auth) (program : pid ≠ splTokenProgId) :
    a.owner ≠ pid := fun own => program (own.symm.trans held.token.1)

end Percolator.Reward.Proofs.History
