import Percolator.Reward.Audit.History
import Percolator.Reward.Proofs.HistoryStep
import LeanSVM.Verify.CallOurs

/-!
# Percolator.Reward.Proofs.HistoryInv

What one instruction, of this program or another, leaves of an account: a reward stays a reward with the same fixed
fields, a new reward names another program as its Core, and no account of the program looks like a DEX of Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Audit.History

/-- Of the config only the current epoch, the rate and the running sums differ. -/
def SameReward (a b : Reward.Rec.Reward) : Prop :=
  b = { a with
    activeEpochAcc := b.activeEpochAcc, rate := b.rate, activeEpochId := b.activeEpochId,
    activeQuote := b.activeQuote, pendingClaims := b.pendingClaims }

theorem SameReward.refl (a : Reward.Rec.Reward) : SameReward a a := rfl

theorem SameReward.trans {a b c : Reward.Rec.Reward} (first : SameReward a b) (then_ : SameReward b c) :
    SameReward a c := by
  unfold SameReward at *
  rw [then_, first]

/-- No account of the program looks like a DEX record of Core. -/
def NoDex (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid → byteArrayReadU32 (c.acctOrEmpty k).data 0 ≠ Percolator.Rec.Dex.marker

/-- The account holds a config of this program, with or without lamports. -/
def Looks (c : Chain) (pid k : Pubkey) : Prop :=
  (c.acctOrEmpty k).owner = pid ∧ (c.acctOrEmpty k).data.size = Reward.Rec.Reward.size.toNat ∧
  byteArrayReadU32 (c.acctOrEmpty k).data 0 = Reward.Rec.Reward.marker

theorem isReward_iff (c : Chain) (pid k : Pubkey) : IsReward c pid k ↔ (c.acctOrEmpty k).lamports ≠ 0 ∧ Looks c pid k :=
  Iff.rfl

/-- The reserve rate is within the range that `InitReward` accepts. -/
def RateOk (r : Reward.Rec.Reward) : Prop := r.minRate.toNat ≤ r.rate.toNat ∧ r.rate.toNat ≤ MAX_RATE_E6.toNat

/-- What every config of this program holds: another program as its Core, a target escrow that is none of the
accounts that `Collect` hands to the Core, but for the DEX vault, which it checks itself, and a rate within its range. -/
structure Sound (pid k : Pubkey) (r : Reward.Rec.Reward) : Prop where
  core : r.percProg ≠ pid
  dex : r.targetEscrow ≠ r.dex
  market : r.targetEscrow ≠ r.market
  quoteMint : r.targetEscrow ≠ r.quoteMint
  quoteVault : r.targetEscrow ≠ r.quoteVault
  token : r.targetEscrow ≠ splTokenProgId
  authority : LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes k⟩⟩,
    ⟨⟨[r.pdaBump]⟩⟩] pid r.targetEscrow = false
  rate : RateOk r

theorem Sound.same {pid k : Pubkey} {a b : Reward.Rec.Reward} (sound : Sound pid k a) (same : SameReward a b)
    (rate : RateOk b) : Sound pid k b := by
  obtain ⟨core, dex, market, quoteMint, quoteVault, token, authority, -⟩ := sound
  unfold SameReward at same
  rw [same] at rate ⊢
  exact ⟨core, dex, market, quoteMint, quoteVault, token, authority, rate⟩

/-- What one instruction has to show for the account `k`. -/
structure Fine (pid : Pubkey) (c c' : Chain) (k : Pubkey) : Prop where
  keep : IsReward c pid k → IsReward c' pid k ∧ SameReward (rewardAt c k) (rewardAt c' k)
  new : Looks c' pid k →
    Looks c pid k ∧ SameReward (rewardAt c k) (rewardAt c' k) ∧ (RateOk (rewardAt c k) → RateOk (rewardAt c' k)) ∨
      Sound pid k (rewardAt c' k)
  dex : NoDex c pid k → NoDex c' pid k

variable {pid : Pubkey} {c c' : Chain} {k : Pubkey}

/-- Nothing but lamports changed, and they did not fall. -/
theorem fine_lamports {l : UInt64} (same : c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l })
    (more : (c.acctOrEmpty k).lamports.toNat ≤ l.toNat) : Fine pid c c' k := by
  have data : (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by rw [same]
  have owner : (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner := by rw [same]
  have lamports : (c'.acctOrEmpty k).lamports = l := by rw [same]
  have record : rewardAt c' k = rewardAt c k := by
    unfold rewardAt
    rw [data]
  refine ⟨fun is => ⟨⟨?_, owner.trans is.2.1, data ▸ is.2.2.1, data ▸ is.2.2.2⟩, record ▸ .refl _⟩,
    fun is => ?_, fun no own => ?_⟩
  · rw [lamports]
    intro zero
    apply is.1
    apply UInt64.toNat_inj.mp
    rw [zero] at more
    exact Nat.le_zero.mp more
  · exact .inl ⟨⟨owner ▸ is.1, data ▸ is.2.1, data ▸ is.2.2⟩, record ▸ .refl _, fun ok => record ▸ ok⟩
  · rw [data]
    exact no (owner ▸ own)

theorem fine_same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Fine pid c c' k :=
  fine_lamports (l := (c.acctOrEmpty k).lamports) same (Nat.le_refl _)

/-- An account that is handed to the program does not start like a record. -/
def Blank (pid : Pubkey) (c c' : Chain) : Prop := ∀ k, (c.acctOrEmpty k).owner ≠ pid →
  (c'.acctOrEmpty k).owner = pid → byteArrayReadU32 (c'.acctOrEmpty k).data 0 = 0

/-- An account that was not the program's: `Blank` says all that is needed. -/
theorem fine_foreign (before : (c.acctOrEmpty k).owner ≠ pid) (blank : Blank pid c c') : Fine pid c c' k := by
  have zero : (c'.acctOrEmpty k).owner = pid → byteArrayReadU32 (c'.acctOrEmpty k).data 0 = 0 := blank k before
  refine ⟨fun is => absurd is.2.1 before, fun is => ?_, fun _ own => ?_⟩
  · exact absurd ((zero is.1).symm.trans is.2.2) (by decide)
  · rw [zero own]
    decide

/-- Nothing but lamports changed, and they did not fall. -/
def Only (c c' : Chain) (k : Pubkey) : Prop := ∃ l : UInt64, (c.acctOrEmpty k).lamports.toNat ≤ l.toNat ∧
  c'.acctOrEmpty k = { c.acctOrEmpty k with lamports := l }

theorem Only.same (same : c'.acctOrEmpty k = c.acctOrEmpty k) : Only c c' k :=
  ⟨(c.acctOrEmpty k).lamports, Nat.le_refl _, same⟩

theorem Only.fine (only : Only c c' k) : Fine pid c c' k := by
  obtain ⟨l, more, same⟩ := only
  exact fine_lamports same more

/-- The handler did not write the account, and its call took nothing from the program's accounts. -/
theorem Only.of_untouched {c₁ : Chain} {writes : List (Pubkey × HandlerContract.Contract.Words)}
    (wrote : Wrote c c₁ pid writes) (kept : OursKept pid c₁ c') (out : k ∉ writes.map Prod.fst)
    (own : (c.acctOrEmpty k).owner = pid) : Only c c' k := by
  have same : c₁.acctOrEmpty k = c.acctOrEmpty k := wrote.others k out
  obtain ⟨is, more⟩ := kept k (by rw [same, own])
  rw [same] at is more
  exact ⟨_, UInt64.le_iff_toNat_le.mp more, is⟩

/-- The account is no config before or after, and what it holds after is no DEX of Core. -/
theorem fine_other (before : (c.acctOrEmpty k).data.size ≠ Reward.Rec.Reward.size.toNat)
    (after : (c'.acctOrEmpty k).data.size ≠ Reward.Rec.Reward.size.toNat)
    (noDex : (c'.acctOrEmpty k).owner = pid → byteArrayReadU32 (c'.acctOrEmpty k).data 0 ≠ Percolator.Rec.Dex.marker) :
    Fine pid c c' k :=
  ⟨fun is => absurd is.2.2.1 before, fun is => absurd is.2.1 after, fun _ => noDex⟩

/-- A config that is written and keeps its fixed fields. -/
theorem fine_config (before : IsReward c pid k) (after : IsReward c' pid k)
    (same : SameReward (rewardAt c k) (rewardAt c' k)) (rate : RateOk (rewardAt c k) → RateOk (rewardAt c' k)) :
    Fine pid c c' k := by
  refine ⟨fun _ => ⟨after, same⟩, fun _ => .inl ⟨((isReward_iff ..).mp before).2, same, rate⟩, fun _ _ => ?_⟩
  · rw [after.2.2.2]
    decide

/-- A blank record becomes a config that names another program as its Core. -/
theorem fine_new (blank : byteArrayReadU32 (c.acctOrEmpty k).data 0 = 0) (after : IsReward c' pid k)
    (sound : Sound pid k (rewardAt c' k)) : Fine pid c c' k := by
  refine ⟨fun is => ?_, fun _ => .inr sound, fun _ _ => ?_⟩
  · exact absurd (blank.symm.trans is.2.2.2) (by decide)
  · rw [after.2.2.2]
    decide

end Percolator.Reward.Proofs.History
