import LeanSVM.Verify.ExitViewAuto
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.AccountFunding
import LeanSVM.Verify.Query
import LeanSVM.Verify.HandlerStore

/-!
Shared delayed-exit request/wait/settlement scaffold and helper lemmas for insurance/buffer
and vault withdrawal proofs (#200, #203, #231).
-/
namespace Percolator.Verify.PromiseDelayedExitFwdKit
open LeanSVM LeanSVM.Verify ConstructiveChainAuto ConstructiveExitAuto HandlerContract

/-- The share argument of an exit instruction `[tag : u8, shares : u64]`: its offset, and its value in `ix`. -/
scoped notation "ixShares" => (1 : UInt64)

/-- The share argument of the exit instruction `ix`. -/
abbrev ixReq (ix : ByteArray) : UInt64 := byteArrayReadU64 ix (UInt64.toNat ixShares)

/-- Shared request-to-maturity lift: any committed `ExitStep` that writes a queued receipt ticket
    matures after advancing the chain slot by `delay`, opening the delayed-withdrawal timer gate. -/
theorem request_matures_of_step {Rec : Type} {P : AgavePolicy} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey} {prog : SvmProgram}
    {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)}
    {readRec : Chain → Rec} {pendingOf unlockOf : Rec → UInt64} {ticket : Rec} {delay : UInt64}
    (hStep : ∃ t, ExitStep P pid prog S dirty t ∧ readRec (commitTx c ms sg t) = ticket)
    (hAdv : ∀ c' sl, readRec (advanceSlot c' sl) = readRec c')
    (slotFit : c.slot.toNat + delay.toNat < 2 ^ 64)
    (pos : 0 < pendingOf ticket) (unlockEq : unlockOf ticket = c.slot + delay) :
    ∃ t c', ExitStep P pid prog S dirty t ∧
      c' = advanceSlot (commitTx c ms sg t) (c.slot + delay) ∧
      c.slot.toNat ≤ c'.slot.toNat ∧
      readRec c' = ticket ∧
      0 < pendingOf (readRec c') ∧
      unlockOf (readRec c') ≤ c'.slot := by
  obtain ⟨t, step, stored⟩ := hStep
  have stored' : readRec (advanceSlot (commitTx c ms sg t) (c.slot + delay)) = ticket :=
    (hAdv _ _).trans stored
  exact ⟨t, _, step, rfl, wait_of_delay slotFit, stored', stored' ▸ pos,
    stored' ▸ unlockEq ▸ UInt64.le_refl _⟩

/-- Shared two-account `Query.Update2.Safe` helper for distinct, writable, program-owned accounts. -/
theorem twoAcct_safe {ι : Type} {x : Query.Inputs ι} {v r : ι} {sz₁ sz₂ : UInt64}
    {fs₁ fs₂ : Contract.Words}
    (ne : (!decide (x.key v = x.key r)) = true)
    (wrV : x.writable v = true) (ownV : decide ((x.acct v).owner = x.pid) = true)
    (szV : UInt64.ofNat (x.acct v).data.size = sz₁)
    (wrR : x.writable r = true) (ownR : decide ((x.acct r).owner = x.pid) = true)
    (szR : UInt64.ofNat (x.acct r).data.size = sz₂)
    (fit₁ : ∀ f ∈ fs₁, f.1.toNat + 8 ≤ sz₁.toNat)
    (fit₂ : ∀ f ∈ fs₂, f.1.toNat + 8 ≤ sz₂.toNat) :
    x.key v ≠ x.key r ∧ x.writable v = true ∧ (x.acct v).owner = x.pid ∧
      Contract.Fits (x.acct v).data.size fs₁ ∧
      x.writable r = true ∧ (x.acct r).owner = x.pid ∧ Contract.Fits (x.acct r).data.size fs₂ := by
  have vSize : sz₁.toNat ≤ (x.acct v).data.size := by
    rw [← szV, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  have rSize : sz₂.toNat ≤ (x.acct r).data.size := by
    rw [← szR, UInt64.toNat_ofNat']
    exact Nat.mod_le _ _
  simp only [Bool.not_eq_true'] at ne
  exact ⟨of_decide_eq_false ne, wrV, of_decide_eq_true ownV, fun f hf => Nat.le_trans (fit₁ f hf) vSize,
    wrR, of_decide_eq_true ownR, fun f hf => Nat.le_trans (fit₂ f hf) rSize⟩

/-- Any non-empty account in a `LedgerFunds` chain has nonzero lamports. -/
theorem live_of_data_pos {c : Chain} {k : Pubkey} (funded : LedgerFunds c)
    (hPos : 0 < (c.acctOrEmpty k).data.size) : (c.acctOrEmpty k).lamports ≠ 0 := by
  cases h : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, h] at hPos
  | some a =>
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup h]
    exact funded.live k a h

/-- If two actions produce the same step on states `s₁, s₂`, binding the same continuation gives the same result. -/
theorem bind_same_first {α β : Type} (m₁ m₂ : SolanaM α) (f : α → SolanaM β) (s₁ s₂ : SvmState)
    (hEq : m₁ s₁ = m₂ s₂) : (m₁ >>= f) s₁ = (m₂ >>= f) s₂ := by
  change (match m₁ s₁ with | .ok a s' => f a s' | .err e s' => .err e s') =
    (match m₂ s₂ with | .ok a s' => f a s' | .err e s' => .err e s')
  rw [hEq]

end Percolator.Verify.PromiseDelayedExitFwdKit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseDelayedExitFwdKit."
