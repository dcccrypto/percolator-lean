import Percolator.Core.Impl.PotPayout

/-!
# Core Op 21 `ClaimReward`: the market's reward recipient takes the fees that the market collected for them

The checks and the payment are those of Ops 9 and 25 (`Impl/PotPayout.lean`); amount 0 means all that is there. The
accounts come in another order, which other programs rely on (Reward `Collect` calls this).
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.ClaimReward

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslPubkeyQuery
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator
open Percolator.Rec (Dex Market)
open Percolator.Core.Impl.PotPayout

accounts Claim := dex, mkt, auth, mint, vault, dest, token

open Claim in
/-- The payment of Ops 9 and 25, at the places of this instruction's accounts. -/
@[inline] def claimPayment : SplTransferCall (Fin Claim.count) Seen UInt64 where
  tokProg  := token
  src      := vault
  mint     := mint
  dst      := dest
  auth     := .pda vault TAG_DEX_VAULT dex Seen.bump
  amount   := fun v _ => v.amount
  decimals := Seen.decimals
  programs := .classic

open Claim in
/-- Op 21. Data: `[21, amount : u64]`, where 0 asks for all. -/
@[inline] def claim (_ : UInt64) : Handler 1 (Fin Claim.count) 9 Seen UInt64 where
  targets  := fun _ => mkt
  specs    := [(auth, { signer := true }), (dex, Dex.account {}), (mkt, Market.account { writable := true })]
  errAlias := PErr.aliasedAccounts
  read     := do
    Query.check (← same (Market.q.dex mkt) (.account dex)) PErr.dexMismatch
    Query.check (← same (Market.q.rewardRecipient mkt) (.account auth)) PErr.unauthorized
    Query.check (!(← keyIsZero (Market.q.rewardRecipient mkt))) PErr.unauthorized
    Query.check (← same (Dex.q.quoteMint dex) (.account mint)) PErr.mintMismatch
    Query.check (← same (Dex.q.vaultPda dex) (.account vault)) PErr.vaultMismatch
    requireLamports dest
    requireLamports vault
    let asked ← arg 1
    let held ← Market.q.rewardAccrued mkt
    let amount := if asked == 0 then held else asked
    Query.check (amount > 0) PErr.invalidParams
    return ⟨amount, held, ← Dex.q.decimals dex, ← Dex.q.vaultBump dex⟩
  compute  := fun v _ => left v
  fields   := fun _ _ _ rest => Market.set [.rewardAccrued rest]
  event    := fun v _ _ => ⟨IxOp.claimReward.toUInt64, v.amount, 0, 0, 0⟩
  after    := splAfter claimPayment

def claimEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly claim LeanSVM.getClockSlot PErr.aliasedAccounts input

end Percolator.Core.Impl.ClaimReward
