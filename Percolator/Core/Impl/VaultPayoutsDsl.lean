import Percolator.Core.Impl.Cash

/-!
# Percolator.Core.Impl.VaultPayoutsDsl

Declarative `LeanSVM.Verify.Query.CpiUpdate2` + `SplTransferCall` specifications compiled
directly into `Percolator.Core.VaultOps` (real `handler = model`, built exclusively from
`Percolator.Layout`) for the 3 authority-gated PDA SPL vault payout ops:
- `withdrawInsuranceHandler` (Op 9 `IxOp.withdrawInsurance`, `VaultOps.handleWithdrawInsurance`)
- `withdrawBufferHandler` (Op 25 `IxOp.withdrawBuffer`, `VaultOps.handleWithdrawBuffer`)
- `claimRewardHandler` (Op 21 `IxOp.claimReward`, `VaultOps.handleClaimReward`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator

/-- Decoded inputs shared by Ops 9, 25, and 21 (`WithdrawInsurance`, `WithdrawBuffer`,
    `ClaimReward`), with `amt` resolved (`reqAmt = 0 ⇒ avail` when `allowZeroAll = true`). -/
structure PayoutRead where
  amt       : UInt64
  avail     : UInt64
  dexBucket : UInt64
  vaultBal  : UInt64
  decimals  : UInt8
  bump      : UInt8

/-- Shared declarative PDA-signed SPL `TransferChecked` CPI call for authority-gated vault
    payouts (`vaultPda` → `destTok`, signed by the `Dex` vault PDA). -/
@[inline] def payoutSplCall :
    SplTransferCall VaultSlot PayoutRead (UInt64 × UInt64 × UInt64) where
  tokProg  := .tokProg
  src      := .vault
  mint     := .mint
  dst      := .tok
  auth     := .pda .vault TAG_DEX_VAULT .dex PayoutRead.bump
  amount   := fun r _ => r.amt
  decimals := PayoutRead.decimals

/-- Shared parameterized `Query.CpiUpdate2` for all 3 authority-gated PDA vault payouts
    (Ops 9, 25, 21). `allowZeroAll = true` enables Op 21's `reqAmt == 0 ⇒ claim full avail`
    semantics with `PErr.invalidParams` bounds check. -/
@[inline] def payoutHandler (authOff stateBucketOff dexBucketOff : UInt64)
    (allowZeroAll : Bool) :
    Query.CpiUpdate2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) where
  first    := .state
  second   := .dex
  read     := do
    Query.check (← Query.signer .auth) Err.missingRequiredSignature
    Query.check (← Query.writable .dex) Err.invalidAccountData
    Query.check (← Query.writable .state) Err.invalidAccountData
    Query.check (← Query.writable .tok) Err.invalidAccountData
    Query.check (← Query.writable .vault) Err.invalidAccountData
    checkOwnedMagicQuery .dex Dex.size MAGIC_DEX
    checkOwnedMagicQuery .state Market.size MAGIC_MARKET
    Query.check (← Query.same (.field .state Market.dexOff) (.account .dex)) PErr.dexMismatch
    let authKey ← readKey .auth
    Query.check (!DslArith.pubkeyEq4 authKey Pubkey.zero) PErr.unauthorized
    Query.check (← Query.same (.field .state authOff) (.account .auth)) PErr.unauthorized
    checkDexVaultAndMintQuery
    Query.check (!(← Query.same (.account .tok) (.account .vault))) PErr.aliasedAccounts
    let reqAmt ← Query.arg 1
    let avail ← Query.word .state stateBucketOff
    let amt := if allowZeroAll && reqAmt == 0 then avail else reqAmt
    Query.check (amt > 0) PErr.invalidParams
    Query.check (amt <= avail) (if allowZeroAll then PErr.invalidParams else PErr.insufficientFunds)
    let dexBucket ← Query.word .dex dexBucketOff
    let vaultBal ← Query.word .dex Dex.vaultBalanceOff
    let decimals ← Query.byte .dex Dex.decimalsOff
    let bump ← Query.byte .dex Dex.vaultBumpOff
    return ⟨amt, avail, dexBucket, vaultBal, decimals, bump⟩
  compute  := fun r _ => do
    let newSt ← Scalar.sub r.avail r.amt
    let newDex ← Scalar.sub r.dexBucket r.amt
    let newVBal ← Scalar.sub r.vaultBal r.amt
    return (newSt, newDex, newVBal)
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil.put stateBucketOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.vaultBalanceOff res.2.2
      |>.put dexBucketOff res.2.1
  after    := splAfter payoutSplCall

/-- Op 9 (`IxOp.withdrawInsurance`): `Market.insuranceAuth`-signed PDA SPL payout debiting
    `Market.insurance`, `Dex.totalInsurance`, and `Dex.vaultBalance`. -/
@[inline] def withdrawInsuranceHandler :
    Query.CpiUpdate2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) :=
  payoutHandler Market.insuranceAuthOff Market.insuranceOff Dex.totalInsuranceOff false

/-- Op 25 (`IxOp.withdrawBuffer`): `Market.bufferAuth`-signed PDA SPL payout debiting
    `Market.buffer`, `Dex.totalBuffer`, and `Dex.vaultBalance`. -/
@[inline] def withdrawBufferHandler :
    Query.CpiUpdate2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) :=
  payoutHandler Market.bufferAuthOff Market.bufferOff Dex.totalBufferOff false

/-- Op 21 (`IxOp.claimReward`): `Market.rewardRecipient`-signed PDA SPL payout debiting
    `Market.rewardAccrued`, `Dex.totalRewards`, and `Dex.vaultBalance` (`reqAmt = 0` claims all). -/
@[inline] def claimRewardHandler :
    Query.CpiUpdate2 VaultSlot 9 PayoutRead (UInt64 × UInt64 × UInt64) :=
  payoutHandler Market.rewardRecipientOff Market.rewardAccruedOff Dex.totalRewardsOff true

end Percolator.Core.Impl
