import Percolator.Core.Impl.Withdraw

/-!
# Percolator.Core.Impl.Cash

Declarative `LeanSVM.Verify.Query.CpiUpdate2` + `SplTransferCall` specifications compiled
directly into `Percolator.Core.VaultOps` (real `handler = model`, built exclusively from
`Percolator.Layout`):
- `depositCollateralHandler` (Op 6 `IxOp.depositCollateral`, `VaultOps.handleDepositCollateral`)
- `depositInsuranceHandler` (Op 8 `IxOp.depositInsurance`, `VaultOps.handleDepositInsurance`)
- `depositBufferHandler` (Op 24 `IxOp.depositBuffer`, `VaultOps.handleDepositBuffer`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler
open Percolator

/-- Account slot positions for 7-account vault transfer instructions (`VaultTransferAccs`). -/
inductive VaultSlot where
  | dex | state | auth | tok | mint | vault | tokProg

/-- Shared custody guard matching `Kernels.checkDexVaultAndMint`: canonical SPL Token or
    Token-2022 program, `dex.quoteMint = mint`, `dex.vaultPda = vault`, and `mint`/`vault`
    owned by `tokProg`. -/
@[inline] def checkDexVaultAndMintQuery {l : Nat} : Query VaultSlot l Unit := do
  let tokKey ← readKey .tokProg
  Query.check (DslArith.pubkeyEq4 tokKey splTokenProgId ||
    DslArith.pubkeyEq4 tokKey splToken2022ProgId) PErr.invalidTokenProg
  let mintOk ← Query.same (.field .dex Dex.quoteMintOff) (.account .mint)
  Query.check mintOk PErr.mintMismatch
  let vaultOk ← Query.same (.field .dex Dex.vaultPdaOff) (.account .vault)
  Query.check vaultOk PErr.vaultMismatch
  let mintOwnOk ← Query.same (.owner .mint) (.account .tokProg)
  Query.check mintOwnOk PErr.invalidTokenProg
  let vaultOwnOk ← Query.same (.owner .vault) (.account .tokProg)
  Query.check vaultOwnOk PErr.invalidTokenProg

/-- Check program ownership, exact account size, and 4-byte magic tag at offset 0. -/
@[inline] def checkOwnedMagicQuery {l : Nat} (i : VaultSlot) (sz : UInt64) (magic : UInt32) :
    Query VaultSlot l Unit := do
  Query.check (← Query.same (.owner i) .program) Err.illegalOwner
  Query.check ((← Query.size i) == sz) Err.invalidAccountData
  Query.check ((← Query.tag i 0) == magic) PErr.invalidMagic

/-- Decoded inputs shared by Ops 6, 8, and 24 (`DepositCollateral`, `DepositInsurance`,
    `DepositBuffer`). -/
structure DepositRead where
  amount    : UInt64
  stBucket  : UInt64
  dexBucket : UInt64
  vaultBal  : UInt64
  decimals  : UInt8

/-- Shared declarative SPL `TransferChecked` CPI call for user-signed vault deposits
    (`srcTok` → `vaultPda`, signed by `auth`). -/
@[inline] def depositSplCall : SplTransferCall VaultSlot DepositRead (UInt64 × UInt64 × UInt64) where
  tokProg  := .tokProg
  src      := .tok
  mint     := .mint
  dst      := .vault
  auth     := .signer .auth
  amount   := fun r _ => r.amount
  decimals := fun r => r.decimals

/-- Shared parameterized `Query.CpiUpdate2` for all 3 vault-deposit handlers (Ops 6, 8, 24). -/
@[inline] def depositHandler (stateSize : UInt64) (stateMagic : UInt32) (stateDexOff : UInt64)
    (stateBucketOff dexBucketOff : UInt64) (isMarket : Bool) :
    Query.CpiUpdate2 VaultSlot 9 DepositRead (UInt64 × UInt64 × UInt64) where
  first    := .state
  second   := .dex
  read     := do
    Query.check (← Query.signer .auth) Err.missingRequiredSignature
    Query.check (← Query.writable .dex) Err.invalidAccountData
    Query.check (← Query.writable .state) Err.invalidAccountData
    if isMarket then
      Query.check (← Query.writable .tok) Err.invalidAccountData
      Query.check (← Query.writable .vault) Err.invalidAccountData
    else Pure.pure ()
    checkOwnedMagicQuery .dex Dex.size MAGIC_DEX
    checkOwnedMagicQuery .state stateSize stateMagic
    Query.check (!(← Query.same (.account .dex) (.account .state))) PErr.aliasedAccounts
    Query.check (← Query.same (.field .state stateDexOff) (.account .dex)) PErr.dexMismatch
    checkDexVaultAndMintQuery
    Query.check (!(← Query.same (.account .tok) (.account .vault))) PErr.aliasedAccounts
    if isMarket then
      let st ← Query.byte .state Market.statusOff
      Query.check (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
    else Pure.pure ()
    let amount ← Query.arg 1
    let stBucket ← Query.word .state stateBucketOff
    let dexBucket ← Query.word .dex dexBucketOff
    let vaultBal ← Query.word .dex Dex.vaultBalanceOff
    let decimals ← Query.byte .dex Dex.decimalsOff
    return ⟨amount, stBucket, dexBucket, vaultBal, decimals⟩
  compute  := fun r _ => do
    Scalar.require (r.amount > 0) PErr.invalidParams
    let newSt ← Scalar.add r.stBucket r.amount
    let newDex ← Scalar.add r.dexBucket r.amount
    let newVBal ← Scalar.add r.vaultBal r.amount
    return (newSt, newDex, newVBal)
  fields₁  := fun _ _ res =>
    LeanSVM.Writes.nil.put stateBucketOff res.1
  fields₂  := fun _ _ res =>
    LeanSVM.Writes.nil
      |>.put Dex.vaultBalanceOff res.2.2
      |>.put dexBucketOff res.2.1
  after    := splAfter depositSplCall

/-- Op 6 (`IxOp.depositCollateral`): depositor-signed collateral top-up crediting
    `PortfolioHeader.capital`, `Dex.totalCapital`, and `Dex.vaultBalance`, followed by
    user-signed SPL `TransferChecked` from `srcTok` (slot 3) to `vaultPda` (slot 5). -/
@[inline] def depositCollateralHandler :
    Query.CpiUpdate2 VaultSlot 9 DepositRead (UInt64 × UInt64 × UInt64) :=
  depositHandler PflOff.size MAGIC_PORTFOLIO PortfolioHeader.dexOff
    PortfolioHeader.capitalOff Dex.totalCapitalOff false

/-- Op 8 (`IxOp.depositInsurance`): permissionless insurance top-up on an active or wind-down
    market crediting `Market.insurance`, `Dex.totalInsurance`, and `Dex.vaultBalance`, followed
    by user-signed SPL `TransferChecked` from `srcTok` (slot 3) to `vaultPda` (slot 5). -/
@[inline] def depositInsuranceHandler :
    Query.CpiUpdate2 VaultSlot 9 DepositRead (UInt64 × UInt64 × UInt64) :=
  depositHandler Market.size MAGIC_MARKET Market.dexOff
    Market.insuranceOff Dex.totalInsuranceOff true

/-- Op 24 (`IxOp.depositBuffer`): permissionless buffer top-up on an active or wind-down
    market crediting `Market.buffer`, `Dex.totalBuffer`, and `Dex.vaultBalance`, followed
    by user-signed SPL `TransferChecked` from `srcTok` (slot 3) to `vaultPda` (slot 5). -/
@[inline] def depositBufferHandler :
    Query.CpiUpdate2 VaultSlot 9 DepositRead (UInt64 × UInt64 × UInt64) :=
  depositHandler Market.size MAGIC_MARKET Market.dexOff
    Market.bufferOff Dex.totalBufferOff true

/-- Canonical 7-account list for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralMetas (dex pfl owner srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 6 (`IxOp.depositCollateral`). -/
def depositCollateralIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.depositCollateral amount

/-- Canonical 7-account list for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceMetas (dex mkt depositor srcTok mint vault : Pubkey)
    (tokProg : Pubkey := splTokenProgId) : List TxAccMeta :=
  [ ⟨dex, true⟩, ⟨mkt, true⟩, ⟨depositor, false⟩, ⟨srcTok, true⟩
  , ⟨mint, false⟩, ⟨vault, true⟩, ⟨tokProg, false⟩ ]

/-- Canonical 9-byte instruction data for Op 8 (`IxOp.depositInsurance`). -/
def depositInsuranceIx (amount : UInt64) : ByteArray :=
  amountIx IxOp.depositInsurance amount

end Percolator.Core.Impl
