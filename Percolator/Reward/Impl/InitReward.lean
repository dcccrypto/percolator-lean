import Percolator.Records
import LeanSVM.Svm.AccountsMacro
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.DslWritesExt
import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Reward.Impl.Layout

/-!
# Percolator.Reward.Impl.InitReward

Op 0 `InitReward`, as one declared handler. It checks the market, the two mints and the two empty token accounts, then
writes the whole config record. No other program is called.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input LeanSVM.CPI Percolator Percolator.Reward
open LeanSVM.Verify (Query Pubkey)
open LeanSVM.Verify.DslPdaExt (PdaCheck PdaSigner)
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPubkeyQuery LeanSVM.Verify.DslWritesExt

def EVT_INIT_REWARD : UInt64 := 40

accounts Setup := config, core, dex, market, authority, quoteMint, quoteVault, targetMint, targetEscrow, token

structure SetupRead where
  epochSlots : UInt64
  minBatch : UInt64
  rate : UInt64
  minRate : UInt64
  quoteDecimals : UInt8
  targetDecimals : UInt8
  quoteFreeze : UInt32
  allowFreeze : UInt8
  marketId : UInt64
  coreKey : Pubkey
  dexKey : Pubkey
  marketKey : Pubkey
  quoteMintKey : Pubkey
  quoteVaultKey : Pubkey
  targetMintKey : Pubkey
  targetEscrowKey : Pubkey
  tokenKey : Pubkey

open Setup LeanSVM.Verify.Query in
/-- An empty SPL Token account of `mint` that the reward authority alone controls, and not of wrapped SOL: anybody can
    change what a wrapped SOL account says it holds. It has lamports, so it stays: the record stores its address. -/
@[inline] def emptyVault (vault mint : Fin 10) : Query (Fin 10) 33 Unit := do
  requireLamports vault RErr.vaultMismatch
  check (← same (.field vault 0) (.account mint)) RErr.vaultMismatch
  check (← same (.field vault 32) (.account authority)) RErr.vaultMismatch
  check ((← word vault 64) == 0) RErr.vaultMismatch
  check ((← tag vault 72) == 0) RErr.vaultMismatch
  check ((← byte vault 108) == 1) RErr.vaultMismatch
  check ((← tag vault 129) == 0) RErr.vaultMismatch
  check ((← tag vault 109) == 0) RErr.vaultMismatch

open Setup LeanSVM.Verify.Query in
@[inline] def setupRead : Query (Fin 10) 33 SetupRead := do
  check (← same (.field market Percolator.Rec.Market.dexOff) (.account dex)) RErr.mktMismatch
  check (← same (.field dex Percolator.Rec.Dex.quoteMintOff) (.account quoteMint)) RErr.mintMismatch
  emptyVault quoteVault quoteMint
  emptyVault targetEscrow targetMint
  check ((← byte quoteMint 45) == 1) RErr.mintMismatch
  check ((← byte targetMint 45) == 1) RErr.mintMismatch
  check ((← tag targetMint 46) == 0) RErr.mintMismatch
  return { epochSlots := ← arg 1, minBatch := ← arg 9, rate := ← arg 17, minRate := ← arg 25
           quoteDecimals := ← byte quoteMint 44
           targetDecimals := ← byte targetMint 44
           quoteFreeze := ← tag quoteMint 46
           allowFreeze := ← byte dex Percolator.Rec.Dex.allowFreezeOff
           marketId := ← word market Percolator.Rec.Market.marketIdOff
           coreKey := ← readKey core
           dexKey := ← readKey dex
           marketKey := ← readKey market
           quoteMintKey := ← readKey quoteMint
           quoteVaultKey := ← readKey quoteVault
           targetMintKey := ← readKey targetMint
           targetEscrowKey := ← readKey targetEscrow
           tokenKey := ← readKey token }

/-- Wrapped SOL cannot be burned, so it cannot be the token to buy. -/
@[inline] def isWrappedSol (mint : Pubkey) : Bool :=
  mint == ⟨SPL_NATIVE_MINT_W0, SPL_NATIVE_MINT_W1, SPL_NATIVE_MINT_W2, SPL_NATIVE_MINT_W3⟩

/-- Only SPL Token: Token-2022 is refused here and nowhere else. -/
@[inline] def isAllowedTokenProgram (program : Pubkey) : Bool := program == LeanSVM.Verify.splTokenProgId

open LeanSVM.Verify.Query in
@[inline] def setupCheck (a : SetupRead) (_slot : UInt64) : Scalar Unit := do
  Scalar.require (isAllowedTokenProgram a.tokenKey) Err.incorrectProgramId
  Scalar.require (!isWrappedSol a.targetMintKey) RErr.mintMismatch
  Scalar.require (a.quoteFreeze == 0 || a.allowFreeze == 1) RErr.mintMismatch
  Scalar.require (MIN_EPOCH_SLOTS ≤ a.epochSlots && a.epochSlots ≤ MAX_EPOCH_SLOTS) PErr.invalidParams
  Scalar.require (1 ≤ a.minBatch && a.minBatch ≤ 4611686018427) PErr.invalidParams
  Scalar.require (1 ≤ a.minRate && a.minRate ≤ a.rate && a.rate ≤ MAX_RATE_E6) PErr.invalidParams

/-- The whole config record, all 368 bytes: what is not named here is written as zero. -/
@[inline] def setupWrites (bump : UInt8) (a : SetupRead) : Writes :=
  Writes.putU8sInWord RewOff.magic 0x52 0x45 0x57 0x4D bump 0 a.quoteDecimals a.targetDecimals <|
  .putPubkey RewOff.percProg a.coreKey <| .putPubkey RewOff.dex a.dexKey <|
  .putPubkey RewOff.market a.marketKey <| .putPubkey RewOff.quoteMint a.quoteMintKey <|
  .putPubkey RewOff.quoteVault a.quoteVaultKey <| .putPubkey RewOff.targetMint a.targetMintKey <|
  .putPubkey RewOff.targetEscrow a.targetEscrowKey <| .putPubkey RewOff.targetTokProg a.tokenKey <|
  /- open epoch: none -/
  .put 264 0 <| .put 272 0 <| .put 280 0 <| .put 288 0 <|
  .put RewOff.epochSlots a.epochSlots <| .put RewOff.minBatchQuote a.minBatch <|
  .put RewOff.reserveRateE6 a.rate <|
  /- epoch number and the running sums -/
  .put 320 0 <| .put 328 0 <| .put 336 0 <| .put 344 0 <|
  .put RewOff.marketId a.marketId <|
  .put RewOff.minRateE6 a.minRate .nil

open Setup in
/-- The reward authority: the canonical address for `["rewm", config]`. -/
def rewardAuthority : PdaCheck (Fin 10) where
  tag := TAG_REW_AUTH
  seed1 := .account config
  account := authority
  err := RErr.recipientBad

open Setup in
/-- Op 0 (`InitReward`): set up the reward of an unused config account, once. The config signs.
    Ix data: `[0, epochSlots:u64, minBatch:u64, rate:u64, minRate:u64]`. -/
@[inline] def initReward (signer : PdaSigner (Fin 10)) (_now : UInt64) : LeanSVM.Verify.Handler 1 (Fin 10) 33
    SetupRead Unit where
  targets := fun _ => config
  specs := [
    (config, { writable := true, signer := true, owner := .program, minSize := RewOff.size,
               exactSize := some RewOff.size, tag := some (RewOff.magic, 0), errTag := PErr.invalidMagic }),
    (dex, { owner := .account core, minSize := Percolator.Rec.Dex.size,
               exactSize := some Percolator.Rec.Dex.size,
            tag := some ((0 : UInt64), MAGIC_DEX), errTag := PErr.invalidMagic }),
    (market, { owner := .account core, minSize := Percolator.Rec.Market.size,
               exactSize := some Percolator.Rec.Market.size,
               tag := some ((0 : UInt64), MAGIC_MARKET), errTag := PErr.invalidMagic }),
    (quoteMint, { owner := .account token, minSize := 82, exactSize := some 82 }),
    (quoteVault, { owner := .account token, minSize := 165, exactSize := some 165 }),
    (targetMint, { owner := .account token, minSize := 82, exactSize := some 82 }),
    (targetEscrow, { owner := .account token, minSize := 165, exactSize := some 165 })]
  errAlias := PErr.aliasedAccounts
  read := setupRead
  compute := setupCheck
  fields := fun _ a _ _ => setupWrites signer.bump a
  event := fun _ slot _ => ⟨EVT_INIT_REWARD, slot, 0, 0, 0⟩

def handleInitReward (input : Ptr) : SolanaM Unit :=
  LeanSVM.Verify.CheckedDispatch.exactly Setup.count (fun input => do
    unroll_entry (LeanSVM.Verify.Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input))) (input := input)

end Percolator.Reward.Handlers
