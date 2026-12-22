import Percolator.Core.Kernels
import Percolator.Core.Impl.Core
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Core.Impl.AdminOpsDsl
import Percolator.Core.Impl.InitOpsDsl
import Percolator.TypedAccounts
import LeanSVM.Verify.TypedArrayExt
import LeanSVM.Verify.TypedTrail
import LeanSVM.Verify.QueryByte

namespace Percolator.Core.SimpleOps

open LeanSVM LeanSVM.Math
open LeanSVM.CPI (systemTransfer systemAllocateSigned systemAssignSigned tokenInitializeAccount3)
open LeanSVM.Verify (checkOwned checkOwnedMagic checkUninitErr isNonDupAcc zeroWordsRun)
open LeanSVM.Verify.DslEvent (slot2 slot3 slot4)
open Percolator.TypedAccounts

/-- Initialize the DEX and create its SPL Token vault (op 0). -/
def handleInitDex (input : Ptr) : SolanaM Unit := do
  let (dex, admin, mint, vaultPda, tokProg, sysProg, ix, progId) ← Lifecycle.InitDexAccs.unpack input
  unroll_branch
    [Impl.initDexCheckHandler, Impl.freshAccountSpec, Impl.signerSpec, Impl.writableSpec,
     Impl.isCanonicalTokenProg, Impl.readKey, Impl.slot6]
    (Impl.initDexCheckHandler.run (pure 0) ⟨Impl.slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩)
  let vaultBump    ← loadU8  ix.ptr 1
  let decimals     ← loadU8  ix.ptr 2
  let allowFreeze  ← loadU8  ix.ptr 3
  let rentLamports ← loadU64 ix.ptr 4
  -- Validate SPL / Token-2022 `quoteMint`: owned by `tokProg`, 82B base Mint or
  -- KYC-safe extended Token-2022 Mint (`allowFreeze == 1`), matching `decimals` (byte 44),
  -- unconditionally rejecting `PermanentDelegate` (`ty = 12`) and all accounting/ABI-breaking extensions.
  LeanSVM.Token2022.requireCollateralMint mint tokProg decimals (allowFreeze == 1)
    Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
  let curLam ← AccountView.lamports vaultPda
  if curLam < rentLamports then
    systemTransfer sysProg admin vaultPda (rentLamports - curLam)
  systemAllocateSigned sysProg vaultPda 165 TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  systemAssignSigned   sysProg vaultPda (AccountView.keyPtr tokProg) TAG_DEX_VAULT (AccountView.keyPtr dex) vaultBump
  tokenInitializeAccount3 tokProg vaultPda mint (AccountView.keyPtr vaultPda)
  unroll_branch
    [Impl.initDexWriteHandler, Impl.readKey, Impl.slot6]
    (Impl.initDexWriteHandler.run (pure 0) ⟨Impl.slot6 dex admin mint vaultPda tokProg sysProg, ix, progId⟩)

/-- Create an isolated market and set its immutable risk parameters (op 2). -/
def handleCreateMarket (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, mint, oracleAuth, ix, progId) ← Lifecycle.CreateMarketAccs.unpack input
  unroll_branch
    [Impl.createMarketValidateHandler, Impl.createMarketValidateCompute, Impl.adminDexSpec,
     Impl.freshAccountSpec, Impl.optArgU64, Impl.optArgPubkeyOr,
     Impl.checkedAddScalar, LeanSVM.Verify.DslArith.mulDivCeil]
    (Impl.createMarketValidateHandler.run (pure 0) ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩)
  unroll_branch
    [Impl.createMarketInitHandler, Impl.readKey, Impl.optArgU64]
    (Impl.createMarketInitHandler.run Kernels.getClockSlot ⟨slot4 dex mkt mint oracleAuth, ix, progId⟩)
  let mData := AccountView.dataPtr mkt
  if ix.len >= 113 then Market.copy_rewardRecipient mData (ix.ptr + 81)
  if ix.len >= 155 then Market.copy_insuranceAuth mData (ix.ptr + 123)
  if ix.len >= 187 then Market.copy_bufferAuth mData (ix.ptr + 155)

/-- Apply a price and funding update from the market oracle (op 4). -/
def handleUpdateOracle (input : Ptr) : SolanaM Unit := do
  let (mkt, oracleAuth, ix, pid) ← LeanSVM.Verify.unpack2 input PErr.aliasedAccounts
  unroll_branch
    [Impl.updateOracleHandler, Impl.oracleCompute, Impl.marketSpec, Impl.signerSpec,
     LeanSVM.Verify.DslArith.checkedMul, LeanSVM.Verify.DslArith.mulDivCeil]
    (Impl.updateOracleHandler.run Kernels.getClockSlot ⟨slot2 mkt oracleAuth, ix, pid⟩)

/-- Initialize a portfolio with all leg slots empty (op 5). -/
def handleInitPortfolio (input : Ptr) : SolanaM Unit := do
  let (dex, pfl, owner, ix, pid) ← LeanSVM.Verify.unpack3 input PErr.aliasedAccounts
  unroll_handler [Impl.initPortfolioHandler, Impl.simpleDexSpec, Impl.freshPflSpec, Impl.signerSpec,
      Impl.readKey, Impl.zeroWrites, LeanSVM.Verify.DslPubkeyQuery.putPubkey,
      Percolator.Dex.size, Percolator.PflOff.size]
    (Impl.initPortfolioHandler.run (Pure.pure 0) ⟨slot3 dex pfl owner, ix, pid⟩)

/-- Start a permissionless wind-down when the market oracle is stale (op 14). -/
def handleStartWindDown (input : Ptr) : SolanaM Unit :=
  dsl_entry Impl.startWindDownHandler Kernels.getClockSlot PErr.aliasedAccounts input

/-- Resolve a wind-down market once all open interest and active legs are cleared (op 16). -/
def handleResolveMarket (input : Ptr) : SolanaM Unit := do
  let (dex, mkt, ix, pid) ← LeanSVM.Verify.unpack2 input PErr.aliasedAccounts
  unroll_multi [Impl.resolveMarketHandler, Impl.simpleDexSpec, Impl.marketSpec, Impl.readFieldKey,
      Percolator.Dex.size, Percolator.Market.size, LeanSVM.Verify.DslArith.pubkeyEq4]
    (Impl.resolveMarketHandler.run (Pure.pure 0) ⟨slot2 dex mkt, ix, pid⟩)

svm_accounts CloseAccountAccs (dupErr := PErr.aliasedAccounts) where
  | acc       : readOnly
  | authority : readOnly
  | dest      : readOnly, dup_of 1

/-- Tombstone an empty portfolio or drained resolved market and reclaim its rent (op 19). -/
def handleCloseAccount (input : Ptr) : SolanaM Unit := do
  let (acc, authority, dest, ix, pid) ← CloseAccountAccs.unpack input
  unroll_handler [Impl.closeAccountHandler, Impl.signerSpec, Impl.checkLegsFlatQuery,
      Impl.condQuery, Impl.zeroWrites, Percolator.MAX_LEGS, Percolator.Market.size,
      LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.run,
      LeanSVM.Verify.DslCloseSilent.VerifiedCloseHandlerSilent.tailSilent,
      LeanSVM.Verify.DslBranch.condWrites]
    (Impl.closeAccountHandler.run (Pure.pure 0) ⟨slot3 acc authority dest, ix, pid⟩)

/-- Bind or clear the portfolio matcher context (op 22). -/
def handleSetPortfolioMatcher (input : Ptr) : SolanaM Unit := do
  if (← Input.numAccounts input) >= 3 then
    let (pfl, owner, matcherCtx, ix, pid) ← LeanSVM.Verify.unpack3 input PErr.aliasedAccounts
    unroll_handler [Impl.bindMatcherHandler, Impl.portfolioSpec, Impl.signerSpec, Impl.readKey]
      (Impl.bindMatcherHandler.run (pure 0) ⟨slot3 pfl owner matcherCtx, ix, pid⟩)
  else
    let (pfl, owner, ix, pid) ← LeanSVM.Verify.unpack2 input PErr.aliasedAccounts
    unroll_handler [Impl.clearMatcherHandler, Impl.portfolioSpec, Impl.signerSpec]
      (Impl.clearMatcherHandler.run (pure 0) ⟨slot2 pfl owner, ix, pid⟩)

end Percolator.Core.SimpleOps
