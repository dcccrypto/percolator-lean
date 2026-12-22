import Percolator.Core.Impl.Core
import Percolator.Core.Audit.Withdraw
import Percolator.Core.Audit.Cash
import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.WindDown
import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Audit.LiquidateDsl
import Percolator.Core.Audit.Ledger
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.Core

User-facing promises for DSL Ops 14 (`startWindDownHandler`) and 22 (`bindMatcherHandler` /
`clearMatcherHandler`) stated directly over their declared `VerifiedHandlerEv` models (`RefinesEv`)
plus permissionless liveness, owner-only signer auth, rejection guarantees, `*NV` witnesses, and
the master `AllPromises` bundle.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the chain slot `c.slot`.
- **`Keeper`:** Permissionless keepers submit `StartWindDown` once a market's oracle
  exceeds `maxStaleness` slots without an update.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Op 14 (`startWindDownHandler`) & Op 22 (`bindMatcherHandler` / `clearMatcherHandler`) -/

def StartWindDownPermissionless : Prop :=
  RefinesEv IxOp.startWindDown startWindDownHandler Chain.slot ∧
  ∀ c pid mktKey ix a, let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.startWindDown →
    c.accts mktKey = some a → a.owner = pid → a.lamports ≠ 0 → a.data.size = Market.size.toNat →
    (Market.readBytes a.data).magic = MAGIC_MARKET → (Market.readBytes a.data).status = STATUS_ACTIVE →
    ¬ mktOracleFresh (Market.readBytes a.data) c.slot →
    coreOk c pid ms [] ix = true ∧
    (∃ a', (runCore c pid ms [] ix).accts mktKey = some a' ∧
      Market.readBytes a'.data = { Market.readBytes a.data with status := STATUS_WINDDOWN }) ∧
    (∀ k, k ≠ mktKey → (runCore c pid ms [] ix).accts k = c.accts k)

def StartWindDownRejectsFresh : Prop :=
  ∀ c pid mkt rest sg ix, let ms := mkt :: rest
    let m := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.startWindDown →
    (m.status ≠ STATUS_ACTIVE ∨ mktOracleFresh m c.slot) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def SetMatcherOwnerOnly : Prop :=
  RefinesEv IxOp.setPortfolioMatcher bindMatcherHandler (lenOk := fun m => 3 ≤ m) ∧
  RefinesEv IxOp.setPortfolioMatcher clearMatcherHandler (lenOk := fun m => m = 2) ∧
  (∀ c pid pflKey ownerKey matcherKey ix a, let ms := bindMatcherMetas pflKey ownerKey matcherKey
    LocalTxSetup c ms [ownerKey] ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
    c.accts pflKey = some a → a.owner = pid → a.lamports ≠ 0 → a.data.size = PflOff.size.toNat →
    (PortfolioHeader.readBytes a.data).magic = MAGIC_PORTFOLIO →
    (PortfolioHeader.readBytes a.data).owner = ownerKey →
    coreOk c pid ms [ownerKey] ix = true ∧
    (∃ a', (runCore c pid ms [ownerKey] ix).accts pflKey = some a' ∧
      PortfolioHeader.readBytes a'.data = { PortfolioHeader.readBytes a.data with matcherCtx := matcherKey } ∧
      portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes a.data) ∧
    (∀ k, k ≠ pflKey → (runCore c pid ms [ownerKey] ix).accts k = c.accts k)) ∧
  (∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher → coreOk c pid ms sg ix = true →
    ∃ pfl owner a', ms[0]? = some pfl ∧ ms[1]? = some owner ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data).owner = owner.key ∧ owner.key ∈ sg ∧
      (runCore c pid ms sg ix).accts pfl.key = some a' ∧
      PortfolioHeader.readBytes a'.data =
        { PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data with
          matcherCtx := (ms[2]?.map TxAccMeta.key).getD Pubkey.zero } ∧
      portfolioLayout.slotListBytes a'.data = portfolioLayout.slotListBytes (c.acctOrEmpty pfl.key).data ∧
      (∀ k, k ≠ pfl.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k))

def SetMatcherRejectsUnsigned : Prop :=
  ∀ c pid pfl owner rest sg ix, let ms := pfl :: owner :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.setPortfolioMatcher →
    owner.key ∉ sg → coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Existential Non-Vacuity Witnesses (Ops 14 & 22) -/

def StartWindDownPermissionlessNV : Prop :=
  ∃ c pid mktKey ix a a', let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown ∧
    c.accts mktKey = some a ∧ (Market.readBytes a.data).status = STATUS_ACTIVE ∧
    coreOk c pid ms [] ix = true ∧ (runCore c pid ms [] ix).accts mktKey = some a' ∧
    (Market.readBytes a'.data).status = STATUS_WINDDOWN

def StartWindDownRejectsFreshNV : Prop :=
  ∃ c pid mktKey ix a, let ms := windDownMetas mktKey
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.startWindDown ∧
    c.accts mktKey = some a ∧ (Market.readBytes a.data).status = STATUS_ACTIVE ∧
    mktOracleFresh (Market.readBytes a.data) c.slot ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts

def SetMatcherOwnerOnlyNV : Prop :=
  ∃ c pid pflKey ownerKey matcherKey ix a a', let ms := bindMatcherMetas pflKey ownerKey matcherKey
    LocalTxSetup c ms [ownerKey] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher ∧
    c.accts pflKey = some a ∧ (PortfolioHeader.readBytes a.data).matcherCtx ≠ matcherKey ∧
    coreOk c pid ms [ownerKey] ix = true ∧ (runCore c pid ms [ownerKey] ix).accts pflKey = some a' ∧
    (PortfolioHeader.readBytes a'.data).matcherCtx = matcherKey

def SetMatcherRejectsUnsignedNV : Prop :=
  ∃ c pid pflKey ownerKey matcherKey ix a, let ms := bindMatcherMetas pflKey ownerKey matcherKey
    LocalTxSetup c ms [] ix pid ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.setPortfolioMatcher ∧
    c.accts pflKey = some a ∧ (PortfolioHeader.readBytes a.data).owner = ownerKey ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts

/-! ### Master Audit Bundle -/

@[irreducible] def AllPromises : Prop :=
  StartWindDownPermissionless ∧ StartWindDownRejectsFresh ∧ SetMatcherOwnerOnly ∧ SetMatcherRejectsUnsigned ∧
  WithdrawCollateralBooksAndOwner ∧ WithdrawCollateralIMAtCurrentMarks ∧ WithdrawCollateralRejectsUnsigned ∧
  DepositCollateralBooksAndOwner ∧ DepositCollateralRejectsUnsigned ∧
  DepositInsuranceBooksAndSolvency ∧ DepositInsuranceRejectsUnsigned ∧
  WithdrawInsuranceBooksAndAuth ∧ WithdrawInsuranceRejectsUnauthorized ∧
  DepositBufferBooksAndSolvency ∧ DepositBufferRejectsUnsigned ∧
  WithdrawBufferBooksAndAuth ∧ WithdrawBufferRejectsUnauthorized ∧
  ClaimRewardBooksAndAuth ∧ ClaimRewardRejectsUnauthorized ∧
  InitDexGenesisAndVault ∧ InitDexRejectsAlreadyInitOrUnsigned ∧
  InitPortfolioFreshAndZeroLegs ∧ InitPortfolioRejectsUnsigned ∧
  UpdateOracleAuthAndBudget ∧ UpdateOracleRejectsUnauthorizedOrSameSlot ∧
  CreateMarketInitAndDexId ∧ CreateMarketRejectsBadParams ∧
  CloseAccountAuthAndRentReturn ∧ CloseAccountRejectsUnauthorizedOrNonEmpty ∧
  ResolveMarketTransitions ∧ ResolveMarketRejectsInvalid ∧
  ClearDeadLegSettlesAndClears ∧ ClearDeadLegRejectsResolved ∧
  ClaimResolvedPayoutAndSolvency ∧ ClaimResolvedRejectsNonResolved ∧
  RefreshLegSafetyAndFrame ∧ RefreshLegRejectsResolved ∧
  TradeAuthSolvencyAndFrame ∧ TradeRejectsUnsignedOrAliased ∧
  TradeWithMatcherAuthSolvencyAndFrame ∧ TradeWithMatcherRejectsUnsignedOrBadMatcher ∧
  LiquidateMode0BankruptcySafety ∧ LiquidateMode1TakeoverAndPartial ∧
  LiquidateRejectsInvalid ∧ LiquidateRejectsHealthyOrStale ∧
  CoreBucketVaultLedger ∧ PflMarginHeaderLedger ∧
  StartWindDownPermissionlessNV ∧ StartWindDownRejectsFreshNV ∧ SetMatcherOwnerOnlyNV ∧ SetMatcherRejectsUnsignedNV ∧
  WithdrawCollateralBooksAndOwnerNV ∧ WithdrawCollateralIMAtCurrentMarksNV ∧ WithdrawCollateralRejectsUnsignedNV ∧
  DepositCollateralBooksAndOwnerNV ∧ DepositCollateralRejectsUnsignedNV ∧
  DepositInsuranceBooksAndSolvencyNV ∧ DepositInsuranceRejectsUnsignedNV ∧
  WithdrawInsuranceBooksAndAuthNV ∧ WithdrawInsuranceRejectsUnauthorizedNV ∧
  DepositBufferBooksAndSolvencyNV ∧ DepositBufferRejectsUnsignedNV ∧
  WithdrawBufferBooksAndAuthNV ∧ WithdrawBufferRejectsUnauthorizedNV ∧
  ClaimRewardBooksAndAuthNV ∧ ClaimRewardRejectsUnauthorizedNV ∧
  InitDexGenesisAndVaultNV ∧ InitDexRejectsAlreadyInitOrUnsignedNV ∧
  InitPortfolioFreshAndZeroLegsNV ∧ InitPortfolioRejectsUnsignedNV ∧
  UpdateOracleAuthAndBudgetNV ∧ UpdateOracleRejectsUnauthorizedOrSameSlotNV ∧
  CreateMarketInitAndDexIdNV ∧ CreateMarketRejectsBadParamsNV ∧
  CloseAccountAuthAndRentReturnNV ∧ CloseAccountRejectsUnauthorizedOrNonEmptyNV ∧
  ResolveMarketTransitionsNV ∧ ResolveMarketRejectsInvalidNV ∧
  ClearDeadLegSettlesAndClearsNV ∧ ClearDeadLegRejectsResolvedNV ∧
  ClaimResolvedPayoutAndSolvencyNV ∧ ClaimResolvedRejectsNonResolvedNV ∧
  RefreshLegSafetyAndFrameNV ∧ RefreshLegRejectsResolvedNV ∧
  TradeAuthSolvencyAndFrameNV ∧ TradeRejectsUnsignedOrAliasedNV ∧
  TradeWithMatcherAuthSolvencyAndFrameNV ∧ TradeWithMatcherRejectsUnsignedOrBadMatcherNV ∧
  LiquidateMode0BankruptcySafetyNV ∧ LiquidateMode1TakeoverAndPartialNV ∧
  LiquidateRejectsInvalidNV ∧ LiquidateRejectsHealthyOrStaleNV ∧
  CoreBucketVaultLedgerNV ∧ PflMarginHeaderLedgerNV

end Percolator.Core.Audit
