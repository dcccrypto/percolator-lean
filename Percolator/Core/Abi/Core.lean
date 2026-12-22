import Percolator.Core.Impl.Core
import Percolator.Core.Impl.Withdraw
import Percolator.Core.Impl.Cash
import Percolator.Core.Dispatch
import Percolator.Core.Abi.Fixtures

/-!
# Percolator.Core.Abi.Core

Executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.Core.entrypoint` (and `serializeTx` / `commitTx`) on serialized
Solana transactions:
- Op 14 (`IxOp.startWindDown`): stale active → `0` + `STATUS_WINDDOWN`,
  fresh active → `PErr.oracleNotStale`, already wind-down → `PErr.invalidStatus`.
- Op 22 (`IxOp.setPortfolioMatcher`): owner-signed bind → `0` + updated `matcherCtx`,
  owner-signed clear → `0` + `Pubkey.zero`, unsigned → `Err.missingRequiredSignature`,
  wrong owner → `PErr.ownerMismatch`.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (op : UInt8) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ⟨#[op]⟩ abiPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 14 (`IxOp.startWindDown`) Real Entrypoint `#guard`s -/

private def mktActive : ChainAcct := mkMarketAcct STATUS_ACTIVE 100 10
private def mktWindDown : ChainAcct := mkMarketAcct STATUS_WINDDOWN 100 10

#guard
  let c := WitnessAuto.mkChain 111 [mktActive]
  let (rc, c') := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  match c'.accts abiMktKey with
  | some a => rc == 0 && (Market.readBytes a.data).status == STATUS_WINDDOWN
  | none => false

#guard
  let c := WitnessAuto.mkChain 110 [mktActive]
  let (rc, _) := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  rc == PErr.oracleNotStale

#guard
  let c := WitnessAuto.mkChain 200 [mktWindDown]
  let (rc, _) := runEntry c (windDownMetas abiMktKey) [] IxOp.startWindDown
  rc == PErr.invalidStatus

/-! ### Op 22 (`IxOp.setPortfolioMatcher`) Real Entrypoint `#guard`s -/

private def pflBase : ChainAcct := mkPortfolioAcct abiOwnerKey Pubkey.zero
private def pflBound : ChainAcct := mkPortfolioAcct abiOwnerKey abiMatcherKey

#guard
  let c := WitnessAuto.mkChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOwnerKey abiMatcherKey
  let (rc, c') := runEntry c ms [abiOwnerKey] IxOp.setPortfolioMatcher
  match c'.accts abiPflKey with
  | some a => rc == 0 && (PortfolioHeader.readBytes a.data).matcherCtx == abiMatcherKey
  | none => false

#guard
  let c := WitnessAuto.mkChain 1 [pflBound]
  let ms : List TxAccMeta := [⟨abiPflKey, true⟩, ⟨abiOwnerKey, false⟩]
  let (rc, c') := runEntry c ms [abiOwnerKey] IxOp.setPortfolioMatcher
  match c'.accts abiPflKey with
  | some a => rc == 0 && (PortfolioHeader.readBytes a.data).matcherCtx == Pubkey.zero
  | none => false

#guard
  let c := WitnessAuto.mkChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOwnerKey abiMatcherKey
  let (rc, _) := runEntry c ms [] IxOp.setPortfolioMatcher
  rc == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 1 [pflBase]
  let ms := bindMatcherMetas abiPflKey abiOtherKey abiMatcherKey
  let (rc, _) := runEntry c ms [abiOtherKey] IxOp.setPortfolioMatcher
  rc == PErr.ownerMismatch

/-! ### Op 7 (`IxOp.withdrawCollateral`) Real Entrypoint `#guard`s -/

private def runWithdraw (c : Chain) (sg : List Pubkey) (amt : UInt64)
    (trail : List Pubkey := []) : UInt64 × Chain :=
  let ms := withdrawMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
    splTokenProgId trail
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg (withdrawIx amt) abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Unsigned Op 7 rejected with `Err.missingRequiredSignature`
#guard (runWithdraw (WitnessAuto.mkChain 1 flatWithdrawAccts) [] 40_000).1 == Err.missingRequiredSignature

-- Over-capital Op 7 rejected with `PErr.insufficientFunds`
#guard (runWithdraw (WitnessAuto.mkChain 1 flatWithdrawAccts) [abiWOwnerKey] 300_001).1 == PErr.insufficientFunds

-- Margin-short Op 7 rejected with `PErr.insufficientMargin`
#guard
  (runWithdraw (WitnessAuto.mkChain 1 openWithdrawAccts) [abiWOwnerKey] 80_001 [abiWMktKey]).1 ==
    PErr.insufficientMargin

-- Stale open-leg Op 7 rejected with `PErr.stalePortfolioLeg`
#guard
  (runWithdraw (WitnessAuto.mkChain 2 openWithdrawAccts) [abiWOwnerKey] 40_000 [abiWMktKey]).1 ==
    PErr.stalePortfolioLeg

-- Happy flat Op 7 withdrawal succeeds with exact `vaultBalance`/`totalCapital`/`capital` debits
#guard
  let (rc, c') := runWithdraw (WitnessAuto.mkChain 1 flatWithdrawAccts) [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWPflKey with
  | some d, some p =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalCapital == 960_000 &&
      (PortfolioHeader.readBytes p.data).capital == 260_000
  | _, _ => false

-- Happy active 1-leg Op 7 withdrawal (`mmBps = 2800`) succeeds with exact debits
#guard
  let (rc, c') := runWithdraw (WitnessAuto.mkChain 1 openWithdrawAccts) [abiWOwnerKey] 40_000 [abiWMktKey]
  match c'.accts abiDexKey, c'.accts abiWPflKey with
  | some d, some p =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalCapital == 960_000 &&
      (PortfolioHeader.readBytes p.data).capital == 260_000
  | _, _ => false

/-! ### Op 6 (`IxOp.depositCollateral`) & Op 8 (`IxOp.depositInsurance`) Real Entrypoint `#guard`s -/

private def runDepositCollateral (c : Chain) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  let ms := depositCollateralMetas abiDexKey abiWPflKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
  let (rc, post) :=
    Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg (depositCollateralIx amt) abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

private def runDepositInsurance (c : Chain) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  let ms := depositInsuranceMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey
  let (rc, post) :=
    Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg (depositInsuranceIx amt) abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

-- Unsigned Op 6 rejected with `Err.missingRequiredSignature`
#guard (runDepositCollateral (WitnessAuto.mkChain 1 depColAccts) [] 40_000).1 == Err.missingRequiredSignature

-- Happy Op 6 collateral deposit succeeds with exact credits
#guard
  let (rc, c') := runDepositCollateral (WitnessAuto.mkChain 1 depColAccts) [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWPflKey with
  | some d, some p =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 1_040_000 &&
      (Dex.readBytes d.data).totalCapital == 1_040_000 &&
      (PortfolioHeader.readBytes p.data).capital == 340_000
  | _, _ => false

-- Zero-amount Op 8 rejected with `PErr.invalidParams`
#guard (runDepositInsurance (WitnessAuto.mkChain 1 depInsAccts) [abiWOwnerKey] 0).1 == PErr.invalidParams

-- Happy Op 8 insurance deposit succeeds with exact credits
#guard
  let (rc, c') := runDepositInsurance (WitnessAuto.mkChain 1 depInsAccts) [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWMktKey with
  | some d, some m =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 1_040_000 &&
      (Dex.readBytes d.data).totalInsurance == 40_000 &&
      (Market.readBytes m.data).insurance == 40_000
  | _, _ => false

end Percolator.Core.Abi
