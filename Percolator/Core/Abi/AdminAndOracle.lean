import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Dispatch
import Percolator.Core.Abi.Fixtures

/-!
# Percolator.Core.Abi.AdminAndOracle

Executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.Core.entrypoint` (`serializeTx` / `commitTx`) for:
- Op 0 (`IxOp.initDex`): classic-SPL genesis DEX + vault creation vs unsigned & already-init rejects.
- Op 5 (`IxOp.initPortfolio`): owner-signed fresh init vs unsigned reject.
- Op 4 (`IxOp.updateOracle`): authorized empty-market fast-snap vs unsigned & same-slot rejects.
- Op 2 (`IxOp.createMarket`): valid market creation vs short-ix reject.
- Op 19 (`IxOp.closeAccount`): owner-signed empty portfolio close & rent reclaim vs unsigned &
  non-empty rejects.
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

private def runAdminEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Shared Fixtures for SimpleOps (`Op 0`, `Op 5`, `Op 4`, `Op 2`, `Op 19`) -/

def freshDexAcct : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 2_000_000, ⟨Array.replicate Dex.size.toNat 0⟩, false⟩

def initAdminAcct : ChainAcct :=
  ⟨abiWOwnerKey, systemProgId, 5_000_000, ⟨#[]⟩, false⟩

def validInitDexIx : ByteArray :=
  initDexIx 255 6 0 2_039_280

def freshPflAcct : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 1, ⟨Array.replicate PflOff.size.toNat 0⟩, false⟩

def freshMktAcct : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨Array.replicate Market.size.toNat 0⟩, false⟩

def emptyOracleMktAcct : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, STATUS_ACTIVE] ++ List.replicate 11 0 ++
    pubkeyToBytes abiDexKey ++ pubkeyToBytes abiWOwnerKey ++
    u64ToLeBytes 1_000_000 ++ u64ToLeBytes 1 ++ List.replicate 64 0 ++
    u64ToLeBytes 500 ++ List.replicate 88 0 ++
    u64ToLeBytes K_ZERO ++ u64ToLeBytes K_ZERO ++ List.replicate 80 0 ++
    u64ToLeBytes (PREM_ZERO + 123) ++ List.replicate 104 0⟩⟩, false⟩

def closeDestAcct : ChainAcct :=
  ⟨abiWDestKey, abiOtherKey, 2_000, ⟨#[]⟩, false⟩

def emptyClosePflAcct : ChainAcct :=
  ⟨abiWPflKey, abiVaultPid, 5_000, (mkFlatPflAcct 0 0 0).data, false⟩

def validCreateMarketIx : ByteArray :=
  createMarketIx 1_000_000 2000 1000 100 0 100 1_000_000 100 1000

/-! ### Op 0 (`IxOp.initDex`) Real Entrypoint `#guard`s -/

#guard
  let c := WitnessAuto.mkChain 1 [freshDexAcct, initAdminAcct, abiMintAcct]
  let ms := initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId
  let (rc, c') := runAdminEntry c ms [abiWOwnerKey] validInitDexIx
  match c'.accts abiDexKey, c'.accts abiVaultKey with
  | some d, some v =>
    let r := Dex.readBytes d.data
    rc == 0 && d.owner == abiVaultPid &&
      r.magic == MAGIC_DEX && r.quoteMint == abiWMintKey && r.vaultPda == abiVaultKey &&
      r.nextMarketId == 1 && r.vaultBalance == 0 && r.totalCapital == 0 &&
      v.owner == splTokenProgId && v.data.size == 165 &&
      v.splMint == abiWMintKey && v.splOwner == abiVaultKey &&
      v.splAmount == 0 && v.splState == 1 && v.splDelegateOpt == 0
  | _, _ => false

#guard
  let c := WitnessAuto.mkChain 1 [freshDexAcct, initAdminAcct, abiMintAcct]
  let ms := initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId
  (runAdminEntry c ms [] validInitDexIx).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 1 [openDexAcct, initAdminAcct, abiMintAcct]
  let ms := initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId
  (runAdminEntry c ms [abiWOwnerKey] validInitDexIx).1 == Err.accountAlreadyInitialized

/-! ### Op 5 (`IxOp.initPortfolio`) Real Entrypoint `#guard`s -/

#guard
  let c := WitnessAuto.mkChain 1 [openDexAcct, freshPflAcct]
  let ms := initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey
  let (rc, c') := runAdminEntry c ms [abiWOwnerKey] initPortfolioIx
  match c'.accts abiWPflKey with
  | some p =>
    let h := PortfolioHeader.readBytes p.data
    rc == 0 && h.magic == MAGIC_PORTFOLIO && h.dex == abiDexKey &&
      h.owner == abiWOwnerKey && h.capital == 0
  | none => false

#guard
  let c := WitnessAuto.mkChain 1 [openDexAcct, freshPflAcct]
  let ms := initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey
  (runAdminEntry c ms [] initPortfolioIx).1 == Err.missingRequiredSignature

/-! ### Op 4 (`IxOp.updateOracle`) Real Entrypoint `#guard`s -/

-- Empty-market fast-snap: jumps from 1_000_000 to 5_000_000 (400% > 5% maxMoveBps) in 1 slot
#guard
  let c := WitnessAuto.mkChain 2 [emptyOracleMktAcct]
  let ms := updateOracleMetas abiWMktKey abiWOwnerKey
  let (rc, c') := runAdminEntry c ms [abiWOwnerKey] (updateOracleIx 5_000_000 0 0)
  match c'.accts abiWMktKey with
  | some m =>
    let r := Market.readBytes m.data
    rc == 0 && r.markPrice == 5_000_000 && r.lastOracleSlot == 2 && r.premiumEwma == PREM_ZERO
  | none => false

-- Unsigned Op 4 rejected with `Err.missingRequiredSignature`
#guard
  let c := WitnessAuto.mkChain 2 [emptyOracleMktAcct]
  let ms := updateOracleMetas abiWMktKey abiWOwnerKey
  (runAdminEntry c ms [] (updateOracleIx 5_000_000 0 0)).1 == Err.missingRequiredSignature

-- Same-slot Op 4 rejected with `PErr.oracleSameSlot`
#guard
  let c := WitnessAuto.mkChain 1 [emptyOracleMktAcct]
  let ms := updateOracleMetas abiWMktKey abiWOwnerKey
  (runAdminEntry c ms [abiWOwnerKey] (updateOracleIx 5_000_000 0 0)).1 == PErr.oracleSameSlot

/-! ### Op 2 (`IxOp.createMarket`) Real Entrypoint `#guard`s -/

#guard
  let c := WitnessAuto.mkChain 10 [openDexAcct, freshMktAcct, abiMintAcct]
  let ms := createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey
  let (rc, c') := runAdminEntry c ms [] validCreateMarketIx
  match c'.accts abiDexKey, c'.accts abiWMktKey with
  | some d, some m =>
    rc == 0 && (Dex.readBytes d.data).nextMarketId == 1 &&
      (Market.readBytes m.data).magic == MAGIC_MARKET &&
      (Market.readBytes m.data).status == STATUS_ACTIVE &&
      (Market.readBytes m.data).markPrice == 1_000_000
  | _, _ => false

#guard
  let c := WitnessAuto.mkChain 10 [openDexAcct, freshMktAcct, abiMintAcct]
  let ms := createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey
  (runAdminEntry c ms [] ⟨#[IxOp.createMarket]⟩).1 == Err.invalidInstructionData

/-! ### Op 19 (`IxOp.closeAccount`) Real Entrypoint `#guard`s -/

#guard
  let c := WitnessAuto.mkChain 1 [emptyClosePflAcct, closeDestAcct]
  let ms := closeAccountMetas abiWPflKey abiWOwnerKey abiWDestKey
  let (rc, c') := runAdminEntry c ms [abiWOwnerKey] closeAccountIx
  match c'.accts abiWPflKey, c'.accts abiWDestKey with
  | none, some d => rc == 0 && d.lamports == 7_000
  | _, _ => false

#guard
  let c := WitnessAuto.mkChain 1 [emptyClosePflAcct, closeDestAcct]
  let ms := closeAccountMetas abiWPflKey abiWOwnerKey abiWDestKey
  (runAdminEntry c ms [] closeAccountIx).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 1 [mkFlatPflAcct 300_000 0 0, closeDestAcct]
  let ms := closeAccountMetas abiWPflKey abiWOwnerKey abiWDestKey
  (runAdminEntry c ms [abiWOwnerKey] closeAccountIx).1 == PErr.nonzeroState

#guard
  let c := WitnessAuto.mkChain 1 [emptyClosePflAcct]
  let ms := closeAccountMetas abiWPflKey abiWOwnerKey abiWPflKey
  (runAdminEntry c ms [abiWOwnerKey] closeAccountIx).1 == PErr.aliasedAccounts

end Percolator.Core.Abi
