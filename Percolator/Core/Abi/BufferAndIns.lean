import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Abi.Fixtures

/-!
# Percolator.Core.Abi.BufferAndIns

Executable `#guard` ABI cases directly exercising REAL compiled `Percolator.Core.entrypoint`
(and `serializeTx` / `commitTx`) on serialized Solana transactions for:
- Op 9 (`IxOp.withdrawInsurance`): authorized withdrawal + unsigned & unauthorized rejects
- Op 24 (`IxOp.depositBuffer`): active deposit + unsigned & resolved-market rejects
- Op 25 (`IxOp.withdrawBuffer`): authorized withdrawal + unsigned & over-buffer rejects
- Op 21 (`IxOp.claimReward`): partial & full (`reqAmt = 0`) claims + unsigned & wrong-recipient rejects
-/
namespace Percolator.Core.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit

/-- Full 5-bucket `Dex` account fixture (`136` bytes) for Ops 9, 24, 25, 21. -/
def mkBufInsDexAcct (vBal totCap totIns totRew totBuf : UInt64) : ChainAcct :=
  ⟨abiDexKey, abiVaultPid, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 255, 6, 0] ++
    pubkeyToBytes abiWMintKey ++ pubkeyToBytes abiVaultKey ++ List.replicate 16 0 ++
    u64ToLeBytes vBal ++ u64ToLeBytes totCap ++ u64ToLeBytes totIns ++
    List.replicate 8 0 ++ u64ToLeBytes totRew ++ u64ToLeBytes totBuf⟩⟩, false⟩

/-- Full `Market` account fixture (`464` bytes) with insurance, reward, and buffer authorities. -/
def mkBufInsMktAcct (status : UInt8) (ins rew buf : UInt64)
    (insAuth rewAuth bufAuth : Pubkey) : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, status] ++ List.replicate 11 0 ++
    pubkeyToBytes abiDexKey ++ List.replicate 136 0 ++ u64ToLeBytes ins ++
    List.replicate 112 0 ++ u64ToLeBytes rew ++ pubkeyToBytes rewAuth ++
    List.replicate 24 0 ++ pubkeyToBytes insAuth ++ u64ToLeBytes buf ++
    pubkeyToBytes bufAuth ++ List.replicate 24 0⟩⟩, false⟩

abbrev bufInsDexAcct : ChainAcct := mkBufInsDexAcct 1_000_000 400_000 200_000 200_000 200_000
abbrev bufInsMktAcct : ChainAcct :=
  mkBufInsMktAcct STATUS_ACTIVE 200_000 200_000 200_000 abiWOwnerKey abiWOwnerKey abiWOwnerKey

abbrev bufInsAccts : List ChainAcct :=
  [bufInsDexAcct, bufInsMktAcct, openVaultAcct, openUserTokAcct, abiMintAcct]

abbrev bufInsResolvedAccts : List ChainAcct :=
  [bufInsDexAcct,
   mkBufInsMktAcct STATUS_RESOLVED 200_000 200_000 200_000 abiWOwnerKey abiWOwnerKey abiWOwnerKey,
   openVaultAcct, openUserTokAcct, abiMintAcct]

private def runVaultIx (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.Core.entrypoint ACC_MEM_LO (serializeTx c ms sg ix abiVaultPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 9 (`IxOp.withdrawInsurance`) Real Entrypoint `#guard`s -/

private def runWithdrawIns (c : Chain) (auth : Pubkey) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  runVaultIx c (withdrawInsuranceMetas abiDexKey abiWMktKey auth abiWDestKey abiWMintKey abiVaultKey)
    sg (withdrawInsuranceIx amt)

-- Unsigned Op 9 rejected with `Err.missingRequiredSignature`
#guard (runWithdrawIns (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [] 40_000).1 == Err.missingRequiredSignature

-- Wrong-authority Op 9 rejected with `PErr.unauthorized`
#guard (runWithdrawIns (WitnessAuto.mkChain 1 bufInsAccts) abiOtherKey [abiOtherKey] 40_000).1 == PErr.unauthorized

-- Happy Op 9 insurance withdrawal updates Dex, Market, vault, and destination SPL balances
#guard
  let (rc, c') := runWithdrawIns (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiVaultKey, c'.accts abiWDestKey with
  | some d, some m, some v, some dst =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalInsurance == 160_000 &&
      (Market.readBytes m.data).insurance == 160_000 &&
      v.splAmount == 960_000 && dst.splAmount == 240_000
  | _, _, _, _ => false

/-! ### Op 24 (`IxOp.depositBuffer`) Real Entrypoint `#guard`s -/

private def runDepositBuf (c : Chain) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  runVaultIx c (depositBufferMetas abiDexKey abiWMktKey abiWOwnerKey abiWDestKey abiWMintKey abiVaultKey)
    sg (depositBufferIx amt)

-- Unsigned Op 24 rejected with `Err.missingRequiredSignature`
#guard (runDepositBuf (WitnessAuto.mkChain 1 bufInsAccts) [] 40_000).1 == Err.missingRequiredSignature

-- Resolved-market Op 24 rejected with `PErr.invalidStatus`
#guard (runDepositBuf (WitnessAuto.mkChain 1 bufInsResolvedAccts) [abiWOwnerKey] 40_000).1 == PErr.invalidStatus

-- Happy Op 24 buffer deposit updates Dex, Market, source, and vault SPL balances
#guard
  let (rc, c') := runDepositBuf (WitnessAuto.mkChain 1 bufInsAccts) [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiWDestKey, c'.accts abiVaultKey with
  | some d, some m, some src, some v =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 1_040_000 &&
      (Dex.readBytes d.data).totalBuffer == 240_000 &&
      (Market.readBytes m.data).buffer == 240_000 &&
      src.splAmount == 160_000 && v.splAmount == 1_040_000
  | _, _, _, _ => false

/-! ### Op 25 (`IxOp.withdrawBuffer`) Real Entrypoint `#guard`s -/

private def runWithdrawBuf (c : Chain) (auth : Pubkey) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  runVaultIx c (withdrawBufferMetas abiDexKey abiWMktKey auth abiWDestKey abiWMintKey abiVaultKey)
    sg (withdrawBufferIx amt)

-- Unsigned Op 25 rejected with `Err.missingRequiredSignature`
#guard (runWithdrawBuf (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [] 40_000).1 == Err.missingRequiredSignature

-- Over-buffer Op 25 rejected with `PErr.insufficientFunds`
#guard (runWithdrawBuf (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [abiWOwnerKey] 200_001).1 ==
  PErr.insufficientFunds

-- Happy Op 25 buffer withdrawal updates Dex, Market, vault, and destination SPL balances
#guard
  let (rc, c') := runWithdrawBuf (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiVaultKey, c'.accts abiWDestKey with
  | some d, some m, some v, some dst =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalBuffer == 160_000 &&
      (Market.readBytes m.data).buffer == 160_000 &&
      v.splAmount == 960_000 && dst.splAmount == 240_000
  | _, _, _, _ => false

/-! ### Op 21 (`IxOp.claimReward`) Real Entrypoint `#guard`s -/

private def runClaimRew (c : Chain) (auth : Pubkey) (sg : List Pubkey) (amt : UInt64) : UInt64 × Chain :=
  runVaultIx c (claimRewardMetas abiDexKey abiWMktKey auth abiWMintKey abiVaultKey abiWDestKey)
    sg (claimRewardIx amt)

-- Unsigned Op 21 rejected with `Err.missingRequiredSignature`
#guard (runClaimRew (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [] 40_000).1 == Err.missingRequiredSignature

-- Wrong-recipient Op 21 rejected with `PErr.unauthorized`
#guard (runClaimRew (WitnessAuto.mkChain 1 bufInsAccts) abiOtherKey [abiOtherKey] 40_000).1 == PErr.unauthorized

-- Happy Op 21 partial reward claim updates Dex, Market, vault, and destination SPL balances
#guard
  let (rc, c') := runClaimRew (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [abiWOwnerKey] 40_000
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiVaultKey, c'.accts abiWDestKey with
  | some d, some m, some v, some dst =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 960_000 &&
      (Dex.readBytes d.data).totalRewards == 160_000 &&
      (Market.readBytes m.data).rewardAccrued == 160_000 &&
      v.splAmount == 960_000 && dst.splAmount == 240_000
  | _, _, _, _ => false

-- Happy Op 21 full reward claim (`reqAmt = 0` claims full `rewardAccrued = 200_000`)
#guard
  let (rc, c') := runClaimRew (WitnessAuto.mkChain 1 bufInsAccts) abiWOwnerKey [abiWOwnerKey] 0
  match c'.accts abiDexKey, c'.accts abiWMktKey, c'.accts abiVaultKey, c'.accts abiWDestKey with
  | some d, some m, some v, some dst =>
    rc == 0 && (Dex.readBytes d.data).vaultBalance == 800_000 &&
      (Dex.readBytes d.data).totalRewards == 0 &&
      (Market.readBytes m.data).rewardAccrued == 0 &&
      v.splAmount == 800_000 && dst.splAmount == 400_000
  | _, _, _, _ => false

end Percolator.Core.Abi
