import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Abi.Insurance
import LeanSVM.Svm.WitnessKit

/-!
# Percolator.Insurance.Abi.InsuranceCpi

Concrete 2-level linked-CPI fixtures (`InsuranceModule.dispatch -> Core.dispatch -> SPL Token v1`)
and executable `#guard` ABI tests directly exercising REAL compiled `Percolator.InsuranceModule.dispatch`
for Half 2 (`Op 1 Deposit`, `#252` `insFronted > 0` gate, `Op 2 Withdraw` with `insFronted > 0`,
cooldown/delay/auth rejections, and unknown opcode `6`).
-/
namespace Percolator.Insurance.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### Concrete SPL Token v1 & Core Vault PDA Keys -/

abbrev insVaultBump : UInt8 := 253
/-- Exact off-curve PDA for `u32ToLeBytes TAG_DEX_VAULT ++ pubkeyToBytes insDexKey ++ [253]` under `insCoreProgKey`. -/
abbrev insVaultKey : Pubkey :=
  ⟨13417967508968322186, 12707091234837464544, 18014477237798223993, 3931408672303939250⟩

abbrev insUserTokKey : Pubkey := ⟨45, 46, 47, 48⟩

/-- Concrete 165-byte classic SPL Token v1 account (initialized, owned by `splTokenProgId`). -/
def mkSplTokAcct (key mint owner : Pubkey) (amount : UInt64) : ChainAcct :=
  ⟨key, splTokenProgId, 2_039_280,
    patchFieldList 165
      [ (0, pubkeyToBytes mint)
      , (32, pubkeyToBytes owner)
      , (64, u64ToLeBytes amount)
      , (108, [1]) ], false⟩

/-- Concrete 82-byte classic SPL Token v1 mint (6 decimals, initialized). -/
def mkSplMintAcct (key : Pubkey) (decimals : UInt8 := 6) : ChainAcct :=
  ⟨key, splTokenProgId, 1_461_600,
    patchFieldList 82
      [ (44, [decimals])
      , (45, [1]) ], false⟩

/-- Concrete Core `Dex` account wired to `insVaultKey` (`vaultBump = 255`, `decimals = 6`). -/
def mkCpiDexAcct (totIns vaultBal : UInt64) : ChainAcct :=
  ⟨insDexKey, insCoreProgKey, 2_000_000,
    patchFieldList DexOff.size.toNat
      [ (DexOff.magic.toNat, u32ToLeBytes MAGIC_DEX)
      , (DexOff.quoteMint.toNat, pubkeyToBytes insMintKey)
      , (DexOff.vaultPda.toNat, pubkeyToBytes insVaultKey)
      , (DexOff.vaultBump.toNat, [insVaultBump])
      , (DexOff.decimals.toNat, [6])
      , (DexOff.totalInsurance.toNat, u64ToLeBytes totIns)
      , (DexOff.vaultBalance.toNat, u64ToLeBytes vaultBal) ], false⟩

def mkSplProgAcct : ChainAcct :=
  ⟨splTokenProgId, Pubkey.zero, 1, ByteArray.empty, true⟩

/-- Instant-pool (`cooldown = 0`, `delay = 0`) concrete off-curve PDA for `insPoolSeedBytes 0 insMktKey 0 0 253`. -/
abbrev insInstantBump : UInt8 := 253
abbrev insInstantPoolKey : Pubkey :=
  ⟨14581064121682113212, 2089703126451820258, 11826208605100784344, 17606114142620530856⟩

def mkCpiMktAcct (poolKey : Pubkey) (mktId ins fronted : UInt64) : ChainAcct :=
  ⟨insMktKey, insCoreProgKey, 2_000_000,
    patchFieldList MktOff.size.toNat
      [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET)
      , (MktOff.dex.toNat, pubkeyToBytes insDexKey)
      , (MktOff.marketId.toNat, u64ToLeBytes mktId)
      , (MktOff.insurance.toNat, u64ToLeBytes ins)
      , (MktOff.insFronted.toNat, u64ToLeBytes fronted)
      , (MktOff.insuranceAuth.toNat, pubkeyToBytes poolKey) ], false⟩

def mkCpiPoolAcct (poolKey : Pubkey) (bump : UInt8) (totShares cooldown delay mktId : UInt64) : ChainAcct :=
  ⟨poolKey, insPid, insPoolRent,
    patchFieldList InsPoolOff.size.toNat
      [ (InsPoolOff.magic.toNat, u32ToLeBytes MAGIC_INS_POOL)
      , (InsPoolOff.bump.toNat, [bump])
      , (InsPoolOff.poolKind.toNat, [0])
      , (InsPoolOff.cooldownSlots.toNat, u64ToLeBytes cooldown)
      , (InsPoolOff.totalShares.toNat, u64ToLeBytes totShares)
      , (InsPoolOff.percolatorProg.toNat, pubkeyToBytes insCoreProgKey)
      , (InsPoolOff.dex.toNat, pubkeyToBytes insDexKey)
      , (InsPoolOff.market.toNat, pubkeyToBytes insMktKey)
      , (InsPoolOff.quoteMint.toNat, pubkeyToBytes insMintKey)
      , (InsPoolOff.withdrawDelaySlots.toNat, u64ToLeBytes delay)
      , (InsPoolOff.marketId.toNat, u64ToLeBytes mktId) ], false⟩

def mkCpiReceiptAcct (poolKey owner : Pubkey) (shares depSlot pending unlock reqSlot exitCap : UInt64) :
    ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000,
    patchFieldList InsRecOff.size.toNat
      [ (InsRecOff.magic.toNat, u32ToLeBytes MAGIC_INS_RECPT)
      , (InsRecOff.shares.toNat, u64ToLeBytes shares)
      , (InsRecOff.pool.toNat, pubkeyToBytes poolKey)
      , (InsRecOff.owner.toNat, pubkeyToBytes owner)
      , (InsRecOff.lastDepositSlot.toNat, u64ToLeBytes depSlot)
      , (InsRecOff.pendingWithdrawShares.toNat, u64ToLeBytes pending)
      , (InsRecOff.withdrawUnlockSlot.toNat, u64ToLeBytes unlock)
      , (InsRecOff.startSlot.toNat, u64ToLeBytes depSlot)
      , (InsRecOff.withdrawRequestSlot.toNat, u64ToLeBytes reqSlot)
      , (InsRecOff.exitCapPayout.toNat, u64ToLeBytes exitCap)
      , (InsRecOff.minShares.toNat, u64ToLeBytes shares) ], false⟩

/-- Full 10-account fixture for `Op 1 Deposit` / `Op 2 Withdraw` through real `coreLinkedCpi`. -/
def cpiLiquidityAccts (ins fronted userBal vaultBal : UInt64) : List ChainAcct :=
  [ mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId
  , mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0
  , mkSysAcct insOwnerKey 500_000
  , mkCpiDexAcct ins vaultBal
  , mkCpiMktAcct insInstantPoolKey insMktId ins fronted
  , mkSplTokAcct insUserTokKey insMintKey insOwnerKey userBal
  , mkSplMintAcct insMintKey 6
  , mkSplTokAcct insVaultKey insMintKey insVaultKey vaultBal
  , mkSplProgAcct
  , mkCoreProgAcct ]

def cpiDepMs : List TxAccMeta :=
  depositMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
    insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey

def cpiWdMs : List TxAccMeta :=
  withdrawMetas insInstantPoolKey insReceiptKey insOwnerKey insDexKey insMktKey
    insUserTokKey insMintKey insVaultKey splTokenProgId insCoreProgKey

def cpiDepositZeroChain : Chain := mkInsChain 80 (cpiLiquidityAccts 10_000 0 20_000 10_000)
def cpiDepositFrontedChain : Chain := mkInsChain 80 (cpiLiquidityAccts 10_000 2_000 20_000 10_000)
def cpiWithdrawFrontedChain : Chain := mkInsChain 80 (cpiLiquidityAccts 10_000 2_000 20_000 10_000)

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.InsuranceModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix insPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-- Reincarnated-market (`marketId` mismatch) fixture where `Op 2 Withdraw` pays `0` cash (no Core CPI)
    and cleanly burns shares on `pool` and `receipt`. -/
def cpiWithdrawZeroPayChain : Chain :=
  mkInsChain 80
    [ mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId
    , mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0
    , mkSysAcct insOwnerKey 500_000
    , mkCpiDexAcct 10_000 10_000
    , mkCpiMktAcct insInstantPoolKey (insMktId + 1) 10_000 2_000
    , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
    , mkSplMintAcct insMintKey 6
    , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
    , mkSplProgAcct
    , mkCoreProgAcct ]

/-- Cooldown-active (`cooldown = 200`, `depSlot = 10`, `slot = 80 < 210`) fixture for `Op 2 Withdraw`. -/
def cpiWithdrawCooldownChain : Chain :=
  mkInsChain 80
    [ mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 200 0 insMktId
    , mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0
    , mkSysAcct insOwnerKey 500_000
    , mkCpiDexAcct 10_000 10_000
    , mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000
    , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
    , mkSplMintAcct insMintKey 6
    , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
    , mkSplProgAcct
    , mkCoreProgAcct ]

/-- Delayed-pool (`delay = 100`, `pending = 0`) fixture for `Op 2 Withdraw`. -/
def cpiWithdrawDelayChain : Chain :=
  mkInsChain 80
    [ mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 100 insMktId
    , mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0
    , mkSysAcct insOwnerKey 500_000
    , mkCpiDexAcct 10_000 10_000
    , mkCpiMktAcct insInstantPoolKey insMktId 10_000 2_000
    , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
    , mkSplMintAcct insMintKey 6
    , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
    , mkSplProgAcct
    , mkCoreProgAcct ]

/-! ### Executable `#guard` Tests Directly Against REAL `Percolator.InsuranceModule.entrypoint` -/

def mkCpiMktAcctMaxFront (poolKey : Pubkey) (mktId ins fronted : UInt64)
    (maxFrontBps : UInt16) : ChainAcct :=
  ⟨insMktKey, insCoreProgKey, 2_000_000,
    patchFieldList MktOff.size.toNat
      [ (MktOff.magic.toNat, u32ToLeBytes MAGIC_MARKET)
      , (MktOff.maxFrontBps.toNat, u16ToLeBytes maxFrontBps)
      , (MktOff.dex.toNat, pubkeyToBytes insDexKey)
      , (MktOff.marketId.toNat, u64ToLeBytes mktId)
      , (MktOff.insurance.toNat, u64ToLeBytes ins)
      , (MktOff.insFronted.toNat, u64ToLeBytes fronted)
      , (MktOff.insuranceAuth.toNat, pubkeyToBytes poolKey) ], false⟩

def cpiDepositFrontedMaxBpsChain : Chain :=
  mkInsChain 80
    [ mkCpiPoolAcct insInstantPoolKey insInstantBump 2_000 0 0 insMktId
    , mkCpiReceiptAcct insInstantPoolKey insOwnerKey 1_000 10 0 0 0 0
    , mkSysAcct insOwnerKey 500_000
    , mkCpiDexAcct 10_000 10_000
    , mkCpiMktAcctMaxFront insInstantPoolKey insMktId 10_000 2_000 5_000
    , mkSplTokAcct insUserTokKey insMintKey insOwnerKey 20_000
    , mkSplMintAcct insMintKey 6
    , mkSplTokAcct insVaultKey insMintKey insVaultKey 10_000
    , mkSplProgAcct
    , mkCoreProgAcct ]

-- 1. Issue `#252`: `Op 1 Deposit` with `F = 2_000 > 0` REJECTS (`PErr.nonzeroState` = 119) & rolls back!
#guard
  let (rc, c') := runEntry cpiDepositFrontedChain cpiDepMs [insOwnerKey] (depositIx 5_000)
  match c'.accts insInstantPoolKey, c'.accts insMktKey, c'.accts insUserTokKey with
  | some p, some m, some u =>
    rc == PErr.nonzeroState && (InsPoolView.readBytes p.data).totalShares == 2_000 &&
    (Market.readBytes m.data).insurance == 10_000 && u.splAmount == 20_000
  | _, _, _ => false

-- 1b. Issue `#252`: even with `maxFrontBps = 5000` (where `2000 / 12000 = 16.7% <= 50%` would pass
--     the old cash-floor cap), `Op 1 Deposit` STILL rejects `PErr.nonzeroState` (119) & rolls back!
#guard
  let (rc, c') := runEntry cpiDepositFrontedMaxBpsChain cpiDepMs [insOwnerKey] (depositIx 5_000)
  match c'.accts insInstantPoolKey, c'.accts insMktKey, c'.accts insUserTokKey with
  | some p, some m, some u =>
    rc == PErr.nonzeroState && (InsPoolView.readBytes p.data).totalShares == 2_000 &&
    (Market.readBytes m.data).insurance == 10_000 && u.splAmount == 20_000
  | _, _, _ => false

-- 2. Exact same fixture with `F = 0` clears `depositNav` and enforces `minShares` (`IErr.minSharesNotMet` = 510)!
#guard
  (runEntry cpiDepositZeroChain cpiDepMs [insOwnerKey] (depositIxMin 5_000 1_001)).1 ==
    IErr.minSharesNotMet

-- 3. Unsigned `Op 1 Deposit` rejects `Err.missingRequiredSignature`
#guard
  (runEntry cpiDepositZeroChain cpiDepMs [] (depositIx 5_000)).1 == Err.missingRequiredSignature

-- 4. Reincarnated-market `Op 2 Withdraw` (`payout = 0`, even while `F = 2_000 > 0`!) burns 500 shares cleanly!
#guard
  let (rc, c') := runEntry cpiWithdrawZeroPayChain cpiWdMs [insOwnerKey] (withdrawIx 500)
  match c'.accts insInstantPoolKey, c'.accts insReceiptKey, c'.accts insMktKey with
  | some p, some r, some m =>
    rc == 0 && (InsPoolView.readBytes p.data).totalShares == 1_500 &&
    (InsReceiptView.readBytes r.data).shares == 500 &&
    (Market.readBytes m.data).insurance == 10_000
  | _, _, _ => false

-- 5. Active-cooldown `Op 2 Withdraw` rejects `IErr.cooldownActive` (505)
#guard
  (runEntry cpiWithdrawCooldownChain cpiWdMs [insOwnerKey] (withdrawIx 500)).1 == IErr.cooldownActive

-- 6. Unrequested delayed-pool `Op 2 Withdraw` rejects `IErr.withdrawNotRequested` (511)
#guard
  (runEntry cpiWithdrawDelayChain cpiWdMs [insOwnerKey] (withdrawIx 500)).1 == IErr.withdrawNotRequested

-- 7. Unsigned `Op 2 Withdraw` rejects `Err.missingRequiredSignature`
#guard
  (runEntry cpiWithdrawFrontedChain cpiWdMs [] (withdrawIx 500)).1 == Err.missingRequiredSignature

-- 7b. `Op 2 Withdraw` enforces `minPayout` on 17-byte ix, 18-byte padded ix (#266), and rejects 10-byte ix
#guard
  (runEntry cpiWithdrawFrontedChain cpiWdMs [insOwnerKey] (withdrawIxMin 500 2_501)).1 ==
    IErr.minPayoutNotMet
#guard
  (runEntry cpiWithdrawFrontedChain cpiWdMs [insOwnerKey] (withdrawIxMinPad 500 2_501)).1 ==
    IErr.minPayoutNotMet
#guard
  (runEntry cpiWithdrawFrontedChain cpiWdMs [insOwnerKey]
    ⟨⟨[2] ++ u64ToLeBytes 500 ++ [0]⟩⟩).1 == Err.invalidInstructionData

-- 8. Unknown opcode `6` rejects `PErr.invalidInstruction` (123)
#guard
  (runEntry cpiDepositZeroChain cpiDepMs [insOwnerKey] ⟨#[6]⟩).1 == PErr.invalidInstruction

-- 9. Empty instruction rejects `Err.invalidInstructionData`
#guard
  (runEntry cpiDepositZeroChain cpiDepMs [insOwnerKey] ByteArray.empty).1 == Err.invalidInstructionData

end Percolator.Insurance.Abi
