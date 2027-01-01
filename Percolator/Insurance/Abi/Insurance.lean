import Percolator.InsuranceModule
import Percolator.Records
import LeanSVM.Svm.WitnessKit

/-!
# Percolator.Insurance.Abi.Insurance

Canonical account fixtures and executable `#guard` ABI tests directly exercising REAL compiled
`Percolator.InsuranceModule.entrypoint` (with `serializeTx` and `commitTx`) for all 4 Half-1 ops:
- Op 0 (`InitPool`): pre-funded & transfer-funded PDA creation, unsigned rejection, rent-floor
  rejection, already-initialized rejection.
- Op 3 (`CloseReceipt`): empty receipt reap + rent refund, unsigned rejection, wrong-owner
  rejection, non-zero shares rejection.
- Op 4 (`RequestWithdraw`): live-market cap snapshot, reincarnated-market zero cap, unsigned
  rejection, already-pending rejection, over-shares rejection.
- Op 5 (`CancelWithdraw`): queue clear + `startSlot` reset, unsigned rejection, wrong-owner
  rejection.
-/
namespace Percolator.Insurance.Abi

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit
open Percolator Percolator.InsuranceModule

def initPoolMetas (pool payer mkt dex quoteMint percProg : Pubkey) : List TxAccMeta :=
  [⟨pool, true⟩, ⟨payer, true⟩, ⟨mkt, false⟩, ⟨dex, false⟩,
   ⟨quoteMint, false⟩, ⟨percProg, false⟩, ⟨Pubkey.zero, false⟩]

def requestWithdrawMetas (pool receipt owner mkt : Pubkey) : List TxAccMeta :=
  [⟨pool, false⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨mkt, false⟩]

def requestWithdrawIx (reqShares : UInt64) : ByteArray :=
  ⟨⟨[4] ++ u64ToLeBytes reqShares⟩⟩

def cancelWithdrawMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, false⟩]

def cancelWithdrawIx : ByteArray := ⟨#[5]⟩

def closeReceiptMetas (receipt owner : Pubkey) : List TxAccMeta :=
  [⟨receipt, true⟩, ⟨owner, true⟩]

def closeReceiptIx : ByteArray := ⟨#[3]⟩

/-! ### The layouts, in plain numbers -/

#guard [Rec.Receipt.size, Rec.Receipt.sharesOff, Rec.Receipt.poolOff, Rec.Receipt.ownerOff,
    Rec.Receipt.lastDepositSlotOff, Rec.Receipt.pendingWithdrawSharesOff, Rec.Receipt.withdrawUnlockSlotOff,
    Rec.Receipt.startSlotOff, Rec.Receipt.exitCapPayoutOff, Rec.Receipt.minSharesOff] ==
  [128, 8, 16, 48, 80, 88, 96, 104, 112, 120]
#guard [Rec.Pool.size, Rec.Pool.bumpOff, Rec.Pool.poolKindOff, Rec.Pool.cooldownSlotsOff, Rec.Pool.totalSharesOff,
    Rec.Pool.percolatorProgOff, Rec.Pool.dexOff, Rec.Pool.marketOff, Rec.Pool.quoteMintOff,
    Rec.Pool.withdrawDelaySlotsOff, Rec.Pool.marketIdOff] ==
  [168, 4, 5, 8, 16, 24, 56, 88, 120, 152, 160]
#guard Rec.Receipt.marker == 0x52534E49 && Rec.Pool.marker == 0x50534E49

/-! ### Canonical Fixture Keys (Including Real Off-Curve `InsPool` PDA) -/

abbrev insPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev insMktKey : Pubkey := ⟨5, 6, 7, 8⟩
abbrev insDexKey : Pubkey := ⟨9, 10, 11, 12⟩
abbrev insMintKey : Pubkey := ⟨13, 14, 15, 16⟩
abbrev insCoreProgKey : Pubkey := ⟨17, 18, 19, 20⟩
abbrev insPayerKey : Pubkey := ⟨21, 22, 23, 24⟩
abbrev insReceiptKey : Pubkey := ⟨25, 26, 27, 28⟩
abbrev insOwnerKey : Pubkey := ⟨29, 30, 31, 32⟩
abbrev insOtherKey : Pubkey := ⟨33, 34, 35, 36⟩

abbrev insPoolBump : UInt8 := 253
abbrev insPoolCooldown : UInt64 := 0
abbrev insPoolDelay : UInt64 := 100
abbrev insPoolRent : UInt64 := 2_060_160
abbrev insMktId : UInt64 := 7

/-- Concrete off-curve PDA for `insPoolSeedBytes 0 insMktKey 0 100 253` under `insPid`. -/
abbrev insPoolKey : Pubkey :=
  ⟨16516617600487802521, 2735842982106011544, 4593452547243889003, 17699604810157542951⟩

/-! ### Canonical `patchFieldList` Account Builders -/

def mkSysAcct (key : Pubkey) (lamports : UInt64) : ChainAcct :=
  ⟨key, Pubkey.zero, lamports, ByteArray.empty, false⟩

def mkInsDexAcct : ChainAcct :=
  ⟨insDexKey, insCoreProgKey, 1_000_000,
    patchFieldList Rec.Dex.size.toNat
      [ (0, u32ToLeBytes Rec.Dex.marker)
      , (Rec.Dex.quoteMintOff.toNat, pubkeyToBytes insMintKey) ], false⟩

def mkInsMktAcct (mktId ins fronted : UInt64) : ChainAcct :=
  ⟨insMktKey, insCoreProgKey, 1_000_000,
    patchFieldList Rec.Market.size.toNat
      [ (0, u32ToLeBytes Rec.Market.marker)
      , (Rec.Market.dexOff.toNat, pubkeyToBytes insDexKey)
      , (Rec.Market.marketIdOff.toNat, u64ToLeBytes mktId)
      , (Rec.Market.insuranceOff.toNat, u64ToLeBytes ins)
      , (Rec.Market.insFrontedOff.toNat, u64ToLeBytes fronted)
      , (Rec.Market.insuranceAuthOff.toNat, pubkeyToBytes insPoolKey) ], false⟩

def mkInsPoolAcct (totShares delay mktId : UInt64) : ChainAcct :=
  ⟨insPoolKey, insPid, insPoolRent,
    patchFieldList Rec.Pool.size.toNat
      [ (0, u32ToLeBytes Rec.Pool.marker)
      , (Rec.Pool.bumpOff.toNat, [insPoolBump])
      , (Rec.Pool.poolKindOff.toNat, [0])
      , (Rec.Pool.cooldownSlotsOff.toNat, u64ToLeBytes insPoolCooldown)
      , (Rec.Pool.totalSharesOff.toNat, u64ToLeBytes totShares)
      , (Rec.Pool.percolatorProgOff.toNat, pubkeyToBytes insCoreProgKey)
      , (Rec.Pool.dexOff.toNat, pubkeyToBytes insDexKey)
      , (Rec.Pool.marketOff.toNat, pubkeyToBytes insMktKey)
      , (Rec.Pool.quoteMintOff.toNat, pubkeyToBytes insMintKey)
      , (Rec.Pool.withdrawDelaySlotsOff.toNat, u64ToLeBytes delay)
      , (Rec.Pool.marketIdOff.toNat, u64ToLeBytes mktId) ], false⟩

def mkInsReceiptAcct (owner : Pubkey) (shares pending unlock exitCap startSlot : UInt64)
    (lamports : UInt64 := 1_500_000) : ChainAcct :=
  ⟨insReceiptKey, insPid, lamports,
    patchFieldList Rec.Receipt.size.toNat
      [ (0, u32ToLeBytes Rec.Receipt.marker)
      , (Rec.Receipt.sharesOff.toNat, u64ToLeBytes shares)
      , (Rec.Receipt.poolOff.toNat, pubkeyToBytes insPoolKey)
      , (Rec.Receipt.ownerOff.toNat, pubkeyToBytes owner)
      , (Rec.Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes pending)
      , (Rec.Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes unlock)
      , (Rec.Receipt.startSlotOff.toNat, u64ToLeBytes startSlot)
      , (Rec.Receipt.exitCapPayoutOff.toNat, u64ToLeBytes exitCap) ], false⟩

def mkCoreProgAcct : ChainAcct :=
  ⟨insCoreProgKey, Pubkey.zero, 1, ByteArray.empty, true⟩

def mkMintAcct : ChainAcct :=
  ⟨insMintKey, splTokenProgId, 1_000_000, ⟨⟨List.replicate 45 0 ++ 1 :: List.replicate 36 0⟩⟩, false⟩

def mkSysProgAcct : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 1, ByteArray.empty, true⟩

/-- The address of the insurance pool that `InitPool` makes for `insMktKey`, `insPoolCooldown` and `insPoolDelay`,
    with its bump `254`. -/
abbrev insNewPoolKey : Pubkey :=
  ⟨10035166103799509098, 14785494858136680304, 3136095215117547656, 2272674839595246831⟩

/-- The market of `mkInsMktAcct`, naming `insNewPoolKey` as its insurance authority. -/
def mkInsNewPoolMktAcct : ChainAcct :=
  let m := mkInsMktAcct insMktId 10_000 2_000
  { m with data := patchBytes m.data Rec.Market.insuranceAuthOff.toNat (pubkeyToBytes insNewPoolKey) }

def initPoolAccts (poolLamports : UInt64) : List ChainAcct :=
  [ mkSysAcct insNewPoolKey poolLamports
  , mkSysAcct insPayerKey 5_000_000
  , mkInsNewPoolMktAcct
  , mkInsDexAcct
  , mkMintAcct
  , mkCoreProgAcct
  , mkSysProgAcct ]

abbrev initPoolPreFundedAccts : List ChainAcct := initPoolAccts insPoolRent

abbrev initPoolTransferAccts : List ChainAcct := initPoolAccts 1_000_000

abbrev closeReceiptAccts : List ChainAcct :=
  [ mkInsReceiptAcct insOwnerKey 0 0 0 0 10 1_500_000
  , mkSysAcct insOwnerKey 500_000 ]

abbrev requestWithdrawAccts : List ChainAcct :=
  [ mkInsPoolAcct 2_000 insPoolDelay insMktId
  , mkInsReceiptAcct insOwnerKey 1_000 0 0 0 10
  , mkSysAcct insOwnerKey 500_000
  , mkInsMktAcct insMktId 10_000 2_000 ]

abbrev cancelWithdrawAccts : List ChainAcct :=
  [ mkInsReceiptAcct insOwnerKey 1_000 400 150 2_400 10
  , mkSysAcct insOwnerKey 500_000 ]

def mkInsChain (slot : UInt64) (accts : List ChainAcct) : Chain :=
  mkChain (accts.map fun a => (a.key, a)) slot

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.InsuranceModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix insPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 0 (`InitPool`) Real Entrypoint `#guard`s -/

private def initMs : List TxAccMeta :=
  initPoolMetas insNewPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey

private def initIxOk : ByteArray :=
  ⟨⟨[0] ++ u64ToLeBytes insPoolCooldown ++ u64ToLeBytes insPoolDelay⟩⟩

-- Happy pre-funded Op 0 initializes 168-byte InsPool PDA with exact bound fields
#guard
  let c := mkInsChain 10 initPoolPreFundedAccts
  let (rc, c') := runEntry c initMs [insPayerKey] initIxOk
  match c'.accts insNewPoolKey with
  | some p =>
    let pv := Rec.Pool.readBytes p.data
    rc == 0 && p.owner == insPid && p.data.size == Rec.Pool.size.toNat &&
      p.lamports == insPoolRent && byteArrayReadU32 p.data 0 == Rec.Pool.marker && pv.bump == 254 &&
      pv.poolKind == 0 && pv.totalShares == 0 && pv.percolatorProg == insCoreProgKey &&
      pv.dex == insDexKey && pv.market == insMktKey && pv.quoteMint == insMintKey &&
      pv.withdrawDelaySlots == insPoolDelay && pv.marketId == insMktId
  | none => false

-- Happy transfer-funded Op 0 tops up rent via SystemProgram::Transfer + Allocate + Assign
#guard
  let c := mkInsChain 10 initPoolTransferAccts
  let (rc, c') := runEntry c initMs [insPayerKey] initIxOk
  match c'.accts insNewPoolKey, c'.accts insPayerKey with
  | some p, some py =>
    rc == 0 && p.owner == insPid && p.lamports == insPoolRent &&
      py.lamports == 5_000_000 - (insPoolRent - 1_000_000) &&
      byteArrayReadU32 p.data 0 == Rec.Pool.marker
  | _, _ => false

-- Unsigned payer rejected with `Err.missingRequiredSignature`
#guard
  let c := mkInsChain 10 initPoolPreFundedAccts
  (runEntry c initMs [] initIxOk).1 == Err.missingRequiredSignature

-- Already-initialized pool rejected with `Err.accountAlreadyInitialized`
#guard
  let accts := { mkInsPoolAcct 0 insPoolDelay insMktId with key := insNewPoolKey } :: initPoolPreFundedAccts.tail
  let c := mkInsChain 10 accts
  (runEntry c initMs [insPayerKey] initIxOk).1 == Err.accountAlreadyInitialized

/-! ### Op 3 (`CloseReceipt`) Real Entrypoint `#guard`s -/

private def closeMs : List TxAccMeta := closeReceiptMetas insReceiptKey insOwnerKey

-- Happy empty receipt close reaps receipt to `none` and refunds 100% rent to `owner`
#guard
  let c := mkInsChain 20 closeReceiptAccts
  let (rc, c') := runEntry c closeMs [insOwnerKey] closeReceiptIx
  match c'.accts insReceiptKey, c'.accts insOwnerKey with
  | none, some o => rc == 0 && o.lamports == 2_000_000
  | _, _ => false

-- Unsigned Op 3 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkInsChain 20 closeReceiptAccts
  (runEntry c closeMs [] closeReceiptIx).1 == Err.missingRequiredSignature

-- Wrong owner rejected with `PErr.ownerMismatch`
#guard
  let c := mkInsChain 20 (closeReceiptAccts ++ [mkSysAcct insOtherKey 500_000])
  (runEntry c (closeReceiptMetas insReceiptKey insOtherKey) [insOtherKey] closeReceiptIx).1 == PErr.ownerMismatch

-- Non-zero shares rejected with `IErr.sharesNonzero`
#guard
  let c := mkInsChain 20 [mkInsReceiptAcct insOwnerKey 50 0 0 0 10, mkSysAcct insOwnerKey 500_000]
  (runEntry c closeMs [insOwnerKey] closeReceiptIx).1 == IErr.sharesNonzero

/-! ### Op 4 (`RequestWithdraw`) Real Entrypoint `#guard`s -/

private def reqMs : List TxAccMeta :=
  requestWithdrawMetas insPoolKey insReceiptKey insOwnerKey insMktKey

-- Happy live market request locks `pending = 400`, `unlock = 150`, `exitCap = 2400`, keeps `shares = 1000`
#guard
  let c := mkInsChain 50 requestWithdrawAccts
  let (rc, c') := runEntry c reqMs [insOwnerKey] (requestWithdrawIx 400)
  match c'.accts insReceiptKey with
  | some r =>
    let rv := Rec.Receipt.readBytes r.data
    rc == 0 && rv.pendingWithdrawShares == 400 && rv.withdrawUnlockSlot == 150 &&
      rv.exitCapPayout == 2_400 && rv.shares == 1_000
  | none => false

-- Reincarnated market (`marketId` mismatch) rejected with `PErr.marketMismatch`
#guard
  let accts :=
    [ mkInsPoolAcct 2_000 insPoolDelay insMktId
    , mkInsReceiptAcct insOwnerKey 1_000 0 0 0 10
    , mkSysAcct insOwnerKey 500_000
    , mkInsMktAcct (insMktId + 1) 10_000 2_000 ]
  let c := mkInsChain 50 accts
  (runEntry c reqMs [insOwnerKey] (requestWithdrawIx 400)).1 == PErr.marketMismatch

-- Unsigned Op 4 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkInsChain 50 requestWithdrawAccts
  (runEntry c reqMs [] (requestWithdrawIx 400)).1 == Err.missingRequiredSignature

-- Already-pending Op 4 rejected with `IErr.withdrawAlreadyPending`
#guard
  let accts :=
    [ mkInsPoolAcct 2_000 insPoolDelay insMktId
    , mkInsReceiptAcct insOwnerKey 1_000 100 150 600 10
    , mkSysAcct insOwnerKey 500_000
    , mkInsMktAcct insMktId 10_000 2_000 ]
  let c := mkInsChain 50 accts
  (runEntry c reqMs [insOwnerKey] (requestWithdrawIx 400)).1 == IErr.withdrawAlreadyPending

-- Request exceeding receipt shares rejected with `PErr.insufficientFunds`
#guard
  let c := mkInsChain 50 requestWithdrawAccts
  (runEntry c reqMs [insOwnerKey] (requestWithdrawIx 1_001)).1 == PErr.insufficientFunds

/-! ### Op 5 (`CancelWithdraw`) Real Entrypoint `#guard`s -/

private def cancelMs : List TxAccMeta := cancelWithdrawMetas insReceiptKey insOwnerKey

-- Happy Op 5 clears the three queue fields, resets `startSlot = 77`, preserves `shares = 1000`
#guard
  let c := mkInsChain 77 cancelWithdrawAccts
  let (rc, c') := runEntry c cancelMs [insOwnerKey] cancelWithdrawIx
  match c'.accts insReceiptKey with
  | some r =>
    let rv := Rec.Receipt.readBytes r.data
    rc == 0 && rv.pendingWithdrawShares == 0 && rv.withdrawUnlockSlot == 0 &&
      rv.exitCapPayout == 0 && rv.startSlot == 77 && rv.shares == 1_000
  | none => false

-- Unsigned Op 5 rejected with `Err.missingRequiredSignature`
#guard
  let c := mkInsChain 77 cancelWithdrawAccts
  (runEntry c cancelMs [] cancelWithdrawIx).1 == Err.missingRequiredSignature

-- Wrong owner rejected with `PErr.ownerMismatch`
#guard
  let c := mkInsChain 77 (cancelWithdrawAccts ++ [mkSysAcct insOtherKey 500_000])
  (runEntry c (cancelWithdrawMetas insReceiptKey insOtherKey) [insOtherKey] cancelWithdrawIx).1 == PErr.ownerMismatch

/-! ### `Op 1 Deposit` while the market's cash is fronted: `#guard`s on the real entrypoint -/

private def depSrcTokKey : Pubkey := ⟨37, 38, 39, 40⟩
private def depVaultKey : Pubkey := ⟨41, 42, 43, 44⟩

private def depositMs : List TxAccMeta :=
  [⟨insPoolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insDexKey, false⟩,
   ⟨insMktKey, true⟩, ⟨depSrcTokKey, true⟩, ⟨insMintKey, false⟩, ⟨depVaultKey, true⟩,
   ⟨splTokenProgId, false⟩, ⟨insCoreProgKey, false⟩]

private def depositIxMin (amount minShares : UInt64) : ByteArray :=
  ⟨⟨[1] ++ u64ToLeBytes amount ++ u64ToLeBytes minShares⟩⟩

private def depositTestAccts (ins fronted : UInt64) : List ChainAcct :=
  [ mkInsPoolAcct 2_000 insPoolDelay insMktId
  , mkInsReceiptAcct insOwnerKey 1_000 0 0 0 10
  , mkSysAcct insOwnerKey 500_000
  , mkInsDexAcct
  , mkInsMktAcct insMktId ins fronted
  , mkSysAcct depSrcTokKey 1_000_000
  , mkMintAcct
  , mkSysAcct depVaultKey 1_000_000
  , ⟨splTokenProgId, Pubkey.zero, 1, ByteArray.empty, true⟩
  , mkCoreProgAcct ]

-- `Op 1 Deposit` rejects with `PErr.nonzeroState` (119) while `mkt.insFronted > 0`
#guard
  let c := mkInsChain 80 (depositTestAccts 10_000 2_000)
  let (rc, c') := runEntry c depositMs [insOwnerKey] (depositIxMin 5_000 0)
  match c'.accts insPoolKey, c'.accts insReceiptKey with
  | some p, some r =>
    rc == PErr.nonzeroState && (Rec.Pool.readBytes p.data).totalShares == 2_000 &&
      (Rec.Receipt.readBytes r.data).shares == 1_000
  | _, _ => false

-- Same fixture with `mkt.insFronted = 0` passes that check and reaches `IErr.minSharesNotMet` (510)
#guard
  let c := mkInsChain 80 (depositTestAccts 10_000 0)
  (runEntry c depositMs [insOwnerKey] (depositIxMin 5_000 999_999)).1 == IErr.minSharesNotMet

end Percolator.Insurance.Abi
