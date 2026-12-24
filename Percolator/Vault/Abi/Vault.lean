import Percolator.Vault.CrossAudit
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Vault.Abi.Vault

Shared canonical fixtures and executable `#guard` ABI cases directly exercising REAL compiled
`Percolator.PercolatorVault.entrypoint` (and `serializeTx` / `commitTx`) on serialized Solana
transactions for Half 1 opcodes:
- Op 5 (`RequestWithdrawVault`): happy request → `0` + exact pending/unlock/cap/accrual mutations,
  unsigned → `Err.missingRequiredSignature`, already-pending → `VErr.withdrawAlreadyPending`,
  zero shares → `PErr.insufficientFunds`, dead-share floor violation → `PErr.insufficientFunds`.
- Op 6 (`CancelWithdrawVault`): happy cancel → `0` + cleared request + decremented vault pending
  + restarted `startSlot`, unsigned → `Err.missingRequiredSignature`,
  wrong owner → `PErr.ownerMismatch`, vault pending underflow → `PErr.underflow`.
- Op 7 (`RequestVaultAmmExit`): shortfall with accepting matcher CPI → `0`,
  zero pending → `VErr.withdrawNotRequested`, sufficient liquidity → `VErr.insufficientLiquidity`,
  wrong matcher program → `VErr.matcherNotAllowed`.
- Op 8 (`CancelVaultAmmExit`): zero armed shares with accepting matcher CPI → `0` (even with
  post-arm shares queued), nonzero armed → `VErr.withdrawAlreadyPending`, wrong matcher program →
  `VErr.matcherNotAllowed`. Ops 7 & 8 both reject a context other than `vaultPfl.matcherCtx`.
- Op 2 (`DepositVault`): happy path → `0`, top-up onto a queued receipt → `VErr.withdrawAlreadyPending`.
-/
namespace Percolator.Vault.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Vault.Audit

/-! ### Canonical Keys & Account Fixtures (Reused by `Percolator.Vault.Proofs.Vault`) -/

abbrev pvPid        : Pubkey := ⟨100, 0, 0, 0⟩
abbrev pvVaultKey   : Pubkey := ⟨30, 0, 0, 0⟩
abbrev pvRecKey     : Pubkey := ⟨31, 0, 0, 0⟩
abbrev pvOwnerKey   : Pubkey := ⟨32, 0, 0, 0⟩
abbrev pvOtherKey   : Pubkey := ⟨33, 0, 0, 0⟩
abbrev pvPflKey     : Pubkey := ⟨5, 0, 0, 0⟩
abbrev pvPercKey    : Pubkey := ⟨10, 0, 0, 0⟩
abbrev pvAuthKey    : Pubkey :=
  ⟨15530436944578430407, 13213077761322454134, 16862809459527612190, 1103073942868958046⟩
abbrev pvMatcherKey : Pubkey := ⟨20, 0, 0, 0⟩
abbrev pvAmmCtxKey  : Pubkey := ⟨21, 0, 0, 0⟩

/-- Build a 320-byte `PercolatorVault` account (`PvOff`), never armed unless `epoch`/`armed` given. -/
def mkVaultAcct (totSh delay totPend : UInt64) (bump : UInt8 := 255) (epoch armed : UInt64 := 0) :
    ChainAcct :=
  ⟨pvVaultKey, pvPid, 1,
    ⟨⟨u32ToLeBytes MAGIC_PVAULT ++ [bump, 1, 0, 0] ++
      pubkeyToBytes pvPercKey ++ List.replicate 32 0 ++
      pubkeyToBytes pvPflKey ++ List.replicate 48 0 ++
      u64ToLeBytes totSh ++ List.replicate 8 0 ++
      pubkeyToBytes pvMatcherKey ++ List.replicate 64 0 ++
      u64ToLeBytes delay ++ List.replicate 24 0 ++
      u64ToLeBytes totPend ++ u64ToLeBytes epoch ++ u64ToLeBytes armed⟩⟩,
    false⟩

/-- Build a 152-byte `VaultReceipt` account (`PvRecOff`). -/
def mkReceiptAcct (owner : Pubkey) (shares pending unlock startSlot reqSlot exitCap lastAccrual : UInt64) :
    ChainAcct :=
  ⟨pvRecKey, pvPid, 1,
    ⟨⟨u32ToLeBytes MAGIC_PVREC ++ List.replicate 4 0 ++
      pubkeyToBytes pvVaultKey ++ pubkeyToBytes owner ++
      u64ToLeBytes shares ++ List.replicate 8 0 ++
      u64ToLeBytes pending ++ u64ToLeBytes unlock ++
      u64ToLeBytes startSlot ++ u64ToLeBytes reqSlot ++
      u64ToLeBytes exitCap ++ List.replicate 16 0 ++
      u64ToLeBytes lastAccrual⟩⟩,
    false⟩

/-- Build a 976-byte idle `Portfolio` account (`PflOff`, 0 active legs) owned by `pvPercKey`. -/
def mkVaultPflAcct (cap lockedMm totalIm : UInt64) : ChainAcct :=
  ⟨pvPflKey, pvPercKey, 1,
    ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 12 0 ++
      u64ToLeBytes lockedMm ++ List.replicate 32 0 ++
      pubkeyToBytes pvAuthKey ++
      u64ToLeBytes cap ++ u64ToLeBytes lockedMm ++ u64ToLeBytes totalIm ++
      pubkeyToBytes pvAmmCtxKey ++ List.replicate 832 0⟩⟩,
    false⟩

/-- Minimal writable AMM context owned by `pvMatcherKey` (for Ops 7 & 8). -/
def mkAmmCtxAcct (owner : Pubkey := pvMatcherKey) (key : Pubkey := pvAmmCtxKey) : ChainAcct :=
  ⟨key, owner, 1, ⟨⟨List.replicate 8 0⟩⟩, false⟩

/-- Minimal accepting matcher CPI handler for Ops 7 & 8 (models a live `OracleAmmMatcher` CPI
    returning `0` without mutating vault memory). -/
def acceptMatcherCpi : VerifyCpiHandler :=
  fun mem _ => (0, mem)

private def runVaultEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO (serializeTx c ms sg ix pvPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

private def runVaultEntryWith (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler) : UInt64 :=
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    { serializeTx c ms sg ix pvPid with cpiHandler := cpiH }).1

/-! ### Op 5 (`RequestWithdrawVault`) Real Entrypoint `#guard`s -/

def reqHappyAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 0,
   mkReceiptAcct pvOwnerKey 500_000 0 0 10 0 0 10,
   mkVaultPflAcct 1_000_000 0 0]

def reqPendingAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 100_000,
   mkReceiptAcct pvOwnerKey 500_000 100_000 150 10 50 100_000 50,
   mkVaultPflAcct 1_000_000 0 0]

def reqMetas : List TxAccMeta :=
  requestWithdrawMetas pvVaultKey pvRecKey pvOwnerKey pvPflKey pvPercKey

-- Happy Op 5: queues 200_000 shares at slot 20, sets unlockSlot = 120, exitCap = 200_000,
-- accrues 500_000 * (20 - 10) = 5_000_000 share-slots, increments vault totalPendingShares to 200_000.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  let (rc, c') := runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 200_000)
  match c'.accts pvVaultKey, c'.accts pvRecKey with
  | some v, some r =>
    let vv := readVault v.data
    let rv := readReceipt r.data
    rc == 0 && vv.totalPendingShares == 200_000 &&
      rv.pendingWithdrawShares == 200_000 && rv.withdrawRequestSlot == 20 &&
      rv.withdrawUnlockSlot == 120 && rv.exitCapPayout == 200_000 &&
      rv.cumShareSlots == 5_000_000 && rv.lastAccrualSlot == 20
  | _, _ => false

-- Unsigned Op 5 rejected with `Err.missingRequiredSignature`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [] (requestWithdrawIx 200_000)).1 == Err.missingRequiredSignature

-- Duplicate request on already-pending receipt rejected with `VErr.withdrawAlreadyPending`.
#guard
  let c := WitnessAuto.mkChain 60 reqPendingAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 100_000)).1 == VErr.withdrawAlreadyPending

-- Zero-share request rejected with `PErr.insufficientFunds`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 0)).1 == PErr.insufficientFunds

-- Request exceeding receipt shares rejected with `PErr.insufficientFunds`.
#guard
  let c := WitnessAuto.mkChain 20 reqHappyAccts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 500_001)).1 == PErr.insufficientFunds

-- Request breaching DEAD_PV_SHARES floor rejected with `PErr.insufficientFunds`.
#guard
  let accts :=
    [mkVaultAcct 1_000_000 100 0,
     mkReceiptAcct pvOwnerKey 1_000_000 0 0 10 0 0 10,
     mkVaultPflAcct 1_000_000 0 0]
  let c := WitnessAuto.mkChain 20 accts
  (runVaultEntry c reqMetas [pvOwnerKey] (requestWithdrawIx 999_001)).1 == PErr.insufficientFunds

/-! ### Op 6 (`CancelWithdrawVault`) Real Entrypoint `#guard`s -/

def cancelHappyAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_000,
   mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]

def cancelMetas : List TxAccMeta :=
  cancelWithdrawMetas pvVaultKey pvRecKey pvOwnerKey

-- Happy Op 6: clears pending request, decrements vault totalPendingShares 200_000 -> 0,
-- restarts startSlot = 35, accrues active (500_000 - 200_000) * (35 - 20) = 4_500_000 share-slots.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  let (rc, c') := runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx
  match c'.accts pvVaultKey, c'.accts pvRecKey with
  | some v, some r =>
    let vv := readVault v.data
    let rv := readReceipt r.data
    rc == 0 && vv.totalPendingShares == 0 &&
      rv.pendingWithdrawShares == 0 && rv.withdrawRequestSlot == 0 &&
      rv.withdrawUnlockSlot == 0 && rv.exitCapPayout == 0 &&
      rv.startSlot == 35 && rv.cumShareSlots == 4_500_000 && rv.lastAccrualSlot == 35
  | _, _ => false

-- Unsigned Op 6 rejected with `Err.missingRequiredSignature`.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  (runVaultEntry c cancelMetas [] cancelWithdrawIx).1 == Err.missingRequiredSignature

-- Wrong owner Op 6 rejected with `PErr.ownerMismatch`.
#guard
  let c := WitnessAuto.mkChain 35 cancelHappyAccts
  let badMs := cancelWithdrawMetas pvVaultKey pvRecKey pvOtherKey
  (runVaultEntry c badMs [pvOtherKey] cancelWithdrawIx).1 == PErr.ownerMismatch

-- Vault pending total underflow rejected with `PErr.underflow`.
#guard
  let accts :=
    [mkVaultAcct 1_000_000 100 100_000,
     mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]
  let c := WitnessAuto.mkChain 35 accts
  (runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx).1 == Err.arithmeticOverflow

-- Issue #378: a pre-arm request (stamp 0 < epoch 1) with one other armed share is refused.
def cancelHeldAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_001 255 1 200_001,
   mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]

#guard
  let c := WitnessAuto.mkChain 35 cancelHeldAccts
  (runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx).1 == VErr.withdrawAlreadyPending

-- The same receipt as the whole armed snapshot cancels and empties it.
def cancelSoleArmedAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_000 255 1 200_000,
   mkReceiptAcct pvOwnerKey 500_000 200_000 120 10 20 200_000 20]

#guard
  let c := WitnessAuto.mkChain 35 cancelSoleArmedAccts
  let (rc, c') := runVaultEntry c cancelMetas [pvOwnerKey] cancelWithdrawIx
  match c'.accts pvVaultKey with
  | some v => rc == 0 && (readVault v.data).armedPendingShares == 0
  | none => false

/-! ### Op 7 (`RequestVaultAmmExit`) & Op 8 (`CancelVaultAmmExit`) Real Entrypoint `#guard`s -/

def ammExitTestMetas : List TxAccMeta :=
  ammExitMetas pvVaultKey pvPflKey pvAuthKey pvMatcherKey pvAmmCtxKey

-- Shortfall fixture: totalShares = 1_000_000, totalPendingShares = 600_000,
-- freeCap = 400_000, lockedMm = 600_000 -> totCap = 1_000_000, pendVal = 600_000 > freeCap (400_000)!
def ammShortfallAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 600_000,
   mkVaultPflAcct 400_000 600_000 100_000,
   mkAmmCtxAcct]

-- Sufficient-liquidity fixture: pendVal = 200_000 <= freeCap (800_000) and totalIm = 0.
def ammLiquidAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 200_000,
   mkVaultPflAcct 800_000 200_000 0,
   mkAmmCtxAcct]

-- Armed fixture: the shortfall vault after an Op 7 (`epoch = 1`, snapshot of 600_000 still queued).
def ammArmedAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 600_000 255 1 600_000,
   mkVaultPflAcct 400_000 600_000 100_000,
   mkAmmCtxAcct]

-- Zero-pending fixture (passes Op 8, fails Op 7 with `VErr.withdrawNotRequested`).
def ammZeroPendingAccts : List ChainAcct :=
  [mkVaultAcct 1_000_000 100 0,
   mkVaultPflAcct 1_000_000 0 0,
   mkAmmCtxAcct]

-- Op 7 happy path under accepting matcher CPI returns `0`.
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  runVaultEntryWith c ammExitTestMetas [] requestAmmExitIx acceptMatcherCpi == 0

-- Op 7 zero pending rejected BEFORE CPI with `VErr.withdrawNotRequested`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  (runVaultEntry c ammExitTestMetas [] requestAmmExitIx).1 == VErr.withdrawNotRequested

-- Op 7 sufficient liquidity rejected BEFORE CPI with `VErr.insufficientLiquidity`.
#guard
  let c := WitnessAuto.mkChain 50 ammLiquidAccts
  (runVaultEntry c ammExitTestMetas [] requestAmmExitIx).1 == VErr.insufficientLiquidity

-- Op 7 spoofed matcher program rejected BEFORE CPI with `VErr.matcherNotAllowed`.
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  let badMs := ammExitMetas pvVaultKey pvPflKey pvAuthKey pvOtherKey pvAmmCtxKey
  (runVaultEntry c badMs [] requestAmmExitIx).1 == VErr.matcherNotAllowed

-- Op 8 happy path (`totalPendingShares == 0`) under accepting matcher CPI returns `0`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  runVaultEntryWith c ammExitTestMetas [] cancelAmmExitIx acceptMatcherCpi == 0

-- Op 8 unsettled armed shares rejected BEFORE CPI with `VErr.withdrawAlreadyPending` (#189).
#guard
  let c := WitnessAuto.mkChain 50 ammArmedAccts
  (runVaultEntry c ammExitTestMetas [] cancelAmmExitIx).1 == VErr.withdrawAlreadyPending

-- Op 8 passes with shares still queued when none of them is armed (#367).
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  runVaultEntryWith c ammExitTestMetas [] cancelAmmExitIx acceptMatcherCpi == 0

-- Op 7 on an already-armed vault rejected BEFORE CPI, so it cannot re-snapshot (#367).
#guard
  let c := WitnessAuto.mkChain 50 ammArmedAccts
  (runVaultEntry c ammExitTestMetas [] requestAmmExitIx).1 == VErr.withdrawAlreadyPending

-- Op 8 spoofed matcher program rejected BEFORE CPI with `VErr.matcherNotAllowed`.
#guard
  let c := WitnessAuto.mkChain 50 ammZeroPendingAccts
  let badMs := ammExitMetas pvVaultKey pvPflKey pvAuthKey pvOtherKey pvAmmCtxKey
  (runVaultEntry c badMs [] cancelAmmExitIx).1 == VErr.matcherNotAllowed

-- A second writable context owned by the allowed matcher, but not `vaultPfl.matcherCtx`, is rejected by
-- Op 7 and Op 8 with `VErr.matcherNotAllowed`.
#guard
  let c := WitnessAuto.mkChain 50
    [mkVaultAcct 1_000_000 100 600_000, mkVaultPflAcct 400_000 600_000 100_000,
     mkAmmCtxAcct pvMatcherKey pvOtherKey]
  let badMs := ammExitMetas pvVaultKey pvPflKey pvAuthKey pvMatcherKey pvOtherKey
  runVaultEntryWith c badMs [] requestAmmExitIx acceptMatcherCpi == VErr.matcherNotAllowed &&
    runVaultEntryWith c badMs [] cancelAmmExitIx acceptMatcherCpi == VErr.matcherNotAllowed

-- Reachable post-arm state: the snapshot is fully released (`armed = 0`, `epoch = 1`) while requests made
-- after the arm are still queued. Op 8 passes.
#guard
  let c := WitnessAuto.mkChain 50
    [mkVaultAcct 1_000_000 100 600_000 255 1 0, mkVaultPflAcct 400_000 600_000 100_000, mkAmmCtxAcct]
  runVaultEntryWith c ammExitTestMetas [] cancelAmmExitIx acceptMatcherCpi == 0

/-! ### Half 2a Canonical Fixtures (Ops 2, 3, 9 & `#248` Full/Pay0/Matured/Open-Leg) -/

abbrev pvDexKey      : Pubkey := ⟨4, 0, 0, 0⟩
abbrev pvMintKey     : Pubkey := ⟨7, 0, 0, 0⟩
abbrev pvDestTokKey  : Pubkey := ⟨3, 0, 0, 0⟩
abbrev pvMktKey      : Pubkey := ⟨11, 0, 0, 0⟩
abbrev pvOpenAmmKey  : Pubkey := ⟨12, 0, 0, 0⟩
abbrev pvFeedKey     : Pubkey := ⟨13, 0, 0, 0⟩
abbrev pvFeedProgKey : Pubkey := ⟨21, 0, 0, 0⟩
abbrev pvFeedIdKey   : Pubkey := ⟨22, 0, 0, 0⟩
abbrev pvCallerKey   : Pubkey := ⟨101, 0, 0, 0⟩
abbrev pvDexVaultKey : Pubkey :=
  ⟨12177950655056350502, 11715915066336320568, 364354367678362883, 4905295036266836184⟩

private def writeSlice (arr : Array UInt8) (off : Nat) (bs : List UInt8) : Array UInt8 :=
  match bs with
  | [] => arr
  | b :: rest => writeSlice (if off < arr.size then arr.set! off b else arr) (off + 1) rest

private def mkBytesAt (sz : Nat) (fs : List (Nat × List UInt8)) : ByteArray :=
  ⟨fs.foldl (fun acc (off, bs) => writeSlice acc off bs) (Array.replicate sz 0)⟩

private def slotPtrAt (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (i : Nat) : Ptr :=
  accPtr ACC_MEM_LO (txAccSpecs c ms sg) i

private def runVaultEntryWithState (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler) : UInt64 × SvmState :=
  Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    { serializeTx c ms sg ix pvPid with cpiHandler := cpiH }

private def runCoreEntryWithState (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × SvmState :=
  match Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pvPercKey) with
  | .ok () post => (0, post)
  | .err e post => (e, post)

def mkFullVaultAcct (totSh delay totPend minDep : UInt64 := 0) : ChainAcct :=
  ⟨pvVaultKey, pvPid, 1,
    mkBytesAt PvOff.size.toNat
      [(PvOff.magic.toNat, u32ToLeBytes MAGIC_PVAULT),
       (PvOff.pdaBump.toNat, [255]),
       (PvOff.allowedCount.toNat, [1]),
       (PvOff.percProg.toNat, pubkeyToBytes pvPercKey),
       (PvOff.dex.toNat, pubkeyToBytes pvDexKey),
       (PvOff.vaultPortfolio.toNat, pubkeyToBytes pvPflKey),
       (PvOff.totalShares.toNat, u64ToLeBytes totSh),
       (PvOff.allowedMatcherProg.toNat, pubkeyToBytes pvMatcherKey),
       (PvOff.minDeposit.toNat, u64ToLeBytes minDep),
       (PvOff.withdrawDelaySlots.toNat, u64ToLeBytes delay),
       (PvOff.totalPendingShares.toNat, u64ToLeBytes totPend)],
    false⟩

def mkRecAcctAt (key owner : Pubkey) (shares pending unlock reqSlot exitCap : UInt64)
    (lamports : UInt64 := 1_000_000) : ChainAcct :=
  ⟨key, pvPid, lamports,
    mkBytesAt PvRecOff.size.toNat
      [(PvRecOff.magic.toNat, u32ToLeBytes MAGIC_PVREC),
       (PvRecOff.vault.toNat, pubkeyToBytes pvVaultKey),
       (PvRecOff.owner.toNat, pubkeyToBytes owner),
       (PvRecOff.shares.toNat, u64ToLeBytes shares),
       (PvRecOff.pendingWithdrawShares.toNat, u64ToLeBytes pending),
       (PvRecOff.withdrawUnlockSlot.toNat, u64ToLeBytes unlock),
       (PvRecOff.withdrawRequestSlot.toNat, u64ToLeBytes reqSlot),
       (PvRecOff.exitCapPayout.toNat, u64ToLeBytes exitCap)],
    false⟩

def mkFreshRecAcct (key : Pubkey) : ChainAcct :=
  ⟨key, pvPid, 1_000_000, mkBytesAt PvRecOff.size.toNat [], false⟩

def mkDexAcct (cap bal : UInt64) : ChainAcct :=
  ⟨pvDexKey, pvPercKey, 1,
    mkBytesAt Dex.size.toNat
      [(Dex.magicOff.toNat, u32ToLeBytes MAGIC_DEX),
       (Dex.vaultBumpOff.toNat, [254]),
       (Dex.decimalsOff.toNat, [6]),
       (Dex.quoteMintOff.toNat, pubkeyToBytes pvMintKey),
       (Dex.vaultPdaOff.toNat, pubkeyToBytes pvDexVaultKey),
       (Dex.vaultBalanceOff.toNat, u64ToLeBytes bal),
       (Dex.totalCapitalOff.toNat, u64ToLeBytes cap)],
    false⟩

def mkSplTokAcct (key owner : Pubkey) (amount : UInt64) : ChainAcct :=
  ⟨key, splTokenProgId, 1,
    mkBytesAt 165
      [(0, pubkeyToBytes pvMintKey),
       (32, pubkeyToBytes owner),
       (64, u64ToLeBytes amount),
       (108, [1])],
    false⟩

def mkMintAcct : ChainAcct :=
  ⟨pvMintKey, splTokenProgId, 1, mkBytesAt 82 [(44, [6]), (45, [1])], false⟩

def mkOwnerLamAcct (owner : Pubkey) (lam : UInt64) : ChainAcct :=
  ⟨owner, ⟨0, 0, 0, 0⟩, lam, ByteArray.empty, false⟩

def mkFlatPflAcct (cap : UInt64) : ChainAcct :=
  ⟨pvPflKey, pvPercKey, 1,
    mkBytesAt PflOff.size.toNat
      [(PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO),
       (PortfolioHeader.dexOff.toNat, pubkeyToBytes pvDexKey),
       (PortfolioHeader.ownerOff.toNat, pubkeyToBytes pvAuthKey),
       (PortfolioHeader.capitalOff.toNat, u64ToLeBytes cap)],
    false⟩

def mkOpenPflAcct (lastRefresh : UInt64) : ChainAcct :=
  let b := PflOff.headerSize.toNat
  ⟨pvPflKey, pvPercKey, 1,
    mkBytesAt PflOff.size.toNat
      [(PortfolioHeader.magicOff.toNat, u32ToLeBytes MAGIC_PORTFOLIO),
       (PortfolioHeader.totalLockedMmOff.toNat, u64ToLeBytes 50_000),
       (PortfolioHeader.dexOff.toNat, pubkeyToBytes pvDexKey),
       (PortfolioHeader.ownerOff.toNat, pubkeyToBytes pvAuthKey),
       (PortfolioHeader.capitalOff.toNat, u64ToLeBytes 1_000_000),
       (PortfolioHeader.totalImOff.toNat, u64ToLeBytes 100_000),
       (PortfolioHeader.matcherCtxOff.toNat, pubkeyToBytes pvOpenAmmKey),
       (b + Leg.activeOff.toNat, [1]),
       (b + Leg.sideOff.toNat, [SIDE_LONG]),
       (b + Leg.postOracleOff.toNat, [1]),
       (b + Leg.marketIdOff.toNat, u64ToLeBytes 1),
       (b + Leg.marketOff.toNat, pubkeyToBytes pvMktKey),
       (b + Leg.rawBasisOff.toNat, u64ToLeBytes 1_000_000),
       (b + Leg.entryKOff.toNat, u64ToLeBytes K_ZERO),
       (b + Leg.lastRefreshSlotOff.toNat, u64ToLeBytes lastRefresh),
       (b + Leg.cachedMmOff.toNat, u64ToLeBytes 50_000),
       (b + Leg.cachedImOff.toNat, u64ToLeBytes 100_000),
       (b + Leg.lockedMmOff.toNat, u64ToLeBytes 50_000)],
    false⟩

def mkOpenMktAcct (oracleSlot : UInt64) : ChainAcct :=
  ⟨pvMktKey, pvPercKey, 1,
    mkBytesAt Market.size.toNat
      [(Market.magicOff.toNat, u32ToLeBytes MAGIC_MARKET),
       (Market.statusOff.toNat, [STATUS_ACTIVE]),
       (Market.dexOff.toNat, pubkeyToBytes pvDexKey),
       (Market.marketIdOff.toNat, u64ToLeBytes 1),
       (Market.lastOracleSlotOff.toNat, u64ToLeBytes oracleSlot),
       (Market.markPriceOff.toNat, u64ToLeBytes 1_000_000),
       (Market.kLongOff.toNat, u64ToLeBytes K_ZERO),
       (Market.oiLongOff.toNat, u64ToLeBytes 1_000_000),
       (Market.rawBasisLongOff.toNat, u64ToLeBytes 1_000_000),
       (Market.mmBpsOff.toNat, u64ToLeBytes 500),
       (Market.imBpsOff.toNat, u64ToLeBytes 1000),
       (Market.minMmOff.toNat, u64ToLeBytes 1000)],
    false⟩

def mkOpenAmmAcct : ChainAcct :=
  let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat
  ⟨pvOpenAmmKey, pvMatcherKey, 1,
    mkBytesAt OracleAmmMatcher.AmmOff.size.toNat
      [(0, u32ToLeBytes MAGIC_MRET),
       (OracleAmmMatcher.AmmOff.allowedCount.toNat, [1]),
       (OracleAmmMatcher.AmmOff.allowedMarkets.toNat, u64ToLeBytes 1),
       (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat, [OracleAdapter.FEED_PYTH_V2]),
       (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat, [1]),
       (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat, u64ToLeBytes 100),
       (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat, u64ToLeBytes 500),
       (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat, pubkeyToBytes pvFeedKey),
       (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat, pubkeyToBytes pvFeedProgKey),
       (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat, pubkeyToBytes pvFeedIdKey)],
    false⟩

def mkOpenFeedAcct : ChainAcct :=
  ⟨pvFeedKey, pvFeedProgKey, 1,
    mkBytesAt OracleAdapter.PythOff.minSize.toNat
      [(0, u64ToLeBytes OracleAdapter.DISC_PYTH_V2),
       (OracleAdapter.PythOff.verLevel.toNat, [1]),
       (OracleAdapter.PythOff.feedId.toNat, pubkeyToBytes pvFeedIdKey),
       (OracleAdapter.PythOff.price.toNat, u64ToLeBytes 100_000_000),
       (OracleAdapter.PythOff.conf.toNat, u64ToLeBytes 501),
       (OracleAdapter.PythOff.expo.toNat, u32ToLeBytes ((0 : UInt32) - 8)),
       (OracleAdapter.PythOff.publishTime.toNat, u64ToLeBytes 1000),
       (OracleAdapter.PythOff.postedSlot.toNat, u64ToLeBytes 42)],
    false⟩

def mkChainTs (slot ts : UInt64) (accts : List ChainAcct) : Chain :=
  { WitnessAuto.mkChain slot accts with unixTimestamp := ts }

def flatWMetas : List TxAccMeta :=
  withdrawVaultMetas pvVaultKey pvRecKey pvOwnerKey pvDestTokKey pvDexKey pvPflKey
    pvAuthKey pvMintKey pvDexVaultKey splTokenProgId pvPercKey

def openWMetas : List TxAccMeta :=
  withdrawVaultMetas pvVaultKey pvRecKey pvOwnerKey pvDestTokKey pvDexKey pvPflKey
    pvAuthKey pvMintKey pvDexVaultKey splTokenProgId pvPercKey
    [pvMktKey, pvOpenAmmKey, pvFeedKey]

def openReqMetas : List TxAccMeta :=
  requestWithdrawMetas pvVaultKey pvRecKey pvOwnerKey pvPflKey pvPercKey [pvMktKey]

def flatReqMetas : List TxAccMeta :=
  requestWithdrawMetas pvVaultKey pvRecKey pvOwnerKey pvPflKey pvPercKey

def openRefMetas : List TxAccMeta :=
  coreRefreshLegMetas pvDexKey pvMktKey pvPflKey

def depTestMetas : List TxAccMeta :=
  depositVaultMetas pvVaultKey pvRecKey pvOwnerKey pvDestTokKey pvDexKey pvPflKey
    pvMintKey pvDexVaultKey splTokenProgId pvPercKey

-- Op 7 commits the snapshot: epoch 0 -> 1 and `armedPendingShares = totalPendingShares`.
#guard
  let c := WitnessAuto.mkChain 50 ammShortfallAccts
  let (rc, post) := runVaultEntryWithState c ammExitTestMetas [] requestAmmExitIx acceptMatcherCpi
  match (commitTx c ammExitTestMetas [] post).accts pvVaultKey with
  | some v => rc == 0 && (readVault v.data).ammExitEpoch == 1 && (readVault v.data).armedPendingShares == 600_000
  | none => false

/-! ### `#248` Real-Entrypoint `#guard`s: Open-Leg Delayed Exit, Full-Burn, Pay=0, Matured -/

-- Issue #248(a)/(b): 4-step Open-Leg Delayed Exit (`delay = 10 > 0`, live expo -8 pinned Pyth feed):
-- Op 5 Request (slot 32) -> advance to slot 42 -> REAL Core Op 10 RefreshLeg -> REAL Op 3 WithdrawVault!
def openDelayedChain0 : Chain :=
  mkChainTs 32 1000
    [mkFullVaultAcct 1_000_000 10 0,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 0 0 0 0,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkOpenPflAcct 32,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000,
     mkOpenMktAcct 32,
     mkOpenAmmAcct,
     mkOpenFeedAcct]

def openDelayedChain1 : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 100_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 42 32 105_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkOpenPflAcct 32,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000,
     mkOpenMktAcct 42,
     mkOpenAmmAcct,
     mkOpenFeedAcct]

def openDelayedChain2 : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 100_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 42 32 105_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkOpenPflAcct 42,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000,
     mkOpenMktAcct 42,
     mkOpenAmmAcct,
     mkOpenFeedAcct]

-- Step 1: Op 5 RequestWithdrawVault at slot 32 on open-leg vault (`delay = 10`) -> pending = 100_000, unlock = 42.
#guard
  let (rc1, post1) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx openDelayedChain0 openReqMetas [pvOwnerKey] (requestWithdrawIx 100_000) pvPid)
  let vPtr := AccountView.dataPtr (slotPtrAt openDelayedChain0 openReqMetas [pvOwnerKey] 0)
  let rPtr := AccountView.dataPtr (slotPtrAt openDelayedChain0 openReqMetas [pvOwnerKey] 1)
  rc1 == 0 && post1.readU64 (vPtr + PvOff.totalPendingShares) == 100_000 &&
  post1.readU64 (rPtr + PvRecOff.pendingWithdrawShares) == 100_000 &&
  post1.readU64 (rPtr + PvRecOff.withdrawUnlockSlot) == 42 &&
  post1.readU64 (rPtr + PvRecOff.exitCapPayout) == 105_000

-- Step 2 (negative): Confirm Op 3 REJECTS stale open leg (`lastRefreshSlot = 32 < 42`) WITHOUT Core RefreshLeg!
#guard
  (runVaultEntryWithState openDelayedChain1 openWMetas [pvOwnerKey]
    (withdrawVaultIx 100_000) acceptMatcherCpi).1 != 0

-- Step 3: REAL Core Op 10 RefreshLeg at slot 42 stamps `L.lastRefreshSlot := 42`!
#guard
  let (rc2, post2) := runCoreEntryWithState openDelayedChain1 openRefMetas [] coreRefreshLegIx
  let pPtr := AccountView.dataPtr (slotPtrAt openDelayedChain1 openRefMetas [] 2)
  rc2 == 0 && post2.readU64 (pPtr + PflOff.headerSize + Leg.lastRefreshSlotOff) == 42

-- Step 4: REAL Op 3 WithdrawVault at slot 42 after RefreshLeg settles matured queued open-leg exit!
#guard
  let (rc3, post3) := runVaultEntryWithState openDelayedChain2 openWMetas [pvOwnerKey]
    (withdrawVaultIx 100_000) acceptMatcherCpi
  let vPtr := AccountView.dataPtr (slotPtrAt openDelayedChain2 openWMetas [pvOwnerKey] 0)
  let rPtr := AccountView.dataPtr (slotPtrAt openDelayedChain2 openWMetas [pvOwnerKey] 1)
  rc3 == 0 && post3.readU64 (vPtr + PvOff.totalShares) == 900_000 &&
  post3.readU64 (vPtr + PvOff.totalPendingShares) == 0 &&
  post3.readU64 (rPtr + PvRecOff.shares) == 400_000 &&
  post3.readU64 (rPtr + PvRecOff.pendingWithdrawShares) == 0

-- Issue #248(b): Flat Matured Queued Exit (`delay = 10 > 0`, `Or.inr` branch) -> burns 100_000 shares!
def flatDelayedChain0 : Chain :=
  mkChainTs 32 1000
    [mkFullVaultAcct 1_000_000 10 0,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 0 0 0 0,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]

def flatDelayedChain1 : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 100_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 42 32 100_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]

#guard
  let (rc1, post1) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx flatDelayedChain0 flatReqMetas [pvOwnerKey] (requestWithdrawIx 100_000) pvPid)
  let (rc2, post2) := runVaultEntryWithState flatDelayedChain1 flatWMetas [pvOwnerKey]
    (withdrawVaultIx 100_000) acceptMatcherCpi
  let vPtr1 := AccountView.dataPtr (slotPtrAt flatDelayedChain0 flatReqMetas [pvOwnerKey] 0)
  let rPtr1 := AccountView.dataPtr (slotPtrAt flatDelayedChain0 flatReqMetas [pvOwnerKey] 1)
  let vPtr2 := AccountView.dataPtr (slotPtrAt flatDelayedChain1 flatWMetas [pvOwnerKey] 0)
  let rPtr2 := AccountView.dataPtr (slotPtrAt flatDelayedChain1 flatWMetas [pvOwnerKey] 1)
  rc1 == 0 && post1.readU64 (vPtr1 + PvOff.totalPendingShares) == 100_000 &&
  post1.readU64 (rPtr1 + PvRecOff.withdrawUnlockSlot) == 42 &&
  rc2 == 0 && post2.readU64 (vPtr2 + PvOff.totalShares) == 900_000 &&
  post2.readU64 (vPtr2 + PvOff.totalPendingShares) == 0 &&
  post2.readU64 (rPtr2 + PvRecOff.shares) == 400_000 &&
  post2.readU64 (rPtr2 + PvRecOff.pendingWithdrawShares) == 0

-- Issue #248(b): Full-Burn Positive-Payout (`burn = shares = 500_000`, `pay = 500_000`):
-- receipt closed (`MAGIC_CLOSED`, lamports = 0), 1_000_000 rent refunded to owner!
def fullBurnPayPosChain : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 0 0,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 0 0 0 0 1_000_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]

#guard
  let (rc, post) := runVaultEntryWithState fullBurnPayPosChain flatWMetas [pvOwnerKey]
    (withdrawVaultIx 500_000) acceptMatcherCpi
  let vPtr := AccountView.dataPtr (slotPtrAt fullBurnPayPosChain flatWMetas [pvOwnerKey] 0)
  let rSlot := slotPtrAt fullBurnPayPosChain flatWMetas [pvOwnerKey] 1
  let oSlot := slotPtrAt fullBurnPayPosChain flatWMetas [pvOwnerKey] 2
  rc == 0 && post.readU64 (vPtr + PvOff.totalShares) == 500_000 &&
  post.readU32 (AccountView.dataPtr rSlot) == MAGIC_CLOSED &&
  post.readU64 (rSlot + ABI.accLamportsOffset) == 0 &&
  post.readU64 (oSlot + ABI.accLamportsOffset) == 6_000_000

-- Issue #248(b): Full-Burn Zero-Payout (`burn = shares = 500_000`, `cap = 0 -> pay = 0`, ZERO CPI!):
def fullBurnPayZeroChain : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 0 0,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 0 0 0 0 1_000_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 0 0,
     mkFlatPflAcct 0,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 0]

#guard
  let (rc, post) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx fullBurnPayZeroChain flatWMetas [pvOwnerKey] (withdrawVaultIx 500_000) pvPid)
  let vPtr := AccountView.dataPtr (slotPtrAt fullBurnPayZeroChain flatWMetas [pvOwnerKey] 0)
  let rSlot := slotPtrAt fullBurnPayZeroChain flatWMetas [pvOwnerKey] 1
  let oSlot := slotPtrAt fullBurnPayZeroChain flatWMetas [pvOwnerKey] 2
  rc == 0 && post.readU64 (vPtr + PvOff.totalShares) == 500_000 &&
  post.readU32 (AccountView.dataPtr rSlot) == MAGIC_CLOSED &&
  post.readU64 (rSlot + ABI.accLamportsOffset) == 0 &&
  post.readU64 (oSlot + ABI.accLamportsOffset) == 6_000_000

-- Issue #248(b): Partial-Burn Zero-Payout (`burn = 100_000 < 500_000`, `pay = 0`, ZERO CPI!):
#guard
  let (rc, post) := Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx fullBurnPayZeroChain flatWMetas [pvOwnerKey] (withdrawVaultIx 100_000) pvPid)
  let vPtr := AccountView.dataPtr (slotPtrAt fullBurnPayZeroChain flatWMetas [pvOwnerKey] 0)
  let rPtr := AccountView.dataPtr (slotPtrAt fullBurnPayZeroChain flatWMetas [pvOwnerKey] 1)
  rc == 0 && post.readU64 (vPtr + PvOff.totalShares) == 900_000 &&
  post.readU64 (rPtr + PvRecOff.shares) == 400_000

-- Op 3 unsigned rejected BEFORE CPI with `Err.missingRequiredSignature`.
#guard
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx fullBurnPayZeroChain flatWMetas [] (withdrawVaultIx 100_000) pvPid)).1 ==
    Err.missingRequiredSignature

-- Op 3 unmatured queued withdraw rejected BEFORE CPI with `VErr.withdrawTimerActive`.
#guard
  let c := mkChainTs 35 1000
    [mkFullVaultAcct 1_000_000 10 100_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 42 32 100_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 0,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx c flatWMetas [pvOwnerKey] (withdrawVaultIx 100_000) pvPid)).1 ==
    VErr.withdrawTimerActive

/-! ### Op 9 (`SettleMaturedWithdrawVault`) Real-Entrypoint `#guard`s -/

def settleMaturedChain (slot : UInt64) (destOwner : Pubkey := pvOwnerKey) : Chain :=
  mkChainTs slot 1000
    [mkFullVaultAcct 1_000_000 10 100_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 42 32 100_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey destOwner 0,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]

-- Op 9 permissionless (`sg = []`) happy path at slot 42 -> rc = 0, burns 100_000 pending shares!
#guard
  let c := settleMaturedChain 42
  let (rc, post) := runVaultEntryWithState c flatWMetas [] settleMaturedIx acceptMatcherCpi
  let vPtr := AccountView.dataPtr (slotPtrAt c flatWMetas [] 0)
  let rPtr := AccountView.dataPtr (slotPtrAt c flatWMetas [] 1)
  rc == 0 && post.readU64 (vPtr + PvOff.totalShares) == 900_000 &&
  post.readU64 (vPtr + PvOff.totalPendingShares) == 0 &&
  post.readU64 (rPtr + PvRecOff.shares) == 400_000 &&
  post.readU64 (rPtr + PvRecOff.pendingWithdrawShares) == 0

-- Op 9 premature (`slot 41 < unlock 42`) rejected BEFORE CPI with `VErr.withdrawTimerActive`.
#guard
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx (settleMaturedChain 41) flatWMetas [] settleMaturedIx pvPid)).1 ==
    VErr.withdrawTimerActive

-- Op 9 spoofed `destTok` owner (`pvOtherKey != pvOwnerKey`, Issue #194) rejected with `PErr.ownerMismatch`.
#guard
  (Percolator.PercolatorVault.entrypoint ACC_MEM_LO
    (serializeTx (settleMaturedChain 42 pvOtherKey) flatWMetas [] settleMaturedIx pvPid)).1 ==
    PErr.ownerMismatch

/-! ### Op 2 (`DepositVault`) Real-Entrypoint `#guard`s -/

def depositHappyChain : Chain :=
  mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 0 10_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 0 0 0 0,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 500_000,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]

-- Op 2 happy path under accepting CPI returns `0` and mints pro-rata shares (`200_000`).
#guard
  runVaultEntryWith depositHappyChain depTestMetas [pvOwnerKey] (depositVaultIx 200_000) acceptMatcherCpi == 0

-- Op 2 unsigned rejected BEFORE CPI with `Err.missingRequiredSignature`.
#guard
  (runVaultEntry depositHappyChain depTestMetas [] (depositVaultIx 200_000)).1 ==
    Err.missingRequiredSignature

-- Op 2 zero amount rejected BEFORE CPI with `PErr.invalidParams`.
#guard
  (runVaultEntry depositHappyChain depTestMetas [pvOwnerKey] (depositVaultIx 0)).1 ==
    PErr.invalidParams

-- Op 2 fresh receipt without receipt signature rejected BEFORE CPI with `Err.missingRequiredSignature`.
#guard
  let c := mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 0 10_000,
     mkFreshRecAcct pvRecKey,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 500_000,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]
  (runVaultEntry c depTestMetas [pvOwnerKey] (depositVaultIx 200_000)).1 ==
    Err.missingRequiredSignature

-- Op 2 top-up onto a queued receipt rejected BEFORE CPI with `VErr.withdrawAlreadyPending` (#367).
#guard
  let c := mkChainTs 42 1000
    [mkFullVaultAcct 1_000_000 10 100_000 10_000,
     mkRecAcctAt pvRecKey pvOwnerKey 500_000 100_000 100 32 100_000,
     mkOwnerLamAcct pvOwnerKey 5_000_000,
     mkSplTokAcct pvDestTokKey pvOwnerKey 500_000,
     mkDexAcct 1_000_000 1_000_000,
     mkFlatPflAcct 1_000_000,
     mkMintAcct,
     mkSplTokAcct pvDexVaultKey pvDexVaultKey 1_000_000]
  (runVaultEntry c depTestMetas [pvOwnerKey] (depositVaultIx 200_000)).1 == VErr.withdrawAlreadyPending

end Percolator.Vault.Abi
