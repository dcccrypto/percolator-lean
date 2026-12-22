import Percolator.Vault.Audit.Vault

/-!
# Percolator.Vault.Audit.VaultCpi

Standalone user-facing audit promises stated directly over the REAL compiled
`Percolator.PercolatorVault.dispatch` for the Half 2 CPI opcodes (`Op 2 DepositVault`,
`Op 3 WithdrawVault`, `Op 9 SettleMaturedWithdrawVault`, plus standalone zero-CPI `#248`
full-burn & partial `pay = 0` witnesses), paired 1-to-1 with concrete outer-existential (`∃`)
non-vacuity witnesses.

Cross-program (`PercolatorVault × PercolatorCore × SPL Token`) forward exit-liveness theorems
and multi-program witnesses live in `Percolator/Vault/CrossAudit.lean` so `Percolator/Vault/Audit/`
has **ZERO** direct or transitive import of `Percolator.Core` (Issue `#247` / `#253`).

ZERO imports from `Verify/`, `Proofs/`, `CPI`, `QueryByte`, or `Percolator.Core`.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the transaction slot `c.slot`.
- **`CoreAndSplCpi`:** Ops 2, 3, 9 invoke Core and SPL Token via Agave CPI. Backward pre-CPI
  isolation/rejection promises here quantify over ANY `cpiH : VerifyCpiHandler`, while concrete linked
  `Percolator.Core.dispatch` + classic SPL Token forward settlement promises & witnesses are
  audited in `Percolator/Vault/CrossAudit.lean`.
-/
namespace Percolator.Vault.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

/-! ### Direct Execution Wrappers (REAL `PercolatorVault.dispatch`) -/

/-- Execute REAL `Percolator.PercolatorVault.dispatch` with an explicit CPI handler
    and linked-callee allowlist. -/
abbrev vaultDispatchFull (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : SvmStep Unit :=
  Percolator.PercolatorVault.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH, linkedCalleeProgs := linked }

/-- Post-transaction `Chain` under REAL `Percolator.PercolatorVault.dispatch` with an
    explicit CPI handler and linked-callee allowlist. -/
abbrev runVaultFull (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : Chain :=
  executeChainTxn c pid
    (fun ptr s => Percolator.PercolatorVault.dispatch ptr
      { s with cpiHandler := cpiH, linkedCalleeProgs := linked })
    ms sg ix

/-- Whether REAL `Percolator.PercolatorVault.dispatch` succeeded under `(cpiH, linked)`. -/
abbrev vaultFullOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler)
    (linked : List (List UInt8)) : Bool :=
  Contract.succeeded (vaultDispatchFull c pid ms sg ix cpiH linked)

/-! ### Additional Byte-Decoded Views (`Vault` config, `SPL Token`, `Leg`) -/

def readVaultDex (b : ByteArray) : Pubkey := byteArrayReadPubkey b PvOff.dex.toNat
def readVaultLockup (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.lockupSlots.toNat
def readVaultDepositCap (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.depositCap.toNat
def readVaultMinDeposit (b : ByteArray) : UInt64 := byteArrayReadU64 b PvOff.minDeposit.toNat
def readVaultFeeTok (b : ByteArray) : Pubkey := byteArrayReadPubkey b PvOff.vaultFeeTok.toNat

def readSplMint (b : ByteArray) : Pubkey := byteArrayReadPubkey b 0
def readSplOwner (b : ByteArray) : Pubkey := byteArrayReadPubkey b 32
def readSplAmount (b : ByteArray) : UInt64 := byteArrayReadU64 b 64
def readSplState (b : ByteArray) : UInt8 := byteArrayRead b 108

def readLegAt (b : ByteArray) (idx : Nat) : Leg :=
  Leg.readBytes (sliceBytes b (PflOff.headerSize.toNat + idx * PflOff.legStride.toNat) Leg.size.toNat)

/-! ### Instruction Builders & Account-Meta Helpers -/

def depositVaultIx (amount : UInt64) : ByteArray :=
  ⟨#[2] ++ (u64ToLeBytes amount).toArray⟩

def depositVaultMinIx (amount minSharesOut : UInt64) : ByteArray :=
  ⟨#[2] ++ (u64ToLeBytes amount).toArray ++ (u64ToLeBytes minSharesOut).toArray⟩

def withdrawVaultIx (burnShares : UInt64) : ByteArray :=
  ⟨#[3] ++ (u64ToLeBytes burnShares).toArray⟩

def settleMaturedIx : ByteArray := ⟨#[9]⟩

def coreRefreshLegIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

def coreRefreshLegMetas (dex mkt pfl : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

def withdrawVaultMetas (vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault
    tokProg percProg : Pubkey) (trail : List Pubkey := []) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, true⟩, ⟨destTok, true⟩, ⟨dex, true⟩,
   ⟨vaultPfl, true⟩, ⟨vaultAuthPda, false⟩, ⟨mint, false⟩, ⟨dexVault, true⟩,
   ⟨tokProg, false⟩, ⟨percProg, false⟩] ++ trail.map (fun k => ⟨k, false⟩)

def depositVaultMetas (vault receipt depositor depTok dex vaultPfl mint dexVault
    tokProg percProg : Pubkey) (trail : List Pubkey := []) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨depositor, false⟩, ⟨depTok, true⟩, ⟨dex, true⟩,
   ⟨vaultPfl, true⟩, ⟨mint, false⟩, ⟨dexVault, true⟩, ⟨tokProg, false⟩, ⟨percProg, false⟩] ++
    trail.map (fun k => ⟨k, false⟩)

/-! ### Promise 9: `WithdrawVault` Settlement Summary (Partial, Full-Burn, Pay=0) -/

/-- Exact decrement applied to `vault.totalPendingShares` when burning `burn` shares against a
    receipt with `pending` queued withdrawal shares (`min(burn, pending)`). -/
def withdrawPendDec (pending burn : UInt64) : UInt64 :=
  if burn ≥ pending then pending else burn

/-- Proportional exit-cap consumption for a partial burn consuming part of a queued withdrawal
    (`0 < pending && burn < pending`). -/
def withdrawUsedCap (pending burn exitCap : UInt64) : UInt64 :=
  if 0 < pending && burn < pending then
    UInt64.ofNat (burn.toNat * exitCap.toNat / pending.toNat)
  else 0

/-- Observable post-state effects of a paying `WithdrawVault` (Op 3) or `SettleMaturedWithdrawVault`
    (Op 9) settlement on REAL `Percolator.PercolatorVault.dispatch`: vault `totalShares` &
    `totalPendingShares` debited, receipt shares & queue/cap fields updated (clearing queue when
    drained or subtracting residual pending shares & proportional `exitCapPayout`) with `owner`
    untouched on partial burn (or receipt closed & rent refunded to `owner` on full burn), Core
    DEX & portfolio capital debited by `pay`, SPL tokens transferred `dexVault -> destTok` by
    `pay`, and all third-party non-target accounts untouched. -/
def WithdrawPayEffects (c c' : Chain) (vault receipt owner destTok dex pfl dexVault : Pubkey)
    (burn pay : UInt64) (isFull : Bool) : Prop :=
  let v0 := readVault (c.acctOrEmpty vault).data
  let v1 := readVault (c'.acctOrEmpty vault).data
  let r0 := readReceipt (c.acctOrEmpty receipt).data
  let r1 := readReceipt (c'.acctOrEmpty receipt).data
  let d0 := Dex.readBytes (c.acctOrEmpty dex).data
  let d1 := Dex.readBytes (c'.acctOrEmpty dex).data
  let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl).data
  let p1 := PortfolioHeader.readBytes (c'.acctOrEmpty pfl).data
  v1.totalShares = v0.totalShares - burn ∧
  v1.totalPendingShares = v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares burn ∧
  (if isFull then
    c'.accts receipt = none ∧
    (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports
  else
    r1.shares = r0.shares - burn ∧
    r1.pendingWithdrawShares =
      (if burn ≥ r0.pendingWithdrawShares then 0 else r0.pendingWithdrawShares - burn) ∧
    r1.withdrawRequestSlot =
      pvQueueSlotAfter r0.pendingWithdrawShares burn r0.withdrawRequestSlot ∧
    r1.withdrawUnlockSlot =
      pvQueueSlotAfter r0.pendingWithdrawShares burn r0.withdrawUnlockSlot ∧
    r1.exitCapPayout =
      pvQueueCapAfter r0.pendingWithdrawShares burn r0.exitCapPayout
        (withdrawUsedCap r0.pendingWithdrawShares burn r0.exitCapPayout) ∧
    (c'.acctOrEmpty receipt).lamports = (c.acctOrEmpty receipt).lamports ∧
    c'.accts owner = c.accts owner) ∧
  d1.totalCapital = d0.totalCapital - pay ∧
  d1.vaultBalance = d0.vaultBalance - pay ∧
  p1.capital = p0.capital - pay ∧
  readSplAmount (c'.acctOrEmpty dexVault).data = readSplAmount (c.acctOrEmpty dexVault).data - pay ∧
  readSplAmount (c'.acctOrEmpty destTok).data = readSplAmount (c.acctOrEmpty destTok).data + pay ∧
  (∀ k, k ≠ vault → k ≠ receipt → k ≠ owner → k ≠ destTok →
    k ≠ dex → k ≠ pfl → k ≠ dexVault → c'.accts k = c.accts k)

/-- Observable post-state effects of a zero-payout (`pay = 0`) `WithdrawVault` (Op 3) or
    `SettleMaturedWithdrawVault` (Op 9) on REAL `Percolator.PercolatorVault.dispatch` (ZERO CPI
    invoked!): vault `totalShares` & `totalPendingShares` debited, receipt shares & queue/cap
    fields updated with `owner` untouched (partial) or closed/reaped with lamport refund to
    `owner` (full burn), and every other account on chain bit-for-bit unchanged. -/
def WithdrawZeroEffects (c c' : Chain) (vault receipt owner : Pubkey)
    (burn : UInt64) (isFull : Bool) : Prop :=
  let v0 := readVault (c.acctOrEmpty vault).data
  let v1 := readVault (c'.acctOrEmpty vault).data
  let r0 := readReceipt (c.acctOrEmpty receipt).data
  let r1 := readReceipt (c'.acctOrEmpty receipt).data
  v1.totalShares = v0.totalShares - burn ∧
  v1.totalPendingShares = v0.totalPendingShares - withdrawPendDec r0.pendingWithdrawShares burn ∧
  (if isFull then
    c'.accts receipt = none ∧
    (c'.acctOrEmpty owner).lamports =
      (c.acctOrEmpty owner).lamports + (c.acctOrEmpty receipt).lamports
  else
    r1.shares = r0.shares - burn ∧
    r1.pendingWithdrawShares =
      (if burn ≥ r0.pendingWithdrawShares then 0 else r0.pendingWithdrawShares - burn) ∧
    r1.withdrawRequestSlot =
      pvQueueSlotAfter r0.pendingWithdrawShares burn r0.withdrawRequestSlot ∧
    r1.withdrawUnlockSlot =
      pvQueueSlotAfter r0.pendingWithdrawShares burn r0.withdrawUnlockSlot ∧
    r1.exitCapPayout =
      pvQueueCapAfter r0.pendingWithdrawShares burn r0.exitCapPayout
        (withdrawUsedCap r0.pendingWithdrawShares burn r0.exitCapPayout) ∧
    c'.accts owner = c.accts owner) ∧
  (∀ k, k ≠ vault → k ≠ receipt → k ≠ owner → c'.accts k = c.accts k)

/-- **Op 3 (`WithdrawVault`) Backward Safety & Queued-Exit Gate:**
    Under ANY CPI handler `cpiH`, any passing Op 3 on REAL `Percolator.PercolatorVault.dispatch`
    enforces:
    - `owner ∈ sg`, writable distinct `vault`/`receipt`/`owner`,
    - pinned `vault`/`receipt`/`dex`/`vaultPfl`/`percProg` and valid SPL/Token-2022 program,
    - `0 < burn ≤ receipt.shares ≤ vault.totalShares`, `vault.totalShares - burn ≥ DEAD_PV_SHARES`,
    - lockup elapsed (`c.slot ≥ lastDepositSlot + lockupSlots`),
    - queued-exit gate when `withdrawDelaySlots > 0`:
      `0 < pendingWithdrawShares ∧ burn ≤ pendingWithdrawShares ∧ withdrawUnlockSlot ≤ c.slot`,
    - and non-overflowing realized equity (`capital + totalLockedMm < 2 ^ 64`). -/
def WithdrawVaultSafetyAndExitGate : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      let burn := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data
      9 ≤ ix.size ∧
      owner.key ∈ sg ∧
      vault.isWritable = true ∧ receipt.isWritable = true ∧ owner.isWritable = true ∧
      vault.key ≠ receipt.key ∧ receipt.key ≠ owner.key ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ r0.magic = MAGIC_PVREC ∧
      r0.vault = vault.key ∧ r0.owner = owner.key ∧
      vaultPfl.key = v0.vaultPortfolio ∧ percProg.key = v0.percProg ∧
      dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
      (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
      0 < burn ∧ burn ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      DEAD_PV_SHARES ≤ v0.totalShares - burn ∧
      r0.lastDepositSlot.toNat + (readVaultLockup (c.acctOrEmpty vault.key).data).toNat ≤ c.slot.toNat ∧
      (v0.withdrawDelaySlots = 0 ∨
        (0 < r0.pendingWithdrawShares ∧ burn ≤ r0.pendingWithdrawShares ∧
          r0.withdrawUnlockSlot ≤ c.slot)) ∧
      p0.capital.toNat + p0.totalLockedMm.toNat < 2 ^ 64

/-- **Op 3 (`WithdrawVault`) Rejection of Unauthorized, Unmatured, or Invalid-Burn Calls:**
    Under ANY CPI handler `cpiH`, Op 3 aborts BEFORE CPI (`t.cpiTrace = []`) whenever
    `owner ∉ sg`, `burn == 0`, `burn > receipt.shares`, `vault.totalShares - burn < DEAD_PV_SHARES`,
    or (`withdrawDelaySlots > 0` and the receipt has no matured queued request covering `burn`). -/
def WithdrawVaultRejectsUnauthorizedOrUnmatured : Prop :=
  ∀ c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest
    let v0 := readVault (c.acctOrEmpty vault.key).data
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 3 →
    (owner.key ∉ sg ∨
      (9 ≤ ix.size ∧
        (byteArrayReadU64 ix 1 = 0 ∨
          r0.shares < byteArrayReadU64 ix 1 ∨
          v0.totalShares - byteArrayReadU64 ix 1 < DEAD_PV_SHARES ∨
          (0 < v0.withdrawDelaySlots ∧
            (r0.pendingWithdrawShares = 0 ∨
              r0.pendingWithdrawShares < byteArrayReadU64 ix 1 ∨
              c.slot < r0.withdrawUnlockSlot))))) →
    (∃ e t, vaultDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 10 (`#248`): Standalone Zero-CPI Settlement Witnesses (`pay = 0`, Full & Partial Burn) -/

/-- **Issue #248(b) — Full-Burn Zero-Payout Settlement (`burn = shares`, `pay = 0`) NV:**
    Instantiates full-burn Op 3 (`burn = receipt.shares`, `pay = 0`) directly on REAL
    `PercolatorVault.dispatch` with empty CPI trace (`post.cpiTrace = []`): closes & reaps
    `receipt`, refunds rent to `owner`, debits `vault.totalShares`, and leaves all other
    accounts untouched. -/
def WithdrawVaultFullBurnPayZeroNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn post,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    burn = (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    0 < burn ∧
    0 < (c.acctOrEmpty receipt).lamports ∧
    Percolator.PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wMs [owner] wIx pid) = .ok () post ∧
    post.cpiTrace = [] ∧
    vaultOk c pid wMs [owner] wIx = true ∧
    WithdrawZeroEffects c (runVault c pid wMs [owner] wIx) vault receipt owner burn true

/-- **Issue #248(b) — Partial-Burn Zero-Payout Settlement (`burn < shares`, `pay = 0`) NV:**
    Instantiates partial-burn Op 3 (`0 < burn < receipt.shares`, `pay = 0`) directly on REAL
    `PercolatorVault.dispatch` with empty CPI trace (`post.cpiTrace = []`): debits shares
    cleanly while preserving `owner` and every non-target account. -/
def WithdrawVaultPartialPayZeroNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn post,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    0 < burn ∧ burn < (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    Percolator.PercolatorVault.dispatch ACC_MEM_LO (serializeTx c wMs [owner] wIx pid) = .ok () post ∧
    post.cpiTrace = [] ∧
    vaultOk c pid wMs [owner] wIx = true ∧
    WithdrawZeroEffects c (runVault c pid wMs [owner] wIx) vault receipt owner burn false

/-! ### Promise 11: `SettleMaturedWithdrawVault` Permissionless Guard & Recipient Pinning (Op 9) -/

/-- Pre-CPI isolation, maturity, and recipient-pinning invariant enforced by Op 9
    (`SettleMaturedWithdrawVault`, Issue #194):
    - NO signer required (`owner` does NOT sign — permissionless settlement crank),
    - `vault`, `receipt`, `owner` writable with `receipt ≠ owner`,
    - valid SPL/Token-2022 program and pinned `vault`/`receipt`/`dex`/`percProg`,
    - `destTok` is an initialized SPL/Token-2022 account pinned to `receipt.owner` (never
      redirected to caller!) and to `dex.quoteMint`,
    - lockup elapsed (`lastDepositSlot + lockupSlots ≤ c.slot`),
    - `0 < receipt.pendingWithdrawShares`, `receipt.withdrawUnlockSlot ≤ c.slot` (matured!),
    - `receipt.pendingWithdrawShares ≤ vault.totalPendingShares`,
    - and `vaultPfl` has exact `PflOff.size`. -/
def SettleMaturedChecks (c : Chain) (pid : Pubkey)
    (vault receipt owner destTok dex vaultPfl tokProg percProg : TxAccMeta) : Prop :=
  let vA := c.acctOrEmpty vault.key
  let rA := c.acctOrEmpty receipt.key
  let dtA := c.acctOrEmpty destTok.key
  let dA := c.acctOrEmpty dex.key
  let v := readVault vA.data
  let r := readReceipt rA.data
  let d := Dex.readBytes dA.data
  vault.isWritable = true ∧ receipt.isWritable = true ∧ owner.isWritable = true ∧
  receipt.key ≠ owner.key ∧
  vA.owner = pid ∧ UInt64.ofNat vA.data.size = PvOff.size ∧ v.magic = MAGIC_PVAULT ∧
  percProg.key = v.percProg ∧ dex.key = readVaultDex vA.data ∧
  (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
  rA.owner = pid ∧ UInt64.ofNat rA.data.size = PvRecOff.size ∧
  r.magic = MAGIC_PVREC ∧ r.vault = vault.key ∧ r.owner = owner.key ∧
  (dtA.owner = splTokenProgId ∨ dtA.owner = splToken2022ProgId) ∧
  165 ≤ dtA.data.size ∧ readSplState dtA.data = 1 ∧
  readSplOwner dtA.data = r.owner ∧
  UInt64.ofNat dA.data.size = DexOff.size ∧
  readSplMint dtA.data = d.quoteMint ∧
  r.lastDepositSlot.toNat + (readVaultLockup vA.data).toNat ≤ c.slot.toNat ∧
  0 < r.pendingWithdrawShares ∧
  r.withdrawUnlockSlot ≤ c.slot ∧
  r.pendingWithdrawShares ≤ v.totalPendingShares ∧
  UInt64.ofNat (c.acctOrEmpty vaultPfl.key).data.size = PflOff.size

/-- Any passing Op 9 (`SettleMaturedWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch`
    under ANY CPI handler `cpiH` satisfied `SettleMaturedChecks`. -/
def SettleMaturedWithdrawGuard : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 9 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
        mint :: dexVault :: tokProg :: percProg :: rest ∧
      SettleMaturedChecks c pid vault receipt owner destTok dex vaultPfl tokProg percProg

/-- Under ANY CPI handler `cpiH`, Op 9 (`SettleMaturedWithdrawVault`) rejects BEFORE CPI whenever
    there is no pending withdrawal (`pendingWithdrawShares = 0`), the withdrawal timer has not
    matured (`c.slot < withdrawUnlockSlot`), or `destTok` is not owned by `receipt.owner`. -/
def SettleMaturedWithdrawRejectsPrematureOrSpoofed : Prop :=
  ∀ c pid vault receipt owner destTok dex vaultPfl vaultAuthPda mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: owner :: destTok :: dex :: vaultPfl :: vaultAuthPda ::
      mint :: dexVault :: tokProg :: percProg :: rest
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    let dt0 := (c.acctOrEmpty destTok.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 9 →
    (r0.pendingWithdrawShares = 0 ∨
      c.slot < r0.withdrawUnlockSlot ∨
      readSplOwner dt0 ≠ r0.owner) →
    (∃ e t, vaultDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 12: `DepositVault` Auth, Caps, Non-Dilutive Minting & Rejection (Op 2) -/

/-- Any passing Op 2 (`DepositVault`) on REAL `Percolator.PercolatorVault.dispatch` under ANY
    CPI handler `cpiH` enforces:
    - `(ix.size = 9 ∨ 17 ≤ ix.size)` and `0 < amount`,
    - `depositor ∈ sg`, `vault` & `receipt` writable, pinned `vault`/`dex`/`percProg`,
    - valid SPL/Token-2022 program,
    - `receipt` owned by `pid` with exact `PvRecOff.size`,
    - fresh receipt requires `receipt ∈ sg`, existing receipt is pinned to `(vault, depositor)`. -/
def DepositVaultSafetyAndAuth : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg rest,
      ms = vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
        tokProg :: percProg :: rest ∧
      let amount := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      (ix.size = 9 ∨ 17 ≤ ix.size) ∧
      depositor.key ∈ sg ∧
      vault.isWritable = true ∧ receipt.isWritable = true ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      percProg.key = v0.percProg ∧
      dex.key = readVaultDex (c.acctOrEmpty vault.key).data ∧
      (tokProg.key = splTokenProgId ∨ tokProg.key = splToken2022ProgId) ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧
      UInt64.ofNat (c.acctOrEmpty receipt.key).data.size = PvRecOff.size ∧
      ((r0.magic = 0 ∧ receipt.key ∈ sg) ∨
        (r0.magic = MAGIC_PVREC ∧ r0.vault = vault.key ∧ r0.owner = depositor.key)) ∧
      0 < amount

/-- Under ANY CPI handler `cpiH`, Op 2 (`DepositVault`) rejects BEFORE CPI whenever
    `depositor ∉ sg`, `amount == 0`, or a fresh receipt (`magic == 0`) is unsigned. -/
def DepositVaultRejectsUnsignedOrZero : Prop :=
  ∀ c pid vault receipt depositor depTok dex vaultPfl mint dexVault tokProg percProg
      rest sg ix cpiH,
    let ms := vault :: receipt :: depositor :: depTok :: dex :: vaultPfl :: mint :: dexVault ::
      tokProg :: percProg :: rest
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    (depositor.key ∉ sg ∨
      ((ix.size = 9 ∨ 17 ≤ ix.size) ∧ byteArrayReadU64 ix 1 = 0) ∨
      (r0.magic = 0 ∧ receipt.key ∉ sg)) →
    (∃ e, vaultDispatchWith c pid ms sg ix cpiH =
      .err e { serializeTx c ms sg ix pid with cpiHandler := cpiH }) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Paired Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses (Ops 2, 3, 9) -/

def WithdrawVaultSafetyAndExitGateNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid
      mkt ammCtx feed burn cpiH post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid [mkt, ammCtx, feed]
    let ix := withdrawVaultIx burn
    LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧ 0 < burn ∧
    vaultDispatchWith c pid ms [owner] ix cpiH = .ok () post

def WithdrawVaultRejectsUnauthorizedOrUnmaturedNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid burn cpiH e t post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := withdrawVaultIx burn
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [owner] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 3 ∧ 0 < burn ∧
    vaultDispatchWith c pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultDispatchWith c pid ms [owner] ix cpiH = .ok () post

def SettleMaturedWithdrawGuardNV : Prop :=
  ∃ c pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid cpiH post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := settleMaturedIx
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 9 ∧
    0 < (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares ∧
    (readReceipt (c.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ c.slot ∧
    readSplOwner (c.acctOrEmpty destTok).data = (readReceipt (c.acctOrEmpty receipt).data).owner ∧
    vaultDispatchWith c pid ms [] ix cpiH = .ok () post

def SettleMaturedWithdrawRejectsPrematureOrSpoofedNV : Prop :=
  ∃ cBad cGood pid vault receipt owner destTok dex pfl auth mint dexVault tokProg corePid
      cpiH e t post,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let ix := settleMaturedIx
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 9 ∧
    cBad.slot < (readReceipt (cBad.acctOrEmpty receipt).data).withdrawUnlockSlot ∧
    (readReceipt (cGood.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ cGood.slot ∧
    vaultDispatchWith cBad pid ms [] ix cpiH = .err e t ∧ t.cpiTrace = [] ∧
    vaultOk cBad pid ms [] ix = false ∧ (runVault cBad pid ms [] ix).accts = cBad.accts ∧
    vaultDispatchWith cGood pid ms [] ix cpiH = .ok () post

def DepositVaultSafetyAndAuthNV : Prop :=
  ∃ c pid vault receipt depositor depTok dex pfl mint dexVault tokProg corePid amount cpiH post,
    let ms := depositVaultMetas vault receipt depositor depTok dex pfl mint dexVault tokProg corePid
    let ix := depositVaultIx amount
    LocalTxSetup c ms [depositor] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amount ∧
    vaultDispatchWith c pid ms [depositor] ix cpiH = .ok () post

def DepositVaultRejectsUnsignedOrZeroNV : Prop :=
  ∃ c pid vault receipt depositor depTok dex pfl mint dexVault tokProg corePid amount cpiH e post,
    let ms := depositVaultMetas vault receipt depositor depTok dex pfl mint dexVault tokProg corePid
    let ix := depositVaultIx amount
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [depositor] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amount ∧
    vaultDispatchWith c pid ms [] ix cpiH =
      .err e { serializeTx c ms [] ix pid with cpiHandler := cpiH } ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultDispatchWith c pid ms [depositor] ix cpiH = .ok () post

/-! ### Standalone Half 2a Bundle (Ops 2, 3, 9 + Standalone `#248` Zero-CPI Witnesses) -/

def VaultCpi2aPromises : Prop :=
  WithdrawVaultSafetyAndExitGate ∧ WithdrawVaultRejectsUnauthorizedOrUnmatured ∧
  SettleMaturedWithdrawGuard ∧ SettleMaturedWithdrawRejectsPrematureOrSpoofed ∧
  DepositVaultSafetyAndAuth ∧ DepositVaultRejectsUnsignedOrZero ∧
  WithdrawVaultSafetyAndExitGateNV ∧ WithdrawVaultRejectsUnauthorizedOrUnmaturedNV ∧
  SettleMaturedWithdrawGuardNV ∧ SettleMaturedWithdrawRejectsPrematureOrSpoofedNV ∧
  DepositVaultSafetyAndAuthNV ∧ DepositVaultRejectsUnsignedOrZeroNV ∧
  WithdrawVaultFullBurnPayZeroNV ∧ WithdrawVaultPartialPayZeroNV

end Percolator.Vault.Audit
