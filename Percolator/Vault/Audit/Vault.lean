import Percolator.PercolatorVault
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Vault.Audit.Vault

User-facing audit promises stated directly over the REAL compiled
`Percolator.PercolatorVault.dispatch` for the Half 1 delayed-withdrawal queue and
AMM-exit-control opcodes, paired 1-to-1 with concrete outer-existential (`∃`)
non-vacuity witnesses:
- Op 5 (`RequestWithdrawVault`): queue withdrawal shares, snapshot exit cap, accrue share-slots.
- Op 6 (`CancelWithdrawVault`): cancel queued withdrawal, decrement `totalPendingShares`, reset `startSlot`.
- Op 7 (`RequestVaultAmmExit`): 5-account isolation + genuine liquidity-shortfall gate before AMM exit CPI.
- Op 8 (`CancelVaultAmmExit`): 5-account isolation + zero-pending-shares gate (Issue #189) before AMM cancel CPI.

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the transaction slot `c.slot`.
- **`MatcherCpi` (Ops 7 & 8 only):** Ops 7 & 8 hand off a 1-byte PDA-signed CPI (`op 3` / `op 4`)
  to `vault.allowedMatcherProg` after all vault-side checks pass. Ops 7 & 8 promises quantify over
  an arbitrary CPI handler `cpiH : VerifyCpiHandler` so vault-side guards and pre-CPI rejections
  hold regardless of matcher runtime behavior.
-/
namespace Percolator.Vault.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault

/-! ### Direct Execution Wrappers on REAL `Percolator.PercolatorVault.dispatch` -/

abbrev runVault (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.PercolatorVault.dispatch ms sg ix

abbrev vaultOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.PercolatorVault.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev vaultDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.PercolatorVault.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

abbrev VaultLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

/-! ### Decoded `PercolatorVault` (304 B) & `VaultReceipt` (152 B) Views -/

/-- Decoded fields of a `PercolatorVault` account (`PvOff`, 304 bytes). -/
structure VaultView where
  magic              : UInt32
  pdaBump            : UInt8
  percProg           : Pubkey
  vaultPortfolio     : Pubkey
  totalShares        : UInt64
  allowedMatcherProg : Pubkey
  withdrawDelaySlots : UInt64
  totalPendingShares : UInt64
  deriving DecidableEq, Repr

def readVault (b : ByteArray) : VaultView where
  magic              := byteArrayReadU32 b PvOff.magic.toNat
  pdaBump            := byteArrayRead b PvOff.pdaBump.toNat
  percProg           := byteArrayReadPubkey b PvOff.percProg.toNat
  vaultPortfolio     := byteArrayReadPubkey b PvOff.vaultPortfolio.toNat
  totalShares        := byteArrayReadU64 b PvOff.totalShares.toNat
  allowedMatcherProg := byteArrayReadPubkey b PvOff.allowedMatcherProg.toNat
  withdrawDelaySlots := byteArrayReadU64 b PvOff.withdrawDelaySlots.toNat
  totalPendingShares := byteArrayReadU64 b PvOff.totalPendingShares.toNat

/-- Decoded fields of a `VaultReceipt` account (`PvRecOff`, 152 bytes). -/
structure ReceiptView where
  magic                 : UInt32
  vault                 : Pubkey
  owner                 : Pubkey
  shares                : UInt64
  lastDepositSlot       : UInt64
  pendingWithdrawShares : UInt64
  withdrawUnlockSlot    : UInt64
  startSlot             : UInt64
  withdrawRequestSlot   : UInt64
  exitCapPayout         : UInt64
  minShares             : UInt64
  cumShareSlots         : UInt64
  lastAccrualSlot       : UInt64
  deriving DecidableEq, Repr

def readReceipt (b : ByteArray) : ReceiptView where
  magic                 := byteArrayReadU32 b PvRecOff.magic.toNat
  vault                 := byteArrayReadPubkey b PvRecOff.vault.toNat
  owner                 := byteArrayReadPubkey b PvRecOff.owner.toNat
  shares                := byteArrayReadU64 b PvRecOff.shares.toNat
  lastDepositSlot       := byteArrayReadU64 b PvRecOff.lastDepositSlot.toNat
  pendingWithdrawShares := byteArrayReadU64 b PvRecOff.pendingWithdrawShares.toNat
  withdrawUnlockSlot    := byteArrayReadU64 b PvRecOff.withdrawUnlockSlot.toNat
  startSlot             := byteArrayReadU64 b PvRecOff.startSlot.toNat
  withdrawRequestSlot   := byteArrayReadU64 b PvRecOff.withdrawRequestSlot.toNat
  exitCapPayout         := byteArrayReadU64 b PvRecOff.exitCapPayout.toNat
  minShares             := byteArrayReadU64 b PvRecOff.minShares.toNat
  cumShareSlots         := byteArrayReadU64 b PvRecOff.cumShareSlots.toNat
  lastAccrualSlot       := byteArrayReadU64 b PvRecOff.lastAccrualSlot.toNat

/-! ### Pure Bookkeeping & Account-List Helpers -/

def realizedEquity (p : PortfolioHeader) : UInt64 :=
  p.capital + p.totalLockedMm

def accrueReceipt (r : ReceiptView) (slot : UInt64) : ReceiptView :=
  let active := if r.shares ≥ r.pendingWithdrawShares then r.shares - r.pendingWithdrawShares else 0
  let dt := if slot > r.lastAccrualSlot then slot - r.lastAccrualSlot else 0
  { r with
    cumShareSlots   := PercolatorVault.satAdd64 r.cumShareSlots (PercolatorVault.satMul64 active dt)
    lastAccrualSlot := slot }

def floorMulDivU64 (a b d : UInt64) : UInt64 :=
  if d = 0 then 0 else UInt64.ofNat (a.toNat * b.toNat / d.toNat)

def requestedReceipt (v : VaultView) (p : PortfolioHeader) (r : ReceiptView)
    (slot reqShares : UInt64) : ReceiptView :=
  let totCap := realizedEquity p
  let capPayout := if totCap = 0 then 0 else floorMulDivU64 reqShares totCap v.totalShares
  { accrueReceipt r slot with
    pendingWithdrawShares := reqShares
    withdrawRequestSlot   := slot
    withdrawUnlockSlot    := slot + v.withdrawDelaySlots
    exitCapPayout         := capPayout }

def cancelledReceipt (r : ReceiptView) (slot : UInt64) : ReceiptView :=
  { accrueReceipt r slot with
    pendingWithdrawShares := 0
    withdrawRequestSlot   := 0
    withdrawUnlockSlot    := 0
    exitCapPayout         := 0
    startSlot             := slot }

def requestWithdrawMetas (vault receipt owner vaultPfl percProg : Pubkey)
    (mkts : List Pubkey := []) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩, ⟨vaultPfl, false⟩, ⟨percProg, false⟩] ++
    mkts.map (fun m => ⟨m, false⟩)

def requestWithdrawIx (reqShares : UInt64) : ByteArray :=
  ⟨#[5] ++ (u64ToLeBytes reqShares).toArray⟩

def cancelWithdrawMetas (vault receipt owner : Pubkey) : List TxAccMeta :=
  [⟨vault, true⟩, ⟨receipt, true⟩, ⟨owner, false⟩]

def cancelWithdrawIx : ByteArray := ⟨#[6]⟩

def ammExitMetas (vault vaultPfl vaultAuthPda matcherProg ammCtx : Pubkey) : List TxAccMeta :=
  [⟨vault, false⟩, ⟨vaultPfl, false⟩, ⟨vaultAuthPda, false⟩, ⟨matcherProg, false⟩, ⟨ammCtx, true⟩]

def requestAmmExitIx : ByteArray := ⟨#[7]⟩

def cancelAmmExitIx : ByteArray := ⟨#[8]⟩

/-- 5-account isolation enforced by Ops 7 & 8 (`RequestVaultAmmExit`, `CancelVaultAmmExit`). -/
def AmmExitIsolation (c : Chain) (pid : Pubkey)
    (vault vaultPfl vaultAuthPda matcherProg ammCtx : TxAccMeta) : Prop :=
  let vA := c.acctOrEmpty vault.key
  let pA := c.acctOrEmpty vaultPfl.key
  let v := readVault vA.data
  let p := PortfolioHeader.readBytes pA.data
  vA.owner = pid ∧
  UInt64.ofNat vA.data.size = PvOff.size ∧
  v.magic = MAGIC_PVAULT ∧
  matcherProg.key = v.allowedMatcherProg ∧
  vaultPfl.key = v.vaultPortfolio ∧
  pA.owner = v.percProg ∧
  UInt64.ofNat pA.data.size = PflOff.size ∧
  p.magic = MAGIC_PORTFOLIO ∧
  p.owner = vaultAuthPda.key ∧
  (c.acctOrEmpty ammCtx.key).owner = v.allowedMatcherProg ∧
  ammCtx.isWritable = true

/-- Liquidity-shortfall predicate enforced by Op 7 (`RequestVaultAmmExit`) before any CPI. -/
def AmmExitLiquidityShortfall (v : VaultView) (p : PortfolioHeader) : Prop :=
  let totCap := realizedEquity p
  let pendVal := UInt64.ofNat (v.totalPendingShares.toNat * totCap.toNat / v.totalShares.toNat)
  let remEq := if totCap ≥ pendVal then totCap - pendVal else 0
  0 < v.totalShares ∧
  0 < v.totalPendingShares ∧
  v.totalPendingShares ≤ v.totalShares ∧
  p.capital.toNat + p.totalLockedMm.toNat < 2 ^ 64 ∧
  (pendVal > p.capital ∨ (p.totalIm > 0 ∧ p.totalIm > remEq / 5))

/-! ### Promise 1: `RequestWithdrawVault` Books, Auth & Liveness (Op 5) -/

/-- Op 5 (`RequestWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch`:
    1. **Forward liveness (flat portfolio):** For a valid bound vault, receipt, owner signer, and
       idle pinned portfolio with `0 < reqShares ≤ shares ≤ totalShares`, `totalShares - reqShares ≥
       DEAD_PV_SHARES`, `pendingWithdrawShares = 0`, and non-overflowing sums, Op 5 succeeds,
       increments `vault.totalPendingShares` by `reqShares`, updates `receipt` to `requestedReceipt`
       (accruing share-slots, setting `unlockSlot = c.slot + delay`, snapshotting `exitCapPayout`),
       and leaves all other accounts unchanged.
    2. **Backward soundness (any portfolio, flat or open):** Any passing Op 5 requires `owner ∈ sg`,
       distinct writable vault/receipt owned by `pid` with valid magics/cross-links, pinned portfolio
       owned by `percProg`, `0 < reqShares ≤ shares ≤ totalShares`, `DEAD_PV_SHARES` floor,
       `r0.pendingWithdrawShares = 0`, exact vault & receipt updates, and full non-interference. -/
def RequestWithdrawBooksAndAuth : Prop :=
  (∀ c pid vaultKey receiptKey ownerKey pflKey percKey reqShares vA rA pA,
    let ms := requestWithdrawMetas vaultKey receiptKey ownerKey pflKey percKey
    let ix := requestWithdrawIx reqShares
    let v0 := readVault vA.data
    let r0 := readReceipt rA.data
    let p0 := PortfolioHeader.readBytes pA.data
    LocalTxSetup c ms [ownerKey] ix pid → VaultLive c ms →
    c.accts vaultKey = some vA → vA.owner = pid → vA.data.size = PvOff.size.toNat →
    v0.magic = MAGIC_PVAULT →
    c.accts receiptKey = some rA → rA.owner = pid → rA.data.size = PvRecOff.size.toNat →
    r0.magic = MAGIC_PVREC → r0.vault = vaultKey → r0.owner = ownerKey →
    c.accts pflKey = some pA → v0.percProg = percKey → v0.vaultPortfolio = pflKey →
    pA.owner = percKey → pA.data.size = PflOff.size.toNat → p0.magic = MAGIC_PORTFOLIO →
    p0.capital.toNat + p0.totalLockedMm.toNat < 2 ^ 64 →
    (∀ j : Nat, j < MAX_LEGS.toNat →
      byteArrayRead pA.data
        (PflOff.headerSize + UInt64.ofNat j * PflOff.legStride + LegOff.active).toNat = 0) →
    0 < reqShares → reqShares ≤ r0.shares → r0.shares ≤ v0.totalShares →
    DEAD_PV_SHARES ≤ v0.totalShares - reqShares → r0.pendingWithdrawShares = 0 →
    c.slot.toNat + v0.withdrawDelaySlots.toNat < 2 ^ 64 →
    v0.totalPendingShares.toNat + reqShares.toNat < 2 ^ 64 →
    vaultOk c pid ms [ownerKey] ix = true ∧
    (∃ v' r',
      (runVault c pid ms [ownerKey] ix).accts vaultKey = some v' ∧
      readVault v'.data = { v0 with totalPendingShares := v0.totalPendingShares + reqShares } ∧
      (runVault c pid ms [ownerKey] ix).accts receiptKey = some r' ∧
      readReceipt r'.data = requestedReceipt v0 p0 r0 c.slot reqShares) ∧
    (∀ k, k ≠ vaultKey → k ≠ receiptKey →
      (runVault c pid ms [ownerKey] ix).accts k = c.accts k)) ∧
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    vaultOk c pid ms sg ix = true →
    ∃ vault receipt owner vaultPfl percProg rest v' r',
      ms = vault :: receipt :: owner :: vaultPfl :: percProg :: rest ∧
      let reqShares := byteArrayReadU64 ix 1
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data
      9 ≤ ix.size ∧
      vault.key ≠ receipt.key ∧ vault.isWritable = true ∧ receipt.isWritable = true ∧
      owner.key ∈ sg ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      percProg.key = v0.percProg ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ r0.magic = MAGIC_PVREC ∧
      r0.vault = vault.key ∧ r0.owner = owner.key ∧
      vaultPfl.key = v0.vaultPortfolio ∧
      (c.acctOrEmpty vaultPfl.key).owner = percProg.key ∧ p0.magic = MAGIC_PORTFOLIO ∧
      0 < reqShares ∧ reqShares ≤ r0.shares ∧ r0.shares ≤ v0.totalShares ∧
      DEAD_PV_SHARES ≤ v0.totalShares - reqShares ∧ r0.pendingWithdrawShares = 0 ∧
      c.slot.toNat + v0.withdrawDelaySlots.toNat < 2 ^ 64 ∧
      p0.capital.toNat + p0.totalLockedMm.toNat < 2 ^ 64 ∧
      v0.totalPendingShares.toNat + reqShares.toNat < 2 ^ 64 ∧
      (runVault c pid ms sg ix).accts vault.key = some v' ∧
      readVault v'.data = { v0 with totalPendingShares := v0.totalPendingShares + reqShares } ∧
      (runVault c pid ms sg ix).accts receipt.key = some r' ∧
      readReceipt r'.data = requestedReceipt v0 p0 r0 c.slot reqShares ∧
      (∀ k, k ≠ vault.key → k ≠ receipt.key → (runVault c pid ms sg ix).accts k = c.accts k))

/-! ### Promise 2: `RequestWithdrawVault` Rejects Unsigned / Duplicate / Out-of-Bounds Calls (Op 5) -/

def RequestWithdrawRejectsUnauthorizedOrInvalid : Prop :=
  ∀ c pid vault receipt owner vaultPfl percProg rest sg ix,
    let ms := vault :: receipt :: owner :: vaultPfl :: percProg :: rest
    let v0 := readVault (c.acctOrEmpty vault.key).data
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    (owner.key ∉ sg ∨
      r0.pendingWithdrawShares ≠ 0 ∨
      (9 ≤ ix.size ∧
        (byteArrayReadU64 ix 1 = 0 ∨
          r0.shares < byteArrayReadU64 ix 1 ∨
          v0.totalShares < r0.shares ∨
          v0.totalShares - byteArrayReadU64 ix 1 < DEAD_PV_SHARES))) →
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 3: `CancelWithdrawVault` Books, Auth & Unconditional Liveness (Op 6) -/

/-- Op 6 (`CancelWithdrawVault`) on REAL `Percolator.PercolatorVault.dispatch`:
    1. **Forward liveness:** For any bound vault, receipt, and owner signer whose vault pending total
       covers `r0.pendingWithdrawShares`, Op 6 unconditionally commits regardless of portfolio state,
       subtracts `r0.pendingWithdrawShares` from `vault.totalPendingShares`, clears the receipt's
       queued fields while restarting `startSlot := c.slot` and accruing share-slots, and leaves all
       other accounts unchanged.
    2. **Backward soundness:** Any passing Op 6 enforces `owner ∈ sg`, distinct writable vault and
       receipt owned by `pid` with valid magics/cross-links, `r0.pendingWithdrawShares ≤
       v0.totalPendingShares`, exact vault & receipt updates, and full non-interference. -/
def CancelWithdrawBooksAndAuth : Prop :=
  (∀ c pid vaultKey receiptKey ownerKey ix vA rA,
    let ms := cancelWithdrawMetas vaultKey receiptKey ownerKey
    let v0 := readVault vA.data
    let r0 := readReceipt rA.data
    LocalTxSetup c ms [ownerKey] ix pid → VaultLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 6 →
    c.accts vaultKey = some vA → vA.owner = pid → vA.data.size = PvOff.size.toNat →
    v0.magic = MAGIC_PVAULT →
    c.accts receiptKey = some rA → rA.owner = pid → rA.data.size = PvRecOff.size.toNat →
    r0.magic = MAGIC_PVREC → r0.vault = vaultKey → r0.owner = ownerKey →
    r0.pendingWithdrawShares ≤ v0.totalPendingShares →
    vaultOk c pid ms [ownerKey] ix = true ∧
    (∃ v' r',
      (runVault c pid ms [ownerKey] ix).accts vaultKey = some v' ∧
      readVault v'.data =
        { v0 with totalPendingShares := v0.totalPendingShares - r0.pendingWithdrawShares } ∧
      (runVault c pid ms [ownerKey] ix).accts receiptKey = some r' ∧
      readReceipt r'.data = cancelledReceipt r0 c.slot) ∧
    (∀ k, k ≠ vaultKey → k ≠ receiptKey →
      (runVault c pid ms [ownerKey] ix).accts k = c.accts k)) ∧
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 6 →
    vaultOk c pid ms sg ix = true →
    ∃ vault receipt owner rest v' r',
      ms = vault :: receipt :: owner :: rest ∧
      let v0 := readVault (c.acctOrEmpty vault.key).data
      let r0 := readReceipt (c.acctOrEmpty receipt.key).data
      vault.key ≠ receipt.key ∧ vault.isWritable = true ∧ receipt.isWritable = true ∧
      owner.key ∈ sg ∧
      (c.acctOrEmpty vault.key).owner = pid ∧ v0.magic = MAGIC_PVAULT ∧
      (c.acctOrEmpty receipt.key).owner = pid ∧ r0.magic = MAGIC_PVREC ∧
      r0.vault = vault.key ∧ r0.owner = owner.key ∧
      r0.pendingWithdrawShares ≤ v0.totalPendingShares ∧
      (runVault c pid ms sg ix).accts vault.key = some v' ∧
      readVault v'.data =
        { v0 with totalPendingShares := v0.totalPendingShares - r0.pendingWithdrawShares } ∧
      (runVault c pid ms sg ix).accts receipt.key = some r' ∧
      readReceipt r'.data = cancelledReceipt r0 c.slot ∧
      (∀ k, k ≠ vault.key → k ≠ receipt.key → (runVault c pid ms sg ix).accts k = c.accts k))

/-! ### Promise 4: `CancelWithdrawVault` Rejects Unsigned / Non-Owner Calls (Op 6) -/

def CancelWithdrawRejectsUnauthorized : Prop :=
  ∀ c pid vault receipt owner rest sg ix,
    let ms := vault :: receipt :: owner :: rest
    let r0 := readReceipt (c.acctOrEmpty receipt.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 6 →
    (owner.key ∉ sg ∨ r0.owner ≠ owner.key) →
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 5: `RequestVaultAmmExit` Account Isolation & Liquidity-Shortfall Gate (Op 7) -/

/-- Any passing Op 7 (`RequestVaultAmmExit`) on REAL `Percolator.PercolatorVault.dispatch` under
    ANY CPI handler `cpiH` passed full 5-account isolation (`AmmExitIsolation`) and verified a
    genuine liquidity shortfall (`AmmExitLiquidityShortfall`). -/
def RequestVaultAmmExitGuardAndIsolation : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 7 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault vaultPfl vaultAuthPda matcherProg ammCtx rest,
      ms = vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest ∧
      AmmExitIsolation c pid vault vaultPfl vaultAuthPda matcherProg ammCtx ∧
      AmmExitLiquidityShortfall
        (readVault (c.acctOrEmpty vault.key).data)
        (PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data)

/-! ### Promise 6: `RequestVaultAmmExit` Rejects Zero-Pending / Sufficient-Liquidity Calls (Op 7) -/

/-- Under ANY CPI handler `cpiH`, Op 7 (`RequestVaultAmmExit`) rejects BEFORE CPI whenever
    `AmmExitLiquidityShortfall` fails (e.g., `totalPendingShares = 0` or free liquidity covers
    pending withdrawals with post-exit IM within the 20% band), leaving the SVM state unchanged. -/
def RequestVaultAmmExitRejectsNoShortfall : Prop :=
  ∀ c pid vault vaultPfl vaultAuthPda matcherProg ammCtx rest sg ix cpiH,
    let ms := vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest
    let v0 := readVault (c.acctOrEmpty vault.key).data
    let p0 := PortfolioHeader.readBytes (c.acctOrEmpty vaultPfl.key).data
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 7 →
    ¬AmmExitLiquidityShortfall v0 p0 →
    (∃ e, vaultDispatchWith c pid ms sg ix cpiH =
      .err e { serializeTx c ms sg ix pid with cpiHandler := cpiH }) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Promise 7: `CancelVaultAmmExit` Isolation & Zero-Pending Gate (Op 8, Issue #189) -/

/-- Any passing Op 8 (`CancelVaultAmmExit`, Issue #189) on REAL `Percolator.PercolatorVault.dispatch`
    under ANY CPI handler `cpiH` passed full 5-account isolation (`AmmExitIsolation`) and verified
    `vault.totalPendingShares = 0`. -/
def CancelVaultAmmExitRequiresZeroPending : Prop :=
  ∀ c pid ms sg ix cpiH post,
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 8 →
    vaultDispatchWith c pid ms sg ix cpiH = .ok () post →
    ∃ vault vaultPfl vaultAuthPda matcherProg ammCtx rest,
      ms = vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest ∧
      AmmExitIsolation c pid vault vaultPfl vaultAuthPda matcherProg ammCtx ∧
      (readVault (c.acctOrEmpty vault.key).data).totalPendingShares = 0

/-! ### Promise 8: `CancelVaultAmmExit` Rejects Non-Zero Pending Shares (Op 8, Issue #189) -/

/-- Under ANY CPI handler `cpiH`, Op 8 (`CancelVaultAmmExit`) rejects BEFORE CPI whenever
    `vault.totalPendingShares ≠ 0`, preventing same-tx cancel starvation while withdrawals wait. -/
def CancelVaultAmmExitRejectsPendingWithdraw : Prop :=
  ∀ c pid vault vaultPfl vaultAuthPda matcherProg ammCtx rest sg ix cpiH,
    let ms := vault :: vaultPfl :: vaultAuthPda :: matcherProg :: ammCtx :: rest
    LocalTxSetup c ms sg ix pid →
    0 < ix.size → byteArrayRead ix 0 = 8 →
    (readVault (c.acctOrEmpty vault.key).data).totalPendingShares ≠ 0 →
    (∃ e, vaultDispatchWith c pid ms sg ix cpiH =
      .err e { serializeTx c ms sg ix pid with cpiHandler := cpiH }) ∧
    vaultOk c pid ms sg ix = false ∧ (runVault c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses (1-to-1 Paired) -/

def RequestWithdrawBooksAndAuthNV : Prop :=
  ∃ c pid vaultKey receiptKey ownerKey pflKey percKey reqShares v0 r0 p0 v' r',
    let ms := requestWithdrawMetas vaultKey receiptKey ownerKey pflKey percKey
    let ix := requestWithdrawIx reqShares
    LocalTxSetup c ms [ownerKey] ix pid ∧ VaultLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧ 0 < reqShares ∧
    c.accts vaultKey = some v0 ∧ c.accts receiptKey = some r0 ∧ c.accts pflKey = some p0 ∧
    (readVault v0.data).totalPendingShares = 0 ∧
    (readReceipt r0.data).pendingWithdrawShares = 0 ∧
    vaultOk c pid ms [ownerKey] ix = true ∧
    (runVault c pid ms [ownerKey] ix).accts vaultKey = some v' ∧
    (runVault c pid ms [ownerKey] ix).accts receiptKey = some r' ∧
    (readVault v'.data).totalPendingShares = reqShares ∧
    (readReceipt r'.data).pendingWithdrawShares = reqShares ∧
    (readReceipt r'.data).withdrawUnlockSlot = c.slot + (readVault v0.data).withdrawDelaySlots ∧
    0 < (readReceipt r'.data).exitCapPayout

def RequestWithdrawRejectsUnauthorizedOrInvalidNV : Prop :=
  ∃ c pid vaultKey receiptKey ownerKey pflKey percKey reqShares v0 r0,
    let ms := requestWithdrawMetas vaultKey receiptKey ownerKey pflKey percKey
    let ix := requestWithdrawIx reqShares
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [ownerKey] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧ 0 < reqShares ∧
    c.accts vaultKey = some v0 ∧ c.accts receiptKey = some r0 ∧
    (readReceipt r0.data).owner = ownerKey ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultOk c pid ms [ownerKey] ix = true

def CancelWithdrawBooksAndAuthNV : Prop :=
  ∃ c pid vaultKey receiptKey ownerKey v0 r0 v' r',
    let ms := cancelWithdrawMetas vaultKey receiptKey ownerKey
    let ix := cancelWithdrawIx
    LocalTxSetup c ms [ownerKey] ix pid ∧ VaultLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 6 ∧
    c.accts vaultKey = some v0 ∧ c.accts receiptKey = some r0 ∧
    0 < (readReceipt r0.data).pendingWithdrawShares ∧
    (readVault v0.data).totalPendingShares = (readReceipt r0.data).pendingWithdrawShares ∧
    vaultOk c pid ms [ownerKey] ix = true ∧
    (runVault c pid ms [ownerKey] ix).accts vaultKey = some v' ∧
    (runVault c pid ms [ownerKey] ix).accts receiptKey = some r' ∧
    (readVault v'.data).totalPendingShares = 0 ∧
    (readReceipt r'.data).pendingWithdrawShares = 0 ∧
    (readReceipt r'.data).startSlot = c.slot

def CancelWithdrawRejectsUnauthorizedNV : Prop :=
  ∃ c pid vaultKey receiptKey ownerKey v0 r0,
    let ms := cancelWithdrawMetas vaultKey receiptKey ownerKey
    let ix := cancelWithdrawIx
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [ownerKey] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 6 ∧
    c.accts vaultKey = some v0 ∧ c.accts receiptKey = some r0 ∧
    (readReceipt r0.data).owner = ownerKey ∧
    vaultOk c pid ms [] ix = false ∧ (runVault c pid ms [] ix).accts = c.accts ∧
    vaultOk c pid ms [ownerKey] ix = true

def RequestVaultAmmExitGuardAndIsolationNV : Prop :=
  ∃ c pid vaultKey pflKey authKey matcherKey ammCtxKey cpiH post,
    let ms := ammExitMetas vaultKey pflKey authKey matcherKey ammCtxKey
    let ix := requestAmmExitIx
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 7 ∧
    AmmExitIsolation c pid
      ⟨vaultKey, false⟩ ⟨pflKey, false⟩ ⟨authKey, false⟩ ⟨matcherKey, false⟩ ⟨ammCtxKey, true⟩ ∧
    AmmExitLiquidityShortfall
      (readVault (c.acctOrEmpty vaultKey).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty pflKey).data) ∧
    vaultDispatchWith c pid ms [] ix cpiH = .ok () post

def RequestVaultAmmExitRejectsNoShortfallNV : Prop :=
  ∃ cBad cGood pid vaultKey pflKey authKey matcherKey ammCtxKey cpiH e post,
    let ms := ammExitMetas vaultKey pflKey authKey matcherKey ammCtxKey
    let ix := requestAmmExitIx
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 7 ∧
    ¬AmmExitLiquidityShortfall
      (readVault (cBad.acctOrEmpty vaultKey).data)
      (PortfolioHeader.readBytes (cBad.acctOrEmpty pflKey).data) ∧
    AmmExitLiquidityShortfall
      (readVault (cGood.acctOrEmpty vaultKey).data)
      (PortfolioHeader.readBytes (cGood.acctOrEmpty pflKey).data) ∧
    vaultDispatchWith cBad pid ms [] ix cpiH =
      .err e { serializeTx cBad ms [] ix pid with cpiHandler := cpiH } ∧
    vaultOk cBad pid ms [] ix = false ∧ (runVault cBad pid ms [] ix).accts = cBad.accts ∧
    vaultDispatchWith cGood pid ms [] ix cpiH = .ok () post

def CancelVaultAmmExitRequiresZeroPendingNV : Prop :=
  ∃ c pid vaultKey pflKey authKey matcherKey ammCtxKey cpiH post,
    let ms := ammExitMetas vaultKey pflKey authKey matcherKey ammCtxKey
    let ix := cancelAmmExitIx
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 8 ∧
    AmmExitIsolation c pid
      ⟨vaultKey, false⟩ ⟨pflKey, false⟩ ⟨authKey, false⟩ ⟨matcherKey, false⟩ ⟨ammCtxKey, true⟩ ∧
    (readVault (c.acctOrEmpty vaultKey).data).totalPendingShares = 0 ∧
    vaultDispatchWith c pid ms [] ix cpiH = .ok () post

def CancelVaultAmmExitRejectsPendingWithdrawNV : Prop :=
  ∃ cBad cGood pid vaultKey pflKey authKey matcherKey ammCtxKey cpiH e post,
    let ms := ammExitMetas vaultKey pflKey authKey matcherKey ammCtxKey
    let ix := cancelAmmExitIx
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 8 ∧
    (readVault (cBad.acctOrEmpty vaultKey).data).totalPendingShares ≠ 0 ∧
    (readVault (cGood.acctOrEmpty vaultKey).data).totalPendingShares = 0 ∧
    vaultDispatchWith cBad pid ms [] ix cpiH =
      .err e { serializeTx cBad ms [] ix pid with cpiHandler := cpiH } ∧
    vaultOk cBad pid ms [] ix = false ∧ (runVault cBad pid ms [] ix).accts = cBad.accts ∧
    vaultDispatchWith cGood pid ms [] ix cpiH = .ok () post

/-! ### Master Audit Bundle -/

def VaultPromises : Prop :=
  RequestWithdrawBooksAndAuth ∧ RequestWithdrawRejectsUnauthorizedOrInvalid ∧
  CancelWithdrawBooksAndAuth ∧ CancelWithdrawRejectsUnauthorized ∧
  RequestVaultAmmExitGuardAndIsolation ∧ RequestVaultAmmExitRejectsNoShortfall ∧
  CancelVaultAmmExitRequiresZeroPending ∧ CancelVaultAmmExitRejectsPendingWithdraw ∧
  RequestWithdrawBooksAndAuthNV ∧ RequestWithdrawRejectsUnauthorizedOrInvalidNV ∧
  CancelWithdrawBooksAndAuthNV ∧ CancelWithdrawRejectsUnauthorizedNV ∧
  RequestVaultAmmExitGuardAndIsolationNV ∧ RequestVaultAmmExitRejectsNoShortfallNV ∧
  CancelVaultAmmExitRequiresZeroPendingNV ∧ CancelVaultAmmExitRejectsPendingWithdrawNV

end Percolator.Vault.Audit
