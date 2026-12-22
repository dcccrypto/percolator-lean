import Percolator.Vault.Audit.VaultAll
import Percolator.Core.Dispatch
import Percolator.Oracles.Audit.OracleAdapter

/-!
# Percolator.Vault.CrossAudit

Cross-program (`PercolatorVault × PercolatorCore × SPL Token`) audit surface stated directly
over REAL compiled `Percolator.PercolatorVault.dispatch` linked to REAL
`Percolator.Core.dispatch` and classic SPL Token (`coreSplCpiHandler`), strictly from
pre-state chain facts (Issue `#253` & `#247` Core-leak separation):

- Kept intentionally OUTSIDE `Percolator/Vault/Audit/` so `Percolator/Vault/Audit/` has
  **ZERO** direct or transitive import of `Percolator.Core` (`0.46×` standalone Vault audit
  surface ratio, `1,044 / 2,247` LOC, instead of pulling `+2,199` Core-only lines into Vault's
  own audit surface!).
- ZERO imports from `Verify/`, `Proofs/`, `CPI`, or `QueryByte`.

## Universal Forward Exit-Liveness Promises (`#253`)
- **`WithdrawVaultSettles` (Op 3):** ∀ pre-states (flat OR open legs with fresh oracle &
  refreshed legs, instant OR matured delayed queue, partial OR full burn, `pay > 0` OR `pay = 0`)
  — `PercolatorVault.dispatch` SUCCEEDS (`vaultCoreSplOk = true`), pays EXACTLY the stated
  `auditWithdrawPayout` formula (pro-rata / `exitCap` / `#59` gate), closes & reaps the receipt
  with rent refund on full burn, and preserves every untouched account.
- **`SettleMaturedWithdrawSettles` (Op 9):** ∀ pre-states (permissionless `sg = []`, matured
  receipt, Issue `#194` recipient pinning, flat OR open legs, partial OR full burn, `pay > 0` OR
  `pay = 0`) — `PercolatorVault.dispatch` SUCCEEDS (`vaultCoreSplOk = true`), pays EXACTLY
  `auditSettleMaturedPayout` (`min(live, exitCap)`), reaps receipt on full burn, and preserves
  every untouched account.
-/
namespace Percolator.Vault.CrossAudit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.PercolatorVault Percolator.Vault.Audit
open Percolator.Oracles.Audit (pythScaleOk)
export Percolator.Oracles.Audit (pythScaleOk)

/-! ### Linked Cross-Program Execution Wrappers (REAL `PercolatorVault.dispatch` × `Core.dispatch`) -/

/-- Concrete Agave multi-program CPI handler linking `corePid` directly to the REAL compiled
    `Percolator.Core.dispatch` (depth budget 2: Vault -> Core -> SPL Token) with
    `defaultCpiHandler` for classic SPL Token v1 & System Program CPIs and caller `pid` on
    the Agave instruction stack. -/
abbrev coreSplCpiHandler (corePid pid : Pubkey) : VerifyCpiHandler :=
  CalleeLinkDepth.depthCpiHandler
    (fun k => if k == corePid then some Percolator.Core.dispatch else none)
    2 defaultCpiHandler [pid] [pubkeyToBytes corePid]

/-- Post-transaction `Chain` under REAL `Percolator.PercolatorVault.dispatch` linked directly
    to REAL `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`). -/
abbrev runVaultCoreSpl (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  runVaultFull c pid ms sg ix (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid]

/-- Whether REAL `Percolator.PercolatorVault.dispatch` succeeded when linked directly to REAL
    `Percolator.Core.dispatch` + classic SPL Token (`defaultCpiHandler`). -/
abbrev vaultCoreSplOk (c : Chain) (pid corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  vaultFullOk c pid ms sg ix (coreSplCpiHandler corePid pid) [pubkeyToBytes corePid]

/-- Execute REAL `Percolator.Core.dispatch` on a serialized Solana transaction. -/
abbrev runCore (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c corePid Percolator.Core.dispatch ms sg ix

/-- Whether REAL `Percolator.Core.dispatch` succeeded on a serialized Solana transaction. -/
abbrev coreOk (c : Chain) (corePid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix corePid))

/-! ### Pure Pre-State Formula & Margin Helpers (Zero `Verify/` Imports) -/

/-- Pure pro-rata floor division `floor(num * tot / den)` matching `PercolatorVault.mulDiv64`. -/
def auditProRata (num tot den : UInt64) : UInt64 :=
  if den == 0 then 0 else UInt64.ofNat (num.toNat * tot.toNat / den.toNat)

/-- Exact payout computed by Op 3 (`WithdrawVault`) from pre-state chain accounts:
    live pro-rata share against conservative realized equity `capital + totalLockedMm`, capped
    by the request-time `exitCapPayout` whenever `withdrawDelaySlots > 0`. -/
def auditWithdrawPayout (c : Chain) (vault receipt pfl : Pubkey) (burn : UInt64) : UInt64 :=
  let v := readVault (c.acctOrEmpty vault).data
  let r := readReceipt (c.acctOrEmpty receipt).data
  let p := PortfolioHeader.readBytes (c.acctOrEmpty pfl).data
  let cap := p.capital + p.totalLockedMm
  let live := auditProRata burn cap v.totalShares
  let needCap := pvNeedCap v.withdrawDelaySlots r.shares burn r.pendingWithdrawShares
  let usedCap := auditProRata (if needCap != 0 then burn else 0) r.exitCapPayout
    (if needCap != 0 then r.pendingWithdrawShares else 1)
  if v.withdrawDelaySlots > 0 then (if live ≤ usedCap then live else usedCap) else live

/-- Exact payout computed by Op 9 (`SettleMaturedWithdrawVault`) from pre-state chain accounts:
    unconditionally `min(livePayout, exitCapPayout)` for `burn = receipt.pendingWithdrawShares`. -/
def auditSettleMaturedPayout (c : Chain) (vault receipt pfl : Pubkey) : UInt64 :=
  let v := readVault (c.acctOrEmpty vault).data
  let r := readReceipt (c.acctOrEmpty receipt).data
  let p := PortfolioHeader.readBytes (c.acctOrEmpty pfl).data
  let cap := p.capital + p.totalLockedMm
  let live := auditProRata r.pendingWithdrawShares cap v.totalShares
  if live ≤ r.exitCapPayout then live else r.exitCapPayout

/-- Sum of positive unrealized PnL across all active legs (`0..7`) of `pfl`. -/
def auditLegPosPnlSum (b : ByteArray) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (readLegAt b j).active = 0 then 0 else (readLegAt b j).posPnl.toNat).sum

/-- Side-selected market cumulative PnL index `kLong` / `kShort`. -/
def auditKSideOf (M : Market) (side : UInt8) : UInt64 :=
  if side == SIDE_LONG then M.kLong else M.kShort

/-- Side-selected market open interest. -/
def auditOiOf (L : Leg) (M : Market) : UInt64 :=
  if L.side = SIDE_LONG then M.oiLong else M.oiShort

/-- Side-selected market total raw basis. -/
def auditRawOf (L : Leg) (M : Market) : UInt64 :=
  if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort

/-- Effective leg position size matching Core's `effNat` (with ADL ceiling). -/
def auditEffNat (L : Leg) (M : Market) : Nat :=
  if L.side = SIDE_FLAT ∨ L.rawBasis = 0 then 0 else
    let oi := auditOiOf L M
    let raw := auditRawOf L M
    if raw = 0 then 0 else if oi ≥ raw then L.rawBasis.toNat
      else (L.rawBasis.toNat * oi.toNat + raw.toNat - 1) / raw.toNat

/-- Base margin requirement `ceil(ceil(eff * mark / 1e6) * bps / 1e4)` (`0` when `eff = 0`). -/
def auditMarginReqNat (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else (((eff * mark + 1000000 - 1) / 1000000) * bps + 10000 - 1) / 10000

/-- ADL dust buffer when effective position is scaled down by ADL (`raw > oi`). -/
def auditAdlDustNat (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2_000_000 + 1

/-- Margin requirement with ADL dust and floor, matching Core's `marginAdlFloorNat`. -/
def auditMarginAdlFloorNat (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0 else max floor (auditMarginReqNat eff mark bps + auditAdlDustNat eff oi raw)

/-- Margin requirement matching Core's `newMarginNat` with `minMm` floor. -/
def auditNewMarginNat (L : Leg) (M : Market) (bps : UInt64) : Nat :=
  let oi := auditOiOf L M
  let raw := auditRawOf L M
  if (L.side ≠ SIDE_FLAT ∧ 0 < L.rawBasis.toNat) ∧
      auditMarginAdlFloorNat (auditEffNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat
        M.minMm.toNat < M.minMm.toNat
  then M.minMm.toNat
  else auditMarginAdlFloorNat (auditEffNat L M) oi.toNat raw.toNat M.markPrice.toNat bps.toNat
    M.minMm.toNat

/-! ### Pure Pre-State Chain Structures for Universal Exit Liveness -/

/-- Pure pre-state freshness for an active non-flat leg of `pfl` against a trailing Core market
    account `ms[11 + k]` (`k < m`) at `c.slot`. -/
def AuditOpenLegFresh (c : Chain) (ms : List TxAccMeta) (corePid : Pubkey) (m : Nat)
    (hLenM : 11 + m ≤ ms.length) (L : Leg) : Prop :=
  let a := c.acctOrEmpty L.market
  let M := Market.readBytes a.data
  let e := auditEffNat L M
  let oi := auditOiOf L M
  let raw := auditRawOf L M
  L.lastRefreshSlot = c.slot ∧ L.bankruptMark = 0 ∧ L.cachedMm ≤ L.lockedMm ∧
  (∃ k : Fin m, (ms[11 + k.val]'(by omega)).key = L.market) ∧
  a.owner = corePid ∧ a.data.size = Market.size.toNat ∧
  M.magic = MAGIC_MARKET ∧ L.entryK = auditKSideOf M L.side ∧
  (M.lastOracleSlot = c.slot → L.postOracle = 1) ∧
  (e * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64 ∧
  auditMarginReqNat e M.markPrice.toNat M.mmBps.toNat + auditAdlDustNat e oi.toNat raw.toNat < 2 ^ 64 ∧
  L.cachedMm.toNat = auditNewMarginNat L M M.mmBps ∧
  auditMarginReqNat e M.markPrice.toNat M.imBps.toNat + auditAdlDustNat e oi.toNat raw.toNat < 2 ^ 64 ∧
  L.cachedIm.toNat = auditNewMarginNat L M M.imBps

/-- Pure pre-state spot-alignment condition for trailing market `k` (`ms[11 + k]`) and its live
    Pyth V2 feed (`ms[12 + m + k]`) in an open-portfolio withdrawal. -/
def AuditMarketSpotReady (c : Chain) (ms : List TxAccMeta) (vault corePid : Pubkey) (m : Nat)
    (_hLenM : 11 + m ≤ ms.length) (hLenEq : ms.length = 12 + 2 * m) (k : Fin m) : Prop :=
  let vA := c.acctOrEmpty vault
  let mkt := c.acctOrEmpty (ms[11 + k.val]'(by omega)).key
  let M := Market.readBytes mkt.data
  mkt.owner = corePid ∧ mkt.data.size = MktOff.size.toNat ∧
  M.magic = MAGIC_MARKET ∧ M.dex = readVaultDex vA.data ∧
  (M.status = STATUS_WINDDOWN ∨ M.status = STATUS_RESOLVED ∨
    (M.status = STATUS_ACTIVE ∧
      let amm := c.acctOrEmpty (ms[11 + m]'(by
        have := k.isLt
        omega)).key
      let feed := c.acctOrEmpty (ms[12 + m + k.val]'(by
        have := k.isLt
        omega)).key
      let nAllowed := (byteArrayRead amm.data OracleAmmMatcher.AmmOff.allowedCount.toNat).toUInt64
      1 ≤ nAllowed ∧ nAllowed ≤ MAX_LEGS ∧
      ∃ sIdx : Fin nAllowed.toNat,
        byteArrayReadU64 amm.data (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + sIdx.val * 8) = M.marketId ∧
        (∀ j < sIdx.val,
          byteArrayReadU64 amm.data (OracleAmmMatcher.AmmOff.allowedMarkets.toNat + j * 8) ≠ M.marketId) ∧
        let sOff := OracleAmmMatcher.AmmOff.slotsBase.toNat + sIdx.val * OracleAmmMatcher.AmmOff.slotStride.toNat
        let maxAge := byteArrayReadU64 amm.data (sOff + OracleAmmMatcher.AmmSlotOff.maxFeedAge.toNat)
        let maxConfBps := byteArrayReadU64 amm.data (sOff + OracleAmmMatcher.AmmSlotOff.maxConfBps.toNat)
        let rawPrice := byteArrayReadU64 feed.data OracleAdapter.PythOff.price.toNat
        let rawConf := byteArrayReadU64 feed.data OracleAdapter.PythOff.conf.toNat
        let rawExpo := byteArrayReadU32 feed.data OracleAdapter.PythOff.expo.toNat
        let pubTime := byteArrayReadU64 feed.data OracleAdapter.PythOff.publishTime.toNat
        let postSlot := byteArrayReadU64 feed.data OracleAdapter.PythOff.postedSlot.toNat
        byteArrayRead amm.data (sOff + OracleAmmMatcher.AmmSlotOff.feedType.toNat) = OracleAdapter.FEED_PYTH_V2 ∧
        ((byteArrayRead amm.data (sOff + OracleAmmMatcher.AmmSlotOff.flags.toNat) &&& 1) ≠ 0 →
          byteArrayReadPubkey feed.data OracleAdapter.PythOff.feedId.toNat =
            byteArrayReadPubkey amm.data (sOff + OracleAmmMatcher.AmmSlotOff.feedId.toNat)) ∧
        (ms[12 + m + k.val]'(by
          have := k.isLt
          omega)).key =
          byteArrayReadPubkey amm.data (sOff + OracleAmmMatcher.AmmSlotOff.feedAccount.toNat) ∧
        feed.owner = byteArrayReadPubkey amm.data (sOff + OracleAmmMatcher.AmmSlotOff.feedOwner.toNat) ∧
        OracleAdapter.PythOff.minSize.toNat ≤ feed.data.size ∧
        byteArrayReadU64 feed.data 0 = OracleAdapter.DISC_PYTH_V2 ∧
        byteArrayRead feed.data OracleAdapter.PythOff.verLevel.toNat = 1 ∧
        0 < rawPrice ∧ rawPrice >>> 63 = 0 ∧
        pubTime >>> 63 = 0 ∧ c.unixTimestamp >>> 63 = 0 ∧
        ((c.unixTimestamp ≥ pubTime ∧ c.unixTimestamp - pubTime ≤ maxAge) ∨
          (pubTime > c.unixTimestamp ∧ pubTime - c.unixTimestamp ≤ 30)) ∧
        postSlot ≤ c.slot ∧
        ∃ feedP feedC : UInt64,
          pythScaleOk rawPrice rawConf rawExpo feedP feedC ∧
          feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat < 2 ^ 64 ∧
          feedC.toNat ≤ feedP.toNat * maxConfBps.toNat / BPS_DEN.toNat ∧
          M.markPrice = feedP))

/-- Pure pre-state portfolio freshness covering BOTH flat (`totalIm = 0`, including active-flat
    legs with pending `posPnl`) AND open-leg (`totalIm ≠ 0`, `1 ≤ m ≤ 8`, refreshed legs + live
    Pyth V2 spot alignment) portfolios. -/
inductive AuditPortfolioFresh (c : Chain) (ms : List TxAccMeta) (vault pfl corePid : Pubkey)
    (m : Nat) (hLenM : 11 + m ≤ ms.length) : Prop where
  | flat
      (totalImZero : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm = 0)
      (flatLegs : ∀ i < 8, let L := readLegAt (c.acctOrEmpty pfl).data i
        L.active ≠ 0 → L.side = SIDE_FLAT)
      (pnlFit : auditLegPosPnlSum (c.acctOrEmpty pfl).data < 2 ^ 64)
      (capFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat < 2 ^ 64)
      (navFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat +
        auditLegPosPnlSum (c.acctOrEmpty pfl).data < 2 ^ 64)
      (mEq : m = ms.length - 11) (mLe : m ≤ 8)
  | openPfl
      (totalImNz : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm ≠ 0)
      (mPos : 1 ≤ m) (mLe : m ≤ 8) (lenEq : ms.length = 12 + 2 * m)
      (openLegs : ∀ i < 8, let L := readLegAt (c.acctOrEmpty pfl).data i
        L.active ≠ 0 → L.side ≠ SIDE_FLAT → AuditOpenLegFresh c ms corePid m hLenM L)
      (pnlFit : auditLegPosPnlSum (c.acctOrEmpty pfl).data < 2 ^ 64)
      (capFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat < 2 ^ 64)
      (navFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat +
        auditLegPosPnlSum (c.acctOrEmpty pfl).data < 2 ^ 64)
      (ammKey : (ms[11 + m]'(by omega)).key =
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).matcherCtx)
      (ammOwner : (c.acctOrEmpty (ms[11 + m]'(by omega)).key).owner =
        (readVault (c.acctOrEmpty vault).data).allowedMatcherProg)
      (ammSize : (c.acctOrEmpty (ms[11 + m]'(by omega)).key).data.size = OracleAmmMatcher.AmmOff.size.toNat)
      (ammMagic : byteArrayReadU32 (c.acctOrEmpty (ms[11 + m]'(by omega)).key).data 0 = MAGIC_MRET)
      (spotAligned : ∀ k : Fin m, AuditMarketSpotReady c ms vault corePid m hLenM lenEq k)

/-- Pure pre-state chain facts for Core DEX + classic SPL Token CPI payout (`pay > 0`). -/
structure AuditCoreSplFacts (c : Chain) (pid corePid vault owner destTok dex pfl auth mint dexVault : Pubkey)
    (pay : UInt64) : Prop where
  authPda : pdaDerive (pda3SeedsBytes TAG_PV_AUTH vault (readVault (c.acctOrEmpty vault).data).pdaBump)
    (pubkeyToBytes pid) = pubkeyToBytes auth
  authOffCurve : ConcreteIsOffCurvePda auth
  dexOwner : (c.acctOrEmpty dex).owner = corePid
  dexNonExec : (c.acctOrEmpty dex).executable = false
  dexSize : (c.acctOrEmpty dex).data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes (c.acctOrEmpty dex).data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes (c.acctOrEmpty dex).data).quoteMint = mint
  dexVaultPda : (Dex.readBytes (c.acctOrEmpty dex).data).vaultPda = dexVault
  dexTotalCap : pay ≤ (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital
  dexBalance : pay ≤ (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance
  pflNonExec : (c.acctOrEmpty pfl).executable = false
  pflDex : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).dex = dex
  pflOwner : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).owner = auth
  pflCapital : pay ≤ (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital
  pflExitGate : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm = 0 ∨
    (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm ≤
      ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital - pay +
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm) / 5
  destOwner : (c.acctOrEmpty destTok).splOwner = owner
  transfer : SplTransferFacts (c.acctOrEmpty dexVault) (c.acctOrEmpty mint) (c.acctOrEmpty destTok)
    mint dexVault pay (Dex.readBytes (c.acctOrEmpty dex).data).decimals
  vaultPda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex (Dex.readBytes (c.acctOrEmpty dex).data).vaultBump)
    (pubkeyToBytes corePid) = pubkeyToBytes dexVault
  vaultOffCurve : ConcreteIsOffCurvePda dexVault

/-- Pure pre-state vault, receipt, portfolio, lockup, share, and arithmetic-fit facts shared
    between Op 3 (`WithdrawVault`) and Op 9 (`SettleMaturedWithdrawVault`). -/
structure AuditVaultExitPre (c : Chain) (pid corePid vault receipt owner dex pfl : Pubkey)
    (burn : UInt64) : Prop where
  pidNotTok : pid ≠ splTokenProgId
  pidNotSys : pid ≠ systemProgId
  coreNotTok : corePid ≠ splTokenProgId
  coreNot22 : corePid ≠ splToken2022ProgId
  coreNotSys : corePid ≠ systemProgId
  coreNotPid : corePid ≠ pid
  ledgerFunds : LedgerFunds c
  vaultOwner : (c.acctOrEmpty vault).owner = pid
  vaultSize : (c.acctOrEmpty vault).data.size = PvOff.size.toNat
  vaultMagic : (readVault (c.acctOrEmpty vault).data).magic = MAGIC_PVAULT
  vaultPerc : (readVault (c.acctOrEmpty vault).data).percProg = corePid
  vaultDex : readVaultDex (c.acctOrEmpty vault).data = dex
  vaultPfl : (readVault (c.acctOrEmpty vault).data).vaultPortfolio = pfl
  recOwner : (c.acctOrEmpty receipt).owner = pid
  recSize : (c.acctOrEmpty receipt).data.size = PvRecOff.size.toNat
  recMagic : (readReceipt (c.acctOrEmpty receipt).data).magic = MAGIC_PVREC
  recVault : (readReceipt (c.acctOrEmpty receipt).data).vault = vault
  recHolder : (readReceipt (c.acctOrEmpty receipt).data).owner = owner
  pflOwner : (c.acctOrEmpty pfl).owner = corePid
  pflSize : (c.acctOrEmpty pfl).data.size = PflOff.size.toNat
  pflMagic : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).magic = MAGIC_PORTFOLIO
  lockupFit : (readReceipt (c.acctOrEmpty receipt).data).lastDepositSlot.toNat +
    (readVaultLockup (c.acctOrEmpty vault).data).toNat < 2 ^ 64
  lockupDone : (readReceipt (c.acctOrEmpty receipt).data).lastDepositSlot +
    readVaultLockup (c.acctOrEmpty vault).data ≤ c.slot
  sameSlotOk : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm = 0 ∨
    (readReceipt (c.acctOrEmpty receipt).data).lastDepositSlot < c.slot
  burnPos : 0 < burn
  burnLeShares : burn ≤ (readReceipt (c.acctOrEmpty receipt).data).shares
  totCover : (readReceipt (c.acctOrEmpty receipt).data).shares ≤
    (readVault (c.acctOrEmpty vault).data).totalShares
  deadKeep : DEAD_PV_SHARES ≤ (readVault (c.acctOrEmpty vault).data).totalShares - burn
  pendCover : (if burn ≥ (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares
      then (readReceipt (c.acctOrEmpty receipt).data).pendingWithdrawShares else burn) ≤
    (readVault (c.acctOrEmpty vault).data).totalPendingShares
  capFit : (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital.toNat +
    (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm.toNat < 2 ^ 64
  liveFit : burn.toNat *
      ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital +
       (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm).toNat /
      (readVault (c.acctOrEmpty vault).data).totalShares.toNat < 2 ^ 64
  fullLamFit : burn = (readReceipt (c.acctOrEmpty receipt).data).shares →
    (c.acctOrEmpty owner).lamports.toNat + (c.acctOrEmpty receipt).lamports.toNat < 2 ^ 64

/-! ### Cross-Program Promise 1 (`#253`): Universal Op 3 (`WithdrawVault`) Forward Exit Liveness -/

/-- **Op 3 (`WithdrawVault`) Universal Forward Exit Liveness (`#253`):**
    For EVERY chain state `c`, program IDs `(pid, corePid)`, accounts `(vault..corePid, trail)`,
    signers `sg`, and burn amount `burn` meeting ONLY pure pre-state facts (matured queue when
    `withdrawDelaySlots > 0`, flat OR open portfolio with fresh oracle + refreshed legs, and Core
    DEX / classic SPL liquidity when `pay > 0`):
    REAL `Percolator.PercolatorVault.dispatch` linked directly to REAL `Percolator.Core.dispatch`
    and classic SPL Token (`coreSplCpiHandler`) SUCCEEDS (`vaultCoreSplOk = true`), pays EXACTLY
    `pay = auditWithdrawPayout c vault receipt pfl burn` (pro-rata / `exitCap` / `#59` gate),
    closes & reaps `receipt` with full rent refund to `owner` on full burn (`burn = shares`), and
    leaves every untouched account bit-for-bit unchanged. -/
def WithdrawVaultSettles : Prop :=
  ∀ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault
      (trail : List Pubkey) (sg : List Pubkey) (burn : UInt64) (m : Nat),
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let ix := withdrawVaultIx burn
    let v0 := readVault (c.acctOrEmpty vault).data
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let pay := auditWithdrawPayout c vault receipt pfl burn
    (hLenM : 11 + m ≤ ms.length) →
    LocalTxSetup c ms sg ix pid →
    (∀ a ∈ ms, (c.acctOrEmpty a.key).data.size ≤ 1856) →
    owner ∈ sg →
    AuditVaultExitPre c pid corePid vault receipt owner dex pfl burn →
    (v0.withdrawDelaySlots = 0 ∨
      (0 < r0.pendingWithdrawShares ∧ burn ≤ r0.pendingWithdrawShares ∧
        r0.withdrawUnlockSlot ≤ c.slot)) →
    let needCap := pvNeedCap v0.withdrawDelaySlots r0.shares burn r0.pendingWithdrawShares
    (if needCap != 0 then burn else 0).toNat * r0.exitCapPayout.toNat /
      (if needCap != 0 then r0.pendingWithdrawShares else 1).toNat < 2 ^ 64 →
    AuditPortfolioFresh c ms vault pfl corePid m hLenM →
    (0 < pay → AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault pay) →
    let c' := runVaultCoreSpl c pid corePid ms sg ix
    vaultCoreSplOk c pid corePid ms sg ix = true ∧
    (if 0 < pay then
      WithdrawPayEffects c c' vault receipt owner destTok dex pfl dexVault burn pay (burn == r0.shares)
    else
      WithdrawZeroEffects c c' vault receipt owner burn (burn == r0.shares))

/-! ### Cross-Program Promise 2 (`#253`): Universal Op 9 (`SettleMaturedWithdrawVault`) Liveness -/

/-- **Op 9 (`SettleMaturedWithdrawVault`) Universal Permissionless Forward Exit Liveness (`#253`):**
    For EVERY chain state `c`, program IDs `(pid, corePid)`, and accounts `(vault..corePid, trail)`
    meeting ONLY pure pre-state facts (ZERO signers `sg = []`, matured `pendingWithdrawShares > 0`,
    Issue `#194` recipient pinning `destTok.splOwner = receipt.owner ∧ destTok.splMint = dex.quoteMint`,
    flat OR open portfolio with fresh oracle + refreshed legs, and Core DEX / classic SPL liquidity
    when `pay > 0`):
    REAL `Percolator.PercolatorVault.dispatch` linked directly to REAL `Percolator.Core.dispatch`
    and classic SPL Token (`coreSplCpiHandler`) SUCCEEDS with `sg = []` (`vaultCoreSplOk = true`),
    burns `burn = receipt.pendingWithdrawShares`, pays EXACTLY `pay = auditSettleMaturedPayout`
    (`min(live, exitCap)`), reaps `receipt` with full rent refund to `owner` when `burn = shares`,
    and leaves every untouched account bit-for-bit unchanged. -/
def SettleMaturedWithdrawSettles : Prop :=
  ∀ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault
      (trail : List Pubkey) (m : Nat),
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let ix := settleMaturedIx
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let burn := r0.pendingWithdrawShares
    let pay := auditSettleMaturedPayout c vault receipt pfl
    (hLenM : 11 + m ≤ ms.length) →
    LocalTxSetup c ms [] ix pid →
    (∀ a ∈ ms, (c.acctOrEmpty a.key).data.size ≤ 1856) →
    AuditVaultExitPre c pid corePid vault receipt owner dex pfl burn →
    r0.withdrawUnlockSlot ≤ c.slot →
    (c.acctOrEmpty destTok).owner = splTokenProgId →
    165 ≤ (c.acctOrEmpty destTok).data.size →
    readSplState (c.acctOrEmpty destTok).data = 1 →
    readSplOwner (c.acctOrEmpty destTok).data = owner →
    (c.acctOrEmpty dex).data.size = DexOff.size.toNat →
    readSplMint (c.acctOrEmpty destTok).data = (Dex.readBytes (c.acctOrEmpty dex).data).quoteMint →
    AuditPortfolioFresh c ms vault pfl corePid m hLenM →
    (0 < pay → AuditCoreSplFacts c pid corePid vault owner destTok dex pfl auth mint dexVault pay) →
    let c' := runVaultCoreSpl c pid corePid ms [] ix
    vaultCoreSplOk c pid corePid ms [] ix = true ∧
    (if 0 < pay then
      WithdrawPayEffects c c' vault receipt owner destTok dex pfl dexVault burn pay (burn == r0.shares)
    else
      WithdrawZeroEffects c c' vault receipt owner burn (burn == r0.shares))

/-! ### Paired Concrete Outer-Existential (`∃`) Non-Vacuity Witnesses (`#248` & `#253`) -/

/-- **W1 (`#248(a)/(b)`) — End-to-End 4-Step Delayed Exit with Open Leg & Core `RefreshLeg` Crank:**
    On a concrete open-leg vault (`L.active = 1`, `L.side ≠ SIDE_FLAT`, `totalIm > 0`, live expo `-8`
    pinned Pyth V2 feed) with `withdrawDelaySlots > 0`:
    1. Op 5 (`RequestWithdrawVault`) succeeds at `slot0`, queuing `reqShares` with
       `unlockSlot = slot0 + delay > slot0`.
    2. After advancing the slot to `slot1 = slot0 + delay` (updating ONLY the market oracle at
       `slot1`, leaving every non-market account unchanged),
    3. REAL Core `Op 10 RefreshLeg` (`Percolator.Core.dispatch`) refreshes `L0.lastRefreshSlot := slot1`
       while preserving legs `1..7` and every account outside `{dex, mkt, pfl}`.
    4. REAL `Percolator.PercolatorVault.dispatch` Op 3 (`WithdrawVault`), linked directly to REAL
       `Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`), settles the matured
       queued exit (`Or.inr` branch) with `pay > 0`, satisfying `WithdrawPayEffects`. -/
def DelayedExitOpenLegWithRefreshNV : Prop :=
  ∃ c0 c1 c2 pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg
      mkt ammCtx feed reqShares burn pay,
    let reqMs := requestWithdrawMetas vault receipt owner pfl corePid [mkt]
    let reqIx := requestWithdrawIx reqShares
    let refMs := coreRefreshLegMetas dex mkt pfl
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid [mkt, ammCtx, feed]
    let wIx := withdrawVaultIx burn
    let v0 := readVault (c0.acctOrEmpty vault).data
    let L0 := readLegAt (c0.acctOrEmpty pfl).data 0
    0 < v0.withdrawDelaySlots ∧
    L0.active ≠ 0 ∧ L0.side ≠ SIDE_FLAT ∧ 0 < L0.rawBasis ∧
    0 < (PortfolioHeader.readBytes (c0.acctOrEmpty pfl).data).totalIm ∧
    vaultOk c0 pid reqMs [owner] reqIx = true ∧
    let cReq := runVault c0 pid reqMs [owner] reqIx
    (readReceipt (cReq.acctOrEmpty receipt).data).pendingWithdrawShares = reqShares ∧
    (readReceipt (cReq.acctOrEmpty receipt).data).withdrawUnlockSlot = c0.slot + v0.withdrawDelaySlots ∧
    c1.slot = c0.slot + v0.withdrawDelaySlots ∧
    c0.slot < c1.slot ∧
    (∀ k, k ≠ mkt → c1.accts k = cReq.accts k) ∧
    coreOk c1 corePid refMs [] coreRefreshLegIx = true ∧
    c2 = runCore c1 corePid refMs [] coreRefreshLegIx ∧
    (readLegAt (c2.acctOrEmpty pfl).data 0).lastRefreshSlot = c1.slot ∧
    (∀ j, 1 ≤ j → j < MAX_LEGS.toNat →
      readLegAt (c2.acctOrEmpty pfl).data j = readLegAt (c1.acctOrEmpty pfl).data j) ∧
    (∀ k, k ≠ dex → k ≠ mkt → k ≠ pfl → c2.accts k = c1.accts k) ∧
    0 < pay ∧
    vaultCoreSplOk c2 pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c2 (runVaultCoreSpl c2 pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay false

/-- **W2 (`#248(b)`) — Matured Queued Exit (`delay > 0`, `Or.inr` branch) on Flat Vault NV:**
    Instantiates Op 5 (`RequestWithdrawVault`, `delay > 0`) -> slot advance -> matured `Or.inr`
    Op 3 (`WithdrawVault`) settling `pay > 0` on REAL `PercolatorVault.dispatch` linked directly
    to REAL `Percolator.Core.dispatch` + classic SPL Token (`coreSplCpiHandler`). -/
def MaturedQueuedExitFlatNV : Prop :=
  ∃ c0 c1 pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg
      reqShares burn pay,
    let reqMs := requestWithdrawMetas vault receipt owner pfl corePid
    let reqIx := requestWithdrawIx reqShares
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    let v0 := readVault (c0.acctOrEmpty vault).data
    0 < v0.withdrawDelaySlots ∧
    vaultOk c0 pid reqMs [owner] reqIx = true ∧
    let cReq := runVault c0 pid reqMs [owner] reqIx
    c1 = { cReq with slot := c0.slot + v0.withdrawDelaySlots } ∧
    c0.slot < c1.slot ∧
    0 < (readReceipt (c1.acctOrEmpty receipt).data).pendingWithdrawShares ∧
    (readReceipt (c1.acctOrEmpty receipt).data).withdrawUnlockSlot ≤ c1.slot ∧
    0 < pay ∧
    vaultCoreSplOk c1 pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c1 (runVaultCoreSpl c1 pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay false

/-- **W3 (`#248(b)`) — Full-Burn Positive-Payout Settlement (`burn = shares`, `pay > 0`) NV:**
    Instantiates full-burn Op 3 (`burn = receipt.shares`, `pay > 0`) on REAL
    `PercolatorVault.dispatch` linked directly to REAL `Percolator.Core.dispatch` + classic SPL
    Token (`coreSplCpiHandler`): closes & reaps `receipt`, refunds rent to `owner`, debits
    vault/Core/dexVault, credits `destTok`, and preserves all non-target accounts. -/
def WithdrawVaultFullBurnPayPosNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault tokProg burn pay,
    let wMs := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      tokProg corePid
    let wIx := withdrawVaultIx burn
    burn = (readReceipt (c.acctOrEmpty receipt).data).shares ∧
    0 < burn ∧ 0 < pay ∧
    0 < (c.acctOrEmpty receipt).lamports ∧
    vaultCoreSplOk c pid corePid wMs [owner] wIx = true ∧
    WithdrawPayEffects c (runVaultCoreSpl c pid corePid wMs [owner] wIx)
      vault receipt owner destTok dex pfl dexVault burn pay true

/-- **W6 (`#253`) — Full-Burn Open-Leg Positive-Payout Settlement (`burn = shares`, `totalIm > 0`):**
    Concrete full-burn open-leg exit witness (`burn = shares`, `totalIm > 0`, `pay > 0`, live
    expo `-8` Pyth V2 feed) on REAL `PercolatorVault.dispatch` linked via `coreSplCpiHandler`,
    reaping `receipt` with rent refund to `owner` and matching exact `auditWithdrawPayout`. -/
def WithdrawVaultFullBurnOpenLegNV : Prop :=
  ∃ c pid corePid vault receipt owner destTok dex pfl auth mint dexVault
      mkt ammCtx feed burn pay,
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid [mkt, ammCtx, feed]
    let ix := withdrawVaultIx burn
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    let L0 := readLegAt (c.acctOrEmpty pfl).data 0
    L0.active ≠ 0 ∧ L0.side ≠ SIDE_FLAT ∧ 0 < L0.rawBasis ∧
    0 < (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm ∧
    burn = r0.shares ∧ 0 < burn ∧
    0 < (c.acctOrEmpty receipt).lamports ∧
    pay = auditWithdrawPayout c vault receipt pfl burn ∧ 0 < pay ∧
    vaultCoreSplOk c pid corePid ms [owner] ix = true ∧
    WithdrawPayEffects c (runVaultCoreSpl c pid corePid ms [owner] ix)
      vault receipt owner destTok dex pfl dexVault burn pay true

/-- **W7 (`#253`) — Paired NV witness for `SettleMaturedWithdrawSettles` (Op 9):**
    Permissionless (`sg = []`) settlement on REAL `PercolatorVault.dispatch` linked via
    `coreSplCpiHandler`, exact `auditSettleMaturedPayout > 0`, Issue `#194` recipient pinning,
    and `WithdrawPayEffects`. -/
def SettleMaturedWithdrawSettlesNV : Prop :=
  ∃ (c : Chain) (pid corePid vault receipt owner destTok dex pfl auth mint dexVault : Pubkey)
      (trail : List Pubkey) (burn pay : UInt64),
    let ms := withdrawVaultMetas vault receipt owner destTok dex pfl auth mint dexVault
      splTokenProgId corePid trail
    let r0 := readReceipt (c.acctOrEmpty receipt).data
    burn = r0.pendingWithdrawShares ∧ 0 < burn ∧
    r0.withdrawUnlockSlot ≤ c.slot ∧
    readSplOwner (c.acctOrEmpty destTok).data = r0.owner ∧
    pay = auditSettleMaturedPayout c vault receipt pfl ∧ 0 < pay ∧
    vaultCoreSplOk c pid corePid ms [] settleMaturedIx = true ∧
    WithdrawPayEffects c (runVaultCoreSpl c pid corePid ms [] settleMaturedIx)
      vault receipt owner destTok dex pfl dexVault burn pay (burn == r0.shares)

/-- Cross-program universal forward exit-liveness & real-CPI witness bundle (`#248` + `#253`),
    pairing `WithdrawVaultSettles` with W1–W6 and `SettleMaturedWithdrawSettles` with W7. -/
structure VaultCrossAuditPromises : Prop where
  withdrawVaultSettles : WithdrawVaultSettles
  settleMaturedWithdrawSettles : SettleMaturedWithdrawSettles
  delayedExitOpenLegWithRefreshNV : DelayedExitOpenLegWithRefreshNV
  maturedQueuedExitFlatNV : MaturedQueuedExitFlatNV
  withdrawVaultFullBurnPayPosNV : WithdrawVaultFullBurnPayPosNV
  withdrawVaultFullBurnPayZeroNV : WithdrawVaultFullBurnPayZeroNV
  withdrawVaultPartialPayZeroNV : WithdrawVaultPartialPayZeroNV
  withdrawVaultFullBurnOpenLegNV : WithdrawVaultFullBurnOpenLegNV
  settleMaturedWithdrawSettlesNV : SettleMaturedWithdrawSettlesNV

end Percolator.Vault.CrossAudit
