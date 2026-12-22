import Percolator.Core.Audit.Withdraw
import Percolator.Core.Impl.TradeMatcherDsl
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.TradeAndLiq

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for:
- Op 10 (`IxOp.refreshLeg`, `Impl.handleRefreshLegDsl`),
- Op 11 (`IxOp.trade`, `Impl.handleTradeDsl`),
- Op 23 (`IxOp.tradeWithMatcher`, `Impl.tradeWithMatcherEntry`),

plus one strong concrete outer-existential (`∃`) non-vacuity witness per promise.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-! ### Pure `Layout`-Level Predicates & Transaction Builders -/

/-- Sum of the 5 accounting buckets tracked by `Dex` (`C + I + R + F + B`). -/
def dexBucketSum (d : Dex) : Nat :=
  d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat

/-- Immutable DEX identity and vault balance fields preserved by non-vault ops. -/
def dexIdentFrozen (d0 d1 : Dex) : Prop :=
  d1.magic = d0.magic ∧ d1.quoteMint = d0.quoteMint ∧
  d1.vaultPda = d0.vaultPda ∧ d1.vaultBalance = d0.vaultBalance

/-- Immutable market identity, authority keys, and risk parameters preserved across trades and cranks. -/
def mktRulesFrozen (m0 m1 : Market) : Prop :=
  m1.magic = m0.magic ∧ m1.dex = m0.dex ∧
  m1.oracleAuth = m0.oracleAuth ∧ m1.insuranceAuth = m0.insuranceAuth ∧
  m1.bufferAuth = m0.bufferAuth ∧ m1.rewardRecipient = m0.rewardRecipient ∧
  m1.marketId = m0.marketId ∧ m1.imBps = m0.imBps ∧ m1.mmBps = m0.mmBps ∧
  m1.liqFeeBps = m0.liqFeeBps ∧ m1.tradeFeeBps = m0.tradeFeeBps ∧
  m1.maxMoveBps = m0.maxMoveBps ∧ m1.maxOi = m0.maxOi ∧ m1.minMm = m0.minMm ∧
  m1.fundingCfg = m0.fundingCfg ∧ m1.maxStaleness = m0.maxStaleness ∧
  m1.maxFrontBps = m0.maxFrontBps

/-- Canonical 3-account metadata list for Op 10 (`RefreshLeg`). -/
def refreshLegMetas (dex mkt pfl : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

/-- Canonical 1-byte or 2-byte instruction data for Op 10 (`RefreshLeg`). -/
def refreshLegIx : ByteArray := ⟨#[IxOp.refreshLeg]⟩

/-- Canonical 2-byte instruction data for Op 10 (`RefreshLeg`) with explicit `optFlag`. -/
def refreshLegFlagIx (optFlag : UInt8) : ByteArray := ⟨#[IxOp.refreshLeg, optFlag]⟩

/-- Canonical 6-account metadata list for Op 11 (`Trade`). -/
def tradeMetas (dex mkt pflL ownerL pflS ownerS : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pflL, true⟩,
   ⟨ownerL, false⟩, ⟨pflS, true⟩, ⟨ownerS, false⟩]

/-- Canonical 18-byte instruction data for Op 11 (`Trade`). -/
def tradeIx (mode : UInt8) (qty execPrice : UInt64) : ByteArray :=
  ⟨⟨[IxOp.trade, mode] ++ u64ToLeBytes qty ++ u64ToLeBytes execPrice⟩⟩

/-- Execute REAL `Percolator.Core.dispatch` with an explicit external CPI handler `hCpi`. -/
abbrev runCoreWithCpi (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Chain :=
  executeChainTxnWithCpi c pid Percolator.Core.dispatch ms sg ix hCpi

/-- Return `true` iff REAL `Percolator.Core.dispatch` succeeds under `hCpi`. -/
abbrev coreOkWithCpi (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) : Bool :=
  Contract.succeeded (Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi))

/-- Combined DEX + market accounting and rule preservation (`5`-bucket conservation,
    `dexSolvent` preservation, frozen DEX identity/vault, and frozen market rules). -/
def dexMktBookOk (d0 d1 : Dex) (m0 m1 : Market) : Prop :=
  dexIdentFrozen d0 d1 ∧ dexBucketSum d1 = dexBucketSum d0 ∧
  (dexSolvent d0 → dexSolvent d1) ∧ mktRulesFrozen m0 m1

/-- Combined portfolio identity and exact 8-leg margin-total synchronization. -/
def pflBookOk (b0 b1 : ByteArray) : Prop :=
  let h0 := PortfolioHeader.readBytes b0
  let h1 := PortfolioHeader.readBytes b1
  h1.magic = h0.magic ∧ h1.dex = h0.dex ∧ (pflTotalsExact b0 → pflTotalsExact b1)

/-- Mode-0 open/increase trade invariants: active market, fresh oracle, `execPrice` spread clamp
    within `imBps - mmBps`, and post-trade initial-margin coverage on both counterparties. -/
def tradeOpenGuards (slot : UInt64) (m0 : Market) (execPrice : UInt64) (pL1 pS1 : PortfolioHeader) :
    Prop :=
  m0.status = STATUS_ACTIVE ∧
  mktOracleFresh m0 slot ∧
  (execPrice = 0 ∨
    (let diff := if execPrice > m0.markPrice then execPrice - m0.markPrice else m0.markPrice - execPrice
     diff.toNat ≤ m0.markPrice.toNat * (m0.imBps - m0.mmBps).toNat / BPS_DEN.toNat)) ∧
  pL1.totalIm.toNat ≤ pL1.capital.toNat + pL1.totalLockedMm.toNat ∧
  pS1.totalIm.toNat ≤ pS1.capital.toNat + pS1.totalLockedMm.toNat

/-! ### Op 10 (`RefreshLeg`): Permissionless Single-Leg Refresh, Bankrupt Probe & Frame -/

/-- Any passing Op 10 (`IxOp.refreshLeg`) on REAL `Percolator.Core.dispatch` validates writable
    `(dex, mkt, pfl)` linkage and non-resolved market status, accepts only `optFlag ∈ {0, 2}`,
    enforces exact DEX/market/portfolio books (`dexMktBookOk`, `pflBookOk`), keeps `(dex, mkt)`
    bit-for-bit untouched while stamping `(bankruptMark = 1, lastRefreshSlot = c.slot)` on the
    `optFlag = 2` (`probeBankrupt`) branch, and leaves every account outside `{dex, mkt, pfl}`
    untouched. -/
def RefreshLegSafetyAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.refreshLeg →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl rest d' m' p',
      ms = dex :: mkt :: pfl :: rest ∧
      metaIsWritable ms dex.key = true ∧ metaIsWritable ms mkt.key = true ∧
      metaIsWritable ms pfl.key = true ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      m0.dex = dex.key ∧ p0.dex = dex.key ∧
      (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      (2 ≤ ix.size → byteArrayRead ix 1 = 0 ∨ byteArrayRead ix 1 = 2) ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      dexMktBookOk d0 (Dex.readBytes d'.data) m0 (Market.readBytes m'.data) ∧
      pflBookOk (c.acctOrEmpty pfl.key).data p'.data ∧
      (2 ≤ ix.size → byteArrayRead ix 1 = 2 →
        d'.data = (c.acctOrEmpty dex.key).data ∧ m'.data = (c.acctOrEmpty mkt.key).data ∧
        ∃ j, j < MAX_LEGS.toNat ∧
          (legAt p'.data j).bankruptMark = 1 ∧ (legAt p'.data j).lastRefreshSlot = c.slot) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key →
        (runCore c pid ms sg ix).accts k = c.accts k)

/-- Op 10 (`IxOp.refreshLeg`) rejects resolved markets and invalid `optFlag` values (`∉ {0, 2}`)
    without mutating any chain account. -/
def RefreshLegRejectsResolved : Prop :=
  ∀ c pid dex mkt pfl rest sg ix,
    let ms := dex :: mkt :: pfl :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.refreshLeg →
    ((Market.readBytes (c.acctOrEmpty mkt.key).data).status = STATUS_RESOLVED ∨
      (2 ≤ ix.size ∧ byteArrayRead ix 1 ≠ 0 ∧ byteArrayRead ix 1 ≠ 2)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 11 (`Trade`): Bilateral Auth, Spread Clamp, Oracle Freshness, Post-Trade IM & Frame -/

/-- Any passing Op 11 (`IxOp.trade`) on REAL `Percolator.Core.dispatch` enforces `10 ≤ ix.size`,
    distinct portfolios (`pflL.key ≠ pflS.key`), both owners signing (`ownerL ∈ sg ∧ ownerS ∈ sg`),
    DEX linkage across `(mkt, pflL, pflS)`, `mode ≤ 4`, `0 < qty`, `execPrice ≤ MAX_PRICE`,
    `tradeOpenGuards` on `mode = 0` (active market, oracle freshness, `execPrice` spread clamp,
    post-trade IM on both portfolios), exact DEX/market/portfolio books (`dexMktBookOk`,
    `pflBookOk`), and exact non-interference outside `{dex, mkt, pflL, pflS}`. -/
def TradeAuthSolvencyAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.trade →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pflL ownerL pflS ownerS rest d' m' pL' pS',
      ms = dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let pL0 := PortfolioHeader.readBytes (c.acctOrEmpty pflL.key).data
      let pS0 := PortfolioHeader.readBytes (c.acctOrEmpty pflS.key).data
      let execPrice := if 18 ≤ ix.size then byteArrayReadU64 ix 10 else 0
      10 ≤ ix.size ∧ pflL.key ≠ pflS.key ∧
      m0.dex = dex.key ∧ pL0.dex = dex.key ∧ pS0.dex = dex.key ∧
      pL0.owner = ownerL.key ∧ ownerL.key ∈ sg ∧
      pS0.owner = ownerS.key ∧ ownerS.key ∈ sg ∧
      byteArrayRead ix 1 ≤ 4 ∧ 0 < byteArrayReadU64 ix 2 ∧ execPrice ≤ MAX_PRICE ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧
      (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pflL.key = some pL' ∧
      (runCore c pid ms sg ix).accts pflS.key = some pS' ∧
      dexMktBookOk d0 (Dex.readBytes d'.data) m0 (Market.readBytes m'.data) ∧
      pflBookOk (c.acctOrEmpty pflL.key).data pL'.data ∧
      pflBookOk (c.acctOrEmpty pflS.key).data pS'.data ∧
      (byteArrayRead ix 1 = 0 →
        tradeOpenGuards c.slot m0 execPrice
          (PortfolioHeader.readBytes pL'.data) (PortfolioHeader.readBytes pS'.data)) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pflL.key → k ≠ pflS.key →
        (runCore c pid ms sg ix).accts k = c.accts k)

/-- Op 11 (`IxOp.trade`) rejects calls missing either counterparty signature, aliasing
    `pflL.key = pflS.key`, or passing `execPrice > MAX_PRICE`, without mutating any account. -/
def TradeRejectsUnsignedOrAliased : Prop :=
  ∀ c pid dex mkt pflL ownerL pflS ownerS rest sg ix,
    let ms := dex :: mkt :: pflL :: ownerL :: pflS :: ownerS :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.trade →
    (ownerL.key ∉ sg ∨ ownerS.key ∉ sg ∨ pflL.key = pflS.key ∨
      (18 ≤ ix.size ∧ MAX_PRICE < byteArrayReadU64 ix 10)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 23 (`TradeWithMatcher`): DSL Auth, Matcher Quote/Header/IM, Solvency & Frame -/

/-- Any passing Op 23 (`IxOp.tradeWithMatcher`) on REAL `Percolator.Core.dispatch` under ANY
    `hCpi : VerifyCpiHandler` enforces valid offer count `1 ≤ k ≤ 8`, non-aliased portfolios,
    taker auth, LP-pinned external `matcherProg`/`matcherCtx`, post-CPI `matcherHeaderValid` and
    per-leg `matcherQuoteBound` (via `externalMatcherSpec` binding `maxQty`/`limitPrice`/fill),
    post-trade IM (`pflImOk`) on open legs, `dexBucketLedger` 5-bucket solvency, frozen DEX/market
    rules, `pflTotalsExact`, and exact non-interference outside the touched slots. -/
def TradeWithMatcherAuthSolvencyAndFrame : Prop :=
  ∀ c pid ms sg ix hCpi,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.tradeWithMatcher →
    coreOkWithCpi c pid ms sg ix hCpi = true →
    ∃ dex takerPfl takerOwner lpPfl matcherProg matcherCtx rest d' pT' pL',
      ms = dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest ∧
      let c' := runCoreWithCpi c pid ms sg ix hCpi
      let k := (byteArrayRead ix 1).toNat
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let pT0 := PortfolioHeader.readBytes (c.acctOrEmpty takerPfl.key).data
      let pL0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
      let preSeq := (MatcherRetHeader.readBytes (c.acctOrEmpty matcherCtx.key).data).seq
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 6 + k ≤ ms.length ∧ 2 + 18 * k ≤ ix.size ∧
      takerPfl.key ≠ lpPfl.key ∧ pT0.dex = dex.key ∧ pL0.dex = dex.key ∧
      pT0.owner = takerOwner.key ∧ takerOwner.key ∈ sg ∧
      pL0.matcherCtx = matcherCtx.key ∧ pL0.matcherCtx ≠ Pubkey.zero ∧
      (c.acctOrEmpty matcherProg.key).executable = true ∧ matcherProg.key ≠ pid ∧
      (c.acctOrEmpty matcherCtx.key).owner = matcherProg.key ∧
      16 + 16 * k ≤ (c.acctOrEmpty matcherCtx.key).data.size ∧
      c'.accts dex.key = some d' ∧ c'.accts takerPfl.key = some pT' ∧ c'.accts lpPfl.key = some pL' ∧
      (∀ mc', c'.accts matcherCtx.key = some mc' → 16 + 16 * k ≤ mc'.data.size →
        matcherHeaderValid (MatcherRetHeader.readBytes mc'.data) (preSeq + 1) ∧
        ∀ j, j < k → matcherQuoteBound ix mc'.data j) ∧
      ((matcherOfferAt ix (k - 1)).1 = 0 →
        pflImOk (PortfolioHeader.readBytes pT'.data) ∧
        pflImOk (PortfolioHeader.readBytes pL'.data)) ∧
      dexIdentFrozen d0 (Dex.readBytes d'.data) ∧
      (dexBucketLedger dex.key).total c'.accts = (dexBucketLedger dex.key).total c.accts ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      (PortfolioHeader.readBytes pT'.data).magic = pT0.magic ∧
      (PortfolioHeader.readBytes pT'.data).dex = pT0.dex ∧
      (PortfolioHeader.readBytes pL'.data).magic = pL0.magic ∧
      (PortfolioHeader.readBytes pL'.data).dex = pL0.dex ∧
      (pflTotalsExact (c.acctOrEmpty takerPfl.key).data → pflTotalsExact pT'.data) ∧
      (pflTotalsExact (c.acctOrEmpty lpPfl.key).data → pflTotalsExact pL'.data) ∧
      (∀ j, j < k → ∀ mkt, rest[j]? = some mkt →
        let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
        m0.dex = dex.key ∧ ∃ m', c'.accts mkt.key = some m' ∧ mktRulesFrozen m0 (Market.readBytes m'.data)) ∧
      (∀ key, key ≠ dex.key → key ≠ takerPfl.key → key ≠ lpPfl.key → key ≠ matcherCtx.key →
        (∀ j, j < k → ∀ mkt, rest[j]? = some mkt → key ≠ mkt.key) → c'.accts key = c.accts key)

/-- Op 23 rejects unsigned takers, bad/zero/unowned `matcherCtx`, non-executable/self `matcherProg`,
    or aliased `takerPfl = lpPfl`, leaving all accounts unchanged under any `hCpi`. -/
def TradeWithMatcherRejectsUnsignedOrBadMatcher : Prop :=
  ∀ c pid dex takerPfl takerOwner lpPfl matcherProg matcherCtx rest sg ix hCpi,
    let ms := dex :: takerPfl :: takerOwner :: lpPfl :: matcherProg :: matcherCtx :: rest
    let pL0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = IxOp.tradeWithMatcher →
    (takerOwner.key ∉ sg ∨ pL0.matcherCtx ≠ matcherCtx.key ∨ pL0.matcherCtx = Pubkey.zero ∨
      (c.acctOrEmpty matcherCtx.key).owner ≠ matcherProg.key ∨
      (c.acctOrEmpty matcherProg.key).executable = false ∨
      matcherProg.key = pid ∨ takerPfl.key = lpPfl.key) →
    coreOkWithCpi c pid ms sg ix hCpi = false ∧ (runCoreWithCpi c pid ms sg ix hCpi).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per promise) -/

def RefreshLegSafetyAndFrameNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0 p0 d' m' p',
    let ms := refreshLegMetas dex mkt pfl
    let ix := refreshLegIx
    AgaveTxBounds c ms [] ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.refreshLeg ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧ pflTotalsExact p0.data ∧
    (legAt p0.data 0).lastRefreshSlot ≠ c.slot ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧
    (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    (legAt p'.data 0).lastRefreshSlot = c.slot ∧
    dexMktBookOk (Dex.readBytes d0.data) (Dex.readBytes d'.data)
      (Market.readBytes m0.data) (Market.readBytes m'.data) ∧
    pflTotalsExact p'.data

def RefreshLegRejectsResolvedNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0,
    let ms := refreshLegMetas dex mkt pfl
    let ix := refreshLegFlagIx 1
    AgaveTxBounds c ms [] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.refreshLeg ∧
    c.accts dex = some d0 ∧ dexSolvent (Dex.readBytes d0.data) ∧
    c.accts mkt = some m0 ∧ (Market.readBytes m0.data).status = STATUS_ACTIVE ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    coreOk c pid ms [] refreshLegIx = true

def TradeAuthSolvencyAndFrameNV : Prop :=
  ∃ c pid dex mkt pflL ownerL pflS ownerS ix d0 m0 pL0 pS0 d' m' pL' pS',
    let ms := tradeMetas dex mkt pflL ownerL pflS ownerS
    let sg := [ownerL, ownerS]
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.trade ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts pflL = some pL0 ∧ c.accts pflS = some pS0 ∧
    (Market.readBytes m0.data).oiLong = 2 ∧ (Market.readBytes m0.data).activeLegs = 3 ∧
    coreOk c pid ms sg ix = true ∧
    (runCore c pid ms sg ix).accts dex = some d' ∧
    (runCore c pid ms sg ix).accts mkt = some m' ∧
    (runCore c pid ms sg ix).accts pflL = some pL' ∧
    (runCore c pid ms sg ix).accts pflS = some pS' ∧
    (Market.readBytes m'.data).oiLong = 1 ∧ (Market.readBytes m'.data).activeLegs = 2 ∧
    dexMktBookOk (Dex.readBytes d0.data) (Dex.readBytes d'.data)
      (Market.readBytes m0.data) (Market.readBytes m'.data)

def TradeRejectsUnsignedOrAliasedNV : Prop :=
  ∃ c pid dex mkt pflL ownerL pflS ownerS ix,
    let ms := tradeMetas dex mkt pflL ownerL pflS ownerS
    AgaveTxBounds c ms [ownerL] ix ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.trade ∧
    ownerS ∉ [ownerL] ∧
    coreOk c pid ms [ownerL] ix = false ∧ (runCore c pid ms [ownerL] ix).accts = c.accts ∧
    coreOk c pid ms [ownerL, ownerS] ix = true

def TradeWithMatcherAuthSolvencyAndFrameNV : Prop :=
  ∃ c pid dex takerPfl takerOwner lpPfl matcherProg matcherCtx mkt ix hCpi
      d0 m0 pT0 pL0 d' m' pT' pL',
    let ms := tradeWithMatcherMetas dex takerPfl takerOwner lpPfl matcherProg matcherCtx [mkt]
    let sg := [takerOwner]
    LocalTxSetup c ms sg ix pid ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧
    c.accts takerPfl = some pT0 ∧ c.accts lpPfl = some pL0 ∧
    (Market.readBytes m0.data).oiLong = 2 ∧
    (Market.readBytes m0.data).activeLegs = 3 ∧
    coreOkWithCpi c pid ms sg ix hCpi = true ∧
    (runCoreWithCpi c pid ms sg ix hCpi).accts dex = some d' ∧
    (runCoreWithCpi c pid ms sg ix hCpi).accts mkt = some m' ∧
    (runCoreWithCpi c pid ms sg ix hCpi).accts takerPfl = some pT' ∧
    (runCoreWithCpi c pid ms sg ix hCpi).accts lpPfl = some pL' ∧
    (Market.readBytes m'.data).oiLong = 1 ∧
    (Market.readBytes m'.data).activeLegs = 2 ∧
    dexBucketSum (Dex.readBytes d'.data) = dexBucketSum (Dex.readBytes d0.data) ∧
    mktRulesFrozen (Market.readBytes m0.data) (Market.readBytes m'.data)

def TradeWithMatcherRejectsUnsignedOrBadMatcherNV : Prop :=
  ∃ c pid dex takerPfl takerOwner lpPfl matcherProg matcherCtx mkt ix hCpi,
    let ms := tradeWithMatcherMetas dex takerPfl takerOwner lpPfl matcherProg matcherCtx [mkt]
    LocalTxSetup c ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher ∧
    takerOwner ∉ ([] : List Pubkey) ∧
    coreOkWithCpi c pid ms [] ix hCpi = false ∧
    (runCoreWithCpi c pid ms [] ix hCpi).accts = c.accts ∧
    coreOkWithCpi c pid ms [takerOwner] ix hCpi = true

/-! ### Master Trade & Liq Audit Bundle -/

def TradeAndLiqPromises : Prop :=
  RefreshLegSafetyAndFrame ∧ RefreshLegRejectsResolved ∧
  TradeAuthSolvencyAndFrame ∧ TradeRejectsUnsignedOrAliased ∧
  TradeWithMatcherAuthSolvencyAndFrame ∧ TradeWithMatcherRejectsUnsignedOrBadMatcher ∧
  RefreshLegSafetyAndFrameNV ∧ RefreshLegRejectsResolvedNV ∧
  TradeAuthSolvencyAndFrameNV ∧ TradeRejectsUnsignedOrAliasedNV ∧
  TradeWithMatcherAuthSolvencyAndFrameNV ∧ TradeWithMatcherRejectsUnsignedOrBadMatcherNV

end Percolator.Core.Audit
