import Percolator.Core.Audit.Withdraw
import Percolator.Core.Impl.SimpleOpsDsl

/-!
# Percolator.Core.Audit.WindDown

User-facing promises and paired `*NV` witnesses over REAL compiled `Percolator.Core.dispatch`
for CPI-free wind-down and settlement opcodes:
- Op 16 (`IxOp.resolveMarket`, `SimpleOps.handleResolveMarket`)
- Op 13 (`IxOp.clearDeadLeg`, `TradeAndLiqOps.handleClearDeadLeg`)
- Op 17 (`IxOp.claimResolved`, `TradeAndLiqOps.handleClaimResolved`)
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Core Percolator.Core.Impl

abbrev resolveMetas (dex mkt : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩]
abbrev crankMetas (dex mkt pfl : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]
abbrev opIx (op : UInt8) : ByteArray := ⟨#[op]⟩

/-- Frozen market configuration and authority keys preserved across wind-down/settlement ops. -/
structure MarketFrozenRules where
  dex             : Pubkey
  marketId        : UInt64
  oracleAuth      : Pubkey
  insuranceAuth   : Pubkey
  bufferAuth      : Pubkey
  rewardRecipient : Pubkey
  imBps           : UInt64
  mmBps           : UInt64
  liqFeeBps       : UInt64
  tradeFeeBps     : UInt64
  maxMoveBps      : UInt64
  maxOi           : UInt64
  minMm           : UInt64
  fundingCfg      : UInt64
  maxStaleness    : UInt64
  maxFrontBps     : UInt16
  deriving DecidableEq

def marketFrozenRules (m : Market) : MarketFrozenRules :=
  ⟨m.dex, m.marketId, m.oracleAuth, m.insuranceAuth, m.bufferAuth, m.rewardRecipient,
   m.imBps, m.mmBps, m.liqFeeBps, m.tradeFeeBps, m.maxMoveBps, m.maxOi, m.minMm,
   m.fundingCfg, m.maxStaleness, m.maxFrontBps⟩

def resolvedPayoutNat (m : Market) (l : Leg) : Nat :=
  if m.resolvedDen = 0 then 0 else l.posPnl.toNat * m.resolvedNum.toNat / m.resolvedDen.toNat

def deriveAdlNat (oi raw : UInt64) : Nat :=
  if raw = 0 ∨ raw ≤ oi then ADL_ONE.toNat else ADL_ONE.toNat * oi.toNat / raw.toNat

def legCloseCapNat (rawB oi raw : UInt64) : Nat :=
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi.toNat / raw.toNat

def closeSidePost (oi raw rawB : UInt64) (isWindDown : Bool) : UInt64 × UInt64 × UInt64 :=
  let r' := raw - rawB
  let oi' := if !isWindDown then oi else
    oi - (if oi = 0 ∨ raw = 0 then 0 else if rawB = raw then oi else UInt64.ofNat (rawB.toNat * oi.toNat / raw.toNat))
  (oi', r', UInt64.ofNat (deriveAdlNat oi' r'))

private abbrev clearSideCheck (st : UInt8) (rawB oi0 raw0 oi1 raw1 adl1 oOi0 oRaw0 oAdl0 oOi1 oRaw1 oAdl1 : UInt64) :
    Prop :=
  rawB ≤ raw0 ∧ (st = STATUS_ACTIVE → oi0 = 0 ∨ legCloseCapNat rawB oi0 raw0 = 0) ∧
  (oi1, raw1, adl1) = closeSidePost oi0 raw0 rawB (st == STATUS_WINDDOWN) ∧
  oOi1 = oOi0 ∧ oRaw1 = oRaw0 ∧ oAdl1 = oAdl0

def clearDeadLegMktStep (m0 m1 : Market) (l0 : Leg) : Prop :=
  1 ≤ m0.activeLegs ∧ m1.activeLegs = m0.activeLegs - 1 ∧
  (m1.status = m0.status ∨ (m0.status = STATUS_ACTIVE ∧ m1.status = STATUS_WINDDOWN)) ∧
  if l0.side = SIDE_LONG then
    clearSideCheck m0.status l0.rawBasis m0.oiLong m0.rawBasisLong m1.oiLong m1.rawBasisLong m1.adlLong
      m0.oiShort m0.rawBasisShort m0.adlShort m1.oiShort m1.rawBasisShort m1.adlShort
  else
    clearSideCheck m0.status l0.rawBasis m0.oiShort m0.rawBasisShort m1.oiShort m1.rawBasisShort m1.adlShort
      m0.oiLong m0.rawBasisLong m0.adlLong m1.oiLong m1.rawBasisLong m1.adlLong

/-- Exact 3-stage terminal dust & orphan sweep (`Kernels.sweepResolvedDust`) when `totalPosPnl = 0`. -/
def resolvedDustSweep (d : Dex) (m : Market) : Dex × Market :=
  let hasIns := decide (m.insuranceAuth ≠ Pubkey.zero)
  let hasBuf := decide (m.bufferAuth ≠ Pubkey.zero)
  let hasRew := decide (m.rewardRecipient ≠ Pubkey.zero)
  let (d1, m1) :=
    if m.realizedPool > 0 then
      let rp := m.realizedPool
      if hasIns then
        ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
         { m with realizedPool := 0, insurance := m.insurance + rp })
      else if hasRew then
        ({ d with totalResidual := d.totalResidual - rp, totalRewards := d.totalRewards + rp },
         { m with realizedPool := 0, rewardAccrued := m.rewardAccrued + rp })
      else
        ({ d with totalResidual := d.totalResidual - rp, totalInsurance := d.totalInsurance + rp },
         { m with realizedPool := 0, insurance := m.insurance + rp })
    else (d, m)
  let (d2, m2) :=
    if !hasIns && hasRew then
      if m1.insurance > 0 then
        ({ d1 with totalInsurance := d1.totalInsurance - m1.insurance, totalRewards := d1.totalRewards + m1.insurance },
         { m1 with insFronted := 0, insurance := 0, rewardAccrued := m1.rewardAccrued + m1.insurance })
      else (d1, { m1 with insFronted := 0 })
    else (d1, { m1 with insFronted := 0 })
  if !hasBuf && m2.buffer > 0 then
    if hasRew then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalRewards := d2.totalRewards + m2.buffer },
       { m2 with buffer := 0, rewardAccrued := m2.rewardAccrued + m2.buffer })
    else if hasIns then
      ({ d2 with totalBuffer := d2.totalBuffer - m2.buffer, totalInsurance := d2.totalInsurance + m2.buffer },
       { m2 with buffer := 0, insurance := m2.insurance + m2.buffer })
    else (d2, m2)
  else (d2, m2)

def pflLegSum (f : Leg → UInt64) (data : ByteArray) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j =>
    if (legAt data j).active = 0 then 0 else (f (legAt data j)).toNat).sum

def pflMarginExact (data : ByteArray) : Prop :=
  let h := PortfolioHeader.readBytes data
  h.totalLockedMm.toNat = pflLegSum Leg.lockedMm data ∧
  h.totalMm.toNat = pflLegSum Leg.cachedMm data ∧
  h.totalIm.toNat = pflLegSum Leg.cachedIm data ∧
  ∀ j : Nat, j < MAX_LEGS.toNat → (legAt data j).active = 0 ∨ (legAt data j).side = SIDE_FLAT →
    (legAt data j).cachedMm = 0 ∧ (legAt data j).cachedIm = 0 ∧ (legAt data j).lockedMm = 0

/-! ### Op 16 (`ResolveMarket`), Op 13 (`ClearDeadLeg`), Op 17 (`ClaimResolved`) -/

def ResolveMarketTransitions : Prop :=
  RefinesNEv IxOp.resolveMarket resolveMarketHandler ∧
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.resolveMarket → coreOk c pid ms sg ix = true →
    ∃ dex mkt rest d' m', ms = dex :: mkt :: rest ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      m0.dex = dex.key ∧ m0.status = STATUS_WINDDOWN ∧
      m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0 ∧ m0.activeLegs = 0 ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧ (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let mMid := { m0 with
        status := STATUS_RESOLVED, resolvedNum := min m0.realizedPool m0.totalPosPnl,
        resolvedDen := m0.totalPosPnl, insFronted := 0 }
      m1.status = STATUS_RESOLVED ∧ m1.resolvedNum = min m0.realizedPool m0.totalPosPnl ∧
      m1.resolvedDen = m0.totalPosPnl ∧ m1.resolvedNum ≤ m1.resolvedDen ∧ m1.insFronted = 0 ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧ d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (m0.totalPosPnl ≠ 0 → d1 = d0 ∧ m1 = mMid) ∧
      (m0.totalPosPnl = 0 → m1.realizedPool = 0 ∧ (d1, m1) = resolvedDustSweep d0 mMid) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → (runCore c pid ms sg ix).accts k = c.accts k)

def ResolveMarketRejectsInvalid : Prop :=
  ∀ c pid dex mkt rest sg ix, let ms := dex :: mkt :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.resolveMarket →
    (m0.status ≠ STATUS_WINDDOWN ∨ m0.oiLong ≠ 0 ∨ m0.oiShort ≠ 0 ∨
      m0.rawBasisLong ≠ 0 ∨ m0.rawBasisShort ≠ 0 ∨ m0.activeLegs ≠ 0) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def ClearDeadLegSettlesAndClears : Prop :=
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.clearDeadLeg → coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl rest d' m' p' i, ms = dex :: mkt :: pfl :: rest ∧ i < MAX_LEGS.toNat ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0Data := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      let l0 := legAt p0Data i
      m0.dex = dex.key ∧ p0.dex = dex.key ∧ (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      l0.active ≠ 0 ∧ l0.market = mkt.key ∧ l0.side ≠ SIDE_FLAT ∧ 0 < l0.rawBasis ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧ (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let l1 := legAt p'.data i
      m1.status ≠ STATUS_RESOLVED ∧ marketFrozenRules m1 = marketFrozenRules m0 ∧
      clearDeadLegMktStep m0 m1 l0 ∧
      l1.side = SIDE_FLAT ∧ l1.rawBasis = 0 ∧ l1.cachedMm = 0 ∧ l1.cachedIm = 0 ∧ l1.lockedMm = 0 ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → legAt p'.data j = legAt p0Data j) ∧
      (pflMarginExact p0Data → pflMarginExact p'.data) ∧ d1.vaultBalance = d0.vaultBalance ∧
      (dexSolvent d0 → dexSolvent d1) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → (runCore c pid ms sg ix).accts k = c.accts k)

def ClearDeadLegRejectsResolved : Prop :=
  ∀ c pid dex mkt pfl rest sg ix, let ms := dex :: mkt :: pfl :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.clearDeadLeg →
    (m0.status ≠ STATUS_ACTIVE ∧ m0.status ≠ STATUS_WINDDOWN) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

def ClaimResolvedPayoutAndSolvency : Prop :=
  ∀ c pid ms sg ix, LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimResolved → coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl rest d' m' p' i, ms = dex :: mkt :: pfl :: rest ∧ i < MAX_LEGS.toNat ∧
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0Data := (c.acctOrEmpty pfl.key).data
      let p0 := PortfolioHeader.readBytes p0Data
      let l0 := legAt p0Data i
      let pay := resolvedPayoutNat m0 l0
      m0.dex = dex.key ∧ p0.dex = dex.key ∧ m0.status = STATUS_RESOLVED ∧
      l0.active ≠ 0 ∧ l0.market = mkt.key ∧ l0.side = SIDE_FLAT ∧ l0.rawBasis = 0 ∧
      pay ≤ m0.realizedPool.toNat ∧ pay ≤ d0.totalResidual.toNat ∧ l0.posPnl ≤ m0.totalPosPnl ∧
      (runCore c pid ms sg ix).accts dex.key = some d' ∧ (runCore c pid ms sg ix).accts mkt.key = some m' ∧
      (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      let d1 := Dex.readBytes d'.data
      let m1 := Market.readBytes m'.data
      let p1 := PortfolioHeader.readBytes p'.data
      let dMid := { d0 with
        totalResidual := d0.totalResidual - UInt64.ofNat pay, totalCapital := d0.totalCapital + UInt64.ofNat pay }
      let mMid := { m0 with
        realizedPool := m0.realizedPool - UInt64.ofNat pay, totalPosPnl := m0.totalPosPnl - l0.posPnl }
      p1 = { p0 with capital := p0.capital + UInt64.ofNat pay } ∧ p1.capital.toNat = p0.capital.toNat + pay ∧
      (legAt p'.data i).posPnl = 0 ∧ (l0.lockedMm = 0 → (legAt p'.data i).active = 0) ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → j ≠ i → legAt p'.data j = legAt p0Data j) ∧
      m1.status = STATUS_RESOLVED ∧ m1.resolvedNum = m0.resolvedNum ∧ m1.resolvedDen = m0.resolvedDen ∧
      marketFrozenRules m1 = marketFrozenRules m0 ∧ m1.totalPosPnl = m0.totalPosPnl - l0.posPnl ∧
      m1.realizedPool.toNat ≤ m0.realizedPool.toNat - pay ∧
      (m0.totalPosPnl ≠ l0.posPnl → m1.realizedPool.toNat = m0.realizedPool.toNat - pay ∧ d1 = dMid ∧ m1 = mMid) ∧
      (m0.totalPosPnl = l0.posPnl → m1.realizedPool = 0 ∧ m1.insFronted = 0 ∧ (d1, m1) = resolvedDustSweep dMid mMid) ∧
      d1.vaultBalance = d0.vaultBalance ∧ (dexSolvent d0 → dexSolvent d1) ∧
      (∀ k, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → (runCore c pid ms sg ix).accts k = c.accts k)

def ClaimResolvedRejectsNonResolved : Prop :=
  ∀ c pid dex mkt pfl rest sg ix, let ms := dex :: mkt :: pfl :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = IxOp.claimResolved →
    m0.status ≠ STATUS_RESOLVED → coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (Ops 16, 13, 17) -/

def ResolveMarketTransitionsNV : Prop :=
  ∃ c pid dex mkt d0 m0 d' m',
    let ms := resolveMetas dex mkt
    let ix := opIx IxOp.resolveMarket
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ dexSolvent (Dex.readBytes d0.data) ∧
    (Market.readBytes m0.data).status = STATUS_WINDDOWN ∧ (Market.readBytes m0.data).insFronted ≠ 0 ∧
    coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧ (runCore c pid ms [] ix).accts mkt = some m' ∧
    (Market.readBytes m'.data).status = STATUS_RESOLVED ∧ (Market.readBytes m'.data).resolvedNum = 3 ∧
    (Market.readBytes m'.data).resolvedDen = 5 ∧ (Market.readBytes m'.data).insFronted = 0 ∧
    dexSolvent (Dex.readBytes d'.data)

def ResolveMarketRejectsInvalidNV : Prop :=
  ∃ cBad cGood pid dex mkt mBad mGood,
    let ms := resolveMetas dex mkt
    let ix := opIx IxOp.resolveMarket
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = IxOp.resolveMarket ∧
    cBad.accts mkt = some mBad ∧ cGood.accts mkt = some mGood ∧
    (Market.readBytes mBad.data).status = STATUS_WINDDOWN ∧ (Market.readBytes mBad.data).oiLong ≠ 0 ∧
    coreOk cBad pid ms [] ix = false ∧ (runCore cBad pid ms [] ix).accts = cBad.accts ∧
    coreOk cGood pid ms [] ix = true

private abbrev CrankRejectNV (op : UInt8) (badSt goodSt : UInt8) : Prop :=
  ∃ cBad cGood pid dex mkt pfl mBad mGood,
    let ms := crankMetas dex mkt pfl
    let ix := opIx op
    LocalTxSetup cBad ms [] ix pid ∧ LocalTxSetup cGood ms [] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = op ∧
    cBad.accts mkt = some mBad ∧ cGood.accts mkt = some mGood ∧
    (Market.readBytes mBad.data).status = badSt ∧ (Market.readBytes mGood.data).status = goodSt ∧
    coreOk cBad pid ms [] ix = false ∧ (runCore cBad pid ms [] ix).accts = cBad.accts ∧
    coreOk cGood pid ms [] ix = true

def ClearDeadLegSettlesAndClearsNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0 p0 d' m' p',
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.clearDeadLeg
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.clearDeadLeg ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧ (Market.readBytes m0.data).activeLegs = 1 ∧
    (legAt p0.data 0).side ≠ SIDE_FLAT ∧ 0 < (legAt p0.data 0).rawBasis ∧ coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧ (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧ Dex.readBytes d'.data = Dex.readBytes d0.data ∧
    (Market.readBytes m'.data).activeLegs = 0 ∧ (legAt p'.data 0).active = 0 ∧
    (legAt p'.data 0).side = SIDE_FLAT ∧ dexSolvent (Dex.readBytes d'.data)

def ClearDeadLegRejectsResolvedNV : Prop := CrankRejectNV IxOp.clearDeadLeg STATUS_RESOLVED STATUS_ACTIVE

def ClaimResolvedPayoutAndSolvencyNV : Prop :=
  ∃ c pid dex mkt pfl d0 m0 p0 d' m' p',
    let ms := crankMetas dex mkt pfl
    let ix := opIx IxOp.claimResolved
    LocalTxSetup c ms [] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimResolved ∧
    c.accts dex = some d0 ∧ c.accts mkt = some m0 ∧ c.accts pfl = some p0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧ (Market.readBytes m0.data).status = STATUS_RESOLVED ∧
    (legAt p0.data 0).posPnl = 4 ∧ coreOk c pid ms [] ix = true ∧
    (runCore c pid ms [] ix).accts dex = some d' ∧ (runCore c pid ms [] ix).accts mkt = some m' ∧
    (runCore c pid ms [] ix).accts pfl = some p' ∧
    (PortfolioHeader.readBytes p'.data).capital = (PortfolioHeader.readBytes p0.data).capital + 4 ∧
    (legAt p'.data 0).active = 0 ∧
    (Market.readBytes m'.data).totalPosPnl = (Market.readBytes m0.data).totalPosPnl - 4 ∧
    (Market.readBytes m'.data).realizedPool = (Market.readBytes m0.data).realizedPool - 4 ∧
    dexSolvent (Dex.readBytes d'.data)

def ClaimResolvedRejectsNonResolvedNV : Prop := CrankRejectNV IxOp.claimResolved STATUS_ACTIVE STATUS_RESOLVED

def WindDownPromises : Prop :=
  ResolveMarketTransitions ∧ ResolveMarketRejectsInvalid ∧ ClearDeadLegSettlesAndClears ∧
  ClearDeadLegRejectsResolved ∧ ClaimResolvedPayoutAndSolvency ∧ ClaimResolvedRejectsNonResolved ∧
  ResolveMarketTransitionsNV ∧ ResolveMarketRejectsInvalidNV ∧ ClearDeadLegSettlesAndClearsNV ∧
  ClearDeadLegRejectsResolvedNV ∧ ClaimResolvedPayoutAndSolvencyNV ∧ ClaimResolvedRejectsNonResolvedNV

end Percolator.Core.Audit
