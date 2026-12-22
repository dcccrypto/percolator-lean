import Percolator.Core.Impl.LiquidateDsl
import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Dispatch
import Percolator.Layout

/-!
# Percolator.Core.Audit.LiquidateDsl

User-facing promises directly over REAL compiled `Percolator.Core.dispatch`
(`executeChainTxn c pid Percolator.Core.dispatch ms sg ix`) for Op 12 (`IxOp.liquidate`,
`Impl.handleLiquidateDsl`), plus 1-to-1 concrete outer-existential (`∃`) non-vacuity
witnesses covering Mode 0 bankruptcy/ADL, Mode 1 full takeover, Mode 1 partial
(`reqQty = 500_000`), and guard rejection.
-/
namespace Percolator.Core.Audit

open LeanSVM LeanSVM.Svm.Decl LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Impl

/-- Shared base-prefix custody and linkage invariants for Op 12 (`IxOp.liquidate`). -/
def liqBaseLinked (c : Chain) (dex mkt pfl liqTok mint vault tok : TxAccMeta) : Prop :=
  let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
  let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
  let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
  m0.dex = dex.key ∧ p0.dex = dex.key ∧ m0.status = STATUS_ACTIVE ∧
  mint.key = d0.quoteMint ∧ vault.key = d0.vaultPda ∧ liqTok.key ≠ vault.key ∧
  (tok.key = splTokenProgId ∨ tok.key = splToken2022ProgId)

/-- Closed-form ADL-adjusted effective quantity (`effQtyCeil`) for `rawB` on `side` of `m`. -/
def liqEffQtyCeilNat (m : Market) (side : UInt8) (rawB : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else ceilDiv (rawB.toNat * oi) raw

/-- Closed-form floor closeable quantity (`legCloseCap`) for `rawB` on `side` of `m`. -/
def liqLegCloseCapNat (m : Market) (side : UInt8) (rawB : UInt64) : Nat :=
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  if raw = 0 then 0 else if oi ≥ raw then rawB.toNat else rawB.toNat * oi / raw

/-- Closed-form liquidation fee cap (`⌊ceil(closeEff · markPrice / POS_SCALE) · liqFeeBps / BPS_DEN⌋`). -/
def liqMaxFeeNat (m : Market) (side : UInt8) (closeQty : UInt64) : Nat :=
  let closeEff := liqEffQtyCeilNat m side closeQty
  let notional := ceilDiv (closeEff * m.markPrice.toNat) POS_SCALE.toNat
  notional * m.liqFeeBps.toNat / BPS_DEN.toNat

/-- Closed-form maintenance margin (`syncLegMargins` `newMm`) for an active leg `(side, rawB)` on `m`. -/
def liqLegMmNat (m : Market) (side : UInt8) (rawB : UInt64) : Nat :=
  let eff := liqEffQtyCeilNat m side rawB
  let oi := if side = SIDE_LONG then m.oiLong.toNat else m.oiShort.toNat
  let raw := if side = SIDE_LONG then m.rawBasisLong.toNat else m.rawBasisShort.toNat
  let base :=
    if eff = 0 then 0
    else
      let notional := ceilDiv (eff * m.markPrice.toNat) POS_SCALE.toNat
      let req := ceilDiv (notional * m.mmBps.toNat) BPS_DEN.toNat
      let dust := if raw = 0 ∨ oi ≥ raw then 0 else (eff - 1) / 2_000_000 + 1
      Nat.max (req + dust) m.minMm.toNat
  if side ≠ SIDE_FLAT ∧ 0 < rawB.toNat then Nat.max base m.minMm.toNat else base

/-- Active side funding index (`kLong` or `kShort`) for leg `l` on market `m`. -/
abbrev liqKSide (m : Market) (l : Leg) : UInt64 :=
  if l.side = SIDE_LONG then m.kLong else m.kShort

/-- Pure ceiling raw funding loss for leg `l` against market `m`. -/
abbrev liqRawLossNat (m : Market) (l : Leg) : Nat :=
  ceilDiv (l.rawBasis.toNat * (l.entryK - liqKSide m l).toNat) (POS_SCALE.toNat * K_SCALE.toNat)

/-- Pre-state settled-equity lower bound after `settleAndRefreshLeg` with `shortfall = 0`
    (exact on loss and flat, and `≤` settled equity on gain). -/
def liqSettledEquityMinNat (m0 : Market) (p0 : PortfolioHeader) (l0 : Leg) : Nat :=
  let base := p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat
  if liqKSide m0 l0 < l0.entryK then base - Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) else base

/-- Sum of `cachedMm` over all active non-flat sibling legs `k ≠ j` in portfolio bytes `pData`. -/
def liqOtherMmSumNat (pData : ByteArray) (j : Nat) : Nat :=
  (List.range MAX_LEGS.toNat).foldl (fun acc k =>
    if k = j then acc
    else
      let l := legAt pData k
      if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT then acc + l.cachedMm.toNat else acc) 0

/-- Sum of `lockedMm` over all active non-flat non-bankrupt sibling legs `k ≠ j` in `pData`. -/
def liqOtherLockSumNat (pData : ByteArray) (j : Nat) : Nat :=
  (List.range MAX_LEGS.toNat).foldl (fun acc k =>
    if k = j then acc
    else
      let l := legAt pData k
      if l.active ≠ 0 ∧ l.side ≠ SIDE_FLAT ∧ l.bankruptMark = 0 then acc + l.lockedMm.toNat else acc) 0

/-- Credited portion of `posPnl` against market `m` at `slot`, matching `Kernels.creditedLegPnl`:
    full `posPnl` on `STATUS_ACTIVE` with fresh oracle (`mktOracleFresh`), else `0`. -/
def liqCreditedPnlNat (m : Market) (posPnl : UInt64) (slot : UInt64) : Nat :=
  if posPnl = 0 then 0
  else if m.status = STATUS_ACTIVE ∧ mktOracleFresh m slot then posPnl.toNat else 0

/-- Sum of `liqCreditedPnlNat` over all active sibling legs `k ≠ j` (open non-bankrupt OR flat
    with `posPnl > 0`) resolved against `c` at `c.slot`. -/
def liqOtherCredPnlSumNat (c : Chain) (pData : ByteArray) (j : Nat) : Nat :=
  (List.range MAX_LEGS.toNat).foldl (fun acc k =>
    if k = j then acc
    else
      let l := legAt pData k
      if l.active ≠ 0 ∧ (l.side = SIDE_FLAT ∨ l.bankruptMark = 0) then
        let mk := Market.readBytes (c.acctOrEmpty l.market).data
        acc + liqCreditedPnlNat mk l.posPnl c.slot
      else acc) 0

/-- Every active non-flat leg in portfolio bytes `pData` was refreshed at `slot`. -/
def liqLegsFreshAt (slot : UInt64) (pData : ByteArray) : Prop :=
  ∀ k < MAX_LEGS.toNat,
    let l := legAt pData k
    l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = slot

/-- Every portfolio leg slot other than `idx` is bit-for-bit preserved from `d0` to `d1`. -/
abbrev legsFramedExcept (d0 d1 : ByteArray) (idx : Nat) : Prop :=
  ∀ k < MAX_LEGS.toNat, k ≠ idx → legAt d1 k = legAt d0 k

/-- Exact SPL token custody flow (`vault → liqTok`) for Op 12 liquidation fee payout. -/
def liqSplFlow (c c' : Chain) (vault liqTok : Pubkey) (fee : UInt64) : Prop :=
  (0 < fee → splXfer c c' vault liqTok fee) ∧
  (fee = 0 →
    (∀ v0, c.accts vault = some v0 → c'.accts vault = some v0) ∧
    (∀ l0, c.accts liqTok = some l0 → c'.accts liqTok = some l0) ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount ∧
    (c'.acctOrEmpty liqTok).splAmount = (c.acctOrEmpty liqTok).splAmount)

/-! ### Op 12 Mode 0 (`Liquidate`): Bankruptcy ADL / Wind-Down, `DslLedger` Solvency & Frame -/

def LiquidateMode0BankruptcySafety : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    (ix.size < 2 ∨ byteArrayRead ix 1 = 0) →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok rest d' m' p',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      let c' := runCore c pid ms sg ix
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      mktOracleFresh m0 c.slot ∧
      c'.accts dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance = d0.vaultBalance ∧
      liqSplFlow c c' vault.key liqTok.key (d0.vaultBalance - d1.vaultBalance) ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total c'.accts ≤ d1.vaultBalance.toNat) ∧
      c'.accts mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      (m1.status = STATUS_ACTIVE ∨ m1.status = STATUS_WINDDOWN) ∧
      (m1.status = STATUS_ACTIVE → 0 < m1.oiLong ∧ 0 < m1.oiShort →
        ADL_MIN ≤ m1.adlLong ∧ ADL_MIN ≤ m1.adlShort) ∧
      (m0.oiLong ≤ m0.rawBasisLong ∧ m0.oiShort ≤ m0.rawBasisShort →
        m1.oiLong ≤ m1.rawBasisLong ∧ m1.oiShort ≤ m1.rawBasisShort) ∧
      mktRulesFrozen m0 m1 ∧
      c'.accts pfl.key = some p' ∧
      liqLegsFreshAt c.slot p'.data ∧
      (∃ j < MAX_LEGS.toNat,
        let p1 := PortfolioHeader.readBytes p'.data
        let l0 := legAt (c.acctOrEmpty pfl.key).data j
        let l1 := legAt p'.data j
        let sfNat := Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) -
          (p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat)
        let fee := d0.vaultBalance - d1.vaultBalance
        l0.active ≠ 0 ∧ l0.marketId = m0.marketId ∧ l0.side ≠ SIDE_FLAT ∧ 0 < l0.rawBasis ∧
        liqKSide m0 l0 < l0.entryK ∧
        0 < sfNat ∧
        m1.buffer.toNat = m0.buffer.toNat - Nat.min sfNat m0.buffer.toNat ∧
        m0.insurance ≤ m1.insurance ∧
        (m0.insFronted = 0 → m1.insurance = m0.insurance) ∧
        fee.toNat ≤ liqMaxFeeNat m0 l0.side l0.rawBasis ∧
        p1.capital = 0 ∧ l1.rawBasis = 0 ∧ l1.active = 0 ∧ l1.side = SIDE_FLAT ∧
        legsFramedExcept (c.acctOrEmpty pfl.key).data p'.data j) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key → k ≠ liqTok.key → k ≠ vault.key →
        c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

/-! ### Op 12 Mode 1 (`Liquidate`): Taker Auth, IM, Fee Cap, Partial Remainder (#107), Solvency & Frame -/

def LiquidateMode1TakeoverAndPartial : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → VaultLive c ms → pid ≠ splToken2022ProgId →
    2 ≤ ix.size → byteArrayRead ix 0 = IxOp.liquidate → byteArrayRead ix 1 = 1 →
    coreOk c pid ms sg ix = true →
    ∃ dex mkt pfl liqTok mint vault tok liqPfl liqOwner tail d' m' p' lp',
      ms = dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: liqPfl :: liqOwner :: tail ∧
      liqBaseLinked c dex mkt pfl liqTok mint vault tok ∧
      liqPfl.key ≠ pfl.key ∧ metaIsWritable ms liqPfl.key = true ∧ liqOwner.key ∈ sg ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).dex = dex.key ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty liqPfl.key).data).owner = liqOwner.key ∧
      let c' := runCore c pid ms sg ix
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
      mktOracleFresh m0 c.slot ∧
      c'.accts dex.key = some d' ∧
      let d1 := Dex.readBytes d'.data
      d1.vaultBalance ≤ d0.vaultBalance ∧
      liqSplFlow c c' vault.key liqTok.key (d0.vaultBalance - d1.vaultBalance) ∧
      (dexSolvent d0 → (dexLiabilityLedger dex.key).total c'.accts ≤ d1.vaultBalance.toNat) ∧
      c'.accts mkt.key = some m' ∧
      let m1 := Market.readBytes m'.data
      m1.oiLong = m0.oiLong ∧ m1.oiShort = m0.oiShort ∧
      m1.rawBasisLong = m0.rawBasisLong ∧ m1.rawBasisShort = m0.rawBasisShort ∧
      m1.adlLong = m0.adlLong ∧ m1.adlShort = m0.adlShort ∧ mktRulesFrozen m0 m1 ∧
      c'.accts pfl.key = some p' ∧
      c'.accts liqPfl.key = some lp' ∧
      liqLegsFreshAt c.slot p'.data ∧
      let p1 := PortfolioHeader.readBytes p'.data
      let lp1 := PortfolioHeader.readBytes lp'.data
      lp1.totalIm.toNat ≤ lp1.capital.toNat + lp1.totalLockedMm.toNat ∧
      (∃ j < MAX_LEGS.toNat, ∃ tSlot < MAX_LEGS.toNat, ∃ closeQty,
        let p0Data := (c.acctOrEmpty pfl.key).data
        let l0 := legAt p0Data j
        let l1 := legAt p'.data j
        let tl0 := legAt (c.acctOrEmpty liqPfl.key).data tSlot
        let tl1 := legAt lp'.data tSlot
        let fee := d0.vaultBalance - d1.vaultBalance
        let postAvail := p1.capital.toNat + l1.lockedMm.toNat
        let totMm := liqLegMmNat m0 l0.side l0.rawBasis + liqOtherMmSumNat p0Data j
        l0.active ≠ 0 ∧ l0.marketId = m0.marketId ∧
        0 < closeQty ∧ closeQty ≤ l0.rawBasis ∧
        liqSettledEquityMinNat m0 p0 l0 + liqOtherLockSumNat p0Data j +
          liqOtherCredPnlSumNat c p0Data j < totMm ∧
        postAvail + fee.toNat + (if 0 < l1.rawBasis then l1.posPnl.toNat else 0) +
          liqOtherLockSumNat p0Data j + liqOtherCredPnlSumNat c p0Data j < totMm ∧
        l1.rawBasis = l0.rawBasis - closeQty ∧
        legsFramedExcept (c.acctOrEmpty pfl.key).data p'.data j ∧
        legsFramedExcept (c.acctOrEmpty liqPfl.key).data lp'.data tSlot ∧
        tl1.active ≠ 0 ∧ tl1.side = l0.side ∧
        tl1.rawBasis.toNat = (if tl0.active = 0 then 0 else tl0.rawBasis.toNat) + closeQty.toNat ∧
        fee.toNat = Nat.min (liqMaxFeeNat m0 l0.side closeQty) (postAvail + fee.toNat) ∧
        (10 ≤ ix.size → 0 < byteArrayReadU64 ix 2 → 0 < l1.rawBasis →
          closeQty = byteArrayReadU64 ix 2) ∧
        (0 < l1.rawBasis →
          0 < liqLegCloseCapNat m0 l0.side l1.rawBasis ∧
          0 < liqEffQtyCeilNat m0 l0.side l1.rawBasis ∧
          0 < postAvail ∧
          l1.cachedMm.toNat ≤ postAvail + l1.posPnl.toNat ∧
          m0.minMm ≤ l1.cachedMm)) ∧
      (∀ k a, k ≠ dex.key → k ≠ mkt.key → k ≠ pfl.key →
        k ≠ liqTok.key → k ≠ vault.key → k ≠ liqPfl.key →
        c.accts k = some a →
        ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)

/-! ### Op 12 (`Liquidate`): Guard Coverage (Bad Mode / Non-Active / Alias / Unsigned Mode 1) -/

def LiquidateRejectsInvalid : Prop :=
  ∀ c pid dex mkt pfl liqTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    ((2 ≤ ix.size ∧ 1 < byteArrayRead ix 1) ∨
      (Market.readBytes (c.acctOrEmpty mkt.key).data).status ≠ STATUS_ACTIVE ∨
      liqTok.key = vault.key ∨
      (2 ≤ ix.size ∧ byteArrayRead ix 1 = 1 ∧
        (rest.length < 2 ∨
          ∀ liqPfl liqOwner tail, rest = liqPfl :: liqOwner :: tail → liqOwner.key ∉ sg))) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Op 12 (`Liquidate`): Reject Stale Oracle (106), Stale Other Leg (122), or Healthy Victim (116) -/

def LiquidateRejectsHealthyOrStale : Prop :=
  ∀ c pid dex mkt pfl liqTok mint vault tok rest sg ix,
    let ms := dex :: mkt :: pfl :: liqTok :: mint :: vault :: tok :: rest
    let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
    let p0 := PortfolioHeader.readBytes (c.acctOrEmpty pfl.key).data
    AgaveTxBounds c ms sg ix →
    0 < ix.size → byteArrayRead ix 0 = IxOp.liquidate →
    (¬ mktOracleFresh m0 c.slot ∨
      (∃ k < MAX_LEGS.toNat,
        let lk := legAt (c.acctOrEmpty pfl.key).data k
        lk.active ≠ 0 ∧ lk.side ≠ SIDE_FLAT ∧ lk.marketId ≠ m0.marketId ∧
        lk.lastRefreshSlot ≠ c.slot) ∨
      (∀ j < MAX_LEGS.toNat,
        let p0Data := (c.acctOrEmpty pfl.key).data
        let l0 := legAt p0Data j
        let loss := if liqKSide m0 l0 < l0.entryK then Nat.min (liqRawLossNat m0 l0) (2 ^ 64 - 1) else 0
        l0.active ≠ 0 → l0.marketId = m0.marketId → l0.side ≠ SIDE_FLAT → 0 < l0.rawBasis →
        loss ≤ p0.capital.toNat + l0.lockedMm.toNat + l0.posPnl.toNat ∧
        liqLegMmNat m0 l0.side l0.rawBasis + liqOtherMmSumNat p0Data j ≤
          liqSettledEquityMinNat m0 p0 l0 +
            liqOtherLockSumNat p0Data j + liqOtherCredPnlSumNat c p0Data j)) →
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (All Arms & Reject Codes) -/

def LiquidateMode0BankruptcySafetyNV : Prop :=
  ∃ cA cF4 pid dex mkt mkt2 pfl liqTok mint vault
      d0 m0A p0A v0 lt0 dA' mA' pA' vA' ltA' m0F4 dF4' mF4' pF4',
    let msA := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId none [mkt2]
    let msF4 := liquidateMetas dex mkt pfl liqTok mint vault
    let ix := liquidateIx 0 0
    let cA' := runCore cA pid msA [] ix
    let cF4' := runCore cF4 pid msF4 [] ix
    LocalTxSetup cA msA [] ix pid ∧ VaultLive cA msA ∧ pid ≠ splToken2022ProgId ∧
    cA.accts dex = some d0 ∧ cA.accts mkt = some m0A ∧ cA.accts pfl = some p0A ∧
    cA.accts vault = some v0 ∧ cA.accts liqTok = some lt0 ∧
    dexSolvent (Dex.readBytes d0.data) ∧
    (legAt p0A.data 1).active ≠ 0 ∧
    coreOk cA pid msA [] ix = true ∧
    cA'.accts dex = some dA' ∧ cA'.accts mkt = some mA' ∧ cA'.accts pfl = some pA' ∧
    cA'.accts vault = some vA' ∧ cA'.accts liqTok = some ltA' ∧
    (Dex.readBytes dA'.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance ∧
    vA'.splAmount = v0.splAmount ∧ ltA'.splAmount = lt0.splAmount ∧
    (Market.readBytes mA'.data).status = STATUS_ACTIVE ∧
    (Market.readBytes mA'.data).oiLong < (Market.readBytes m0A.data).oiLong ∧
    (Market.readBytes mA'.data).buffer < (Market.readBytes m0A.data).buffer ∧
    (Market.readBytes mA'.data).insurance = (Market.readBytes m0A.data).insurance ∧
    ADL_MIN ≤ (Market.readBytes mA'.data).adlLong ∧ ADL_MIN ≤ (Market.readBytes mA'.data).adlShort ∧
    (PortfolioHeader.readBytes pA'.data).capital = 0 ∧
    (legAt pA'.data 0).rawBasis = 0 ∧ (legAt pA'.data 0).active = 0 ∧
    legAt pA'.data 1 = legAt p0A.data 1 ∧
    LocalTxSetup cF4 msF4 [] ix pid ∧ VaultLive cF4 msF4 ∧
    cF4.accts mkt = some m0F4 ∧ (Market.readBytes m0F4.data).status = STATUS_ACTIVE ∧
    coreOk cF4 pid msF4 [] ix = true ∧
    cF4'.accts dex = some dF4' ∧ cF4'.accts mkt = some mF4' ∧ cF4'.accts pfl = some pF4' ∧
    (Market.readBytes mF4'.data).status = STATUS_WINDDOWN ∧
    0 < (Market.readBytes mF4'.data).buffer ∧
    (Market.readBytes mF4'.data).oiLong < (Market.readBytes m0F4.data).oiLong ∧
    (legAt pF4'.data 0).rawBasis = 0

def LiquidateMode1TakeoverAndPartialNV : Prop :=
  ∃ cF cP cCap cEq pid dex mkt mkt2 pfl liqTok mint vault liqPfl liqOwner
      d0 m0 v0 lt0 p0F d' pF' lpF' vF' ltF' p0 dP' pP' lpP' vP' ltP'
      p0Cap dCap' pCap' vCap' ltCap' lpEq',
    let msF := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner)) [mkt2]
    let ms := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner))
    let ixF := liquidateIx 1 0
    let ixP := liquidateIx 1 500_000
    let cF' := runCore cF pid msF [liqOwner] ixF
    let cP' := runCore cP pid ms [liqOwner] ixP
    let cCap' := runCore cCap pid ms [liqOwner] ixF
    let cEq' := runCore cEq pid ms [liqOwner] ixF
    let feeF := (Dex.readBytes d0.data).vaultBalance - (Dex.readBytes d'.data).vaultBalance
    let feeP := (Dex.readBytes d0.data).vaultBalance - (Dex.readBytes dP'.data).vaultBalance
    let feeCap := (Dex.readBytes d0.data).vaultBalance - (Dex.readBytes dCap'.data).vaultBalance
    LocalTxSetup cF msF [liqOwner] ixF pid ∧ VaultLive cF msF ∧ pid ≠ splToken2022ProgId ∧
    cF.accts dex = some d0 ∧ cF.accts mkt = some m0 ∧ cF.accts pfl = some p0F ∧
    cF.accts vault = some v0 ∧ cF.accts liqTok = some lt0 ∧
    0 < (Market.readBytes m0.data).liqFeeBps ∧
    (legAt p0F.data 1).active ≠ 0 ∧
    coreOk cF pid msF [liqOwner] ixF = true ∧
    cF'.accts dex = some d' ∧ cF'.accts pfl = some pF' ∧ cF'.accts liqPfl = some lpF' ∧
    cF'.accts vault = some vF' ∧ cF'.accts liqTok = some ltF' ∧
    0 < feeF ∧ vF'.splAmount = v0.splAmount - feeF ∧ ltF'.splAmount = lt0.splAmount + feeF ∧
    (legAt pF'.data 0).rawBasis = 0 ∧ legAt pF'.data 1 = legAt p0F.data 1 ∧
    0 < (legAt lpF'.data 0).rawBasis ∧
    LocalTxSetup cP ms [liqOwner] ixP pid ∧ VaultLive cP ms ∧
    cP.accts dex = some d0 ∧ cP.accts pfl = some p0 ∧ cP.accts vault = some v0 ∧ cP.accts liqTok = some lt0 ∧
    coreOk cP pid ms [liqOwner] ixP = true ∧
    cP'.accts dex = some dP' ∧ cP'.accts pfl = some pP' ∧ cP'.accts liqPfl = some lpP' ∧
    cP'.accts vault = some vP' ∧ cP'.accts liqTok = some ltP' ∧
    0 < feeP ∧ vP'.splAmount = v0.splAmount - feeP ∧ ltP'.splAmount = lt0.splAmount + feeP ∧
    0 < (legAt pP'.data 0).rawBasis ∧
    (legAt pP'.data 0).rawBasis = (legAt p0.data 0).rawBasis - 500_000 ∧
    (legAt lpP'.data 0).rawBasis = 500_000 ∧
    LocalTxSetup cCap ms [liqOwner] ixF pid ∧ VaultLive cCap ms ∧
    cCap.accts dex = some d0 ∧ cCap.accts mkt = some m0 ∧ cCap.accts pfl = some p0Cap ∧
    cCap.accts vault = some v0 ∧ cCap.accts liqTok = some lt0 ∧
    coreOk cCap pid ms [liqOwner] ixF = true ∧
    cCap'.accts dex = some dCap' ∧ cCap'.accts pfl = some pCap' ∧
    cCap'.accts vault = some vCap' ∧ cCap'.accts liqTok = some ltCap' ∧
    0 < feeCap ∧ feeCap.toNat < liqMaxFeeNat (Market.readBytes m0.data) SIDE_LONG (legAt p0Cap.data 0).rawBasis ∧
    (PortfolioHeader.readBytes pCap'.data).capital = 0 ∧
    vCap'.splAmount = v0.splAmount - feeCap ∧ ltCap'.splAmount = lt0.splAmount + feeCap ∧
    LocalTxSetup cEq ms [liqOwner] ixF pid ∧ VaultLive cEq ms ∧
    coreOk cEq pid ms [liqOwner] ixF = true ∧
    cEq'.accts liqPfl = some lpEq' ∧
    (PortfolioHeader.readBytes lpEq'.data).totalIm.toNat =
      (PortfolioHeader.readBytes lpEq'.data).capital.toNat +
        (PortfolioHeader.readBytes lpEq'.data).totalLockedMm.toNat

def LiquidateRejectsInvalidNV : Prop :=
  ∃ c pid dex mkt pfl liqTok mint vault liqPfl liqOwner,
    let ms := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner))
    let msAlias := liquidateMetas dex mkt pfl vault mint vault splTokenProgId (some (liqPfl, liqOwner))
    let ix := liquidateIx 1 0
    AgaveTxBounds c ms [] ix ∧
    coreOk c pid ms [] ix = false ∧ (runCore c pid ms [] ix).accts = c.accts ∧
    AgaveTxBounds c msAlias [liqOwner] ix ∧
    coreOk c pid msAlias [liqOwner] ix = false ∧
    (runCore c pid msAlias [liqOwner] ix).accts = c.accts

def LiquidateRejectsHealthyOrStaleNV : Prop :=
  ∃ cOrac cLeg cHlth cCross pid dex mkt mkt2 pfl liqTok mint vault liqPfl liqOwner,
    let ms := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner))
    let msCross := liquidateMetas dex mkt pfl liqTok mint vault splTokenProgId (some (liqPfl, liqOwner)) [mkt2]
    let ix := liquidateIx 1 0
    AgaveTxBounds cOrac ms [liqOwner] ix ∧
    ¬ mktOracleFresh (Market.readBytes (cOrac.acctOrEmpty mkt).data) cOrac.slot ∧
    (Percolator.Core.entrypoint ACC_MEM_LO (serializeTx cOrac ms [liqOwner] ix pid)).1 = PErr.oracleStale ∧
    coreOk cOrac pid ms [liqOwner] ix = false ∧ (runCore cOrac pid ms [liqOwner] ix).accts = cOrac.accts ∧
    AgaveTxBounds cLeg ms [liqOwner] ix ∧
    (legAt (cLeg.acctOrEmpty pfl).data 1).active ≠ 0 ∧
    (legAt (cLeg.acctOrEmpty pfl).data 1).lastRefreshSlot ≠ cLeg.slot ∧
    (Percolator.Core.entrypoint ACC_MEM_LO (serializeTx cLeg ms [liqOwner] ix pid)).1 = PErr.stalePortfolioLeg ∧
    coreOk cLeg pid ms [liqOwner] ix = false ∧ (runCore cLeg pid ms [liqOwner] ix).accts = cLeg.accts ∧
    AgaveTxBounds cHlth ms [liqOwner] ix ∧
    (Percolator.Core.entrypoint ACC_MEM_LO (serializeTx cHlth ms [liqOwner] ix pid)).1 = PErr.positionHealthy ∧
    coreOk cHlth pid ms [liqOwner] ix = false ∧ (runCore cHlth pid ms [liqOwner] ix).accts = cHlth.accts ∧
    AgaveTxBounds cCross msCross [liqOwner] ix ∧
    let p0CData := (cCross.acctOrEmpty pfl).data
    let m0C := Market.readBytes (cCross.acctOrEmpty mkt).data
    let m1C := Market.readBytes (cCross.acctOrEmpty mkt2).data
    let p0C := PortfolioHeader.readBytes p0CData
    let l0C := legAt p0CData 0
    let l1C := legAt p0CData 1
    m1C.status = STATUS_ACTIVE ∧ m1C.realizedPool = 0 ∧
    m1C.totalPosPnl = l1C.posPnl ∧ 0 < l1C.posPnl ∧
    liqSettledEquityMinNat m0C p0C l0C < liqLegMmNat m0C l0C.side l0C.rawBasis ∧
    liqLegMmNat m0C l0C.side l0C.rawBasis + liqOtherMmSumNat p0CData 0 ≤
      liqSettledEquityMinNat m0C p0C l0C +
        liqOtherLockSumNat p0CData 0 + liqOtherCredPnlSumNat cCross p0CData 0 ∧
    (Percolator.Core.entrypoint ACC_MEM_LO (serializeTx cCross msCross [liqOwner] ix pid)).1 = PErr.positionHealthy ∧
    coreOk cCross pid msCross [liqOwner] ix = false ∧ (runCore cCross pid msCross [liqOwner] ix).accts = cCross.accts

/-- Bundled Op 12 (`LiquidateDsl`) audit promises and 1-to-1 non-vacuity witnesses. -/
def LiquidateDslPromises : Prop :=
  LiquidateMode0BankruptcySafety ∧ LiquidateMode1TakeoverAndPartial ∧
  LiquidateRejectsInvalid ∧ LiquidateRejectsHealthyOrStale ∧
  LiquidateMode0BankruptcySafetyNV ∧ LiquidateMode1TakeoverAndPartialNV ∧
  LiquidateRejectsInvalidNV ∧ LiquidateRejectsHealthyOrStaleNV

end Percolator.Core.Audit
