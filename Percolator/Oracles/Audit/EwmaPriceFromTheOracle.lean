import Percolator.BufferPools.Audit.ShareValue
import Percolator.Oracles.Audit.EwmaOracle

/-!
# A market with the EWMA oracle: whose cranks move its price, and what holds over any history

A market whose price key is the address of an EWMA oracle gets a new price only when that oracle is cranked. A crank
stores in the oracle, with the price, the last good price and the slot of the last good crank, and nothing else changes
them. So over any history, as long as the market is there and keeps its number:

* the mark is no further from the oracle's last good price than the band (`ahBandBps`, in basis points of that price,
  rounded down), in either direction;
* the market's price was last set at most `maxDrift` slots after the last good crank.

This is about the distance to the last good price as the oracle holds it now. A good crank moves that price.

What this does not say:
* anything about funding or fees;
* that the wind-down succeeds once the price is old;
* that the premises hold for some history with the real Core: no example is given here.

ASSUMED: no other oracle record has the same signing address (`Fed.own`; it would be a SHA-256 collision).

Proofs in `Proofs/EwmaPriceFromTheOracle.lean`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaPriceFromTheOracle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt Percolator Percolator.EwmaOracle Percolator.Oracles.Audit
open Percolator.Core.Audit Percolator.Oracles.Audit.EwmaOracle Percolator.Oracles.Audit.EwmaCrank
open Percolator.Oracles.Audit.EwmaInit (Init)
open Percolator.BufferPools.Audit.ShareValue (Step AnyStep)

/-- The market `mkt` of the real Core gets its price from the oracle `k`: they name each other, and the market's price
key is the address that only the oracle signs for. -/
structure Fed (ewo core : Deployment) (c : Chain) (dex mkt k : Pubkey) : Prop where
  programs : Reached Percolator.EwmaOracle.dispatch ewo c ∧ Reached Percolator.Core.program core c ∧
    ewo.progId ≠ core.progId
  market : MarketOf c core.progId dex mkt
  oracle : IsOracle c ewo.progId k
  names : (oracleAt c k).percProg = core.progId ∧ (oracleAt c k).market = mkt ∧ (oracleAt c k).dex = dex ∧
    (oracleAt c k).marketId = (marketAt c mkt).marketId
  key : IsProgramAddress (EwmaInit.seeds k) (oracleAt c k).pdaBump ewo.progId (marketAt c mkt).oracleAuth
  alone : OnlyItSigns ewo (marketAt c mkt).oracleAuth
  /-- ASSUMED: no other oracle signs for the same address (that would be a SHA-256 collision). -/
  own : ∀ b bump, IsProgramAddress (EwmaInit.seeds b) bump ewo.progId (marketAt c mkt).oracleAuth → b = k

/-- The mark is within the band around the last good price. -/
def InBand (mark lastLive : UInt64) (band : UInt16) : Prop :=
  mark.toNat ≤ lastLive.toNat + lastLive.toNat * band.toNat / 10000 ∧
  lastLive.toNat ≤ mark.toNat + lastLive.toNat * band.toNat / 10000

/-- The mark is within the band, and the price was set at most `maxDrift` slots after the last good crank. -/
def Kept (c : Chain) (mkt k : Pubkey) : Prop :=
  InBand (marketAt c mkt).markPrice (oracleAt c k).lastLivePrice (oracleAt c k).ahBandBps ∧
  (marketAt c mkt).lastOracleSlot.toNat ≤ (oracleAt c k).lastLiveSlot.toNat + (oracleAt c k).maxDriftSlots.toNat

/-- 1. In any step, the market's price (mark, its slot, and the two indexes that it moves) and the oracle stay, or this
    market's oracle was cranked: the new mark is what it decided, at the current slot, and the oracle holds the last
    good price and slot of that decision. -/
def ThePriceIsTheOracles : Prop := ∀ (ewo core : Deployment) (c c' : Chain) (dex mkt k : Pubkey) (e : TxEntry) runs,
  Fed ewo core c dex mkt k → Step ewo core c e runs c' → MarketOf c' core.progId dex mkt →
  (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  let m := marketAt c mkt; let m' := marketAt c' mkt
  (m'.markPrice = m.markPrice ∧ m'.lastOracleSlot = m.lastOracleSlot ∧ m'.kLong = m.kLong ∧ m'.kShort = m.kShort ∧
    oracleAt c' k = oracleAt c k) ∨
  ∃ (d : Crank) (o : CrankOut), EwmaOracle.Ran d ewo c e c' ∧ d.oracle.key = k ∧ d.market.key = mkt ∧
    d.Decides o ∧ m'.markPrice = o.mark ∧ m'.lastOracleSlot = c.slot ∧
    oracleAt c' k = { oracleAt c k with lastLiveSlot := o.liveSlot, lastLivePrice := o.lastLive }

/-- 2. Over any history, the market still gets its price from the oracle, and the band and the drift limit hold, if
    they held at its start. -/
def StaysInBandAndInTime : Prop := ∀ (ewo core : Deployment) (c c' : Chain) (dex mkt k : Pubkey)
  (history : List TxEntry), Fed ewo core c dex mkt k → Kept c mkt k → HistoryPath (AnyStep ewo core) c history c' →
  MarketOf c' core.progId dex mkt → (marketAt c' mkt).marketId = (marketAt c mkt).marketId →
  Fed ewo core c' dex mkt k ∧ Kept c' mkt k

/-- 3. They hold right after `Init`, for the market that it read, if that market's price was not set later than now. -/
def InitStartsKept : Prop := ∀ d : Init, d.ok → d.market.before.lastOracleSlot.toNat ≤ d.c.slot.toNat →
  InBand d.market.before.markPrice d.oracle.after.lastLivePrice d.oracle.after.ahBandBps ∧
  d.market.before.lastOracleSlot.toNat ≤ d.oracle.after.lastLiveSlot.toNat + d.oracle.after.maxDriftSlots.toNat

/-- 4. Once more than `maxDrift` slots have passed since the last good crank, a crank is taken only with a good feed. -/
def ExpiredNeedsAGoodFeed : Prop := ∀ (x : Facts) (o : CrankOut), x.cfg.liveSlot ≤ x.slot →
  x.cfg.maxDrift.toNat < x.slot.toNat - x.cfg.liveSlot.toNat → x.decides = .ok o → x.Good

/-- 5. And `maxStaleness` slots after that, the market's price is too old for Core. -/
def ThenThePriceIsOld : Prop := ∀ (c : Chain) (mkt k : Pubkey), Kept c mkt k →
  (oracleAt c k).lastLiveSlot.toNat + (oracleAt c k).maxDriftSlots.toNat + (marketAt c mkt).maxStaleness.toNat
    < c.slot.toNat →
  (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat

def Promises : Prop :=
  ThePriceIsTheOracles ∧ StaysInBandAndInTime ∧ InitStartsKept ∧ ExpiredNeedsAGoodFeed ∧ ThenThePriceIsOld

end Percolator.Oracles.Audit.EwmaPriceFromTheOracle
