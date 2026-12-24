import Percolator.Core.Audit.Accounts
import Percolator.Core.Audit.Portfolio

/-! # The words of a trade (Op 11 and Op 23)

What a position, cash, a fill, its cost and the credit are, read from the chain. The sentences about the trade are
written with these words. -/
namespace Percolator.Core.Audit.TradeText
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.PortfolioText (resultOf)

/-! ### Words -/

def legsIn (c : Chain) (p k : Pubkey) : List Rec.Leg := (positions c p).filter (·.market = k)
def onSide (c : Chain) (side : UInt8) (k p : Pubkey) : Nat := ((legsIn c p k).map (Positions.units side)).sum
/-- **Position** of `p` in market `k`, in contracts: positive is long, negative is short. -/
def position (c : Chain) (p k : Pubkey) : Int := ((legsIn c p k).map fun l =>
  if l.side = SIDE_LONG then (contracts l (marketAt c k) : Int)
  else if l.side = SIDE_SHORT then -(contracts l (marketAt c k) : Int) else 0).sum
def cash (c : Chain) (p : Pubkey) : Int := (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
def unpaid (c : Chain) (p k : Pubkey) : Int := ((legsIn c p k).map (·.posPnl.toNat)).sum
/-- Settled money: cash and all gains that are booked but not paid. -/
def equity (c : Chain) (p : Pubkey) : Int := cash c p + ((positions c p).map (·.posPnl.toNat)).sum

/-- What an unpaid gain counts towards initial margins: nothing, whatever the market can pay. -/
def share (_m : Rec.Market) (_gain _owed : Nat) : Nat := 0
/-- **Credit**: what the unpaid gains of `p` count towards the initial margins. It is 0 (`credit_zero`): only paid money
    opens a position. Upstream counts gains that the market can pay now. We leave that out, because the same money could
    be counted by several traders, and up to `imBps / mmBps` times the position would stand on it. -/
def credit (c : Chain) (p : Pubkey) : Nat := ((positions c p).map fun l =>
  share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat).sum

/-- The initial margins of all open positions of `p`, each at its market's mark price. -/
def initialMargins (c : Chain) (p : Pubkey) : Nat :=
  (((positions c p).filter (·.side ≠ SIDE_FLAT)).map fun l => im l (marketAt c l.market)).sum
/-- How many positions with units `p` has in market `k`. -/
def openIn (c : Chain) (p k : Pubkey) : Nat := ((legsIn c p k).filter (·.side ≠ SIDE_FLAT)).length

/-- One agreed trade in one market. Price 0 means the mark. -/
structure Fill where
  (market buyer seller : Pubkey) (qty price : Nat) (buyerOnlyReduces sellerOnlyReduces : Bool)

namespace Fill
variable (f : Fill) (c : Chain)   -- `c` is always the chain before the call
def m : Rec.Market := marketAt c f.market
def mark : Nat := (f.m c).markPrice.toNat
def far : Nat := (f.price - f.mark c) + (f.mark c - f.price)
/-- First both sides close, then one hands its position to the other, then both open. -/
def bothClose : Nat := min f.qty (min (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat)
def handedOver : Nat := min (f.qty - f.bothClose c)
  (max (-position c f.buyer f.market).toNat (position c f.seller f.market).toNat - f.bothClose c)
def bothOpen : Nat := f.qty - f.bothClose c - f.handedOver c
/-- The contracts that `p` opens or takes over. -/
def adds (p : Pubkey) : Nat := f.bothOpen c +
  if (p = f.buyer) = decide (f.bothClose c < (position c f.seller f.market).toNat) then f.handedOver c else 0
def fee (p : Pubkey) : Nat :=
  divUp (divUp (f.adds c p * f.mark c) POS_SCALE.toNat * (f.m c).tradeFeeBps.toNat) BPS_DEN.toNat
/-- What the buyer pays the seller for the price: negative below the mark. -/
def priceDiff : Int := if f.price = 0 then 0 else
  let d : Int := divUp (f.qty * f.far c) POS_SCALE.toNat
  if f.mark c ≤ f.price then d else -d
def cost (p : Pubkey) : Int := (if p = f.buyer then f.priceDiff c else -f.priceDiff c) + f.fee c p
/-- The price is outside the band: further from the mark than initial minus maintenance margin. -/
def Outside : Prop := f.price ≠ 0 ∧ f.mark c * ((f.m c).imBps.toNat - (f.m c).mmBps.toNat) / BPS_DEN.toNat < f.far c
/-- What the price did to `p` since the last settling. The buyer is booked first. -/
def result (p : Pubkey) : Int :=
  let owed := (f.m c).totalPosPnl.toNat
  let booked (owed : Nat) (p : Pubkey) : Int := ((legsIn c p f.market).map (resultOf (f.m c) owed)).sum
  if p = f.buyer then booked owed p else
    booked (owed - unpaid c f.buyer f.market + max 0 (unpaid c f.buyer f.market + booked owed f.buyer)).toNat p
def gain (p : Pubkey) : Nat := (unpaid c p f.market + f.result c p).toNat
def loss (p : Pubkey) : Nat := (-(unpaid c p f.market + f.result c p)).toNat
/-- The loss that the position's own lock does not cover. -/
def debt (p : Pubkey) : Nat := f.loss c p - ((legsIn c p f.market).map (·.lockedMm.toNat)).sum
/-- No liquidation has cut a side of this market: one unit is one contract. -/
def Uncut : Prop := (f.m c).oiLong = (f.m c).rawBasisLong ∧ (f.m c).oiShort = (f.m c).rawBasisShort

/-- **What the order and the market must allow.** Every trade that happens satisfies it, and one that satisfies it
    works if the two traders can afford it (17, 18). -/
def Fits : Prop :=
  -- something is traded, at a price that the program can hold, in a market that has had its first price
  0 < f.qty ∧ f.price ≤ MAX_PRICE.toNat ∧ 0 < (f.m c).markPrice ∧
  ((f.m c).status = STATUS_ACTIVE ∨ (f.m c).status = STATUS_WINDDOWN) ∧
  -- "I only reduce": that trader holds the whole quantity on the other side
  (f.buyerOnlyReduces → position c f.buyer f.market ≤ -f.qty) ∧
  (f.sellerOnlyReduces → f.qty ≤ position c f.seller f.market) ∧
  -- opening needs an active market; a winding-down market still lets you close or hand over, at its last price
  (0 < f.bothOpen c → (f.m c).status = STATUS_ACTIVE) ∧
  -- nothing is opened while a side has units but no contract left: those positions are cleared first (`ClearPosition`)
  (0 < f.bothOpen c → ((f.m c).oiLong = 0 → (f.m c).rawBasisLong = 0) ∧
    ((f.m c).oiShort = 0 → (f.m c).rawBasisShort = 0)) ∧
  -- unless both only close, an active market's price is young
  (f.bothClose c < f.qty → (f.m c).status = STATUS_ACTIVE → Young c (f.m c)) ∧
  -- a stated price is at most initial minus maintenance margin from the mark, unless both only close
  (f.price ≠ 0 → f.bothClose c < f.qty →
    f.far c ≤ f.mark c * ((f.m c).imBps.toNat - (f.m c).mmBps.toNat) / BPS_DEN.toNat) ∧
  -- who opens stays within the market's limit and the program's limits
  (0 < f.bothOpen c → ∀ oi ∈ [(f.m c).oiLong.toNat, (f.m c).oiShort.toNat],
    let n := oi + f.bothOpen c - f.bothClose c
    n ≤ (f.m c).maxOi.toNat ∧ n ≤ MAX_OI.toNat ∧ divUp (n * f.mark c) POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat)
end Fill

/-- `p` is up to date in every market outside `except`; an unpaid gain is allowed. -/
def Fresh (c : Chain) (p : Pubkey) (except : List Pubkey) : Prop :=
  ∀ l ∈ positions c p, l.market ∉ except → let m := marketAt c l.market
    (l.side ≠ SIDE_FLAT → l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m) ∧
    l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt c p).capital = 0 ∨ l.lockedMm = l.cachedMm)

/-- **`p` is ready for these trades.** It is up to date in every OTHER market, and the losses that the trades book are
    covered by the positions' own locks and free money, before any gain. -/
def Ready (c : Chain) (p : Pubkey) (fills : List Fill) : Prop :=
  Fresh c p (fills.map (·.market)) ∧
  (fills.map (·.debt c p)).sum ≤ (portfolioAt c p).capital.toNat

/-- `p` needs initial margin for these trades: they open or take over something, or pay a price outside the band. -/
def NeedsInitial (c : Chain) (p : Pubkey) (fills : List Fill) : Prop :=
  ∃ f ∈ fills, 0 < f.adds c p ∨ f.Outside c ∧ 0 < f.cost c p

/-- **The cushion**: in a market that a liquidation has cut, rounding can make a position slightly larger than agreed.
    It is the margin of 2 of the smallest units (0.000001 of a coin), and one millionth of a dollar for every started 2
    coins of the position: the latter is what the margin of a cut side has on top anyway (`marginNeeded`). Only a cut
    side needs it; it is asked on both sides to keep this short. -/
def cushion (m : Rec.Market) (size : Nat) (bps : UInt64) : Nat :=
  if m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort then 0 else
    divUp (divUp (2 * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat + divUp (size + 2) 2_000_000
/-- The margin of a position of `size` contracts, at the mark and at the rate `bps`, with the cushion. -/
def marginOf (m : Rec.Market) (size : Nat) (bps : UInt64) : Nat := if size = 0 then 0 else
  max (divUp (divUp (size * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat) m.minMm.toNat +
    cushion m size bps

/-- The contracts that `p` holds after this trade, on either side. -/
def Fill.sizeAfter (f : Fill) (c : Chain) (p : Pubkey) : Nat :=
  (position c p f.market + if p = f.buyer then (f.qty : Int) else -(f.qty : Int)).natAbs

/-- What `p` needs to pay for these trades and to carry the positions that they leave: the losses, the costs, and the
    margins of all positions, the traded ones at their new size. Unpaid gains help with initial margins only, as
    `credit` does, and are asked only if `p` needs them (`NeedsInitial`). `a` and `b` are the two traders. Nothing, if
    `p` adds nothing and pays nothing. -/
def Affords (c : Chain) (a b p : Pubkey) (fills : List Fill) : Prop :=
  let cost := (fills.map (·.cost c p)).sum
  NeedsInitial c p fills ∨ 0 < cost →
    let others := (positions c p).filter (·.market ∉ fills.map (·.market))
    let here := (positions c p).filter (·.market ∈ fills.map (·.market))
    let new (bps : Rec.Market → UInt64) : Int :=
      (fills.map fun f => marginOf (f.m c) (f.sizeAfter c p) (bps (f.m c))).sum
    let lost : Int := (fills.map (·.loss c p)).sum + cost
    Priced c p ∧ (∀ l ∈ others, l.lockedMm = l.cachedMm) ∧
    -- credit: of the other positions as they are; in a traded market of the gain that the booking leaves unpaid
    let otherCredit : Nat := (others.map fun l =>
      share (marketAt c l.market) l.posPnl.toNat (marketAt c l.market).totalPosPnl.toNat).sum
    let tradedCredit : Nat := (fills.map fun f => share (f.m c) (f.gain c p)
      ((f.m c).totalPosPnl.toNat - unpaid c a f.market - unpaid c b f.market + f.gain c a + f.gain c b).toNat).sum
    (NeedsInitial c p fills → lost + (others.map fun l => im l (marketAt c l.market)).sum + new (·.imBps) ≤
      cash c p + otherCredit + tradedCredit) ∧
    lost + new (·.mmBps) ≤ (portfolioAt c p).capital.toNat + (here.map (·.lockedMm.toNat)).sum

/-- **Both traders can do these trades.** More may be possible than this says. -/
def CanTrade (c : Chain) (a b : Pubkey) (fills : List Fill) : Prop :=
  (∀ f ∈ fills, f.Fits c) ∧
  -- one sum for the whole call fits in 64 bits: the money of both and of the traded markets, price differences, fees
  cash c a + cash c b + (fills.map fun f => ((f.m c).realizedPool.toNat + (f.m c).insurance.toNat +
    (f.m c).rewardAccrued.toNat + (f.priceDiff c).natAbs + f.fee c f.buyer + f.fee c f.seller : Int)).sum < 2 ^ 64 ∧
  -- no market's count of positions is near 64 bits (never the case in practice)
  (∀ f ∈ fills, (f.m c).activeLegs.toNat ≤ 2 ^ 62) ∧
  ∀ p ∈ [a, b], Ready c p fills ∧ Affords c a b p fills ∧
    ((positions c p).map (·.market) ++ fills.map (·.market)).eraseDups.length ≤ 8

/-- One successful call: two portfolios `a` and `b` and what they traded, each fill in another market. -/
structure Deal where
  (before after : Chain) (pid dex a b : Pubkey) (fills : List Fill)

end Percolator.Core.Audit.TradeText
