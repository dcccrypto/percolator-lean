import Percolator.Core.Audit.Never
import Percolator.Core.Audit.Plain
import Percolator.Core.Audit.TradeWords

/-!
# A trade: what Op 11 `Trade` and Op 23 `TradeWithMatcher` promise alike

Two portfolios trade, one buys and one sells, in up to 8 markets in one call. In Op 11 both owners sign the sizes and
prices. In Op 23 only the taker's owner signs; the other side is a portfolio whose owner chose a matcher, a program
that answers how much it takes and at what price. What differs is in `TradeOp11` and `TradeOp23`: there a `Call` is one
call of the program, `Allowed` what the program checks of it, and `Promises` everything that is promised about it.

**You never trade more than you asked for, nor at a worse price than your limit, and an order that may only reduce
never opens anything** (`Asked`).

The sentences here are about one successful call, a `Deal`: the chain before, the chain after, the two portfolios and
what they traded. It speaks of a DEX in which what is always true holds (`Sane`), and it is true again afterwards (11).

**Proofs.** 1 to 11b and `TradesNothing` are proved in `Proofs/TradePage` from what the program's proof shows of every
accepted call (`Proofs/TradeDone.Done`); 19 is proved outright, and so are the statements about a `Call` on the two
other pages.

Accounts and data: both operations are passed the markets in ascending order of their numbers, up to 16, among them
every market in which either portfolio holds a position. The data is the operation's number, then 18 bytes for each
passed market (`orders`); it may be longer. Quantity 0: the market is only looked at. At most 8 markets are traded: a
call that trades a ninth is refused. A call that trades nothing is allowed and changes no position and no money
(`TradesNothing`).

A spread (buy one market, sell another) is two calls in one transaction, the second with the portfolios swapped; if one
fails, both fail. Margins are checked after each call, so a spread that only works as a whole does not go through.
One call takes it as two fills in Op 23, where the taker chooses each side.

Not repeated here, but they have to follow: the headline page's 1b (what opening asks), 2 (isolation) and 4a, 4c.
-/
set_option autoImplicit false

namespace Percolator.Core.Audit.TradeText
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### The call -/

/-- What the data says of one passed market: two flags, a quantity and a price. Each page says what they mean. -/
structure OrderLine where
  (market : Pubkey) (flag1 flag2 : Bool) (qty price : UInt64)

/-- The orders of the data `ix`, one for each passed market `ms`. -/
def orders (ms : List Pubkey) (ix : ByteArray) : List OrderLine := ms.zipIdx.map fun (m, i) =>
  let at_ := 1 + 18 * i
  ⟨m, byteArrayRead ix at_ ≠ 0, byteArrayRead ix (at_ + 1) ≠ 0, byteArrayReadU64 ix (at_ + 2),
    byteArrayReadU64 ix (at_ + 10)⟩

/-- The markets with a quantity. -/
def traded (ms : List Pubkey) (ix : ByteArray) : List OrderLine := (orders ms ix).filter (·.qty ≠ 0)

/-- **The markets that must be passed**: markets of this DEX, up to 16, in ascending order of their numbers (so none
twice), among them every market in which `a` or `b` holds a position. -/
def Passed (c : Chain) (pid dex a b : Pubkey) (ms : List Pubkey) : Prop :=
  ms.length ≤ 16 ∧ (∀ k ∈ ms, MarketOf c pid dex k ∧ (marketAt c k).marketId ≠ 0) ∧
  (ms.map fun k => (marketAt c k).marketId.toNat).Pairwise (· < ·) ∧
  ∀ p ∈ [a, b], ∀ l ∈ positions c p, l.market ∈ ms

/-- A portfolio has eight places, counted before any position of the call is closed.
WARNING: a position that a call closes gives its place back only at the end of the call. With eight positions, close
first and open in a second call of the same transaction. The place stays taken while the market still owes a gain on the
closed position; and who had no free money before the first call has to refresh their other positions between the two
calls, because money that came free leaves their locks short. -/
def EightPlaces (c : Chain) (p : Pubkey) (markets : List Pubkey) : Prop :=
  ((positions c p).map (·.market) ++ markets).eraseDups.length ≤ 8

/-! ### What was asked, and who consented -/

/-- One traded market of an order: what a trader said. -/
structure Request where
  market : Pubkey
  (buys onlyReduce : Bool)
  (qty limit : Nat)

/-- **No more than asked, no worse than the limit, and "only reduce" opens nothing.** `d.a` is the one who asked. -/
structure Asked (d : Deal) (asked : List Request) : Prop where
  once : (asked.map (·.market)).Nodup
  each : ∀ f ∈ d.fills, ∃ r ∈ asked, r.market = f.market ∧ (if r.buys then f.buyer = d.a else f.seller = d.a) ∧
    0 < f.qty ∧ f.qty ≤ r.qty ∧ 0 < f.price ∧ f.price ≤ MAX_PRICE.toNat ∧
    (if r.buys then f.price ≤ r.limit else r.limit ≤ f.price) ∧
    (r.onlyReduce → (f.qty : Int) ≤
      (if r.buys then -position d.before d.a f.market else position d.before d.a f.market))

/-- 12, 13. **Both gave their consent**, and both portfolios are accounts of the call: each owner signed, or had chosen
a matcher that was called in it (`Never.Consented`). -/
structure Signed (d : Deal) (e : TxEntry) : Prop where
  consent : Never.Consented d.before d.a e ∧ Never.Consented d.before d.b e
  named : ∃ metas sg data calls, e = .ours metas sg data calls ∧ (∃ m ∈ metas, m.key = d.a) ∧ ∃ m ∈ metas, m.key = d.b

/-! ### The trade -/

/-- 1. **Only what order and market allow** (`Fits`), and "only reduce" never turns a position around.
WARNING: a trader who did not say "only reduce" can open, if their position was closed in between. -/
def OnlyWhatFits (d : Deal) : Prop := ∀ f ∈ d.fills, f.Fits d.before ∧
  (f.buyerOnlyReduces → position d.after f.buyer f.market ≤ 0) ∧
  (f.sellerOnlyReduces → 0 ≤ position d.after f.seller f.market)

/-- 2. **Positions move by the quantity.** Exactly in a market that no liquidation has cut, otherwise at most 1 of the
smallest units (0.000001) off. -/
def PositionsMove (d : Deal) : Prop := ∀ f ∈ d.fills, ∃ slackB slackS : Int,
  position d.after f.buyer f.market = position d.before f.buyer f.market + f.qty + slackB ∧
  position d.after f.seller f.market = position d.before f.seller f.market - f.qty + slackS ∧
  slackB.natAbs ≤ 1 ∧ slackS.natAbs ≤ 1 ∧ (f.Uncut d.before → slackB = 0 ∧ slackS = 0)

/-- 3. **What it costs.** Both sides are first settled in the traded markets, as a refresh would. Then a side pays the
price difference on the whole quantity and its own fee, nothing else. The fee is on the value at the mark of what it
opens or takes over; closing and handing over are free. The fees go to the market's reward account. -/
def ExactCost (d : Deal) : Prop :=
  (∀ p ∈ [d.a, d.b], equity d.after p =
    equity d.before p + (d.fills.map (·.result d.before p)).sum - (d.fills.map (·.cost d.before p)).sum) ∧
  ∀ f ∈ d.fills, (f.m d.after).rewardAccrued.toNat =
    (f.m d.before).rewardAccrued.toNat + f.fee d.before f.buyer + f.fee d.before f.seller

/-- 4. **At the mark you can always get out.** Otherwise:
- if the call costs you money, or you open or take over anything: every active market where you have a position,
  before or after, has a young price, and every position has its maintenance margin locked;
- if you open or take over anything, or pay a price outside the band around the mark: your cash and `credit` together
  also cover all initial margins (both as they are after the call, the traded markets included).

So who only reduces at a price inside the band needs no initial margin: that frees at least the initial margin that it
costs, apart from rounding. Credit never counts for a loss, a maintenance margin that has to be locked, or a
withdrawal. A portfolio has eight places: a ninth market is refused.
WARNING: one silent market stops you from opening anywhere, until its price returns or you leave it at the mark. -/
def MoreNeedsAll (d : Deal) : Prop := ∀ p ∈ [d.a, d.b],
  (NeedsInitial d.before p d.fills ∨ 0 < (d.fills.map (·.cost d.before p)).sum →
    Priced d.before p ∧ Priced d.after p ∧ ∀ l ∈ positions d.after p, l.cachedMm ≤ l.lockedMm) ∧
  (NeedsInitial d.before p d.fills → (initialMargins d.after p : Int) ≤ cash d.after p + credit d.after p)

/-- 5. **No trade with a hidden loss.** Both were `Ready`: the call settles the traded markets by itself, but if a price
moved elsewhere, refresh both in the same transaction. Afterwards both are settled everywhere. Who cannot pay the
losses that the trade books cannot trade: such a position is for a liquidation. In a traded market no more is locked
than the maintenance margin of what is left, and less only if no free money is left: the rest is free money. If it is
not enough for all traded markets, this does not say which of them stays short. Op 23 asks more of the maker
(`MakerWasUpToDate`). -/
def NoHiddenLoss (d : Deal) : Prop := ∀ p ∈ [d.a, d.b], Ready d.before p d.fills ∧ Settled d.after p ∧
  ∀ l ∈ positions d.after p, l.market ∈ d.fills.map (·.market) →
    l.lockedMm ≤ l.cachedMm ∧ ((portfolioAt d.after p).capital = 0 ∨ l.lockedMm = l.cachedMm)

/-- 6. **Gains: both or none.** After the booking the market pays both traders' gains in it in full, or neither. It pays
if it can: a market that can still pay all that it owes has paid both. A market that winds down pays no gain in a trade:
Op 17 `ClaimResolved` pays its share once the market is resolved. What the market owes stays exactly what its traders
have not been paid.
WARNING: if it can pay only one, a refresh of that one right before the trade gets them paid and the other waits. -/
def BothGainsOrNone (d : Deal) : Prop := ∀ f ∈ d.fills,
  ((unpaid d.after f.buyer f.market = 0 ∧ unpaid d.after f.seller f.market = 0) ∨
    (unpaid d.after f.buyer f.market = f.gain d.before f.buyer ∧
      unpaid d.after f.seller f.market = f.gain d.before f.seller)) ∧
  (CanPay (f.m d.after) → unpaid d.after f.buyer f.market = 0 ∧ unpaid d.after f.seller f.market = 0) ∧
  (f.m d.after).totalPosPnl.toNat + unpaid d.before f.buyer f.market + unpaid d.before f.seller f.market =
    (f.m d.before).totalPosPnl.toNat + unpaid d.after f.buyer f.market + unpaid d.after f.seller f.market

/-- 7. **Open interest** changes by what was opened minus what both sides closed. A trade cuts nobody: a market that no
liquidation has cut stays so. There a position that is closed in full and has no unpaid gain leaves its place free
(`Proofs.TradeDone.place_free`). -/
def OpenInterest (d : Deal) : Prop := ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after
  m'.oiLong.toNat + f.bothClose d.before = m.oiLong.toNat + f.bothOpen d.before ∧
  m'.oiShort.toNat + f.bothClose d.before = m.oiShort.toNat + f.bothOpen d.before ∧
  (f.Uncut d.before → f.Uncut d.after)

/-- 8. **The premium average** (it moves the mark while the live feed is down) moves only towards this fill's own
premium, only in a market with a fee, never when both only close; at most a quarter of the way, and at most the share
of the contracts handed over or opened in the open contracts. These are limits: it may move less, or not at all.
WARNING: a limit per fill, not per slot. Somebody who receives the fees can push it for free by self-trading. -/
def PremiumMoves (d : Deal) : Prop := ∀ f ∈ d.fills,
  let m := f.m d.before; let old : Int := m.premiumEwma.toNat
  let new : Int := (f.m d.after).premiumEwma.toNat
  let far : Int := min (f.far d.before * 1000000 / f.mark d.before) (m.maxMoveBps.toNat * 100)
  let own : Int := PREM_ZERO.toNat + (if f.price = 0 then 0 else if f.mark d.before ≤ f.price then far else -far)
  (m.tradeFeeBps = 0 ∨ f.bothClose d.before = f.qty → new = old) ∧
  min old own ≤ new ∧ new ≤ max old own ∧ 4 * (new - old).natAbs ≤ (own - old).natAbs ∧
  (new - old).natAbs * max (f.m d.after).oiLong.toNat (f.m d.after).oiShort.toNat ≤
    (own - old).natAbs * (f.handedOver d.before + f.bothOpen d.before)

/-- 9. **The money is there.** A trade never lowers the balance of a token account, this DEX's vault or any other. Where
the balance is as before, what the DEX owes stays covered, because the two portfolios and the traded markets record
together what they recorded before, and nothing else that the program records changes. -/
def MoneyIsThere (d : Deal) : Prop := ∀ dex vault, tokens d.before vault ≤ tokens d.after vault ∧
  (tokens d.after vault = tokens d.before vault →
    MoneyBooked d.pid dex vault (d.a :: d.b :: d.fills.map (·.market)) d.before d.after)

/-- 9b. **Each market pays only its own winners.** In each traded market by itself, pool and insurance together get what
the two traders lost in it and pay the part of their gains in it that is paid now; nothing goes to or comes from another
market. The price difference is between the two traders and the fees go to the reward account, so neither is in it. -/
def MarketMoney (d : Deal) : Prop := ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after
  let paid (p : Pubkey) : Int := f.gain d.before p - unpaid d.after p f.market
  (m'.realizedPool.toNat + m'.insurance.toNat : Int) = m.realizedPool.toNat + m.insurance.toNat +
    f.loss d.before f.buyer + f.loss d.before f.seller - paid f.buyer - paid f.seller

/-- 10. **Nobody else loses a contract.** In a cut market a trade can make another's position grow, by at most 2 of the
smallest units, never above its units; all others on a side together by at most 2.
WARNING: this adds up, and can be done on purpose with two own accounts. It is worth nothing at the mark, but it needs
margin; who is very close to the limit can become liquidatable by it. -/
def OthersKeepTheirs (d : Deal) : Prop := ∀ ps : List Pubkey, ps.Nodup →
  (∀ p ∈ ps, PortfolioOf d.before d.pid d.dex p ∧ p ≠ d.a ∧ p ≠ d.b) → ∀ f ∈ d.fills,
  (∀ p ∈ ps, let old := (position d.before p f.market).natAbs; let new := (position d.after p f.market).natAbs
    old ≤ new ∧ new ≤ old + 2 ∧
    new ≤ onSide d.before SIDE_LONG f.market p + onSide d.before SIDE_SHORT f.market p ∧
    (f.Uncut d.before → new = old)) ∧
  ∀ side ∈ [SIDE_LONG, SIDE_SHORT],
    let all := (ps.map (onSide d.before side f.market)).sum
    let worth (m : Rec.Market) : Nat := contracts { noPosition with side, rawBasis := UInt64.ofNat all } m
    worth (f.m d.after) ≤ worth (f.m d.before) + 2

/-- 11. **Nothing else changes.** Only the two portfolios, the traded markets and, in Op 23, the matcher's account
(`written`). In a portfolio only money, margins and the positions in traded markets; in a market no price, rule, key,
status or buffer. Insurance is only lent, up to the market's limit. The market's count of open positions and its unit
totals of both sides change by exactly what the two traders' positions change (otherwise a market could never be
resolved). What these sentences assume (`Sane`) is true again. -/
def NothingElseChanges (d : Deal) (written : List Pubkey) : Prop :=
  (∀ k, k ∉ d.a :: d.b :: written ++ d.fills.map (·.market) → d.after.acctOrEmpty k = d.before.acctOrEmpty k) ∧
  Sane d.after d.pid d.dex ∧
  (∀ p ∈ [d.a, d.b], OnlySums (portfolioAt d.before p) (portfolioAt d.after p) ∧
    ∀ l, l.market ∉ d.fills.map (·.market) → (l ∈ positions d.before p ↔ l ∈ positions d.after p)) ∧
  ∀ f ∈ d.fills, let m := f.m d.before; let m' := f.m d.after; let k := f.market
    m'.activeLegs.toNat + openIn d.before d.a k + openIn d.before d.b k =
      m.activeLegs.toNat + openIn d.after d.a k + openIn d.after d.b k ∧
    m'.rawBasisLong.toNat + onSide d.before SIDE_LONG k d.a + onSide d.before SIDE_LONG k d.b =
      m.rawBasisLong.toNat + onSide d.after SIDE_LONG k d.a + onSide d.after SIDE_LONG k d.b ∧
    m'.rawBasisShort.toNat + onSide d.before SIDE_SHORT k d.a + onSide d.before SIDE_SHORT k d.b =
      m.rawBasisShort.toNat + onSide d.after SIDE_SHORT k d.a + onSide d.after SIDE_SHORT k d.b ∧
    m' = { m with oiLong := m'.oiLong, oiShort := m'.oiShort, rawBasisLong := m'.rawBasisLong,
                  rawBasisShort := m'.rawBasisShort,
                  activeLegs := m'.activeLegs, rewardAccrued := m'.rewardAccrued, premiumEwma := m'.premiumEwma,
                  realizedPool := m'.realizedPool, totalPosPnl := m'.totalPosPnl, insurance := m'.insurance,
                  insFronted := m'.insFronted } ∧
    m'.insurance.toNat + m'.insFronted.toNat = m.insurance.toNat + m.insFronted.toNat ∧
    m'.insFronted.toNat ≤ max m.insFronted.toNat
      ((m.insurance.toNat + m.insFronted.toNat) * m.maxFrontBps.toNat / BPS_DEN.toNat)

/-- 11b. **The accounts stay.** The two portfolios and the traded markets keep their owner, their size and their SOL. -/
def AccountsStay (d : Deal) : Prop := ∀ k ∈ d.a :: d.b :: d.fills.map (·.market),
  let old := d.before.acctOrEmpty k; let new := d.after.acctOrEmpty k
  new.owner = old.owner ∧ new.data.size = old.data.size ∧ new.lamports = old.lamports

/-- **A call that trades nothing changes no position and no money.** -/
def TradesNothing (d : Deal) : Prop := d.fills = [] → ∀ p ∈ [d.a, d.b],
  (∀ k, legsIn d.after p k = legsIn d.before p k) ∧ portfolioAt d.after p = portfolioAt d.before p

/-- All sentences about one successful call. `written`: the accounts besides the two portfolios and the traded markets
that it may write. -/
def Sentences (d : Deal) (written : List Pubkey) : Prop :=
  OnlyWhatFits d ∧ PositionsMove d ∧ ExactCost d ∧ MoreNeedsAll d ∧ NoHiddenLoss d ∧ BothGainsOrNone d ∧
  OpenInterest d ∧ PremiumMoves d ∧ MoneyIsThere d ∧ MarketMoney d ∧ OthersKeepTheirs d ∧
  NothingElseChanges d written ∧ AccountsStay d ∧ TradesNothing d

/-! ### The credit that opening may count -/

/-- 19. (Trivial while `credit` is 0.) **At any one moment the credit is there**: the credits of all portfolios in one market add up to at most what
the market can pay. (Over time it is not reserved, see `credit`.) -/
def CreditIsThere : Prop := ∀ c pid dex k, Sane c pid dex → MarketOf c pid dex k →
  ∀ ps : List Pubkey, ps.Nodup → (∀ p ∈ ps, PortfolioOf c pid dex p) →
  (ps.map fun p => ((legsIn c p k).map fun l =>
    share (marketAt c k) l.posPnl.toNat (marketAt c k).totalPosPnl.toNat).sum).sum ≤ funds (marketAt c k)

end Percolator.Core.Audit.TradeText
