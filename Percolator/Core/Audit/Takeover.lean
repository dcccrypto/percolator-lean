import Percolator.Core.Audit.TakeoverWords
import LeanSVM.Verify.PromiseSyntax
import Percolator.Core.Program
/-! # Takeover (Op 15)
Whoever finds a position whose lock is not full may take over a part of it, or all of it, at the last price, and gets a
fee out of that lock. A takeover settles nothing: both portfolios are up to date before, so the two refreshes and the
takeover go into one transaction.
Accounts: dex, loser, taker, the taker's owner (signs), then every market in which one of the two has a position, in
ascending market number, at most 16. Data: `[15]`, then for each passed market 8 bytes: 0 in all but one, and there
the contracts asked for. Exactly one market may have a number that is not 0. Nobody gets more than needed: for
everything needed, ask for the largest number.

WHO TAKES OVER MUST NOT HOLD THE OPPOSITE SIDE IN THIS MARKET. Use a portfolio without that position.
A position worth less than one contract cannot be taken over. Anybody closes it with ClearDeadLeg (Op 13), which needs
nothing else from it (sentence 6 there). A position whose owner is broke is closed by Op 12.

There is one predicate `Allowed`: every successful call meets it (1), and a call that meets it succeeds if the taker has
the money (2). Then what the call does. -/
set_option autoImplicit false
namespace Percolator.Core.Audit.TakeoverText
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (onSide openIn position)

accounts Accounts := dex, loser, taker, owner
svm_call Call accounts Accounts entry Percolator.Core.program opcode IxOp.takeover
  records dex : Rec.Dex, loser : Rec.Portfolio, taker : Rec.Portfolio passed markets : Rec.Market

namespace Call
variable (r : Call)
/-- The passed markets with what is asked there, without the zeros. An allowed call has exactly one. -/
def asked : List (Pubkey × UInt64) := (r.markets.zipIdx.map fun (m, i) =>
  (m.key, byteArrayReadU64 r.ix (1 + 8 * i))).filter (·.2 ≠ 0)
/-- The call as one takeover: everything below speaks of it, with the words of `TakeoverWords`. -/
def hit : Hit where
  before := r.c
  after := r.after
  pid := r.pid
  dex := r.dex.key
  market := (r.asked.map (·.1)).headD Pubkey.zero
  loser := r.loser.key
  taker := r.taker.key
  asks := (r.asked.map (·.2)).headD 0
def Happened : Prop := r.ok ∧ Sane r.c r.pid r.dex.key

/-! ## When it works -/

/-- The accounts: the four, then all markets of both portfolios, each once. A market in which neither has a position may
    be passed too; it is only read. The markets have to be writable only because the framework asks it; just one of them
    is written. -/
def TheseAccounts : Prop :=
  r.metas.length = Accounts.count + r.markets.length ∧ r.markets.length ≤ 16 ∧ r.loser.key ≠ r.taker.key ∧
  r.loser.writable ∧ r.taker.writable ∧ (∀ m ∈ r.markets, m.writable) ∧
  DexOf r.c r.pid r.dex.key ∧
  PortfolioOf r.c r.pid r.dex.key r.loser.key ∧ PortfolioOf r.c r.pid r.dex.key r.taker.key ∧
  (∀ k ∈ r.markets.map (·.key), MarketOf r.c r.pid r.dex.key k) ∧
  (r.markets.map (·.before.marketId.toNat)).Pairwise (· < ·) ∧
  ∀ p ∈ [r.loser.key, r.taker.key], ∀ l ∈ positions r.c p, l.market ∈ r.markets.map (·.key)

/-- Who can be taken over: the lock of this position is not full, and one of these two holds.
    - All your money and all your unpaid gains, in full, in active markets with a young price, are less than your
      maintenance margins together.
    - Your free money, this position's lock and its own unpaid gain are less than three fifths of its margin.
    Opening counts no unpaid gain, because opening can wait. Here the whole gain counts, because a
    takeover cannot be undone, and the gain is usually paid as soon as the losers are refreshed.
    WARNING: a gain in another market protects you down to three fifths of this margin, not further, and only while that
    market is active and has a young price. So a hedge can lose its losing side while your worth is positive. Anybody
    may refresh the losers of the winning market first and then you. Once that market can pay, your gain is free money,
    and free money counts in full. -/
def CanBeTaken : Prop := let h := r.hit; let p := r.loser.before
  h.x.side ≠ SIDE_FLAT ∧ h.x.lockedMm < h.x.cachedMm ∧
  (cash p + h.gains r.loser.key < p.totalMm.toNat ∨
    p.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5)

def Allowed : Prop := let h := r.hit
  r.TheseAccounts ∧ r.ix.size = 1 + 8 * r.markets.length ∧ r.asked.length = 1 ∧
  -- the taker's owner signs, nobody else has to
  r.owner.signed ∧ r.taker.before.owner = r.owner.key ∧
  UpToDate r.c r.loser.key ∧ UpToDate r.c r.taker.key ∧
  -- WARNING: you can be taken over at a price as old as the market's creator allows (`maxStaleness`)
  h.m.status = STATUS_ACTIVE ∧ Young r.c h.m ∧ Priced r.c r.taker.key ∧
  r.CanBeTaken ∧ 0 < h.held ∧
  -- the taker holds nothing in this market, or a position on the same side
  (h.y.side = SIDE_FLAT ∨ h.y.side = h.x.side) ∧
  -- who asks for less than needed: neither the piece nor half of the rest may be too small
  (h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧ h.smallest ≤ (h.held - h.qty) / 2))

/-- Enough to take over, not the exact limit (that is 11): nothing in this market yet, a free place, all locks full,
    and money without any credit for the initial margin that the whole position needs now. -/
def TakerIsReady : Prop := let p := r.taker.before
  r.hit.y = noPosition ∧ (positions r.c r.taker.key).length < 8 ∧ p.totalLockedMm = p.totalMm ∧
  p.totalIm.toNat + r.hit.x.cachedIm.toNat ≤ cash p
end Call

/-- 1. A takeover succeeds only if it is allowed. -/
def OnlyIf : Prop := ∀ r : Call, r.Happened → r.Allowed

/-- 2. **Nobody is blocked.** A position that can be taken over is taken over by anybody who has the money, whatever its
    size and whatever its owner does. The number of positions in the market has 64 bits: it never gets near 2^63,
    because each one needs an account that somebody pays for. -/
def Works : Prop := ∀ (r : Call) (vault : Pubkey), Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault →
  r.Distinct → r.Allowed → r.TakerIsReady → r.hit.m.activeLegs.toNat < 2 ^ 63 → r.ok

/-! ## What it does to the one who is taken over -/

/-- 3. Exactly `qty` contracts go. On a side that was cut, what is left can be one contract off. -/
def TakesWhatIsNeeded : Prop := ∀ r : Call, r.Happened → let h := r.hit
  h.qty ≤ h.held ∧
  h.held ≤ contracts h.x' h.m' + h.qty + 1 ∧ contracts h.x' h.m' + h.qty ≤ h.held + 1 ∧
  (h.x'.side = SIDE_FLAT ↔ h.qty = h.held)

/-- 4. Every takeover leaves you closer to a full lock: the position is gone, or less is missing than before, also after
    the fee. If the taker asked for everything needed, nothing is missing. -/
def EveryPieceHelps : Prop := ∀ r : Call, r.Happened → let h := r.hit
  h.x'.side = SIDE_FLAT ∨ (lacks h.x' < lacks h.x ∧ (h.needed ≤ h.asks.toNat → h.x'.lockedMm = h.x'.cachedMm))

/-- 5. Nothing too small is taken and nothing too small is left, unless the whole position goes. "Up to one contract" is
    the rounding on a side that was cut.
    The creator sets `minMm` so that the fee on the smallest piece, about `minMm * liqFeeBps / mmBps`, pays for a
    liquidator's transaction. If it is set lower, small pieces are allowed but nobody has a reason to take them. -/
def NoTinyPieces : Prop := ∀ r : Call, r.Happened → let h := r.hit
  h.x'.side ≠ SIDE_FLAT → h.smallest ≤ h.qty ∧ h.smallest ≤ contracts h.x' h.m'

/-- 6. The fee is the market's share of the value taken, but no larger part of the lock than the part of the units that
    goes. Both are rounded down. You pay it out of the lock, the taker gets it as free money, and nobody else is paid.
    WARNING: an empty or nearly empty lock pays no fee. Then nobody has a reason to come. -/
def TheFee : Prop := ∀ r : Call, r.Happened → let h := r.hit
  let fee := min (h.qty * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4)
    (h.x.lockedMm.toNat * h.gone / h.x.rawBasis.toNat)
  cash r.loser.after + fee = cash r.loser.before ∧
  cash r.taker.after = cash r.taker.before + fee

/-- 7. **Pieces cost no more fee.** Two takeovers, one after the other, cost together at most the market's share of the
    value of all contracts taken, and at most the part of the first lock that all units taken were of the position. So
    it is with any number of pieces. -/
def PiecesCostNoMore : Prop := ∀ r s : Call, r.Happened → s.Happened →
  s.c = r.after → s.pid = r.pid → s.dex.key = r.dex.key → s.hit.market = r.hit.market → s.loser.key = r.loser.key →
  let h := r.hit; let g := s.hit
  let fees := cash r.loser.before - cash s.loser.after
  fees ≤ (h.qty + g.qty) * h.m.markPrice.toNat / 10 ^ 6 * h.m.liqFeeBps.toNat / 10 ^ 4 ∧
  fees * h.x.rawBasis.toNat ≤ h.x.lockedMm.toNat * (h.gone + g.gone)

/-! ## What it does to everybody else -/

/-- 8. The taker gets the contracts that you lose, on your side, up to one contract of rounding on a side that was cut,
    and never more units than you lose. What you both held in other markets stays, to the last byte. Neither of you
    gets an unpaid gain or a loss from the takeover. Afterwards both are settled at the market's current value: nobody
    has a hidden gain or loss from it, which the next refresh would book. -/
def OnlyThisPositionMoves : Prop := ∀ r : Call, r.Happened → let h := r.hit
  h.y'.side = h.x.side ∧ h.y'.rawBasis.toNat ≤ h.y.rawBasis.toNat + h.gone ∧
  contracts h.y' h.m' ≤ contracts h.y h.m + h.qty + 1 ∧ contracts h.y h.m + h.qty ≤ contracts h.y' h.m' + 1 ∧
  h.x'.posPnl = h.x.posPnl ∧ h.y'.posPnl = h.y.posPnl ∧
  (∀ p ∈ [r.loser.key, r.taker.key], ∀ l, l.market ≠ r.hit.market → (l ∈ positions r.c p ↔ l ∈ positions r.after p)) ∧
  Settled r.after r.loser.key ∧ Settled r.after r.taker.key

/-- 9. The market keeps its contracts, prices, rules and money. Only the units of your side can fall, by the rounding.
    Its count of open positions and its units change by exactly what your two positions change; otherwise it could never
    be closed. -/
def MarketStays : Prop := ∀ r : Call, r.Happened → let h := r.hit
  let k := r.hit.market; let a := r.loser.key; let b := r.taker.key
  h.m' = { h.m with rawBasisLong := h.m'.rawBasisLong, rawBasisShort := h.m'.rawBasisShort
                    activeLegs := h.m'.activeLegs } ∧
  h.m'.rawBasisLong ≤ h.m.rawBasisLong ∧ h.m'.rawBasisShort ≤ h.m.rawBasisShort ∧
  h.m'.activeLegs.toNat + openIn r.c a k + openIn r.c b k =
    h.m.activeLegs.toNat + openIn r.after a k + openIn r.after b k ∧
  h.m'.rawBasisLong.toNat + onSide r.c SIDE_LONG k a + onSide r.c SIDE_LONG k b =
    h.m.rawBasisLong.toNat + onSide r.after SIDE_LONG k a + onSide r.after SIDE_LONG k b ∧
  h.m'.rawBasisShort.toNat + onSide r.c SIDE_SHORT k a + onSide r.c SIDE_SHORT k b =
    h.m.rawBasisShort.toNat + onSide r.after SIDE_SHORT k a + onSide r.after SIDE_SHORT k b

/-- 10. Nobody else loses a contract: on a side that was cut, the position of anybody else can grow by the rounding, at
    most 2 of the smallest units, and never above its units. -/
def OthersKeepTheirs : Prop := ∀ r : Call, r.Happened → ∀ p, PortfolioOf r.c r.pid r.dex.key p →
  p ≠ r.loser.key → p ≠ r.taker.key →
  let old := (position r.c p r.hit.market).natAbs; let new := (position r.after p r.hit.market).natAbs
  old ≤ new ∧ new ≤ old + 2 ∧
    new ≤ onSide r.c SIDE_LONG r.hit.market p + onSide r.c SIDE_SHORT r.hit.market p

/-- 11. The taker needs what somebody who opens a position needs: afterwards all the taker's locks are full with paid
    money, and the initial margins of all positions are covered by money. The `credit` for unpaid gains is 0, as in a
    trade. -/
def TakerCanCarryIt : Prop := ∀ r : Call, r.Happened → let t := r.taker.after
  t.totalLockedMm = t.totalMm ∧
  TradeText.initialMargins r.after r.taker.key ≤ cash t + TradeText.credit r.after r.taker.key

/-- 12. Only the market and the two portfolios change, and of them only the data: they keep their SOL, their owner and
    their size. No tokens move. The rest of both portfolios stays: owner, dex and matcher. What these sentences assume
    is true again afterwards. -/
def OnlyTheseAccounts : Prop := ∀ r : Call, r.Happened →
  r.OnlyChanges [r.hit.market, r.loser.key, r.taker.key] ∧
  (∀ m ∈ r.markets, m.OnlyDataChanges) ∧ r.loser.OnlyDataChanges ∧ r.taker.OnlyDataChanges ∧
  OnlySums r.loser.before r.loser.after ∧ OnlySums r.taker.before r.taker.after ∧ Sane r.after r.pid r.dex.key ∧
  ∀ dex vault, vault ∉ [r.hit.market, r.loser.key, r.taker.key] →
    MoneyBooked r.pid dex vault [r.hit.market, r.loser.key, r.taker.key] r.c r.after

def Promises : Prop := OnlyIf ∧ Works ∧ TakesWhatIsNeeded ∧ EveryPieceHelps ∧ NoTinyPieces ∧ TheFee ∧
  PiecesCostNoMore ∧ OnlyThisPositionMoves ∧ MarketStays ∧ OthersKeepTheirs ∧ TakerCanCarryIt ∧ OnlyTheseAccounts

/-- **The sentences are about something.** Successful calls, and one refused state, with real numbers. None of them is
    on a side that was cut, so the rounding of one contract does not occur in them. -/
def PromisesNV : Prop :=
  -- a piece: less than needed is taken, a position is left, and the taker has more money
  (∃ r : Call, r.Happened ∧ r.hit.qty < r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
    cash r.taker.before < cash r.taker.after) ∧
  -- everything needed is taken: a position is left, and its lock is full again
  (∃ r : Call, r.Happened ∧ r.hit.qty = r.hit.needed ∧ r.hit.x'.side ≠ SIDE_FLAT ∧
    r.hit.x'.lockedMm = r.hit.x'.cachedMm) ∧
  -- the whole position goes; this call also has all that sentence 2 asks for
  (∃ r : Call, r.Happened ∧ r.hit.x'.side = SIDE_FLAT ∧ r.TakerIsReady ∧ r.Distinct ∧
    ∃ vault, 0 < tokens r.c vault ∧ VaultCovers r.c r.pid r.dex.key vault) ∧
  -- money and unpaid gains cover all margins: only the rule of three fifths allows this one
  (∃ r : Call, r.Happened ∧ r.loser.before.totalMm.toNat ≤ cash r.loser.before + r.hit.gains r.loser.key) ∧
  -- the taker has an unpaid gain, which counts nothing: the money alone covers the initial margins
  (∃ r : Call, r.Happened ∧ (∃ l ∈ positions r.after r.taker.key, 0 < l.posPnl) ∧
    TradeText.initialMargins r.after r.taker.key ≤ cash r.taker.after) ∧
  -- the loser has a position in a second market, and a third portfolio holds the market that is taken
  (∃ r : Call, r.Happened ∧ (∃ l ∈ positions r.c r.loser.key, l.side ≠ SIDE_FLAT ∧ l.market ≠ r.hit.market) ∧
    ∃ p, PortfolioOf r.c r.pid r.dex.key p ∧ p ≠ r.loser.key ∧ p ≠ r.taker.key ∧
      position r.c p r.hit.market ≠ 0) ∧
  -- two pieces, one after the other, from the same position, with a fee
  (∃ r s : Call, r.Happened ∧ s.Happened ∧ s.c = r.after ∧ s.pid = r.pid ∧ s.dex.key = r.dex.key ∧
    s.hit.market = r.hit.market ∧ s.loser.key = r.loser.key ∧ cash s.loser.after < cash r.loser.before) ∧
  -- refused: everything is in order, but the lock is full
  (∃ r : Call, Sane r.c r.pid r.dex.key ∧ r.TheseAccounts ∧ r.hit.x.side ≠ SIDE_FLAT ∧
    r.hit.x.lockedMm = r.hit.x.cachedMm ∧ ¬ r.ok)

end Percolator.Core.Audit.TakeoverText
