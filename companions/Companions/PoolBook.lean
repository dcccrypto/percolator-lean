import LeanSVM
import Percolator.Layout
import Companions.CoreCompat
import Companions.OldKernels

/-!
# The pool of a user's market: its loss book and its stop

What the controller asks before it closes winners (op 21) and what the relay asks before it moves the mark (`FeedRelay`, `Crank`) is the same question, so it is
the same function: `pastStop`. The names stay in the namespaces of the controller; this file is only the part that both programs need.
-/
namespace Companions.RiskController

open LeanSVM
open LeanSVM.Math
open Percolator

def MAGIC_RCFG : UInt32 := 0x43524C50 -- "PLRC"

/-! ### Exact byte offsets: `RiskCfg` (472 B, v9). All u64 fields 8-aligned. -/
namespace CfgOff
  def size          : UInt64 := 472
  def magic         : UInt64 := 0    -- u32 "PLRC"
  def bump          : UInt64 := 4    -- u8 bump of rcPda = PDA["plrc", rcfg, bump]
  def venueMode     : UInt64 := 5    -- u8: 0 = book tier only, 1 = venue (attested) tier required
  def attMaxTier    : UInt64 := 6    -- u8: attested venue tier cap (v2.2 ATTESTED_MAX_TIER_DEFAULT = 1)
  def version       : UInt64 := 7    -- u8 = 7 (v9: the rewritten Core); `checkCfg` requires it
  def percProg      : UInt64 := 8
  def dex           : UInt64 := 40
  def market        : UInt64 := 72
  def lpPfl         : UInt64 := 104  -- the LP
  def riskAuth      : UInt64 := 136  -- dial setter (zero = frozen)
  def lpAuth        : UInt64 := 168  -- LP withdrawal authority (LongTailVault PDA / Squads)
  def riskKey       : UInt64 := 200  -- LevGuard report key (zero = no reports)
  def marketId      : UInt64 := 232
  def lambdaBps     : UInt64 := 240
  def kinkBps       : UInt64 := 248
  def utilMaxBps    : UInt64 := 256
  def spreadBps     : UInt64 := 264
  def lLaunch       : UInt64 := 272  -- x100
  def lTier         : UInt64 := 280  -- x100 = floor(1e6 / mkt.imBps)
  def thr0          : UInt64 := 288  -- tier thresholds, collateral atoms
  def thr1          : UInt64 := 296
  def thr2          : UInt64 := 304
  def lev1          : UInt64 := 312  -- tier leverage x100 (tier 0 = lLaunch)
  def lev2          : UInt64 := 320
  def lev3          : UInt64 := 328
  def epochSlots    : UInt64 := 336  -- ratchet epoch (v2.2 RATCHET_EPOCH_SLOTS = 9000)
  def minAgeSlots   : UInt64 := 344  -- LevGuard age gate (v2.2: 6 h = 54000)
  def t0Slot        : UInt64 := 352
  def ceilX100      : UInt64 := 360  -- stored ratcheted ceiling
  def ceilSlot      : UInt64 := 368
  def bufferSeen    : UInt64 := 376  -- last seen mkt.buffer (it falls when bad debt is paid)
  def badDebtSlot   : UInt64 := 384  -- slot in which a fall was last seen (0 = never)
  def repLCap       : UInt64 := 392
  def repNMult      : UInt64 := 400
  def repDepth      : UInt64 := 408
  def repSlot       : UInt64 := 416  -- 0 = no report
  def reportTtl     : UInt64 := 424
  def nFloorAtoms   : UInt64 := 432  -- LevGuard N_floor ($200 in collateral atoms)
  def rcLong        : UInt64 := 440  -- v3: Σ long records, raw-basis units (RC-routed long raw still held)
  def rcShort       : UInt64 := 448  -- v3: Σ short records, raw-basis units
  def lastTarget    : UInt64 := 456  -- the last target of the ceiling, for display; between FeedCheck and the next Trade or Crank: the ticket
  def padBps        : UInt64 := 464  -- the stress band of the LP lock, bps of the mark (PAD_MIN 2000..PAD_MAX; default 2000)
  -- The loss book of a user market's pool (`bookLoss`). It stands in the words of the LevGuard report: such a pool has no report key.
  def bookLossAt    : UInt64 := 392  -- what the pool lost lately, collateral atoms
  def bookMark      : UInt64 := 400  -- the mark at the last look
  def bookSlot      : UInt64 := 408  -- the slot of the last look
  def bookHeld      : UInt64 := 416  -- what the pool held then (`heldNow`); 0 = a pool of a program before 27 Dec
end CfgOff

def CFG_VERSION : UInt8 := 7
/-- What InitRisk makes: a pool that trades only by priced orders (Companions/PoolOrders.lean). `Trade` serves pools that an older program made. -/
def CFG_ORDERS  : UInt8 := 8
/-- The two versions that this program reads. (One subtraction: the certifier's replay rejects an inlined `||`.) -/
def versionOk (v : UInt8) : Bool := v - CFG_VERSION <= 1
theorem versionOk_iff (v : UInt8) : versionOk v = true ↔ v = CFG_VERSION ∨ v = CFG_ORDERS := by
  revert v; decide

/-- The sum, or the largest number if it does not fit. -/
def satAdd (a b : UInt64) : UInt64 := if a + b < a then 0xFFFFFFFFFFFFFFFF else a + b

/-- v8: the leg helpers return scalars, not pairs. lean-svm 24dcb46's strict lowering replay rejects an inlined helper that returns a
    pair from several exits ("replay inline returns disagree on resume location", logs/certify-v8.md); `legLong` / `legRawMag`
    / `legPosMag` are exactly the components of v7b's `legRaw` / `legPos`.
    `legLong`: the leg of `pflData` on market `mid` is long with a nonzero raw basis (flat / absent / zero raw = false). -/
def legLong (pflData mid : UInt64) : SolanaM Bool := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return false
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return false
  return side == SIDE_LONG

/-- Raw basis `Leg.rawBasis` of the leg of `pflData` on market `mid` (flat / absent = 0). Unlike the effective quantity, a leg's
    raw basis moves only with its holder's own fills / liquidation (r3 #1). -/
def legRawMag (pflData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  if side == SIDE_FLAT then return 0
  loadU64 lp LegOff.rawBasis

/-- Effective value of a raw quantity on a side at the live `(oi, raw)` (Core `effQtyCeil`, K:238). -/
@[noinline] def sideEff (mData : Ptr) (long : Bool) (q : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  OldKernels.effQtyCeil q oi raw

/-- `|eff|` of the leg of `pflData` on market `mid` with Core's own `effQtyCeil` (K:238-244) against the live market side
    (flat / absent = 0); its side is `legLong`. -/
@[noinline] def legPosMag (pflData mData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pflData mid 0
  if slot >= MAX_LEGS then return 0
  let lp := OldKernels.legPtrAt pflData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return 0
  sideEff mData (side == SIDE_LONG) rawB

/-- `legLong` as a word: a function that is called and not copied may not answer with a `Bool` (the certifier). -/
@[noinline] def longWord (pflData mid : UInt64) : SolanaM UInt64 := do
  if (← legLong pflData mid) then return 1
  return 0

/-- LP conservative equity as Core counts it in its IM check (K:420-423): `capital + totalLockedMm`. -/
def lpEquity (lpData : Ptr) : SolanaM UInt64 := do
  checkedAdd64 (← loadU64 lpData PflOff.capital) (← loadU64 lpData PflOff.totalLockedMm)

/-- v7b (council lean-risk-r8 #2): pure form of `freshEquity`: the IM equity `eq = capital + totalLockedMm` a book keeps after
    Core settles a pending loss `loss` of its leg, which first burns the leg's unrealized `posPnl`, then free capital, then the
    leg's `lockedMm` (`settleFirewallLoss` K:760-790); beyond that it is bad debt (eq 0). A pending GAIN is not counted. -/
def settledEq (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net >= eq then 0 else eq - net

/-- v7b: the bad debt the same settle would leave (Core's shortfall `sf`, refused 107 on a trade, K:697-699): `net − eq` when the loss
    exceeds the book's equity, else 0. -/
def settledDebt (eq loss posPnl : UInt64) : UInt64 :=
  let net := if loss > posPnl then loss - posPnl else 0
  if net > eq then net - eq else 0

/-- v7b (council lean-risk-r8 #2): a book's IM equity as Core will count it once it settles: Core books a portfolio's mark and
    funding loss into its capital only when that leg settles (`settleAndRefreshLeg` K:793-820: `loss = ⌈rawB·(entryK − kSide) /
    (POS_SCALE·K_SCALE)⌉`, and UpdateOracle moves `kSide` by the price move and funding together, SO:217-247). The RC reads the
    stored `capital + totalLockedMm` and subtracts the loss it would settle against the market's live `kSide`, so the per-book rule
    and N never read a stale book. A book that is fresh (`entryK == kSide`, e.g. the book a fill just settled) reads as stored. -/
@[noinline] def freshEquity (mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let eq ← lpEquity lpData
  let slot ← OldKernels.findLegLoop lpData mid 0
  if slot >= MAX_LEGS then return eq
  let lp := OldKernels.legPtrAt lpData slot
  let side ← loadU8 lp LegOff.side
  let rawB ← loadU64 lp LegOff.rawBasis
  if side == SIDE_FLAT || rawB == 0 then return eq
  let kSide ← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let entryK ← loadU64 lp LegOff.entryK
  if entryK <= kSide then return eq
  let loss ← OldKernels.mulDiv64CeilSat rawB (entryK - kSide) (POS_SCALE * K_SCALE)
  let pp ← loadU64 lp LegOff.posPnl
  return settledEq eq loss pp

/-- Core's largest move of a user's market a step, bps: only markets of users have it. -/
def USER_MOVE_BPS : UInt64 := 90

/-! ### The loss book of a user market's pool (docs/pool-orders.md, "Whoever can move the price")
    The price of a thin token can be moved by whoever pays for it, and no rule about prices sees the difference to a real move. So the
    pool of a user's market counts what it loses. The loss of a pool between two looks is its position times the move of the mark. A
    fill changes the position, so it looks first and writes down what it leaves. Core can cut the position without this program; the book then goes on with what it
    wrote down, and the mark waits until somebody has looked (`wasCut`). Deposits and withdrawals do not enter, so nobody can hide a loss with money.
    A gain pays back a loss and never counts ahead. The book forgets a tenth of the pool a day, for all the time since the last look: a refused
    opening leaves no look, so with a limit of one day a pool that lost a fifth would never open again.
    A side of the market may be worth `(a tenth of the pool - the loss) * 2`: a fifth of the pool with an empty book, nothing after a
    loss of a tenth. So moves of up to 50 % take no more than a tenth of the pool and what the book forgets meanwhile
    (`PoolOrdersVerify.pushes_take_a_tenth`). What a larger move can still take is cut by `lostTooMuch`: then anybody may
    have the winners closed. -/
def BOOK_DAY   : UInt64 := 216000 -- slots
def BOOK_YEAR  : UInt64 := 78840000 -- 365 days: longer than any loss lasts, and nothing overflows
def LOSS_PARTS : UInt64 := 10     -- a tenth of the pool a day
def LOSS_STOP  : UInt64 := 5      -- from a fifth of what is left on, the winners are closed
def LOSS_LEVER : UInt64 := 2      -- 1 / the largest move (50 %) that the tenth is meant for

/-- What the book forgets in `dt` slots. -/
def fadeOf (eq dt : UInt64) : SolanaM UInt64 := mulDiv64 (eq / LOSS_PARTS) (if dt < BOOK_YEAR then dt else BOOK_YEAR) BOOK_DAY

/-- The loss after a move by which the pool lost (`lost`) or gained `v`. -/
def bookNext (loss fade v : UInt64) (lost : Bool) : UInt64 :=
  let l := if loss < fade then 0 else loss - fade
  if lost then satAdd l v else if l < v then 0 else l - v

/-- What the money at risk is, for the size of a side: all of the pool, or for a pool with a book twice what is left of its tenth. -/
def bookRoom (eq loss : UInt64) : UInt64 :=
  let most := eq / LOSS_PARTS
  if most < loss then 0 else (most - loss) * LOSS_LEVER

/-- 1 for a pool with a loss book: a pool of priced orders on a market of a user. -/
@[noinline] def hasBook (cData mData : Ptr) : SolanaM UInt64 := do
  if (← loadU8 cData CfgOff.version) != CFG_ORDERS then return 0
  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return 0
  return 1

/-- What a position of `units` on side `long` is worth in contracts, rounded down: all that Core lets its holder trade away. -/
@[noinline] def sideWorth (mData : Ptr) (long : Bool) (units : UInt64) : SolanaM UInt64 := do
  let oi  ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let raw ← loadU64 mData (if long then MktOff.rawBasisLong else MktOff.rawBasisShort)
  OldKernels.worth units oi raw

/-! What the pool held at the last look, in one word: the contracts, bit 62 (always, so the word is not 0) and bit 63 for long. A side holds less than 2^54 contracts. -/
def HELD_SEEN : UInt64 := 0x4000000000000000
def HELD_LONG : UInt64 := 0x8000000000000000
def heldWord (m : UInt64) (long : Bool) : UInt64 := m ||| HELD_SEEN ||| (if long then HELD_LONG else 0)
def heldMag  (w : UInt64) : UInt64 := w &&& 0x3FFFFFFFFFFFFFFF
def heldLong (w : UInt64) : Bool := w >>> 63 == 1

/-- **What the pool holds**, in contracts, rounded down: what ops 16 and 21 can close. The wait of the mark, the stop, the book and the closes all ask this function. When
    the wait rounded up, one atom on a side that Core had cut kept the mark still, and no op could close it (review of 27 Dec). -/
@[noinline] def poolHas (mData lpData mid : UInt64) : SolanaM UInt64 := do
  sideWorth mData (← legLong lpData mid) (← legRawMag lpData mid)

/-- The same with its side, as the book keeps it. -/
@[noinline] def heldNow (mData lpData mid : UInt64) : SolanaM UInt64 := do
  return heldWord (← poolHas mData lpData mid) (← legLong lpData mid)

/-- 1 if the pool holds less than at the last look. Every fill writes down what it leaves, so then somebody went past this program: Core lets anybody close a broke seat
    (Op 12), and that cuts the pool's contracts; it lets anybody take over a position under its margin (Op 15) and clear units that are worth nothing (Op 13). What the mark
    has moved since the last look was lost on the contracts of then. -/
@[noinline] def wasCut (cData mData lpData mid : UInt64) : SolanaM UInt64 := do
  if heldMag (← heldNow mData lpData mid) < heldMag (← loadU64 cData CfgOff.bookHeld) then return 1
  return 0

/-- What `m` contracts are worth over a move from `was` to `mark`; rounded against the pool's room. -/
@[noinline] def moveWorth (m was mark : UInt64) (lost : Bool) : SolanaM UInt64 := do
  let d := if was < mark then mark - was else was - mark
  if lost then OldKernels.mulDiv64CeilSat m d POS_SCALE else mulDiv64 m d POS_SCALE

/-- The loss book as it stands now: what it said at the last look, less what it forgets, and the move of the mark since then on the contracts that the pool held then,
    whatever Core has left of them. It writes nothing: `bookLoss` stores it, and the relay only asks. -/
@[noinline] def bookAt (cData mData lpData mid now : UInt64) : SolanaM UInt64 := do
  let seen ← loadU64 cData CfgOff.bookHeld
  let held ← if seen == 0 then heldNow mData lpData mid else pure seen
  let mark ← loadU64 mData MktOff.markPrice
  let was ← loadU64 cData CfgOff.bookMark
  let last ← loadU64 cData CfgOff.bookSlot
  let lost := heldLong held == (mark < was)
  let v ← moveWorth (heldMag held) was mark lost
  let fade ← fadeOf (← freshEquity mData lpData mid) (now - last)
  return bookNext (← loadU64 cData CfgOff.bookLossAt) fade v lost

/-! ### EXPERIMENT (match-exp-0101), not for a release: room that grows with the other side
    A side may be worth the room of today plus what the other side is worth, and at most `LEND_TIMES` times the room. When a close leaves the pool with more than the room
    (and more than it held before), what is above is written down here and called back from the other side, by ops 21 and 16. It stands in the word of the LevGuard floor,
    which a pool with a book never reads; bit 62 says that this program wrote it. -/
def LEND_TIMES : UInt64 := 2
def LEND_CALL  : UInt64 := 1 -- 0: nothing is called back (to measure what that costs)
def LENT_SEEN  : UInt64 := 0x4000000000000000

/-- The contracts that are to be called back. -/
@[noinline] def lentNow (cData mData lpData mid : UInt64) : SolanaM UInt64 := do
  let w ← loadU64 cData CfgOff.nFloorAtoms
  if w < LENT_SEEN then return 0
  let has ← poolHas mData lpData mid
  let m := w - LENT_SEEN
  return (if m < has then m else has)

end Companions.RiskController

namespace Companions.PoolOrders

open LeanSVM
open LeanSVM.Math
open Percolator
open Companions.RiskController

/-- A price may be this many slots old when it lands (2 s at 0.2 s a slot). -/
def FRESH_SLOTS : UInt64 := 10
/-- And this many seconds on the chain's clock after the time that its signers put into the fill. Slots do not pass while the chain stands still, so without
    this a fill from before a halt of hours lands in the first slot after it, at the old price. The chain's clock is up to 10 s behind, never far ahead. -/
def FRESH_TIME  : UInt64 := 20
/-- SettleClose: the price is made at least this many seconds after the wish. Both are chain time, and the chain's clock is behind: on mainnet by less than
    1 s half of the time, 3.6 s in 5 of 100, 9.4 s at worst in a day. So 12 s here is a price that nobody has seen when he asks. -/
def ASK_DELAY : UInt64 := 12
/-- SettleClose works for this long after the wish, DropClose from then on. -/
def ASK_LIFE  : UInt64 := 20
/-- With a feed of our pushers a quorum of the posts that the price counts was made at least `PUSH_DELAY` slots after the wish (`publishSlot` is the
    slot of the k-th newest post that agrees, `PushFeedModel.agg_slot_quorum`) and is at most `PUSH_AGE` slots old: each pusher posts every 10.5 s,
    so right after a post the second newest is about 3.5 s old. -/
def PUSH_DELAY : UInt64 := 15
def PUSH_AGE   : UInt64 := 60
/-- and this is the last slot after the wish in which it can be filled. A pusher that fell silent may hold the time of the feed back for a while. -/
def PUSH_LIFE  : UInt64 := 150
/-- A wish that is up to so many slots older than the pool's close beside it keeps its slot exactly; an older one, up to `PUSH_LIFE`, to two slots (`lateOf`: the
    105 values that byte 7 has above `PUSH_LIFE`). -/
def EARLY_EXACT : UInt64 := 60
/-- An opening needs the mark this close to both prices (bps). It protects the trader from paying for a mark that lags; the pool does not need it, the trader
    pays the worse of the two anyway. 30 as for fills at the mark would close quiet tokens: after a trade their sources differ by the DEX's own fee. -/
def ORDER_GAP  : UInt64 := 100
/-- A pool on a user's market whose own position is worth more than its money divided by this closes the seats on the other side, whatever it has lost. A side
    may open a fifth of the pool, so only a price that ran far, or a close out of two equal sides after such a run, gets it there. -/
def POOL_SHARE : UInt64 := 2

/-- `a - b`, or 0. -/
@[noinline] def overOr0 (a b : UInt64) : SolanaM UInt64 := do
  if a <= b then return 0
  return a - b

/-- What the position in market `mid` won (`won`) or lost since it was last settled, in money, rounded up. -/
@[noinline] def movedBy (mData pData mid : UInt64) (won : Bool) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pData mid 0
  if slot >= MAX_LEGS then return 0
  let l := OldKernels.legPtrAt pData slot
  let k ← loadU64 mData (if (← loadU8 l LegOff.side) == SIDE_LONG then MktOff.kLong else MktOff.kShort)
  let e ← loadU64 l LegOff.entryK
  let d ← overOr0 (if won then k else e) (if won then e else k)
  OldKernels.mulDiv64CeilSat (← loadU64 l LegOff.rawBasis) d (POS_SCALE * K_SCALE)

/-- The gain that the market still owes the position. -/
@[noinline] def unpaidOf (pData mid : UInt64) : SolanaM UInt64 := do
  let slot ← OldKernels.findLegLoop pData mid 0
  if slot >= MAX_LEGS then return 0
  loadU64 (OldKernels.legPtrAt pData slot) LegOff.posPnl

/-- What a portfolio with one position has after a settlement. `out`: its money; its money and the gains that it is owed; what it owes on top. -/
@[noinline] def settledNow (mData pData mid : UInt64) (out : Ptr) : SolanaM Unit := do
  let eq ← lpEquity pData
  let loss ← movedBy mData pData mid false
  let gains := satAdd (← unpaidOf pData mid) (← movedBy mData pData mid true)
  let left := settledEq eq loss gains
  storeU64 out 0 left
  storeU64 out 8 (satAdd left (← overOr0 gains loss))
  storeU64 out 16 (settledDebt eq loss gains)

/-- What the pool has, with the gains that the market still owes it, settled or not. `freshEquity` leaves them out, which is right for how much may be
    opened. Here it would close winners of a pool that has lost little: whoever settles the pool at the worst price and not after it came back, or not the
    losers, would make it look poorer than it is. -/
@[noinline] def poolWorth (mData lpData mid : UInt64) : SolanaM UInt64 := do
  let st ← stackAlloc 24
  settledNow mData lpData mid st
  loadU64 st 8

/-- What the pool's own position is worth, rounded up. -/
@[noinline] def poolHeld (mData lpData mid : UInt64) : SolanaM UInt64 := do
  OldKernels.mulDiv64CeilSat (← poolHas mData lpData mid) (← loadU64 mData MktOff.markPrice) POS_SCALE

/-- **The stop.** 1 for a pool that lost more than a fifth of what it still has (`loss`, from its book), or whose own position is worth more than half of it. -/
@[noinline] def pastStop (mData lpData mid loss : UInt64) : SolanaM UInt64 := do
  let eq ← poolWorth mData lpData mid
  if eq / LOSS_STOP < loss then return 1
  if eq / POOL_SHARE < (← poolHeld mData lpData mid) then return 1
  return 0

/-- **The mark waits for the close.** 1 if the mark may not move (`up` = 1: higher) now, because the pool is at its stop and would lose by it: it holds
    something on the other side, however little. Then the seats that win against it are closed first, by ops 21 and 16, which anybody may send. The other way the mark is free. So
    however late the keeper is, the pool is never further past its stop than the last step that the mark made.
    No size is let through: until 27 Dec a position under a 200th of the pool's money was, and a person on both sides took a third of a pool in such pieces. Dust does not hold
    a market for long either: it costs the pool nothing, so the mark goes on as soon as the book has forgotten what the pool is past its stop.
    And 1 both ways if the pool holds less than at the last look (`wasCut`): the loss up to here is not in the book yet, and the next step of the mark would mix it with what comes
    after. Op 21 looks, with any seat or with none, and so does every fill. -/
@[noinline] def markWaits (cData mData lpData now up : UInt64) : SolanaM UInt64 := do
  if (← hasBook cData mData) == 0 then return 0
  let mid ← loadU64 mData MktOff.marketId
  if (← wasCut cData mData lpData mid) == 1 then return 1
  if (← poolHas mData lpData mid) == 0 then return 0
  if (← longWord lpData mid) == up then return 0
  if (← lentNow cData mData lpData mid) != 0 then return 1
  pastStop mData lpData mid (← bookAt cData mData lpData mid now)

end Companions.PoolOrders
