/-
  Companions.PoolTaken
    PROTOTYPE, not deployed. The chain takes an order first; its price is made afterwards. Why: docs/look-root.md.

    With op 14 an order stands on the chain only when it is filled, together with a price that was public before. In between its trader can still make the fill fail,
    through any of a dozen doors. Here the order is written into the seat first (op 27 `Take`), and only then a price for it exists. From that moment on

    - nothing that anybody does decides whether the order fills. Every question of the program is asked once, at the take, with what the order needs set aside:
      its number is used, the seat's money stays in, its room on the side is kept (`HELD`), the mark and the pool's fee are written down;
    - what it fills at, and whether, is a function of what the take has written down and of the price (`outcome`).

    The fill (op 28 `FillTaken`) is what it would have been in the slot of the take. Whoever closes or opens in between comes after it, however the two land.

    Ops: 27 Take, 28 FillTaken, 29 EndTaken. Op 14 is gone. All others are those of PoolOrders. User markets only: on a public feed two more words in the pool's
    account are needed (`HELD` stands in the words of the report key here, which a pool with a loss book does not have).
-/
import Companions.PoolOrders

namespace Companions.PoolTaken

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Companions.PdaAccounts
open Companions.RiskController hiding requireNonDup dispatch entrypoint
open Companions.PoolOrders hiding dispatch entrypoint

local notation "nonDup" => Companions.RiskController.requireNonDup

/-- `[173, 1 taken | 2 filled | 3 ended by its price | 4 its time is over, price, quantity, slot of the take]` -/
def EVT_TAKEN : UInt64 := 173

/-! ### The order that waits for its price, in the seat -/
namespace TkOff
  def slot  : UInt64 := 320 -- in which the chain took it; 0: none
  def qty   : UInt64 := 328
  def worst : UInt64 := 336
  def mark  : UInt64 := 344 -- the mark then
  def flags : UInt64 := 352 -- bit 0 buys, bit 1 reduce-only, bit 2 it opens something (the gates of an opening were asked, and it pays the fee)
  def fee   : UInt64 := 360 -- the pool's spread and crowd fee then, bps
  def held  : UInt64 := 368 -- contracts of room that are kept for it
  def seq   : UInt64 := 376
end TkOff
theorem tk_layout : SeatOff.taken = TkOff.slot ∧ TkOff.seq + 8 = SeatOff.size := by decide

/-- Contracts that taken orders will still open, long and short, in the pool's account. -/
def HELD_LONG  : UInt64 := 200
def HELD_SHORT : UInt64 := 208

/-- The price of a taken order is the state of its source at the end of exactly this slot after the take, whoever says it and whenever. "The first price that a server has" would
    be another one for each server: two honest ones that began with different slots would never sign together, and a hacked one could choose between them (`look/doors.py`). -/
def TAKE_PRICE : UInt64 := 1
/-- So long the fill may land, always at that price: a fill that is held up gives nobody anything to wait for. -/
def TAKE_LIFE  : UInt64 := 60
/-- Money that an opening has to leave over at the take, bps of the position after it: the mark can go 1.7 % at once and 0.07 % a slot until the fill, and Core must not refuse it for that. -/
def TAKE_ROOM  : UInt64 := 600

/-- The dearest fee that an opening may have, bps. Core fills nothing further than 10 % from the mark (user markets), and until the fill the mark may have gone 6 % and the price lies 1 % off:
    a fill that Core refuses would be a way out after the price. -/
def TAKE_FEE   : UInt64 := 300

/-! ### What the price decides, as pure functions -/

/-- 1 if the price is no further than `ORDER_GAP` from the mark of the take; else an opening is not filled. -/
@[noinline] def nearMark (mark lo hi : UInt64) : SolanaM UInt64 := do
  let d := mark / 100
  if mark + d < hi then return 0
  if lo + d < mark then return 0
  return 1

/-- 1 if the trader's own limit holds. -/
@[noinline] def worstHolds (px worst buys : UInt64) : SolanaM UInt64 := do
  if buys == 0 then
    if px < worst then return 0
    return 1
  if worst < px then return 0
  return 1

/-- The price before the fee: of the mark of the take, not of the mark of now, which anybody can move. The worse of the two for the trader. -/
@[noinline] def takenBase (mark lo hi buys : UInt64) : SolanaM UInt64 := do
  if buys == 0 then
    if lo < mark then return lo
    return mark
  if mark < hi then return hi
  return mark

@[noinline] def sideHeld (flags : UInt64) : SolanaM UInt64 := do
  if flags &&& 1 == 0 then return HELD_SHORT
  return HELD_LONG

/-- 1 while an order waits for its price and may still be filled. -/
@[noinline] def takenOpen (s : Ptr) (now : UInt64) : SolanaM UInt64 := do
  let t ← loadU64 s TkOff.slot
  if t == 0 then return 0
  if t + TAKE_LIFE < now then return 0
  return 1

/-- The order is over, and its room is free again. -/
@[noinline] def takenOver (cData s how px qty : UInt64) : SolanaM Unit := do
  let w ← sideHeld (← loadU64 s TkOff.flags)
  storeU64 cData w (← overOr0 (← loadU64 cData w) (← loadU64 s TkOff.held))
  log64 EVT_TAKEN how px qty (← loadU64 s TkOff.slot)
  storeU64 s TkOff.slot 0
  storeU64 s TkOff.held 0

/-! ### Take -/

/-- The price of the fill, or 0: this price ends the order. Of the take and the price alone. `q`: the lowest and the highest price. -/
@[noinline] def takenPx (s q : Ptr) : SolanaM UInt64 := do
  let flags ← loadU64 s TkOff.flags
  let mark ← loadU64 s TkOff.mark
  if flags &&& 4 != 0 then
    if (← nearMark mark (← loadU64 q 0) (← loadU64 q 8)) == 0 then return 0
  let base ← takenBase mark (← loadU64 q 0) (← loadU64 q 8) (flags &&& 1)
  let px ← feePx base (← loadU64 s TkOff.fee) ((flags &&& 1) != 0)
  if (← worstHolds px (← loadU64 s TkOff.worst) (flags &&& 1)) == 0 then return 0
  return px

/-- The order is this seat's next one, signed by somebody who may trade for it, and its time has come and is not over. -/
@[noinline] def checkTake (seat : AccountView) (b : Ptr) (now : UInt64) : SolanaM Unit := do
  let s := AccountView.dataPtr seat
  let o := b + 112
  requireKeyEq (o + OrdOff.seat) (AccountView.keyPtr seat) OErr.badSeat
  mayTrade s (b + 16) now
  SolanaM.require ((← loadU64 o OrdOff.flags) <= 3) OErr.badOrder
  numberFree s o
  SolanaM.require ((← loadU64 o OrdOff.worst) != 0) OErr.badOrder
  SolanaM.require (now <= (← loadU64 o OrdOff.last)) OErr.expired
  SolanaM.require ((← loadU64 o OrdOff.made) <= now) OErr.expired

/-! The numbers of the gates: a table of words. -/
namespace G
  def qty    : UInt64 := 0
  def opens  : UInt64 := 8   -- contracts that the order opens
  def after  : UInt64 := 16  -- the seat's position after it
  def held   : UInt64 := 24  -- room that is kept for others on this side
  def lpL    : UInt64 := 32  -- 0/1: the pool is long after it, and after all that is kept
  def lpM    : UInt64 := 40
  def lpMid  : UInt64 := 48  -- the pool's position after the reducing part alone
  def eq     : UInt64 := 56  -- the pool's money
  def n      : UInt64 := 64  -- contracts that a side may hold
  def users  : UInt64 := 72  -- what the side holds then without the pool
  def mark   : UInt64 := 80
  def fee    : UInt64 := 88
  def now    : UInt64 := 96
  def buys   : UInt64 := 104
  def cap    : UInt64 := 112 -- the limit of the feed, 1e-6 USD
  def oi     : UInt64 := 120
  def n0     : UInt64 := 128
  def size   : UInt64 := 136
end G

/-- `a` contracts on the side `aL` (0/1) and then `b` on the side `bL`: the size of the sum, its side at `out + 0` (0/1), size at `out + 8`. -/
@[noinline] def addSide (out aL a bL b : UInt64) : SolanaM Unit := do
  if aL == bL then storeTwo aL (← checkedAdd64 a b) out
  else if a < b then storeTwo bL (b - a) out
  else storeTwo aL (a - b) out

/-- What the order opens and what everybody holds after it. `sim`: as `fillPre` left it. -/
@[noinline] def gateSizes (cData mData sim g : Ptr) : SolanaM Unit := do
  let buys := (← loadU64 sim Sim.flags) &&& 1
  let qty ← loadU64 sim Sim.qty
  let tbM ← loadU64 sim Sim.tbM
  let tbL := (← loadU8 sim Sim.tbL).toUInt64
  storeU64 g G.buys buys
  storeU64 g G.qty qty
  if tbM == 0 then
    storeU64 g G.opens qty
    storeU64 g G.after qty
  else if tbL == buys then
    storeU64 g G.opens qty
    storeU64 g G.after (← checkedAdd64 tbM qty)
  else
    storeU64 g G.opens (← overOr0 qty tbM)
    storeU64 g G.after (← apartBy qty tbM)
  let held ← loadU64 cData (← sideHeld buys)
  storeU64 g G.held held
  let lbL := (← loadU8 sim Sim.lbL).toUInt64
  let lbM ← loadU64 sim Sim.lbM
  -- the pool takes the other side
  let red ← overOr0 qty (← loadU64 g G.opens)
  addSide (g + G.lpL) lbL lbM (buys ^^^ 1) red
  storeU64 g G.lpMid (← loadU64 g G.lpM)
  addSide (g + G.lpL) lbL lbM (buys ^^^ 1) (← checkedAdd64 qty held)
  storeU64 g G.mark (← loadU64 mData MktOff.markPrice)
  storeU64 g G.now (← loadU64 sim Sim.now)

/-- The room on this side, with all that is kept for others counted as filled. -/
@[noinline] def gateRoom (cData mData lpData sim g : Ptr) : SolanaM Unit := do
  let buys := (← loadU64 g G.buys) == 1
  let mark ← loadU64 g G.mark
  let now ← loadU64 g G.now
  SolanaM.require (satAdd (← loadU64 cData CfgOff.t0Slot) (← loadU64 cData CfgOff.minAgeSlots) <= now) RErr.tooYoung
  let eq ← freshEquity mData lpData (← loadU64 sim Sim.mid)
  let n0 ← sideMost cData mData eq mark
  let n ← nEff cData n0 mark now
  storeU64 g G.eq eq
  storeU64 g G.n0 n0
  storeU64 g G.n n
  let lbL := (← loadU8 sim Sim.lbL) == 1
  let pre ← usersSide mData buys lbL (← loadU64 sim Sim.lbM)
  let users ← checkedAdd64 (← checkedAdd64 pre (← loadU64 g G.held)) (← loadU64 g G.opens)
  storeU64 g G.users users
  SolanaM.require (n > 0) RErr.capacityFull
  SolanaM.require (users <= n) RErr.capacityFull
  let pool ← if (← loadU64 g G.lpL) == (← loadU64 g G.buys) then loadU64 g G.lpM else pure 0
  storeU64 g G.oi (← checkedAdd64 users pool)

/-- The limit of the feed and of Core on the open interest. -/
@[noinline] def gateCap (mData g : Ptr) : SolanaM Unit := do
  let oi ← loadU64 g G.oi
  let usd ← OldKernels.mulDiv64CeilSat oi (← loadU64 g G.mark) POS_SCALE
  SolanaM.require (usd <= (← loadU64 g G.cap)) OErr.full
  SolanaM.require (oi <= (← loadU64 mData MktOff.maxOi)) OErr.full

/-- The fee of an opening, as `fastPx` has it. -/
@[noinline] def gateFee (cData mData g : Ptr) : SolanaM Unit := do
  let most ← capUnits mData (← loadU64 g G.cap)
  let n ← lowerOf most (← loadU64 g G.n)
  let uf ← utilFee (← loadU64 g G.users) n (← loadU64 cData CfgOff.kinkBps) (← loadU64 cData CfgOff.utilMaxBps)
  let part ← if uf == 0 then pure 0 else mulDiv64Ceil uf (← loadU64 g G.opens) (← loadU64 g G.qty)
  let fee := (← loadU64 cData CfgOff.spreadBps) + part
  SolanaM.require (fee <= TAKE_FEE) RErr.capacityFull
  storeU64 g G.fee fee

/-- The rate of the margin that the pool asks for. -/
@[noinline] def gateRate (cData mData g : Ptr) : SolanaM UInt64 := do
  let now ← loadU64 g G.now
  let l ← lInForce cData (← liveTarget cData mData (← loadU64 g G.eq) now) now
  let base := baseImr (← loadU64 mData MktOff.imBps) l
  if (← loadU64 g G.lpM) <= (← loadU64 g G.lpMid) then return base
  dynImr (← loadU64 g G.users) (← loadU64 g G.n) base (← loadU64 cData CfgOff.kinkBps)

/-- The seat's money covers the margin of its position after the order, the fee, and `TAKE_ROOM` for the way of the mark until the fill. -/
@[noinline] def gateMoney (cData mData tData g : Ptr) : SolanaM Unit := do
  let mark ← loadU64 g G.mark
  let after ← loadU64 g G.after
  let need ← sideMarginAdl mData ((← loadU64 g G.buys) == 1) after mark (← gateRate cData mData g)
  let worth ← OldKernels.mulDiv64CeilSat after mark POS_SCALE
  let paid ← OldKernels.mulDiv64CeilSat (← loadU64 g G.qty) mark POS_SCALE
  let room ← OldKernels.mulDiv64CeilSat worth TAKE_ROOM BPS_DEN
  let fee ← OldKernels.mulDiv64CeilSat paid ((← loadU64 g G.fee) + ORDER_GAP + (← loadU64 mData MktOff.tradeFeeBps)) BPS_DEN
  let has ← freshEquity mData tData (← loadU64 mData MktOff.marketId)
  SolanaM.require (satAdd (satAdd need room) fee <= has) RErr.leverage

/-- The pool: Core's margin for what it holds then, its own limit of size and its lock. -/
@[noinline] def gatePool (cData mData lpData g : Ptr) : SolanaM Unit := do
  let long := (← loadU64 g G.lpL) == 1
  let m ← loadU64 g G.lpM
  SolanaM.require ((← carries mData lpData m (← loadU64 g G.qty) long) == 1) RErr.lpLock
  let more ← checkedAdd64 (← loadU64 g G.opens) (← loadU64 g G.held)
  let rcL ← checkedAdd64 (← loadU64 cData CfgOff.rcLong) (← if (← loadU64 g G.buys) == 1 then pure more else pure 0)
  let rcS ← checkedAdd64 (← loadU64 cData CfgOff.rcShort) (← if (← loadU64 g G.buys) == 1 then pure 0 else pure more)
  let wa ← wLive mData long m rcL rcS
  SolanaM.require (wa <= (← loadU64 g G.n0)) RErr.lpCapacity
  SolanaM.require (← lpCovers cData mData lpData (← loadU64 mData MktOff.marketId) long m rcL rcS) RErr.lpLock

/-- An opening: every question that `FastFill` asks before and after its trade, asked now. `t`: mkt, pfl, lp, relay, root, cfg as data, source as an account. -/
@[noinline] def takeGates (t sim g : Ptr) : SolanaM Unit := do
  let mData ← loadU64 t 0
  let rl ← loadU64 t 24
  let cData ← loadU64 t 40
  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) RErr.lpCapacity
  SolanaM.require (satAdd (← loadU64 g G.now) TAKE_LIFE <= satAdd (← loadU64 mData MktOff.lastOracleSlot) (← loadU64 mData MktOff.maxStaleness)) PErr.oracleStale
  let src : AccountView := ← loadU64 t 48
  openLimit rl (← loadU64 t 32) (g + G.cap) src PushFeed.CAP_MAX
  gateSizes cData mData sim g
  gateRoom cData mData (← loadU64 t 16) sim g
  gateCap mData g
  gateFee cData mData g
  gateMoney cData mData (← loadU64 t 8) g
  gatePool cData mData (← loadU64 t 16) g

/-- The order is written down, with its room. -/
@[noinline] def writeTaken (cData s o sim g : Ptr) : SolanaM Unit := do
  let opens ← loadU64 g G.opens
  let flags := (← loadU64 o OrdOff.flags) &&& 3
  storeU64 s TkOff.slot (← loadU64 sim Sim.now)
  storeU64 s TkOff.qty (← loadU64 o OrdOff.qty)
  storeU64 s TkOff.worst (← loadU64 o OrdOff.worst)
  storeU64 s TkOff.seq (← loadU64 o OrdOff.seq)
  storeU64 s TkOff.held opens
  let w ← sideHeld flags
  storeU64 cData w (← checkedAdd64 (← loadU64 cData w) opens)
  storeU64 s TkOff.fee (← loadU64 g G.fee)
  -- one that opens nothing now opens nothing later either: the pool may close the position before the price comes, and nobody has asked the gates
  let kind : UInt64 := if opens == 0 then 2 else 4
  storeU64 s TkOff.flags (flags ||| kind)

/-- Op 27 `Take` `[rcfg(W), mkt, pfl, lp, seat(W), rec(W), relayCfg, relayRoot, source, instructionsSysvar]`, data `[27]`, the signed order as the first instruction
    (as for op 14). Anybody may send it, the trader too. From here on the order fills or ends by its price alone. -/
def handleTake (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 10) Err.invalidInstructionData
  let mkt    ← AccountView.nextCursor rcfg
  let pfl    ← AccountView.nextCursor mkt
  let lp     ← AccountView.nextCursor pfl
  let seat   ← AccountView.nextCursor lp
  let rec    ← AccountView.nextCursor seat
  let relay  ← AccountView.nextCursor rec
  let root   ← AccountView.nextCursor relay
  let source ← AccountView.nextCursor root
  let ixs    ← AccountView.nextCursor source
  nonDup rcfg; nonDup mkt; nonDup lp; nonDup root; nonDup source; nonDup ixs
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkOrders cData
  checkBoundMkt mkt cData
  checkLp lp cData
  checkSeatAccounts rcfg pfl seat rec progId
  checkRelay mkt relay
  checkRootOf relay root
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← hasBook cData mData) == 1) OErr.notOrders
  let s := AccountView.dataPtr seat
  let now ← OldKernels.getClockSlot
  -- one that nobody filled in its time makes room for the next
  SolanaM.require ((← takenOpen s now) == 0) OErr.busy
  if (← loadU64 s TkOff.slot) != 0 then takenOver cData s 4 0 0
  let b ← signedOrder ixs
  let o := b + 112
  forceOver s now
  mayFill s (← loadU64 o OrdOff.flags)
  checkTake seat b now
  let sim ← stackAlloc 256
  let g ← stackAlloc 136
  let exitQ ← fillPre cData mData (AccountView.dataPtr lp) (AccountView.dataPtr pfl) (AccountView.dataPtr rec) sim (← loadU64 o OrdOff.qty) (← loadU64 o OrdOff.flags) now
  storeU64 g G.opens 0
  storeU64 g G.fee 0
  if exitQ != 1 then
    let t ← stackAlloc 56
    storeU64 t 0 mData
    storeU64 t 8 (AccountView.dataPtr pfl)
    storeU64 t 16 (AccountView.dataPtr lp)
    storeU64 t 24 (AccountView.dataPtr relay)
    storeU64 t 32 (AccountView.dataPtr root)
    storeU64 t 40 cData
    storeU64 t 48 source
    takeGates t sim g
  numberUse s o
  storeU64 s TkOff.mark (← loadU64 mData MktOff.markPrice)
  writeTaken cData s o sim g
  -- the base is never better than the mark: an order that would not even fill there only keeps room from others
  let q ← stackAlloc 16
  let mark ← loadU64 s TkOff.mark
  storeTwo mark mark q
  SolanaM.require ((← takenPx s q) != 0) OErr.worstPrice
  log64 EVT_TAKEN 1 (← loadU64 s TkOff.mark) (← loadU64 s TkOff.qty) now

/-! ### Fill -/

/-- The price is that of the slot after the take, by servers that sign for this very order. `d`: the data, with the slot of the take at 32 and of the price at 40. -/
@[noinline] def checkMade (s d now : UInt64) : SolanaM Unit := do
  let t ← loadU64 s TkOff.slot
  let seen ← loadU64 d 40
  SolanaM.require ((← loadU64 d 32) == t) OErr.expired
  SolanaM.require (seen == t + TAKE_PRICE) OErr.expired
  SolanaM.require (seen <= now) OErr.expired

/-- 1 if there is still something that the order can do: one that only closes needs a position on the other side that is worth a contract. -/
@[noinline] def stillDoes (mData s tData mid : UInt64) : SolanaM UInt64 := do
  let flags ← loadU64 s TkOff.flags
  if flags &&& 2 == 0 then return 1
  let raw ← legRawMag tData mid
  if raw == 0 then return 0
  let long ← longWord tData mid
  if long == flags &&& 1 then return 0
  if (← sideWorth mData (long == 1) raw) == 0 then return 0
  return 1

/-- After the fill: the positions and the record, and no gate. They were asked at the take. -/
@[noinline] def takenPost (cData mData lpData tData sim : Ptr) : SolanaM Unit := do
  pfgLp mData lpData sim
  pfgRec cData tData sim
  bookHolds cData mData lpData
  let now ← loadU64 sim Sim.now
  let c ← freshEquity mData lpData (← loadU64 sim Sim.mid)
  ratchetTouch cData (← liveTarget cData mData c now) now

/-- Op 28 `FillTaken`: accounts of op 14, data 48 bytes: `[28, key index x3, the servers' time @4 (s, u32), price x3 @8, slot of the take @32, slot of the price @40 (`TAKE_PRICE` later)]`. Anybody may send
    it, with the signatures of the price servers. A price that the order does not take ends it. -/
def handleFillTaken (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 16) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let pfl      ← AccountView.nextCursor rcPda
  let seat     ← AccountView.nextCursor pfl
  let rec      ← AccountView.nextCursor seat
  let relay    ← AccountView.nextCursor rec
  let root     ← AccountView.nextCursor relay
  let set      ← AccountView.nextCursor root
  let ixs      ← AccountView.nextCursor set
  let source   ← AccountView.nextCursor ixs
  let a        ← AccountView.nextCursor source
  let b        ← AccountView.nextCursor a
  checkFillAccounts rcfg percProg dex mkt lp rcPda pfl seat rec progId
  nonDup ixs; nonDup source
  let s := AccountView.dataPtr seat
  let (now, ts) ← FeedRelay.getClock
  signedNow ix.ptr ts
  if (← takenOpen s now) == 0 then return () -- somebody was faster
  checkMade s ix.ptr now
  checkRelay mkt relay
  checkSetOf relay root set
  let q ← stackAlloc 24
  readQuotes (AccountView.dataPtr set) ix.ptr a b n now q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let mid ← loadU64 cData CfgOff.marketId
  let px ← takenPx s q
  if px == 0 then takenOver cData s 3 (← loadU64 q 0) 0
  else if (← stillDoes mData s tData mid) == 0 then takenOver cData s 3 (← loadU64 q 0) 0
  else
    let flags := (← loadU64 s TkOff.flags) &&& 3
    let buys := (flags &&& 1) != 0
    let sim ← stackAlloc 256
    clearDeadPool percProg mkt lp mid
    let rData := AccountView.dataPtr rec
    let exitQ ← fillPre cData mData lpData tData rData sim (← loadU64 s TkOff.qty) flags now
    let qty ← loadU64 sim Sim.qty
    let seq ← loadU64 s TkOff.seq
    takenOver cData s 2 px qty
    cpiSeatTrade percProg dex mkt pfl seat lp rcPda buys ((flags >>> 1) &&& 1).toUInt8 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
    takenPost cData mData lpData tData sim
    storeU8  rData RecOff.isLong (← loadU8 sim Sim.recL)
    storeU64 rData RecOff.mag (← loadU64 sim Sim.recM)
    endIfFlat s tData mid
    log64 EVT_ORDER seq px qty exitQ

/-- Op 29 `EndTaken` `[rcfg(W), seat(W)]` (anybody): the time of an order that nobody filled is over. Its room is free again. -/
def handleEndTaken (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 2) Err.invalidInstructionData
  let seat ← AccountView.nextCursor rcfg
  nonDup rcfg; nonDup seat
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  SolanaM.require ((← loadU64 s TkOff.slot) != 0) OErr.busy
  SolanaM.require ((← takenOpen s (← OldKernels.getClockSlot)) == 0) OErr.notYet
  takenOver (AccountView.dataPtr rcfg) s 4 0 0

/-- `s`: a seat's data, `len` its size. No order waits for its price in it (1042). Money leaves a seat only then, and no wish to close stands beside an order: its price would be a second one to choose from. -/
@[noinline] def seatFree (s len now : UInt64) : SolanaM Unit := do
  SolanaM.require (len == SeatOff.size) OErr.badSeat
  SolanaM.require ((← takenOpen s now) == 0) OErr.busy

/-- A seat closes only when nothing is written in it any more (`EndTaken` first, for the room that is kept). -/
@[noinline] def seatBlank (s len : UInt64) : SolanaM Unit := do
  SolanaM.require (len == SeatOff.size) OErr.badSeat
  SolanaM.require ((← loadU64 s TkOff.slot) == 0) OErr.busy

def dispatch (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 27 then handleTake input
  else if op == 28 then handleFillTaken input
  else if op == 29 then handleEndTaken input
  else if op == 14 then SolanaM.fail OErr.notOrders
  else if op == 13 then
    SolanaM.require (n >= 11) Err.invalidInstructionData
    let seat ← AccountView.nextCursor a0
    nonDup seat
    seatFree (AccountView.dataPtr seat) (← AccountView.dataLen seat) (← OldKernels.getClockSlot)
    handleSeatWithdraw input
  else if op == 15 then
    SolanaM.require (n >= 3) Err.invalidInstructionData
    nonDup a0
    seatFree (AccountView.dataPtr a0) (← AccountView.dataLen a0) (← OldKernels.getClockSlot)
    handleAskClose input
  else if op == 19 then
    SolanaM.require (n >= 5) Err.invalidInstructionData
    nonDup a0
    seatBlank (AccountView.dataPtr a0) (← AccountView.dataLen a0)
    handleCloseSeat input
  else PoolOrders.dispatch input

/-- The entry point of the RiskController program with taken orders. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PoolTaken
