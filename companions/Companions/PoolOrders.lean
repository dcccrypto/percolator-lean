/-
  Companions.PoolOrders
    Orders against a pool, filled at a price that did not exist when they were sent. Part of the RiskController program: this file adds ops 10 to 22 to
    its dispatcher and holds the program's entry point. Why and how: docs/pool-orders.md.

    A trader has a SEAT in a pool: PDA ["seat", rcfg, wallet], the Core owner of one portfolio that is used in this pool's market only. Only the ops below
    sign for a seat, so all a trader can do with that portfolio is here (paying in is open to everybody, as in Core).

    Fast lane, op 14 `FastFill`: ONE transaction holds the trader's signed order (an Ed25519 instruction at index 0) and the signatures of `k` keys of the
    pinned pusher set, each with the price that it measured AFTER it had seen the order. They sign the transaction, so they sign for this order and no other.
    The fill is at the worst, for the trader, of those prices and the mark; an opening pays the pool's spread and crowd fee on top. The order number is used
    up. Nothing of an order is on chain before it is filled, so there is nothing to lock and nothing to pay for if it is not.

    Fallback, ops 15 to 17, only to get out: `AskClose` writes the wish down, `SettleClose` (anybody) fills it at the first public price `ASK_DELAY` s later,
    at the worse of that and the mark; or `DropClose` after `ASK_LIFE` s, free of charge. In between the seat can do nothing else.

    Ops (first byte): 10 PrepareSeat, 11 OpenSeat, 12 SetKey, 13 SeatWithdraw, 14 FastFill, 15 AskClose, 16 SettleClose, 17 DropClose, 19 CloseSeat,
    20 Cancel (resting orders), 21 CloseWinner (a pool that loses too much), 22 CloseUnder (seats whose margin is too small).
    Accounts and data at each handler.
-/
import Companions.RiskController

namespace Companions.PoolOrders

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator
open Companions.PdaAccounts
open Companions.RiskController hiding requireNonDup dispatch entrypoint
local notation "nonDup" => Companions.RiskController.requireNonDup

def TAG_SEAT   : UInt32 := 0x74616573 -- "seat"
def MAGIC_SEAT : UInt32 := 0x54534C50 -- "PLST"
def EVT_ORDER  : UInt64 := 170 -- [170, order number, price, quantity, 1 = covered exit]
def EVT_UNDER  : UInt64 := 172 -- [172, 1 closed against the pool | 2 it owed more than it had: Core Op 12 | 3 against another seat (op 23), price, quantity, the first 8 bytes of its portfolio's address]
def EVT_ASK    : UInt64 := 171 -- [171, 1 asked | 2 settled | 3 ended without a fill | 4 the owner's wish is dropped, by op 17 or by a new key | 5 the pool closes the seat (op 21), price, quantity, chain time of the wish]

namespace OErr
  def badSeat    : UInt64 := 1041 -- not this pool's seat, or not this portfolio's
  def busy       : UInt64 := 1042 -- a wish to close is open, or there is none
  def badOrder   : UInt64 := 1043 -- no signed order at index 0, or not in this form
  def notTrader  : UInt64 := 1044 -- neither the owner nor the trading key
  def usedUp     : UInt64 := 1045 -- not the next order number, or a resting order's number that is used, cancelled or not of the 64 of now
  def expired    : UInt64 := 1046 -- the order's last slot has passed, or the prices are older than the order, than `FRESH_SLOTS` or than `FRESH_TIME`
  def badQuote   : UInt64 := 1047 -- a price key that is not live in the pinned set, or used twice, or did not sign; not the set's quorum
  def apart      : UInt64 := 1048 -- the prices disagree by more than the set's band
  def worstPrice : UInt64 := 1049
  def far        : UInt64 := 1050 -- an opening while the mark is further than `ORDER_GAP` from one of the prices
  def full       : UInt64 := 1051 -- an opening that leaves more open interest than the signed limit
  def notYet     : UInt64 := 1052 -- SettleClose: not the first price after the delay, or too late; DropClose: too early
  def notOrders  : UInt64 := 1053 -- a pool that is older than this program: it trades by op 1
  def notHit     : UInt64 := 1054 -- an order with a trigger: not all signed prices have reached it
  def calm       : UInt64 := 1055 -- CloseWinner: the pool has not lost that much, or this position does not win from it
end OErr

/-! ### Seat, 320 bytes -/
namespace SeatOff
  def size    : UInt64 := 320
  def magic   : UInt64 := 0   -- u32
  def bump    : UInt64 := 4   -- u8
  def version : UInt64 := 5   -- u8 = 1
  def state   : UInt64 := 6   -- u8: 0 free, 1 the owner wants to close (`ASKED`), 2 the pool closes this seat (`FORCED`)
  def askLate : UInt64 := 7   -- u8, while the pool closes the seat: how many slots after `askSlot` the owner's own wish came, or, above `PUSH_LIFE`, how
                              -- many before it (`ownSlot`); of a wish that stands alone: 1 = it closes only as near to the mark as a close by the pool
                              -- (`nearOnly`); else 0. On a public feed the same in seconds, and `askTime` instead of `askSlot`: `markTime`
  def seq     : UInt64 := 8   -- the number of the next order
  def owner   : UInt64 := 16  -- the wallet
  def rcfg    : UInt64 := 48
  def pfl     : UInt64 := 80
  def askQty  : UInt64 := 112
  def askWorst : UInt64 := 120
  def askSlot : UInt64 := 128
  def askTime : UInt64 := 136
  def keys    : UInt64 := 144 -- 4 trading keys, one for each device: they sign orders and wishes and cannot withdraw
  def keySize : UInt64 := 40  -- the key (zero = none), then its last slot
  def restBase : UInt64 := 304 -- resting orders have the numbers restBase to restBase + 63
  def restUsed : UInt64 := 312 -- bit i: number restBase + i is filled or cancelled
end SeatOff
def KEYS : UInt64 := 4

/-! ### The signed order, 96 bytes, and where the standard Ed25519 instruction with one signature keeps it -/
namespace OrdOff
  def size  : UInt64 := 96
  def tag   : UInt64 := 0   -- "PLORDER1"
  def seat  : UInt64 := 8
  def seq   : UInt64 := 40  -- the seat's next number, or a free number of a resting order
  def qty   : UInt64 := 48
  def worst : UInt64 := 56  -- the worst price; 0 is refused
  def flags : UInt64 := 64  -- bit 0 buys, bit 1 reduce-only, bit 2 resting (its own number, so other trades do not end it), bit 3 the trigger is a floor
  def made  : UInt64 := 72  -- the slot that the app saw when it signed
  def last  : UInt64 := 80  -- the last slot in which it may be filled
  def trigger : UInt64 := 88 -- 0 = none; else only when every signed price is at or below it (bit 3: at or above it)
end OrdOff
def ORDER_TAG : UInt64 := 0x31524544524F4C50 -- "PLORDER1"
/-- One signature; signature at 48, key at 16, message at 112 with 96 bytes, all in the instruction itself. -/
def ED_HEAD0 : UInt64 := 0x0010FFFF00300001
def ED_HEAD1 : UInt64 := 0xFFFF00600070FFFF
def ED_SIZE  : UInt64 := 208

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

/-! What `SeatOff.state` says: 0 nothing, 1 the owner wants to close, 2 the pool closes this seat (`CloseWinner`). -/
def ASKED  : UInt8 := 1
def FORCED : UInt8 := 2
/-- "All of it" as the quantity of a wish. -/
def ALL : UInt64 := 0xFFFFFFFFFFFFFFFF

theorem seat_layout : SeatOff.owner + 32 = SeatOff.rcfg ∧ SeatOff.rcfg + 32 = SeatOff.pfl ∧ SeatOff.pfl + 32 = SeatOff.askQty ∧
    SeatOff.askTime + 8 = SeatOff.keys ∧ SeatOff.keys + KEYS * SeatOff.keySize = SeatOff.restBase ∧ SeatOff.restBase + 8 = SeatOff.restUsed ∧ SeatOff.restUsed + 8 = SeatOff.size ∧ SeatOff.size % 8 = 0 ∧
    OrdOff.seat + 32 = OrdOff.seq ∧ OrdOff.last + 8 = OrdOff.trigger ∧ OrdOff.trigger + 8 = OrdOff.size ∧ 112 + OrdOff.size = ED_SIZE := by decide

/-! ### The price of a fill, as pure functions (theorems: PoolOrdersVerify.lean) -/

def lower (a b : UInt64) : UInt64 := if a < b then a else b

/-- `lower a b`, as its own function: the compiler's checker does not take one `if` value inside another. -/
@[noinline] def lowerOf (a b : UInt64) : SolanaM UInt64 := do
  if a < b then return a
  return b

def higher (a b : UInt64) : UInt64 := if a < b then b else a

/-- The worst for the trader of the mark and the prices, whose lowest and highest are `lo` and `hi`. -/
def baseU (mark lo hi : UInt64) (buys : Bool) : UInt64 := if buys then higher mark hi else lower mark lo

/-- The trader's own limit holds. -/
def worstOk (px worst : UInt64) (buys : Bool) : Bool := if buys then px <= worst else worst <= px

/-- The lowest and the highest price agree within `band` bps of the lowest. -/
def agreeU (lo hi band : UInt64) : Bool := (hi - lo) * BPS_DEN <= lo * band

/-! ### Seats -/

@[noinline] def checkOrders (cData : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_ORDERS) OErr.notOrders

/-- A seat of this pool. -/
@[noinline] def checkSeat (seat rcfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr seat) progId OErr.badSeat
  SolanaM.require ((← AccountView.dataLen seat) == SeatOff.size) OErr.badSeat
  let s := AccountView.dataPtr seat
  SolanaM.require ((← loadU32 s SeatOff.magic) == MAGIC_SEAT) OErr.badSeat
  requireKeyEq (s + SeatOff.rcfg) (AccountView.keyPtr rcfg) OErr.badSeat
  SolanaM.require (← AccountView.isWritable seat) Err.invalidAccountData

@[noinline] def requireState (s : Ptr) (want : UInt8) : SolanaM Unit := do
  SolanaM.require ((← loadU8 s SeatOff.state) == want) OErr.busy

@[noinline] def byOwner (s : Ptr) (who : AccountView) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  requireKeyEq (s + SeatOff.owner) (AccountView.keyPtr who) OErr.notTrader

/-- 1 if `k` is trading key `i` of the seat and still lasts. -/
@[noinline] def isKey (s k : Ptr) (i now : UInt64) : SolanaM UInt64 := do
  let e := s + SeatOff.keys + i * SeatOff.keySize
  if !(← pubkeyEq e k) then return 0
  if (← loadU64 e 32) < now then return 0
  return 1

/-- `k` is the owner, or one of the trading keys while it lasts. (A key of zeros signs nothing.) -/
@[noinline] def mayTrade (s k : Ptr) (now : UInt64) : SolanaM Unit := do
  if (← pubkeyEq (s + SeatOff.owner) k) then return ()
  SolanaM.require (!(← OldKernels.pubkeyIsZero k)) OErr.notTrader
  if (← isKey s k 0 now) == 1 then return ()
  if (← isKey s k 1 now) == 1 then return ()
  if (← isKey s k 2 now) == 1 then return ()
  SolanaM.require ((← isKey s k 3 now) == 1) OErr.notTrader

@[noinline] def nextSeq (s : Ptr) : SolanaM Unit := do
  storeU64 s SeatOff.seq (← checkedAdd64 (← loadU64 s SeatOff.seq) 1)

/-- 1 for a pool with a loss book on a public feed. The prices there have a time in seconds and no slot. -/
@[noinline] def onPublic (cData : Ptr) : SolanaM UInt64 := do
  if (← loadU8 cData CfgOff.venueMode) == MODE_BOOK then return 1
  return 0

/-- 1 while the pool closes the seat and that can still be filled. -/
@[noinline] def stillForced (s : Ptr) (now : UInt64) : SolanaM UInt64 := do
  if (← loadU8 s SeatOff.state) != FORCED then return 0
  if (← loadU64 s SeatOff.askSlot) + PUSH_LIFE < now then return 0
  return 1

/-- The slot of a wish beside a close by the pool of slot `at_`, from byte 7. -/
@[inline] def ownOf (at_ late : UInt64) : UInt64 :=
  if late <= PUSH_LIFE then at_ + late
  else if late <= PUSH_LIFE + EARLY_EXACT then at_ - (late - PUSH_LIFE)
  else at_ - ((late - PUSH_LIFE) * 2 - EARLY_EXACT)

/-- Byte 7 for a wish of slot `own` when the pool closes the seat too, since slot `at_`. The wish never gets younger by it: else new closes by the pool would
    keep it for ever. -/
@[inline] def lateOf (at_ own : UInt64) : UInt64 :=
  if at_ <= own then 0
  else if at_ - own <= EARLY_EXACT then PUSH_LIFE + (at_ - own)
  else if at_ - own < PUSH_LIFE then PUSH_LIFE + (at_ - own + EARLY_EXACT + 1) / 2
  else 255

/-- The time of the pool's mark on a public feed, while the pool closes the seat: `askTime` is the time of the owner's wish, if there is one, and byte 7 says how
    many seconds after the mark that is, or, above `PUSH_LIFE`, before it. A wish lives `ASK_LIFE` s, so there it is always exact. -/
@[noinline] def markTime (s : Ptr) : SolanaM UInt64 := do
  let own ← loadU64 s SeatOff.askTime
  let late := (← loadU8 s SeatOff.askLate).toUInt64
  return (if late <= PUSH_LIFE then own - late else own + (late - PUSH_LIFE))

/-- The owner's wish to close is taken back. What the pool closes stays, on a public feed (`pub`: `onPublic`) with the time of its own mark. -/
@[noinline] def noWish (s : Ptr) (pub : UInt64) : SolanaM Unit := do
  let st ← loadU8 s SeatOff.state
  if st == 0 then return ()
  if (← loadU64 s SeatOff.askQty) == 0 then return ()
  log64 EVT_ASK 4 0 0 (← loadU64 s SeatOff.askTime)
  if st == ASKED then storeU8 s SeatOff.state 0
  else if pub == 1 then storeU64 s SeatOff.askTime (← markTime s)
  storeU64 s SeatOff.askQty 0
  storeU64 s SeatOff.askWorst 0
  storeU8 s SeatOff.askLate 0

/-- The slot of the owner's own wish. -/
@[noinline] def ownSlot (s : Ptr) : SolanaM UInt64 := do
  let at_ ← loadU64 s SeatOff.askSlot
  if (← loadU8 s SeatOff.state) != FORCED then return at_
  return ownOf at_ (← loadU8 s SeatOff.askLate).toUInt64

/-- The pool closes the seat too, since slot `at_`. The owner's older wish keeps its own slot. -/
@[noinline] def forceBeside (s : Ptr) (at_ : UInt64) : SolanaM Unit := do
  let own ← loadU64 s SeatOff.askSlot
  storeU8 s SeatOff.askLate (lateOf at_ own).toUInt8
  storeU64 s SeatOff.askSlot at_
  storeU8 s SeatOff.state FORCED

/-- `forceBeside` on a public feed: the pool closes the seat too, since slot `at_`, and its mark is of time `mark`. The owner's older wish keeps its own time. -/
@[noinline] def besidePyth (s : Ptr) (at_ mark : UInt64) : SolanaM Unit := do
  let own ← loadU64 s SeatOff.askTime
  storeU8 s SeatOff.askLate (lateOf mark own).toUInt8
  storeU64 s SeatOff.askSlot at_
  storeU8 s SeatOff.state FORCED

/-- 1 while a price can still fill the owner's own wish. On a public feed (`pub`) that is a matter of seconds, as in `firstPyth`. -/
@[noinline] def ownLives (s : Ptr) (now ts pub : UInt64) : SolanaM UInt64 := do
  if pub == 1 then
    if (← loadU64 s SeatOff.askTime) + ASK_LIFE < ts then return 0
    return 1
  if (← ownSlot s) + PUSH_LIFE < now then return 0
  return 1

/-- 1 while no price can exist yet that fills the owner's own wish. -/
@[noinline] def noPriceYet (s : Ptr) (now ts pub : UInt64) : SolanaM UInt64 := do
  if pub == 1 then
    if ts < (← loadU64 s SeatOff.askTime) + ASK_DELAY then return 1
    return 0
  if now < (← ownSlot s) + PUSH_DELAY then return 1
  return 0

/-- From now on the owner's wish stands alone, and closes only as near to the mark as a close by the pool (`nearOnly`), as it did beside one. -/
@[noinline] def ownAlone (s : Ptr) : SolanaM Unit := do
  storeU64 s SeatOff.askSlot (← ownSlot s)
  storeU8 s SeatOff.askLate 1
  storeU8 s SeatOff.state ASKED

/-- The time for the pool's close is over and the owner's wish, which came later, still has some. Every op that looks at the state begins with this. -/
@[noinline] def forceOver (s : Ptr) (now ts pub : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) != FORCED then return ()
  if (← stillForced s now) == 1 then return ()
  if (← loadU64 s SeatOff.askQty) == 0 then return ()
  if (← ownLives s now ts pub) == 0 then return ()
  ownAlone s

/-- The wallet changes a trading key, and a wish may be the work of the old one. It ends as long as no price for it can exist, or when its time is over, as
    with `handleDropClose`. In between that would be a way to look at the price first, so there it stays, but closes only near the mark (`nearOnly`). -/
@[noinline] def keysChanged (s : Ptr) (now ts pub : UInt64) : SolanaM Unit := do
  forceOver s now ts pub
  if (← noPriceYet s now ts pub) == 1 then noWish s pub
  else if (← loadU64 s SeatOff.askTime) + ASK_LIFE < ts then noWish s pub
  else if (← loadU8 s SeatOff.state) == ASKED then storeU8 s SeatOff.askLate 1

/-- A resting order's number is one of the 64 of now and free. -/
@[noinline] def restFree (s : Ptr) (n : UInt64) : SolanaM Unit := do
  let base ← loadU64 s SeatOff.restBase
  SolanaM.require (base <= n) OErr.usedUp
  SolanaM.require (n - base < 64) OErr.usedUp
  SolanaM.require (((← loadU64 s SeatOff.restUsed) >>> (n - base)) &&& 1 == 0) OErr.usedUp

@[noinline] def restUse (s : Ptr) (n : UInt64) : SolanaM Unit := do
  storeU64 s SeatOff.restUsed ((← loadU64 s SeatOff.restUsed) ||| ((1 : UInt64) <<< (n - (← loadU64 s SeatOff.restBase))))

/-- The order's number may be used now. `o`: the 96 bytes. -/
@[noinline] def numberFree (s o : Ptr) : SolanaM Unit := do
  if (← loadU64 o OrdOff.flags) &&& 4 == 0 then SolanaM.require ((← loadU64 o OrdOff.seq) == (← loadU64 s SeatOff.seq)) OErr.usedUp
  else restFree s (← loadU64 o OrdOff.seq)

@[noinline] def numberUse (s o : Ptr) : SolanaM Unit := do
  if (← loadU64 o OrdOff.flags) &&& 4 == 0 then nextSeq s
  else restUse s (← loadU64 o OrdOff.seq)

@[noinline] def restCancel (s : Ptr) (which : UInt64) : SolanaM Unit := do
  if which == 0xFFFFFFFFFFFFFFFF then
    storeU64 s SeatOff.restBase (← checkedAdd64 (← loadU64 s SeatOff.restBase) 64)
    storeU64 s SeatOff.restUsed 0
  else storeU64 s SeatOff.restUsed ((← loadU64 s SeatOff.restUsed) ||| which)

/-- Every signed price has reached the order's trigger. `q`: the lowest price, then the highest. -/
@[noinline] def triggerHit (o q : Ptr) : SolanaM Unit := do
  let t ← loadU64 o OrdOff.trigger
  let up := (← loadU64 o OrdOff.flags) &&& 8
  if t == 0 then SolanaM.require (up == 0) OErr.badOrder
  else if up == 0 then SolanaM.require ((← loadU64 q 8) <= t) OErr.notHit
  else SolanaM.require (t <= (← loadU64 q 0)) OErr.notHit

/-- The signer entry of a seat, for a CPI. In line: the compiler wants to see that the seeds stay inside the caller's buffer. -/
@[inline] def seatSigner (sbuf s : Ptr) : SolanaM Ptr := do
  writePdaSigner4 sbuf TAG_SEAT (s + SeatOff.rcfg) (s + SeatOff.owner) (← loadU8 s SeatOff.bump)

/-- Op 10 `PrepareSeat` `[seat(W), rcfg, wallet, systemProgram]` (anybody): one step towards the empty account at the seat's address, as `PrepareCfg`. -/
def handlePrepareSeat (input : Ptr) : SolanaM Unit := do
  let (n, seat, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 4) Err.invalidInstructionData
  let rcfg    ← AccountView.nextCursor seat
  let owner   ← AccountView.nextCursor rcfg
  let sysProg ← AccountView.nextCursor owner
  nonDup seat; nonDup rcfg; nonDup owner; nonDup sysProg
  stepToEmpty sysProg seat TAG_SEAT (AccountView.keyPtr rcfg) (AccountView.keyPtr owner) progId SeatOff.size OErr.badSeat

@[noinline] def cpiSeatPortfolio (percProg dex pfl seat : AccountView) (rcfgKey ownerKey progId : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 488
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 IxOp.initPortfolio
  let shut ← dexClosed dex
  writeMeta metas        dex  0 (if shut then 1 else 0)
  writeMeta (metas + 16) pfl  1 1
  writeMeta (metas + 32) seat 0 1
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) seat
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePdaSigner4 (buf + 264) TAG_SEAT rcfgKey ownerKey bump
  if shut then
    let _ ← dexSigner (buf + 360) percProg dex (← dexBump percProg dex progId)
    let two := buf + 456
    storeU64 two 0  (buf + 272)
    storeU64 two 8  4
    storeU64 two 16 (buf + 368)
    storeU64 two 24 4
    let rc ← sysInvokeSignedC buf infos 3 two 2
    SolanaM.require (rc == 0) rc
  else
    let rc ← sysInvokeSignedC buf infos 3 signersArr 1
    SolanaM.require (rc == 0) rc

/-- Op 11 `OpenSeat` `[seat(W), rcfg, wallet(S), percProg, dex, pfl(W,S new Core portfolio)]`, data `[11, 0 x7, keyEnd @8, key @16]`. -/
def handleOpenSeat (input : Ptr) : SolanaM Unit := do
  let (n, seat, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let rcfg     ← AccountView.nextCursor seat
  let owner    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor owner
  let dex      ← AccountView.nextCursor percProg
  let pfl      ← AccountView.nextCursor dex
  nonDup seat; nonDup rcfg; nonDup owner; nonDup percProg; nonDup dex; nonDup pfl
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  checkOrders cData
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable seat) Err.invalidAccountData
  requireKeyEq (AccountView.ownerPtr seat) progId OErr.badSeat
  SolanaM.require ((← AccountView.dataLen seat) == SeatOff.size) OErr.badSeat
  requireFunded seat
  let s := AccountView.dataPtr seat
  SolanaM.require ((← loadU32 s SeatOff.magic) == 0) Err.accountAlreadyInitialized
  let bump ← canonBump TAG_SEAT (AccountView.keyPtr rcfg) (AccountView.keyPtr owner) progId (AccountView.keyPtr seat) OErr.badSeat
  requireFunded pfl
  cpiSeatPortfolio percProg dex pfl seat (AccountView.keyPtr rcfg) (AccountView.keyPtr owner) progId bump.toUInt8
  storeU32 s SeatOff.magic MAGIC_SEAT
  storeU8  s SeatOff.bump bump.toUInt8
  storeU8  s SeatOff.version 1
  pubkeyCopy (s + SeatOff.owner) (AccountView.keyPtr owner)
  pubkeyCopy (s + SeatOff.rcfg) (AccountView.keyPtr rcfg)
  pubkeyCopy (s + SeatOff.pfl) (AccountView.keyPtr pfl)
  pubkeyCopy (s + SeatOff.keys) (ix.ptr + 16)
  storeU64 s (SeatOff.keys + 32) (← loadU64 ix.ptr 8)
  -- a seat that is closed and opened again never sees an order number twice (below 65,536 orders a slot)
  let first := (← OldKernels.getClockSlot) * 65536
  storeU64 s SeatOff.seq first
  storeU64 s SeatOff.restBase (first ||| 0x8000000000000000) -- never a number of the other kind

/-- Op 12 `SetKey` `[seat(W), rcfg, wallet(S)]`, data `[12, place 0 to 3, 0 x6, keyEnd @8, key @16]`: another trading key at this place, or none
    (zero). Orders on their way end, resting ones too: else a key that comes back would bring the orders back that it signed before. -/
def handleSetKey (input : Ptr) : SolanaM Unit := do
  let (n, seat, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  SolanaM.require (ix.len == 48) Err.invalidInstructionData
  let rcfg  ← AccountView.nextCursor seat
  let owner ← AccountView.nextCursor rcfg
  nonDup seat; nonDup rcfg; nonDup owner
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  byOwner s owner
  let i := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (i < KEYS) RErr.badParams
  let e := s + SeatOff.keys + i * SeatOff.keySize
  pubkeyCopy e (ix.ptr + 16)
  storeU64 e 32 (← loadU64 ix.ptr 8)
  nextSeq s
  restCancel s 0xFFFFFFFFFFFFFFFF
  let (now, ts) ← FeedRelay.getClock
  keysChanged s now ts (← onPublic (AccountView.dataPtr rcfg))

/-- Core Op 7 from a seat's portfolio; `nMkt` as in `RiskController.cpiWithdraw`. -/
@[noinline] def cpiSeatWithdraw (percProg dex pfl seat destTok mint vaultPda tokProg mkt : AccountView) (nMkt amount : UInt64) : SolanaM Unit := do
  SolanaM.require (nMkt <= 1) RErr.badParams
  let buf ← stackAlloc 832
  let metas := buf + 40
  let infos := buf + 168
  let data  := buf + 616
  storeU8  data 0 IxOp.withdrawCollateral
  storeU64 data 1 amount
  writeMeta metas         dex      0 0
  writeMeta (metas + 16)  pfl      1 0
  writeMeta (metas + 32)  seat     0 1
  writeMeta (metas + 48)  destTok  1 0
  writeMeta (metas + 64)  mint     0 0
  writeMeta (metas + 80)  vaultPda 1 0
  writeMeta (metas + 96)  tokProg  0 0
  writeMeta (metas + 112) mkt      0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) seat
  writeAccountInfo (infos + 168) destTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) vaultPda
  writeAccountInfo (infos + 336) tokProg
  writeAccountInfo (infos + 392) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas (7 + nMkt) data 9
  let signersArr ← seatSigner (buf + 632) (AccountView.dataPtr seat)
  let rc ← sysInvokeSignedC buf infos (7 + nMkt) signersArr 1
  SolanaM.require (rc == 0) rc

/-- What stays in a seat with a position carries it at the leverage in force of the pool, as after an opening (without the extra for a crowded side): Core alone
    would let it go to its own limit. The ceiling is the stored one; every fill brings it up to date. -/
@[noinline] def staysCovered (cData mData tData mid : UInt64) : SolanaM Unit := do
  let now ← OldKernels.getClockSlot
  let l ← lInForce cData (← loadU64 cData CfgOff.ceilX100) now
  let need ← sideMarginAdl mData (← legLong tData mid) (← legPosMag tData mData mid) (← loadU64 mData MktOff.markPrice) (baseImr (← loadU64 mData MktOff.imBps) l)
  SolanaM.require (need <= (← lpEquity tData)) RErr.leverage

/-- `forceOver` with the kind of the pool's feed. By itself, as the compiler's certifier wants it. -/
@[noinline] def overAt (cData s : Ptr) (now ts : UInt64) : SolanaM Unit := do
  forceOver s now ts (← onPublic cData)

/-- The same as of now. -/
@[noinline] def overNow (cData s : Ptr) : SolanaM Unit := do
  let (now, ts) ← FeedRelay.getClock
  overAt cData s now ts

/-- Op 13 `SeatWithdraw` `[rcfg, seat(W), wallet(S), percProg, dex, pfl(W), destTok(W), mint, vaultPda(W), tokProg, mkt]`, data `[13, 0 x7, amount @8]`.
    With a position the portfolio needs a Core Refresh before it in the same transaction, and what stays has to carry it (`staysCovered`, 1025). Not while a
    wish to close is open: without the money Core would refuse it, so the owner could take it back. While the pool closes the seat it works: what stays pays
    for any price of such a close (`forcedMost`). Without a position everything can go. -/
def handleSeatWithdraw (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11) Err.invalidInstructionData
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let seat     ← AccountView.nextCursor rcfg
  let owner    ← AccountView.nextCursor seat
  let percProg ← AccountView.nextCursor owner
  let dex      ← AccountView.nextCursor percProg
  let pfl      ← AccountView.nextCursor dex
  let destTok  ← AccountView.nextCursor pfl
  let mint     ← AccountView.nextCursor destTok
  let vaultPda ← AccountView.nextCursor mint
  let tokProg  ← AccountView.nextCursor vaultPda
  let mkt      ← AccountView.nextCursor tokProg
  nonDup rcfg; nonDup seat; nonDup owner; nonDup percProg; nonDup dex; nonDup pfl; nonDup destTok; nonDup mint; nonDup vaultPda; nonDup tokProg; nonDup mkt
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  byOwner s owner
  overNow cData s
  SolanaM.require ((← loadU8 s SeatOff.state) != ASKED) OErr.busy
  requireKeyEq (s + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat
  let mid ← loadU64 cData CfgOff.marketId
  let units ← legRawMag (AccountView.dataPtr pfl) mid
  if units == 0 then cpiSeatWithdraw percProg dex pfl seat destTok mint vaultPda tokProg mkt 0 (← loadU64 ix.ptr 8)
  else
    checkBoundMkt mkt cData
    cpiSeatWithdraw percProg dex pfl seat destTok mint vaultPda tokProg mkt 1 (← loadU64 ix.ptr 8)
    staysCovered cData (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) mid

/-! ### The fill, the same for both lanes -/

/-- Core Op 11 between a seat's portfolio and the LP; both owners are addresses of this program. -/
@[noinline] def cpiSeatTrade (percProg dex mkt pfl seat lp rcPda : AccountView) (buys : Bool) (only : UInt8) (qty px : UInt64) (cfgKeyPtr : Ptr)
    (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 704
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 472
  let two   := buf + 672
  storeU64 data 0 0
  storeU64 data 8 0
  storeU64 data 16 0
  storeU8 data 0 IxOp.trade
  writeOrder (data + 1) (if buys then only else 0) (if buys then 0 else only) qty px
  let pB := if buys then pfl else lp
  let oB := if buys then seat else rcPda
  let pS := if buys then lp else pfl
  let oS := if buys then rcPda else seat
  writeMeta metas        dex 0 0
  writeMeta (metas + 16) pB  1 0
  writeMeta (metas + 32) pS  1 0
  writeMeta (metas + 48) oB  0 1
  writeMeta (metas + 64) oS  0 1
  writeMeta (metas + 80) mkt 1 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) lp
  writeAccountInfo (infos + 168) seat
  writeAccountInfo (infos + 224) rcPda
  writeAccountInfo (infos + 280) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas 6 data 19
  -- two signers; the seeds of each stand 8 bytes into its part of the buffer
  let _ ← writeRcSeeds (buf + 496) cfgKeyPtr bump
  let _ ← seatSigner (buf + 576) (AccountView.dataPtr seat)
  storeU64 two 0  (buf + 504)
  storeU64 two 8  3
  storeU64 two 16 (buf + 584)
  storeU64 two 24 4
  let rc ← sysInvokeSignedC buf infos 6 two 2
  SolanaM.require (rc == 0) rc

/-- A Core trade of two seats, both only to close: that of `t` sells to that of `t + 24`. `c`, `t`: the tables of `CloseUnder`. -/
@[noinline] def cpiPairTrade (c t : Ptr) (qty px : UInt64) : SolanaM Unit := do
  let percProg : AccountView := ← loadU64 c 0
  let dex : AccountView := ← loadU64 c 8
  let mkt : AccountView := ← loadU64 c 16
  let pS : AccountView := ← loadU64 t 0
  let oS : AccountView := ← loadU64 t 8
  let pB : AccountView := ← loadU64 t 24
  let oB : AccountView := ← loadU64 t 32
  let buf ← stackAlloc 720
  let metas := buf + 40
  let infos := buf + 136
  let data  := buf + 472
  let two   := buf + 688
  storeU64 data 0 0
  storeU64 data 8 0
  storeU64 data 16 0
  storeU8 data 0 IxOp.trade
  writeOrder (data + 1) 1 1 qty px
  writeMeta metas        dex 0 0
  writeMeta (metas + 16) pB  1 0
  writeMeta (metas + 32) pS  1 0
  writeMeta (metas + 48) oB  0 1
  writeMeta (metas + 64) oS  0 1
  writeMeta (metas + 80) mkt 1 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pB
  writeAccountInfo (infos + 112) pS
  writeAccountInfo (infos + 168) oB
  writeAccountInfo (infos + 224) oS
  writeAccountInfo (infos + 280) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas 6 data 19
  let _ ← seatSigner (buf + 496) (AccountView.dataPtr oB)
  let _ ← seatSigner (buf + 592) (AccountView.dataPtr oS)
  storeU64 two 0  (buf + 504)
  storeU64 two 8  4
  storeU64 two 16 (buf + 600)
  storeU64 two 24 4
  let rc ← sysInvokeSignedC buf infos 6 two 2
  SolanaM.require (rc == 0) rc

/-- The pool's side of a fill, checked. -/
@[noinline] def checkPoolAccounts (rcfg percProg dex mkt lp rcPda : AccountView) (progId : Ptr) : SolanaM Unit := do
  nonDup rcfg; nonDup percProg; nonDup dex; nonDup mkt; nonDup lp; nonDup rcPda
  checkCfg rcfg progId
  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData
  let cData := AccountView.dataPtr rcfg
  checkOrders cData
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch
  checkBoundMkt mkt cData
  checkLp lp cData
  verifyPda3 TAG_RC (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump) progId (AccountView.keyPtr rcPda) RErr.badPda

/-- The trader's side: the seat, its portfolio and the portfolio's record. -/
@[noinline] def checkSeatAccounts (rcfg pfl seat rec : AccountView) (progId : Ptr) : SolanaM Unit := do
  nonDup pfl; nonDup seat; nonDup rec
  SolanaM.require (← AccountView.isWritable rec) Err.invalidAccountData
  checkSeat seat rcfg progId
  requireKeyEq (AccountView.dataPtr seat + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat
  requireKeyEq (AccountView.ownerPtr pfl) (AccountView.dataPtr rcfg + CfgOff.percProg) RErr.progMismatch
  SolanaM.require ((← AccountView.dataLen pfl) == PflOff.size) Err.invalidAccountData
  checkRec rec (AccountView.keyPtr rcfg) (AccountView.keyPtr pfl) progId

/-- What a fill needs, checked: the pool's accounts, the seat's portfolio and its record. -/
@[noinline] def checkFillAccounts (rcfg percProg dex mkt lp rcPda pfl seat rec : AccountView) (progId : Ptr) : SolanaM Unit := do
  checkPoolAccounts rcfg percProg dex mkt lp rcPda progId
  checkSeatAccounts rcfg pfl seat rec progId

/-- The pool's loss up to now, before the fill changes its position. -/
@[noinline] def lookFirst (cData mData lpData sim : Ptr) (now : UInt64) : SolanaM Unit := do
  let eq ← freshEquity mData lpData (← loadU64 sim Sim.mid)
  bookLoss cData mData eq (← loadU64 sim Sim.lbM) ((← loadU8 sim Sim.lbL) == 1) now

/-- Before the fill: the positions, the record and the quantity. Returns 1 for a covered exit. -/
@[noinline] def fillPre (cData mData lpData tData rData sim : Ptr) (qty flags now : UInt64) : SolanaM UInt64 := do
  noteBadDebt cData mData now
  storeU64 sim Sim.mid (← loadU64 cData CfgOff.marketId)
  storeU64 sim Sim.now now
  tradePreLegs mData tData lpData sim
  lookFirst cData mData lpData sim now
  tradePreW cData mData sim
  storeU8  sim Sim.rL (← loadU8 rData RecOff.isLong)
  storeU64 sim Sim.rM (← loadU64 rData RecOff.mag)
  storeU64 sim Sim.qtyIn qty
  storeU64 sim Sim.flags ((flags &&& 3) ||| 4)
  tradeQty mData sim
  quoteExit sim

/-- After the fill: the pool's rules, the ceiling, the record. -/
@[noinline] def fillPost (cData mData lpData tData rData sim : Ptr) (now : UInt64) : SolanaM Unit := do
  postFillGate cData mData lpData tData sim
  let c ← freshEquity mData lpData (← loadU64 sim Sim.mid)
  ratchetTouch cData (← liveTarget cData mData c now) now
  storeU8  rData RecOff.isLong (← loadU8 sim Sim.recL)
  storeU64 rData RecOff.mag (← loadU64 sim Sim.recM)

/-- Core Op 13 `[mkt(W), pfl(W)]`: a position that is worth no contract goes. Anybody may do it. -/
@[noinline] def cpiClearDead (percProg mkt pfl : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 192
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU8 data 0 13
  writeMeta metas        mkt 1 0
  writeMeta (metas + 16) pfl 1 0
  writeAccountInfo infos        mkt
  writeAccountInfo (infos + 56) pfl
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 1
  let rc ← sysInvokeSignedC buf infos 2 buf 0
  SolanaM.require (rc == 0) rc

/-- When the last position against the pool went broke in Core, the pool keeps units that are worth no contract, and Core takes no new trade on that side
    until they are gone. So the next order clears them. -/
@[noinline] def clearDeadPool (percProg mkt lp : AccountView) (mid : UInt64) : SolanaM Unit := do
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  if (← legRawMag lpData mid) == 0 then return ()
  if (← legPosMag lpData mData mid) != 0 then return ()
  cpiClearDead percProg mkt lp

/-! ### Fast lane -/

/-- The signed order at index 0 of the transaction: returns the Ed25519 instruction's data (`+16` the key, `+112` the order). The runtime has checked the
    signature: it runs every Ed25519 instruction, and a wrong one fails the transaction. Only the one plain form is taken, so key, signature and message are
    where they are read here and nowhere else. -/
@[noinline] def signedOrder (ixs : AccountView) : SolanaM Ptr := do
  let k := AccountView.keyPtr ixs
  SolanaM.require ((← loadU64 k 0)  == 0x66d17b1817d5a706) OErr.badOrder
  SolanaM.require ((← loadU64 k 8)  == 0xc0c2fd5504d4da35) OErr.badOrder
  SolanaM.require ((← loadU64 k 16) == 0xa57556218fc624c1) OErr.badOrder
  SolanaM.require ((← loadU64 k 24) == 0x000000085fcbbadb) OErr.badOrder
  let d := AccountView.dataPtr ixs
  let at0 ← loadU16 d 2
  let len ← AccountView.dataLen ixs
  SolanaM.require (at0.toUInt64 + 36 + ED_SIZE <= len) OErr.badOrder
  let e := d + at0.toUInt64
  SolanaM.require ((← loadU16 e 0) == 0) OErr.badOrder
  SolanaM.require ((← loadU64 e 2)  == 0xbefb937cd6467d03) OErr.badOrder
  SolanaM.require ((← loadU64 e 10) == 0xff408d838f42f912) OErr.badOrder
  SolanaM.require ((← loadU64 e 18) == 0x648af42749747005) OErr.badOrder
  SolanaM.require ((← loadU64 e 26) == 0x000000804470cafc) OErr.badOrder
  SolanaM.require ((← loadU16 e 34) == 208) OErr.badOrder
  let b := e + 36
  SolanaM.require ((← loadU64 b 0) == ED_HEAD0) OErr.badOrder
  SolanaM.require ((← loadU64 b 8) == ED_HEAD1) OErr.badOrder
  SolanaM.require ((← loadU64 b 112) == ORDER_TAG) OErr.badOrder
  return b

/-- The order is this seat's next one, signed by somebody who may trade for it, not over, and the prices are younger than it. -/
@[noinline] def checkOrder (seat : AccountView) (b : Ptr) (seen now : UInt64) : SolanaM Unit := do
  let s := AccountView.dataPtr seat
  let o := b + 112
  requireKeyEq (o + OrdOff.seat) (AccountView.keyPtr seat) OErr.badSeat
  mayTrade s (b + 16) now
  numberFree s o
  SolanaM.require ((← loadU64 o OrdOff.flags) <= 15) OErr.badOrder
  SolanaM.require ((← loadU64 o OrdOff.worst) != 0) OErr.badOrder
  SolanaM.require (now <= (← loadU64 o OrdOff.last)) OErr.expired
  SolanaM.require ((← loadU64 o OrdOff.made) <= seen) OErr.expired
  SolanaM.require (seen <= now) OErr.expired
  SolanaM.require (now - seen <= FRESH_SLOTS) OErr.expired

/-- The fill was signed at most `FRESH_TIME` s ago. `d`: its data, with the signers' clock at 4 (s, u32). -/
@[noinline] def signedNow (d : Ptr) (ts : UInt64) : SolanaM Unit := do
  SolanaM.require (ts <= (← loadU32 d 4).toUInt64 + FRESH_TIME) OErr.expired

/-- The market's own relay account (as in `FeedCheck`). -/
@[noinline] def checkRelay (mkt relay : AccountView) : SolanaM Unit := do
  nonDup relay
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) RErr.feedProof
  let rl := AccountView.dataPtr relay
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rl FeedRelay.CfgOff.pdaBump) (AccountView.ownerPtr relay)
    (AccountView.dataPtr mkt + MktOff.oracleAuth) RErr.feedProof
  requireKeyEq (rl + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) RErr.feedProof

/-- The root of the relay's program. -/
@[noinline] def checkRootOf (relay root : AccountView) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr root) (AccountView.ownerPtr relay) OErr.badQuote
  SolanaM.require ((← AccountView.dataLen root) == FeedRelay.RootOff.size) OErr.badQuote
  -- the relay program makes one account of this size and magic, its root
  SolanaM.require ((← loadU32 (AccountView.dataPtr root) 0) == FeedRelay.MAGIC_FRRT) OErr.badQuote

/-- The pusher set that may price this market's orders: the one that the registrar named in the root of the relay's program. A user market's feed is bound
    to its own set for good, so there it is that one. -/
@[noinline] def checkSetOf (relay root set : AccountView) : SolanaM Unit := do
  nonDup root; nonDup set
  checkRootOf relay root
  let rl := AccountView.dataPtr relay
  SolanaM.require ((← AccountView.dataLen set) == PushFeed.SetOff.size) OErr.badQuote
  SolanaM.require ((← loadU32 (AccountView.dataPtr set) 0) == PushFeed.MAGIC_PSET) OErr.badQuote
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) == FeedRelay.SRC_PUSH then
    requireKeyEq (AccountView.keyPtr set) (rl + FeedRelay.CfgOff.sourceFeedId) OErr.badQuote
    requireKeyEq (AccountView.ownerPtr set) (rl + FeedRelay.CfgOff.sourceOwner) OErr.badQuote
  else
    let g := AccountView.dataPtr root
    requireKeyEq (AccountView.keyPtr set) (g + FeedRelay.RootOff.pushSet) OErr.badQuote
    requireKeyEq (AccountView.ownerPtr set) (g + FeedRelay.RootOff.pushProg) OErr.badQuote

/-- One price: key `idx` of the set is live and signed this transaction. -/
@[noinline] def checkPusher (sd : Ptr) (who : AccountView) (idx px now : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner who) OErr.badQuote
  SolanaM.require (idx < PushFeed.KEYS_MAX) OErr.badQuote
  let e := PushFeed.keyEnt sd idx
  SolanaM.require ((← loadU8 e PushFeed.KeyOff.live) == 1) OErr.badQuote
  SolanaM.require ((← loadU64 e PushFeed.KeyOff.activeFrom) <= now) OErr.badQuote
  requireKeyEq (e + PushFeed.KeyOff.key) (AccountView.keyPtr who) OErr.badQuote
  SolanaM.require (px != 0) OErr.badQuote
  SolanaM.require (px <= MAX_PRICE) OErr.badQuote

@[noinline] def storeRange (a b : UInt64) (out : Ptr) : SolanaM Unit := do
  if a < b then
    storeU64 out 0 a
    storeU64 out 8 b
  else
    storeU64 out 0 b
    storeU64 out 8 a

/-- `lo <= hi` are at `out`; `p` joins them. -/
@[noinline] def widen (p : UInt64) (out : Ptr) : SolanaM Unit := do
  if p < (← loadU64 out 0) then storeU64 out 0 p
  else if (← loadU64 out 8) < p then storeU64 out 8 p
  else return ()

/-- The third price, where the set wants three. -/
@[noinline] def thirdQuote (sd d : Ptr) (b : AccountView) (k ib now : UInt64) (out : Ptr) : SolanaM Unit := do
  if k == 2 then return ()
  SolanaM.require (k == 3) OErr.badQuote
  let c ← AccountView.nextCursor b
  nonDup c
  let ic := (← loadU8 d 3).toUInt64
  let pc ← loadU64 d 24
  SolanaM.require (ib < ic) OErr.badQuote
  checkPusher sd c ic pc now
  widen pc out

/-- The lowest and highest of the `k` prices, written to `out` and `out + 8`. `d` is the data of FastFill: key indexes at 1, 2, 3, strictly rising, and
    prices at 8, 16, 24. The set's quorum decides whether two or three are needed; a set that wants more cannot price orders. -/
@[noinline] def readQuotes (sd d : Ptr) (a b : AccountView) (n now : UInt64) (out : Ptr) : SolanaM Unit := do
  let k ← loadU64 sd (PushFeed.SetOff.params + PushFeed.ParOff.k)
  SolanaM.require (n == 14 + k) OErr.badQuote
  let ia := (← loadU8 d 1).toUInt64
  let ib := (← loadU8 d 2).toUInt64
  let pa ← loadU64 d 8
  let pb ← loadU64 d 16
  nonDup a; nonDup b
  SolanaM.require (ia < ib) OErr.badQuote
  checkPusher sd a ia pa now
  checkPusher sd b ib pb now
  storeRange pa pb out
  thirdQuote sd d b k ib now out
  SolanaM.require (agreeU (← loadU64 out 0) (← loadU64 out 8) (← loadU64 sd (PushFeed.SetOff.params + PushFeed.ParOff.bandBps))) OErr.apart

/-- An opening needs: no halt, and the mark within `ORDER_GAP` of both prices. -/
@[noinline] def openGate (mData rl : Ptr) (lo hi : UInt64) : SolanaM Unit := do
  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate
  let mark ← loadU64 mData MktOff.markPrice
  let d ← mulDiv64 mark ORDER_GAP BPS_DEN
  SolanaM.require (hi <= mark + d) OErr.far
  SolanaM.require (mark <= lo + d) OErr.far

/-- An opening on a public feed: the registrar has not retired it. -/
@[noinline] def liveLimit (rl root out : Ptr) (cap : UInt64) : SolanaM Unit := do
  let idx := (← loadU8 rl FeedRelay.CfgOff.rootIdx).toUInt64
  SolanaM.require (idx < FeedRelay.ROOT_MAX) RErr.feedGate
  let e := root + FeedRelay.RootOff.entries + idx * FeedRelay.EntOff.size
  requireKeyEq (e + FeedRelay.EntOff.feedAccount) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedGate
  SolanaM.require ((← loadU8 e FeedRelay.EntOff.status) == 1) RErr.feedGate
  storeU64 out 0 cap

@[noinline] def storeLower (a b : UInt64) (out : Ptr) : SolanaM Unit := do
  if a < b then storeU64 out 0 a
  else storeU64 out 0 b

/-- An opening on a feed of our pushers: it is not paused, and its own limit counts beside the signed one. So whoever may lower the limit of a feed
    does it for the pool at once, without the price servers. -/
@[noinline] def feedLimit (rl out : Ptr) (source : AccountView) (cap : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr source) (rl + FeedRelay.CfgOff.sourceOwner) RErr.feedProof -- a closed feed's address can come back under another program
  SolanaM.require ((← AccountView.dataLen source) == PushFeed.FeedOff.size) RErr.feedProof
  let fd := AccountView.dataPtr source
  SolanaM.require ((← loadU32 fd OracleAdapter.FeedOff.magic) == PushFeed.MAGIC_PFR2) RErr.feedProof
  SolanaM.require ((← loadU32 fd PushFeed.FeedOff.magic2) == PushFeed.MAGIC_PFDA) RErr.feedProof
  requireKeyEq (fd + PushFeed.FeedOff.set) (rl + FeedRelay.CfgOff.sourceFeedId) RErr.feedProof
  SolanaM.require ((← loadU8 fd PushFeed.FeedOff.paused) == 0) RErr.feedGate
  storeLower (← loadU64 fd PushFeed.FeedOff.capUsd) cap out

@[noinline] def openLimit (rl root out : Ptr) (source : AccountView) (cap : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr source) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedProof
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) == FeedRelay.SRC_PUSH then feedLimit rl out source cap
  else liveLimit rl root out cap

/-- Writes the limit on the open interest that this fill has to keep to `out`. A covered exit has none, and needs no source. -/
@[noinline] def limitOf (rl root out : Ptr) (source : AccountView) (cap exitQ : UInt64) : SolanaM Unit := do
  if exitQ == 1 then storeU64 out 0 cap
  else openLimit rl root out source cap

/-- After an opening: the open interest of the market is worth no more than the signed limit. -/
@[noinline] def capGate (mData : Ptr) (cap exitQ : UInt64) : SolanaM Unit := do
  if exitQ == 1 then return ()
  let mark ← loadU64 mData MktOff.markPrice
  let usdL ← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.oiLong) mark POS_SCALE
  let usdS ← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.oiShort) mark POS_SCALE
  SolanaM.require (usdL <= cap) OErr.full
  SolanaM.require (usdS <= cap) OErr.full

/-- The price of the fill: the base for a covered exit, else the base with the fee on top, rounded against the trader. -/
@[noinline] def feePx (base fee : UInt64) (buys : Bool) : SolanaM UInt64 := do
  SolanaM.require (fee <= BPS_DEN) RErr.badParams
  if buys then mulDiv64Ceil base (BPS_DEN + fee) BPS_DEN else mulDiv64 base (BPS_DEN - fee) BPS_DEN

/-- The limit in contracts, for the crowd fee: the pool's own size or the signed limit, whichever is smaller. -/
@[noinline] def capUnits (mData : Ptr) (cap : UInt64) : SolanaM UInt64 := do
  SolanaM.require (cap <= PushFeed.CAP_MAX) OErr.badQuote
  let mark ← loadU64 mData MktOff.markPrice
  SolanaM.require (mark != 0) RErr.feedGate
  nCap cap BPS_DEN mark -- cap * 10^6 / mark, and no overflow at a mark of a few units

/-- The price of a FastFill: `base` for a covered exit; an opening passes `openGate` and pays the spread and the crowd fee. -/
@[noinline] def fastPx (cData mData lpData rl sim q : Ptr) (base cap exitQ : UInt64) (buys : Bool) : SolanaM UInt64 := do
  if exitQ == 1 then return base
  openGate mData rl (← loadU64 q 0) (← loadU64 q 8)
  let uf ← quoteFee cData mData lpData sim (← capUnits mData cap)
  feePx base ((← loadU64 cData CfgOff.spreadBps) + uf) buys

@[noinline] def endAsk (s : Ptr) (how px qty : UInt64) : SolanaM Unit := do
  storeU8 s SeatOff.state 0
  storeU8 s SeatOff.askLate 0
  log64 EVT_ASK how px qty (← loadU64 s SeatOff.askTime)

/-- The owner's own wish to close stops every order: he may drop it. While the pool closes the seat (`FORCED`), closes pass: `CloseWinner` needs no price, so
    without this anybody could mark a winner again and again while no price comes, and he could not get out. -/
@[noinline] def mayFill (s : Ptr) (flags : UInt64) : SolanaM Unit := do
  let st ← loadU8 s SeatOff.state
  if st == 0 then return ()
  SolanaM.require (st == FORCED) OErr.busy
  SolanaM.require (flags &&& 2 != 0) OErr.busy

/-- The last contract is closed: there is nothing left to wait for. -/
@[noinline] def endIfFlat (s tData mid : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) == 0 then return ()
  if (← legRawMag tData mid) != 0 then return ()
  endAsk s 3 0 0

/-- Op 14 `FastFill` `[rcfg(W), percProg, dex, mkt(W), lp(W), rcPda, pfl(W), seat(W), rec(W), relayCfg, relayRoot, pusherSet, instructionsSysvar,
    source, price key(S) x k]`, data 48 bytes: `[14, key index x3, the servers' time @4 (s, u32), price x3 @8, limit on the open interest @32 (1e-6 USD), slot seen @40]`. Anybody may send it.
    The order itself is not repeated: it is read from the signed message. Before it in the same transaction: Core Refresh (Op 10) of the portfolio and the LP
    where they hold a position. The record of the portfolio is there from the start (`InitRec`, op 7). -/
def handleFastFill (input : Ptr) : SolanaM Unit := do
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
  let sig ← signedOrder ixs
  let o := sig + 112
  overAt (AccountView.dataPtr rcfg) s now ts
  mayFill s (← loadU64 o OrdOff.flags)
  checkOrder seat sig (← loadU64 ix.ptr 40) now
  checkRelay mkt relay
  checkSetOf relay root set
  let q ← stackAlloc 24
  readQuotes (AccountView.dataPtr set) ix.ptr a b n now q
  triggerHit o q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let rData := AccountView.dataPtr rec
  let sim ← stackAlloc 256
  let flags ← loadU64 o OrdOff.flags
  let buys := (flags &&& 1) != 0
  clearDeadPool percProg mkt lp (← loadU64 cData CfgOff.marketId)
  let exitQ ← fillPre cData mData lpData tData rData sim (← loadU64 o OrdOff.qty) flags now
  let base := baseU (← loadU64 mData MktOff.markPrice) (← loadU64 q 0) (← loadU64 q 8) buys
  limitOf (AccountView.dataPtr relay) (AccountView.dataPtr root) (q + 16) source (← loadU64 ix.ptr 32) exitQ
  let cap ← loadU64 q 16
  let px ← fastPx cData mData lpData (AccountView.dataPtr relay) sim q base cap exitQ buys
  SolanaM.require (worstOk px (← loadU64 o OrdOff.worst) buys) OErr.worstPrice
  let qty ← loadU64 sim Sim.qty
  numberUse s o
  cpiSeatTrade percProg dex mkt pfl seat lp rcPda buys ((flags >>> 1) &&& 1).toUInt8 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
  fillPost cData mData lpData tData rData sim now
  capGate mData cap exitQ
  endIfFlat s tData (← loadU64 cData CfgOff.marketId)
  log64 EVT_ORDER (← loadU64 o OrdOff.seq) px qty exitQ

/-- Op 20 `Cancel` `[seat(W), rcfg, wallet or trading key(S)]`, data `[20, 0 x7, which @8]`: ends resting orders. Bit i of `which`: number restBase + i.
    All bits: every one, and the next 64 numbers begin. -/
def handleCancel (input : Ptr) : SolanaM Unit := do
  let (n, seat, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  SolanaM.require (ix.len == 16) Err.invalidInstructionData
  let rcfg ← AccountView.nextCursor seat
  let who  ← AccountView.nextCursor rcfg
  nonDup seat; nonDup rcfg; nonDup who
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  mayTrade s (AccountView.keyPtr who) (← OldKernels.getClockSlot)
  restCancel s (← loadU64 ix.ptr 8)

/-! ### Fallback: a close without our servers -/

/-- A new wish on a seat that has none. -/
@[noinline] def startAsk (s : Ptr) (qty worst now ts : UInt64) : SolanaM Unit := do
  storeU64 s SeatOff.askQty qty
  storeU64 s SeatOff.askWorst worst
  storeU64 s SeatOff.askSlot now
  storeU64 s SeatOff.askTime ts
  storeU8 s SeatOff.askLate 0
  storeU8 s SeatOff.state ASKED

/-- How long after the pool's mark the owner's wish comes (`SeatOff.askLate`): at most 150 slots, or on a public feed so many seconds. -/
@[noinline] def lateBy (s : Ptr) (now ts pub : UInt64) : SolanaM UInt64 := do
  if pub == 1 then
    let mark ← loadU64 s SeatOff.askTime
    if ts < mark then return 0
    lowerOf PUSH_LIFE (ts - mark)
  else return now - (← loadU64 s SeatOff.askSlot)

/-- The owner's wish. On a seat that the pool closes it is kept beside that (`withOwn`), with a clock of its own: the pool's close does not wait for it, and it
    does not get a price from before it. Else somebody on the other side, who hands the pool a unit at a time and marks the seat anew, could keep them in, or
    they could put the pool's close off. -/
@[noinline] def askOwn (s : Ptr) (qty worst now ts late : UInt64) : SolanaM Unit := do
  if (← stillForced s now) == 1 then
    SolanaM.require ((← loadU64 s SeatOff.askQty) == 0) OErr.busy
    storeU64 s SeatOff.askQty qty
    storeU64 s SeatOff.askWorst worst
    storeU64 s SeatOff.askTime ts
    storeU8 s SeatOff.askLate late.toUInt8
  else
    if (← loadU8 s SeatOff.state) == FORCED then SolanaM.require ((← loadU64 s SeatOff.askQty) == 0) OErr.busy
    else requireState s 0
    startAsk s qty worst now ts

/-- Op 15 `AskClose` `[seat(W), rcfg, wallet or trading key(S)]`, data `[15, 0 x7, qty @8, worst price @16 (0 = any)]`. Orders on their way end. One wish at a
    time, also on a seat that the pool closes (`askOwn`). -/
def handleAskClose (input : Ptr) : SolanaM Unit := do
  let (n, seat, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  SolanaM.require (ix.len == 24) Err.invalidInstructionData
  let rcfg ← AccountView.nextCursor seat
  let who  ← AccountView.nextCursor rcfg
  nonDup seat; nonDup rcfg; nonDup who
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  let (now, ts) ← FeedRelay.getClock
  mayTrade s (AccountView.keyPtr who) now
  let qty ← loadU64 ix.ptr 8
  let worst ← loadU64 ix.ptr 16
  SolanaM.require (qty != 0) RErr.badParams
  nextSeq s
  askOwn s qty worst now ts (← lateBy s now ts (← onPublic (AccountView.dataPtr rcfg)))
  log64 EVT_ASK 1 0 qty ts

@[noinline] def storeTwo (a b : UInt64) (out : Ptr) : SolanaM Unit := do
  storeU64 out 0 a
  storeU64 out 8 b

/-- A price that is surer than `most` counts as it is, another one at both of its ends. -/
@[noinline] def storeAround (p c most : UInt64) (out : Ptr) : SolanaM Unit := do
  if c <= most then storeTwo p p out
  else
    let top ← lowerOf MAX_PRICE (p + c) -- at most what an order can name as a price
    storeTwo (p - c) top out

/-- Of all prices of a feed, each with its own time and the time of the one before, only the first at or after `t` passes. -/
@[noinline] def firstAfter (t before made : UInt64) : SolanaM Unit := do
  SolanaM.require (t <= made) OErr.notYet
  SolanaM.require (before < t) OErr.notYet

/-- The first Pyth price at least `ASK_DELAY` s after the wish. Pyth: "for any time t, the unique update is the one such that prev_publish_time < t <=
    publish_time". Any account of the Pyth receiver with the market's feed id will do: the price is proved by its contents. An unsure price counts at
    its worse end. Writes the lowest and highest price that count to `out`. -/
@[noinline] def firstPyth (rl : Ptr) (price : AccountView) (start life now ts : UInt64) (out : Ptr) : SolanaM Unit := do
  let kind ← loadU8 rl FeedRelay.CfgOff.sourceType
  SolanaM.require (FeedRelay.relayAcceptsType kind) RErr.feedProof
  let pin := !(← FeedRelay.keyIsZero (rl + FeedRelay.CfgOff.sourceFeedId))
  SolanaM.require pin RErr.feedProof
  let (p, c) ← OldOracle.parseOracleFeed price (AccountView.keyPtr price) (rl + FeedRelay.CfgOff.sourceOwner) (rl + FeedRelay.CfgOff.sourceFeedId)
    kind pin true life now ts
  let d := AccountView.dataPtr price
  let made ← loadU64 d OracleAdapter.PythOff.publishTime
  let before ← loadU64 d 101
  firstAfter start before made
  SolanaM.require (c < p) OErr.notYet -- also refuses the (0, 0) of a price that is too old
  let most ← mulDiv64 p (← loadU64 rl FeedRelay.CfgOff.maxConfBps) BPS_DEN
  storeAround p c most out

/-- Slots do not count while the chain stands still: on 6 Feb 2024 mainnet went on five hours later in the next slot, where a price from before is one slot
    old. The seconds are in the posts: PushFeed takes none whose `pubTime` is more than `maxFutureSecs` after the clock (`skipCode`). So one
    post made no later than slot `agg`, in which the pushers agreed on the price, with a `pubTime` of `least` or later, shows that the clock stood at least there
    when they did. That is so whoever made the post, and whether it counts for the price or not. 1 if there is one. Not the slot of the price itself
    (`publishSlot`): a pusher keeps only its last post, so the one of that slot is gone as soon as the pusher has posted again, and while a price moves too fast
    for them to agree each time, a price of 27 slots was refused and no seat could be closed. -/
def postSince (fd agg least i : UInt64) : SolanaM UInt64 := do
  if h : i >= PushFeed.KEYS_MAX then
    return 0
  else
    let p := PushFeed.postEnt fd i
    let made ← loadU64 p PushFeed.PostOff.postSlot
    let time ← loadU64 p PushFeed.PostOff.pubTime
    if made <= agg && least <= time then return 1
    else postSince fd agg least (i + 1)
termination_by (PushFeed.KEYS_MAX - i).toNat
decreasing_by exact PushFeed.loop_dec i PushFeed.KEYS_MAX h

/-- The price that our pushers agreed on, at most `age` slots ago, and at most `age` seconds (`postSince`): a slot takes 0.2 to 0.6 s. `out` holds the clock's
    seconds and `age` (a function that is not copied takes five values at most), then the price, twice. -/
@[noinline] def pushNow (rl : Ptr) (feed : AccountView) (now : UInt64) (out : Ptr) : SolanaM Unit := do
  let ts ← loadU64 out 0
  let age ← loadU64 out 8
  let _ ← FeedRelay.readPush rl feed
  let fd := AccountView.dataPtr feed
  let pub ← loadU64 fd OracleAdapter.FeedOff.publishSlot
  let raw ← loadU64 fd OracleAdapter.FeedOff.price
  SolanaM.require (raw != 0) OErr.notYet
  SolanaM.require (raw <= MAX_PRICE) OErr.notYet
  SolanaM.require (pub <= now) OErr.notYet
  SolanaM.require (now - pub <= age) OErr.notYet
  SolanaM.require ((← postSince fd (← loadU64 fd PushFeed.FeedOff.lastAggSlot) (ts - age) 0) == 1) OErr.notYet -- a clock below `age` wraps to a time that no post has
  storeU64 out 0 raw
  storeU64 out 8 raw

/-- The price of the market's own source now, at both ends if it is unsure. For op 22 (`old`) one of our pushers may be as old as the relay takes it: as long as
    the mark moves on a price, seats can be closed at it. -/
@[noinline] def sourceNow (rl : Ptr) (source : AccountView) (now ts : UInt64) (out : Ptr) (old : Bool) : SolanaM Unit := do
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) == FeedRelay.SRC_PUSH then
    storeTwo ts (← if old then loadU64 rl FeedRelay.CfgOff.maxSourceAge else pure PUSH_AGE) out
    pushNow rl source now out
  else
    let (p, c) ← FeedRelay.readSource rl source false now ts
    SolanaM.require (c < p) OErr.notYet
    storeAround p c (← mulDiv64 p (← loadU64 rl FeedRelay.CfgOff.maxConfBps) BPS_DEN) out

/-- The same, and they agreed on it at least `PUSH_DELAY` slots after the wish. -/
@[noinline] def laterPush (rl : Ptr) (feed : AccountView) (asked now : UInt64) (out : Ptr) : SolanaM Unit := do
  pushNow rl feed now out
  SolanaM.require (asked + PUSH_DELAY <= (← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.publishSlot)) OErr.notYet
  SolanaM.require (now <= asked + PUSH_LIFE) OErr.notYet

/-- `a - b`, or 0. -/
@[noinline] def overOr0 (a b : UInt64) : SolanaM UInt64 := do
  if a <= b then return 0
  return a - b

@[noinline] def apartBy (a b : UInt64) : SolanaM UInt64 := do
  if a <= b then return b - a
  return a - b

/-- How far from the mark Core lets a price be that the pool's position does not cover. -/
@[noinline] def bandOf (mData : Ptr) (mark : UInt64) : SolanaM UInt64 := do
  mulDiv64 mark (← overOr0 (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.mmBps)) BPS_DEN

/-- 1 if Core takes a close at `px`: inside its band round the mark, or the pool holds the other side of all of it. `ours`: what the pool holds of it. -/
@[noinline] def closeFits (mData : Ptr) (ours px qty : UInt64) (buys : Bool) : SolanaM UInt64 := do
  let mark ← loadU64 mData MktOff.markPrice
  if (← apartBy px mark) <= (← bandOf mData mark) then return 1
  if ours < qty then return 0
  return 1

/-- A close by the pool on a public feed, at the price in the market's own feed account: published at least `ASK_DELAY` s after the pool's mark, so nobody knew it
    then. Anybody may bring a newer price there, and none that is older than the one it has. -/
@[noinline] def poolPyth (s rl : Ptr) (price : AccountView) (now ts : UInt64) (out : Ptr) : SolanaM Unit := do
  sourceNow rl price now ts out false
  let made ← loadU64 (AccountView.dataPtr price) OracleAdapter.PythOff.publishTime
  SolanaM.require ((← markTime s) + ASK_DELAY <= made) OErr.notYet
  SolanaM.require (now <= (← loadU64 s SeatOff.askSlot) + PUSH_LIFE) OErr.notYet

/-- The price that a wish may be filled at, by the market's kind of feed. -/
@[noinline] def askPrice (s rl : Ptr) (price : AccountView) (now ts : UInt64) (out : Ptr) : SolanaM Unit := do
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) == FeedRelay.SRC_PUSH then
    storeTwo ts PUSH_AGE out
    laterPush rl price (← loadU64 s SeatOff.askSlot) now out
  else if (← loadU8 s SeatOff.state) == FORCED then poolPyth s rl price now ts out
  else
    let asked ← loadU64 s SeatOff.askTime
    SolanaM.require (ts <= asked + ASK_LIFE) OErr.notYet
    firstPyth rl price (asked + ASK_DELAY) ASK_LIFE now ts out

/-- 1 if the wish's worst price holds. -/
@[noinline] def askFits (s : Ptr) (px : UInt64) (buys : Bool) : SolanaM UInt64 := do
  let worst ← loadU64 s SeatOff.askWorst
  if worst == 0 then return 1
  if worstOk px worst buys then return 1
  return 0

/-- 1 if this position is against the pool's: closing it makes the pool's smaller. -/
@[noinline] def againstPool (tData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  if (← legRawMag tData mid) == 0 then return 0
  if (← legRawMag lpData mid) == 0 then return 0
  let t ← legLong tData mid
  let l ← legLong lpData mid
  if t == l then return 0
  return 1

/-- The contracts that the pool holds of the other side of this position. -/
@[noinline] def poolSide (mData tData lpData mid : UInt64) : SolanaM UInt64 := do
  if (← againstPool tData lpData mid) == 0 then return 0
  sideWorth mData (← legLong lpData mid) (← legRawMag lpData mid)

/-- What a record may be at most now: the live leg of its portfolio on its own side, else 0. -/
@[noinline] def clampRec (rData pData mid : UInt64) : SolanaM UInt64 := do
  let m ← legRawMag pData mid
  if m == 0 then return 0
  let isL ← legLong pData mid
  if ((← loadU8 rData RecOff.isLong) == 1) != isL then return 0
  let have_ ← loadU64 rData RecOff.mag
  if have_ < m then return have_
  return m

/-- The contracts that the wish may close now; 0: none, it ends. The owner's own: what they asked for (`fillPre` takes at most what they hold). A forced one: at
    most what the pool holds of the other side, and only what was opened here. That part never turns the pool's position round, and no rule for
    openings stands in its way; `withOwn` adds what the owner asked for. `t`: the data of mkt, pfl, lp, rec. -/
@[noinline] def askNow (s t : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  let mData ← loadU64 t 0
  let tData ← loadU64 t 8
  let lpData ← loadU64 t 16
  let long ← legLong tData mid
  if (← sideWorth mData long (← legRawMag tData mid)) == 0 then return 0 -- nothing, or less than one contract
  if (← loadU8 s SeatOff.state) != FORCED then return (← loadU64 s SeatOff.askQty)
  let ours ← poolSide mData tData lpData mid
  let his ← sideWorth mData long (← clampRec (← loadU64 t 24) tData mid)
  lowerOf ours his

/-- Core's fee for `qty` contracts at the highest price inside its band, rounded up. -/
@[noinline] def mostFee (mData : Ptr) (qty : UInt64) : SolanaM UInt64 := do
  let mark ← loadU64 mData MktOff.markPrice
  let worth ← OldKernels.mulDiv64CeilSat qty (satAdd mark (← bandOf mData mark)) POS_SCALE
  OldKernels.mulDiv64CeilSat worth (← loadU64 mData MktOff.tradeFeeBps) BPS_DEN

/-- 1 if the pool's money reaches the margin of a position of `after` contracts and Core's fee for a trade of `qty`: Core will take the trade then. -/
@[noinline] def carries (mData lpData after qty : UInt64) (long : Bool) : SolanaM UInt64 := do
  let need ← sideMarginAdl mData long after (← loadU64 mData MktOff.markPrice) (← loadU64 mData MktOff.imBps)
  if satAdd need (← mostFee mData qty) <= (← freshEquity mData lpData (← loadU64 mData MktOff.marketId)) then return 1
  return 0

/-- What the pool's position is worth in contracts when it has taken over `qty` of a position on the side `long`, of which it holds `ours` on the other. -/
@[noinline] def poolAfter (mData lpData ours qty : UInt64) : SolanaM UInt64 := do
  if ours != 0 then return (← overOr0 qty ours)
  return satAdd (← legPosMag lpData mData (← loadU64 mData MktOff.marketId)) qty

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

/-- How far from the mark the pool may close a seat: a tenth, or Core's band where that is less. -/
@[noinline] def forcedMost (mData : Ptr) (mark : UInt64) : SolanaM UInt64 := do
  lowerOf (← bandOf mData mark) (mark / 10)

/-- `money` for each of `qty` contracts, rounded down; the most there is if it does not fit. -/
@[noinline] def perOne (money qty : UInt64) : SolanaM UInt64 := do
  if OldKernels.mulHi64 money POS_SCALE >= qty then return 0xFFFFFFFFFFFFFFFF
  mulDiv64 money POS_SCALE qty

/-- How far from the mark a price may be for a position to pay for a close of `qty` contracts at it. Core wants the maintenance margin of the rest as well.
    Its money, that is what Core takes; or (`owed`) with the gains that the market still owes it, that is what it is worth. -/
@[noinline] def payMost (mData pData qty : UInt64) (owed : Bool) : SolanaM UInt64 := do
  let mid ← loadU64 mData MktOff.marketId
  let st ← stackAlloc 24
  settledNow mData pData mid st
  let rest ← overOr0 (← legPosMag pData mData mid) qty
  let need ← sideMarginAdl mData (← legLong pData mid) rest (← loadU64 mData MktOff.markPrice) (← loadU64 mData MktOff.mmBps)
  let has ← if owed then loadU64 st 8 else loadU64 st 0
  perOne (← overOr0 has need) qty

/-- 1 if the mark is young enough for Core to let the pool take contracts over. -/
@[noinline] def markYoung (mData : Ptr) (now : UInt64) : SolanaM UInt64 := do
  if now <= satAdd (← loadU64 mData MktOff.lastOracleSlot) (← loadU64 mData MktOff.maxStaleness) then return 1
  return 0

/-- `money` pays for the opening margin of so many contracts at most and for Core's fee for them (`mostFee`), less a thousandth for the roundings. -/
@[noinline] def sizeFor (mData : Ptr) (money : UInt64) : SolanaM UInt64 := do
  let im ← loadU64 mData MktOff.imBps
  if im == 0 then return 0
  let far ← overOr0 im (← loadU64 mData MktOff.mmBps)
  let each := satAdd im (← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.tradeFeeBps) (satAdd BPS_DEN far) BPS_DEN)
  let worth ← mulDiv64 (money - money / 1000) BPS_DEN (if each < BPS_DEN then BPS_DEN else each)
  let mark ← loadU64 mData MktOff.markPrice
  let all ← perOne worth mark
  if each < BPS_DEN then return ← OldKernels.mulDiv64CeilSat all BPS_DEN each
  return all

/-- The money of the pool that is free for contracts that it takes over, when it holds `ours` on their other side and closes those first. -/
@[noinline] def freeFor (mData lpData ours : UInt64) (long : Bool) : SolanaM UInt64 := do
  let mid ← loadU64 mData MktOff.marketId
  let has ← if ours == 0 then legPosMag lpData mData mid else pure 0
  let need ← sideMarginAdl mData long has (← loadU64 mData MktOff.markPrice) (← loadU64 mData MktOff.imBps)
  overOr0 (← freshEquity mData lpData mid) (satAdd need (← mostFee mData ours))

/-- How many of `qty` contracts of a position on the side `long` the pool can take now, of which it holds `ours` on the other side: those always, the others
    as far as its money goes. -/
@[noinline] def poolTakes (mData lpData ours qty : UInt64) (long : Bool) : SolanaM UInt64 := do
  if qty <= ours then return qty
  if (← carries mData lpData (← poolAfter mData lpData ours qty) qty long) == 1 then return qty
  let some_ := satAdd ours (← sizeFor mData (← freeFor mData lpData ours long))
  if (← carries mData lpData (← poolAfter mData lpData ours some_) some_ long) == 1 then return some_
  return ours

/-- What a wish closes, `most`: how far the price that its side gets (the worse of mark and source) may be from the mark for the pool to take contracts over. -/
@[noinline] def wishTakes (t q : Ptr) (most own : UInt64) (long : Bool) : SolanaM UInt64 := do
  let mData ← loadU64 t 0
  let lpData ← loadU64 t 16
  let mark ← loadU64 mData MktOff.markPrice
  let ours ← poolSide mData (← loadU64 t 8) lpData (← loadU64 mData MktOff.marketId)
  if (← apartBy (baseU mark (← loadU64 q 0) (← loadU64 q 8) (!long)) mark) <= most then return ← poolTakes mData lpData ours own long
  lowerOf own ours

/-- 1 if nothing in Core stands in the way of the owner's part `own` of a forced close: its price is the source's as in their own wish (further from the mark a
    forced close gets a better one, `forcedNear`, which is right for what the pool closes, not for what the owner hands it) and holds their worst price, the
    mark is young, and the seat's money pays for it. -/
@[noinline] def ownFits (s t q : Ptr) (now own : UInt64) : SolanaM UInt64 := do
  let mData ← loadU64 t 0
  let tData ← loadU64 t 8
  let mark ← loadU64 mData MktOff.markPrice
  let buys := !(← legLong tData (← loadU64 mData MktOff.marketId))
  let px := baseU mark (← loadU64 q 0) (← loadU64 q 8) buys
  let off ← apartBy px mark
  if (← forcedMost mData mark) < off then return 0
  if (← askFits s px buys) == 0 then return 0
  if (← markYoung mData now) == 0 then return 0
  if (← payMost mData tData own false) < off then return 0
  return 1

/-- What a wish closes of the `have_` contracts: as many as were asked for and the pool can take now. The rest stays asked for (`endFill`). A forced one: `part`
    at least, and more if the owner asked for more and Core will take it (`ownFits`): whatever stops the owner's part must not stop the pool's. -/
@[noinline] def withOwn (s t q : Ptr) (now part have_ : UInt64) : SolanaM UInt64 := do
  let state ← loadU8 s SeatOff.state
  let mData ← loadU64 t 0
  let long ← legLong (← loadU64 t 8) (← loadU64 mData MktOff.marketId)
  let own ← lowerOf (← loadU64 s SeatOff.askQty) have_
  let mark ← loadU64 mData MktOff.markPrice
  if state != FORCED then
    let some_ ← wishTakes t q (← bandOf mData mark) own long
    return (if some_ == 0 then part else some_) -- none: Core says why
  if own <= part then return part
  let some_ ← wishTakes t q (← forcedMost mData mark) own long
  if some_ <= part then return part
  if (← ownFits s t q now some_) == 0 then return part
  return some_

/-- A settled wish ends. But if less went than was asked for (`have_`: the contracts before the fill), the rest stays as the owner's own wish, with its worst
    price and its place in time (`ownAlone`). So whoever settles only the pool's part takes nothing from the owner. -/
@[noinline] def endFill (s : Ptr) (how px qty have_ : UInt64) : SolanaM Unit := do
  let own ← loadU64 s SeatOff.askQty
  if qty < (← lowerOf own have_) then
    if own != ALL then storeU64 s SeatOff.askQty (own - qty)
    if (← loadU8 s SeatOff.state) == FORCED then ownAlone s
    if qty != 0 then log64 EVT_ASK how px qty (← loadU64 s SeatOff.askTime)
  else endAsk s how px qty

/-- 1 if only the pool's part of a forced close goes: its sender wants no more (data `[16, 1]`, the way out if Core refuses the owner's part for a reason that
    `ownFits` does not know), or the price was made less than `PUSH_DELAY` slots after the owner's wish. On a public feed always: there
    the owner's wish has a price of its own (`ownPyth`). -/
@[noinline] def partOnly (s d len rl : UInt64) (feed : AccountView) : SolanaM UInt64 := do
  if (← loadU8 s SeatOff.state) != FORCED then return 0
  if len >= 2 then
    if (← loadU8 d 1) == 1 then return 1
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) != FeedRelay.SRC_PUSH then return 1
  if (← loadU8 s SeatOff.askLate) == 0 then return 0
  if (← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.publishSlot) < (← ownSlot s) + PUSH_DELAY then return 1
  return 0

/-- `ownFirst` on a public feed. There the market's own feed account fills the pool's part and the one update that fits the owner's wish (`firstPyth`), in any other
    account, fills that, whichever came first. Meanwhile `askSlot`, which a wish on a public feed does not need, holds the time of the pool's mark. -/
@[noinline] def ownPyth (s rl : Ptr) (price : AccountView) : SolanaM UInt64 := do
  if (← pubkeyEq (AccountView.keyPtr price) (rl + FeedRelay.CfgOff.sourceAccount)) then return 0
  let at_ ← loadU64 s SeatOff.askSlot
  let mark ← markTime s
  ownAlone s
  storeU64 s SeatOff.askSlot mark
  return at_

/-- The owner's wish came before the pool's close, and the price is late enough for the wish and not yet for that close: then the wish is filled as if it stood
    alone. The slot of the pool's close, which goes on afterwards (`forceOn`); else 0. So nobody can put an owner's close off with ever new closes by the pool. -/
@[noinline] def ownFirst (s d len rl : UInt64) (feed : AccountView) : SolanaM UInt64 := do
  if (← loadU8 s SeatOff.state) != FORCED then return 0
  if (← loadU64 s SeatOff.askQty) == 0 then return 0
  if len >= 2 then
    if (← loadU8 d 1) == 1 then return 0
  if (← loadU8 rl FeedRelay.CfgOff.sourceType) != FeedRelay.SRC_PUSH then return ← ownPyth s rl feed
  let at_ ← loadU64 s SeatOff.askSlot
  let made ← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.publishSlot
  if at_ + PUSH_DELAY <= made then return 0
  if made < (← ownSlot s) + PUSH_DELAY then return 0
  ownAlone s
  return at_

/-- `forceOn` after `ownPyth`. -/
@[noinline] def pythOn (s : Ptr) (at_ : UInt64) : SolanaM Unit := do
  let mark ← loadU64 s SeatOff.askSlot
  if (← loadU8 s SeatOff.state) == 0 then
    storeU64 s SeatOff.askQty 0
    storeU64 s SeatOff.askWorst 0
    storeU64 s SeatOff.askTime mark
  besidePyth s at_ mark

/-- The pool's close that waited for `ownFirst` goes on, since slot `at_`, with what is left of the wish. Not without a position. -/
@[noinline] def forceOn (s tData : Ptr) (mid at_ pub : UInt64) : SolanaM Unit := do
  if at_ == 0 then return ()
  if (← legRawMag tData mid) == 0 then return ()
  if pub == 1 then
    pythOn s at_
    return ()
  if (← loadU8 s SeatOff.state) == 0 then
    storeU64 s SeatOff.askQty 0
    storeU64 s SeatOff.askWorst 0
    storeU64 s SeatOff.askSlot at_
  forceBeside s at_

/-- `base`, but at most `most` from the mark. `base` is on the side of the mark that is worse for the position, so nothing wraps. -/
@[noinline] def nearer (mark base most : UInt64) (buys : Bool) : SolanaM UInt64 := do
  if buys then return (if base - mark < most then base else mark + most)
  return (if mark - base < most then base else mark - most)

/-- A close by force is never further from the mark than `forcedMost`: whoever moves the token's price for some seconds would else take the winner's gain and
    margin. Nor further than the seat is worth (`payMost`), so it is not refused for want of money; while the market still owes the seat gains, Core
    refuses it (108) until those who owe them are settled, for the price must not be better for that. The owner's own wish has a worst price instead. `base`
    is on the side of the mark that is worse for the position. -/
@[noinline] def forcedNear (s mData tData : Ptr) (base qty : UInt64) (buys : Bool) : SolanaM UInt64 := do
  if (← loadU8 s SeatOff.state) != FORCED then return base
  let mark ← loadU64 mData MktOff.markPrice
  nearer mark base (← lowerOf (← forcedMost mData mark) (← payMost mData tData qty true)) buys

/-- 1 if the wish's worst price stops nothing: for the owner's part of a forced close `withOwn` has looked at it, and the pool's part goes whatever it says. -/
@[noinline] def wishFits (s : Ptr) (px : UInt64) (buys : Bool) : SolanaM UInt64 := do
  if (← loadU8 s SeatOff.state) == FORCED then return 1
  askFits s px buys

/-- A wish that stood beside a close by the pool, or was there when the wallet changed a key, waits while its price is further from the mark than such a close
    may be: nobody agreed to more, and it does not end for a limit that its owner did not set. They can drop it after `ASK_LIFE` s. -/
@[noinline] def nearOnly (s mData : Ptr) (px : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) == FORCED then return ()
  if (← loadU8 s SeatOff.askLate) == 0 then return ()
  let mark ← loadU64 mData MktOff.markPrice
  SolanaM.require ((← apartBy px mark) <= (← forcedMost mData mark)) OErr.notYet

/-- Op 16 `SettleClose` `[rcfg(W), percProg, dex, mkt(W), lp(W), rcPda, pfl(W), seat(W), rec(W), relayCfg, price]` (anybody). It fills the wish at the worse of
    mark and price (`forcedNear`), without a fee, or ends it: there is no position any more, the worst price is missed, or the pool would have to take over contracts
    at a price that Core refuses. Ending it is free. Refresh as for FastFill. Data `[16]`, or `[16, 1]`: of a close by the pool only the pool's part. -/
def handleSettleClose (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let pfl      ← AccountView.nextCursor rcPda
  let seat     ← AccountView.nextCursor pfl
  let rec      ← AccountView.nextCursor seat
  let relay    ← AccountView.nextCursor rec
  let price    ← AccountView.nextCursor relay
  checkFillAccounts rcfg percProg dex mkt lp rcPda pfl seat rec progId
  nonDup price
  let s := AccountView.dataPtr seat
  SolanaM.require ((← loadU8 s SeatOff.state) != 0) OErr.busy
  checkRelay mkt relay
  let rl := AccountView.dataPtr relay
  let (now, ts) ← FeedRelay.getClock
  overAt (AccountView.dataPtr rcfg) s now ts
  let pools ← ownFirst s ix.ptr ix.len rl price
  let q ← stackAlloc 16
  askPrice s rl price now ts q
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let rData := AccountView.dataPtr rec
  let mid ← loadU64 cData CfgOff.marketId
  let t ← stackAlloc 32
  storeU64 t 0 mData
  storeU64 t 8 tData
  storeU64 t 16 lpData
  storeU64 t 24 rData
  let long ← legLong tData mid
  let have_ ← sideWorth mData long (← legRawMag tData mid)
  let part ← askNow s t mid
  let want ← if (← partOnly s ix.ptr ix.len rl price) == 1 then pure part else withOwn s t q now part have_
  if want == 0 then endFill s 3 0 0 have_
  else
    let flags : UInt64 := if long then 2 else 3
    let sim ← stackAlloc 256
    let _ ← fillPre cData mData lpData tData rData sim want flags now
    let qty ← loadU64 sim Sim.qty
    let px ← forcedNear s mData tData (baseU (← loadU64 mData MktOff.markPrice) (← loadU64 q 0) (← loadU64 q 8) (!long)) qty (!long)
    let ours ← poolSide mData tData lpData mid
    if (← wishFits s px (!long)) == 0 then endAsk s 3 px qty
    else
      nearOnly s mData px
      if (← closeFits mData ours px qty (!long)) == 0 then endAsk s 3 px qty
      else
        endFill s 2 px qty have_
        cpiSeatTrade percProg dex mkt pfl seat lp rcPda (!long) 1 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
        fillPost cData mData lpData tData rData sim now
  forceOn s tData mid pools (← onPublic cData)

/-- When a wish may end unfilled: the owner's after `ASK_LIFE` s; a forced one not before the last slot in which it could be filled. -/
@[noinline] def mayDrop (s : Ptr) (now ts : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) == FORCED then
    SolanaM.require (now > (← loadU64 s SeatOff.askSlot) + PUSH_LIFE) OErr.notYet
  else
    SolanaM.require (ts > (← loadU64 s SeatOff.askTime) + ASK_LIFE) OErr.notYet

/-- Op 17 `DropClose` `[seat(W), rcfg, wallet or trading key(S)]`: the wish was not filled in its time (`mayDrop`). Free of charge.
    While the pool closes the seat only the owner's part ends, as early as their own wish would. -/
def handleDropClose (input : Ptr) : SolanaM Unit := do
  let (n, seat, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 3) Err.invalidInstructionData
  let rcfg ← AccountView.nextCursor seat
  let who  ← AccountView.nextCursor rcfg
  nonDup seat; nonDup rcfg; nonDup who
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  let (now, ts) ← FeedRelay.getClock
  mayTrade s (AccountView.keyPtr who) now
  SolanaM.require ((← loadU8 s SeatOff.state) != 0) OErr.busy
  let pub ← onPublic (AccountView.dataPtr rcfg)
  forceOver s now ts pub
  if (← stillForced s now) == 1 then
    SolanaM.require ((← loadU64 s SeatOff.askQty) != 0) OErr.notYet
    SolanaM.require (ts > (← loadU64 s SeatOff.askTime) + ASK_LIFE) OErr.notYet
    noWish s pub
  else
    mayDrop s now ts
    endAsk s 4 0 0

/-! ### A pool that loses too much closes the winners -/

/-- What the pool has, with the gains that the market still owes it, settled or not. `freshEquity` leaves them out, which is right for how much may be
    opened. Here it would close winners of a pool that has lost little: whoever settles the pool at the worst price and not after it came back, or not the
    losers, would make it look poorer than it is. -/
@[noinline] def poolWorth (mData lpData mid : UInt64) : SolanaM UInt64 := do
  let st ← stackAlloc 24
  settledNow mData lpData mid st
  loadU64 st 8

/-- A pool that lost more than a fifth of what it still has, or whose own position is worth more than half of it. Not in a wind-down: no price moves there. -/
@[noinline] def lostTooMuch (cData mData lpData : Ptr) (mid : UInt64) : SolanaM UInt64 := do
  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return 0
  if (← hasBook cData mData) == 0 then return 0
  let eq ← poolWorth mData lpData mid
  if eq / LOSS_STOP < (← loadU64 cData CfgOff.bookLossAt) then return 1
  let worth ← OldKernels.mulDiv64CeilSat (← legPosMag lpData mData mid) (← loadU64 mData MktOff.markPrice) POS_SCALE
  if eq / POOL_SHARE < worth then return 1
  return 0

/-- A forced close that can still be filled stays. The owner's own wish does not count: he could drop it, or ask for a price that never comes. -/
@[noinline] def noLiveForce (s : Ptr) (now : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) != FORCED then return ()
  SolanaM.require (now > (← loadU64 s SeatOff.askSlot) + PUSH_LIFE) OErr.busy

/-- The seat is the pool's to close from now on, at a price made `PUSH_DELAY` slots after now, or `ASK_DELAY` s on a public feed. An own wish that can still be filled stays, with its size, its
    worst price and its own slot (`forceBeside`), and does not wait for that price (`ownFirst`). Two clocks: with the slot of the wish for both the owner could
    keep one at a price that never comes, and be closed at a price that everybody knows as soon as the pool has to; with the new slot for both a stranger could
    put the wish off for ever. A wish that is over does not come back. No number is used: closes on their way still go. -/
@[noinline] def takeOver (s : Ptr) (now ts pub : UInt64) : SolanaM Unit := do
  if (← loadU8 s SeatOff.state) == ASKED then
    if (← ownLives s now ts pub) == 1 then
      if pub == 1 then besidePyth s now ts else forceBeside s now
      return ()
  startAsk s 0 0 now ts
  storeU8 s SeatOff.state FORCED
  log64 EVT_ASK 5 0 0 ts

/-- The last steps of op 21. By themselves, as the compiler's certifier wants them. -/
@[noinline] def winnerNow (cData s : Ptr) (now ts : UInt64) : SolanaM Unit := do
  let pub ← onPublic cData
  forceOver s now ts pub
  noLiveForce s now
  takeOver s now ts pub

/-- Op 21 `CloseWinner` `[rcfg(W), mkt, lp, seat(W), pfl, rec(W)]` (anybody), data `[21]`: the pool of a user's market lost more than a fifth of what it has
    left (`bookLoss`) or holds too much of the market (`POOL_SHARE`), and this seat has a position against it that was opened here. It is closed, up to
    what the pool holds, as if its owner had asked for it at any price: SettleClose fills it at the next price that our pushers agree on or at the mark,
    whichever is worse for the position, but at most 10 % from the mark (`forcedNear`), without a fee. The gain up to there is the owner's. They cannot drop it
    while it can be filled, but what they asked for themselves stays and goes with it (`withOwn`), and they can still ask (`askOwn`). -/
def handleCloseWinner (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 6) Err.invalidInstructionData
  let mkt  ← AccountView.nextCursor rcfg
  let lp   ← AccountView.nextCursor mkt
  let seat ← AccountView.nextCursor lp
  let pfl  ← AccountView.nextCursor seat
  let rec  ← AccountView.nextCursor pfl
  nonDup rcfg; nonDup mkt; nonDup lp
  checkCfg rcfg progId
  let cData := AccountView.dataPtr rcfg
  checkOrders cData
  checkBoundMkt mkt cData
  checkLp lp cData
  checkSeatAccounts rcfg pfl seat rec progId
  let s := AccountView.dataPtr seat
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let mid ← loadU64 cData CfgOff.marketId
  let (now, ts) ← FeedRelay.getClock
  let eq ← freshEquity mData lpData mid
  bookLoss cData mData eq (← legPosMag lpData mData mid) (← legLong lpData mid) now
  SolanaM.require ((← lostTooMuch cData mData lpData mid) == 1) OErr.calm
  SolanaM.require ((← againstPool (AccountView.dataPtr pfl) lpData mid) == 1) OErr.calm
  SolanaM.require ((← clampRec (AccountView.dataPtr rec) (AccountView.dataPtr pfl) mid) != 0) OErr.calm
  winnerNow cData s now ts

@[noinline] def oneIf (b : Bool) : SolanaM UInt8 := do
  if b then return 1
  return 0

@[noinline] def putRec (cData rData : Ptr) (isLong : Bool) (mag : UInt64) : SolanaM Unit := do
  updateAgg cData ((← loadU8 rData RecOff.isLong) == 1) (← loadU64 rData RecOff.mag) isLong mag
  storeU8  rData RecOff.isLong (← oneIf (isLong && mag != 0))
  storeU64 rData RecOff.mag mag

/-! ### Seats whose margin is too small, several in one transaction

Core leaves such a position to whoever takes it over with money of their own (Op 15). A seat needs nobody: the other side is the pool, and this program signs
for both. On a user's market this also keeps all that the pool can owe in seats, where `CloseWinner` reaches it, so the pool takes contracts over if it must
(`carries`). So whoever holds what: once the pool has lost a fifth of what it has left, or its own position is worth more than half of its money, every
position against it can be closed, and it loses no more than the price moves until that lands. And no side is worth more than that half (op 23), so nobody
can put more on the pool at once. Somebody has to send the ops in time; anybody may.

A seat with enough margin is left out and does not refuse the transaction, so nobody can protect the others with a gift to one of them. -/

/-- What `qty` contracts win on the way from the mark to the source's price (`q`: lowest, highest; the worse end counts), rounded up. A loss is 0. -/
@[noinline] def aheadBy (mData q : Ptr) (qty : UInt64) (long : Bool) : SolanaM UInt64 := do
  let mark ← loadU64 mData MktOff.markPrice
  let lo ← loadU64 q 0
  let hi ← loadU64 q 8
  let d ← overOr0 (if long then lo else mark) (if long then mark else hi)
  OldKernels.mulDiv64CeilSat qty d POS_SCALE

/-- The margin at which a seat is closed. On a user's market it is a quarter of the way from the maintenance margin to the opening margin above Core's: under
    Core's line anybody may take the position over into an account that is no seat, and `CloseWinner` would not reach it there. The mark needs about 30
    slots from this line to Core's (`PushFeed.limitU`: a 1500th a slot), and nothing else can bring a seat between the two: opening and taking money out
    leave the opening margin. -/
@[noinline] def lineBps (cData mData : Ptr) : SolanaM UInt64 := do
  let mm ← loadU64 mData MktOff.mmBps
  if (← hasBook cData mData) == 0 then return mm
  return mm + (← overOr0 (← loadU64 mData MktOff.imBps) mm) / 4

/-- 1 if the money and the gains of a seat do not reach the margin `line` of its position, at the mark and at the source's price as well: the mark follows a
    jump slowly, and nobody loses a position for a price that is over. On a user's market (the line is above Core's) the source counts only while the
    seat has Core's maintenance margin at the mark: whoever lifts the token's price for a moment before every call would else keep a seat open until it
    is broke and the buffer pays. `st`: from `settledNow`. -/
@[noinline] def isUnder (mData tData st q : Ptr) (line : UInt64) : SolanaM UInt64 := do
  let mid ← loadU64 mData MktOff.marketId
  let long ← legLong tData mid
  let qty ← legPosMag tData mData mid
  let mark ← loadU64 mData MktOff.markPrice
  let mm ← loadU64 mData MktOff.mmBps
  if mm < line then
    if (← overOr0 (← loadU64 st 8) (← loadU64 st 16)) < (← sideMarginAdl mData long qty mark mm) then return 1
  let need ← sideMarginAdl mData long qty mark line
  let all := satAdd (← loadU64 st 8) (← aheadBy mData q qty long)
  if need <= (← overOr0 all (← loadU64 st 16)) then return 0
  return 1

/-- The mark less Core's liquidation fee or the source's price (`q`: lowest, highest), whichever is worse for the position. -/
@[noinline] def underBase (mData q : Ptr) (buys : Bool) : SolanaM UInt64 := do
  let px ← feePx (← loadU64 mData MktOff.markPrice) (← loadU64 mData MktOff.liqFeeBps) buys
  return baseU px (← loadU64 q 0) (← loadU64 q 8) buys

/-- The price at which such a position is closed: `underBase`, but never further from the mark than its money `can` pays for. So a jump that the mark has not
    followed yet is his loss, as in every other close, not the pool's. -/
@[noinline] def underNear (mData q : Ptr) (can qty : UInt64) (buys : Bool) : SolanaM UInt64 := do
  let most ← perOne can qty
  let base ← underBase mData q buys
  nearer (← loadU64 mData MktOff.markPrice) base most buys

/-- The same as a price that Core takes: from 1 to `MAX_PRICE`. -/
@[noinline] def underPx (mData q : Ptr) (can qty : UInt64) (buys : Bool) : SolanaM UInt64 := do
  let top ← lowerOf MAX_PRICE (← underNear mData q can qty buys)
  if top == 0 then return 1
  return top

/-- Core Op 12 on a seat's portfolio. -/
@[noinline] def cpiCloseBroke (percProg dex pfl mkt : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 264
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8 data 0 12
  writeMeta metas        dex 0 0
  writeMeta (metas + 16) pfl 1 0
  writeMeta (metas + 32) mkt 1 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) mkt
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-- The seat's position is gone: orders signed for it are used up, resting ones too, and a wish to close ends. -/
@[noinline] def endUnder (s : Ptr) (how px qty : UInt64) : SolanaM Unit := do
  storeU8 s SeatOff.state 0
  storeU8 s SeatOff.askLate 0
  nextSeq s
  restCancel s 0xFFFFFFFFFFFFFFFF
  log64 EVT_UNDER how px qty (← loadU64 s SeatOff.pfl)

/-! The accounts of the pool are in a table `c`: percProg, dex, mkt, lp, rcPda, rcfg, then the slot of now, then the lowest and the highest price of the
    source. Those of one seat are in `t`: its portfolio, the seat, the record. The compiler takes at most five parameters without copying the function. -/

/-- A seat that owes more than it has. The pool looks at its book first, because Core may cut its position. -/
@[noinline] def closeBroke (c t : Ptr) (qty : UInt64) : SolanaM Unit := do
  let percProg : AccountView := ← loadU64 c 0
  let dex : AccountView := ← loadU64 c 8
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let seat : AccountView := ← loadU64 t 8
  let rec_ : AccountView := ← loadU64 t 16
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let sim ← stackAlloc 256
  storeU64 sim Sim.mid (← loadU64 cData CfgOff.marketId)
  tradePreLegs mData (AccountView.dataPtr pfl) lpData sim
  lookFirst cData mData lpData sim (← loadU64 c 48)
  cpiCloseBroke percProg dex pfl mkt
  putRec cData (AccountView.dataPtr rec_) false 0
  endUnder (AccountView.dataPtr seat) 2 0 qty

/-- A seat that can still pay: closed whole against the pool, if the record covers it. `can`: the money that the price may cost it. -/
@[noinline] def closeThin (c t : Ptr) (can qty : UInt64) : SolanaM Unit := do
  let percProg : AccountView := ← loadU64 c 0
  let dex : AccountView := ← loadU64 c 8
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcPda : AccountView := ← loadU64 c 32
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let seat : AccountView := ← loadU64 t 8
  let rec_ : AccountView := ← loadU64 t 16
  let now ← loadU64 c 48
  let cData := AccountView.dataPtr rcfg
  let mData := AccountView.dataPtr mkt
  let lpData := AccountView.dataPtr lp
  let tData := AccountView.dataPtr pfl
  let rData := AccountView.dataPtr rec_
  let long ← legLong tData (← loadU64 cData CfgOff.marketId)
  let flags : UInt64 := if long then 2 else 3
  let sim ← stackAlloc 256
  let exitQ ← fillPre cData mData lpData tData rData sim qty flags now
  if exitQ == 1 then
    let px ← underPx mData (c + 56) can qty (!long)
    cpiSeatTrade percProg dex mkt pfl seat lp rcPda (!long) 1 qty px (AccountView.keyPtr rcfg) (← loadU8 cData CfgOff.bump)
    fillPost cData mData lpData tData rData sim now
    endUnder (AccountView.dataPtr seat) 1 px qty

/-- One seat: closed if it is under its margin, otherwise nothing. -/
@[noinline] def closeOne (c t : Ptr) : SolanaM Unit := do
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcfg : AccountView := ← loadU64 c 40
  let pfl : AccountView := ← loadU64 t 0
  let mData := AccountView.dataPtr mkt
  let tData := AccountView.dataPtr pfl
  let lpData := AccountView.dataPtr lp
  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return () -- the one before has ended the market
  let mid ← loadU64 (AccountView.dataPtr rcfg) CfgOff.marketId
  let qty ← sideWorth mData (← legLong tData mid) (← legRawMag tData mid)
  if qty == 0 then return ()
  let st ← stackAlloc 24
  settledNow mData tData mid st
  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty -- whatever the source says: Core lets anybody do this, but would leave the record
  if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()
  let ours ← poolSide mData tData lpData mid
  if qty <= ours then closeThin c t (← loadU64 st 0) qty
  else
    -- the pool has to take contracts over: only on a user's market, inside Core's band, and if it can carry them
    if (← hasBook (AccountView.dataPtr rcfg) mData) == 0 then return ()
    if (← carries mData lpData (← poolAfter mData lpData ours qty) qty (← legLong tData mid)) == 0 then return ()
    let most ← mulDiv64 (← bandOf mData (← loadU64 mData MktOff.markPrice)) qty POS_SCALE
    closeThin c t (← lowerOf most (← loadU64 st 0)) qty

/-- The next seat of the list after the account `prev`, checked; its three accounts go to `t + at_`. In line, eight times and not a loop: the compiler
    wants to know which account is written to. -/
@[inline] def noteSeat (prev rcfg : AccountView) (progId t : Ptr) (at_ : UInt64) : SolanaM AccountView := do
  let pfl  ← AccountView.nextCursor prev
  let seat ← AccountView.nextCursor pfl
  let rec_ ← AccountView.nextCursor seat
  checkSeatAccounts rcfg pfl seat rec_ progId
  storeU64 t at_ pfl
  storeU64 t (at_ + 8) seat
  storeU64 t (at_ + 16) rec_
  return rec_

/-! `closeK`: the first `K` seats of the table `t`, one after the other. -/
@[noinline] def close2 (c t : Ptr) : SolanaM Unit := do closeOne c t; closeOne c (t + 24)
@[noinline] def close3 (c t : Ptr) : SolanaM Unit := do close2 c t; closeOne c (t + 48)
@[noinline] def close4 (c t : Ptr) : SolanaM Unit := do close3 c t; closeOne c (t + 72)
@[noinline] def close5 (c t : Ptr) : SolanaM Unit := do close4 c t; closeOne c (t + 96)
@[noinline] def close6 (c t : Ptr) : SolanaM Unit := do close5 c t; closeOne c (t + 120)
@[noinline] def close7 (c t : Ptr) : SolanaM Unit := do close6 c t; closeOne c (t + 144)
@[noinline] def close8 (c t : Ptr) : SolanaM Unit := do close7 c t; closeOne c (t + 168)

/-- All seats are found before the first is closed: after a call to Core the compiler does not know any more where the next account starts. Then the
    chain for this many seats, because it does not know either that a place of the table was filled earlier. -/
@[noinline] def closeSeats (source rcfg : AccountView) (progId c : Ptr) (n : UInt64) : SolanaM Unit := do
  let t ← stackAlloc 192
  let r ← noteSeat source rcfg progId t 0
  if n < 14 then closeOne c t
  else
    let r ← noteSeat r rcfg progId t 24
    if n < 17 then close2 c t
    else
      let r ← noteSeat r rcfg progId t 48
      if n < 20 then close3 c t
      else
        let r ← noteSeat r rcfg progId t 72
        if n < 23 then close4 c t
        else
          let r ← noteSeat r rcfg progId t 96
          if n < 26 then close5 c t
          else
            let r ← noteSeat r rcfg progId t 120
            if n < 29 then close6 c t
            else
              let r ← noteSeat r rcfg progId t 144
              if n < 32 then close7 c t
              else
                let _ ← noteSeat r rcfg progId t 168
                close8 c t

/-! ### Two seats against each other (op 23)

A pool with as many longs as shorts holds nothing, so its book sees no loss however far the price runs. But when one side leaves, the pool takes its place at
the price of that moment, and a covered close has no limit of size: closing always works. So the limit is on what there is to take over. No side of a user's
market stays worth more than half of the pool's money (`POOL_SHARE`): what is above is closed against a seat of the other side, in one Core trade in which the
pool has no part. A side opens at a fifth of the pool at most, so this begins when the price has run to more than twice what it was. -/

/-- The contracts that the seats of one side hold. The sum of the records may be too high after Core closed a broke seat, so it counts at most what the side
    has without the pool. -/
@[noinline] def heldBy (cData mData lpData : Ptr) (long : Bool) : SolanaM UInt64 := do
  let recs ← sideWorth mData long (← loadU64 cData (if long then CfgOff.rcLong else CfgOff.rcShort))
  let oi ← loadU64 mData (if long then MktOff.oiLong else MktOff.oiShort)
  let mid ← loadU64 cData CfgOff.marketId
  if (← legLong lpData mid) == long then lowerOf recs (← overOr0 oi (← legPosMag lpData mData mid))
  else lowerOf recs oi

/-- The contracts by which the larger side is worth more than its part of the pool's money. -/
@[noinline] def sideOver (cData mData lpData : Ptr) : SolanaM UInt64 := do
  let eq ← poolWorth mData lpData (← loadU64 cData CfgOff.marketId)
  let most ← perOne (eq / POOL_SHARE) (← loadU64 mData MktOff.markPrice)
  let l ← overOr0 (← heldBy cData mData lpData true) most
  let s ← overOr0 (← heldBy cData mData lpData false) most
  if l < s then return s
  return l

/-- What a seat (its place in the table `t`) can give to such a close: what it holds on side `long` and was opened here. -/
@[noinline] def pairPart (mData t mid : UInt64) (long : Bool) : SolanaM UInt64 := do
  let pfl : AccountView := ← loadU64 t 0
  let rec_ : AccountView := ← loadU64 t 16
  let tData := AccountView.dataPtr pfl
  if (← legLong tData mid) != long then return 0
  sideWorth mData long (← clampRec (AccountView.dataPtr rec_) tData mid)

/-- The contracts that a long and a short seat close against each other now. -/
@[noinline] def pairQty (c t : Ptr) : SolanaM UInt64 := do
  let mkt : AccountView := ← loadU64 c 16
  let lp : AccountView := ← loadU64 c 24
  let rcfg : AccountView := ← loadU64 c 40
  let mData := AccountView.dataPtr mkt
  let cData := AccountView.dataPtr rcfg
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) OErr.calm
  SolanaM.require ((← hasBook cData mData) == 1) OErr.calm
  let mid ← loadU64 cData CfgOff.marketId
  let a ← pairPart mData t mid true
  let b ← pairPart mData (t + 24) mid false
  lowerOf (← sideOver cData mData (AccountView.dataPtr lp)) (← lowerOf a b)

/-- Their price: the source's, but at most `ORDER_GAP` from the mark. What one of them gets by it the other pays. So whoever pushes the token's price for a
    moment wins no more than that hundredth, and only on what is above the limit. `q`: the source's lowest and highest price. -/
@[noinline] def pairPx (mark lo hi : UInt64) : SolanaM UInt64 := do
  let most ← mulDiv64 mark ORDER_GAP BPS_DEN
  if mark < lo then nearer mark lo most true
  else if hi < mark then nearer mark hi most false
  else return mark

/-- The same, but never further from the mark than the money of the seat that pays goes (`payMost`): one that has nearly nothing left is closed at the mark, not
    refused. Without the gains that the market owes it: Core does not count them either until all that owe them are settled, and nobody has to do that first. -/
@[noinline] def pairNear (mData t mark base qty : UInt64) : SolanaM UInt64 := do
  if base < mark then
    let pfl : AccountView := ← loadU64 t 0
    nearer mark base (← payMost mData (AccountView.dataPtr pfl) qty false) false
  else
    let pfl : AccountView := ← loadU64 t 24
    nearer mark base (← payMost mData (AccountView.dataPtr pfl) qty false) true

/-- After the trade: the record is no more than the position that is left, and a wish to close ends with the last contract. The next number does not go up:
    else anybody could stop a close that is on its way with a close of one contract. -/
@[noinline] def pairDone (cData t mid px qty : UInt64) : SolanaM Unit := do
  let pfl : AccountView := ← loadU64 t 0
  let seat : AccountView := ← loadU64 t 8
  let rec_ : AccountView := ← loadU64 t 16
  let rData := AccountView.dataPtr rec_
  let tData := AccountView.dataPtr pfl
  putRec cData rData ((← loadU8 rData RecOff.isLong) == 1) (← clampRec rData tData mid)
  endIfFlat (AccountView.dataPtr seat) tData mid
  log64 EVT_UNDER 3 px qty (← loadU64 (AccountView.dataPtr seat) SeatOff.pfl)

/-- Op 23 `CloseTwo`, the accounts of op 22 with two seats, a long one and then a short one, data `[23]` (anybody). -/
@[noinline] def closeTwo (source rcfg : AccountView) (progId c : Ptr) (n : UInt64) : SolanaM Unit := do
  SolanaM.require (n == 14) Err.invalidInstructionData
  let t ← stackAlloc 48
  let r ← noteSeat source rcfg progId t 0
  let _ ← noteSeat r rcfg progId t 24
  let qty ← pairQty c t
  SolanaM.require (qty != 0) OErr.calm
  let mkt : AccountView := ← loadU64 c 16
  let mData := AccountView.dataPtr mkt
  let mark ← loadU64 mData MktOff.markPrice
  let px ← pairNear mData t mark (← pairPx mark (← loadU64 c 56) (← loadU64 c 64)) qty
  cpiPairTrade c t qty px
  let cData := AccountView.dataPtr rcfg
  let mid ← loadU64 cData CfgOff.marketId
  pairDone cData t mid px qty
  pairDone cData (t + 24) mid px qty

/-- Op 22 `CloseUnder` `[rcfg(W), percProg, dex, mkt(W), lp(W), rcPda, relayCfg, source, then n x (pfl(W), seat(W), rec(W))]`, data `[22]`, n = 1 to 8
    (anybody): closes the seats that do not reach the margin `lineBps` of their position, at the mark nor at the source's price, each whole and against
    the pool; Core Op 12 for those that owe more than they have. Left out without an error: enough margin, no position, a pool that could not carry the
    contracts; and on a market with a public feed a position of which the pool does not hold the other side. No Refresh is needed.
    Op 23 (`closeTwo`) begins the same way. -/
def handleCloseUnder (input : Ptr) : SolanaM Unit := do
  let (n, rcfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11) Err.invalidInstructionData
  SolanaM.require (n <= 32) Err.invalidInstructionData
  SolanaM.require ((n - 8) % 3 == 0) Err.invalidInstructionData
  let percProg ← AccountView.nextCursor rcfg
  let dex      ← AccountView.nextCursor percProg
  let mkt      ← AccountView.nextCursor dex
  let lp       ← AccountView.nextCursor mkt
  let rcPda    ← AccountView.nextCursor lp
  let relay    ← AccountView.nextCursor rcPda
  let source   ← AccountView.nextCursor relay
  checkPoolAccounts rcfg percProg dex mkt lp rcPda progId
  nonDup relay; nonDup source
  checkRelay mkt relay
  let mData := AccountView.dataPtr mkt
  let (now, ts) ← FeedRelay.getClock
  SolanaM.require (now <= satAdd (← loadU64 mData MktOff.lastOracleSlot) (← loadU64 mData MktOff.maxStaleness)) PErr.oracleStale
  let c ← stackAlloc 72
  storeU64 c 0 percProg
  storeU64 c 8 dex
  storeU64 c 16 mkt
  storeU64 c 24 lp
  storeU64 c 32 rcPda
  storeU64 c 40 rcfg
  storeU64 c 48 now
  sourceNow (AccountView.dataPtr relay) source now ts (c + 56) ((← loadU8 ix.ptr 0) == 22)
  if (← loadU8 ix.ptr 0) == 23 then closeTwo source rcfg progId c n
  else closeSeats source rcfg progId c n

/-- Core Op 19 `CloseAccount` `[pfl(W), owner = seat (S,W)]`. -/
@[noinline] def cpiSeatClose (percProg pfl seat : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 392
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU8 data 0 19
  writeMeta metas        pfl  1 0
  writeMeta (metas + 16) seat 1 1
  writeAccountInfo infos        pfl
  writeAccountInfo (infos + 56) seat
  writeInstruction buf (AccountView.keyPtr percProg) metas 2 data 1
  let signersArr ← seatSigner (buf + 192) (AccountView.dataPtr seat)
  let rc ← sysInvokeSignedC buf infos 2 signersArr 1
  SolanaM.require (rc == 0) rc

/-- The numbers that a seat opened now would begin with are all above the ones that this seat has used. So it cannot close in the slot in which it was
    opened: the next one would begin with the same numbers, and its orders could be filled once more. -/
@[noinline] def numbersOver (s : Ptr) : SolanaM Unit := do
  let first := (← OldKernels.getClockSlot) * 65536
  SolanaM.require ((← loadU64 s SeatOff.seq) < first) OErr.notYet
  SolanaM.require ((← checkedAdd64 (← loadU64 s SeatOff.restBase) 64) <= first ||| 0x8000000000000000) OErr.notYet

/-- Op 19 `CloseSeat` `[seat(W), rcfg, wallet(S,W), percProg, pfl(W)]`: Core Op 19 on the empty portfolio, then all lamports of both go to the wallet. -/
def handleCloseSeat (input : Ptr) : SolanaM Unit := do
  let (n, seat, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.invalidInstructionData
  let rcfg     ← AccountView.nextCursor seat
  let owner    ← AccountView.nextCursor rcfg
  let percProg ← AccountView.nextCursor owner
  let pfl      ← AccountView.nextCursor percProg
  nonDup seat; nonDup rcfg; nonDup owner; nonDup percProg; nonDup pfl
  checkCfg rcfg progId
  requireKeyEq (AccountView.keyPtr percProg) (AccountView.dataPtr rcfg + CfgOff.percProg) RErr.progMismatch
  checkSeat seat rcfg progId
  let s := AccountView.dataPtr seat
  byOwner s owner
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  requireState s 0
  requireKeyEq (s + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat
  numbersOver s
  cpiSeatClose percProg pfl seat
  let all ← AccountView.lamports seat
  let had ← AccountView.lamports owner
  AccountView.setLamports owner (← checkedAdd64 had all)
  AccountView.setLamports seat 0
  zeroWords s 0 (SeatOff.size >>> 3)

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 14 then handleFastFill input
  else if op == 10 then handlePrepareSeat input
  else if op == 11 then handleOpenSeat input
  else if op == 12 then handleSetKey input
  else if op == 13 then handleSeatWithdraw input
  else if op == 15 then handleAskClose input
  else if op == 16 then handleSettleClose input
  else if op == 17 then handleDropClose input
  else if op == 19 then handleCloseSeat input
  else if op == 20 then handleCancel input
  else if op == 21 then handleCloseWinner input
  else if op == 22 then handleCloseUnder input
  else if op == 23 then handleCloseUnder input
  else RiskController.dispatch input

/-- The entry point of the RiskController program. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.PoolOrders
