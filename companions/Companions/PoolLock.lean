import LeanSVM
import Percolator.Layout
import Companions.PoolBook
import Companions.FeedRelay

/-!
# The creator's lock

A pool on a user's market is born locked: nothing leaves it by `LpWithdraw` (op 5) until `NOTICE_SECS` after the creator said so in public (`Notice`, op 24). From then on
nobody opens against it, and anybody may close any seat (op 22), so that the creator can take the rest. Rules, reasons and what it does not promise: docs/creator-lock.md.

The lock stands in the 32 bytes of the report key: such a pool has none, and no op but InitRisk and Notice writes there. A mark of 16 bytes says that it is there, and so does a bit of another byte,
`LOCK_BIT`. Both have to be there. The mark alone would not do: the launch's controller stored any 32 bytes as the report key of a pool on a public feed, so whoever made a pool before this program could write
the mark himself, with an end of his choice (council of 30 Dec, F1). The bit he could not: no program before this one ever wrote more than 3 into that byte.
-/
namespace Companions.RiskController

open LeanSVM
open Percolator

namespace LockOff
  def end_  : UInt64 := 200 -- chain time in seconds; `NEVER` until the notice
  def zero  : UInt64 := 208
  def markA : UInt64 := 216
  def markB : UInt64 := 224
end LockOff

/-- In the byte of the attested cap (`CfgOff.attMaxTier`), whose own values are 0 to 3: InitRisk of this program made the lock. InitRisk refuses a cap over 3, the launch's as well as this one's,
    and nothing else writes the byte. `liveTarget` reads the cap without the bit. -/
def LOCK_BIT : UInt8 := 0x80

theorem lock_in_report_key : LockOff.end_ = CfgOff.riskKey ∧ LockOff.end_ + 8 = LockOff.zero ∧ LockOff.zero + 8 = LockOff.markA ∧
    LockOff.markA + 8 = LockOff.markB ∧ LockOff.markB + 8 = CfgOff.marketId := by decide

def LOCK_A : UInt64 := 0x31765F4B434F4C50 -- "PLOCK_v1"
def LOCK_B : UInt64 := 0xD3A97C1E5B60F284 -- no meaning: a key that ends in these 16 bytes would have to be looked for on purpose
def NEVER  : UInt64 := 0xFFFFFFFFFFFFFFFF
/-- 7 days. -/
def NOTICE_SECS : UInt64 := 604800

namespace LkErr
  def locked    : UInt64 := 1056 -- LpWithdraw: the pool is locked, and its end has not come
  def ended     : UInt64 := 1057 -- an order that would open or turn a position: the pool's end has come
  def noNotice  : UInt64 := 1058 -- Notice: this pool has no lock, or notice was given already
end LkErr
def EVT_NOTICE : UInt64 := 173 -- [173, the end in chain seconds, 0, 0, 0]

/-- 1 if the 32 bytes at `key` carry the lock's mark. -/
@[noinline] def lockMark (key : Ptr) : SolanaM UInt64 := do
  if (← loadU64 key 16) != LOCK_A then return 0
  if (← loadU64 key 24) != LOCK_B then return 0
  return 1

/-- 1 if this pool was born locked. -/
@[noinline] def bornLocked (cData : Ptr) : SolanaM UInt64 := do
  if (← loadU8 cData CfgOff.attMaxTier) < LOCK_BIT then return 0
  lockMark (cData + LockOff.end_)

/-- 1 from the end of a locked pool on, at chain time `ts`. A pool without a lock has no end. -/
@[noinline] def pastEnd (cData ts : UInt64) : SolanaM UInt64 := do
  if (← bornLocked cData) == 0 then return 0
  let e ← loadU64 cData LockOff.end_
  if e == NEVER then return 0
  if ts < e then return 0
  return 1

/-- Before anything leaves the pool. It asks nothing about the market: a deleted one was the way round the lock's second version. -/
@[noinline] def lockGate (cData : Ptr) : SolanaM Unit := do
  if (← bornLocked cData) == 0 then return ()
  let (_, ts) ← FeedRelay.getClock
  SolanaM.require ((← pastEnd cData ts) == 1) LkErr.locked

/-- After a fill, whose `opening` is what it added to the seat's position on the side where that stands now: 0 from the end on. A close reads nothing here. -/
@[noinline] def openEnded (cData opening : UInt64) : SolanaM Unit := do
  if opening == 0 then return ()
  if (← bornLocked cData) == 0 then return ()
  let (_, ts) ← FeedRelay.getClock
  SolanaM.require ((← pastEnd cData ts) == 0) LkErr.ended

/-- The birth of a lock, the last thing that InitRisk writes: every new pool on a market of a user. -/
@[noinline] def initLock (mData cData : Ptr) : SolanaM Unit := do
  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return ()
  storeU8 cData CfgOff.attMaxTier ((← loadU8 cData CfgOff.attMaxTier) ||| LOCK_BIT)
  storeU64 cData LockOff.end_ NEVER
  storeU64 cData LockOff.zero 0
  storeU64 cData LockOff.markA LOCK_A
  storeU64 cData LockOff.markB LOCK_B

/-- The end of a locked pool that has none yet. -/
@[noinline] def setEnd (cData ts : UInt64) : SolanaM Unit := do
  SolanaM.require ((← bornLocked cData) == 1) LkErr.noNotice
  SolanaM.require ((← loadU64 cData LockOff.end_) == NEVER) LkErr.noNotice
  storeU64 cData LockOff.end_ (← checkedAdd64 ts NOTICE_SECS)

end Companions.RiskController
