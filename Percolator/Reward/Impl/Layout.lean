import LeanSVM.Math
import Percolator.Layout

/-!
# Percolator.Reward.Impl.Layout

Constants, error codes, record byte offsets and the clock read of the Reward program.
-/
namespace Percolator.Reward

open LeanSVM
open Percolator

def MAGIC_REWARD    : UInt32 := 0x4D574552 -- "REWM"
def MAGIC_EPOCH     : UInt32 := 0x48435045 -- "EPCH"
def MAGIC_BID       : UInt32 := 0x52444942 -- "BIDR"
def TAG_REW_AUTH    : UInt32 := 0x6D776572 -- "rewm": owns the quote vault and the escrow
def TAG_REW_CLAIM   : UInt32 := 0x63776572 -- "rewc": the market pays it, it signs `Collect`'s call
def MAX_RATE_E6     : UInt64 := 1_000_000_000_000 -- 10^6 target-atoms per 1 quote-atom (at E6 scale)
def MAX_VIRT_BIDS   : UInt64 := 0x3FFFFFFFFFFFFFFF -- 2^62 - 1 (virtBids + totalBids never bricks StartEpoch)
def MIN_EPOCH_SLOTS : UInt64 := 32                -- >= 8x Solana K=4 leader window
def MAX_EPOCH_SLOTS : UInt64 := 216_000           -- ~24h at 400ms/slot
def EVT_EPOCH_START  : UInt64 := 41
def EVT_SUBMIT_BID   : UInt64 := 42
def EVT_SETTLE_EPOCH : UInt64 := 43
def EVT_CLAIM_QUOTE  : UInt64 := 44

namespace RErr
  def progMismatch   : UInt64 := 400
  def dexMismatch    : UInt64 := 401
  def mktMismatch    : UInt64 := 402
  def mintMismatch   : UInt64 := 403
  def sinkMismatch   : UInt64 := 404
  def epochActive    : UInt64 := 405
  def recipientBad   : UInt64 := 407
  def belowMinBatch  : UInt64 := 408
  def epochClosed    : UInt64 := 409
  def epochNotEnded  : UInt64 := 410
  def epochMismatch  : UInt64 := 411
  def vaultMismatch  : UInt64 := 413
  def notCollected   : UInt64 := 414 -- the market still owes this reward: `Collect` first
end RErr

/-! ### Exact Byte Offsets: `RewardCfg` (368B), `EpochState` (96B), `BidReceipt` (120B) -/

namespace RewOff
  def size              : UInt64 := 368
  def magic             : UInt64 := 0   -- u32 ("REWM")
  def pdaBump           : UInt64 := 4   -- u8
  def quoteDecimals     : UInt64 := 6   -- u8
  def targetDecimals    : UInt64 := 7   -- u8
  def percProg          : UInt64 := 8   -- Pubkey (32)
  def dex               : UInt64 := 40  -- Pubkey (32)
  def market            : UInt64 := 72  -- Pubkey (32)
  def quoteMint         : UInt64 := 104 -- Pubkey (32)
  def quoteVault        : UInt64 := 136 -- Pubkey (32)
  def targetMint        : UInt64 := 168 -- Pubkey (32)
  def targetEscrow      : UInt64 := 200 -- Pubkey (32)
  def targetTokProg     : UInt64 := 232 -- Pubkey (32)
  def activeEpochAcc    : UInt64 := 264 -- Pubkey (32)
  def epochSlots        : UInt64 := 296 -- u64
  def minBatchQuote     : UInt64 := 304 -- u64
  def reserveRateE6     : UInt64 := 312 -- u64
  def activeEpochId     : UInt64 := 320 -- u64
  def activeQuote       : UInt64 := 328 -- u64
  def unused            : UInt64 := 336 -- u64 (always 0)
  def pendingClaims     : UInt64 := 344 -- u64
  def marketId          : UInt64 := 352 -- u64 (Core Market.marketId bound at InitReward, reincarnation guard)
  def minRateE6         : UInt64 := 360 -- u64 (the lowest rate, chosen at InitReward)
end RewOff

namespace EpochOff
  def size         : UInt64 := 96
  def magic        : UInt64 := 0   -- u32 ("EPCH")
  def settled      : UInt64 := 4   -- u8 (0 = open, 1 = settled)
  def cfg          : UInt64 := 8   -- Pubkey (32)
  def epochId      : UInt64 := 40  -- u64
  def quotePot     : UInt64 := 48  -- u64 (Q_e)
  def virtBids     : UInt64 := 56  -- u64 (B_virt)
  def totalBids    : UInt64 := 64  -- u64 (B_e)
  def quotePaid    : UInt64 := 72  -- u64 (floor(Q_e * B_e / (B_e + B_virt)))
  def startSlot    : UInt64 := 80  -- u64
  def endSlot      : UInt64 := 88  -- u64
end EpochOff

namespace BidOff
  def size     : UInt64 := 120
  def magic    : UInt64 := 0   -- u32 ("BIDR", permanently stamped "DEAD" on auto-closing ClaimQuote!)
  def cfg      : UInt64 := 8   -- Pubkey (32)
  def epochAcc : UInt64 := 40  -- Pubkey (32)
  def bidder   : UInt64 := 72  -- Pubkey (32)
  def epochId  : UInt64 := 104 -- u64
  def amount   : UInt64 := 112 -- u64 (b_i)
end BidOff

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Saturating `u64` add (analytics counters only). -/
@[inline] def satAdd64 (a b : UInt64) : UInt64 :=
  let r := a + b
  if r < a then 0xFFFFFFFFFFFFFFFF else r

end Percolator.Reward
