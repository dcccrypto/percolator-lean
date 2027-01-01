import LeanSVM.Verify.TypedRecordForm
import Percolator.Layout

/-!
# The accounts of Core

What the bytes of a DEX, a market and a portfolio mean. Every program reads these accounts through this file. `reserved`
names bytes with no meaning that share a stored word with a narrow field, so a store of that word has to say what they
become.
-/
set_option autoImplicit false

namespace Percolator.Rec

open LeanSVM

/-- One DEX. No trade and no refresh changes it, so markets can run in parallel. `closed` is not 0 in a closed DEX: a
new portfolio there needs the signature of the DEX's own key (`Core/Audit/ClosedDex.lean`). -/
svm_struct Dex marker "PDEX" error Percolator.PErr.invalidMagic where
  | vaultBump       : u8     @ 4
  | decimals        : u8     @ 5
  | allowFreeze     : u8     @ 6
  | closed          : u8     @ 7
  | quoteMint       : pubkey @ 8
  | vaultPda        : pubkey @ 40
  | nextMarketId    : u64    @ 72

/-- One market: who may do what, the rules, the price, both sides, the money. The last four words are the slot of the
trade that set the premium, the funding owed and not yet charged (`Core/Audit/Funding.lean`), the slot in which the
wind-down started, 0 before it, and the share of the open positions' value that the bankruptcy buffer's key cannot take
out. -/
svm_struct Market marker "MKTP" error Percolator.PErr.invalidMagic where
  | status          : u8     @ 4
  | reserved        : u8     @ 5
  | maxFrontBps     : u16    @ 6
  | marketId        : u64    @ 8
  | dex             : pubkey @ 16
  | oracleAuth      : pubkey @ 48
  | rewardRecipient : pubkey @ 80
  | crossMarginBufferAuth   : pubkey @ 112
  | bankruptcyBufferAuth      : pubkey @ 144
  | rentTo          : pubkey @ 176
  | imBps           : u64    @ 208
  | mmBps           : u64    @ 216
  | liqFeeBps       : u64    @ 224
  | tradeFeeBps     : u64    @ 232
  | maxMoveBps      : u64    @ 240
  | maxOi           : u64    @ 248
  | minMm           : u64    @ 256
  | maxStaleness    : u64    @ 264
  | fundingCfg      : u64    @ 272
  | markPrice       : u64    @ 280
  | lastOracleSlot  : u64    @ 288
  | premiumEwma     : u64    @ 296
  | kLong           : u64    @ 304
  | kShort          : u64    @ 312
  | oiLong          : u64    @ 320
  | oiShort         : u64    @ 328
  | rawBasisLong    : u64    @ 336
  | rawBasisShort   : u64    @ 344
  | activeLegs      : u64    @ 352
  | realizedPool    : u64    @ 360
  | crossMarginBuffer       : u64    @ 368
  | totalPosPnl     : u64    @ 376
  | crossMarginLent      : u64    @ 384
  | bankruptcyBuffer          : u64    @ 392
  | rewardAccrued   : u64    @ 400
  | resolvedNum     : u64    @ 408
  | resolvedDen     : u64    @ 416
  | remLong         : u64    @ 424
  | remShort        : u64    @ 432
  | premiumSlot     : u64    @ 440
  | fundingOwed     : u64    @ 448
  | windDownSlot    : u64    @ 456
  | minBankruptcyBufferBps    : u64    @ 464

/-- The header of a portfolio. The places for positions follow it. `bankrupt` is 1 once Op 12 closed a
    position; money that the owner moves clears it. -/
svm_struct Portfolio marker "PFLO" error Percolator.PErr.invalidMagic where
  | bankrupt        : u32    @ 4
  | dex             : pubkey @ 8
  | owner           : pubkey @ 40
  | matcherCtx      : pubkey @ 72
  | capital         : u64    @ 104
  | totalLockedMm   : u64    @ 112
  | totalMm         : u64    @ 120
  | totalIm         : u64    @ 128

/-- The first word of a portfolio: its marker, then `bankrupt`. -/
@[inline] def Portfolio.cleanWord : UInt64 := Portfolio.marker.toUInt64
@[inline] def Portfolio.bankruptWord : UInt64 := Portfolio.cleanWord ||| ((1 : UInt64) <<< 32)

/-- One position. -/
svm_struct Leg unmarked where
  | active          : u8     @ 0
  | side            : u8     @ 1
  | reserved        : u16    @ 2
  | reserved2       : u32    @ 4
  | marketId        : u64    @ 8
  | market          : pubkey @ 16
  | rawBasis        : u64    @ 48
  | entryK          : u64    @ 56
  | posPnl          : u64    @ 64
  | cachedMm        : u64    @ 72
  | cachedIm        : u64    @ 80
  | lockedMm        : u64    @ 88

/-- Where place `j` of a portfolio starts. -/
@[inline] def Portfolio.placeOff (j : UInt64) : UInt64 := Portfolio.size + Leg.size * j

/-- The size of a portfolio account: the header and all places. -/
@[reducible] def Portfolio.accountSize : UInt64 := Portfolio.size + Leg.size * MAX_LEGS

end Percolator.Rec
