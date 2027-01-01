import Percolator.Reward.Impl.Layout
import LeanSVM.Verify.ConstructiveChainAuto

/-!
# The fields of the Reward records

What the promises call the fields of the config, the epoch and the bid receipt, read from the account data.
-/
namespace Percolator.Reward.Records
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward

abbrev rewMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d RewOff.magic.toNat
abbrev rewPercProg (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.percProg.toNat
abbrev rewDex (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.dex.toNat
abbrev rewMarket (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.market.toNat
abbrev rewQuoteMint (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.quoteMint.toNat
abbrev rewQuoteVault (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.quoteVault.toNat
abbrev rewEpochSlots (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.epochSlots.toNat
abbrev rewMinBatch (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.minBatchQuote.toNat
abbrev rewRate (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.reserveRateE6.toNat
abbrev rewActiveEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.activeEpochId.toNat
abbrev rewActiveQuote (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.activeQuote.toNat
abbrev rewPending (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.pendingClaims.toNat
abbrev rewMinRate (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.minRateE6.toNat
abbrev rewMarketId (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.marketId.toNat
abbrev rewTargetMint (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetMint.toNat
abbrev rewTargetEscrow (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetEscrow.toNat
abbrev rewTargetTokProg (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetTokProg.toNat
abbrev rewActiveEpochAcc (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.activeEpochAcc.toNat

abbrev epMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d EpochOff.magic.toNat
abbrev epSettled (d : ByteArray) : UInt8 := byteArrayRead d EpochOff.settled.toNat
abbrev epCfg (d : ByteArray) : Pubkey := byteArrayReadPubkey d EpochOff.cfg.toNat
abbrev epEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.epochId.toNat
abbrev epVirtBids (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.virtBids.toNat
abbrev epTotalBids (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.totalBids.toNat
abbrev epEndSlot (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.endSlot.toNat
abbrev epQuotePot (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.quotePot.toNat
abbrev epQuotePaid (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.quotePaid.toNat
abbrev epStartSlot (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.startSlot.toNat

abbrev bidMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d BidOff.magic.toNat
abbrev bidCfg (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.cfg.toNat
abbrev bidEpochAcc (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.epochAcc.toNat
abbrev bidBidder (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.bidder.toNat
abbrev bidEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d BidOff.epochId.toNat
abbrev bidAmount (d : ByteArray) : UInt64 := byteArrayReadU64 d BidOff.amount.toNat

end Percolator.Reward.Records
