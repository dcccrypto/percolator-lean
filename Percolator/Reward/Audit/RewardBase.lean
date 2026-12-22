import Percolator.RewardModule
import Percolator.Layout
import LeanSVM.Svm.Decl

/-!
# Percolator.Reward.Audit.RewardBase

Shared execution helpers, account-field readers, and canonical transaction builders over the
REAL compiled `Percolator.RewardModule.dispatch` (`executeChainTxn c pid dispatch ms sg ix`).

ZERO forbidden imports (`Proofs/`, `Verify/`, `CPI`, or `QueryByte`).
-/
namespace Percolator.Reward.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule

/-! ### Execution Helpers & Account-Field Readers -/

abbrev runReward (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.RewardModule.dispatch ms sg ix

abbrev rewardOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.RewardModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev RewardLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0

abbrev RewardSplLive (c : Chain) (ms : List TxAccMeta) : Prop :=
  RewardLive c ms ∧
  ∀ k, metaIsWritable ms k = true → ∀ a, c.accts k = some a →
    a.owner = splTokenProgId → a.data.size = 165 → a.splIsNative ≠ 0 → a.splAmount < a.lamports

abbrev rewMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d RewOff.magic.toNat
abbrev rewPdaBump (d : ByteArray) : UInt8 := byteArrayRead d RewOff.pdaBump.toNat
abbrev rewBurnMode (d : ByteArray) : UInt8 := byteArrayRead d RewOff.burnMode.toNat
abbrev rewPercProg (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.percProg.toNat
abbrev rewDex (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.dex.toNat
abbrev rewMarket (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.market.toNat
abbrev rewQuoteMint (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.quoteMint.toNat
abbrev rewQuoteVault (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.quoteVault.toNat
abbrev rewTargetMint (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetMint.toNat
abbrev rewTargetEscrow (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetEscrow.toNat
abbrev rewTargetTokProg (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.targetTokProg.toNat
abbrev rewActiveEpochAcc (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.activeEpochAcc.toNat
abbrev rewMinBatch (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.minBatchQuote.toNat
abbrev rewReserveRate (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.reserveRateE6.toNat
abbrev rewActiveEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.activeEpochId.toNat
abbrev rewActiveQuote (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.activeQuote.toNat
abbrev rewRolloverQuote (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.rolloverQuote.toNat
abbrev rewPendingClaims (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.pendingClaims.toNat
abbrev rewMarketId (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.marketId.toNat

abbrev epMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d EpochOff.magic.toNat
abbrev epSettled (d : ByteArray) : UInt8 := byteArrayRead d EpochOff.settled.toNat
abbrev epCfg (d : ByteArray) : Pubkey := byteArrayReadPubkey d EpochOff.cfg.toNat
abbrev epEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.epochId.toNat
abbrev epQuotePot (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.quotePot.toNat
abbrev epVirtBids (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.virtBids.toNat
abbrev epTotalBids (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.totalBids.toNat
abbrev epQuotePaid (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.quotePaid.toNat
abbrev epEndSlot (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.endSlot.toNat
abbrev epClaimedQuote (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.claimedQuote.toNat
abbrev epClaimedBids (d : ByteArray) : UInt64 := byteArrayReadU64 d EpochOff.claimedBids.toNat

abbrev bidMagic (d : ByteArray) : UInt32 := byteArrayReadU32 d BidOff.magic.toNat
abbrev bidCfg (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.cfg.toNat
abbrev bidEpochAcc (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.epochAcc.toNat
abbrev bidBidder (d : ByteArray) : Pubkey := byteArrayReadPubkey d BidOff.bidder.toNat
abbrev bidEpochId (d : ByteArray) : UInt64 := byteArrayReadU64 d BidOff.epochId.toNat
abbrev bidAmount (d : ByteArray) : UInt64 := byteArrayReadU64 d BidOff.amount.toNat

/-! ### Canonical Account Meta & Instruction Builders for Op 1, Op 3, Op 4 -/

def startEpochMetas (cfg epochAcc dex mkt rewAuthPda quoteMint dexVault quoteVault
    quoteTokProg percProg : Pubkey) : List TxAccMeta :=
  [⟨cfg, true⟩, ⟨epochAcc, true⟩, ⟨dex, true⟩, ⟨mkt, true⟩, ⟨rewAuthPda, false⟩,
   ⟨quoteMint, false⟩, ⟨dexVault, true⟩, ⟨quoteVault, true⟩, ⟨quoteTokProg, false⟩,
   ⟨percProg, false⟩]

def settleEpochMetas (cfg epochAcc rewAuthPda targetEscrow targetMint targetTokProg : Pubkey) :
    List TxAccMeta :=
  [⟨cfg, true⟩, ⟨epochAcc, true⟩, ⟨rewAuthPda, false⟩, ⟨targetEscrow, true⟩,
   ⟨targetMint, true⟩, ⟨targetTokProg, false⟩]

def claimQuoteMetas (cfg epochAcc bidReceipt bidder rewAuthPda quoteVault bidderQuoteTok
    quoteMint quoteTokProg : Pubkey) : List TxAccMeta :=
  [⟨cfg, true⟩, ⟨epochAcc, true⟩, ⟨bidReceipt, true⟩, ⟨bidder, true⟩, ⟨rewAuthPda, false⟩,
   ⟨quoteVault, true⟩, ⟨bidderQuoteTok, true⟩, ⟨quoteMint, false⟩, ⟨quoteTokProg, false⟩]

def startEpochIx : ByteArray := ⟨#[1]⟩
def settleEpochIx : ByteArray := ⟨#[3]⟩
def claimQuoteIx : ByteArray := ⟨#[4]⟩

end Percolator.Reward.Audit
