import Percolator.Reward.Audit.Reward
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Reward.Abi.Reward

Canonical keys, serialized account fixtures, and executable `#guard` ABI cases directly
exercising REAL compiled `Percolator.RewardModule.entrypoint` (and `serializeTx` / `commitTx`)
on serialized Solana transactions across all 5 opcodes:
- Op 0 (`InitReward`): happy setup, unsigned rejection, wrong-PDA rejection, already-initialized
  rejection.
- Op 1 (`StartEpoch`): terminal-dust clear (`virtBids = 0`), overlapping active-epoch rejection.
- Op 2 (`SubmitBid`): happy bid (existing receipt + SPL transfer), unsigned / zero-amount rejection.
- Op 3 (`SettleEpoch`): empty-epoch settlement (rate halving + rollover), early / settled rejection.
- Op 4 (`ClaimQuote`): paying claim (receipt reaped, rent refunded, SPL debit/credit), final-claim
  non-zero dust sweep to `rolloverQuote`, unsigned / unsettled rejection.
-/
namespace Percolator.Reward.Abi

open LeanSVM LeanSVM.Verify Percolator Percolator.RewardModule Percolator.Reward.Audit

/-! ### Canonical Fixture Keys & Account Builders -/

abbrev rewPid : Pubkey := ⟨1, 2, 3, 4⟩
abbrev rewCfgKey : Pubkey := ⟨10, 11, 12, 13⟩
abbrev rewBump : UInt8 := 253
abbrev rewAuthKey : Pubkey :=
  ⟨10653506233550282813, 9284902548692422460, 9200712524847378019, 12734492362015448453⟩

abbrev rewEpochKey : Pubkey := ⟨20, 21, 22, 23⟩
abbrev rewReceiptKey : Pubkey := ⟨30, 31, 32, 33⟩
abbrev rewBidderKey : Pubkey := ⟨40, 41, 42, 43⟩
abbrev rewDexKey : Pubkey := ⟨50, 51, 52, 53⟩
abbrev rewMktKey : Pubkey := ⟨60, 61, 62, 63⟩
abbrev rewPercProgKey : Pubkey := ⟨70, 71, 72, 73⟩
abbrev rewAdminKey : Pubkey := ⟨80, 81, 82, 83⟩
abbrev rewQuoteMintKey : Pubkey := ⟨90, 91, 92, 93⟩
abbrev rewQuoteVaultKey : Pubkey := ⟨100, 101, 102, 103⟩
abbrev rewDexVaultKey : Pubkey := ⟨110, 111, 112, 113⟩
abbrev rewBidderQuoteTokKey : Pubkey := ⟨120, 121, 122, 123⟩
abbrev rewTargetMintKey : Pubkey := ⟨130, 131, 132, 133⟩
abbrev rewTargetEscrowKey : Pubkey := ⟨140, 141, 142, 143⟩
abbrev rewBidderTargetTokKey : Pubkey := ⟨150, 151, 152, 153⟩

def mkSplMintAcct (key : Pubkey) (dec : UInt8) : ChainAcct :=
  ⟨key, splTokenProgId, 1_000, ⟨⟨List.replicate 44 0 ++ [dec, 1] ++ List.replicate 36 0⟩⟩, false⟩

def mkSplTokAcct (key mint owner : Pubkey) (amt : UInt64) : ChainAcct :=
  ⟨key, splTokenProgId, 1_000, ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes owner ++
    u64ToLeBytes amt ++ List.replicate 36 0 ++ [1] ++ List.replicate 56 0⟩⟩, false⟩

def mkDexForReward : ChainAcct :=
  ⟨rewDexKey, rewPercProgKey, 1_000, ⟨⟨[0x50, 0x44, 0x45, 0x58, 2, 255, 6, 0] ++
    pubkeyToBytes rewQuoteMintKey ++ pubkeyToBytes rewDexVaultKey ++
    List.replicate 64 0⟩⟩, false⟩

def mkMktForReward (mktId : UInt64) (status : UInt8) (rewardAccrued : UInt64) : ChainAcct :=
  ⟨rewMktKey, rewPercProgKey, 1_000, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, status, 0, 0, 0] ++
    u64ToLeBytes mktId ++ pubkeyToBytes rewDexKey ++
    List.replicate 256 0 ++ u64ToLeBytes rewardAccrued ++
    pubkeyToBytes rewAuthKey ++ List.replicate 120 0⟩⟩, false⟩

def mkFreshCfgAcct : ChainAcct :=
  ⟨rewCfgKey, rewPid, 1_000, ⟨⟨List.replicate RewOff.size.toNat 0⟩⟩, false⟩

def mkRewardCfgAcct (activeEpochId activeQuote rolloverQuote pendingClaims
    minBatchQuote reserveRateE6 marketId : UInt64) : ChainAcct :=
  ⟨rewCfgKey, rewPid, 1_000, ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [rewBump, 0, 6, 6] ++
    pubkeyToBytes rewPercProgKey ++ pubkeyToBytes rewDexKey ++ pubkeyToBytes rewMktKey ++
    pubkeyToBytes rewQuoteMintKey ++ pubkeyToBytes rewQuoteVaultKey ++
    pubkeyToBytes rewTargetMintKey ++ pubkeyToBytes rewTargetEscrowKey ++
    pubkeyToBytes splTokenProgId ++ pubkeyToBytes Pubkey.zero ++
    pubkeyToBytes rewEpochKey ++ u64ToLeBytes 100 ++ u64ToLeBytes minBatchQuote ++
    u64ToLeBytes reserveRateE6 ++ u64ToLeBytes activeEpochId ++ u64ToLeBytes activeQuote ++
    u64ToLeBytes rolloverQuote ++ u64ToLeBytes pendingClaims ++
    u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes marketId⟩⟩, false⟩

def mkFreshEpochAcct : ChainAcct :=
  ⟨rewEpochKey, rewPid, 1_000, ⟨⟨List.replicate EpochOff.size.toNat 0⟩⟩, false⟩

def mkEpochAcct (settled : UInt8) (epochId quotePot virtBids totalBids quotePaid
    startSlot endSlot claimedQuote claimedBids : UInt64) : ChainAcct :=
  ⟨rewEpochKey, rewPid, 1_000, ⟨⟨u32ToLeBytes MAGIC_EPOCH ++ [settled, 0, 0, 0] ++
    pubkeyToBytes rewCfgKey ++ u64ToLeBytes epochId ++ u64ToLeBytes quotePot ++
    u64ToLeBytes virtBids ++ u64ToLeBytes totalBids ++ u64ToLeBytes quotePaid ++
    u64ToLeBytes startSlot ++ u64ToLeBytes endSlot ++
    u64ToLeBytes claimedQuote ++ u64ToLeBytes claimedBids⟩⟩, false⟩

def mkBidReceiptAcct (epochId amount : UInt64) (lamports : UInt64 := 5_000) : ChainAcct :=
  ⟨rewReceiptKey, rewPid, lamports, ⟨⟨u32ToLeBytes MAGIC_BID ++ [0, 0, 0, 0] ++
    pubkeyToBytes rewCfgKey ++ pubkeyToBytes rewEpochKey ++ pubkeyToBytes rewBidderKey ++
    u64ToLeBytes epochId ++ u64ToLeBytes amount⟩⟩, false⟩

def mkBidderAcct (lamports : UInt64 := 10_000) : ChainAcct :=
  ⟨rewBidderKey, Pubkey.zero, lamports, ByteArray.empty, false⟩

private def runEntry (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : UInt64 × Chain :=
  let (rc, post) := Percolator.RewardModule.entrypoint ACC_MEM_LO (serializeTx c ms sg ix rewPid)
  (rc, if rc == 0 then commitTx c ms sg post else c)

/-! ### Op 0 (`InitReward`) Real Entrypoint `#guard`s -/

def initRewardMetasAbi : List TxAccMeta :=
  [⟨rewCfgKey, true⟩, ⟨rewAdminKey, false⟩, ⟨rewPercProgKey, false⟩, ⟨rewDexKey, false⟩,
   ⟨rewMktKey, false⟩, ⟨rewAuthKey, false⟩, ⟨rewQuoteMintKey, false⟩,
   ⟨rewQuoteVaultKey, false⟩, ⟨splTokenProgId, false⟩, ⟨rewTargetMintKey, false⟩,
   ⟨rewTargetEscrowKey, false⟩, ⟨splTokenProgId, false⟩]

def initRewardIxAbi (bump burnMode : UInt8) (epSlots minBatch initRate : UInt64) : ByteArray :=
  ⟨⟨[0, bump, burnMode, 0] ++ u64ToLeBytes epSlots ++ u64ToLeBytes minBatch ++
    u64ToLeBytes initRate⟩⟩

def initRewardAccts : List ChainAcct :=
  [mkFreshCfgAcct, mkDexForReward, mkMktForReward 7 STATUS_ACTIVE 0,
   mkSplMintAcct rewQuoteMintKey 6, mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 0,
   mkSplMintAcct rewTargetMintKey 6, mkSplTokAcct rewTargetEscrowKey rewTargetMintKey rewAuthKey 0]

#guard
  let c := WitnessAuto.mkChain 1 initRewardAccts
  let ix := initRewardIxAbi rewBump 0 100 1_000 1_000_000
  let (rc, c') := runEntry c initRewardMetasAbi [rewCfgKey] ix
  match c'.accts rewCfgKey with
  | some a =>
    rc == 0 && rewMagic a.data == MAGIC_REWARD && rewPdaBump a.data == rewBump &&
      rewMarketId a.data == 7 && rewActiveQuote a.data == 0 && rewRolloverQuote a.data == 0
  | none => false

#guard
  let c := WitnessAuto.mkChain 1 initRewardAccts
  let ix := initRewardIxAbi rewBump 0 100 1_000 1_000_000
  (runEntry c initRewardMetasAbi [] ix).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 1 initRewardAccts
  let ix := initRewardIxAbi (rewBump + 1) 0 100 1_000 1_000_000
  (runEntry c initRewardMetasAbi [rewCfgKey] ix).1 == RErr.recipientBad

#guard
  let c := WitnessAuto.mkChain 1 (mkRewardCfgAcct 0 0 0 0 1_000 1_000_000 7 :: initRewardAccts.tail)
  let ix := initRewardIxAbi rewBump 0 100 1_000 1_000_000
  (runEntry c initRewardMetasAbi [rewCfgKey] ix).1 == Err.accountAlreadyInitialized

/-! ### Op 1 (`StartEpoch`) Real Entrypoint `#guard`s -/

def startEpochMetasAbi : List TxAccMeta :=
  startEpochMetas rewCfgKey rewEpochKey rewDexKey rewMktKey rewAuthKey rewQuoteMintKey
    rewDexVaultKey rewQuoteVaultKey splTokenProgId rewPercProgKey

def startEpochDustAccts (activeQ : UInt64 := 0) : List ChainAcct :=
  [mkRewardCfgAcct 0 activeQ 500 0 1_000 1_000_000 7,
   mkFreshEpochAcct,
   mkMktForReward 99 STATUS_RESOLVED 0,
   mkSplMintAcct rewQuoteMintKey 6,
   mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 500]

#guard
  let c := WitnessAuto.mkChain 50 (startEpochDustAccts 0)
  let (rc, c') := runEntry c startEpochMetasAbi [] startEpochIx
  match c'.accts rewCfgKey, c'.accts rewEpochKey with
  | some cfg, some ep =>
    rc == 0 && epMagic ep.data == MAGIC_EPOCH && epVirtBids ep.data == 0 &&
      epQuotePot ep.data == 500 && rewActiveQuote cfg.data == 500 &&
      rewRolloverQuote cfg.data == 0
  | _, _ => false

#guard
  let c := WitnessAuto.mkChain 50 (startEpochDustAccts 100)
  (runEntry c startEpochMetasAbi [] startEpochIx).1 == RErr.epochActive

/-! ### Op 2 (`SubmitBid`) Real Entrypoint `#guard`s -/

def submitBidMetasAbi : List TxAccMeta :=
  [⟨rewCfgKey, false⟩, ⟨rewEpochKey, true⟩, ⟨rewReceiptKey, true⟩, ⟨rewBidderKey, false⟩,
   ⟨rewBidderTargetTokKey, true⟩, ⟨rewTargetEscrowKey, true⟩, ⟨rewTargetMintKey, false⟩,
   ⟨splTokenProgId, false⟩]

def submitBidIxAbi (amt : UInt64) : ByteArray :=
  ⟨⟨[2] ++ u64ToLeBytes amt⟩⟩

def submitBidAccts : List ChainAcct :=
  [mkRewardCfgAcct 1 1_000 0 0 1_000 1_000_000 7,
   mkEpochAcct 0 1 1_000 1_000 200 0 50 150 0 0,
   mkBidReceiptAcct 1 200,
   mkSplTokAcct rewBidderTargetTokKey rewTargetMintKey rewBidderKey 500,
   mkSplTokAcct rewTargetEscrowKey rewTargetMintKey rewAuthKey 200,
   mkSplMintAcct rewTargetMintKey 6]

#guard
  let c := WitnessAuto.mkChain 60 submitBidAccts
  let (rc, c') := runEntry c submitBidMetasAbi [rewBidderKey] (submitBidIxAbi 300)
  match c'.accts rewEpochKey, c'.accts rewReceiptKey, c'.accts rewBidderTargetTokKey,
      c'.accts rewTargetEscrowKey with
  | some ep, some rec, some src, some esc =>
    rc == 0 && epTotalBids ep.data == 500 && bidAmount rec.data == 500 &&
      src.splAmount == 200 && esc.splAmount == 500
  | _, _, _, _ => false

#guard
  let c := WitnessAuto.mkChain 60 submitBidAccts
  (runEntry c submitBidMetasAbi [] (submitBidIxAbi 300)).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 60 submitBidAccts
  (runEntry c submitBidMetasAbi [rewBidderKey] (submitBidIxAbi 0)).1 == PErr.invalidParams

/-! ### Op 3 (`SettleEpoch`) Real Entrypoint `#guard`s -/

def settleEpochMetasAbi : List TxAccMeta :=
  settleEpochMetas rewCfgKey rewEpochKey rewAuthKey rewTargetEscrowKey rewTargetMintKey
    splTokenProgId

def settleEmptyAccts (settled : UInt8 := 0) : List ChainAcct :=
  [mkRewardCfgAcct 1 500 200 0 1_000 1_000_000 7,
   mkEpochAcct settled 1 500 500 0 0 50 150 0 0]

#guard
  let c := WitnessAuto.mkChain 150 (settleEmptyAccts 0)
  let (rc, c') := runEntry c settleEpochMetasAbi [] settleEpochIx
  match c'.accts rewCfgKey, c'.accts rewEpochKey with
  | some cfg, some ep =>
    rc == 0 && epSettled ep.data == 1 && epQuotePaid ep.data == 0 &&
      rewActiveQuote cfg.data == 0 && rewRolloverQuote cfg.data == 700 &&
      rewReserveRate cfg.data == 500_000
  | _, _ => false

#guard
  let c := WitnessAuto.mkChain 149 (settleEmptyAccts 0)
  (runEntry c settleEpochMetasAbi [] settleEpochIx).1 == RErr.epochNotEnded

#guard
  let c := WitnessAuto.mkChain 150 (settleEmptyAccts 1)
  (runEntry c settleEpochMetasAbi [] settleEpochIx).1 == RErr.epochClosed

/-! ### Op 4 (`ClaimQuote`) Real Entrypoint `#guard`s -/

def claimQuoteMetasAbi : List TxAccMeta :=
  claimQuoteMetas rewCfgKey rewEpochKey rewReceiptKey rewBidderKey rewAuthKey
    rewQuoteVaultKey rewBidderQuoteTokKey rewQuoteMintKey splTokenProgId

def claimQuoteAccts (settled : UInt8 := 1) : List ChainAcct :=
  [mkRewardCfgAcct 1 0 25 75 1_000 1_000_000 7,
   mkEpochAcct settled 1 100 10 30 75 50 150 0 0,
   mkBidReceiptAcct 1 30 5_000,
   mkBidderAcct 10_000,
   mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 100,
   mkSplTokAcct rewBidderQuoteTokKey rewQuoteMintKey rewBidderKey 0,
   mkSplMintAcct rewQuoteMintKey 6]

#guard
  let c := WitnessAuto.mkChain 160 (claimQuoteAccts 1)
  let (rc, c') := runEntry c claimQuoteMetasAbi [rewBidderKey] claimQuoteIx
  match c'.accts rewReceiptKey, c'.accts rewBidderKey, c'.accts rewCfgKey,
      c'.accts rewEpochKey, c'.accts rewQuoteVaultKey, c'.accts rewBidderQuoteTokKey with
  | none, some bid, some cfg, some ep, some v, some dst =>
    rc == 0 && bid.lamports == 15_000 && epClaimedBids ep.data == 30 &&
      epClaimedQuote ep.data == 75 && rewPendingClaims cfg.data == 0 &&
      v.splAmount == 25 && dst.splAmount == 75
  | _, _, _, _, _, _ => false

def claimQuoteDustAccts : List ChainAcct :=
  [mkRewardCfgAcct 1 0 25 38 1_000 1_000_000 7,
   mkEpochAcct 1 1 100 10 30 75 50 150 37 15,
   mkBidReceiptAcct 1 15 5_000,
   mkBidderAcct 10_000,
   mkSplTokAcct rewQuoteVaultKey rewQuoteMintKey rewAuthKey 63,
   mkSplTokAcct rewBidderQuoteTokKey rewQuoteMintKey rewBidderKey 0,
   mkSplMintAcct rewQuoteMintKey 6]

#guard
  let c := WitnessAuto.mkChain 160 claimQuoteDustAccts
  let (rc, c') := runEntry c claimQuoteMetasAbi [rewBidderKey] claimQuoteIx
  match c'.accts rewReceiptKey, c'.accts rewBidderKey, c'.accts rewCfgKey,
      c'.accts rewEpochKey, c'.accts rewQuoteVaultKey, c'.accts rewBidderQuoteTokKey with
  | none, some bid, some cfg, some ep, some v, some dst =>
    rc == 0 && bid.lamports == 15_000 && epClaimedBids ep.data == 30 &&
      epClaimedQuote ep.data == 75 && rewPendingClaims cfg.data == 0 &&
      rewRolloverQuote cfg.data == 26 && v.splAmount == 26 && dst.splAmount == 37
  | _, _, _, _, _, _ => false

#guard
  let c := WitnessAuto.mkChain 160 (claimQuoteAccts 1)
  (runEntry c claimQuoteMetasAbi [] claimQuoteIx).1 == Err.missingRequiredSignature

#guard
  let c := WitnessAuto.mkChain 160 (claimQuoteAccts 0)
  (runEntry c claimQuoteMetasAbi [rewBidderKey] claimQuoteIx).1 == RErr.epochNotEnded

end Percolator.Reward.Abi
