import Percolator.Reward.Audit.RewardBase

/-!
# Percolator.Reward.Audit.RewardInitBid

User-facing audit promises directly over REAL compiled `Percolator.RewardModule.dispatch`
for Half 2 opcodes — `Op 0` (`InitReward`) and `Op 2` (`SubmitBid`) — paired 1-to-1 with
concrete outer-existential (`∃`) non-vacuity witnesses.

ZERO forbidden imports (`Proofs/`, `Verify/`, `CPI`, or `QueryByte`).
-/
namespace Percolator.Reward.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule

/-! ### Additional Field Readers, PDA Derivation & SPL Delegate Precedence -/

abbrev rewEpochSlots (d : ByteArray) : UInt64 := byteArrayReadU64 d RewOff.epochSlots.toNat
abbrev rewBurnSinkTok (d : ByteArray) : Pubkey := byteArrayReadPubkey d RewOff.burnSinkTok.toNat

/-- Canonical SHA-256 PDA derived by `verifyRewAuthPda`:
    `SHA-256("rewm"(4B) || cfg.key(32B) || bump(1B) || pid(32B) || "ProgramDerivedAddress"(21B))`. -/
abbrev expectedRewAuthPda (cfgKey : Pubkey) (bump : UInt8) (pid : Pubkey) : Pubkey :=
  bytesToPubkey (Sha256.hash
    (u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes cfgKey ++ [bump] ++
      pubkeyToBytes pid ++ pdaMarkerBytes))

/-- SPL Token v1 transfer authority check matching `Runtime.lean` delegate-precedence:
    either owner (when not also the active delegate) or active delegate within allowance. -/
abbrev rewSplV1AuthOk (src : ChainAcct) (auth : Pubkey) (amt : UInt64) : Prop :=
  (src.splOwner = auth ∧ (src.splDelegateOpt ≠ 1 ∨ src.splDelegate ≠ auth)) ∨
    (src.splDelegateOpt = 1 ∧ src.splDelegate = auth ∧ amt ≤ src.splDelegatedAmount)

/-! ### Canonical Account Meta & Instruction Builders for Op 0 & Op 2 -/

def initRewardMetas (cfg mktAdmin percProg dex mkt rewAuthPda quoteMint quoteVault quoteTokProg
    targetMint targetEscrow targetTokProg : Pubkey) : List TxAccMeta :=
  [⟨cfg, true⟩, ⟨mktAdmin, false⟩, ⟨percProg, false⟩, ⟨dex, false⟩, ⟨mkt, false⟩,
   ⟨rewAuthPda, false⟩, ⟨quoteMint, false⟩, ⟨quoteVault, false⟩, ⟨quoteTokProg, false⟩,
   ⟨targetMint, false⟩, ⟨targetEscrow, false⟩, ⟨targetTokProg, false⟩]

def submitBidMetas (cfg epochAcc bidReceipt bidder bidderTargetTok targetEscrow
    targetMint targetTokProg : Pubkey) : List TxAccMeta :=
  [⟨cfg, false⟩, ⟨epochAcc, true⟩, ⟨bidReceipt, true⟩, ⟨bidder, false⟩,
   ⟨bidderTargetTok, true⟩, ⟨targetEscrow, true⟩, ⟨targetMint, false⟩, ⟨targetTokProg, false⟩]

def initRewardIx (bump burnMode : UInt8) (epSlots minBatch initRate : UInt64) : ByteArray :=
  ⟨⟨[0, bump, burnMode, 0] ++ u64ToLeBytes epSlots ++ u64ToLeBytes minBatch ++
    u64ToLeBytes initRate⟩⟩

def submitBidIx (amt : UInt64) : ByteArray :=
  ⟨⟨[2] ++ u64ToLeBytes amt⟩⟩

/-! ### Promise 7: `InitReward` One-Shot Config Binding & Cryptographic PDA (Op 0) -/

/-- Any passing Op 0 (`InitReward`) on REAL `Percolator.RewardModule.dispatch` (proved over
    `AgaveTxBounds` WITHOUT assuming distinct account keys, covering Solana duplicate slots when
    `targetMint = quoteMint` or `targetTokProg = quoteTokProg`) enforces:
    - `cfg` signer & fresh (`magic = 0`), `rewAuthPda` non-signer matching the exact SHA-256 PDA
      `expectedRewAuthPda cfg.key bump pid`,
    - valid `Dex` & `Market` owned by `percProg` with `mkt.dex = dex`, `dex.quoteMint = quoteMint`,
      and `mkt.rewardRecipient = rewAuthPda`,
    - dedicated empty PDA-owned `quoteVault` and `targetEscrow` (`quoteVault ≠ targetEscrow`),
    - valid parameter bounds (`burnMode ≤ 1`, `MIN_EPOCH_SLOTS ≤ epochSlots ≤ MAX_EPOCH_SLOTS`,
      `1 ≤ minBatchQuote ≤ 4_611_686_018_427`, `MIN_RATE_E6 ≤ initReserveRateE6 ≤ MAX_RATE_E6`),
    - exact initialization of `RewardCfg` (zeroed accounting buckets, pinned pubkeys & `marketId`,
      and distinct `burnSinkTok` pinned when `burnMode = 1`),
    - strict frame: every account outside `cfg` is strictly unchanged. -/
def InitRewardBindsConfigAndPda : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → RewardLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 → rewardOk c pid ms sg ix = true →
    ∃ cfg mktAdmin percProg dex mkt auth qMint qVault qTok tMint tEscrow tTok rest cfg',
      ms = cfg :: mktAdmin :: percProg :: dex :: mkt :: auth :: qMint :: qVault :: qTok ::
        tMint :: tEscrow :: tTok :: rest ∧
      28 ≤ ix.size ∧
      let bump := byteArrayRead ix 1
      let burnMode := byteArrayRead ix 2
      let epSlots := byteArrayReadU64 ix 4
      let minBatch := byteArrayReadU64 ix 12
      let initRate := byteArrayReadU64 ix 20
      cfg.key ∈ sg ∧ auth.key ∉ sg ∧
      auth.key = expectedRewAuthPda cfg.key bump pid ∧
      rewMagic (c.acctOrEmpty cfg.key).data = 0 ∧
      qVault.key ≠ tEscrow.key ∧
      (c.acctOrEmpty dex.key).owner = percProg.key ∧
      (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty dex.key).data DexOff.magic.toNat = MAGIC_DEX ∧
      (c.acctOrEmpty mkt.key).owner = percProg.key ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      byteArrayReadU32 (c.acctOrEmpty mkt.key).data MktOff.magic.toNat = MAGIC_MARKET ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.dex.toNat = dex.key ∧
      byteArrayReadPubkey (c.acctOrEmpty dex.key).data DexOff.quoteMint.toNat = qMint.key ∧
      byteArrayReadPubkey (c.acctOrEmpty mkt.key).data MktOff.rewardRecipient.toNat = auth.key ∧
      (c.acctOrEmpty qVault.key).splMint = qMint.key ∧
      (c.acctOrEmpty qVault.key).splOwner = auth.key ∧
      (c.acctOrEmpty qVault.key).splAmount = 0 ∧
      (c.acctOrEmpty tEscrow.key).splMint = tMint.key ∧
      (c.acctOrEmpty tEscrow.key).splOwner = auth.key ∧
      (c.acctOrEmpty tEscrow.key).splAmount = 0 ∧
      burnMode ≤ 1 ∧ MIN_EPOCH_SLOTS ≤ epSlots ∧ epSlots ≤ MAX_EPOCH_SLOTS ∧
      1 ≤ minBatch ∧ minBatch ≤ 4_611_686_018_427 ∧
      MIN_RATE_E6 ≤ initRate ∧ initRate ≤ MAX_RATE_E6 ∧
      (runReward c pid ms sg ix).accts cfg.key = some cfg' ∧
      rewMagic cfg'.data = MAGIC_REWARD ∧ rewPdaBump cfg'.data = bump ∧
      rewBurnMode cfg'.data = burnMode ∧
      rewPercProg cfg'.data = percProg.key ∧ rewDex cfg'.data = dex.key ∧
      rewMarket cfg'.data = mkt.key ∧
      rewMarketId cfg'.data =
        byteArrayReadU64 (c.acctOrEmpty mkt.key).data MktOff.marketId.toNat ∧
      rewQuoteMint cfg'.data = qMint.key ∧ rewQuoteVault cfg'.data = qVault.key ∧
      rewTargetMint cfg'.data = tMint.key ∧ rewTargetEscrow cfg'.data = tEscrow.key ∧
      rewTargetTokProg cfg'.data = tTok.key ∧
      rewEpochSlots cfg'.data = epSlots ∧ rewMinBatch cfg'.data = minBatch ∧
      rewReserveRate cfg'.data = initRate ∧
      rewActiveEpochId cfg'.data = 0 ∧ rewActiveQuote cfg'.data = 0 ∧
      rewRolloverQuote cfg'.data = 0 ∧ rewPendingClaims cfg'.data = 0 ∧
      (burnMode = 1 →
        ∃ sink rest', rest = sink :: rest' ∧
          sink.key ≠ tEscrow.key ∧ sink.key ≠ qVault.key ∧
          rewBurnSinkTok cfg'.data = sink.key) ∧
      (∀ k, k ≠ cfg.key → (runReward c pid ms sg ix).accts k = c.accts k)

/-! ### Promise 8: `InitReward` Rejects Unsigned, Reinit, Wrong-PDA, or Bad-Param Calls (Op 0) -/

/-- Op 0 (`InitReward`) rejects any call (over `AgaveTxBounds`, WITHOUT assuming distinct keys)
    that lacks `cfg` signature, targets an already-initialized `cfg`, passes a signer as
    `rewAuthPda`, has truncated ix data, passes a wrong PDA / bump, sets `minBatchQuote = 0`,
    or passes an out-of-range `initReserveRateE6`, leaving all chain accounts unchanged. -/
def InitRewardRejectsBadAuthPdaOrReinit : Prop :=
  ∀ c pid cfg mktAdmin percProg dex mkt auth rest sg ix,
    let ms := cfg :: mktAdmin :: percProg :: dex :: mkt :: auth :: rest
    AgaveTxBounds c ms sg ix → RewardLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    (cfg.key ∉ sg ∨ rewMagic (c.acctOrEmpty cfg.key).data ≠ 0 ∨ auth.key ∈ sg ∨
      ix.size < 28 ∨ auth.key ≠ expectedRewAuthPda cfg.key (byteArrayRead ix 1) pid ∨
      byteArrayReadU64 ix 12 = 0 ∨
      byteArrayReadU64 ix 20 < MIN_RATE_E6 ∨ MAX_RATE_E6 < byteArrayReadU64 ix 20) →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Promise 9: `SubmitBid` SPL Transfer, Delegate Precedence & Receipt Accumulation (Op 2) -/

/-- Any passing Op 2 (`SubmitBid`) on REAL `Percolator.RewardModule.dispatch` (under
    `defaultCpiHandler`) enforces:
    - `9 ≤ ix.size`, `0 < amount`, `bidder ∈ sg`,
    - valid `RewardCfg` and open active `EpochState` (`0 < activeQuote`, `ep = activeEpochAcc`,
      `settled = 0`, `c.slot < endSlot`),
    - pinned `targetEscrow`, `targetMint`, `targetTokProg` (`= splTokenProgId` under
      `defaultCpiHandler`),
    - fresh receipt initialization (`bidMagic = 0` requires `bidReceipt ∈ sg`) or bound existing
      receipt (`bidMagic = MAGIC_BID`, matching `cfg`, `epochAcc`, `bidder`, `epochId`),
    - exact Agave SPL Token v1 delegate-precedence authority (`rewSplV1AuthOk`), exact `srcTok`
      debit (`src' = src - amt`), and exact `targetEscrow` credit (`esc' = esc + amt`),
    - exact `totalBids' = totalBids + amt` with `totalBids + amt + virtBids < 2^64`, exact
      `bidAmount' = prevAmt + amt < 2^64`, and pinned receipt bindings,
    - unconditional strict frame: every account outside `{epochAcc, bidReceipt, bidderTargetTok,
      targetEscrow}` is strictly unchanged. -/
def SubmitBidTransfersEscrowAndCreditsReceipt : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → RewardSplLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = 2 → rewardOk c pid ms sg ix = true →
    ∃ cfg ep rec bidder srcTok escrow tMint tTok rest ep' rec',
      ms = cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest ∧
      9 ≤ ix.size ∧
      let amt := byteArrayReadU64 ix 1
      let c0 := (c.acctOrEmpty cfg.key).data
      let e0 := (c.acctOrEmpty ep.key).data
      let r0 := (c.acctOrEmpty rec.key).data
      let prevAmt := if bidMagic r0 = 0 then 0 else bidAmount r0
      0 < amt ∧ bidder.key ∈ sg ∧
      rewMagic c0 = MAGIC_REWARD ∧ epMagic e0 = MAGIC_EPOCH ∧ epCfg e0 = cfg.key ∧
      0 < rewActiveQuote c0 ∧ ep.key = rewActiveEpochAcc c0 ∧
      epSettled e0 = 0 ∧ c.slot < epEndSlot e0 ∧
      escrow.key = rewTargetEscrow c0 ∧ tMint.key = rewTargetMint c0 ∧
      tTok.key = rewTargetTokProg c0 ∧ tTok.key = splTokenProgId ∧
      (bidMagic r0 = 0 → rec.key ∈ sg) ∧
      (bidMagic r0 ≠ 0 →
        bidMagic r0 = MAGIC_BID ∧ bidCfg r0 = cfg.key ∧ bidEpochAcc r0 = ep.key ∧
        bidBidder r0 = bidder.key ∧ bidEpochId r0 = epEpochId e0) ∧
      rewSplV1AuthOk (c.acctOrEmpty srcTok.key) bidder.key amt ∧
      (∃ src', (runReward c pid ms sg ix).accts srcTok.key = some src' ∧
        amt.toNat ≤ (c.acctOrEmpty srcTok.key).splAmount.toNat ∧
        src'.splAmount = (c.acctOrEmpty srcTok.key).splAmount - amt) ∧
      (∃ esc', (runReward c pid ms sg ix).accts escrow.key = some esc' ∧
        (c.acctOrEmpty escrow.key).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
        esc'.splAmount = (c.acctOrEmpty escrow.key).splAmount + amt) ∧
      (runReward c pid ms sg ix).accts ep.key = some ep' ∧
      (runReward c pid ms sg ix).accts rec.key = some rec' ∧
      epTotalBids ep'.data = epTotalBids e0 + amt ∧
      (epTotalBids e0).toNat + amt.toNat + (epVirtBids e0).toNat < 2 ^ 64 ∧
      bidMagic rec'.data = MAGIC_BID ∧ bidCfg rec'.data = cfg.key ∧
      bidEpochAcc rec'.data = ep.key ∧ bidBidder rec'.data = bidder.key ∧
      bidEpochId rec'.data = epEpochId e0 ∧
      bidAmount rec'.data = prevAmt + amt ∧
      prevAmt.toNat + amt.toNat < 2 ^ 64 ∧
      (∀ k, k ≠ ep.key → k ≠ rec.key → k ≠ srcTok.key → k ≠ escrow.key →
        (runReward c pid ms sg ix).accts k = c.accts k)

/-! ### Promise 10: `SubmitBid` Rejects Unsigned, Zero, Closed, Wrong-Receipt, or Aliased Calls -/

/-- Op 2 (`SubmitBid`) rejects any short/zero-amount call, unsigned bidder, inactive/settled/ended
    epoch, unsigned fresh receipt, wrong-magic/wrong-bidder existing receipt, or aliased
    `(bidderTargetTok, targetEscrow)` (proved over `AgaveTxBounds` WITHOUT assuming distinct keys),
    leaving all chain accounts unchanged. -/
def SubmitBidRejectsBadAuthClosedOrAliased : Prop :=
  (∀ c pid cfg ep rec bidder rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 2 →
    (ix.size < 9 ∨ byteArrayReadU64 ix 1 = 0 ∨ bidder.key ∉ sg ∨
      rewActiveQuote (c.acctOrEmpty cfg.key).data = 0 ∨
      epSettled (c.acctOrEmpty ep.key).data ≠ 0 ∨
      epEndSlot (c.acctOrEmpty ep.key).data ≤ c.slot ∨
      (bidMagic (c.acctOrEmpty rec.key).data = 0 ∧ rec.key ∉ sg) ∨
      (bidMagic (c.acctOrEmpty rec.key).data ≠ 0 ∧
        (bidMagic (c.acctOrEmpty rec.key).data ≠ MAGIC_BID ∨
          bidBidder (c.acctOrEmpty rec.key).data ≠ bidder.key))) →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts) ∧
  (∀ c pid cfg ep rec bidder srcTok escrow tMint tTok rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: srcTok :: escrow :: tMint :: tTok :: rest
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 2 →
    srcTok.key = escrow.key →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts)

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per promise) -/

def InitRewardBindsConfigAndPdaNV : Prop :=
  ∃ c pid cfg mktAdmin percProg dex mkt auth qMint qVault qTok tMint tEscrow tTok
      bump burnMode epSlots minBatch initRate cfg0 cfg',
    let ms := initRewardMetas cfg mktAdmin percProg dex mkt auth qMint qVault qTok
      tMint tEscrow tTok
    let ix := initRewardIx bump burnMode epSlots minBatch initRate
    AgaveTxBounds c ms [cfg] ix ∧ RewardLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧
    c.accts cfg = some cfg0 ∧ rewMagic cfg0.data = 0 ∧
    auth = expectedRewAuthPda cfg bump pid ∧
    rewardOk c pid ms [cfg] ix = true ∧
    (runReward c pid ms [cfg] ix).accts cfg = some cfg' ∧
    rewMagic cfg'.data = MAGIC_REWARD ∧ rewPdaBump cfg'.data = bump ∧
    rewActiveQuote cfg'.data = 0 ∧ rewRolloverQuote cfg'.data = 0

def InitRewardRejectsBadAuthPdaOrReinitNV : Prop :=
  ∃ c pid cfg mktAdmin percProg dex mkt auth qMint qVault qTok tMint tEscrow tTok
      goodBump badBump burnMode epSlots minBatch initRate,
    let ms := initRewardMetas cfg mktAdmin percProg dex mkt auth qMint qVault qTok
      tMint tEscrow tTok
    let ixBad := initRewardIx badBump burnMode epSlots minBatch initRate
    let ixGood := initRewardIx goodBump burnMode epSlots minBatch initRate
    AgaveTxBounds c ms [cfg] ixBad ∧ AgaveTxBounds c ms [cfg] ixGood ∧ RewardLive c ms ∧
    0 < ixBad.size ∧ byteArrayRead ixBad 0 = 0 ∧
    auth ≠ expectedRewAuthPda cfg badBump pid ∧
    auth = expectedRewAuthPda cfg goodBump pid ∧
    rewardOk c pid ms [cfg] ixBad = false ∧
    (runReward c pid ms [cfg] ixBad).accts = c.accts ∧
    rewardOk c pid ms [cfg] ixGood = true

def SubmitBidTransfersEscrowAndCreditsReceiptNV : Prop :=
  ∃ c pid cfg ep rec bidder srcTok escrow tMint amt ep0 rec0 src0 esc0 ep' rec' src' esc',
    let ms := submitBidMetas cfg ep rec bidder srcTok escrow tMint splTokenProgId
    let ix := submitBidIx amt
    LocalTxSetup c ms [bidder] ix pid ∧ RewardSplLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amt ∧
    c.accts ep = some ep0 ∧ c.accts rec = some rec0 ∧
    c.accts srcTok = some src0 ∧ c.accts escrow = some esc0 ∧
    rewardOk c pid ms [bidder] ix = true ∧
    (runReward c pid ms [bidder] ix).accts ep = some ep' ∧
    (runReward c pid ms [bidder] ix).accts rec = some rec' ∧
    (runReward c pid ms [bidder] ix).accts srcTok = some src' ∧
    (runReward c pid ms [bidder] ix).accts escrow = some esc' ∧
    epTotalBids ep'.data = epTotalBids ep0.data + amt ∧
    bidAmount rec'.data = bidAmount rec0.data + amt ∧
    src'.splAmount = src0.splAmount - amt ∧
    esc'.splAmount = esc0.splAmount + amt

def SubmitBidRejectsBadAuthClosedOrAliasedNV : Prop :=
  ∃ c pid cfg ep rec bidder srcTok escrow tMint amt,
    let ms := submitBidMetas cfg ep rec bidder srcTok escrow tMint splTokenProgId
    let ix := submitBidIx amt
    LocalTxSetup c ms [] ix pid ∧ LocalTxSetup c ms [bidder] ix pid ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ 0 < amt ∧
    rewardOk c pid ms [] ix = false ∧
    (runReward c pid ms [] ix).accts = c.accts ∧
    rewardOk c pid ms [bidder] ix = true

/-! ### Half 2 Audit Bundle -/

def RewardInitBidPromises : Prop :=
  InitRewardBindsConfigAndPda ∧ InitRewardRejectsBadAuthPdaOrReinit ∧
  SubmitBidTransfersEscrowAndCreditsReceipt ∧ SubmitBidRejectsBadAuthClosedOrAliased ∧
  InitRewardBindsConfigAndPdaNV ∧ InitRewardRejectsBadAuthPdaOrReinitNV ∧
  SubmitBidTransfersEscrowAndCreditsReceiptNV ∧ SubmitBidRejectsBadAuthClosedOrAliasedNV

end Percolator.Reward.Audit
