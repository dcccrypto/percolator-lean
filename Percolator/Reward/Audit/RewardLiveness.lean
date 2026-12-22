import Percolator.Reward.Audit.RewardBase
import Percolator.Reward.Audit.RewardInitBid

/-!
# Percolator.Reward.Audit.RewardLiveness

User-facing forward liveness promises (`SettleEpoch` in both Burn and Sink modes, `ClaimQuote`
bidder exit), reachable-state ledger (`RewardLedger` from `InitReward` genesis across all
`RewardModule` ops), and 1-to-1 paired non-vacuity witnesses (`*NV`) directly over REAL compiled
`Percolator.RewardModule.dispatch`.

ZERO Core imports and ZERO forbidden imports (`Proofs/`, `Verify/`, `CPI`, or `QueryByte`).
-/
namespace Percolator.Reward.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule

/-! ### Additional SPL & Config Readers -/

abbrev splMintSupply (d : ByteArray) : UInt64 := byteArrayReadU64 d 36
abbrev splMintDecimals (d : ByteArray) : UInt8 := byteArrayRead d 44
abbrev splMintInit (d : ByteArray) : UInt8 := byteArrayRead d 45
abbrev rewQuoteDecimals (d : ByteArray) : UInt8 := byteArrayRead d RewOff.quoteDecimals.toNat
abbrev rewTargetDecimals (d : ByteArray) : UInt8 := byteArrayRead d RewOff.targetDecimals.toNat

def settleEpochSinkMetas (cfg epochAcc rewAuthPda targetEscrow targetMint targetTokProg
    burnSinkTok : Pubkey) : List TxAccMeta :=
  [⟨cfg, true⟩, ⟨epochAcc, true⟩, ⟨rewAuthPda, false⟩, ⟨targetEscrow, true⟩,
   ⟨targetMint, true⟩, ⟨targetTokProg, false⟩, ⟨burnSinkTok, true⟩]

/-! ### Reusable SPL v1 & PDA Pre-State Predicates -/

/-- Valid off-curve PDA `authKey` derived from `["rewm", cfgKey, bump]` under `pid`. -/
abbrev RewPdaReady (cfgKey authKey pid : Pubkey) (bump : UInt8) : Prop :=
  authKey = expectedRewAuthPda cfgKey bump pid ∧ ed25519IsOffCurve authKey = true

/-- Classic SPL Token v1 initialized non-native token account owned by `owner` without a
    conflicting self-delegate. -/
abbrev RewSplSrcReady (a : ChainAcct) (mint owner : Pubkey) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ a.lamports ≠ 0 ∧ a.executable = false ∧
  a.splState = 1 ∧ a.splMint = mint ∧ a.splIsNative = 0 ∧
  a.splOwner = owner ∧ (a.splDelegateOpt ≠ 1 ∨ a.splDelegate ≠ owner)

/-- Classic SPL Token v1 initialized non-native destination token account for `mint`. -/
abbrev RewSplDstReady (a : ChainAcct) (mint : Pubkey) : Prop :=
  a.owner = splTokenProgId ∧ a.data.size = 165 ∧ a.lamports ≠ 0 ∧ a.executable = false ∧
  a.splState = 1 ∧ a.splMint = mint ∧ a.splIsNative = 0

/-- Classic SPL Token v1 initialized mint account with decimals `dec`. -/
abbrev RewSplMintReady (m : ChainAcct) (dec : UInt8) : Prop :=
  m.owner = splTokenProgId ∧ m.data.size = 82 ∧ m.lamports ≠ 0 ∧ m.executable = false ∧
  splMintInit m.data = 1 ∧ splMintDecimals m.data = dec

abbrev settleQpU64 (ep0 : ChainAcct) : UInt64 :=
  UInt64.ofNat (epochQuotePaidNat (epQuotePot ep0.data).toNat
    (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)

/-- Valid active unsettled `(cfg0, ep0)` pair ready for `SettleEpoch` at `c.slot ≥ endSlot`. -/
abbrev SettlePreReady (c : Chain) (pid cfg ep tEscrow tMint : Pubkey)
    (cfg0 ep0 : ChainAcct) : Prop :=
  c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧
  cfg0.owner = pid ∧ cfg0.data.size = RewOff.size.toNat ∧ cfg0.lamports ≠ 0 ∧
  ep0.owner = pid ∧ ep0.data.size = EpochOff.size.toNat ∧ ep0.lamports ≠ 0 ∧
  rewMagic cfg0.data = MAGIC_REWARD ∧ epMagic ep0.data = MAGIC_EPOCH ∧
  epCfg ep0.data = cfg ∧ 0 < rewActiveQuote cfg0.data ∧
  ep = rewActiveEpochAcc cfg0.data ∧ epSettled ep0.data = 0 ∧ epEndSlot ep0.data ≤ c.slot ∧
  tEscrow = rewTargetEscrow cfg0.data ∧ tMint = rewTargetMint cfg0.data ∧
  splTokenProgId = rewTargetTokProg cfg0.data ∧
  (epTotalBids ep0.data).toNat + (epVirtBids ep0.data).toNat < 2 ^ 64 ∧
  (rewRolloverQuote cfg0.data).toNat + ((epQuotePot ep0.data).toNat - (settleQpU64 ep0).toNat) < 2 ^ 64 ∧
  (rewPendingClaims cfg0.data).toNat + (settleQpU64 ep0).toNat < 2 ^ 64

/-- Common post-state accounting checks guaranteed by forward `SettleEpoch`. -/
abbrev SettlePostBook (c' : Chain) (cfg ep : Pubkey) (cfg0 ep0 : ChainAcct) : Prop :=
  let qp := settleQpU64 ep0
  ∃ cfg' ep',
    c'.accts cfg = some cfg' ∧ c'.accts ep = some ep' ∧
    epSettled ep'.data = 1 ∧ epQuotePaid ep'.data = qp ∧
    (epQuotePaid ep'.data).toNat = epochQuotePaidNat (epQuotePot ep0.data).toNat
      (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat ∧
    rewActiveQuote cfg'.data = 0 ∧
    rewRolloverQuote cfg'.data = rewRolloverQuote cfg0.data + (epQuotePot ep0.data - qp) ∧
    rewPendingClaims cfg'.data = rewPendingClaims cfg0.data + qp

/-! ### Promise 11: Universal Forward `SettleEpoch` Liveness (`burnMode = 0` Burn & `burnMode = 1` Sink) -/

/-- At `c.slot ≥ endSlot`, from pre-state facts over REAL `Percolator.RewardModule.dispatch` and
    `defaultCpiHandler`, `SettleEpoch` succeeds for BOTH `burnMode = 0` (SPL Burn) and
    `burnMode = 1` (SPL TransferChecked to `burnSinkTok`), proving exact `quotePaid`, exact
    escrow / mint-supply / sink SPL deltas, and a strict non-target account frame. -/
def SettleEpochForwardLiveness : Prop :=
  (∀ c pid cfg ep auth tEscrow tMint cfg0 ep0 esc0 mint0,
    let ms := settleEpochMetas cfg ep auth tEscrow tMint splTokenProgId
    LocalTxSetup c ms [] settleEpochIx pid → RewardLive c ms →
    SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 →
    rewBurnMode cfg0.data = 0 →
    (0 < epTotalBids ep0.data →
      c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧
      RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧
      RewSplSrcReady esc0 tMint auth ∧
      RewSplMintReady mint0 (rewTargetDecimals cfg0.data) ∧
      epTotalBids ep0.data ≤ esc0.splAmount ∧
      epTotalBids ep0.data ≤ splMintSupply mint0.data) →
    let c' := runReward c pid ms [] settleEpochIx
    let totBids := epTotalBids ep0.data
    rewardOk c pid ms [] settleEpochIx = true ∧
    SettlePostBook c' cfg ep cfg0 ep0 ∧
    (0 < totBids →
      ∃ esc' mint',
        c'.accts tEscrow = some esc' ∧ c'.accts tMint = some mint' ∧
        esc'.splAmount = esc0.splAmount - totBids ∧
        splMintSupply mint'.data = splMintSupply mint0.data - totBids ∧
        (∀ k, k ≠ cfg → k ≠ ep → k ≠ tEscrow → k ≠ tMint → c'.accts k = c.accts k)) ∧
    (totBids = 0 → ∀ k, k ≠ cfg → k ≠ ep → c'.accts k = c.accts k)) ∧
  (∀ c pid cfg ep auth tEscrow tMint sink cfg0 ep0 esc0 mint0 sink0,
    let ms := settleEpochSinkMetas cfg ep auth tEscrow tMint splTokenProgId sink
    LocalTxSetup c ms [] settleEpochIx pid → RewardLive c ms →
    SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 →
    rewBurnMode cfg0.data = 1 →
    sink = rewBurnSinkTok cfg0.data →
    (0 < epTotalBids ep0.data →
      c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧ c.accts sink = some sink0 ∧
      RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧
      RewSplSrcReady esc0 tMint auth ∧
      RewSplMintReady mint0 (rewTargetDecimals cfg0.data) ∧
      RewSplDstReady sink0 tMint ∧
      epTotalBids ep0.data ≤ esc0.splAmount ∧
      sink0.splAmount.toNat + (epTotalBids ep0.data).toNat < 2 ^ 64) →
    let c' := runReward c pid ms [] settleEpochIx
    let totBids := epTotalBids ep0.data
    rewardOk c pid ms [] settleEpochIx = true ∧
    SettlePostBook c' cfg ep cfg0 ep0 ∧
    (0 < totBids →
      ∃ esc' sink',
        c'.accts tEscrow = some esc' ∧ c'.accts sink = some sink' ∧
        esc'.splAmount = esc0.splAmount - totBids ∧
        sink'.splAmount = sink0.splAmount + totBids ∧
        (∀ k, k ≠ cfg → k ≠ ep → k ≠ tEscrow → k ≠ sink → c'.accts k = c.accts k)) ∧
    (totBids = 0 → ∀ k, k ≠ cfg → k ≠ ep → c'.accts k = c.accts k))

/-! ### Promise 12: Universal Forward `ClaimQuote` Bidder Exit Liveness -/

abbrev claimPayU64 (ep0 rec0 : ChainAcct) : UInt64 :=
  UInt64.ofNat (batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount rec0.data).toNat
    (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)

abbrev claimDustU64 (ep0 rec0 : ChainAcct) : UInt64 :=
  let pay := claimPayU64 ep0 rec0
  if 0 < epTotalBids ep0.data ∧ epClaimedBids ep0.data + bidAmount rec0.data = epTotalBids ep0.data
  then epQuotePaid ep0.data - (epClaimedQuote ep0.data + pay) else 0

/-- Solvency and accounting budget premises required for `ClaimQuote` (`Op 4`). -/
abbrev ClaimBudget (cfg0 ep0 rec0 : ChainAcct) (vSpl : Nat) : Prop :=
  let pay := claimPayU64 ep0 rec0
  (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
    (rewPendingClaims cfg0.data).toNat ≤ vSpl ∧
  (epClaimedBids ep0.data).toNat + (bidAmount rec0.data).toNat ≤ (epTotalBids ep0.data).toNat ∧
  (epClaimedQuote ep0.data).toNat + pay.toNat ≤ (epQuotePaid ep0.data).toNat ∧
  (epQuotePaid ep0.data).toNat - (epClaimedQuote ep0.data).toNat ≤ (rewPendingClaims cfg0.data).toNat ∧
  (epTotalBids ep0.data).toNat + (epVirtBids ep0.data).toNat < 2 ^ 64

/-- Common post-state guarantees of forward `ClaimQuote` (`Op 4`). -/
abbrev ClaimQuotePostOk (c : Chain) (pid cfg ep rec bidder auth qVault dstTok qMint : Pubkey)
    (cfg0 ep0 rec0 bid0 v0 dst0 : ChainAcct) : Prop :=
  let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
  let pay := claimPayU64 ep0 rec0
  let dust := claimDustU64 ep0 rec0
  let c' := runReward c pid ms [bidder] claimQuoteIx
  rewardOk c pid ms [bidder] claimQuoteIx = true ∧ c'.accts rec = none ∧
  (∃ cfg' ep' bid',
    c'.accts cfg = some cfg' ∧ c'.accts ep = some ep' ∧ c'.accts bidder = some bid' ∧
    bid'.lamports = bid0.lamports + rec0.lamports ∧
    epClaimedBids ep'.data = epClaimedBids ep0.data + bidAmount rec0.data ∧
    epClaimedQuote ep'.data = epClaimedQuote ep0.data + pay + dust ∧
    rewPendingClaims cfg'.data = rewPendingClaims cfg0.data - pay - dust ∧
    rewRolloverQuote cfg'.data = rewRolloverQuote cfg0.data + dust) ∧
  (0 < pay → ∃ v' dst',
    c'.accts qVault = some v' ∧ c'.accts dstTok = some dst' ∧
    v'.splAmount = v0.splAmount - pay ∧ dst'.splAmount = dst0.splAmount + pay ∧
    (∀ k, k ≠ cfg → k ≠ ep → k ≠ rec → k ≠ bidder → k ≠ qVault → k ≠ dstTok →
      c'.accts k = c.accts k)) ∧
  (pay = 0 → ∀ k, k ≠ cfg → k ≠ ep → k ≠ rec → k ≠ bidder → c'.accts k = c.accts k)

/-- Universal forward `ClaimQuote` liveness over REAL `Percolator.RewardModule.dispatch` +
    `defaultCpiHandler`: pays exact `batchPayoutNat`, reaps the receipt with 100% rent refund,
    updates accounting & dust rollover, and preserves all untouched accounts. -/
def ClaimQuoteForwardLiveness : Prop :=
  ∀ c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 m0,
    let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    let pay := claimPayU64 ep0 rec0
    let dust := claimDustU64 ep0 rec0
    LocalTxSetup c ms [bidder] claimQuoteIx pid → RewardLive c ms →
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧ c.accts rec = some rec0 ∧
    c.accts bidder = some bid0 ∧ c.accts qVault = some v0 ∧ c.accts dstTok = some dst0 ∧
    c.accts qMint = some m0 →
    cfg0.owner = pid ∧ cfg0.data.size = RewOff.size.toNat ∧ cfg0.lamports ≠ 0 ∧
    ep0.owner = pid ∧ ep0.data.size = EpochOff.size.toNat ∧ ep0.lamports ≠ 0 ∧
    rec0.owner = pid ∧ rec0.data.size = BidOff.size.toNat ∧ bid0.lamports ≠ 0 →
    rewMagic cfg0.data = MAGIC_REWARD ∧ epMagic ep0.data = MAGIC_EPOCH ∧
    epCfg ep0.data = cfg ∧ epSettled ep0.data = 1 ∧
    bidMagic rec0.data = MAGIC_BID ∧ bidCfg rec0.data = cfg ∧
    bidEpochAcc rec0.data = ep ∧ bidBidder rec0.data = bidder ∧
    bidEpochId rec0.data = epEpochId ep0.data ∧
    qVault = rewQuoteVault cfg0.data ∧ qMint = rewQuoteMint cfg0.data →
    m0.owner = splTokenProgId ∧ v0.owner = splTokenProgId →
    ClaimBudget cfg0 ep0 rec0 v0.splAmount.toNat ∧
    (rewRolloverQuote cfg0.data).toNat + dust.toNat < 2 ^ 64 ∧
    bid0.lamports.toNat + rec0.lamports.toNat < 2 ^ 64 →
    (0 < pay →
      RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧ RewSplSrcReady v0 qMint auth ∧
      RewSplMintReady m0 (rewQuoteDecimals cfg0.data) ∧ RewSplDstReady dst0 qMint ∧
      dst0.splAmount.toNat + pay.toNat < 2 ^ 64) →
    ClaimQuotePostOk c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0

/-! ### Promise 13: Reachable-State Ledger (`Genesis` from `InitReward` Across All Ops) -/

/-- A tracked epoch account paired with its list of live `BidReceipt` keys. -/
structure TrackedEpoch where
  epKey : Pubkey
  liveRecs : List Pubkey

/-- Per-epoch receipt-sum and settled-epoch solvency invariant. -/
def EpochLedgerOk (c : Chain) (pid cfgKey : Pubkey) (cfg0 : ChainAcct) (te : TrackedEpoch) : Prop :=
  ∃ ep0,
    c.accts te.epKey = some ep0 ∧ ep0.owner = pid ∧ ep0.data.size = EpochOff.size.toNat ∧
    epMagic ep0.data = MAGIC_EPOCH ∧ epCfg ep0.data = cfgKey ∧
    epSettled ep0.data ≤ 1 ∧ epClaimedBids ep0.data ≤ epTotalBids ep0.data ∧
    (epTotalBids ep0.data).toNat + (epVirtBids ep0.data).toNat < 2 ^ 64 ∧
    te.liveRecs.Nodup ∧
    (∀ rk ∈ te.liveRecs,
      ∃ r0, c.accts rk = some r0 ∧ r0.owner = pid ∧ r0.data.size = BidOff.size.toNat ∧
        bidMagic r0.data = MAGIC_BID ∧ bidCfg r0.data = cfgKey ∧
        bidEpochAcc r0.data = te.epKey ∧ bidEpochId r0.data = epEpochId ep0.data) ∧
    (te.liveRecs.map (fun rk => (bidAmount (c.acctOrEmpty rk).data).toNat)).sum =
      (epTotalBids ep0.data).toNat - (epClaimedBids ep0.data).toNat ∧
    (epSettled ep0.data = 1 →
      (epClaimedQuote ep0.data).toNat ≤ (epQuotePaid ep0.data).toNat ∧
      (epClaimedQuote ep0.data).toNat +
        (te.liveRecs.map (fun rk =>
          batchPayoutNat (epQuotePot ep0.data).toNat (bidAmount (c.acctOrEmpty rk).data).toNat
            (epTotalBids ep0.data).toNat (epVirtBids ep0.data).toNat)).sum ≤
        (epQuotePaid ep0.data).toNat) ∧
    (epSettled ep0.data = 0 →
      te.epKey = rewActiveEpochAcc cfg0.data ∧ 0 < rewActiveQuote cfg0.data ∧
      epQuotePot ep0.data = rewActiveQuote cfg0.data ∧
      epClaimedBids ep0.data = 0 ∧ epClaimedQuote ep0.data = 0)

/-- Global reachable-state ledger invariant for a `RewardCfg` instance:
    1. `SPL(quoteVault) ≥ activeQuote + rolloverQuote + pendingClaims`
    2. `Σ live receipts = totalBids - claimedBids` for every tracked epoch
    3. `claimedQuote ≤ quotePaid` and `claimedQuote + Σ live payouts ≤ quotePaid`
    4. `Σ_{settled} (quotePaid - claimedQuote) ≤ pendingClaims`
    5. Closed-world receipt coverage: every live `MAGIC_BID` account for `cfgKey` is tracked. -/
def RewardLedger (c : Chain) (pid cfgKey : Pubkey) (tracked : List TrackedEpoch) : Prop :=
  ∃ cfg0,
    c.accts cfgKey = some cfg0 ∧ cfg0.owner = pid ∧ cfg0.data.size = RewOff.size.toNat ∧
    rewMagic cfg0.data = MAGIC_REWARD ∧
    rewBurnMode cfg0.data ≤ 1 ∧ 1 ≤ rewMinBatch cfg0.data ∧
    MIN_RATE_E6 ≤ rewReserveRate cfg0.data ∧ rewReserveRate cfg0.data ≤ MAX_RATE_E6 ∧
    rewQuoteVault cfg0.data ≠ rewTargetEscrow cfg0.data ∧
    (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
      (rewPendingClaims cfg0.data).toNat ≤
      (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat ∧
    (tracked.map TrackedEpoch.epKey).Nodup ∧
    cfgKey ∉ tracked.map TrackedEpoch.epKey ∧
    rewQuoteVault cfg0.data ∉ tracked.map TrackedEpoch.epKey ∧
    (∀ te ∈ tracked, cfgKey ∉ te.liveRecs ∧ rewQuoteVault cfg0.data ∉ te.liveRecs) ∧
    (∀ te ∈ tracked, EpochLedgerOk c pid cfgKey cfg0 te) ∧
    (0 < rewActiveQuote cfg0.data →
      ∃ te ∈ tracked, te.epKey = rewActiveEpochAcc cfg0.data ∧
        epSettled (c.acctOrEmpty te.epKey).data = 0) ∧
    (tracked.map (fun te =>
      let e0 := (c.acctOrEmpty te.epKey).data
      if epSettled e0 == 1 then (epQuotePaid e0).toNat - (epClaimedQuote e0).toNat
      else 0)).sum ≤ (rewPendingClaims cfg0.data).toNat ∧
    (∀ k r0, c.accts k = some r0 → r0.owner = pid → r0.data.size = BidOff.size.toNat →
      bidMagic r0.data = MAGIC_BID → bidCfg r0.data = cfgKey →
      ∃ te ∈ tracked, te.epKey = bidEpochAcc r0.data ∧ k ∈ te.liveRecs)

/-- Clean fresh chain before `InitReward`: no pre-existing live `MAGIC_BID` accounts for `cfgKey`. -/
abbrev FreshRewardReceipts (c : Chain) (pid cfgKey : Pubkey) : Prop :=
  ∀ k r0, c.accts k = some r0 → r0.owner = pid → r0.data.size = BidOff.size.toNat →
    bidMagic r0.data = MAGIC_BID → bidCfg r0.data ≠ cfgKey

/-- One passing `RewardModule` transaction step (`Op 1`–`Op 4`) targeting `cfgKey` under
    `defaultCpiHandler` (with `qVault` not passed as bidder's bid-source account in Op 2, and
    `qVault` not passed as `tEscrow`/`tMint`/`sink` in Op 3). -/
def RewardOpStep (pid cfgKey : Pubkey) (c c' : Chain) : Prop :=
  ∃ ms sg ix,
    LocalTxSetup c ms sg ix pid ∧ RewardSplLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < ix.size ∧ (ms.head?.map TxAccMeta.key) = some cfgKey ∧
    (byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 ∨
      byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) ∧
    (byteArrayRead ix 0 = 2 →
      (ms[4]?.map TxAccMeta.key) ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data)) ∧
    (byteArrayRead ix 0 = 3 →
      (ms[4]?.map TxAccMeta.key) ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data) ∧
      (ms[6]?.map TxAccMeta.key) ≠ some (rewQuoteVault (c.acctOrEmpty cfgKey).data)) ∧
    rewardOk c pid ms sg ix = true ∧
    c' = runReward c pid ms sg ix

/-- Execute REAL compiled `Percolator.RewardModule.dispatch` under a custom CPI handler `cpi`
    and linked-callee list `linked`, committing on `.ok ()`. -/
abbrev runRewardWithCpi (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Chain :=
  match Percolator.RewardModule.dispatch ACC_MEM_LO
      { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked } with
  | .ok () s' => commitTx c ms sg s'
  | .err _ _ => c

abbrev rewardWithCpiOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpi : VerifyCpiHandler) (linked : List (List UInt8)) : Bool :=
  Contract.succeeded (Percolator.RewardModule.dispatch ACC_MEM_LO
    { serializeTxWithCpi c ms sg ix pid cpi with linkedCalleeProgs := linked })

/-- One passing fee-funded Op 1 (`StartEpoch`) step targeting `cfgKey` under any CPI handler `cpi`
    (discharged by real 2-level linked `Percolator.Core.dispatch` Op 21 -> SPL `TransferChecked`
    in `Percolator.Reward.CrossAudit`): Agave's `sysInvokeSignedC` write-window isolation protects
    `cfg`, `epochAcc`, and all other `pid`-owned accounts, while callee slots `{2, 3, 6}` remain
    non-`pid`-owned and `quoteVault` (`slot 7`) remains live (`165B`, writable). -/
def RewardFundedStartStep (pid cfgKey : Pubkey) (c c' : Chain) : Prop :=
  ∃ ms ix cpi linked, ∃ hLen : 10 ≤ ms.length,
    LocalTxSetup c ms [] ix pid ∧ RewardLive c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧
    (ms.head?.map TxAccMeta.key) = some cfgKey ∧
    (ms[7]'(by omega)).isWritable = true ∧
    (∀ i ∈ [2, 3, 6], ∀ h : i < ms.length,
      (c.acctOrEmpty (ms[i]'h).key).owner ≠ pid ∧
      (c'.acctOrEmpty (ms[i]'h).key).owner ≠ pid) ∧
    (∃ qv', c'.accts (ms[7]'(by omega)).key = some qv' ∧ qv'.data.size = 165) ∧
    rewardWithCpiOk c pid ms [] ix cpi linked = true ∧
    c' = runRewardWithCpi c pid ms [] ix cpi linked

/-- Reachable chains starting from any passing `InitReward` (Op 0) genesis state across monotonic
    slot advancement, fee-funded `StartEpoch` CPI steps, and `defaultCpiHandler` ops (`Op 1`–`Op 4`). -/
inductive RewardReachable (pid cfgKey : Pubkey) : Chain → Prop
  | genesis (c0 : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
      AgaveTxBounds c0 ms sg ix → RewardLive c0 ms →
      0 < ix.size → byteArrayRead ix 0 = 0 →
      (ms.head?.map TxAccMeta.key) = some cfgKey →
      FreshRewardReceipts c0 pid cfgKey →
      rewardOk c0 pid ms sg ix = true →
      RewardReachable pid cfgKey (runReward c0 pid ms sg ix)
  | advanceSlot {c : Chain} (s' : UInt64) :
      RewardReachable pid cfgKey c → c.slot ≤ s' →
      RewardReachable pid cfgKey { c with slot := s' }
  | startEpochFunded {c c' : Chain} :
      RewardReachable pid cfgKey c → RewardFundedStartStep pid cfgKey c c' →
      RewardReachable pid cfgKey c'
  | step {c c' : Chain} :
      RewardReachable pid cfgKey c → RewardOpStep pid cfgKey c c' →
      RewardReachable pid cfgKey c'

/-- Every state reachable from `InitReward` across any sequence of `StartEpoch`, `SubmitBid`,
    `SettleEpoch`, and `ClaimQuote` transactions satisfies `RewardLedger`, and any settled
    tracked epoch + live receipt in a `RewardLedger` state immediately satisfies the budget
    and vault-solvency premises required by `ClaimQuoteForwardLiveness`. -/
def RewardLedgerReachable : Prop :=
  (∀ pid cfgKey c, RewardReachable pid cfgKey c → ∃ tracked, RewardLedger c pid cfgKey tracked) ∧
  (∀ pid cfgKey c tracked te rk cfg0 ep0 rec0,
    RewardLedger c pid cfgKey tracked → te ∈ tracked → rk ∈ te.liveRecs →
    c.accts cfgKey = some cfg0 → c.accts te.epKey = some ep0 → c.accts rk = some rec0 →
    epSettled ep0.data = 1 →
    ClaimBudget cfg0 ep0 rec0 (c.acctOrEmpty (rewQuoteVault cfg0.data)).splAmount.toNat)

/-- Composed reachable-state bidder exit liveness (`#254`): `RewardReachable pid cfg c` supplies
    the `RewardLedger` solvency & budget invariants automatically, and given local tx/SPL/PDA setup
    and overflow headroom (`rollover + dust`, rent refund, `dstTok + pay`), `ClaimQuote` succeeds. -/
def ReachableClaimQuoteForwardLiveness : Prop :=
  ∀ c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 m0,
    let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    let pay := claimPayU64 ep0 rec0
    let dust := claimDustU64 ep0 rec0
    RewardReachable pid cfg c → LocalTxSetup c ms [bidder] claimQuoteIx pid → RewardLive c ms →
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧ c.accts rec = some rec0 ∧
    c.accts bidder = some bid0 ∧ c.accts qVault = some v0 ∧ c.accts dstTok = some dst0 ∧
    c.accts qMint = some m0 →
    cfg0.lamports ≠ 0 ∧ ep0.lamports ≠ 0 ∧ bid0.lamports ≠ 0 ∧
    rec0.owner = pid ∧ rec0.data.size = BidOff.size.toNat ∧
    bidMagic rec0.data = MAGIC_BID ∧ bidCfg rec0.data = cfg ∧
    bidEpochAcc rec0.data = ep ∧ bidBidder rec0.data = bidder ∧ epSettled ep0.data = 1 ∧
    qVault = rewQuoteVault cfg0.data ∧ qMint = rewQuoteMint cfg0.data ∧
    m0.owner = splTokenProgId ∧ v0.owner = splTokenProgId →
    (rewRolloverQuote cfg0.data).toNat + dust.toNat < 2 ^ 64 ∧
    bid0.lamports.toNat + rec0.lamports.toNat < 2 ^ 64 →
    (0 < pay →
      RewPdaReady cfg auth pid (rewPdaBump cfg0.data) ∧ RewSplSrcReady v0 qMint auth ∧
      RewSplMintReady m0 (rewQuoteDecimals cfg0.data) ∧ RewSplDstReady dst0 qMint ∧
      dst0.splAmount.toNat + pay.toNat < 2 ^ 64) →
    ClaimQuotePostOk c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per new promise) -/

/-- Non-vacuity witness for `SettleEpochForwardLiveness` with `totBids > 0` in BOTH
    `burnMode = 0` (Burn) AND `burnMode = 1` (Sink). -/
def SettleEpochForwardLivenessNV : Prop :=
  (∃ c pid cfg ep auth tEscrow tMint cfg0 ep0 esc0 mint0 esc' mint',
    let ms := settleEpochMetas cfg ep auth tEscrow tMint splTokenProgId
    let c' := runReward c pid ms [] settleEpochIx
    LocalTxSetup c ms [] settleEpochIx pid ∧ SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 ∧
    rewBurnMode cfg0.data = 0 ∧ 0 < epTotalBids ep0.data ∧
    c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧
    rewardOk c pid ms [] settleEpochIx = true ∧ SettlePostBook c' cfg ep cfg0 ep0 ∧
    c'.accts tEscrow = some esc' ∧ c'.accts tMint = some mint' ∧
    esc'.splAmount = esc0.splAmount - epTotalBids ep0.data ∧
    splMintSupply mint'.data = splMintSupply mint0.data - epTotalBids ep0.data) ∧
  (∃ c pid cfg ep auth tEscrow tMint sink cfg0 ep0 esc0 mint0 sink0 esc' sink',
    let ms := settleEpochSinkMetas cfg ep auth tEscrow tMint splTokenProgId sink
    let c' := runReward c pid ms [] settleEpochIx
    LocalTxSetup c ms [] settleEpochIx pid ∧ SettlePreReady c pid cfg ep tEscrow tMint cfg0 ep0 ∧
    rewBurnMode cfg0.data = 1 ∧ sink = rewBurnSinkTok cfg0.data ∧ 0 < epTotalBids ep0.data ∧
    c.accts tEscrow = some esc0 ∧ c.accts tMint = some mint0 ∧ c.accts sink = some sink0 ∧
    rewardOk c pid ms [] settleEpochIx = true ∧ SettlePostBook c' cfg ep cfg0 ep0 ∧
    c'.accts tEscrow = some esc' ∧ c'.accts sink = some sink' ∧
    esc'.splAmount = esc0.splAmount - epTotalBids ep0.data ∧
    sink'.splAmount = sink0.splAmount + epTotalBids ep0.data)

/-- Non-vacuity witness for `ClaimQuoteForwardLiveness` with `pay > 0`. -/
def ClaimQuoteForwardLivenessNV : Prop :=
  ∃ c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 m0
      cfg' ep' bid' v' dst',
    let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    let c' := runReward c pid ms [bidder] claimQuoteIx
    let pay := claimPayU64 ep0 rec0
    LocalTxSetup c ms [bidder] claimQuoteIx pid ∧
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧ c.accts rec = some rec0 ∧
    c.accts bidder = some bid0 ∧ c.accts qVault = some v0 ∧ c.accts dstTok = some dst0 ∧
    c.accts qMint = some m0 ∧ 0 < pay ∧ rewardOk c pid ms [bidder] claimQuoteIx = true ∧
    c'.accts rec = none ∧ c'.accts cfg = some cfg' ∧ c'.accts ep = some ep' ∧
    c'.accts bidder = some bid' ∧ c'.accts qVault = some v' ∧ c'.accts dstTok = some dst' ∧
    bid'.lamports = bid0.lamports + rec0.lamports ∧
    v'.splAmount = v0.splAmount - pay ∧ dst'.splAmount = dst0.splAmount + pay

/-- Connected 5-step Genesis-to-Claim NV witness for `RewardLedgerReachable` &
    `ReachableClaimQuoteForwardLiveness`: `InitReward` genesis (`c1`) -> fee-funded `StartEpoch`
    (`c2`) -> `SubmitBid` (`c3`) -> `advanceSlot` (`c4`) -> `SettleEpoch` (`c5`, `totBids > 0`) ->
    `ClaimQuote` (`c6`, `pay > 0`, receipt reaped, 100% rent refund, exact SPL debit/credit). -/
def RewardLedgerReachableNV : Prop :=
  ∃ pid cfg ep rec bidder auth qVault dstTok qMint
      c1 c2 c3 c4 c5 cfg5 ep5 rec5 bid5 v5 dst5 m5 tracked5 tracked6,
    let msClaim := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    let c6 := runReward c5 pid msClaim [bidder] claimQuoteIx
    RewardReachable pid cfg c1 ∧ rewActiveQuote (c1.acctOrEmpty cfg).data = 0 ∧
    RewardFundedStartStep pid cfg c1 c2 ∧ 0 < rewActiveQuote (c2.acctOrEmpty cfg).data ∧
    RewardOpStep pid cfg c2 c3 ∧ 0 < epTotalBids (c3.acctOrEmpty ep).data ∧
    c3.slot ≤ c4.slot ∧ c4 = { c3 with slot := c4.slot } ∧
    RewardOpStep pid cfg c4 c5 ∧ RewardReachable pid cfg c5 ∧ RewardLedger c5 pid cfg tracked5 ∧
    c5.accts cfg = some cfg5 ∧ c5.accts ep = some ep5 ∧ c5.accts rec = some rec5 ∧
    c5.accts bidder = some bid5 ∧ c5.accts qVault = some v5 ∧ c5.accts dstTok = some dst5 ∧
    c5.accts qMint = some m5 ∧ epSettled ep5.data = 1 ∧ 0 < epTotalBids ep5.data ∧
    0 < claimPayU64 ep5 rec5 ∧
    ClaimQuotePostOk c5 pid cfg ep rec bidder auth qVault dstTok qMint cfg5 ep5 rec5 bid5 v5 dst5 ∧
    RewardReachable pid cfg c6 ∧ RewardLedger c6 pid cfg tracked6

/-- Bundle of Issue #254 liveness & ledger promises paired 1-to-1 with NV witnesses. -/
def RewardLivenessPromises : Prop :=
  SettleEpochForwardLiveness ∧ ClaimQuoteForwardLiveness ∧
  RewardLedgerReachable ∧ ReachableClaimQuoteForwardLiveness ∧
  SettleEpochForwardLivenessNV ∧ ClaimQuoteForwardLivenessNV ∧ RewardLedgerReachableNV

end Percolator.Reward.Audit
