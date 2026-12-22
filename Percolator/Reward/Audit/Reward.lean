import Percolator.Reward.Audit.RewardBase
import Percolator.Reward.Audit.RewardInitBid
import Percolator.Reward.Audit.RewardLiveness

/-!
# Percolator.Reward.Audit.Reward

Master user-facing audit contract for all 5 opcodes (`Op 0`–`Op 4`) directly over REAL compiled
`Percolator.RewardModule.dispatch` (`executeChainTxn c pid dispatch ms sg ix`), bundling all 13
universal promises (10 per-op conservation/auth promises + 3 Issue `#254` bidder exit liveness &
reachable-state ledger promises) paired 1-to-1 with 13 concrete outer-existential (`∃`) non-vacuity
witnesses. Zero `Percolator.Core` imports live in `Percolator/Reward/Audit/` (cross-program
Core↔Reward fee-funded `StartEpoch` lives in `Percolator/Reward/CrossAudit.lean`).

Scope note: `runReward` / `rewardOk` execute `Percolator.RewardModule.dispatch` under
`defaultCpiHandler` (classic SPL Token v1 CPI semantics — Token-2022 CPI coverage tracks `#250`).

## Named Trust Assumptions
- **`ClockSysvar`:** The Solana runtime Clock sysvar supplies the chain slot `c.slot`.
- **`PermissionlessCrank`:** Any keeper or bidder may invoke `StartEpoch` (Op 1) and
  `SettleEpoch` (Op 3) once the funding / slot-expiry gates are met.
- **`SplTokenProgram`:** Classic SPL Token v1 executes `TransferChecked` / `Burn` CPIs as
  modeled by `defaultCpiHandler`.
-/
namespace Percolator.Reward.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.RewardModule

/-! ### Promise 1: `StartEpoch` Vault Pinning, Pot Conservation & Terminal Drain (Op 1) -/

/-- Any passing Op 1 (`StartEpoch`) on REAL `Percolator.RewardModule.dispatch` (under
    `defaultCpiHandler`) checks all 10 accounts, verifies no epoch is currently active
    (`activeQuote = 0`), validates the fresh `EpochState` (`magic = 0`), pins `percProg`, `dex`,
    `mkt`, `quoteMint`, `quoteVault` to `RewardCfg`, verifies `quoteVault` is owned by `rewAuthPda`,
    enforces `availMkt = 0` (live Core `ClaimReward` CPI requires a non-default CPI handler),
    enforces the handler funding gate `totalPot ≥ minBatch ∨ (mktTerminal ∧ 0 < totalPot)`
    (where `mktTerminal := !mktLive || status == STATUS_RESOLVED`, and `minBatch ≥ 1` is an
    `InitReward` pre-state invariant), conserves `activeQuote' + rolloverQuote' = totalPot` in
    exact `Nat` arithmetic with `epoch'.quotePot = activeQuote'`, and on terminal dust
    (`mktTerminal ∧ (totalPot < minBatch ∨ totalPot = 1)`) clears 100% with `virtBids' = 0` and
    `rolloverQuote' = 0`. -/
def StartEpochConservesPotAndClearsTerminal : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → RewardLive c ms →
    0 < ix.size → byteArrayRead ix 0 = 1 → rewardOk c pid ms sg ix = true →
    ∃ cfg ep dex mkt auth qMint dVault qVault qTok perc rest cfg' ep',
      ms = cfg :: ep :: dex :: mkt :: auth :: qMint :: dVault :: qVault :: qTok :: perc :: rest ∧
      let c0 := (c.acctOrEmpty cfg.key).data
      let e0 := (c.acctOrEmpty ep.key).data
      let m0 := (c.acctOrEmpty mkt.key).data
      let mktLive :=
        (c.acctOrEmpty mkt.key).owner == perc.key && m0.size == MktOff.size.toNat &&
        byteArrayReadU32 m0 MktOff.magic.toNat == MAGIC_MARKET &&
        byteArrayReadPubkey m0 MktOff.dex.toNat == dex.key &&
        byteArrayReadU64 m0 MktOff.marketId.toNat == rewMarketId c0 &&
        byteArrayReadPubkey m0 MktOff.rewardRecipient.toNat == auth.key
      let mktTerminal := !mktLive || byteArrayRead m0 MktOff.status.toNat == STATUS_RESOLVED
      let availMkt := if mktLive then byteArrayReadU64 m0 MktOff.rewardAccrued.toNat else 0
      let totalPot := rewRolloverQuote c0
      rewMagic c0 = MAGIC_REWARD ∧ epMagic e0 = 0 ∧ rewActiveQuote c0 = 0 ∧
      perc.key = rewPercProg c0 ∧ dex.key = rewDex c0 ∧ mkt.key = rewMarket c0 ∧
      qMint.key = rewQuoteMint c0 ∧ qVault.key = rewQuoteVault c0 ∧
      (c.acctOrEmpty qVault.key).splOwner = auth.key ∧
      availMkt = 0 ∧
      (totalPot ≥ rewMinBatch c0 ∨ (mktTerminal = true ∧ 0 < totalPot)) ∧
      (runReward c pid ms sg ix).accts cfg.key = some cfg' ∧
      (runReward c pid ms sg ix).accts ep.key = some ep' ∧
      epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      rewActiveQuote cfg'.data + rewRolloverQuote cfg'.data = totalPot ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat = totalPot.toNat ∧
      (mktTerminal = true ∧ (totalPot < rewMinBatch c0 ∨ totalPot = 1) →
        0 < totalPot ∧ epVirtBids ep'.data = 0 ∧
        epQuotePot ep'.data = totalPot ∧ rewActiveQuote cfg'.data = totalPot ∧
        rewRolloverQuote cfg'.data = 0)

/-! ### Promise 2: `StartEpoch` Rejects Overlapping Active Epoch (Op 1) -/

/-- Op 1 (`StartEpoch`) rejects any call while an epoch is already active (`activeQuote ≠ 0`),
    leaving all chain accounts unchanged. -/
def StartEpochRejectsActiveEpoch : Prop :=
  ∀ c pid cfg rest sg ix,
    let ms := cfg :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 1 →
    rewActiveQuote (c.acctOrEmpty cfg.key).data ≠ 0 →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Promise 3: `SettleEpoch` `xy = k` Clearing, Conservation & Rate Calibration (Op 3) -/

/-- Any passing Op 3 (`SettleEpoch`) on REAL `Percolator.RewardModule.dispatch` checks the active
    unsettled epoch, verifies `endSlot ≤ c.slot` and pinned `targetEscrow` / `targetMint` /
    `targetTokProg`, marks `settled = 1`, clears `activeQuote = 0`, computes the exact uniform
    `xy = k` clearing payout `quotePaid = floor(Q * B / (B + B_virt))`, updates
    `rolloverQuote' = rolloverQuote + (Q - quotePaid)` and `pendingClaims' = pendingClaims + quotePaid`
    without `UInt64` overflow, conserves the 3-bucket sum
    `activeQuote' + rolloverQuote' + pendingClaims' = activeQuote + rolloverQuote + pendingClaims`
    in exact `Nat` arithmetic whenever the pre-state invariant `activeQuote = quotePot` holds, and
    keeps `reserveRateE6` in `[MIN_RATE_E6, MAX_RATE_E6]` whenever pre-state `reserveRateE6` lies
    in `[MIN_RATE_E6, MAX_RATE_E6]`. Across all bid lists, individual `ClaimQuote` payouts never
    exceed `quotePaid ≤ Q`. -/
def SettleEpochClearingAndConservation : Prop :=
  (∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → RewardSplLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = 3 → rewardOk c pid ms sg ix = true →
    ∃ cfg ep auth tEscrow tMint tTok rest cfg' ep',
      ms = cfg :: ep :: auth :: tEscrow :: tMint :: tTok :: rest ∧
      let c0 := (c.acctOrEmpty cfg.key).data
      let e0 := (c.acctOrEmpty ep.key).data
      let qPot := epQuotePot e0
      let totBids := epTotalBids e0
      let virtBids := epVirtBids e0
      0 < rewActiveQuote c0 ∧ ep.key = rewActiveEpochAcc c0 ∧
      epSettled e0 = 0 ∧ epEndSlot e0 ≤ c.slot ∧
      tEscrow.key = rewTargetEscrow c0 ∧ tMint.key = rewTargetMint c0 ∧
      tTok.key = rewTargetTokProg c0 ∧
      (runReward c pid ms sg ix).accts cfg.key = some cfg' ∧
      (runReward c pid ms sg ix).accts ep.key = some ep' ∧
      epSettled ep'.data = 1 ∧
      (epQuotePaid ep'.data).toNat = epochQuotePaidNat qPot.toNat totBids.toNat virtBids.toNat ∧
      (epQuotePaid ep'.data).toNat ≤ qPot.toNat ∧
      rewActiveQuote cfg'.data = 0 ∧
      rewRolloverQuote cfg'.data = rewRolloverQuote c0 + (qPot - epQuotePaid ep'.data) ∧
      (rewRolloverQuote c0).toNat + (qPot - epQuotePaid ep'.data).toNat < 2 ^ 64 ∧
      rewPendingClaims cfg'.data = rewPendingClaims c0 + epQuotePaid ep'.data ∧
      (rewPendingClaims c0).toNat + (epQuotePaid ep'.data).toNat < 2 ^ 64 ∧
      (rewActiveQuote c0 = qPot →
        (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat +
          (rewPendingClaims cfg'.data).toNat =
        (rewActiveQuote c0).toNat + (rewRolloverQuote c0).toNat +
          (rewPendingClaims c0).toNat) ∧
      (MIN_RATE_E6 ≤ rewReserveRate c0 → rewReserveRate c0 ≤ MAX_RATE_E6 →
        MIN_RATE_E6 ≤ rewReserveRate cfg'.data ∧ rewReserveRate cfg'.data ≤ MAX_RATE_E6) ∧
      (totBids = 0 →
        epQuotePaid ep'.data = 0 ∧
        rewRolloverQuote cfg'.data = rewRolloverQuote c0 + qPot ∧
        rewPendingClaims cfg'.data = rewPendingClaims c0 ∧
        (∀ k, k ≠ cfg.key → k ≠ ep.key → (runReward c pid ms sg ix).accts k = c.accts k))) ∧
  (∀ Q Bv (bids : List Nat),
    (bids.map (fun b => batchPayoutNat Q b bids.sum Bv)).sum ≤ epochQuotePaidNat Q bids.sum Bv ∧
    epochQuotePaidNat Q bids.sum Bv ≤ Q) ∧
  (∀ Q B Bv, B + Bv > 0 → (Bv + B) * epochRolloverNat Q B Bv ≥ Bv * Q)

/-! ### Promise 4: `SettleEpoch` Rejects Early, Settled, or Inactive Epochs (Op 3) -/

/-- Op 3 (`SettleEpoch`) rejects any call before `endSlot`, on an already-settled epoch, or when
    no epoch is active (`activeQuote = 0`), leaving all chain accounts unchanged. -/
def SettleEpochRejectsEarlyOrSettled : Prop :=
  ∀ c pid cfg ep rest sg ix,
    let ms := cfg :: ep :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 3 →
    (rewActiveQuote (c.acctOrEmpty cfg.key).data = 0 ∨
      epSettled (c.acctOrEmpty ep.key).data ≠ 0 ∨
      c.slot < epEndSlot (c.acctOrEmpty ep.key).data) →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts

/-! ### Promise 5: `ClaimQuote` Payout, Receipt Auto-Close, Rent Refund & Auth (Op 4) -/

/-- Any passing Op 4 (`ClaimQuote`) on REAL `Percolator.RewardModule.dispatch` (under distinct-key
    `LocalTxSetup`) enforces bidder signature, settled epoch (`settled = 1`), valid `BidReceipt`
    bound to `(cfg, ep, bidder, epochId)`, pinned `quoteVault = cfg.quoteVault` and
    `quoteMint = cfg.quoteMint`, permanent closure and reaping of `bidReceipt`
    (`accts bidReceipt.key = none`), overflow-free 100% rent refund to `bidder`, overflow-free
    monotonic `claimedBids` bounded by `totalBids`, monotonic `claimedQuote` with exact final-claim
    dust transfer into `rolloverQuote` and exact `Nat` liability conservation
    `pendingClaims' + rolloverQuote' + pay = pendingClaims + rolloverQuote`, and (for classic SPL
    Token v1 with positive payout) exact `quoteVault` debit and `bidderQuoteTok` credit.
    (Alias rejection without `Nodup` is proved separately under `AgaveTxBounds` in
    `ClaimQuoteRejectsUnauthorizedOrUnsettled`.) -/
def ClaimQuotePayoutAndReceiptClose : Prop :=
  ∀ c pid ms sg ix,
    LocalTxSetup c ms sg ix pid → RewardSplLive c ms → pid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = 4 → rewardOk c pid ms sg ix = true →
    ∃ cfg ep rec bidder auth qVault dstTok qMint qTok rest cfg' ep' bid',
      ms = cfg :: ep :: rec :: bidder :: auth :: qVault :: dstTok :: qMint :: qTok :: rest ∧
      let c0 := (c.acctOrEmpty cfg.key).data
      let e0 := (c.acctOrEmpty ep.key).data
      let r0 := (c.acctOrEmpty rec.key).data
      let pay : UInt64 := UInt64.ofNat
        (batchPayoutNat (epQuotePot e0).toNat (bidAmount r0).toNat
          (epTotalBids e0).toNat (epVirtBids e0).toNat)
      bidder.key ∈ sg ∧
      epSettled e0 = 1 ∧ bidMagic r0 = MAGIC_BID ∧
      bidCfg r0 = cfg.key ∧ bidEpochAcc r0 = ep.key ∧
      bidBidder r0 = bidder.key ∧ bidEpochId r0 = epEpochId e0 ∧
      qVault.key = rewQuoteVault c0 ∧ qMint.key = rewQuoteMint c0 ∧
      (runReward c pid ms sg ix).accts rec.key = none ∧
      (runReward c pid ms sg ix).accts bidder.key = some bid' ∧
      bid'.lamports = (c.acctOrEmpty bidder.key).lamports + (c.acctOrEmpty rec.key).lamports ∧
      (c.acctOrEmpty bidder.key).lamports.toNat + (c.acctOrEmpty rec.key).lamports.toNat < 2 ^ 64 ∧
      (runReward c pid ms sg ix).accts cfg.key = some cfg' ∧
      (runReward c pid ms sg ix).accts ep.key = some ep' ∧
      epClaimedBids ep'.data = epClaimedBids e0 + bidAmount r0 ∧
      (epClaimedBids e0).toNat + (bidAmount r0).toNat < 2 ^ 64 ∧
      epClaimedBids ep'.data ≤ epTotalBids e0 ∧
      (epClaimedQuote e0).toNat + pay.toNat ≤ (epClaimedQuote ep'.data).toNat ∧
      (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote c0).toNat +
          ((epClaimedQuote ep'.data).toNat - ((epClaimedQuote e0).toNat + pay.toNat)) ∧
      (0 < epTotalBids e0 ∧ epClaimedBids ep'.data = epTotalBids e0 →
        epClaimedQuote ep'.data = epQuotePaid e0 ∧
        (epClaimedQuote e0).toNat + pay.toNat ≤ (epQuotePaid e0).toNat ∧
        (rewRolloverQuote cfg'.data).toNat =
          (rewRolloverQuote c0).toNat +
            ((epQuotePaid e0).toNat - ((epClaimedQuote e0).toNat + pay.toNat))) ∧
      (epTotalBids e0 = 0 ∨ epClaimedBids ep'.data ≠ epTotalBids e0 →
        epClaimedQuote ep'.data = epClaimedQuote e0 + pay ∧
        rewRolloverQuote cfg'.data = rewRolloverQuote c0) ∧
      (rewPendingClaims cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat + pay.toNat =
        (rewPendingClaims c0).toNat + (rewRolloverQuote c0).toNat ∧
      (qTok.key = splTokenProgId → 0 < pay →
        (∃ v', (runReward c pid ms sg ix).accts qVault.key = some v' ∧
          pay.toNat ≤ (c.acctOrEmpty qVault.key).splAmount.toNat ∧
          v'.splAmount = (c.acctOrEmpty qVault.key).splAmount - pay) ∧
        (∃ dst', (runReward c pid ms sg ix).accts dstTok.key = some dst' ∧
          (c.acctOrEmpty dstTok.key).splAmount.toNat + pay.toNat < 2 ^ 64 ∧
          dst'.splAmount = (c.acctOrEmpty dstTok.key).splAmount + pay)) ∧
      (∀ k, k ≠ cfg.key → k ≠ ep.key → k ≠ rec.key → k ≠ bidder.key →
        k ≠ qVault.key → k ≠ dstTok.key →
        (runReward c pid ms sg ix).accts k = c.accts k)

/-! ### Promise 6: `ClaimQuote` Rejects Unauthorized, Unsettled, Closed, or Aliased Accounts (Op 4) -/

/-- Op 4 (`ClaimQuote`) rejects any unsigned call, unsettled epoch, closed/wrong-magic receipt,
    wrong bidder, or aliased `(bidReceipt, bidder)` / `(quoteVault, bidderQuoteTok)` accounts
    (the latter proved over `AgaveTxBounds` WITHOUT assuming distinct keys), leaving all chain
    accounts unchanged. -/
def ClaimQuoteRejectsUnauthorizedOrUnsettled : Prop :=
  (∀ c pid cfg ep rec bidder rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: rest
    LocalTxSetup c ms sg ix pid → 0 < ix.size → byteArrayRead ix 0 = 4 →
    (bidder.key ∉ sg ∨ epSettled (c.acctOrEmpty ep.key).data ≠ 1 ∨
      bidMagic (c.acctOrEmpty rec.key).data ≠ MAGIC_BID ∨
      bidBidder (c.acctOrEmpty rec.key).data ≠ bidder.key) →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts) ∧
  (∀ c pid cfg ep rec bidder auth qVault dstTok qMint qTok rest sg ix,
    let ms := cfg :: ep :: rec :: bidder :: auth :: qVault :: dstTok :: qMint :: qTok :: rest
    AgaveTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 4 →
    (rec.key = bidder.key ∨ qVault.key = dstTok.key) →
    rewardOk c pid ms sg ix = false ∧ (runReward c pid ms sg ix).accts = c.accts)

/-! ### Concrete Outer-Existential Non-Vacuity Witnesses (1 per promise) -/

def StartEpochConservesPotAndClearsTerminalNV : Prop :=
  ∃ c pid cfg ep dex mkt auth qMint dVault qVault qTok perc cfg0 ep0 cfg' ep',
    let ms := startEpochMetas cfg ep dex mkt auth qMint dVault qVault qTok perc
    LocalTxSetup c ms [] startEpochIx pid ∧ RewardLive c ms ∧
    0 < startEpochIx.size ∧ byteArrayRead startEpochIx 0 = 1 ∧
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧
    rewActiveQuote cfg0.data = 0 ∧ 0 < rewRolloverQuote cfg0.data ∧
    rewRolloverQuote cfg0.data < rewMinBatch cfg0.data ∧
    rewardOk c pid ms [] startEpochIx = true ∧
    (runReward c pid ms [] startEpochIx).accts cfg = some cfg' ∧
    (runReward c pid ms [] startEpochIx).accts ep = some ep' ∧
    epVirtBids ep'.data = 0 ∧
    epQuotePot ep'.data = rewRolloverQuote cfg0.data ∧
    rewActiveQuote cfg'.data = rewRolloverQuote cfg0.data ∧
    rewRolloverQuote cfg'.data = 0

def StartEpochRejectsActiveEpochNV : Prop :=
  ∃ cBad cGood pid cfg ep dex mkt auth qMint dVault qVault qTok perc cfgBad cfgGood,
    let ms := startEpochMetas cfg ep dex mkt auth qMint dVault qVault qTok perc
    LocalTxSetup cBad ms [] startEpochIx pid ∧ LocalTxSetup cGood ms [] startEpochIx pid ∧
    0 < startEpochIx.size ∧ byteArrayRead startEpochIx 0 = 1 ∧
    cBad.accts cfg = some cfgBad ∧ rewActiveQuote cfgBad.data ≠ 0 ∧
    cGood.accts cfg = some cfgGood ∧ rewActiveQuote cfgGood.data = 0 ∧
    rewardOk cBad pid ms [] startEpochIx = false ∧
    (runReward cBad pid ms [] startEpochIx).accts = cBad.accts ∧
    rewardOk cGood pid ms [] startEpochIx = true

def SettleEpochClearingAndConservationNV : Prop :=
  ∃ c pid cfg ep auth tEscrow tMint tTok cfg0 ep0 cfg' ep',
    let ms := settleEpochMetas cfg ep auth tEscrow tMint tTok
    LocalTxSetup c ms [] settleEpochIx pid ∧ RewardSplLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < settleEpochIx.size ∧ byteArrayRead settleEpochIx 0 = 3 ∧
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧
    epSettled ep0.data = 0 ∧ 0 < rewActiveQuote cfg0.data ∧
    rewardOk c pid ms [] settleEpochIx = true ∧
    (runReward c pid ms [] settleEpochIx).accts cfg = some cfg' ∧
    (runReward c pid ms [] settleEpochIx).accts ep = some ep' ∧
    epSettled ep'.data = 1 ∧ rewActiveQuote cfg'.data = 0 ∧
    rewRolloverQuote cfg'.data = rewRolloverQuote cfg0.data + epQuotePot ep0.data

def SettleEpochRejectsEarlyOrSettledNV : Prop :=
  ∃ cEarly cReady pid cfg ep auth tEscrow tMint tTok ep0,
    let ms := settleEpochMetas cfg ep auth tEscrow tMint tTok
    LocalTxSetup cEarly ms [] settleEpochIx pid ∧ LocalTxSetup cReady ms [] settleEpochIx pid ∧
    0 < settleEpochIx.size ∧ byteArrayRead settleEpochIx 0 = 3 ∧
    cEarly.accts = cReady.accts ∧ cEarly.accts ep = some ep0 ∧
    cEarly.slot < epEndSlot ep0.data ∧ epEndSlot ep0.data ≤ cReady.slot ∧
    rewardOk cEarly pid ms [] settleEpochIx = false ∧
    (runReward cEarly pid ms [] settleEpochIx).accts = cEarly.accts ∧
    rewardOk cReady pid ms [] settleEpochIx = true

def ClaimQuotePayoutAndReceiptCloseNV : Prop :=
  ∃ c pid cfg ep rec bidder auth qVault dstTok qMint cfg0 ep0 rec0 bid0 v0 dst0 cfg' ep' bid' v' dst',
    let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    LocalTxSetup c ms [bidder] claimQuoteIx pid ∧ RewardSplLive c ms ∧ pid ≠ splToken2022ProgId ∧
    0 < claimQuoteIx.size ∧ byteArrayRead claimQuoteIx 0 = 4 ∧
    c.accts cfg = some cfg0 ∧ c.accts ep = some ep0 ∧
    c.accts rec = some rec0 ∧ c.accts bidder = some bid0 ∧
    c.accts qVault = some v0 ∧ c.accts dstTok = some dst0 ∧
    rewardOk c pid ms [bidder] claimQuoteIx = true ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts rec = none ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts bidder = some bid' ∧
    bid'.lamports = bid0.lamports + rec0.lamports ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts cfg = some cfg' ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts ep = some ep' ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts qVault = some v' ∧
    (runReward c pid ms [bidder] claimQuoteIx).accts dstTok = some dst' ∧
    v'.splAmount < v0.splAmount ∧ dst0.splAmount < dst'.splAmount

def ClaimQuoteRejectsUnauthorizedOrUnsettledNV : Prop :=
  ∃ c pid cfg ep rec bidder auth qVault dstTok qMint rec0,
    let ms := claimQuoteMetas cfg ep rec bidder auth qVault dstTok qMint splTokenProgId
    LocalTxSetup c ms [] claimQuoteIx pid ∧ LocalTxSetup c ms [bidder] claimQuoteIx pid ∧
    0 < claimQuoteIx.size ∧ byteArrayRead claimQuoteIx 0 = 4 ∧
    c.accts rec = some rec0 ∧ bidBidder rec0.data = bidder ∧
    rewardOk c pid ms [] claimQuoteIx = false ∧
    (runReward c pid ms [] claimQuoteIx).accts = c.accts ∧
    rewardOk c pid ms [bidder] claimQuoteIx = true

/-! ### Master Audit Bundle (All 5 Opcodes: Op 0–Op 4, 13 Promises + 13 Paired NV Witnesses) -/

def RewardPromises : Prop :=
  InitRewardBindsConfigAndPda ∧ InitRewardRejectsBadAuthPdaOrReinit ∧
  StartEpochConservesPotAndClearsTerminal ∧ StartEpochRejectsActiveEpoch ∧
  SubmitBidTransfersEscrowAndCreditsReceipt ∧ SubmitBidRejectsBadAuthClosedOrAliased ∧
  SettleEpochClearingAndConservation ∧ SettleEpochRejectsEarlyOrSettled ∧
  ClaimQuotePayoutAndReceiptClose ∧ ClaimQuoteRejectsUnauthorizedOrUnsettled ∧
  InitRewardBindsConfigAndPdaNV ∧ InitRewardRejectsBadAuthPdaOrReinitNV ∧
  StartEpochConservesPotAndClearsTerminalNV ∧ StartEpochRejectsActiveEpochNV ∧
  SubmitBidTransfersEscrowAndCreditsReceiptNV ∧ SubmitBidRejectsBadAuthClosedOrAliasedNV ∧
  SettleEpochClearingAndConservationNV ∧ SettleEpochRejectsEarlyOrSettledNV ∧
  ClaimQuotePayoutAndReceiptCloseNV ∧ ClaimQuoteRejectsUnauthorizedOrUnsettledNV ∧
  RewardLivenessPromises

end Percolator.Reward.Audit
