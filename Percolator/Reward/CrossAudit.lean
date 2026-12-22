import Percolator.Reward.Audit.Reward
import Percolator.Core.Audit.BufferAndIns
import Percolator.Audit.CrossProgramCustody
import LeanSVM.Verify.CalleeLinkDepth

/-!
# Percolator.Reward.CrossAudit

Cross-program audit promises composing `Percolator.RewardModule` Op 1 (`StartEpoch`) and
`RewardLedger` with `Percolator.Core`'s Audit contract (`ClaimRewardBooksAndAuth`, Op 21
`ClaimReward`).

Kept strictly outside `Percolator/Reward/Audit/` (and NEVER imported by
`Percolator/Reward/Audit/Reward.lean`) so `Percolator/Reward/Audit/` retains **zero**
`Percolator.Core` imports and stays smaller than `Percolator/RewardModule.lean`.

## Promises & Witnesses
1. **`FeeFundedStartEpochViaCore`:**
   - **Part 1 (Universal Core Op 21 Books/Auth -> `RewardLedger` Funding & Preservation):** Composing
     directly with `Percolator.Core.Audit.ClaimRewardBooksAndAuth` (`claimRewardBooksAndAuth_proved`),
     any passing standalone Core Op 21 (`ClaimReward`) into `cfg.quoteVault` (under explicit account
     separation from `cfgKey`/tracked epochs/tracked receipts and post-state non-receipt exclusions on
     `{dex, mkt, dexVault, qv}`) debits `mkt.rewardAccrued`, `dex.totalRewards`, `dex.vaultBalance`,
     and `dexVault.splAmount` by `amt > 0`, credits `quoteVault.splAmount` by `amt` (overflow-free),
     preserves `dexSolvent` and `RewardLedger`, and strictly increases `quoteVault` solvency
     headroom by `amt`.
   - **Part 2 (Universal Conditional Linked Op 1 Forward Liveness & Ledger Preservation):**
     Parameterized by any CPI handler `cpi` realizing `CoreClaimRewardCpi`, real compiled
     `Percolator.RewardModule.dispatch` Op 1 (`StartEpoch`) succeeds from `FeeFundedStartPreReady`,
     pulls `pulled = availMkt > 0`, opens the epoch (`activeQuote' + rolloverQuote' =
     rolloverQuote + availMkt`, `ep'.quotePot = activeQuote'`, `0 < activeQuote'`), reflects Core's
     post-state (`mkt'.rewardAccrued = 0`, `dex`, `dexVault`, `quoteVault`), and preserves
     `RewardLedger` (assuming `epKey, dex, mkt, dexVault` are distinct from tracked epochs/receipts).
2. **`FeeFundedStartEpochViaCoreNV` (Real 2-Level Linked CPI Discharge, No Stub):** Concrete
   outer-existential (`∃`) witness over a chain with `rolloverQuote = 0`, `quoteVault.splAmount = 0`,
   and `mkt.rewardAccrued > 0`, concretely discharging `CoreClaimRewardCpi` against the real 2-level
   linked CPI handler `coreLinkedCpiRuntime` (`Percolator.RewardModule.dispatch` Op 1 ->
   `Percolator.Core.dispatch` Op 21 -> `defaultCpiHandler` SPL Token v1 `TransferChecked`, no stub!),
   witnessing BOTH standalone Core Op 21 (`coreOk = true`) AND linked Op 1 (`rewardWithCpiOk = true`),
   satisfying `RewardFundedStartStep rewPid cfgKey c c'` (feeding `RewardReachable.startEpochFunded`),
   and funding `activeQuote' = ep'.quotePot = quoteVault'.splAmount > 0` purely from Core fees while
   preserving `RewardLedger` and `dexSolvent`.
3. **`FeeFundedLifecycleViaCoreNV` (End-to-End Real Core-Funded Genesis-to-Claim Lifecycle, No Stub):**
   Connected 5-step trace starting from `InitReward` genesis (`c1`, `activeQuote = 0`,
   `rolloverQuote = 0`, `quoteVault.splAmount = 0`, `mkt.rewardAccrued > 0`), executing the REAL
   2-level linked `Percolator.RewardModule.dispatch` Op 1 -> `Percolator.Core.dispatch` Op 21 ->
   SPL `TransferChecked` (`coreLinkedCpiRuntime`, genuinely debiting Core DEX vault and crediting
   Reward quote vault, discharging `RewardFundedStartStep`), followed by `SubmitBid` (`bid > 0`) ->
   `advanceSlot` -> `SettleEpoch` (`totBids > 0`, `quotePaid > 0`) -> `ClaimQuote` (`pay > 0`,
   receipt reaped, 100% rent refund, instantiating `ReachableClaimQuoteForwardLiveness` on the real
   Core-funded chain with `RewardReachable` and `RewardLedger`).
-/
namespace Percolator.Reward.CrossAudit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Audit (coreLinkedCpiRuntime)

/-! ### Core Audit Contract Lift for `cpiClaimReward` -/

/-- CPI-level realization of Core's `ClaimRewardBooksAndAuth` contract at chain state `c`:
    whenever invoked on `corePid` by `rewPid` with the 7 `claimRewardMetas` accounts carrying `c`'s
    account bytes, instruction `claimRewardIx amt`, and valid `rewAuth` PDA signer privileges,
    `cpi` succeeds with zero account-data growth and applies the exact `ClaimRewardBooksAndAuth`
    deltas to `dex`, `mkt`, `dexVault`, and `qVault` while framing all other memory. -/
def CoreClaimRewardCpi (c : Chain) (cpi : VerifyCpiHandler)
    (rewPid corePid dex mkt rewAuth qMint dexVault qVault : Pubkey) (amt : UInt64) : Prop :=
  ∀ mem inv i0 i1 i2 i3 i4 i5 i6,
    inv.callerProgramId = pubkeyToBytes rewPid →
    isIndirectReentrancy inv [rewPid] corePid = false →
    memReadPubkey mem inv.progKeyPtr = corePid →
    inv.dataLen = 9 →
    inv.dataPtr.toNat + 9 ≤ 2 ^ 64 →
    mem inv.dataPtr = IxOp.claimReward →
    memReadU64 mem (inv.dataPtr + 1) = amt →
    cpiPrivilegesValid mem inv = true →
    cpiAccountInfosValid mem inv = true →
    cpiMetasResolveOk mem inv = true →
    inv.infos = [i0, i1, i2, i3, i4, i5, i6] →
    (∃ views, CpiCommitAuto.CpiSlotsGeom [i0, i1, i2, i3, i4, i5, i6] views) →
    (∀ info ∈ inv.infos,
      memReadU64 mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen = memReadU64 mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) →
    mem (i4.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0 →
    mem (i5.keyPtr - ABI.accKeyOffset + ABI.accIsExecutableOffset) = 0 →
    cpiMetaAllowsWrite mem inv i0 = true →
    cpiMetaAllowsWrite mem inv i1 = true →
    cpiMetaAllowsWrite mem inv i4 = true →
    cpiMetaAllowsWrite mem inv i5 = true →
    cpiMetaAllowsSign mem inv i2 = true →
    inv.metasLen = 7 →
    memReadU64 mem inv.metasPtr = i0.keyPtr ∧
    mem (inv.metasPtr + 8) = 1 ∧ mem (inv.metasPtr + 9) = 0 →
    memReadU64 mem (inv.metasPtr + 16) = i1.keyPtr ∧
    mem (inv.metasPtr + 24) = 1 ∧ mem (inv.metasPtr + 25) = 0 →
    memReadU64 mem (inv.metasPtr + 32) = i2.keyPtr ∧
    mem (inv.metasPtr + 40) = 0 ∧ mem (inv.metasPtr + 41) = 1 →
    memReadU64 mem (inv.metasPtr + 48) = i3.keyPtr ∧
    mem (inv.metasPtr + 56) = 0 ∧ mem (inv.metasPtr + 57) = 0 →
    memReadU64 mem (inv.metasPtr + 64) = i4.keyPtr ∧
    mem (inv.metasPtr + 72) = 1 ∧ mem (inv.metasPtr + 73) = 0 →
    memReadU64 mem (inv.metasPtr + 80) = i5.keyPtr ∧
    mem (inv.metasPtr + 88) = 1 ∧ mem (inv.metasPtr + 89) = 0 →
    memReadU64 mem (inv.metasPtr + 96) = i6.keyPtr ∧
    mem (inv.metasPtr + 104) = 0 ∧ mem (inv.metasPtr + 105) = 0 →
    memReadPubkey mem i0.keyPtr = dex →
    memReadPubkey mem i1.keyPtr = mkt →
    memReadPubkey mem i2.keyPtr = rewAuth →
    memReadPubkey mem i3.keyPtr = qMint →
    memReadPubkey mem i4.keyPtr = dexVault →
    memReadPubkey mem i5.keyPtr = qVault →
    memReadPubkey mem i6.keyPtr = splTokenProgId →
    memReadPubkey mem i0.ownerPtr = corePid →
    memReadPubkey mem i1.ownerPtr = corePid →
    memReadPubkey mem i3.ownerPtr = splTokenProgId →
    memReadPubkey mem i4.ownerPtr = splTokenProgId →
    memReadPubkey mem i5.ownerPtr = splTokenProgId →
    i0.dataLen = DexOff.size → i1.dataLen = MktOff.size →
    i3.dataLen = 82 → i4.dataLen = 165 → i5.dataLen = 165 →
    (∀ k, k < DexOff.size.toNat →
      mem (i0.dataPtr + UInt64.ofNat k) = byteArrayRead (c.acctOrEmpty dex).data k) →
    (∀ k, k < MktOff.size.toNat →
      mem (i1.dataPtr + UInt64.ofNat k) = byteArrayRead (c.acctOrEmpty mkt).data k) →
    (∀ k, k < 82 →
      mem (i3.dataPtr + UInt64.ofNat k) = byteArrayRead (c.acctOrEmpty qMint).data k) →
    (∀ k, k < 165 →
      mem (i4.dataPtr + UInt64.ofNat k) = byteArrayRead (c.acctOrEmpty dexVault).data k) →
    (∀ k, k < 165 →
      mem (i5.dataPtr + UInt64.ofNat k) = byteArrayRead (c.acctOrEmpty qVault).data k) →
    inv.txDataAllocated ≤ MAX_TX_DATA_ALLOC →
    ∃ prop,
      cpi mem inv = (0, prop) ∧
      cpiCommittedWritebackOk mem prop inv = true ∧
      cpiDataLensValid mem prop inv (cpiActiveInfos mem inv) = true ∧
      cpiTotalDataIncrease mem prop inv (cpiActiveInfos mem inv) = 0 ∧
      (∀ x,
        ¬ inSpan i0.dataPtr DexOff.size x →
        ¬ inSpan i1.dataPtr MktOff.size x →
        ¬ inSpan i4.dataPtr 165 x →
        ¬ inSpan i5.dataPtr 165 x →
        prop x = mem x) ∧
      (∀ x, inSpan i0.dataPtr DexOff.size x →
        ¬ inSpan (i0.dataPtr + DexOff.vaultBalance) 8 x →
        ¬ inSpan (i0.dataPtr + DexOff.totalRewards) 8 x →
        prop x = mem x) ∧
      memReadU64 prop (i0.dataPtr + DexOff.vaultBalance) =
        memReadU64 mem (i0.dataPtr + DexOff.vaultBalance) - amt ∧
      memReadU64 prop (i0.dataPtr + DexOff.totalRewards) =
        memReadU64 mem (i0.dataPtr + DexOff.totalRewards) - amt ∧
      (∀ x, inSpan i1.dataPtr MktOff.size x →
        ¬ inSpan (i1.dataPtr + MktOff.rewardAccrued) 8 x →
        prop x = mem x) ∧
      memReadU64 prop (i1.dataPtr + MktOff.rewardAccrued) =
        memReadU64 mem (i1.dataPtr + MktOff.rewardAccrued) - amt ∧
      (∀ x, inSpan i4.dataPtr 165 x →
        ¬ inSpan (i4.dataPtr + 64) 8 x →
        prop x = mem x) ∧
      memReadU64 prop (i4.dataPtr + 64) = memReadU64 mem (i4.dataPtr + 64) - amt ∧
      (∀ x, inSpan i5.dataPtr 165 x →
        ¬ inSpan (i5.dataPtr + 64) 8 x →
        prop x = mem x) ∧
      memReadU64 prop (i5.dataPtr + 64) = memReadU64 mem (i5.dataPtr + 64) + amt

/-! ### Pre-State Bundle for Atomic Fee-Funded `StartEpoch` -/

/-- Pre-state readiness for a live Core-fee-funded `StartEpoch` (Op 1): valid `cfg` with
    `activeQuote = 0`, fresh `epochAcc`, live active Core `mkt` with `availMkt = rewardAccrued > 0`
    and `rewardRecipient = rewAuth` (valid PDA of `cfg`), `rolloverQuote + availMkt ≥ minBatchQuote`,
    and overflow-free arithmetic bounds. -/
def FeeFundedStartPreReady (c : Chain) (rewPid corePid cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey) (cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct) : Prop :=
  let avail := (Market.readBytes mkt0.data).rewardAccrued
  let roll := rewRolloverQuote cfg0.data
  let rate := rewReserveRate cfg0.data
  let minB := rewMinBatch cfg0.data
  let totalPot := roll + avail
  rewPid ≠ corePid ∧
  c.accts cfgKey = some cfg0 ∧ c.accts epKey = some ep0 ∧
  c.accts dex = some dex0 ∧ c.accts mkt = some mkt0 ∧
  c.accts dexVault = some dv0 ∧ c.accts qVault = some qv0 ∧
  cfg0.owner = rewPid ∧ cfg0.data.size = RewOff.size.toNat ∧
  rewMagic cfg0.data = MAGIC_REWARD ∧
  rewPercProg cfg0.data = corePid ∧ rewDex cfg0.data = dex ∧
  rewMarket cfg0.data = mkt ∧ rewQuoteMint cfg0.data = qMint ∧
  rewQuoteVault cfg0.data = qVault ∧ rewMarketId cfg0.data = (Market.readBytes mkt0.data).marketId ∧
  rewActiveQuote cfg0.data = 0 ∧
  1 ≤ minB ∧
  MIN_RATE_E6 ≤ rate ∧ rate ≤ MAX_RATE_E6 ∧
  (rewActiveEpochId cfg0.data).toNat + 1 < 2 ^ 64 ∧
  c.slot.toNat + (rewEpochSlots cfg0.data).toNat < 2 ^ 64 ∧
  ep0.owner = rewPid ∧ ep0.data.size = EpochOff.size.toNat ∧ epMagic ep0.data = 0 ∧
  dex0.owner = corePid ∧ dex0.data.size = DexOff.size.toNat ∧ dex0.executable = false ∧
  mkt0.owner = corePid ∧ mkt0.data.size = MktOff.size.toNat ∧ mkt0.executable = false ∧
  (Market.readBytes mkt0.data).magic = MAGIC_MARKET ∧
  (Market.readBytes mkt0.data).dex = dex ∧
  (Market.readBytes mkt0.data).rewardRecipient = rewAuth ∧
  (Market.readBytes mkt0.data).status = STATUS_ACTIVE ∧
  0 < avail ∧
  (c.acctOrEmpty qMint).owner = splTokenProgId ∧ (c.acctOrEmpty qMint).data.size = 82 ∧
  dv0.owner = splTokenProgId ∧ dv0.data.size = 165 ∧ dv0.executable = false ∧
  qv0.owner = splTokenProgId ∧ qv0.data.size = 165 ∧ qv0.executable = false ∧
  byteArrayReadPubkey qv0.data 32 = rewAuth ∧
  qv0.splAmount.toNat + avail.toNat < 2 ^ 64 ∧
  roll.toNat + avail.toNat < 2 ^ 64 ∧
  minB ≤ totalPot ∧
  RewPdaReady cfgKey rewAuth rewPid (rewPdaBump cfg0.data)

/-! ### Cross-Program Promises & Non-Vacuity Witness -/

/-- Universal Core <-> Reward fee-funded `StartEpoch` composition promise:
    1. **Universal Core Op 21 Books/Auth -> `RewardLedger` Funding & Preservation:** Composing
       directly with `Percolator.Core.Audit.ClaimRewardBooksAndAuth`, any passing standalone Core
       Op 21 (`ClaimReward`) into `cfg.quoteVault` (under account separation from `cfgKey`/tracked
       epochs/receipts and post-state non-receipt exclusions on `{dex, mkt, dexVault, qv}`) debits
       `mkt.rewardAccrued`, `dex.totalRewards`, `dex.vaultBalance`, and `dexVault.splAmount` by
       `amt > 0`, credits `quoteVault.splAmount` by `amt` (no overflow), preserves `dexSolvent`
       and `RewardLedger`, and strictly increases `quoteVault` solvency headroom by `amt`.
    2. **Universal Conditional Linked Op 1 Forward Liveness & Ledger Preservation:** Parameterized
       by any `cpi` realizing `CoreClaimRewardCpi` (concretely discharged against real 2-level
       linked `Percolator.Core.dispatch` Op 21 -> SPL `TransferChecked` in
       `FeeFundedStartEpochViaCoreNV`), real compiled `Percolator.RewardModule.dispatch` Op 1
       (`StartEpoch`) succeeds from `FeeFundedStartPreReady`, pulls `pulled = availMkt > 0`, opens
       the epoch (`0 < activeQuote'`, `activeQuote' + rolloverQuote' = rolloverQuote + availMkt`,
       `ep'.quotePot = activeQuote'`, `ep'.settled = 0`), reflects Core's post-state on `dex`,
       `mkt`, `dexVault`, `quoteVault`, and preserves `RewardLedger`. -/
def FeeFundedStartEpochViaCore : Prop :=
  (∀ c rewPid corePid cfgKey tracked cfg0 dex mkt rewAuth qMint dexVault sg ix,
    let qv := rewQuoteVault cfg0.data
    let ms := claimRewardMetas dex mkt rewAuth qMint dexVault qv
    let c1 := runCore c corePid ms sg ix
    RewardLedger c rewPid cfgKey tracked →
    c.accts cfgKey = some cfg0 →
    LocalTxSetup c ms sg ix corePid →
    VaultLive c ms → corePid ≠ splToken2022ProgId →
    0 < ix.size → byteArrayRead ix 0 = IxOp.claimReward →
    coreOk c corePid ms sg ix = true →
    qv ≠ cfgKey → dex ≠ cfgKey → mkt ≠ cfgKey → dexVault ≠ cfgKey →
    dex ∉ tracked.map TrackedEpoch.epKey →
    mkt ∉ tracked.map TrackedEpoch.epKey →
    dexVault ∉ tracked.map TrackedEpoch.epKey →
    (∀ te ∈ tracked, dex ∉ te.liveRecs ∧ mkt ∉ te.liveRecs ∧ dexVault ∉ te.liveRecs) →
    (∀ k a, (k = dex ∨ k = mkt ∨ k = dexVault) → c1.accts k = some a →
      a.owner = rewPid → a.data.size = BidOff.size.toNat → bidMagic a.data = MAGIC_BID →
      bidCfg a.data ≠ cfgKey) →
    (∀ a, c1.accts qv = some a →
      a.owner = rewPid → a.data.size = BidOff.size.toNat → bidMagic a.data = MAGIC_BID →
      bidCfg a.data ≠ cfgKey) →
    let amt :=
      let req := byteArrayReadU64 ix 1
      if req == 0 then (Market.readBytes (c.acctOrEmpty mkt).data).rewardAccrued else req
    let d0 := Dex.readBytes (c.acctOrEmpty dex).data
    let m0 := Market.readBytes (c.acctOrEmpty mkt).data
    0 < amt ∧ m0.rewardRecipient = rewAuth ∧ rewAuth ∈ sg ∧ amt ≤ m0.rewardAccrued ∧
    (∃ d' m' dv' qv',
      c1.accts dex = some d' ∧
      Dex.readBytes d'.data =
        { d0 with vaultBalance := d0.vaultBalance - amt, totalRewards := d0.totalRewards - amt } ∧
      (dexSolvent d0 → dexSolvent (Dex.readBytes d'.data)) ∧
      c1.accts mkt = some m' ∧
      Market.readBytes m'.data = { m0 with rewardAccrued := m0.rewardAccrued - amt } ∧
      c1.accts dexVault = some dv' ∧
      dv'.splAmount = (c.acctOrEmpty dexVault).splAmount - amt ∧
      c1.accts qv = some qv' ∧
      (c.acctOrEmpty qv).splAmount.toNat + amt.toNat < 2 ^ 64 ∧
      qv'.splAmount = (c.acctOrEmpty qv).splAmount + amt) ∧
    RewardLedger c1 rewPid cfgKey tracked ∧
    (rewActiveQuote cfg0.data).toNat + (rewRolloverQuote cfg0.data).toNat +
      (rewPendingClaims cfg0.data).toNat + amt.toNat ≤ (c1.acctOrEmpty qv).splAmount.toNat) ∧
  (∀ c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0 cpi,
    let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid
    let avail := (Market.readBytes mkt0.data).rewardAccrued
    let c' := runRewardWithCpi c rewPid ms [] startEpochIx cpi [pubkeyToBytes corePid]
    LocalTxSetup c ms [] startEpochIx rewPid →
    RewardLive c ms →
    FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0 →
    CoreClaimRewardCpi c cpi rewPid corePid dex mkt rewAuth qMint dexVault qVault avail →
    rewardWithCpiOk c rewPid ms [] startEpochIx cpi [pubkeyToBytes corePid] = true ∧
    (∃ cfg' ep' dex' mkt' dv' qv',
      c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
      c'.accts dex = some dex' ∧ c'.accts mkt = some mkt' ∧
      c'.accts dexVault = some dv' ∧ c'.accts qVault = some qv' ∧
      0 < rewActiveQuote cfg'.data ∧
      (rewActiveQuote cfg'.data).toNat + (rewRolloverQuote cfg'.data).toNat =
        (rewRolloverQuote cfg0.data).toNat + avail.toNat ∧
      epMagic ep'.data = MAGIC_EPOCH ∧ epSettled ep'.data = 0 ∧
      epQuotePot ep'.data = rewActiveQuote cfg'.data ∧
      epTotalBids ep'.data = 0 ∧ epClaimedBids ep'.data = 0 ∧ epClaimedQuote ep'.data = 0 ∧
      (Dex.readBytes dex'.data).vaultBalance = (Dex.readBytes dex0.data).vaultBalance - avail ∧
      (Dex.readBytes dex'.data).totalRewards = (Dex.readBytes dex0.data).totalRewards - avail ∧
      (Market.readBytes mkt'.data).rewardAccrued = 0 ∧
      dv'.splAmount = dv0.splAmount - avail ∧
      qv'.splAmount = qv0.splAmount + avail) ∧
    (∀ tracked, RewardLedger c rewPid cfgKey tracked →
      epKey ∉ tracked.map TrackedEpoch.epKey →
      dex ∉ tracked.map TrackedEpoch.epKey →
      mkt ∉ tracked.map TrackedEpoch.epKey →
      dexVault ∉ tracked.map TrackedEpoch.epKey →
      (∀ te ∈ tracked, epKey ∉ te.liveRecs ∧ dex ∉ te.liveRecs ∧
        mkt ∉ te.liveRecs ∧ dexVault ∉ te.liveRecs) →
      RewardLedger c' rewPid cfgKey (⟨epKey, []⟩ :: tracked)))

/-- Concrete outer-existential (`∃`) non-vacuity witness for `FeeFundedStartEpochViaCore`:
    on a concrete Core + Reward chain with `rolloverQuote = 0`, `quoteVault.splAmount = 0`, and
    `mkt.rewardAccrued > 0`, witnesses BOTH standalone real `Percolator.Core.dispatch` Op 21
    (`coreOk = true`) AND real 2-level linked CPI `RewardModule.dispatch` Op 1 (`StartEpoch`)
    under `coreLinkedCpiRuntime rewPid corePid` (`Percolator.RewardModule.dispatch` ->
    `Percolator.Core.dispatch` -> `defaultCpiHandler` SPL Token v1 `TransferChecked`), funding
    `activeQuote' = ep'.quotePot = quoteVault'.splAmount > 0` purely from Core fees while
    preserving `RewardLedger` and `dexSolvent`. -/
def FeeFundedStartEpochViaCoreNV : Prop :=
  ∃ c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0 cfg' ep' dex' mkt' dv' qv',
    let msStart := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid
    let msCore := claimRewardMetas dex mkt rewAuth qMint dexVault qVault
    let avail := (Market.readBytes mkt0.data).rewardAccrued
    let cpi := coreLinkedCpiRuntime rewPid corePid
    let c' := runRewardWithCpi c rewPid msStart [] startEpochIx cpi [pubkeyToBytes corePid]
    LocalTxSetup c msStart [] startEpochIx rewPid ∧
    RewardLive c msStart ∧
    LocalTxSetup c msCore [rewAuth] (claimRewardIx avail) corePid ∧
    VaultLive c msCore ∧ corePid ≠ splToken2022ProgId ∧
    FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0 ∧
    RewardLedger c rewPid cfgKey [] ∧
    dexSolvent (Dex.readBytes dex0.data) ∧
    rewRolloverQuote cfg0.data = 0 ∧ qv0.splAmount = 0 ∧ 0 < avail ∧
    coreOk c corePid msCore [rewAuth] (claimRewardIx avail) = true ∧
    rewardWithCpiOk c rewPid msStart [] startEpochIx cpi [pubkeyToBytes corePid] = true ∧
    c'.accts cfgKey = some cfg' ∧ c'.accts epKey = some ep' ∧
    c'.accts dex = some dex' ∧ c'.accts mkt = some mkt' ∧
    c'.accts dexVault = some dv' ∧ c'.accts qVault = some qv' ∧
    rewActiveQuote cfg'.data = avail ∧ rewRolloverQuote cfg'.data = 0 ∧
    epMagic ep'.data = MAGIC_EPOCH ∧ epSettled ep'.data = 0 ∧
    epQuotePot ep'.data = avail ∧
    (Market.readBytes mkt'.data).rewardAccrued = 0 ∧
    (Dex.readBytes dex'.data).totalRewards = (Dex.readBytes dex0.data).totalRewards - avail ∧
    (Dex.readBytes dex'.data).vaultBalance = (Dex.readBytes dex0.data).vaultBalance - avail ∧
    dexSolvent (Dex.readBytes dex'.data) ∧
    dv'.splAmount = dv0.splAmount - avail ∧
    qv'.splAmount = avail ∧
    RewardFundedStartStep rewPid cfgKey c c' ∧
    RewardLedger c' rewPid cfgKey [⟨epKey, []⟩]

/-- Connected 5-step Genesis-to-Claim non-vacuity witness funded by the REAL 2-level linked
    `Percolator.RewardModule.dispatch` Op 1 -> `Percolator.Core.dispatch` Op 21 -> SPL
    `TransferChecked` CPI handler (`coreLinkedCpiRuntime`, zero synthetic credit stub):
    `InitReward` genesis (`c1`) -> real Core-funded `StartEpoch` (`c2`, debiting Core DEX vault and
    crediting Reward quote vault, discharging `RewardFundedStartStep`) -> `SubmitBid` (`c3`,
    `bid > 0`) -> `advanceSlot` (`c4`) -> `SettleEpoch` (`c5`, `totBids > 0`, `quotePaid > 0`) ->
    `ClaimQuote` (`c6`, `pay > 0`, receipt reaped, 100% rent refund, `RewardReachable`, and
    `RewardLedger`). -/
def FeeFundedLifecycleViaCoreNV : Prop :=
  ∃ rewPid corePid cfgKey epKey recKey bidderKey rewAuth qMint dex mkt dexVault qVault dstTok
      c1 c2 c3 c4 c5 cfg1 dex1 mkt1 dv1 qv1 dex2 mkt2 dv2 qv2
      cfg5 ep5 rec5 bid5 v5 dst5 m5 tracked5 tracked6,
    let msStart := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid
    let msClaim := claimQuoteMetas cfgKey epKey recKey bidderKey rewAuth qVault dstTok qMint
      splTokenProgId
    let avail := (Market.readBytes mkt1.data).rewardAccrued
    let cpi := coreLinkedCpiRuntime rewPid corePid
    let c6 := runReward c5 rewPid msClaim [bidderKey] claimQuoteIx
    RewardReachable rewPid cfgKey c1 ∧
    c1.accts cfgKey = some cfg1 ∧ c1.accts dex = some dex1 ∧ c1.accts mkt = some mkt1 ∧
    c1.accts dexVault = some dv1 ∧ c1.accts qVault = some qv1 ∧
    rewActiveQuote cfg1.data = 0 ∧ rewRolloverQuote cfg1.data = 0 ∧ qv1.splAmount = 0 ∧
    0 < avail ∧ dexSolvent (Dex.readBytes dex1.data) ∧
    rewardWithCpiOk c1 rewPid msStart [] startEpochIx cpi [pubkeyToBytes corePid] = true ∧
    c2 = runRewardWithCpi c1 rewPid msStart [] startEpochIx cpi [pubkeyToBytes corePid] ∧
    RewardFundedStartStep rewPid cfgKey c1 c2 ∧
    0 < rewActiveQuote (c2.acctOrEmpty cfgKey).data ∧
    c2.accts dex = some dex2 ∧ c2.accts mkt = some mkt2 ∧
    c2.accts dexVault = some dv2 ∧ c2.accts qVault = some qv2 ∧
    (Market.readBytes mkt2.data).rewardAccrued = 0 ∧
    (Dex.readBytes dex2.data).totalRewards = (Dex.readBytes dex1.data).totalRewards - avail ∧
    (Dex.readBytes dex2.data).vaultBalance = (Dex.readBytes dex1.data).vaultBalance - avail ∧
    dexSolvent (Dex.readBytes dex2.data) ∧
    dv2.splAmount = dv1.splAmount - avail ∧ qv2.splAmount = avail ∧
    RewardOpStep rewPid cfgKey c2 c3 ∧ 0 < epTotalBids (c3.acctOrEmpty epKey).data ∧
    c3.slot ≤ c4.slot ∧ c4 = { c3 with slot := c4.slot } ∧
    RewardOpStep rewPid cfgKey c4 c5 ∧ RewardReachable rewPid cfgKey c5 ∧
    RewardLedger c5 rewPid cfgKey tracked5 ∧
    c5.accts cfgKey = some cfg5 ∧ c5.accts epKey = some ep5 ∧ c5.accts recKey = some rec5 ∧
    c5.accts bidderKey = some bid5 ∧ c5.accts qVault = some v5 ∧ c5.accts dstTok = some dst5 ∧
    c5.accts qMint = some m5 ∧ epSettled ep5.data = 1 ∧ 0 < epTotalBids ep5.data ∧
    0 < claimPayU64 ep5 rec5 ∧
    ClaimQuotePostOk c5 rewPid cfgKey epKey recKey bidderKey rewAuth qVault dstTok qMint
      cfg5 ep5 rec5 bid5 v5 dst5 ∧
    RewardReachable rewPid cfgKey c6 ∧ RewardLedger c6 rewPid cfgKey tracked6

/-- Master cross-program Core <-> Reward promise bundle. -/
def RewardCrossPromises : Prop :=
  FeeFundedStartEpochViaCore ∧ FeeFundedStartEpochViaCoreNV ∧ FeeFundedLifecycleViaCoreNV

end Percolator.Reward.CrossAudit
