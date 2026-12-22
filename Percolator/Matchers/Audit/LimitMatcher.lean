import Percolator.Matchers.Audit.Common

/-!
# Percolator.Matchers.Audit.LimitMatcher

Concise user-facing security promises directly over REAL compiled
`Percolator.LimitMatcher.dispatch` (Personal 8-slot Limit/SL/TP/Trailing/TWAP/OCO orderbook
matcher, Ops 0..5 + unknown opcode rejection), paired 1-to-1 with concrete outer-existential
(`∃`) non-vacuity witnesses (`*NV`).

Zero transitive imports of `Percolator.Core.*`.
-/
namespace Percolator.Matchers.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.LimitMatcher Percolator.Matchers.Impl

/-! ### Promise L1: `InitBook` (Op 0) Co-Sign, Dex/Prog Pinning & Clean Book -/

/-- Any passing Op 0 (`InitBook`) enforces co-signing of both `ctx` and `owner`, writable
    program-owned uninitialized 896 B `ctx`, genuine `Dex` owned by `percProg`, writes
    `MAGIC_MRET`, pins `(owner, percolatorProg, dex)`, clears all 8 order slots, and leaves
    every account outside `{ctx}` untouched. -/
def LimitInitPinsOwnerDexProgAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 0 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner percProg dex rest ctx',
      ms = ctx :: owner :: percProg :: dex :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let d0 := Dex.readBytes (c.acctOrEmpty dex.key).data
      ctx.key ∈ sg ∧ owner.key ∈ sg ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧
      (c.acctOrEmpty ctx.key).data.size = BookOff.size.toNat ∧ c0.ret.magic = 0 ∧
      (c.acctOrEmpty dex.key).owner = percProg.key ∧
      (c.acctOrEmpty dex.key).data.size = DexOff.size.toNat ∧ d0.magic = MAGIC_DEX ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readLimitBook ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.ret.status = 0 ∧ c'.owner = owner.key ∧
      c'.percolatorProg = percProg.key ∧ c'.dex = dex.key ∧ c'.paused = 0 ∧
      (∀ i, i < MAX_ORDERS.toNat → (readOrderSlot ctx'.data i).active = 0) ∧
      (∀ k, k ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise L2: `PlaceOrder` (Op 1) Owner Auth, Bounds, Unlatched Flags & Frame -/

/-- Any passing Op 1 (`PlaceOrder`) enforces `owner` signature matching pinned `ctx.owner`,
    valid slot (`< 8`), valid order type (`≤ 4`), positive `marketId`/`remainingQty`, bounded
    `limitPrice ≤ MAX_PRICE`, writes slot `slotIdx` active with `orderType`, normalized
    `makerIsBuy`, masked `flags = ix[4] &&& 0x1F` (internal `triggered` bit cleared),
    `marketId`, `limitPrice`, `triggerPrice`, `remainingQty`, `expirySlot`, and `paramA`
    pinned directly to the signed instruction bytes, preserves immutable book headers, and leaves
    every account outside `{ctx}` untouched. -/
def LimitPlaceOrderAuthValidationAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 1 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let slotIdx := (byteArrayRead ix 1).toNat
      let otype := byteArrayRead ix 2
      let mkBuy := byteArrayRead ix 3
      let flgs := byteArrayRead ix 4
      let mid := byteArrayReadU64 ix 6
      let limP := byteArrayReadU64 ix 14
      let trigP := byteArrayReadU64 ix 22
      let remQ := byteArrayReadU64 ix 30
      let expSlot := byteArrayReadU64 ix 38
      let paramA := byteArrayReadU64 ix 46
      owner.key ∈ sg ∧ owner.key = c0.owner ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧ c0.ret.magic = MAGIC_MRET ∧
      54 ≤ ix.size ∧ slotIdx < MAX_ORDERS.toNat ∧ otype ≤ OrdType.twap ∧
      0 < mid ∧ 0 < remQ ∧ limP ≤ MAX_PRICE ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readLimitBook ctx'.data
      let s' := readOrderSlot ctx'.data slotIdx
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      s'.active = 1 ∧ s'.orderType = otype ∧
      s'.makerIsBuy = (if mkBuy != 0 then 1 else 0) ∧
      s'.flags = (flgs &&& 0x1F) ∧ (s'.flags &&& OrdFlag.triggered) = 0 ∧
      s'.marketId = mid ∧ s'.limitPrice = limP ∧ s'.triggerPrice = trigP ∧
      s'.remainingQty = remQ ∧ s'.expirySlot = expSlot ∧ s'.paramA = paramA ∧
      (∀ k, k ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts k = c.accts k)

/-! ### Promise L3: `FillOrders` (Op 2) Caller Auth, Taker Limit/Fill Bounds, Return & Frame -/

/-- Decoded `Sysvar1nstructions` caller-authentication guarantee enforced by
    `checkCallerIsPercolatorTradeWithMatcher` in `FillOrders` (Op 2): the active top-level
    instruction is `Percolator::TradeWithMatcher` (`op = IxOp.tradeWithMatcher = 23`),
    invoking `percProgKey` with `dexKey` at account 0, `lpPflKey` at account 3, and
    `ctxKey` at account 5. -/
def SysvarCallerIsTradeWithMatcher (sysData : ByteArray)
    (dexKey lpPflKey ctxKey percProgKey : Pubkey) : Prop :=
  6 ≤ sysData.size ∧
  let numIxs := (byteArrayReadU16 sysData 0).toNat
  let curIdx := (byteArrayReadU16 sysData (sysData.size - 2)).toNat
  curIdx < numIxs ∧ 2 + curIdx * 2 + 2 ≤ sysData.size ∧
  let ixStart := (byteArrayReadU16 sysData (2 + curIdx * 2)).toNat
  ixStart + 2 ≤ sysData.size ∧
  let numAccs := (byteArrayReadU16 sysData ixStart).toNat
  8 ≤ numAccs ∧ numAccs ≤ 64 ∧
  let accBytes := numAccs * 33
  ixStart + 37 + accBytes ≤ sysData.size ∧
  byteArrayReadPubkey sysData (ixStart + 3) = dexKey ∧
  byteArrayReadPubkey sysData (ixStart + 102) = lpPflKey ∧
  byteArrayReadPubkey sysData (ixStart + 168) = ctxKey ∧
  byteArrayReadPubkey sysData (ixStart + 2 + accBytes) = percProgKey ∧
  20 ≤ (byteArrayReadU16 sysData (ixStart + 34 + accBytes)).toNat ∧
  byteArrayRead sysData (ixStart + 36 + accBytes) = IxOp.tradeWithMatcher

/-- Total executed fill quantity attributed to order slot `i` across `k` legs via `slotOf`. -/
def slotFillSum (ctx'Data : ByteArray) (k : Nat) (slotOf : Nat → Nat) (i : Nat) : Nat :=
  (List.range k).foldl
    (fun acc j => if slotOf j = i then acc + (readQuoteQty ctx'Data j).toNat else acc) 0

/-- Remaining-quantity decrement on slot `i` attributable to OCO partner cancellation
    (total remaining-qty drop on slot `i` minus direct executed fills attributed to slot `i`). -/
def slotOcoCancel (ctx0Data ctx'Data : ByteArray) (k : Nat) (slotOf : Nat → Nat) (i : Nat) : Nat :=
  ((readOrderSlot ctx0Data i).remainingQty.toNat -
   (readOrderSlot ctx'Data i).remainingQty.toNat) - slotFillSum ctx'Data k slotOf i

/-- Book-wide 8-slot orderbook invariants across all `k` legs of `FillOrders` (Op 2) with
    explicit per-leg matched-slot attribution `slotOf`:
    - immutable order fields preserved, `ocoLink` unchanged or cleared to `OCO_NONE`,
    - `remainingQty` monotonically non-increasing, zero remainder deactivates active slots,
    - `OrdFlag.triggered` (`#97` stop-limit latch) is monotone,
    - per-slot exact accounting: `s'.remainingQty + slotFillSum i + slotOcoCancel i = s0.remainingQty`,
    - exact fill attribution: `∑_{i < 8} slotFillSum i = sumLegFills`,
    - exact OCO-inclusive conservation: `remAfter + sumLegFills + sumOcoCancels = remBefore`
      with `sumOcoCancels ≤ sumLegFills` (and `sumOcoCancels = 0` when no OCO partner fires),
    - OCO-cancel provenance: any slot `i` with `0 < slotOcoCancel i` is the pre-tx `ocoLink`
      partner of a distinct filled slot `m ≠ i` on the same `marketId`. -/
def LimitFillBookInvariants (ctx0Data ctx'Data : ByteArray) (k : Nat) (slotOf : Nat → Nat) : Prop :=
  (∀ i, i < MAX_ORDERS.toNat →
    let s0 := readOrderSlot ctx0Data i
    let s' := readOrderSlot ctx'Data i
    s'.orderType = s0.orderType ∧ s'.makerIsBuy = s0.makerIsBuy ∧
    s'.marketId = s0.marketId ∧ s'.limitPrice = s0.limitPrice ∧
    s'.triggerPrice = s0.triggerPrice ∧ s'.expirySlot = s0.expirySlot ∧
    s'.paramA = s0.paramA ∧
    (s'.ocoLink = s0.ocoLink ∨ s'.ocoLink = OCO_NONE) ∧
    s'.remainingQty ≤ s0.remainingQty ∧
    (s0.active = 0 → s'.active = 0) ∧
    (0 < s0.remainingQty → s'.remainingQty = 0 → s'.active = 0) ∧
    ((s0.flags &&& OrdFlag.triggered) ≠ 0 → (s'.flags &&& OrdFlag.triggered) ≠ 0) ∧
    slotFillSum ctx'Data k slotOf i ≤ s0.remainingQty.toNat - s'.remainingQty.toNat) ∧
  let remBefore := (List.range MAX_ORDERS.toNat).foldl
    (fun acc i => acc + (readOrderSlot ctx0Data i).remainingQty.toNat) 0
  let remAfter := (List.range MAX_ORDERS.toNat).foldl
    (fun acc i => acc + (readOrderSlot ctx'Data i).remainingQty.toNat) 0
  let sumFills := (List.range k).foldl (fun acc j => acc + (readQuoteQty ctx'Data j).toNat) 0
  let sumSlotFills := (List.range MAX_ORDERS.toNat).foldl
    (fun acc i => acc + slotFillSum ctx'Data k slotOf i) 0
  let sumOco := (List.range MAX_ORDERS.toNat).foldl
    (fun acc i => acc + slotOcoCancel ctx0Data ctx'Data k slotOf i) 0
  sumSlotFills = sumFills ∧
  remAfter + sumFills + sumOco = remBefore ∧
  sumOco ≤ sumFills ∧
  (∀ i, i < MAX_ORDERS.toNat → 0 < slotOcoCancel ctx0Data ctx'Data k slotOf i →
    ∃ m, m < MAX_ORDERS.toNat ∧ m ≠ i ∧ 0 < slotFillSum ctx'Data k slotOf m ∧
      (readOrderSlot ctx0Data m).ocoLink.toNat = i ∧
      (readOrderSlot ctx0Data m).marketId = (readOrderSlot ctx0Data i).marketId)

/-- Trigger-fired condition enforced by `tryFillOrderSlot` for Stop-Loss, Take-Profit, and
    Trailing-Stop orders (with trailing delta `⌈triggerPrice * paramA / BPS_DEN⌉`). -/
def orderTriggerFired (s0 : OrderSlotView) (markP : UInt64) : Prop :=
  (s0.orderType = OrdType.stopLoss →
    if s0.makerIsBuy ≠ 0 then s0.triggerPrice ≤ markP else markP ≤ s0.triggerPrice) ∧
  (s0.orderType = OrdType.takeProfit →
    if s0.makerIsBuy ≠ 0 then markP ≤ s0.triggerPrice else s0.triggerPrice ≤ markP) ∧
  (s0.orderType = OrdType.trailingStop →
    let d := UInt64.ofNat
      ((s0.triggerPrice.toNat * s0.paramA.toNat + BPS_DEN.toNat - 1) / BPS_DEN.toNat)
    if s0.makerIsBuy ≠ 0 then s0.triggerPrice + d ≤ markP
    else d < s0.triggerPrice ∧ markP ≤ s0.triggerPrice - d)

/-- Per-leg security guarantee on a passing `FillOrders` (Op 2) leg `j` attributed directly to
    matched maker slot `mSlot = slotOf j`: valid mode, positive bounded execution price, positive
    fill capped by `maxQty`, strict respect for taker's `takerLim` when non-zero, `maxMove` band
    when not `allowWide` (protecting `limitPrice = 0` market orders too), AND maker-side active
    slot `mSlot < 8` with matching market, opposite direction, `fillQ ≤ s0.remainingQty`, expiry
    gate (`expirySlot = 0 ∨ curSlot ≤ expirySlot`), valid order type, maker `limitPrice` respected
    when non-zero (and positive for `limit`), order-flag gates (`reduceOnly`, `pauseOnRamp`,
    `postOnly`/ALO, `fillOrKill`/FOK), SL/TP/Trailing trigger gate (`OrdFlag.triggered` latched
    pre-tx or trigger fired on some fill leg `j' ≤ j` of `mSlot`), TWAP slice cap & interval
    readiness, and `#97` stop-limit trigger latch on surviving partial fills. -/
def LimitFillLegBound (ctx0Data ctx'Data ix : ByteArray) (slotOf : Nat → Nat) (j : Nat) : Prop :=
  let curSlot := byteArrayReadU64 ix 16
  let o := 32 + j * 48
  let mode := byteArrayRead ix o
  let side := byteArrayRead ix (o + 1)
  let rFlags := byteArrayRead ix (o + 2)
  let mid := byteArrayReadU64 ix (o + 8)
  let maxQty := byteArrayReadU64 ix (o + 16)
  let takerLim := byteArrayReadU64 ix (o + 24)
  let markP := byteArrayReadU64 ix (o + 32)
  let maxMove := byteArrayReadU64 ix (o + 40)
  let execP := readQuotePrice ctx'Data j
  let fillQ := readQuoteQty ctx'Data j
  let takerIsBuying := (mode != 1 && side != 0) || (mode == 1 && side == 0)
  let mSlot := slotOf j
  (mode = 0 ∨ mode = 1 ∨ mode = 4) ∧ 0 < maxQty ∧ 0 < markP ∧
  0 < execP ∧ execP ≤ MAX_PRICE ∧ 0 < fillQ ∧ fillQ ≤ maxQty ∧
  (takerLim ≠ 0 →
    (takerIsBuying = true → execP ≤ takerLim) ∧
    (takerIsBuying = false → takerLim ≤ execP)) ∧
  mSlot < MAX_ORDERS.toNat ∧
  let s0 := readOrderSlot ctx0Data mSlot
  let s' := readOrderSlot ctx'Data mSlot
  s0.active ≠ 0 ∧ s0.marketId = mid ∧
  ((s0.makerIsBuy != 0) = !takerIsBuying) ∧
  fillQ ≤ s0.remainingQty ∧
  (s0.limitPrice ≠ 0 →
    (s0.makerIsBuy ≠ 0 → execP ≤ s0.limitPrice) ∧
    (s0.makerIsBuy = 0 → s0.limitPrice ≤ execP)) ∧
  ((s0.orderType = OrdType.stopLoss ∨ s0.orderType = OrdType.takeProfit ∨
    s0.orderType = OrdType.trailingStop) →
    0 < s'.remainingQty → (s'.flags &&& OrdFlag.triggered) ≠ 0) ∧
  (s0.expirySlot = 0 ∨ curSlot ≤ s0.expirySlot) ∧
  (¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) →
    (if markP ≤ execP then execP.toNat - markP.toNat else markP.toNat - execP.toNat) ≤
      markP.toNat * maxMove.toNat / BPS_DEN.toNat) ∧
  ((s0.flags &&& OrdFlag.reduceOnly) ≠ 0 → mode = 1) ∧
  ((s0.flags &&& OrdFlag.pauseOnRamp) ≠ 0 → (rFlags &&& 3) = 0) ∧
  ((s0.flags &&& OrdFlag.postOnly) ≠ 0 →
    s0.limitPrice ≠ 0 ∧
    (s0.makerIsBuy ≠ 0 → s0.limitPrice ≤ markP) ∧
    (s0.makerIsBuy = 0 → markP ≤ s0.limitPrice)) ∧
  ((s0.flags &&& OrdFlag.fillOrKill) ≠ 0 →
    (s0.orderType ≠ OrdType.twap → s'.remainingQty = 0 ∧ ∀ j', j' < j → slotOf j' ≠ mSlot) ∧
    (s0.orderType = OrdType.twap → s'.remainingQty = 0 ∨ fillQ = s0.triggerPrice)) ∧
  s0.orderType ≤ OrdType.twap ∧
  (s0.orderType = OrdType.limit → s0.limitPrice ≠ 0) ∧
  ((s0.orderType = OrdType.stopLoss ∨ s0.orderType = OrdType.takeProfit ∨
    s0.orderType = OrdType.trailingStop) →
    (s0.orderType = OrdType.trailingStop → s0.triggerPrice ≠ 0 ∧ s0.paramA ≠ 0) ∧
    ((s0.flags &&& OrdFlag.triggered) ≠ 0 ∨
      ∃ j', j' ≤ j ∧ slotOf j' = mSlot ∧
        orderTriggerFired s0 (byteArrayReadU64 ix (32 + j' * 48 + 32)))) ∧
  (s0.orderType = OrdType.twap →
    s0.triggerPrice ≠ 0 ∧ fillQ ≤ s0.triggerPrice ∧
    twapReadyU64 curSlot s0.lastFillSlot s0.paramA = true ∧
    (0 < s0.paramA → curSlot ≠ 0 → ∀ j', j' < j → slotOf j' ≠ mSlot))

/-- Any passing Op 2 (`FillOrders`) enforces unpaused `ctx`, full `lpPfl` ownership/DEX/binding
    authentication, canonical `Sysvar1nstructions` key and full `TradeWithMatcher` caller-auth
    payload (`SysvarCallerIsTradeWithMatcher`), exact `MatcherReturn` header
    `(MAGIC_MRET, 0, reqSeq)`, matched-slot attribution `slotOf` binding every leg `j < k` to
    `LimitFillLegBound ... slotOf j` and book-wide `LimitFillBookInvariants ... k slotOf`,
    immutable book headers, and non-interference outside `{ctx}`. -/
def LimitFillCallerAuthReturnAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 2 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx sysvarIx lpPfl rest ctx' slotOf,
      ms = ctx :: sysvarIx :: lpPfl :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let p0 := PortfolioHeader.readBytes (c.acctOrEmpty lpPfl.key).data
      let k := (byteArrayRead ix 1).toNat
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ c0.paused = 0 ∧
      (c.acctOrEmpty lpPfl.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty lpPfl.key).data.size = PflOff.size.toNat ∧
      p0.magic = MAGIC_PORTFOLIO ∧ p0.dex = c0.dex ∧
      p0.owner = c0.owner ∧ p0.matcherCtx = ctx.key ∧
      sysvarIx.key = sysvarIxPubkey ∧
      SysvarCallerIsTradeWithMatcher (c.acctOrEmpty sysvarIx.key).data
        c0.dex lpPfl.key ctx.key c0.percolatorProg ∧
      1 ≤ k ∧ k ≤ MAX_LEGS.toNat ∧ 32 + k * 48 ≤ ix.size ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readLimitBook ctx'.data
      c'.ret = ⟨MAGIC_MRET, 0, byteArrayReadU64 ix 24⟩ ∧
      (∀ j, j < k → LimitFillLegBound (c.acctOrEmpty ctx.key).data ctx'.data ix slotOf j) ∧
      LimitFillBookInvariants (c.acctOrEmpty ctx.key).data ctx'.data k slotOf ∧
      c'.owner = c0.owner ∧ c'.percolatorProg = c0.percolatorProg ∧
      c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L4: `CancelOrder` & `CancelAll` (Ops 3 & 4) Owner Auth, Slot Clear & Frame -/

/-- Any passing Op 3 (`CancelOrder`) or Op 4 (`CancelAll`) enforces `owner` signature matching
    pinned `ctx.owner`, deactivates the target slot (Op 3) or all 8 slots (Op 4), preserves
    immutable book headers, and leaves every account outside `{ctx}` untouched. -/
def LimitCancelAuthClearsAndFrame : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → (byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx owner rest ctx',
      ms = ctx :: owner :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      owner.key ∈ sg ∧ owner.key = c0.owner ∧ metaIsWritable ms ctx.key = true ∧
      (c.acctOrEmpty ctx.key).owner = pid ∧ c0.ret.magic = MAGIC_MRET ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readLimitBook ctx'.data
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (byteArrayRead ix 0 = 3 →
        2 ≤ ix.size ∧ (byteArrayRead ix 1).toNat < MAX_ORDERS.toNat ∧
        (readOrderSlot ctx'.data (byteArrayRead ix 1).toNat).active = 0) ∧
      (byteArrayRead ix 0 = 4 →
        ∀ i, i < MAX_ORDERS.toNat → (readOrderSlot ctx'.data i).active = 0) ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L5: `CrankTrailing` (Op 5) Fresh Active Market & Monotone Watermark -/

/-- Any passing Op 5 (`CrankTrailing`) verifies a genuine ACTIVE fresh `Market` on `ctx.dex`,
    an unlatched active trailing-stop slot on the same `marketId`, monotone watermark
    inequalities (`≤` for Buy, `≥` for Sell vs prior watermark and `markPrice`), preserves all
    other slots and immutable book headers, and leaves every account outside `{ctx}` untouched. -/
def LimitCrankTrailingMonotoneAndFresh : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = 5 →
    limitMatcherOk c pid ms sg ix = true →
    ∃ ctx mkt rest ctx',
      ms = ctx :: mkt :: rest ∧
      let c0 := readLimitBook (c.acctOrEmpty ctx.key).data
      let m0 := Market.readBytes (c.acctOrEmpty mkt.key).data
      let slotIdx := (byteArrayRead ix 1).toNat
      let o0 := readOrderSlot (c.acctOrEmpty ctx.key).data slotIdx
      metaIsWritable ms ctx.key = true ∧ (c.acctOrEmpty ctx.key).owner = pid ∧
      c0.ret.magic = MAGIC_MRET ∧ 2 ≤ ix.size ∧ slotIdx < MAX_ORDERS.toNat ∧
      (c.acctOrEmpty mkt.key).owner = c0.percolatorProg ∧
      (c.acctOrEmpty mkt.key).data.size = MktOff.size.toNat ∧
      m0.magic = MAGIC_MARKET ∧ m0.dex = c0.dex ∧ m0.status = STATUS_ACTIVE ∧
      m0.lastOracleSlot ≤ c.slot ∧ c.slot - m0.lastOracleSlot ≤ m0.maxStaleness ∧
      o0.active ≠ 0 ∧ o0.orderType = OrdType.trailingStop ∧
      o0.marketId = m0.marketId ∧ (o0.flags &&& OrdFlag.triggered) = 0 ∧
      (runLimitMatcher c pid ms sg ix).accts ctx.key = some ctx' ∧
      ctx'.owner = (c.acctOrEmpty ctx.key).owner ∧
      let c' := readLimitBook ctx'.data
      let o' := readOrderSlot ctx'.data slotIdx
      c'.ret.magic = MAGIC_MRET ∧ c'.owner = c0.owner ∧
      c'.percolatorProg = c0.percolatorProg ∧ c'.dex = c0.dex ∧ c'.paused = c0.paused ∧
      (if o0.makerIsBuy ≠ 0 then
         o'.triggerPrice ≤ o0.triggerPrice ∧ o'.triggerPrice ≤ m0.markPrice
       else
         o0.triggerPrice ≤ o'.triggerPrice ∧ m0.markPrice ≤ o'.triggerPrice) ∧
      (∀ j, j < MAX_ORDERS.toNat → j ≠ slotIdx →
        readOrderSlot ctx'.data j = readOrderSlot (c.acctOrEmpty ctx.key).data j) ∧
      (∀ kAcc, kAcc ≠ ctx.key → (runLimitMatcher c pid ms sg ix).accts kAcc = c.accts kAcc)

/-! ### Promise L6: Rejection on Missing Auth, Paused/Bad Sysvar, Inactive Market, or Unknown Op -/

def LimitRejectsBadAuthOrPausedOrUnknown : Prop :=
  ∀ c pid ms sg ix,
    AgaveTxBounds c ms sg ix → 0 < ix.size →
    ((byteArrayRead ix 0 = 0 ∧ ∀ ctx owner rest, ms = ctx :: owner :: rest →
        ctx.key ∉ sg ∨ owner.key ∉ sg) ∨
     ((byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 3 ∨ byteArrayRead ix 0 = 4) ∧
        ∀ ctx owner rest, ms = ctx :: owner :: rest →
          owner.key ∉ sg ∨ owner.key ≠ (readLimitBook (c.acctOrEmpty ctx.key).data).owner) ∨
     (byteArrayRead ix 0 = 2 ∧ ∀ ctx sysvarIx lpPfl rest, ms = ctx :: sysvarIx :: lpPfl :: rest →
        (readLimitBook (c.acctOrEmpty ctx.key).data).paused ≠ 0 ∨
        sysvarIx.key ≠ sysvarIxPubkey) ∨
     (byteArrayRead ix 0 = 5 ∧ ∀ ctx mkt rest, ms = ctx :: mkt :: rest →
        (Market.readBytes (c.acctOrEmpty mkt.key).data).status ≠ STATUS_ACTIVE) ∨
     6 ≤ (byteArrayRead ix 0).toNat) →
    limitMatcherOk c pid ms sg ix = false ∧ (runLimitMatcher c pid ms sg ix).accts = c.accts

/-! ### Paired 1-to-1 Non-Vacuity Witnesses (`*NV`) -/

def LimitInitPinsOwnerDexProgAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 0 ∧ limitMatcherOk c pid ms sg ix = true

def LimitPlaceOrderAuthValidationAndFrameNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 1 ∧ limitMatcherOk c pid ms sg ix = true

def LimitFillCallerAuthReturnAndFrameNV : Prop :=
  ∃ c pid ms sg ix ctx sysvarIx lpPfl rest preSeq,
    ms = ctx :: sysvarIx :: lpPfl :: rest ∧
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 2 ∧ limitMatcherOk c pid ms sg ix = true ∧
    MatcherReturnOk c (runLimitMatcher c pid ms sg ix) ctx.key ix preSeq ∧
    0 < readQuoteQty ((runLimitMatcher c pid ms sg ix).acctOrEmpty ctx.key).data 0

def LimitCancelAuthClearsAndFrameNV : Prop :=
  ∃ c pid ms sg ix3 ix4,
    AgaveTxBounds c ms sg ix3 ∧ Live c ms ∧
    0 < ix3.size ∧ byteArrayRead ix3 0 = 3 ∧ limitMatcherOk c pid ms sg ix3 = true ∧
    AgaveTxBounds c ms sg ix4 ∧
    0 < ix4.size ∧ byteArrayRead ix4 0 = 4 ∧ limitMatcherOk c pid ms sg ix4 = true

def LimitCrankTrailingMonotoneAndFreshNV : Prop :=
  ∃ c pid ms sg ix,
    AgaveTxBounds c ms sg ix ∧ Live c ms ∧
    0 < ix.size ∧ byteArrayRead ix 0 = 5 ∧ limitMatcherOk c pid ms sg ix = true

def LimitRejectsBadAuthOrPausedOrUnknownNV : Prop :=
  ∃ c pid ctx owner rest sg ixBad ixGood,
    let ms := ctx :: owner :: rest
    AgaveTxBounds c ms sg ixGood ∧ AgaveTxBounds c ms [] ixBad ∧
    0 < ixGood.size ∧ byteArrayRead ixGood 0 = 3 ∧
    0 < ixBad.size ∧ byteArrayRead ixBad 0 = 3 ∧
    limitMatcherOk c pid ms sg ixGood = true ∧
    limitMatcherOk c pid ms [] ixBad = false ∧
    (runLimitMatcher c pid ms [] ixBad).accts = c.accts

/-- Master bundle for `Percolator.LimitMatcher` (6 universal promises + 6 paired `*NV` witnesses). -/
def LimitMatcherPromises : Prop :=
  LimitInitPinsOwnerDexProgAndFrame ∧ LimitInitPinsOwnerDexProgAndFrameNV ∧
  LimitPlaceOrderAuthValidationAndFrame ∧ LimitPlaceOrderAuthValidationAndFrameNV ∧
  LimitFillCallerAuthReturnAndFrame ∧ LimitFillCallerAuthReturnAndFrameNV ∧
  LimitCancelAuthClearsAndFrame ∧ LimitCancelAuthClearsAndFrameNV ∧
  LimitCrankTrailingMonotoneAndFresh ∧ LimitCrankTrailingMonotoneAndFreshNV ∧
  LimitRejectsBadAuthOrPausedOrUnknown ∧ LimitRejectsBadAuthOrPausedOrUnknownNV

end Percolator.Matchers.Audit
