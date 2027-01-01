# Percolator Companion Matchers Formal Audit Guide

This audit guide documents the formally verified security promises for all three Percolator
companion matcher programs, stated directly over their **real compiled `dispatch` functions**
and **`AgaveTxBounds`** transaction serialization via `LeanSVM.Verify.executeChainTxn`, plus the
**unified Op 23 callee CPI contract** (`MatcherReturnOk` / `MatcherCpiReturnOk` + `cpi_of_dispatch`):

1. **`Percolator.Matcher`** (PropAMM / Spread Matcher — 515L incl. DSL module, 272 B `PropCtx`)
2. **`Percolator.LimitMatcher`** (Personal 8-Slot Limit/SL/TP/Trailing/TWAP/OCO Orderbook Matcher — 1,079L over three files, 896 B `LimitBookCtx`)
3. **`Percolator.OracleAmmMatcher`** (Zero-Owner Multi-Market EV+ Oracle AMM Matcher — 1,342L, 1,856 B `OracleAmmCtx`)

- **Audit Statements (READ THIS — 1,069L total, 36.4% of raw program LOC / 32.0% w/ shared `Impl/Common.lean`):**
  - [`Percolator/Matchers/Audit/Common.lean`](Audit/Common.lean) — Unified Op 23 callee contract (`MatcherReturnOk`, `MatcherCpiReturnOk`, `MatcherCpiCallPre`, `MatcherDispatchSvmSpec`, `PropAskHeadroom`, `PropCpiAskHeadroom`)
  - [`Percolator/Matchers/Audit/Matcher.lean`](Audit/Matcher.lean) — PropAMM (4 universal + 4 `*NV`)
  - [`Percolator/Matchers/Audit/LimitMatcher.lean`](Audit/LimitMatcher.lean) — LimitMatcher (6 universal + 6 `*NV`)
  - [`Percolator/Matchers/Audit/OracleAmmMatcher.lean`](Audit/OracleAmmMatcher.lean) — OracleAmmMatcher (4 universal + 4 `*NV`, including full `OracleAmmQuoteContent` with deterministic `decodeFeedQuote`)
  - [`Percolator/Matchers/Audit/MatchersAll.lean`](Audit/MatchersAll.lean) — Combined master bundle (`MatchersAllPromises`)
- **PropAMM DSL handlers:** [`Percolator/Matchers/Impl/MatcherDsl.lean`](Impl/MatcherDsl.lean) declares Op 1 as a whole
  `VerifiedHandlerEv`, the Op 0 and Op 2 guard phases as `Query`s and the Op 2 header commit as a `VerifiedPostStage`.
  Each handler equals its pre-port text:
  [`Percolator/Matchers/Proofs/MatcherDslEq.lean`](Proofs/MatcherDslEq.lean).
- **Shared Wrappers & Decoders:** [`Percolator/Matchers/Impl/Common.lean`](Impl/Common.lean) (404L, incl. pure byte-level `decodeFeedQuote`)
- **Executable Real-Entrypoint ABI Suite (32 `#guard` tests):**
  - [`Percolator/Matchers/Abi/Matcher.lean`](Abi/Matcher.lean) (10 `#guard`s)
  - [`Percolator/Matchers/Abi/LimitMatcher.lean`](Abi/LimitMatcher.lean) (11 `#guard`s)
  - [`Percolator/Matchers/Abi/OracleAmmMatcher.lean`](Abi/OracleAmmMatcher.lean) (11 `#guard`s, incl. reducing/non-flat paused AMM quote)
- **Kernel-Checked Proofs (machine-verified, no human read needed — 29 modular leaves):**
  - [`Percolator/Matchers/Proofs/MatchersAll.lean`](Proofs/MatchersAll.lean) — Master closure theorem
    `matchers_all_complete : MatchersAllPromises`, unified callee CPI contract (`MatcherCalleeContract`),
    namespace hygiene audit, and zero-Core-leak audit

---

## Audit Surface LOC Ratio (`Audit/ < Impl/`)

Every companion matcher maintains a strictly smaller human-audited statement surface than its
on-chain implementation (`1,069L / 2,936L = 36.4%` of raw Impl):
non-comment Impl code):

| Component | On-Chain Program (`Impl`) | Audit Statements (`Audit/`) | Ratio (`Audit / Impl`) | Executable ABI (`Abi/`) |
|---|---:|---:|---:|---:|
| `Percolator.Matcher` | 515L | 198L | 38.4% | 133L (10 `#guard`s) |
| `Percolator.LimitMatcher` | 1,079L | 417L | 38.6% | 216L (11 `#guard`s) |
| `Percolator.OracleAmmMatcher` | 1,342L | 286L | 21.3% | 262L (11 `#guard`s) |
| Shared Callee Contract & Master Bundle | +404L (`Impl/Common.lean`) | +168L (`Audit/Common.lean` 147L + `Audit/MatchersAll.lean` 21L) | — | — |
| **Total** | **2,936L** (3,340L w/ shared) | **1,069L** | **36.4%** (32.0% w/ shared) | **611L (32 `#guard`s)** |

Machine-checked proof leaves (`Percolator/Matchers/Proofs/*.lean`): **23,593L** across 35 modular
leaves (including `MatcherCalleeContract.lean`, `LimitMatcherFokTwap.lean`,
`LimitMatcherFill{Books,Loop,L3}.lean`, `LimitMatcherDsl*.lean`, `OracleAmm{Feed,Quote,QuoteTx,QuoteNV}.lean`).

### `LimitMatcher` handlers on the `LeanSVM.Svm` DSL

The six deployed handlers are declared in [`Impl/LimitMatcherDsl.lean`](Impl/LimitMatcherDsl.lean), over the
kernels of [`Impl/LimitMatcherBase.lean`](Impl/LimitMatcherBase.lean).
[`Proofs/LimitMatcherDslRef.lean`](Proofs/LimitMatcherDslRef.lean) keeps the earlier hand-written handlers,
and [`Proofs/LimitMatcherDslRefine.lean`](Proofs/LimitMatcherDslRefine.lean) collects the `handle*_eq`
equalities between the two. Five hold on every input and state. `InitBook` reads its three public keys before
it zeroes the book, so its equality is stated for serialized runtime inputs (`ValidSerializedInput`), where no
account key can overlap the book's data.

---

## Shared Return-Buffer Layout & Unified Op 23 Callee Contract (`Audit/Common.lean`)

All three matchers are zero-custody, zero-CPI programs that write their quote response directly
into the prefix of their own program-owned `ctx` account:

- **16-byte `MatcherReturnView` header (`ctx[0..16)`):**
  - `magic : UInt32` at offset `0` (`MAGIC_MRET`)
  - `status : UInt32` at offset `4` (`0` on success)
  - `seq : UInt64` at offset `8` (echoed `reqSeq = byteArrayReadU64 ix 24` on quote/fill ops)
- **16-byte per-leg quote slots (`ctx[16 + j * 16 .. 16 + j * 16 + 16)`):**
  - `readQuotePrice b j : UInt64` at offset `16 + j * 16`
  - `readQuoteQty b j : UInt64` at offset `16 + j * 16 + 8`

### Unified Op 23 Callee Contract (`#39` / `#150`)

Defined once in [`Percolator/Matchers/Audit/Common.lean`](Audit/Common.lean) and proved in
[`Percolator/Matchers/Proofs/MatcherCalleeContract.lean`](Proofs/MatcherCalleeContract.lean):

- **Top-level transaction contract (`MatcherReturnOk`):** Valid return header
  `⟨MAGIC_MRET, 0, preSeq + 1⟩`, `1 ≤ k ≤ MAX_LEGS`, `32 + k * 48 ≤ ix.size`, per-leg
  `0 < execP ≤ MAX_PRICE ∧ fillQ ≤ maxQty` for all `j < k`, and strict `{ctx}` account frame.
  All three top-level corollaries quantify over arbitrary caller-supplied `preSeq : UInt64` and
  assume `AgaveTxBounds c ms sg ix`, `Live c ms`, `0 < ix.size`, `byteArrayRead ix 0 = 2`,
  successful execution (`matcherOk` / `limitMatcherOk` / `oracleAmmOk = true`), and matching
  request sequence `byteArrayReadU64 ix 24 = preSeq + 1`:
  - `matcher_returns_ok`: M3 implies `MatcherReturnOk` under `PropAskHeadroom ix` (`offerIsBuying = false ∨ markP + markP * maxMove / BPS_DEN ≤ MAX_PRICE` — see Boundary #1 below).
  - `limitMatcher_returns_ok`: L3 implies `MatcherReturnOk` with zero extra headroom premise.
  - `oracleAmm_returns_ok`: A2 implies `MatcherReturnOk` with zero extra headroom premise.
- **Generic CPI bridge (`cpi_of_dispatch`):** Given any `calleeProg : SvmProgram` and
  `ExtraPre : (UInt64 → UInt8) → CpiInvocation → Prop` satisfying `MatcherDispatchSvmSpec calleeProg ExtraPre`,
  any invocation with matching callee program identity (`isProgInv calleeProgId mem inv`),
  caller-supplied `preSeq : UInt64`, caller preconditions (`MatcherCpiCallPre mem inv ctxInfo preSeq`,
  which require `ctxInfo` non-dup, sole writable callee-owned account, non-wrapping pointers disjoint
  from `ctxInfo.lamportsPtr`, `mem inv.dataPtr = 2`, `32 ≤ inv.dataLen`, and
  `memReadU64 mem (inv.dataPtr + 24) = preSeq + 1`), `ExtraPre mem inv`, and successful linked
  execution (`calleeLinkedProgramCpiHandler calleeProgId calleeProg fallback mem inv = (0, proposedMem)`)
  satisfies `MatcherCpiReturnOk mem proposedMem inv ctxInfo preSeq`:
  - `matcher_cpi_returns_ok`: `Percolator.Matcher.dispatch` satisfies `MatcherCpiReturnOk` under `PropCpiAskHeadroom mem inv` (plus the shared CPI premises above).
  - `limitMatcher_cpi_returns_ok`: `Percolator.LimitMatcher.dispatch` satisfies `MatcherCpiReturnOk` using `ExtraPre := fun mem inv => 0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 2` (discharged automatically from `MatcherCpiCallPre`, so the corollary adds zero extra caller obligation).
  - `oracleAmm_cpi_returns_ok`: `Percolator.OracleAmmMatcher.dispatch` satisfies `MatcherCpiReturnOk` using `ExtraPre := fun mem inv => 0 < inv.dataLen.toNat ∧ mem inv.dataPtr = 2` (discharged automatically from `MatcherCpiCallPre`, so the corollary adds zero extra caller obligation).

---

## Implementation Checklist

- [x] **Real compiled `dispatch` verified directly:** Zero shadow models — every theorem quantifies
      over `Percolator.Matcher.dispatch`, `Percolator.LimitMatcher.dispatch`, and
      `Percolator.OracleAmmMatcher.dispatch` via `LeanSVM.Verify.executeChainTxn` and
      `calleeLinkedProgramCpiHandler`.
- [x] **Zero `Percolator.Core` transitive import leak:** Verified at compile time in
      `Proofs/MatchersAll.lean` (`0 Percolator.Core / PercolatorCore modules imported`) with
      `CERTIFIED_ARTIFACTS=OK (targets=12/12)` and zero ELF byte changes.
- [x] **100% 1-to-1 Substantive Non-Vacuity (`*NV`):** All 14 universal promises are paired 1-to-1
      with 14 concrete outer-existential (`∃`) witnesses executed on real serialized transactions.
      All 3 quote `*NV` witnesses verify `MatcherReturnOk` post-state and positive fill (`0 < fillQ`),
      and `OracleAmmQuoteAuthRiskReturnAndFrameNV` additionally verifies a concrete **reducing /
      non-flat paused AMM quote** (`SIDE_LONG`, `rawBasis = 50_000 < maxQty = 100_000`, `paused = 1`,
      `mode = 1`, proving `fillQ = leg.rawBasis = 50_000`).
- [x] **Zero-slop & strict hygiene:** Zero `sorry`, `admit`, `native_decide`, `bv_decide`,
      `maxHeartbeats`, `maxRecDepth`, zero `;` / `<;>`, all lines <= 120 columns.

---

## Audited Promises & Paired Non-Vacuity Witnesses (14 Universal + 14 `*NV`)

Master theorem:
- `Percolator.Matchers.Proofs.matchers_all_complete : Percolator.Matchers.Audit.MatchersAllPromises`

**Shared premises:** All 14 universal promises assume `AgaveTxBounds c ms sg ix` and `0 < ix.size`.
All 11 successful-execution universal promises (M1–M3, L1–L5, A1–A3) and their paired `*NV`
witnesses additionally assume `Live c ms` (every writable account in `ms` has non-zero lamports so
`commitTx` preserves it rather than garbage-collecting zero-lamport accounts). The 3 rejection
promises (M4, L6, A4) hold unconditionally without `Live c ms`.

**Op 2 Caller-Auth Model (Permissionless vs Introspected):**
- `Percolator.Matcher` Op 2 (`PropAmmQuote`) and `Percolator.OracleAmmMatcher` Op 2
  (`OracleAmmQuote`) are **permissionless** (0 signers required — anyone may invoke Op 2 directly
  or via Core Op 23 CPI to refresh the quote return buffer in `ctx`). Core Op 23 authenticates
  the CPI return via `reqSeq = preSeq + 1` and the pinned `lpPfl.matcherCtx`.
- `Percolator.LimitMatcher` Op 2 (`FillOrders`) mutates resting order quantities and stop-limit
  triggers, so it is **not** permissionless: it authenticates via Solana's `Sysvar1nstructions`
  (`SysvarCallerIsTradeWithMatcher`) that the currently executing top-level instruction is
  `Percolator::TradeWithMatcher` (opcode `23`) invoked on `ctx.percolatorProg` with matching
  pinned `(dex, lpPfl, ctx)`.

### 1. `Percolator.Matcher` — PropAMM / Spread Matcher (`Audit/Matcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| M1 | Op 0 `InitPropAmm` | `MatcherInitPinsAuthorityAndFrame` | `MatcherInitPinsAuthorityAndFrameNV` | Requires co-signed distinct `ctx` and `owner` (`ctx.key ≠ owner.key`), writable program-owned uninitialized 272 B `ctx` (`magic = 0`), `36 ≤ ix.size`, `1 ≤ nAllowed ≤ 8`, `28 + nAllowed * 8 ≤ ix.size`, `halfSpreadBps ≤ BPS_DEN`, and `0 < maxFillQty`. Writes `magic = MAGIC_MRET`, `status = 0`, pins `owner`, `halfSpreadBps`, `impactBps`, `maxFillQty`, `paused`, `allowedCount`, and positive `allowedMarkets[0..nAllowed-1]`, and preserves every account outside `{ctx}`. |
| M2 | Op 1 `UpdatePropAmm` | `MatcherUpdateAuthAndImmutableAllowlist` | `MatcherUpdateAuthAndImmutableAllowlistNV` | Requires distinct `ctx` and `owner`, `owner` signature matching `ctx.owner`, writable program-owned initialized `ctx` (`magic = MAGIC_MRET`), `28 ≤ ix.size`, `halfSpreadBps ≤ BPS_DEN`, and `0 < maxFillQty`. Updates `paused`, `halfSpreadBps`, `impactBps`, and `maxFillQty`, preserves `magic`, `owner`, `allowedCount`, and all 8 `allowedMarkets`, and leaves every account outside `{ctx}` untouched. |
| M3 | Op 2 `PropAmmQuote` (**permissionless**) | `MatcherQuoteBoundsReturnAndFrame` | `MatcherQuoteBoundsReturnAndFrameNV` (verifies `MatcherReturnOk` + `0 < fillQ`) | Permissionless (0-signer). Requires writable program-owned initialized unpaused `ctx` (`paused = 0`), leg count `k = ix[1]` (`1 ≤ k ≤ 8`, `32 + k * 48 ≤ ix.size`), and `1 ≤ allowedCount ≤ 8`. Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slots `(execP, fillQ)` satisfying `PropQuoteLegBound` for every `j < k`: valid mode `∈ {0, 1, 4}`, fresh mark flag `(rFlags &&& 1) = 0`, `0 < maxQty`, `0 < markP ≤ MAX_PRICE`, `0 < execP`, allowlisted `mid`, `fillQ = cappedFill maxQty c0.maxFillQty ≤ min(maxQty, c0.maxFillQty)`, LP-favorable Ask/Bid direction, `maxMove` clamp `abs(execP - markP) ≤ markP * maxMove / BPS_DEN`, and `(offerIsBuying = false ∨ markP + markP * maxMove / BPS_DEN ≤ MAX_PRICE → execP ≤ MAX_PRICE)`. Preserves all config fields and all 8 allowlist entries, and leaves every account outside `{ctx}` untouched. |
| M4 | Ops 0/1/2/≥3 | `MatcherRejectsBadAuthOrPausedOrUnknown` | `MatcherRejectsBadAuthOrPausedOrUnknownNV` | Rejects (`matcherOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` or `owner` signature, Op 1 lacks `owner` signature or mismatches `ctx.owner`, Op 2 is called on a paused `ctx` (`paused ≠ 0`), or `3 ≤ op`. |

M1-M3: a successful op also keeps the context account's program owner (`ctx'.owner` equals the owner before).

### 2. `Percolator.LimitMatcher` — Personal 8-Slot Orderbook Matcher (`Audit/LimitMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| L1 | Op 0 `InitBook` | `LimitInitPinsOwnerDexProgAndFrame` | `LimitInitPinsOwnerDexProgAndFrameNV` | Requires co-signed `ctx` and `owner`, writable program-owned uninitialized 896 B `ctx` (`magic = 0`), and genuine `Dex` (`owner = percProg`, `size = DexOff.size`, `magic = MAGIC_DEX`). Writes `magic = MAGIC_MRET`, `status = 0`, `paused = 0`, pins `(owner, percolatorProg, dex)`, clears all 8 order slots (`active = 0`), and leaves every account outside `{ctx}` untouched. |
| L2 | Op 1 `PlaceOrder` | `LimitPlaceOrderAuthValidationAndFrame` | `LimitPlaceOrderAuthValidationAndFrameNV` | Requires `owner` signature matching `ctx.owner`, writable program-owned initialized `ctx`, `54 ≤ ix.size`, `slotIdx < 8`, `otype ≤ OrdType.twap` (4), `0 < marketId`, `0 < remainingQty`, and `limitPrice ≤ MAX_PRICE`. Activates slot `slotIdx` and pins `orderType = ix[2]`, normalized `makerIsBuy = (if ix[3] != 0 then 1 else 0)`, masked `flags = ix[4] &&& 0x1F` (internal `OrdFlag.triggered` bit cleared), `marketId = ix[6..14)`, `limitPrice = ix[14..22)`, `triggerPrice = ix[22..30)`, `remainingQty = ix[30..38)`, `expirySlot = ix[38..46)`, and `paramA = ix[46..54)` directly to the signed instruction bytes. Preserves `(magic, owner, percolatorProg, dex, paused)` and leaves every account outside `{ctx}` untouched. |
| L3 | Op 2 `FillOrders` (sysvar-gated) | `LimitFillCallerAuthReturnAndFrame` | `LimitFillCallerAuthReturnAndFrameNV` (verifies `MatcherReturnOk` + `0 < fillQ`) | Requires writable program-owned initialized unpaused `ctx`, pinned `lpPfl` (`owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`, `dex = ctx.dex`, `owner = ctx.owner`, `matcherCtx = ctx.key`), canonical `sysvarIx.key = sysvarIxPubkey`, full decoded `SysvarCallerIsTradeWithMatcher` payload (current instruction index `< numIx`, `8 ≤ numAccs ≤ 64`, account 0 = `ctx.dex`, account 3 = `lpPfl.key`, account 5 = `ctx.key`, top-level `programId = ctx.percolatorProg`, `topDataLen ≥ 20`, `topOpcode = 23`), and leg count `k = ix[1]` (`1 ≤ k ≤ 8`, `32 + k * 48 ≤ ix.size`). Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slots with explicit per-leg matched-slot attribution `slotOf : Nat → Nat` satisfying `LimitFillLegBound ... slotOf j` on every `j < k` (with `curSlot := byteArrayReadU64 ix 16`): valid mode `∈ {0, 1, 4}`, `0 < maxQty`, `0 < markP`, `0 < execP ≤ MAX_PRICE`, `0 < fillQ ≤ maxQty`, `takerLim` respected when `≠ 0`, `maxMove` band (`¬ ((mode = 1 ∨ mode = 4) ∧ takerLim ≠ 0) → abs(execP - markP) ≤ markP * maxMove / BPS_DEN`, covering `limitPrice = 0` market/trigger/TWAP orders), and attributed maker slot `mSlot = slotOf j < 8` active pre-tx with matching `marketId`, opposing `makerIsBuy`, `fillQ ≤ s0.remainingQty`, maker `limitPrice` respected when `s0.limitPrice ≠ 0`, Issue `#97` stop-limit trigger latch (`orderType ∈ {stopLoss, takeProfit, trailingStop} → 0 < s'.remainingQty → (s'.flags &&& OrdFlag.triggered) ≠ 0`), expiry gate (`s0.expirySlot = 0 ∨ curSlot ≤ s0.expirySlot`), order-flag gates (`reduceOnly → mode = 1`, `pauseOnRamp → (rFlags &&& 3) = 0`, `postOnly` / ALO passive price vs `markP`, `fillOrKill` / FOK atomic non-TWAP `s'.remainingQty = 0 ∧ ∀ j' < j, slotOf j' ≠ mSlot` and TWAP `s'.remainingQty = 0 ∨ fillQ = s0.triggerPrice`), valid `orderType ≤ OrdType.twap` with `limit → s0.limitPrice ≠ 0`, SL/TP/Trailing trigger gate (`trailingStop → s0.triggerPrice ≠ 0 ∧ s0.paramA ≠ 0` and `(s0.flags &&& OrdFlag.triggered) ≠ 0 ∨ ∃ j' ≤ j, slotOf j' = mSlot ∧ orderTriggerFired s0 markP_{j'}` with exact ceiling `⌈triggerPrice * paramA / BPS_DEN⌉`), and TWAP slice cap, interval readiness, & intra-batch uniqueness (`s0.orderType = OrdType.twap → s0.triggerPrice ≠ 0 ∧ fillQ ≤ s0.triggerPrice ∧ twapReadyU64 curSlot s0.lastFillSlot s0.paramA = true ∧ (0 < s0.paramA → curSlot ≠ 0 → ∀ j' < j, slotOf j' ≠ mSlot)`). Also enforces book-wide `LimitFillBookInvariants ... k slotOf`: immutable fields preserved, `ocoLink` unchanged or cleared to `OCO_NONE`, non-increasing per-slot `remainingQty`, inactive slots stay inactive and a previously positive remainder (`0 < s0.remainingQty`) that reaches zero (`s'.remainingQty = 0`) deactivates the slot (`s'.active = 0`), monotone `OrdFlag.triggered`, per-slot attribution `slotFillSum i ≤ s0.remainingQty - s'.remainingQty` with `∑_{i<8} slotFillSum i = sumFills`, exact OCO-inclusive conservation `remAfter + sumFills + sumOco = remBefore` with `sumOco ≤ sumFills` (where `slotOcoCancel i := (s0.remainingQty - s'.remainingQty) - slotFillSum i`), and OCO-cancel provenance (`0 < slotOcoCancel i → ∃ m < 8, m ≠ i ∧ 0 < slotFillSum m ∧ s0(m).ocoLink.toNat = i ∧ s0(m).marketId = s0(i).marketId`, implying `sumOco = 0` when no OCO partner fires). Preserves immutable book headers and leaves every account outside `{ctx}` untouched. |
| L4 | Ops 3 & 4 `CancelOrder` / `CancelAll` | `LimitCancelAuthClearsAndFrame` | `LimitCancelAuthClearsAndFrameNV` | Requires `owner` signature matching `ctx.owner` and writable program-owned initialized `ctx`. Op 3 enforces `2 ≤ ix.size`, `slotIdx < 8` and sets slot `slotIdx` inactive (`active = 0`). Op 4 sets all 8 slots inactive (`active = 0`). Both preserve immutable book headers and leave every account outside `{ctx}` untouched. |
| L5 | Op 5 `CrankTrailing` | `LimitCrankTrailingMonotoneAndFresh` | `LimitCrankTrailingMonotoneAndFreshNV` | Requires writable program-owned initialized `ctx`, `2 ≤ ix.size`, `slotIdx < 8`, genuine fresh active `Market` (`owner = ctx.percolatorProg`, `size = MktOff.size`, `magic = MAGIC_MARKET`, `dex = ctx.dex`, `status = STATUS_ACTIVE`, `lastOracleSlot ≤ c.slot`, `c.slot - lastOracleSlot ≤ maxStaleness`), and an unlatched active trailing-stop slot on the same `marketId`. Enforces non-strict monotone watermark bounds (`o'.triggerPrice ≤ o0.triggerPrice ∧ o'.triggerPrice ≤ m0.markPrice` for Buy, `o0.triggerPrice ≤ o'.triggerPrice ∧ m0.markPrice ≤ o'.triggerPrice` for Sell), preserves all other 7 slots and immutable book headers, and leaves every account outside `{ctx}` untouched. |
| L6 | Ops 0–5/≥6 | `LimitRejectsBadAuthOrPausedOrUnknown` | `LimitRejectsBadAuthOrPausedOrUnknownNV` | Rejects (`limitMatcherOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` or `owner` signature, Op 1/3/4 lacks `owner` signature or mismatches `ctx.owner`, Op 2 is called on a paused `ctx` or wrong `sysvarIx.key ≠ sysvarIxPubkey`, Op 5 targets a market with `status ≠ STATUS_ACTIVE`, or `6 ≤ op`. |

L1-L5: a successful op also keeps the context account's program owner (`ctx'.owner` equals the owner before).

### 3. `Percolator.OracleAmmMatcher` — Multi-Market EV+ Oracle AMM (`Audit/OracleAmmMatcher.lean`)

| # | Opcode | Universal Promise | Paired Witness (`*NV`) | Exact Guarantee in Lean |
|---|---|---|---|---|
| A1 | Op 0 `InitOracleAmm` | `OracleAmmInitPinsPortfolioMarketsAndFrame` | `OracleAmmInitPinsPortfolioMarketsAndFrameNV` | Requires `ctx` signature, writable program-owned uninitialized 1,856 B `ctx` (`magic = 0`), `lpPfl.key ≠ Pubkey.zero`, executable external `percProg ≠ pid`, `1 ≤ nMkts ≤ 8`, `64 + nMkts * 80 ≤ ix.size`, EV+ spread/skew invariant (`1 ≤ baseSp`, `redSp ≤ baseSp ≤ BPS_DEN`, `crossB ≤ baseSp`, `maxSkew ≤ BPS_DEN`, `maxSkew + crossB ≤ baseSp + redSp`), and `1 ≤ maxUtil ≤ 20_000`. Writes `magic = MAGIC_MRET`, `status = 0`, pins `lpPfl`, `percolatorProg`, `allowedCount`, `baseSpreadBps`, `reduceSpreadBps`, `maxSkewBps`, bounded `cooldownSlots ≤ MAX_AMM_COOLDOWN`, `startSlot = c.slot`, `exitRequestSlot = 0`, and `exitUnlockSlot = 0`, and preserves every account outside `{ctx}`. |
| A1b | Op 0 adapter guard | `OracleAmmAdapterRejectsEwma` | ABI `#guard` in `Abi/OracleAmmMatcher.lean` | `verifyOracleAdapterPda`, the helper through which `InitOracleAmm` binds each `OracleAdapter`, succeeds only if the adapter has `ewmaAlphaBps = 0` and `FLAG_HYBRID_AH` is not set (an EWMA or hybrid after-hours mark can differ from the raw feed that open-vault exits require, #372, #375). Stated on the helper, not on the whole transaction. The `#guard` runs the real entrypoint on one market with `ewmaAlphaBps = 0` and no flags (passes), `ewmaAlphaBps = 2000` (`OErr.feedMismatch`) and `FLAG_HYBRID_AH` with `ewmaAlphaBps = 0` (`OErr.feedMismatch`). |
| A2 | Op 2 `OracleAmmQuote` (**permissionless**) | `OracleAmmQuoteAuthRiskReturnAndFrame` | `OracleAmmQuoteAuthRiskReturnAndFrameNV` (verifies BOTH increasing flat quote + concrete **reducing / non-flat paused** quote w/ `MatcherReturnOk` & `fillQ = leg.rawBasis = 50_000`) | Permissionless (0-signer). Requires writable program-owned initialized `ctx`, `80 ≤ ix.size`, single-leg count `ix[1] = 1`, valid mode `∈ {0, 1, 4}`, `0 < maxQty`, `0 < markP`, `1 ≤ allowedCount ≤ 8`, allowlisted market slot `mSlot < allowedCount`, pinned `lpPfl` (`lpPfl.key = ctx.lpPfl`, `owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`, `dex = ctx.dex`, `matcherCtx = ctx.key`), and pinned oracle feed (`feedAcc.key = slot.feedAccount`, `feedAcc.owner = slot.feedOwner`). Writes 16 B `MatcherReturnView` header `⟨MAGIC_MRET, 0, reqSeq⟩` and 16 B quote slot 0 with `0 < execP ≤ MAX_PRICE` and `fillQ ≤ min(maxQty, slot.maxFillQty)`. Enforces full **`OracleAmmQuoteContent`**: (1) Issue `#56 #2` live-leg freshness (`bankruptMark = 0`, `lastRefreshSlot = c.slot`, `(isRamping &&& 4) = 0 ∨ postOracle = 1` whenever non-flat), (2) `FeedFreshOk` AND deterministic byte-level feed decoding `decodeFeedQuote feedAcc.data slot.feedType = some (feedP, feedC)` across all 4 oracle formats (`FEED_CUSTOM`, `FEED_PYTH_V2`, `FEED_CHAINLINK`, `FEED_SWITCHBOARD`) binding `feedP` and `feedC` to the exact exponent-scaled bytes of `feedAcc.data` with `0 < feedP ≤ MAX_PRICE` and `feedC ≤ feedP * maxConfBps / BPS_DEN`, (3) exact `fillQ = if isReducing && rawFill > ammInv then ammInv else rawFill` where `rawFill = min(maxQty, maxFillQty)`, (4) `mode ≠ 1` band `markLo ≤ execP ≤ markHi`, (5) reducing fills enforce `mode ∈ {1, 4}`, `mode = 1 ∨ (isRamping &&& 3) = 0`, `0 < fillQ = min(rawFill, ammInv) ≤ ammInv`, and (6) increasing fills enforce `paused = 0`, open exit window (`exitRequestSlot ≠ 0 → c.slot < exitUnlockSlot`), `ammInv + fillQ ≤ maxInvQty`, split `maxUtilBps` cap, Issue `#59` 10% IM entry cap (`totalIm + max(linIm, minMm) ≤ equity / 10`), and LP-favorable execution side vs `max/min(markP, feedP) ± confPad`. Preserves immutable config and all 8 `allowedMarkets`, and leaves every account outside `{ctx}` untouched. |
| A3 | Ops 3 & 4 `RequestAmmExit` / `CancelAmmExit` | `OracleAmmExitControlAuthCooldownAndFrame` | `OracleAmmExitControlAuthCooldownAndFrameNV` | Requires writable program-owned initialized `ctx`, pinned `lpPfl` (`lpPfl.key = ctx.lpPfl`, `owner = ctx.percolatorProg`, `size = PflOff.size`, `magic = MAGIC_PORTFOLIO`), and `lpOwner` signature matching `lpPfl.owner`. Op 3 enforces `paused = 0`, `exitRequestSlot = 0`, non-wrapping `c.slot + cooldownSlots < 2^64`, sets `exitRequestSlot = c.slot`, `exitUnlockSlot = c.slot + cooldownSlots`, `lastRewardSlot = c.slot`, and `c0.cumActiveSlots ≤ c'.cumActiveSlots`. Op 4 enforces `exitRequestSlot ≠ 0`, zeroes `exitRequestSlot` and `exitUnlockSlot`, and sets `startSlot = c.slot` and `lastRewardSlot = c.slot`. Both preserve `magic`, `lpPfl`, `dex`, `percolatorProg`, `allowedCount`, `cooldownSlots`, `paused`, all 8 `allowedMarkets`, and every account outside `{ctx}`. `Percolator/Verify/OracleAmmExit.lean` states both ops as `ExitStepIff`: success exactly when `RequestEnabled` / `CancelEnabled` holds, then exactly the writes of `RequestEffect` / `CancelEffect`, and no change on failure. |
| A4 | Ops 0/2/3/4/other | `OracleAmmRejectsBadAuthOrInvalidOp` | `OracleAmmRejectsBadAuthOrInvalidOpNV` | Rejects (`oracleAmmOk = false`, `accts' = c.accts`) when Op 0 lacks `ctx` signature, Op 2 has leg count `ix[1] ≠ 1` (with `2 ≤ ix.size`) or mismatched `lpPfl.key ≠ ctx.lpPfl`, Op 3 lacks `lpOwner` signature / mismatches `lpPfl.owner` / has `exitRequestSlot ≠ 0`, Op 4 lacks `lpOwner` signature / mismatches `lpPfl.owner` / has `exitRequestSlot = 0`, or opcode `∉ {0, 2, 3, 4}`. |

A1-A3: a successful op also keeps the context account's program owner (`ctx'.owner` equals the owner before).

---

## Axiom, Hygiene & Zero-Core-Leak Verification Summary

Reproduce locally (targeted incremental leaf build, zero root rebuild needed):
```bash
lake build --wfail \
  Percolator.Matchers.Impl.Common \
  Percolator.Matchers.Audit.MatchersAll \
  Percolator.Matchers.Abi.Matcher \
  Percolator.Matchers.Abi.LimitMatcher \
  Percolator.Matchers.Abi.OracleAmmMatcher \
  Percolator.Matchers.Proofs.MatchersAll
```

Verified outputs from `Percolator/Matchers/Proofs/MatchersAll.lean`:
- **`LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers."`:**
  `[Hygiene & Axiom Audit PASSED] 3120 theorems under Percolator.Matchers.: 0 unconstrained existentials,`
  `strictly [propext, Classical.choice, Quot.sound].`
- **Zero-Core-Leak Audit:**
  `[Zero-Core-Leak Audit PASSED] 0 Percolator.Core / PercolatorCore modules imported.`
- **Certified Artifacts:**
  `CERTIFIED_ARTIFACTS=OK (targets=12/12)` (all 3 matcher `.so` binaries byte-identical).

---

## Trusted Base, Counterparty Trust & Remaining Boundaries

### Trusted Base & Counterparty Trust
1. **Lean 4 Kernel & Standard Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, `admit`, `native_decide`, `bv_decide`, or custom axioms).
2. **`LeanSVM` Execution Semantics & `AgaveTxBounds`:** Faithfulness of `LeanSVM`'s `SvmState`, `serializeTx`, `commitTx`, `calleeLinkedProgramCpiHandler`, and `AgaveTxBounds` to the Agave Solana runtime, plus Lean-to-sBPF lowering.
3. **`Live c ms` Premise:** All 11 successful-execution universal promises assume writable transaction accounts have non-zero lamports (`Live c ms`), matching rent-exempt Solana accounts in production.
4. **Solana Sysvars (`Clock`, `Instructions`):** The runtime faithfully supplies `c.slot` and `c.unixTimestamp` via `Clock` (`LimitMatcher` Op 5, `OracleAmmMatcher` Ops 0/2/3/4) and genuine instruction introspection data under `sysvarIxPubkey` (`LimitMatcher` Op 2).
5. **Explicit Counterparty & Operator Trust Model:**
   - **EOA LP / Matcher Owner (`PropAMM`, `LimitMatcher`):** The LP `owner` chooses spreads, `maxFillQty`, pause state, and resting orders. Takers do **not** trust the matcher owner for custody (matchers are zero-custody / zero-CPI) or for price safety beyond the taker's own `takerLim` / `maxMove` checks enforced by `Percolator.Core` Op 23. Conversely, an LP binding `lpPfl.matcherCtx` trusts the matcher program and its configured `owner` (or, for `OracleAmmMatcher`, its zero-owner immutable config chosen at Op 0 `InitOracleAmm`) to quote quotes that the LP is willing to take.
   - **Oracle Feed Operators (`OracleAmmMatcher`):** `OracleAmmMatcher` binds each allowlisted market slot to a PDA-authenticated `OracleAdapter` feed account and enforces freshness (`FeedFreshOk`) and confidence bounds (`maxConfBps`), but trusts the underlying Pyth / Chainlink / Switchboard / custom feed publisher not to report a manipulated fresh price within `maxConfBps`.
   - **Permissionless Op 2 Front-Running / Griefing Surface:** Because `PropAmmQuote` and `OracleAmmQuote` are permissionless (0-signer), anyone can overwrite the 16 B return buffer in `ctx` outside a `TradeWithMatcher` CPI. This cannot steal funds or forge an Op 23 fill because `Percolator.Core` Op 23 invokes the matcher atomically via CPI inside the same transaction and requires `ret.seq == preSeq + 1`. On `OracleAmmMatcher`, EWMA state updates are additionally gated by `lastQuoteSlot < c.slot` or authenticated inventory delta (`authFillMag > 0`) to prevent same-slot wash updates.

### Honest Remaining Boundaries
1. **`PropAMM` (`Percolator.Matcher`) Buying-Leg `MAX_PRICE` Headroom (`PropAskHeadroom` / `PropCpiAskHeadroom`):**
   `Percolator/Matcher.lean` checks `0 < markP ≤ MAX_PRICE` and clamps Ask delta to `markP * maxMove / BPS_DEN`, then returns `checkedAdd64 markP delta` without an explicit `execPrice ≤ MAX_PRICE` guard. Accordingly, `PropQuoteLegBound` proves `0 < execP` unconditionally, `execP ≤ MAX_PRICE` unconditionally on selling legs (`offerIsBuying = false`), and `execP ≤ MAX_PRICE` on buying legs under `PropAskHeadroom` (`markP + markP * maxMove / BPS_DEN ≤ MAX_PRICE`). Both `LimitMatcher` and `OracleAmmMatcher` enforce `execP ≤ MAX_PRICE` unconditionally and satisfy `MatcherReturnOk` / `MatcherCpiReturnOk` with zero headroom assumption.
2. **`OracleAmmMatcher` Op 0 Per-Market PDA Loop Details:** Promise A1 verifies header/EV+ spread pinning, bounded cooldown, `startSlot = c.slot`, zero exit slots, and full account framing; the per-market `OracleAdapter` PDA derivation loop (`initAmmMarketsLoop`, including `dex` pinning and `lastRewardSlot = c.slot`) is exercised concretely by `OracleAmmInitPinsPortfolioMarketsAndFrameNV` (with real SHA-256 PDA verification) rather than quantified symbolically over all `nMkts` slots in A1.
3. **`OracleAmmMatcher` Op 2 Internal Dynamic Spread Terms:** Promise A2 (`OracleAmmQuoteContent`) proves all 6 core risk, freshness, deterministic byte-level `decodeFeedQuote` provenance across all 4 oracle formats, band, cap, and LP-favorable execution bounds over real `OracleAmmMatcher.dispatch`; closed-form economic bounds on the internal EWMA volatility / VPIN toxic-flow / quadratic impact / cross-beta surcharges remain at the helper-lemma level (`Percolator/OracleAmmMatcher.lean` Theorems 1–8) rather than exposed in `OracleAmmQuoteContent`.
4. **`LimitMatcher` Op 2 Internal OCO Link-Clearing & Exact Trigger/Improve Formula Details:**
   Promise L3 proves full `Sysvar1nstructions` caller-auth, explicit per-leg matched-slot attribution
   `slotOf` with taker+maker price bounds, `maxMove` band bounds (including `limitPrice = 0` orders),
   expiry (`expirySlot = 0 ∨ curSlot ≤ expirySlot`), SL/TP/Trailing trigger firing
   (`orderTriggerFired` with ceiling trailing delta), order-flag gates (`reduceOnly`, `pauseOnRamp`,
   `postOnly`/ALO, atomic `fillOrKill`/FOK), TWAP slice cap, interval readiness, and intra-batch
   uniqueness (`twapReadyU64` + `0 < paramA → curSlot ≠ 0 → ∀ j' < j, slotOf j' ≠ mSlot`),
   book-wide `remainingQty` monotonicity, exact OCO-inclusive conservation (`sumSlotFills = sumFills`,
   `remAfter + sumFills + sumOco = remBefore`, `sumOco ≤ sumFills`, and pre-tx `ocoLink`/`marketId`
   provenance of every OCO decrement), inactive-slot preservation, and Issue `#97` stop-limit trigger
   latching. OCO sibling link-clearing side effects (`ocoLink := OCO_NONE`), TWAP
   `lastFillSlot := curSlot` writeback, and exact closed-form `computeTriggerExecPrice` /
   `priceImprove` slippage selection (beyond the proved maker/taker limit and `maxMove` band bounds)
   remain internal to `tryFillOrderSlot`.
5. **Cross-Program Economic Composition with `Percolator.Core`:** Each matcher is verified with zero `Percolator.Core` import; `cpi_of_dispatch` exports `MatcherCpiReturnOk` so Core Op 23 can consume any verified matcher directly without circular imports.
6. **Compute Unit (CU) Budgeting:** `LeanSVM`'s verification semantics do not model sBPF instruction-level CU metering; runtime CU limits are covered by LiteSVM integration tests (`cargo test --release`).
