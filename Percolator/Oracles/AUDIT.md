# Companion Oracles Formal Audit Guide (`OracleAdapter` & `EwmaOracle`)

This audit guide documents the formally verified security promises for both Percolator companion oracle programs — **`Percolator.OracleAdapter`** and **`Percolator.EwmaOracle`** — stated directly over their **real compiled `dispatch` and `entrypoint`** functions with **ZERO transitive import of `Percolator.Core` / `PercolatorCore` / `Percolator.Verify`** in `Audit/`.

- **Audit Statements (READ THIS — 1,220L total vs 1,671L Impl = `0.73x`):**
  - [`Percolator/Oracles/Audit/OracleAdapter.lean`](Audit/OracleAdapter.lean) (582L vs 936L Impl = `0.62x`) — 5 universal promises + 7 concrete `*NV` witnesses (incl. Pyth V2 `expo = -8` loaded-market + funding and Hybrid AH 328B)
  - [`Percolator/Oracles/Audit/EwmaOracle.lean`](Audit/EwmaOracle.lean) (640L vs 799L Impl = `0.80x`) — 7 universal promises + 11 concrete `*NV` witnesses (incl. pinned 136B `liveFeedId`/`settleFeedId` Init, Pyth V2 `expo = -8` loaded crank, `STATE_SETTLING`, `MODE_AFTER_HOURS`, and Pyth V2 `TriggerSettle`)
  - [`Percolator/Oracles/Audit/OraclesAll.lean`](Audit/OraclesAll.lean) (18L) — Combined master bundle (`OraclesAllPromises`)
- **Executable ABI Suites (28 `#guard`s):**
  - [`Percolator/Oracles/Abi/OracleAdapter.lean`](Abi/OracleAdapter.lean) (203L) — 12 direct `OracleAdapter.entrypoint` `#guard`s (`5/5/2`, real off-curve SHA-256 PDA `["orac", adp, 252]`)
  - [`Percolator/Oracles/Abi/EwmaOracle.lean`](Abi/EwmaOracle.lean) (240L) — 16 `#guard`s (`5/4/5/2`: 14 direct `EwmaOracle.entrypoint` + 2 `runEwma` dispatch-committed checks, real off-curve SHA-256 PDA `["ewo", cfg, 254]`)
- **Kernel-Checked Proofs (22 leaves, machine-verified, no human read needed):**
  - [`Percolator/Oracles/Proofs/OracleAdapterCommon.lean`](Proofs/OracleAdapterCommon.lean) (1,022L) — Shared SVM/frame/clock/PDA/Custom-feed helpers for `OracleAdapter`
  - [`Percolator/Oracles/Proofs/OraclesCpiHelper.lean`](Proofs/OraclesCpiHelper.lean) (903L) — Shared CPI `UpdateOracle` payload extraction & `parseOracleFeed` state-equality lemmas
  - [`Percolator/Oracles/Proofs/OraclesCpiBound.lean`](Proofs/OraclesCpiBound.lean) (994L) — Exact CPI target (`percProg`), metas (`[mkt(W,¬S), pda(¬W,S)]`), and PDA signer seeds (`["orac", adp, bump]` / `["ewo", cfg, bump]`) binding over arbitrary post-CPI states
  - [`Percolator/Oracles/Proofs/OraclesCpiFrame.lean`](Proofs/OraclesCpiFrame.lean) (499L) — Universal `commitTx` non-writable-account frame preservation (`k ∉ {slot0, slot1}`) for Op 1 cranks
  - [`Percolator/Oracles/Proofs/OraclesPyth.lean`](Proofs/OraclesPyth.lean) (1,029L) — Shared Pyth V2 parser (`parseOracleFeed_pyth_slot_ok`, `pythScaleOk_unique`), `computeCrankStep` and `crankStepAndFunding` price and budget binding, and Clock `unixTimestamp` extraction
  - [`Percolator/Oracles/Proofs/OracleAdapterInit.lean`](Proofs/OracleAdapterInit.lean) (1,165L) — Universal Op 0 proofs (`AdapterInitAuthAndPin`, `AdapterInitRejectsBadAuthOrParams`)
  - [`Percolator/Oracles/Proofs/OracleAdapterCrank.lean`](Proofs/OracleAdapterCrank.lean) (1,062L) — Op 1 pre-CPI facts, `crankStepAndFunding` clamp, `wholeFunding` (sends exactly `fundingSent`, at most what is due), Pyth V2 + Custom rejection, and unknown-op proofs
  - [`Percolator/Oracles/Proofs/OracleAdapterCrankFrame.lean`](Proofs/OracleAdapterCrankFrame.lean) (510L) — Universal Adapter Op 1 `commitTx` post-state, `AdapterImmutableEq`, hybrid `lastBaseId` monotonicity, and frame preservation
  - [`Percolator/Oracles/Proofs/OracleAdapterCrankPost.lean`](Proofs/OracleAdapterCrankPost.lean) (1,747L) — Universal Op 1 Pyth V2 + Custom price binding, non-vacuous `readBasePubId` Hybrid AH, `UpdateOracleCpiBound`, clamp, and post-state/frame (`AdapterCrankGuardAndClamp`)
  - [`Percolator/Oracles/Proofs/OraclesPythNV.lean`](Proofs/OraclesPythNV.lean) (268L) — Concrete loaded-market Pyth V2 `expo = -8` + `fundingCfg ≠ 0` (`0 < cpiFundE6`) and Hybrid AH 328B fresh+carry `*NV` witnesses
  - [`Percolator/Oracles/Proofs/OracleAdapterNV.lean`](Proofs/OracleAdapterNV.lean) (166L) — All 7 `OracleAdapter` `*NV` witnesses + `oracleAdapter_complete`
  - [`Percolator/Oracles/Proofs/EwmaOracleInitPda.lean`](Proofs/EwmaOracleInitPda.lean) (598L) — Exact SHA-256 `["ewo", cfg, bump]` PDA & Clock sysvar helpers for `EwmaOracle`
  - [`Percolator/Oracles/Proofs/EwmaOracleInitHelper.lean`](Proofs/EwmaOracleInitHelper.lean) (1,356L) — Modular store/readback (`flags`, `liveFeedId`, `settleFeedId`, all 29 `EwoOff` fields) & frame helpers for `EwmaOracle` Op 0
  - [`Percolator/Oracles/Proofs/EwmaOracleInit.lean`](Proofs/EwmaOracleInit.lean) (1,324L) — Universal Op 0 proofs (`EwmaInitAuthAndBudget`, `EwmaInitRejectsBadAuthOrBudget`)
  - [`Percolator/Oracles/Proofs/EwmaOracleCrank.lean`](Proofs/EwmaOracleCrank.lean) (1,200L) — Op 1 pre-CPI setup, live-feed validation, and unknown-op proofs
  - [`Percolator/Oracles/Proofs/EwmaOracleCrankAh.lean`](Proofs/EwmaOracleCrankAh.lean) (227L) — After-hours EWMA drift, step-cap, and `[bandLo, bandHi]` band-clamp proof helpers
  - [`Percolator/Oracles/Proofs/EwmaPyth.lean`](Proofs/EwmaPyth.lean) (783L) — EWMA Op 1 Pyth V2 parsing, 24-field `EwmaImmutableEq`, `STATE_SETTLING` irreversibility, and `commitTx` post-state/frame helpers
  - [`Percolator/Oracles/Proofs/EwmaOracleCrankPost.lean`](Proofs/EwmaOracleCrankPost.lean) (1,578L) — Universal Op 1 Pyth V2 + Custom `ewmaLiveStepBound`, non-vacuous live/AH arms, `UpdateOracleCpiBound`, post-state/frame, and C-1 pre-CPI rejection (`EwmaCrankGuardAndBounds`, `EwmaCrankRejectsTerminatedOrSpoofed`)
  - [`Percolator/Oracles/Proofs/EwmaOracleSettle.lean`](Proofs/EwmaOracleSettle.lean) (1,254L) — Universal Op 2 Custom + Pyth V2 (`FLAG_PIN_SETTLE_FID`, `expirySlot ≤ postedSlot`, `#50` `publishTime` bound, `EwmaImmutableEq` + mutable-field frame) proofs (`EwmaTriggerSettleMonotonicAndFrame`, `EwmaTriggerSettleRejectsAfterHoursOrPremature`)
  - [`Percolator/Oracles/Proofs/EwmaPythNV.lean`](Proofs/EwmaPythNV.lean) (399L) — Concrete Pyth V2 `expo = -8` loaded crank, `STATE_SETTLING`, `MODE_AFTER_HOURS` stale-Pyth fallback, and Pyth V2 `TriggerSettle` `*NV` witnesses
  - [`Percolator/Oracles/Proofs/EwmaOracleNV.lean`](Proofs/EwmaOracleNV.lean) (294L) — All 11 `EwmaOracle` `*NV` witnesses + `ewmaOracle_complete` + `oracles_all_complete` + full `Percolator.Oracles.` namespace hygiene audit

---

## Reading Lean as a Rust Engineer (2-Minute Primer)

You do **not** need to know Lean to audit what these oracle programs guarantee. Only `Audit/*.lean` (1,240L of concise universal promises) and the two on-chain programs ([`OracleAdapter.lean`](../OracleAdapter.lean), [`EwmaOracle.lean`](../EwmaOracle.lean) with its handlers in [`EwmaDsl.lean`](../Oracle/Impl/EwmaDsl.lean)) require human review:

| Lean syntax | Rust mental model |
|---|---|
| `Prop` / `def MyPromise : Prop := ...` | A formal specification / invariant claim (a type whose inhabitants are proofs). |
| `theorem my_proof : MyPromise := ...` | A compile-time guarantee checked by Lean's kernel that `MyPromise` holds for **all** inputs. |
| `∀ x, P x` | "For every possible input `x` (all `Chain`s, `Pubkey`s, `UInt64`s, accounts)..." — exhaustive over the full `2^64` state space. |
| `∃ x, P x` | "There exists a concrete input `x` such that `P x` holds." |
| `A → B` | "If precondition `A` holds, then postcondition `B` holds." |
| `dispatch input s = .ok () post` | `Result::Ok(post)` — the on-chain instruction succeeded and produced SVM state `post`. |
| `dispatch input s = .err e s` | `Result::Err(e)` — the instruction aborted with error code `e` and left state unchanged. |
| `adapterOk` / `ewmaOk` | Transaction succeeded under the real `OracleAdapter.dispatch` / `EwmaOracle.dispatch` with `defaultCpiHandler`. |
| `adapterDispatchWith cpiH` / `ewmaDispatchWith cpiH` | Execution under the real `dispatch` parameterized over **any** external `cpiH : VerifyCpiHandler`. |
| `*NV` (Non-Vacuity Witness) | A **proved concrete integration test** (`∃ c ..., ...`) proving the universal promise's preconditions are satisfiable on a real transaction (prevents vacuous `False → anything` proofs). |
| Why you don't need to read `Proofs/` | Lean's small trusted kernel machine-checks every proof under strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`). |
| Local verification | `lake build --wfail Percolator.Oracles.Audit.OraclesAll Percolator.Oracles.Abi.OracleAdapter Percolator.Oracles.Abi.EwmaOracle Percolator.Oracles.Proofs.OracleAdapterNV Percolator.Oracles.Proofs.EwmaOracleNV` |

---

## Implementation Coverage Checklist

| Program | Opcode | Handler | Universal Safety Promise | Universal Reject Promise | Paired `*NV` | ABI `#guard`s |
|---|---|---|---|---|---|---|
| `OracleAdapter` | Op 0 `InitAdapter` | `handleInitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitRejectsBadAuthOrParams` | 2 | 5 (`entrypoint`) |
| `OracleAdapter` | Op 1 `Crank` | `handleCrank` | `AdapterCrankGuardAndClamp` | `AdapterCrankRejectsStaleOrBadFeed` | 4 (incl. Pyth `-8` loaded+funding & Hybrid) | 5 (`entrypoint`) |
| `OracleAdapter` | Op `≥ 2` & empty | `dispatch` fallthrough | — | `AdapterUnknownOpRejects` | 1 | 2 (`entrypoint`) |
| `EwmaOracle` | Op 0 `InitEwmaOracle` | `handleInitEwmaOracle` | `EwmaInitAuthAndBudget` | `EwmaInitRejectsBadAuthOrBudget` | 2 | 5 (4 `entrypoint` + 1 `runEwma` commit) |
| `EwmaOracle` | Op 1 `Crank` | `handleCrank` | `EwmaCrankGuardAndBounds` | `EwmaCrankRejectsTerminatedOrSpoofed` | 5 (incl. Pyth `-8` loaded, Settling, AH) | 4 (`entrypoint`) |
| `EwmaOracle` | Op 2 `TriggerSettle` | `handleTriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | 3 (incl. Pyth `-8` `#50` settle) | 5 (4 `entrypoint` + 1 `runEwma` commit) |
| `EwmaOracle` | Op `≥ 3` & empty | `dispatch` fallthrough | — | `EwmaUnknownOpRejects` | 1 | 2 (`entrypoint`) |

---

## Audited Promises & Concrete Non-Vacuity Witnesses (`*NV`)

Master theorems:
- `Percolator.Oracles.Proofs.oracleAdapter_complete : Percolator.Oracles.Audit.OracleAdapterPromises`
- `Percolator.Oracles.Proofs.ewmaOracle_complete : Percolator.Oracles.Audit.EwmaOraclePromises`
- `Percolator.Oracles.Proofs.oracles_all_complete : Percolator.Oracles.Audit.OraclesAllPromises`

### 1. `Percolator.OracleAdapter` (`Audit/OracleAdapter.lean` — 5 Promises + 7 `*NV`)

| # | Opcode | Promise (`Audit/OracleAdapter.lean`) | Witnesses (`*NV`) | Plain-English Guarantee (Verbatim Match to Lean) |
|---|---|---|---|---|
| 1 | Op 0 `InitAdapter` | `AdapterInitAuthAndPin` | `AdapterInitAuthAndPinNV` | Zero-admin initialization (`28 ≤ ix.size`): enforces `adp ∈ sg`, `metaIsWritable`, `(c.acctOrEmpty adp.key).owner = pid`, `validAdapterSize` (`312B` or `328B`), fresh `magic = 0`, `mkt` owned by `percProg` with `MktOff.size`, `MAGIC_MARKET`, `status ≠ STATUS_TOMBSTONED`, and `oracleAuth ≠ Pubkey.zero` (no PDA check in `handleInitAdapter`), `feedType ≤ FEED_SWITCHBOARD`, `1 ≤ maxFeedAge ≤ MAX_ORACLE_STALENESS`, `maxConfBps ≤ BPS_DEN`, `fundingBpsPerStep ≤ BPS_DEN`, nonzero Pyth `feedId` when `60 ≤ ix.size ∧ feedType = FEED_PYTH_V2`, persists `magic = MAGIC_ADAPTER`, `feedType`, `percProg`, `market`, `feedAccount`, `feedOwner`, `maxFeedAge`, `maxConfBps`, `fundingBpsPerStep`, and preserves every account `k ≠ adp.key` bit-for-bit. |
| 2 | Op 0 `InitAdapter` | `AdapterInitRejectsBadAuthOrParams` | `AdapterInitRejectsBadAuthOrParamsNV` | Under `28 ≤ ix.size`: rejects (`adapterOk = false`, `accts' = c.accts`) whenever `adp ∉ sg`, `magic ≠ 0`, `maxFeedAge = 0`, `MAX_ORACLE_STALENESS < maxFeedAge`, or `FEED_SWITCHBOARD < feedType`. |
| 3 | Op 1 `Crank` | `AdapterCrankGuardAndClamp` | `AdapterCrankGuardAndClampNV`, `AdapterCrankPythLoadedNV`, `AdapterCrankHybridNV` | Universally over **any** `cpiH : VerifyCpiHandler`: any passing Op 1 verifies `adp` owned by `pid` / `validAdapterSize` (`312B` or `328B`) / `MAGIC_ADAPTER`, pinned `percProg`/`market`/`feedAccount`/`feedOwner`, `mkt` owned by `percProg` with `MktOff.size` and `MAGIC_MARKET`, Pyth `feedId` pinning when `feedType = FEED_PYTH_V2 ∧ FLAG_PIN_FID ≠ 0`, full validity (`customValidQuote` / `pythValidQuote`: size, disc/magic, `verLevel = 1`, `price > 0`, `publishTime` age + 30s future bound + `postedSlot ≤ c.slot`, `pythScaleOk` E6 scaling, `maxConfBps` ratio) AND direct `cpiNewP` price binding (`AdapterSingleLegBound` across all 4 `(ewmaAlphaBps, ewmaPrice, ewmaMaxDevBps)` configurations: pass-through `alpha = 0`, initial EWMA seeding `alpha > 0 ∧ prevEwma = 0`, unclamped EWMA `maxDevBps = 0`, and outlier-clamped EWMA `ewmaClampFeedU64` with `maxDevBps > 0`) for BOTH `FEED_CUSTOM` AND `FEED_PYTH_V2` when non-hybrid (`FLAG_HYBRID_AH = 0`) AND single-leg (`FLAG_HAS_QUOTE = 0`), AND non-vacuous Hybrid AH (`FLAG_HYBRID_AH ≠ 0`) 328B enforcement: either (a) fresh publication binding `readBasePubId fData a0.feedType` (Pyth `publishTime`, Custom `publishSlot`, Chainlink `latestRoundId`, Switchboard `resSlot`) strictly monotonically (`pubId ≠ 2^64 - 1 ∧ lastBaseId < pubId + 1`) plus `customValidQuote`/`pythValidQuote`, or (b) bounded carry-forward (`lastBaseId ≠ 0`, `lastValidBaseSlot ≤ c.slot`, `c.slot - lastValidBaseSlot ≤ mkt.maxStaleness`, `0 < ewmaPrice`). Directly binds the **actual emitted CPI invocation** via `UpdateOracleCpiBound`: `post.cpiTrace = [inv]`, target `percProg.key`, metas `[mkt(W,¬S), oracPda(¬W,S)]`, PDA signer seeds `["orac", adp.key, a0.pdaBump]`, `IxOp.updateOracle`, empty-market `cpiFundE6 = 0`, loaded-market clamp (`1 ≤ oldP` and `oldP + ⌊oldP * effMaxMove / 10000⌋ < 2^64`) `abs(cpiNewP - oldP) + cpiFundE6 ≤ ⌊oldP * effMaxMove / 10000⌋`, and crank post-state/frame under `AdapterLive`: preserves `AdapterImmutableEq`, exact byte identity when non-EWMA/non-hybrid, monotonic `lastBaseId` update or carry-preservation in hybrid mode, and every account `k ∉ {adp.key, mkt.key}` bit-for-bit unchanged. |
| 4 | Op 1 `Crank` | `AdapterCrankRejectsStaleOrBadFeed` | `AdapterCrankRejectsStaleOrBadFeedNV` | Universally over **any** `cpiH`: Op 1 aborts **before CPI** (`t.cpiTrace = []`, `adapterOk = false`, `accts' = c.accts`) whenever `percProg`, `market`, `feed`, or `feed.owner` mismatches pinned adapter fields; on a non-hybrid `FEED_CUSTOM` feed whenever `c.slot < f0.publishSlot`, `a0.maxFeedAge < c.slot - f0.publishSlot`, or `⌊f0.price * a0.maxConfBps / 10000⌋ < f0.conf`; OR on a non-hybrid `FEED_PYTH_V2` feed whenever `fd.size < 133`, `disc ≠ DISC_PYTH_V2`, `verLevel ≠ 1`, pinned `feedId` mismatches (`FLAG_PIN_FID ≠ 0`), `rawPrice = 0` or negative sign bit, `¬ pythFreshOk` (incl. 30s future bound & `postedSlot`), or scaled confidence exceeds `maxConfBps` (`∃ feedP feedC, pythScaleOk ... ∧ ⌊feedP * maxConfBps / 10000⌋ < feedC`). |
| 5 | Op `≥ 2` & empty | `AdapterUnknownOpRejects` | `AdapterUnknownOpRejectsNV` | Universally over **any** `cpiH`: `ix.size = 0` or `2 ≤ byteArrayRead ix 0` always aborts pre-CPI (`t.cpiTrace = []`) with `adapterOk = false` and unchanged accounts. |

### 2. `Percolator.EwmaOracle` (`Audit/EwmaOracle.lean` — 7 Promises + 11 `*NV`)

| # | Opcode | Promise (`Audit/EwmaOracle.lean`) | Witnesses (`*NV`) | Plain-English Guarantee (Verbatim Match to Lean) |
|---|---|---|---|---|
| 6 | Op 0 `InitEwmaOracle` | `EwmaInitAuthAndBudget` | `EwmaInitAuthAndBudgetNV` | Under `AgaveTxBounds` and `EwmaLive`, zero-key initialization (`72 ≤ ix.size`): enforces `cfg ∈ sg`, `metaIsWritable`, `(c.acctOrEmpty cfg.key).owner = pid`, `EwoOff.size` (`376B`), fresh `magic = 0`, `percProg.executable = true`, `percProg ≠ pid`, `ewoPda ∉ sg`, exact SHA-256 PDA (`Sha256.hash ("ewo" ++ cfg.key ++ [pdaBump] ++ pid ++ pdaMarkerBytes) = ewoPda.key`), `mkt` owned by `percProg` with `MAGIC_MARKET`, `STATUS_ACTIVE`, and `oracleAuth = ewoPda.key`, `mode ∈ {MODE_AFTER_HOURS = 0, MODE_TERMINAL = 1}`, `feedKind ≤ FEED_SWITCHBOARD`, `ahBandBps ≤ BPS_DEN`, `1 ≤ maxFeedAge ≤ 9000`, `settleMaxAge ≤ 9000`, `1 ≤ markHorizonSlots ≤ MAX_MARK_HORIZON_SLOTS`, `evBudgetOkU64 = true`, persists all 29 `EwoOff` fields (including `flags` = bitwise OR of `FLAG_PIN_LIVE_FID` when `pinLive` and `FLAG_PIN_SETTLE_FID` when `pinSettle`, `liveFeedId = ix[72..104]` when `104 ≤ ix.size ∧ ix[72..104] ≠ 0` else `Pubkey.zero`, and `settleFeedId = ix[104..136]` when `136 ≤ ix.size ∧ ix[104..136] ≠ 0` else `Pubkey.zero`), and preserves every account `k ≠ cfg.key` bit-for-bit. |
| 7 | Op 0 `InitEwmaOracle` | `EwmaInitRejectsBadAuthOrBudget` | `EwmaInitRejectsBadAuthOrBudgetNV` | Under `72 ≤ ix.size`: rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `cfg ∉ sg`, `magic ≠ 0`, `9000 < maxFeedAge`, `mode ∉ {MODE_AFTER_HOURS, MODE_TERMINAL}`, or `evBudgetOkU64 = false`. |
| 8 | Op 1 `Crank` | `EwmaCrankGuardAndBounds` | `EwmaCrankGuardAndBoundsNV`, `EwmaCrankPythLoadedNV`, `EwmaCrankSettlingNV`, `EwmaCrankAfterHoursNV` | Universally over **any** `cpiH`: any passing Op 1 verifies writable `cfg` owned by `pid`/`376B`/`MAGIC_EWMA_ORACLE`, `state ∈ {STATE_LIVE, STATE_SETTLING}`, pinned `percProg`/`market`, `mkt` owned by `percProg` with `MktOff.size` and `MAGIC_MARKET`, directly binds the **actual emitted CPI invocation** via `UpdateOracleCpiBound` (target `percProg.key`, metas `[mkt(W,¬S), ewoPda(¬W,S)]`, PDA signer seeds `["ewo", cfg.key, e0.pdaBump]`, `IxOp.updateOracle`, funding bytes `0`), and guarantees: (a) in `STATE_SETTLING`, exact `settledPrice` snap on empty markets or monotonic convergence inside `[min curMark settledPrice, max curMark settledPrice]` bounded by `maxAllowedNat` on non-empty markets; (b) in `STATE_LIVE`, pinned `liveFeed`/`liveFeedOwner`, Pyth `liveFeedId` pinning when `FLAG_PIN_LIVE_FID ≠ 0`, and EITHER a non-vacuous fresh live feed (`feedKind ≤ FEED_SWITCHBOARD`, empty-market `BPS_DEN ≤ cpiNewP ≤ MAX_PRICE`, non-empty step `≤ maxAllowedNat`, plus full `customValidQuote`/`pythValidQuote` AND direct `ewmaLiveStepBound` price binding for BOTH `FEED_CUSTOM` AND `FEED_PYTH_V2`) OR an authorized **after-hours fallback** proving live-feed validation failed (`FEED_CUSTOM → ¬ ∃ p c, customValidQuote ...` and `FEED_PYTH_V2 → ¬ ∃ p c, pythValidQuote ...`, mutually exclusive with the fresh-feed arm) on a **non-empty** market (`isEmpty = false`) with `cpiNewP ≠ curMark` (C-1 zero-drift fix), `premBiased ∉ {0, PREM_ZERO}`, step `≤ maxAllowedNat` (under `BPS_DEN ≤ curMark ≤ MAX_PRICE ∧ rawMaxMove ≤ BPS_DEN`), and directional `[bandLo, bandHi]` band safety (under `ahBandBps ≠ 0 ∧ lastLivePrice ≠ 0`); AND under `EwmaLive`, proves crank post-state/frame: preserves `EwmaImmutableEq` (all 24 birth-immutable `EwoOff` fields including `magic`, `flags`, `liveFeedId`, and `settleFeedId`), updates `ewmaPrice = cpiNewP` and `lastCrankSlot = c.slot`, enforces `STATE_SETTLING` irreversibility (`settledPrice` & `lastLivePrice` unchanged, `state ∈ {STATE_SETTLING, STATE_TERMINATED}` — can NEVER revert to `STATE_LIVE`), preserves `STATE_LIVE` when live, and leaves every account `k ∉ {cfg.key, mkt.key}` bit-for-bit unchanged. |
| 9 | Op 1 `Crank` | `EwmaCrankRejectsTerminatedOrSpoofed` | `EwmaCrankRejectsTerminatedOrSpoofedNV` | Universally over **any** `cpiH`: Op 1 aborts **before CPI** (`t.cpiTrace = []`, `ewmaOk = false`, `accts' = c.accts`) whenever `state ∉ {STATE_LIVE, STATE_SETTLING}`, `percProg ≠ e0.percProg`, `mkt ≠ e0.market`, OR in `STATE_LIVE` when `liveFeed ≠ e0.liveFeed`, `liveFeed.owner ≠ e0.liveFeedOwner`, OR on an **empty OR zero-drift (`C-1`)** market (`isEmpty = true ∨ premBiased ∈ {0, PREM_ZERO}`) with `FEED_CUSTOM` (size `< 32B`, `magic ≠ MAGIC_FEED`, future/stale `publishSlot`, `price = 0` or `> MAX_PRICE`, or wide `conf`) OR `FEED_PYTH_V2` (size `< 133B`, `disc ≠ DISC_PYTH_V2`, `verLevel ≠ 1`, pinned `liveFeedId` mismatch, `rawPrice = 0` or negative, `¬ pythFreshOk`, or wide scaled `conf` under `pythScaleOk`). |
| 10 | Op 2 `TriggerSettle` | `EwmaTriggerSettleMonotonicAndFrame` | `EwmaTriggerSettleMonotonicAndFrameNV`, `EwmaTriggerSettlePythNV` | Under `AgaveTxBounds` and `EwmaLive`, enforces writable `cfg` owned by `pid`/`376B`/`MAGIC_EWMA_ORACLE`, `mode = MODE_TERMINAL`, `state = STATE_LIVE`, pinned `percProg`/`market`/`settleFeed`/`settleFeedOwner`, `mkt` owned by `percProg` with `STATUS_ACTIVE`, `expirySlot ≤ c.slot`, preserves `EwmaImmutableEq e1 e0` (all 24 birth-immutable `EwoOff` fields — including `magic`, `flags`, `liveFeedId`, `settleFeedId`, `mode`, `percProg`, `market`, `expirySlot`, and settle bounds, so Op 2 cannot clear `magic` to allow re-Init back to `STATE_LIVE`) plus `ewmaPrice`, `lastCrankSlot`, and `lastLivePrice` unchanged, irreversible transition `e1.state ∈ {STATE_SETTLING, STATE_TERMINATED}`, `minSettlePrice ≤ e1.settledPrice ≤ maxSettlePrice`, full post-expiry/freshness/confidence/price binding for BOTH `FEED_CUSTOM` AND `FEED_PYTH_V2` (incl. `FLAG_PIN_SETTLE_FID`, `expirySlot ≤ postedSlot`, `#50` Pyth `publishTime` bound `curTs < pubTime ∨ curTs - pubTime ≤ (c.slot - expirySlot) / 3`, `pythValidQuote`, `e1.settledPrice = feedP`, and exact `e1.state`), and bit-for-bit frame preservation of every account `k ≠ cfg.key`. Under `AgaveTxBounds` and `EwmaLive`, together with Op 0 (`magic = 0` guard) and Op 1 (`EwmaImmutableEq` + `STATE_SETTLING` irreversibility), the settle latch and feed-id pins carry end-to-end across Init, Crank, and TriggerSettle. |
| 11 | Op 2 `TriggerSettle` | `EwmaTriggerSettleRejectsAfterHoursOrPremature` | `EwmaTriggerSettleRejectsAfterHoursOrPrematureNV` | Rejects (`ewmaOk = false`, `accts' = c.accts`) whenever `mode ≠ MODE_TERMINAL`, `state ≠ STATE_LIVE`, `c.slot < expirySlot`; on `FEED_CUSTOM` whenever `f0.publishSlot < expirySlot`, `f0.price < minSettlePrice`, or `maxSettlePrice < f0.price`; OR on `FEED_PYTH_V2` whenever `sData.size < 133`, `disc ≠ DISC_PYTH_V2`, `verLevel ≠ 1`, pinned `settleFeedId` mismatches, `rawPrice = 0` or negative, `¬ pythFreshOk` (under `effMaxAge`), `postedSlot < expirySlot`, `#50` `publishTime` bound fails (`pubTime ≤ curTs ∧ (c.slot - expirySlot) / 3 < curTs - pubTime`), or scaled price under `pythScaleOk` falls outside `[minSettlePrice, maxSettlePrice]`. |
| 12 | Op `≥ 3` & empty | `EwmaUnknownOpRejects` | `EwmaUnknownOpRejectsNV` | Universally over **any** `cpiH`: `ix.size = 0` or `3 ≤ byteArrayRead ix 0` always aborts pre-CPI (`t.cpiTrace = []`) with `ewmaOk = false` and unchanged accounts. |

---

## Audit Surface, LOC Breakdown & Certified Binaries

| Layer | File(s) | LOC | Notes |
|---|---|---:|---|
| **Impl (deployed)** | `Percolator/OracleAdapter.lean` | 936 | Untouched (0 ELF changes) |
| **Impl (deployed)** | `Percolator/EwmaOracle.lean` | 59 | Dispatcher over the DSL handlers |
| **Impl (deployed)** | `Percolator/Oracle/Impl/EwmaDsl.lean` | 740 | `LeanSVM.Svm` DSL guards and `VerifiedPostStage` commits |
| **Impl Total** | 3 files | **1,671** | — |
| **Audit Surface** | `Percolator/Oracles/Audit/OracleAdapter.lean` | 582 | `Audit / Impl = 0.62x`, ZERO `Percolator.Core` / `Verify` import |
| **Audit Surface** | `Percolator/Oracles/Audit/EwmaOracle.lean` | 640 | `Audit / Impl = 0.80x`, ZERO `Percolator.Core` / `Verify` import |
| **Audit Surface** | `Percolator/Oracles/Audit/OraclesAll.lean` | 18 | Combined bundle (`OraclesAllPromises`) |
| **Audit Total** | 3 files | **1,220** | **Combined `Audit / Impl = 0.73x` (`< 0.85x`)** |
| **Executable ABI** | `Percolator/Oracles/Abi/{OracleAdapter,EwmaOracle}.lean` | 443 | 28 `#guard`s (`12` direct Adapter + `14` direct & `2` commit EWMA) |
| **Machine Proofs** | `Percolator/Oracles/Proofs/*.lean` (22 leaves) | 18,845 | All new Pyth/Frame/NV leaves `< 785L` |

### Transitive Import Isolation (`Audit/` ZERO Core / Verify Leak)
The complete transitive `Percolator.*` import closure of `Percolator.Oracles.Audit.OraclesAll` contains only:
`Percolator.Layout`, `Percolator.OracleAdapter`, `Percolator.EwmaOracle`, `Percolator.Oracle.Impl.EwmaDsl`, and `Percolator.Oracles.Audit.*` (**0** references to `Percolator.Core`, `PercolatorCore`, `Percolator.Verify`, or `Percolator.Oracles.Proofs`).

### Certified sBPF Binaries (Exact `TypedCertified*` Pins)
`oracle_adapter.so` uses DSL guard queries and post-stages in `Percolator/Oracle/Impl/AdapterDsl.lean`. `ewma_oracle.so`
is built from the DSL handlers in `Percolator/Oracle/Impl/EwmaDsl.lean`.
[`EwmaDslEq.lean`](Proofs/EwmaDslEq.lean) proves each handler equal, on every input and `SvmState`, to its
straight-line load/store form, and the handler promises rewrite with those equalities. The pinned certified ELF artifacts in [`TypedCertifiedOracleAdapter.lean`](../Verify/TypedCertifiedOracleAdapter.lean) and [`TypedCertifiedEwmaOracle.lean`](../Verify/TypedCertifiedEwmaOracle.lean) are:
- `build/oracle_adapter.so`: `27,608 B`, SHA-256 `c66de2527d1d365aa182398d0f465a66438eaf65929414ca9a2d4d54b4ba72d2`
- `build/ewma_oracle.so`: `27,536 B`, SHA-256 `663523d5b0b81f6eff5dc932885dcfec6fe3580dde402be1536d10b9399d1649`

*Deployment note:* These hashes pin the current repository source and certified artifacts on `main`. Historical devnet/mainnet deployments from earlier revisions (such as earlier r16 builds) may have different ELF bytes; always compare on-chain programdata SHA-256 against the exact pinned hashes above before relying on these proofs for a live deployment.

---

## Hygiene & `#print axioms` Verification Summary

Executed automatically at build time in [`Percolator/Oracles/Proofs/EwmaOracleNV.lean`](Proofs/EwmaOracleNV.lean) via:
```lean
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles."
```
Verified output:
- **`[Hygiene & Axiom Audit PASSED] 3169 theorems under Percolator.Oracles.: 0 unconstrained existentials, strictly [propext, Classical.choice, Quot.sound].`**
- Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero `maxHeartbeats`, zero `maxRecDepth`.
- Every `.lean` file under `Percolator/Oracles/` is `≤ 120` cols, zero trailing whitespace, zero `;`/`<;>`.

---

## Named Trust Assumptions

1. **`AgaveTxBounds` & Runtime Non-Aliasing:** `AgaveTxBounds` bounds Agave transaction account count, instruction length, account data sizes, and serialized memory layout. It does **not** assume `NoDup`; instead, every handler explicitly enforces non-aliasing at runtime via `rawLoadU8 acc == ABI.nonDupMarker` (`PErr.aliasedAccounts`), and the proofs extract exact pairwise slot-disjointness directly from those runtime checks.
2. **`ClockSysvar`:** The Solana runtime Clock sysvar faithfully supplies the current slot `c.slot` and `unixTimestamp`.
3. **`Sha256` / Ed25519 Off-Curve PDA & `InitAdapter` `oracleAuth` Scope:** `sol_sha256` and `isOffCurveEd25519` match Solana's `Pubkey::create_program_address` semantics.
   - `EwmaOracle.handleInitEwmaOracle` derives and verifies the exact SHA-256 PDA (`["ewo", cfg.key, pdaBump]`) against `mkt.oracleAuth = ewoPda.key` (formally proved in `EwmaInitAuthAndBudget`).
   - `OracleAdapter.handleInitAdapter` checks only `mkt.oracleAuth ≠ Pubkey.zero` — there is **no PDA derivation check in `handleInitAdapter`**. At crank time, `UpdateOracleCpiBound` formally binds the exact CPI target (`percProg.key`), metas (`[mkt(W,¬S), oracPda(¬W,S)]`), and PDA signer seed bytes (`["orac", adp.key, a0.pdaBump]`), while actual PDA derivation / signer-privilege validation is enforced by the Solana `invoke_signed` runtime privilege model and `Percolator.Core`'s `UpdateOracle` authority check (`Percolator/Core/Impl/AdminOpsDsl.lean`, dispatched via `SimpleOps.lean`, comparing the CPI signer against `mkt.oracleAuth`). A misconfigured `pdaBump` at `InitAdapter` time therefore fails closed at crank CPI time under Agave + Core rather than permitting spoofed updates.
4. **`CoreOracleCpi` (Op 1 `Crank`):** Op 1 invokes a PDA-signed `UpdateOracle` CPI (`IxOp.updateOracle`, 18-byte payload, 2 metas `[mkt(W,¬S), pda(¬W,S)]`) into `percProg` (`Percolator.Core`). Target program, metas, signer PDA seeds, payload bounds (`cpiNewP`, `cpiFundE6`), pre-CPI rejections, and crank post-state/frame are all proved universally over **any** `cpiH : VerifyCpiHandler`; behavior inside `Percolator.Core` itself is verified separately under the Core audit (keeping `Oracles/Audit/` strictly Core-free).
5. **Runtime / Compiler TCB:** Lean-to-sBPF codegen, Agave runtime syscalls, and validator consensus outside the `LeanSVM` model.

---

## External Risks (Outside On-Chain Program Logic)

1. **Pyth Network Publishers & Price Aggregation:** Both `OracleAdapter` and `EwmaOracle` trust the price, confidence interval, exponent, and `publishTime` attested by Pyth publishers for the pinned `feedId`. Malicious or compromised Pyth publishers within the quorum can move `feedP` inside the on-chain step/band clamps.
2. **Wormhole Guardians & Pyth Solana Receiver:** On-chain `PriceUpdateV2` accounts (`DISC_PYTH_V2`, `verLevel = 1` Full) are posted by the Pyth Solana Receiver after verifying Wormhole guardian signatures. Compromised Wormhole quorum keys or a bug in the external `feedOwner` Receiver program can forge arbitrary `PriceUpdateV2` accounts; pinning `feedOwner` and `feedId` restricts trust to the configured Receiver and feed ID but does not eliminate upstream attestation risk.
3. **Push-Oracle & Keeper Liveness / `postedSlot` Selection:** Cranks (`handleCrank`) and terminal settlement (`handleTriggerSettle`) are permissionless push operations driven by off-chain keepers. Keepers or block leaders can delay posting fresh Pyth V2 updates, selectively choose among valid quotes within `[curTs - maxFeedAge, curTs + 30]` and `postedSlot ≤ c.slot` (or within the `#50` post-expiry `publishTime` window `curTs - pubTime ≤ (c.slot - expirySlot) / 3` on `TriggerSettle`), or withhold cranks during volatile windows. On-chain step clamps (`maxMoveBps`), `afterHours` band caps (`ahBandBps`), hybrid `maxStaleness` carry horizons, and `[minSettlePrice, maxSettlePrice]` bounds mitigate — but do not eliminate — keeper timing advantage and censorship risk.
4. **Chainlink / Switchboard Feed Operators:** When `feedType`/`feedKind` is configured for `FEED_CHAINLINK` or `FEED_SWITCHBOARD` instead of `FEED_PYTH_V2`, liveness and data integrity depend on those external oracle networks and their Solana program owners (`feedOwner`).

---

## Honest Known Gaps

1. **External Callee Linking (`Op 1` CPI):** `OracleAdapter` Op 1 and `EwmaOracle` Op 1 quantify universally over arbitrary `cpiH : VerifyCpiHandler` so `Oracles/Audit/` remains 100% Core-free. Both promises prove `post.cpiTrace = [inv]` and bind target `percProg`, metas `[mkt(W,¬S), pda(¬W,S)]`, PDA signer seeds, and payload (`cpiNewP`, plus `cpiFundE6` on Adapter), while end-to-end linked execution with `Percolator.Core.dispatch` is exercised by the LiteSVM Rust integration suite.
2. **Chainlink & Switchboard Internal Decoding:** Key pinning, owner pinning, Hybrid AH `readBasePubId` publication monotonicity (`ChainlinkOff.latestRoundId`, `SwitchboardOff.resSlot`), EWMA/Adapter step & band bounds, and settlement `[minSettlePrice, maxSettlePrice]` clamping hold universally across all feed kinds. Detailed feed-internal decoding, freshness, scaling, and confidence equations are stated explicitly for `FEED_CUSTOM` and `FEED_PYTH_V2` (covering live Pyth V2 `expo = -8` markets), whereas `FEED_CHAINLINK` and `FEED_SWITCHBOARD` parser internals are covered by the LiteSVM Rust integration suite.
3. **Two-Leg Quote-Feed Division & Optional Extended Fields in `InitAdapter`:** `AdapterSingleLegBound` binds `cpiNewP` directly to `feedP` for non-hybrid (`FLAG_HYBRID_AH = 0`), single-leg (`FLAG_HAS_QUOTE = 0`) Custom and Pyth V2 feeds (the room for the price is what is left after the funding that was due, `fundDue`; the funding sent is exactly `fundingSent` of it, `AdapterFundingSent`: the same amount, or less on a side reduced by a bankruptcy) across all 4 `(ewmaAlphaBps, ewmaPrice, ewmaMaxDevBps)` configurations; hybrid carry-forward (`FLAG_HYBRID_AH ≠ 0`, exercised by `AdapterCrankHybridNV`) and two-leg cross-rate division (`FLAG_HAS_QUOTE ≠ 0`) still satisfy the universal step+funding clamp and CPI/frame guarantees. `AdapterInitAuthAndPin` asserts the 9 core pinned `AdpOff` fields (and `60 ≤ ix.size → feedType = FEED_PYTH_V2 → feedId ≠ 0`) plus bit-for-bit frame preservation of every other account; the ABI `#guard` suite exercises the 28-byte init path (`initAdapterIx`), while optional extended init fields (`quoteFeed`, `ewmaMaxDevBps`, 60+ byte init) are exercised by the LiteSVM Rust integration suite.
4. **Adversarial Post-CPI Account Mutation of `mkt`:** Under an arbitrary `cpiH : VerifyCpiHandler`, Op 1 proves the exact `UpdateOracle` CPI target/metas/seeds/payload, all pre-CPI guards, crank post-state on `adp`/`cfg`, and frame preservation for all `k ∉ {adp/cfg, mkt}`; post-CPI account writebacks to `mkt` itself depend on `cpiH` (verified for `Percolator.Core` separately).
