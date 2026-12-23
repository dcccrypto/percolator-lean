# RB-5 Wind-down of one market, or all markets
**Alerts:** `STATE_WINDDOWN` (WARN), `PRICE_STALE_PAST_MAX` + `STATE_REDUCE_ONLY` (the way into it). **Who:** the **Decider** orders the wind-down; anybody can execute it (every wind-down op is permissionless, the fee payer is the only signature). On call prepares and verifies.

## What wind-down is (protocol facts, each seen in the drill)
- **Entry:** Op 14 `StartWindDown` works only when the oracle age is greater than `maxStaleness` (105 `oracleNotStale` before that). Nobody can wind a live market down early. One account (the market, writable), no signer.
- **Before Op 14** (age > `maxStaleness`, market still ACTIVE) the market is **reduce-only**: opens fail 106 `oracleStale`, closes (mode 1, both sides reducing) land at the frozen mark. Deposits and withdrawals of flat portfolios work.
- **In WINDDOWN** opens are refused. Op 13 `ClearDeadLeg` (permissionless, no signer) closes **any** open leg alone, at the frozen mark, without the counterparty. A loss the leg cannot pay is charged to the market buffer, the rest is written off; the side loses its share of OI. Gains still pending are paid by Op 17 after the market is resolved.
- **Op 16** `ResolveMarket` (permissionless) works once OI, raw basis and active legs are all 0. **Op 17** `ClaimResolved` pays a flat leg's pending gain at `resolvedNum/resolvedDen` (125 `legNotFound` when the portfolio has no slot on the market, which is the normal answer after Op 13 cleared it). **Op 7** withdraw (owner signs) returns capital. **Op 19** `CloseAccount` frees empty portfolios and a drained resolved market.
- Funds are never touched by the halt or by Op 14. Conservation (`C+I+R+F+B = V <= SPL`) must stay OK through every step; if `CONS_*` fires at any point, stop and go to RB-3.
- **Drill result (local validator, 2 traders, 10 units open, 2.5 closed while reduce-only):** conservation OK in all 10 phases; both users withdrew exactly their capital (deposit minus trade fees); evidence `ops/drills/evidence/local/`.

## Who does what: the keeper does NOT finish wind-downs
The keeper's liquidation loop (`keeper-lean/src/lean/liquidation.ts`, the status check at the top of the per-market loop; line 353 at keeper 9f0929e) skips every market whose status is not ACTIVE ("the keeper does not complete wind-downs"). So after Op 14 **nothing automatic clears legs, resolves or claims**. A human (or a script you run) must do steps 4 to 6. Users can always do their own part (close in reduce-only, withdraw) without anyone.
The reference implementation of steps 3 to 6 is `ops/drills/drill.ts` (phase 8 and 9): `startWindDown`, `clearDeadLeg`, `resolveMarket`, `claimResolved` from `@percolator/lean`, one transaction each. There is no CLI for them yet (recommended follow-up: `ops/tools/winddown.mjs`).

## One market
1. Decider records the decision and the scope (which market, why, time) in the incident channel. If the cause is an oracle outage that may heal, prefer RB-2 and wait: a landed price brings the market back; wind-down is one way.
2. Make sure the relay cannot resume by accident when the cause is the relay itself: halt it (RB-4) and record it under `monitor.expectedHalted` in the manifest (`--ack-halted` silences one run only), or the feed stays down and `RELAY_HALTED` pages as unexplained.
3. Wait for `PRICE_STALE_PAST_MAX` (the monitor says when: age > `maxStaleness`, strictly: at age == `maxStaleness` an open still lands and Op 14 fails 105; `PRICE_AGE_CRIT` from 90% is the warning). Then Op 14 from any funded key:
   `startWindDown(percolator, { market })`. Verify: `mon --checks state` shows `STATE_WINDDOWN` (WARN), `PRICE_STALE_PAST_MAX` disappears (it only judges ACTIVE markets). 105 means it is too early: re-check the oracle age (the mark may have been refreshed).
4. List the portfolios with an open leg on the market: scan Portfolio accounts of the Dex (976 B, `dex` at offset 24) for an active non-flat leg whose `market` is this market (`parsePortfolio(...).legs`). Users who close or withdraw themselves drop out of the list.
5. For every such portfolio: `clearDeadLeg(percolator, { dex, market, portfolio, otherMarkets })`. A portfolio with legs on other markets needs those markets as trailing read-only accounts, and each other open leg must be refreshed in the same transaction (`refreshLeg`) when the settlement leaves a shortfall (122 without them). Verify: market OI long = short = 0.
6. `resolveMarket(percolator, { dex, market })` (118 or similar while OI/legs remain), then `claimResolved` for any portfolio that still holds a leg slot with a pending gain. Verify: market status Resolved; `mon` conservation OK.
7. **Status note to users (facts only, no cause speculation):** "Market X is in wind-down since <UTC>. Opening is disabled. Positions are closed at the last price <P> by anyone; you can also close with a counterparty. Collateral above your margin requirement can be withdrawn; gains still pending are paid after the market is resolved. Next update at <UTC>." Update when resolved: "Market X is resolved. Remaining collateral can be withdrawn."
8. Done when: market Resolved, no portfolio with a leg on it, `STATE_WINDDOWN` replaced by resolved in `STATE_SUMMARY`, conservation OK, the relay un-halted (`--unhalt`, RB-4 step 6: dry run without a key, then `--send --keypair`) or acknowledged. Optional cleanup: Op 19 on empty portfolios (owner signs) and on the drained market.

## All markets (protocol-wide)
Use only on the Decider's explicit order (key compromise RB-8, certified-bytes mismatch RB-9, unrecoverable conservation failure RB-3 option b).
1. Halt every relay: RB-4 with `--all` (the tool needs one guardian for the whole set and refuses a mixed set; halt the rest in separate runs). Markets **without** a relay (direct Pyth feed) cannot be halted: they keep trading until their feed fails. The halt tool lists them: the dry-run `plan` event has `notCovered` (ACTIVE markets of the manifest's Dexes with no FeedRelay cfg of this relay program); tell the Decider.
2. Record the expected halts in `monitor.expectedHalted` in the manifest (`--ack-halted` is per process: it silences one run, not the service).
3. As each market passes `maxStaleness` (markets differ; the smallest first), run steps 3 to 6 for it. Process them in `maxStaleness` order, not Dex order. One script loop over `mon --format json` results with code `PRICE_STALE_PAST_MAX` gives the list.
4. Rate: one Op 13 per leg (one transaction each). Run the loop through a keyed RPC, not the public one (RB-6).
5. One status note for the whole protocol and a per-market line in the status page. Same rules: facts, times in UTC, next update time.

## Do not
- Do not un-halt a relay in the middle of a wind-down expecting positions to come back: treat WINDDOWN as one-way (ASSUMED: the drill did not try to return a WINDDOWN market to ACTIVE; no instruction for it is in the vendored instruction set).
- Do not skip the conservation check between steps. The drill ran the monitor after every phase; it is cheap (`--checks conservation`).
- Do not treat `claimResolved` 125 as an error: it is the expected answer for a portfolio that Op 13 already cleared.

**Rehearsed:** `ops/drills/drill-halt-winddown.sh --net local` (full path) and `--net devnet` (halt part and, where the sponsored-feed windows allowed, the full path); evidence `ops/drills/evidence/`. Not rehearsed: multi-market wind-down with cross-market portfolios (`otherMarkets` path of Op 13), Op 19, a market whose settlement leaves a shortfall charged to the buffer.
