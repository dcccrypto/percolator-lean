# PushFeed: what it promises and why we believe it

## Version 2 (read this first)
Version 2 is for the stack on the rewritten Core. A feed has 576 bytes. The first 512 are laid out as in v1, except the version byte (2), the cap that waits (bytes 496 to 503)
  and the first four: "PFR2" instead of "FEED", so that Toly's OracleAdapter cannot read it. Its readers are FeedRelay (source type 4) and RiskController (`FeedCheck`).
- **Two prices.** `price` is what the pushers agree on, as in v1, with no limit. `limPrice` is what a market gets as its first price and follows while it is empty (with positions the mark goes towards `price`, at the same speed: `docs/feed-relay-spec.md`): after each agreement it moves towards
  `price` in proportion to the slots since the last move, 10 % for 150 slots, and never by more than 10 % at once, however long the gap was.
  Steps add up: 10.5 % in 150 slots with a post in each. A pause sets `price` to 0 and leaves `limPrice` alone. The first agreement of a feed
  on at least 10,000 units sets it. It follows a `price` below 10 units only down to 10: from less than that, 10 % would round to nothing and it could never move again.
- **`capUsd`.** The open interest up to which the pool of a market on this feed opens, in 1e-6 USD, at most $100M. The admin sets it with InitFeed; a raise is
  a SetPolicy (it waits 216,000 slots, 14 to 24 h); op 12 `LowerCap` (admin or guardian) lowers it at once and cancels a SetPolicy that waits, so that an older raise
  cannot be applied after a cut (`e2e/litesvm/pushgov.ts`, rows `L3`).
- **Evidence.** PROVEN: `limit_between`, `limit_step`, `limit_step_tenth`, `limit_progress`, `run_floor`, `limit_never_stuck` (`Companions/PushFeedLimit.lean`), `limitFeed_ok`, `limitFeed_frame` (`PushFeedVerify.lean`), and the claims below, whose proofs were
  built again on this version, except claim 14: a feed of version 2 is not Toly's record (`layout_custom_words`). TESTED: `e2e/rw/usermarket.ts` on the certified program (one and two bad pushers, a pump, a rug, an outage, the cap), with
  mutants `um_limit`, `um_limit_per_post`, `um_agree`, `um_cap_raise`, `um_cap_delay`, `pf_oldest`, `pf_newest`, `pf_least`.
  NOT PROVED, tested only: LowerCap, InitFeed, InitRoot, Cancel, SetPausers, and that a post on a paused feed writes no price. The Rust rows named below (`tools/scenario-harness`) ran on v1 only.
- Certified ELF: `ci/rw-elfs.sha256`. The hashes, sizes and test reports named below are those of v1.

## Version 1.1

PushFeed is our devnet oracle program. A fixed set of pusher keys post signed prices. The program writes Toly's Custom FEED record
(`"FEED"`, price, conf, publishSlot: bytes 0..31 of each 512 B feed account) from the lower median of the fresh posts. Toly's
OracleAdapter (type 0) and, after the identity change, our FeedRelay (mode 1) and Launcher (relay class) read that record.

Program: `Companions/PushFeed.lean` v1.1. Certified ELF 0dff700f…, 48,536 B (`ci/pushfeed-elf-hashes.txt`).
Model: `Companions/PushFeedModel.lean`. Proofs: `Companions/PushFeedVerify.lean`; report: `proofs/pushfeed/REPORT.md`.
Tests: `tools/scenario-harness/tests/pushfeed_*.rs`; report: `tests-pushfeed-REPORT.md`. Limits: `docs/pushfeed-known-limits.md`.

Evidence words: **PROVEN** = Lean theorem, standard axioms only. **TESTED** = LiteSVM rows on the certified ELF.
The certified ELF is tied to the Lean program by lean-svm `--certify` (strict lowering refinement).

## The bridge from program to model

| what | theorem | file |
|---|---|---|
| a post counts in the program iff it counts in the model | `countsU_eq` | PushFeedVerify |
| the band test matches | `withinU_eq` | PushFeedVerify |
| an accepted post entry passes every per-entry check (price range, conf cap, not future, not old, no replay, policy tag) | `skipCode_zero` | PushFeedVerify |
| the loops compute the model's counts, lower median, minimum, band set and fresh posts | `cntLeLoop_ok`, `medLoop_ok`, `lowerMedianU_ok`, `minLoop_ok`, `collectLoop_ok`, `bandLoop_ok` | PushFeedVerify |
| a post writes exactly `agree` of the stored posts and its own price (the `aggregate`, if this post is in the band and the slot is later than the last one), or nothing when that is none | `aggregateFeed_refines` | PushFeedVerify |
| a post outside the agreeing set, or one that makes no later agreement, leaves every word of the feed but its own post as it was | `outsider_renews_nothing`, `postOne_frame` | PushFeedVerify |

So the model theorems of claims 1-6 hold for the record `aggregateFeed` writes, under the hypotheses of `aggregateFeed_refines`
(scratch below the stack pointer and the account data, no address wrap, `bandBps` and `confCapBps` at most 1e4). The paused-feed gate is in
`postOne`, outside that theorem (claim 13).

## Claims

1. **Quorum.** The record is written only when at least `k` fresh counted posts exist and at least `k` of them agree within
   `bandBps` of the median. With fewer than `k` fresh posts nothing is written, and publishSlot ages so readers see the price as stale.
   PROVEN: `agg_needs_quorum`, `no_quorum_no_aggregate` (model) + `aggregateFeed_refines`. TESTED: Q1-Q3, Q12, S2 (stale quorum).
2. **Honest-majority bound.** Suppose dishonest fresh posts are a strict minority of the fresh posts. Then the written price lies
   between two honest fresh prices. PROVEN: `agg_in_honest_range`.
   This does not hold in general. Example: k=3, N=5, two attackers, honest 100.0 and 100.2, attackers 99.7 ×2: the record is 99.7.
3. **Fewer than k dishonest.** If fewer than `k` fresh posts are dishonest, some honest fresh price is within `bandBps` (≤ 1 %) of
   the written price. PROVEN: `agg_near_honest`. TESTED: S1, a dishonest minority over 300 rounds checked against PF2/PF3/PF13.
4. **Range.** The written price is one of the posted prices, so `0 < price ≤ 1e12`, and Toly's Custom check always passes on it.
   PROVEN: `agg_price_posted`.
5. **Confidence.** The written conf satisfies `conf·1e8 ≤ confCap·(1e4 + band)·price`. With relay `maxConfBps ≥ 101`, the relay's
   wide-conf check never fires on a written record. PROVEN: `agg_conf_bound`, `agg_conf_passes_relay`.
6. **publishSlot.** It is the slot of the `k`-th newest of the posts that agree: `k` keys agreed on the price in posts at least that new. A record is
   written only when that slot is later than the one before and the post that comes is one of those that agree; so price, slot, `lastAggSlot` (the same slot),
   `aggTime` and the limited price are never renewed by a key that disagrees or by one key alone (`agree_outsider`, `agree_needs_k_new`, `agree_slot`; rows `O`). (Until
   25 Dec 2026 it was the oldest of them, and one silent pusher of three made a fresh price look old.) A strict majority as quorum also puts the price
   between two posts that are not older than it. Between two aggregations with no pause in between it never goes backwards, and it never passes the current slot.
   PROVEN: `agg_slot_quorum`, `agg_slot_live` (whatever the other keys do), `agg_price_new`, `agg_slot_mono` (one aggregation step). TESTED: `e2e/litesvm/pushgov.ts`, rows `N`. A pause writes 0 (claim 13), and the first record after an unpause can carry a lower slot
   than the last record before the pause.
7. **Only live keys count.** A post counts only if its key is live, active, and of the current generation. Removing a key stops
   its posts counting at once. PROVEN: `removed_key_ignored`, `countsU_eq`. TESTED: Q4, S3.
8. **Who may post.** A successful Post means:
   - the pusher signed;
   - its key equals set key `keyIdx`;
   - that key is live and active.
   PROVEN: `post_requires_key`, `post_requires_key_active`.
9. **What a Post writes.** A Post writes only, for each listed feed:
   - the pusher's own post slot;
   - the FEED record words, and only through the aggregation;
   - `lastAggSlot`, `aggCount` and `aggTime` (the clock when the keys last agreed anew, at most `maxAgeSecs` after each post that counts, `agree_time`; it stands at 536, so a halt of the chain can be seen);
   - the limited price and its slot.
   PROVEN: `post_frame`, `postOne_frame`, `aggregateFeed_frame`.
10. **Timelocked loosening.** AddKey, SetParams, SetPolicy and CloseFeed are proposed with `effectiveSlot = now + addDelaySlots`
    (216,000 slots ≈ 24 h on devnet). They apply only for `now ≥ effectiveSlot` and before `effectiveSlot + 7·delay`.
    PROVEN per handler: `propose_sets_effective` (Propose writes the effective slot), `apply_needs_delay` (Apply requires the window).
    TESTED: Q5, Q6, Q14, Q15, P1, P2.
11. **Immediate tightening.** These act at once:
    - RemoveKey (admin or guardian);
    - Tighten (admin; no parameter looser, in the canon, `nLive ≥ 3` and `k + 1 ≤ nLive`; it also cancels a pending AddKey or SetParams);
    - RevertTighten (guardian). This one loosens: it puts back the parameters from before the admin's last Tighten at once (known
      limits 9 and 10);
    - pause.
    Unpause (admin or guardian) and SetPausers (guardian) also act at once, and they loosen (known limit 9).
    TESTED: Q4, Q11, Q16, Q17.
12. **Key invariants.** Every handler that writes keys or `k` keeps the live keys pairwise distinct and `2k > nLive`.
    - InitSet, SetParams and Tighten also keep `k ≤ nLive − 1`, so one pusher down does not stop the feed.
    - AddKey keeps `k ≤ nLive`.
    - RemoveKey may leave `k > nLive`: the feed goes stale rather than wrong.
    PROVEN: `initSet_keys`, `initSet_distinct`, `apply_set_keys`, `tighten_keys`, `revertTighten_keys`, `removeKey_keys`.
13. **Pause.** A pause sets `paused`, `price = 0` and `publishSlot = 0` on every listed feed. A pauser that is not admin or guardian
    may only pause, and only once: its armed byte goes 1 → 0. PROVEN: `pause_pauser_disarms`, `pause_zeroes_record`.
    Its two readers take no price of 0 and none that is too old: the relay (`checkPushFresh_ok`, `paused_feed_refused` in
    `FeedRelayVerify.lean`), so the mark stands still, and the pool's price check (`pushSource_ok` with `feedNumbers_ok` in `UserMarketVerify.lean`),
    so nobody opens with the pool. TESTED: `pushgov.ts` rows `P`. (`paused_record_refused` is about Toly's parser and feeds of version 1; it never reads one of version 2.) The two pausers must be different keys (v1.1; TESTED R0i, Q16i2).
14. **Layout.** Bytes 0..31 of a feed are exactly Toly's Custom FEED record. PROVEN: `layout_custom_compatible`,
    `layout_sizes_valid`, `layout_pending_blocks` (PushFeed.lean).

## Not claimed (see the known-limits doc)

- Anything when `k` or more keys are compromised. Then the price is the attacker's, bounded downstream only by each market's own clamp
  (`maxMoveBps`, set at market creation; known limit 3) and, on the relay route, the relay EWMA.
- Liveness when the pushers or the RPC are down. The feed goes stale.
- Every batch size on the wire. The program allows 28 entries; whether 28 fit depends on the transaction shape (known limit 12), and the
  pusher splits batches by transaction size.
- Cross-handler invariants, e.g. "nLive = live count" over any sequence of calls (UNRESOLVED in the proof report). The S3 differential
  run checks the feed state and the key entries (live, generation) against the model after random Post / RemoveKey / pause steps
  (300 seeds × 40 = 12,000 steps, 0 mismatches; 989 of them are posts by removed keys, which must fail with 1306); it does not exercise nLive or the other handlers.
