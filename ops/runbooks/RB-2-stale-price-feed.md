# RB-2 Stale or dead price feed
**Alerts:** `PRICE_PAUSED_UNSERVED` (markets the keeper does not serve on purpose: raise `LEAN_DISCOVER_MAX` only if the RPC budget allows; see the rpc-gateway stats), `PRICE_NEW_MARKET_UNSERVED` (a market first seen ACTIVE: ~5 min for its first crank; if it is still uncranked after that the normal CRIT fires: check the keeper admitted it, `run/admitted.json` and `last-discover.txt`), `PRICE_AGE_WARN/CRIT`, `PRICE_STALE_PAST_MAX`, `RELAY_SOURCE_*`, `PYTH_*`, `STATE_REDUCE_ONLY`. **Who:** on call; Decider if a market passes `maxStaleness`.

**Protocol guarantees (hold with no operator action)**
- Oracle age > `maxStaleness`: opens (mode 0), liquidations and hand-offs are refused (`oracleStale` 106); **closes (mode 1 reduce) still work**; `Op 14 StartWindDown` is permissionless and moves the market to WIND-DOWN (`105 oracleNotStale` if called too early). PRODUCT.md section 3, spec "Purpose".
- A relay crank fails when its Pyth source is older than `maxSourceAge`; nothing writes a made-up price.
- Core clamps the mark to `maxMoveBps` per update, so a recovered feed catches up gradually.
**Operator actions:** restore the feed; decide whether to wind down.

1. `mon --checks freshness,state`. Identify the failing layer:
   - `PYTH_*` or `RELAY_SOURCE_*` (one line per source, listing the markets it starves): the **feed** is old. Go to 2.
   - `PRICE_*` only, source fresh: the **keeper is not landing cranks**: RB-1. If the keeper is up and cranking and the log shows 977 `sourceRetired`, the source was retired (RB-8): no monitor alert reads a retired source directly, so it looks exactly like this line; it is final (RB-4 "Irreversible actions"), wind down (RB-5).
   - `RELAY_SOURCE_MISSING/INVALID`, `PYTH_OWNER/INVALID`: the source account changed identity: treat as RB-9 and tell the Decider now.
2. Feed side. Mainnet: check the Pyth push-oracle status for that feed id and the pusher that updates the shard-0 PDA (`pythWSnsw...`, `pyth-keeper.ts` in the keeper). Restart the pusher. Devnet reference: only the sponsored BTC feed is refreshed (~80 s), SOL/ETH sponsored feeds go stale for days; that is a known devnet condition, not an incident.
3. Compute the time budget per market: `slotsLeft = maxStaleness - ageSlots` (printed in the `PRICE_*` reason). `slotsLeft * 0.4 s` is the wall time until opens stop.
4. Feed back in time: after one landed crank the age resets; `PRICE_*` clears within a pass. Nothing else to do.
5. Feed not back and a market is `>= 90%`: tell the Decider. Options: wait (protocol enters reduce-only by itself), or halt with RB-4 (freezes the mark and stops a half-working source from landing a bad price; it does NOT end the window early: the age already counts from the last landed crank and opens stay possible until `maxStaleness`) then RB-5.
6. `PRICE_STALE_PAST_MAX` on an ACTIVE market: the market is reduce-only now. Post a facts-only status note (RB-5 step 7). Anyone, including you, may run Op 14; do it only if the Decider orders a wind-down. A market that is not wound down resumes when the oracle lands again (the mark catches up at the clamp rate).
7. After recovery, check `state`: `STATE_REDUCE_ONLY` gone, and `mon --checks conservation` OK.

**Done when:** all `PRICE_*`/`RELAY_SOURCE_*`/`PYTH_*` alerts RESOLVED, or the market is in RB-5.

## Relay markets: where the price age normally sits (22 Dec soak finding)
A FeedRelay market with an unchanged price is refreshed only at the program's hold horizon (`holdSlots(maxStaleness)`: 50% of maxStaleness at 600, 80% at 1500), so its age legitimately reaches that horizon. A move of 5 bps or more is cranked at once. `PRICE_AGE_CRIT` (90%) on many relay markets at the same time therefore means the keeper's tick is slow, not that the feed is down: check `KEEPER_CODE_DEGRADED` / RB-1 "slow tick" first, then the pushers (`RELAY_SOURCE_*`).
