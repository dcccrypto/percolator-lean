# `#113` (`PoolOracle`) and `#114` (`PoolTaken`): What Each Needs From the Other

Scope: `#114` (`ae10c102`, `Companions/PoolTaken.lean`, ops 27–29) stays separate — **no code changes to `#114` here**. This page states the exact contract both programs would need before they can run together on mainnet. All facts below are **READ** from `FeedRelay.lean`, `PoolOrders.lean`, `PoolTaken.lean`, `PoolOracle.lean`, and **PROVEN** in LiteSVM / Monte Carlo replays.

## 1. Role Split (Why `#113` Cannot Directly Price `#114`'s `T+1` Fill)

`#113` (`PoolOracle`) and `#114` (`PoolTaken`) solve **different** problems on **different** timescales:

- **`#113` (`PoolOracle`)** replaces off-chain price-pushing keys for **mark price, funding, liquidations, and OI cap** using a permissionless multi-slot median (`minSampleGap = 6..10` slots, `7` samples ≈ `14 s` lag) plus `limPrice` (10% / 150 slots).
- **`#114` (`PoolTaken`)** closes the trader free-look option by recording the order at slot `T` (`Take`, op 27) and settling at the **end-of-slot state of slot `T + 1`** (`TAKE_PRICE = 1`, `FillTaken`, op 28), within `TAKE_LIFE = 60` slots.
- **Why `#113` cannot directly supply `FillTaken`'s `T+1` price (`PROVEN`):**
  1. On-chain programs cannot read end-of-slot state; with `minSampleGap = 10`, `PoolOracle` does not even accept a sample at `T + 1` on **90.0%** of slots (re-opening the exact free look `#114` was built to close).
  2. Waiting for a fully post-`Take` 7-sample median takes `7 × 10 = 70` slots `> TAKE_LIFE = 60`.

Therefore, two valid architectures exist:
- **Split mode (recommended first step):** `#113` feeds keyless `markPrice` + `capUsd` via `FeedRelay`/`PoolOrders`; `#114`'s `T+1` fill remains priced by 2-of-3 order servers (or a future slot-committed proof) reading the same underlying DEX pool(s).
- **Fully keyless mode (later):** `#114` replaces `T+1` server pricing with a post-`Take` on-chain `#113` window (`publishSlot >= takeSlot + minSpan`, `freshCnt >= minSamples` all strictly after `takeSlot`), which requires changing `#114`'s timing constants below.

## 2. What `#114` (and `FeedRelay` / `PoolOrders`) Would Need From `#113`

1. **Stable read ABI (`PoolFeed` header & offsets, `READ`):**
   - `FeedRelay.readPush` and `PoolOrders.feedLimit` currently hardcode `PushFeed` (`576 B`, `MAGIC_PFR2`, `MAGIC_PFDA`, `set@40`, `paused@37`).
   - `#113` already preserves PushFeed-compatible offsets `rawPrice@8`, `conf@16`, `publishSlot@24`, `limPrice@512`, `limSlot@520`, `capUsd@528`, `aggTime@536` inside `1024 B` (`MAGIC_PLOR` / `MAGIC_PLDA`, `version = 2`).
   - `#113` must freeze these offsets and add a dedicated `paused`/status byte (not colliding with `maxSpreadBps@36..37`) if a guardian brake is ever kept beside keyless pools.
2. **Outlier-immune `conf` and liveness under 1 bad pool (`PROVEN` fixed in v2):**
   - In v1, a 1-slot `+5%` spike pinned `conf = 250 bp > USER_CONF_BPS (200)` for 70 slots (`28 s > TAKE_LIFE = 60`), giving any trader a cheap free-option cancellation (`EndTaken` after 60 slots) whenever a `Take` moved against them.
   - v2's **trimmed `conf`** (dropping min & max when `n >= 5`) and **soft-dead error mapping** (no hard revert on 1 corrupt/closed pool) remove both 1-slot cancellation levers.
3. **Freshness & depth-walk liveness guarantee:**
   - `#114` `Take` checks `now + TAKE_LIFE <= lastOracleSlot + maxStaleness` (`PErr.oracleStale`). Keepers must crank `#113` well within `USER_SOURCE_AGE = 150` slots and refresh `UpdateDepth` within `DEPTH_WALK_TTL = 9000` slots so `capUsd` does not silently drop to `$0` and block openings.
4. **Canonical pool-identity binding (for Split mode):**
   - `#114`'s order servers must price `T+1` from the **exact same pinned pool pubkeys** stored in `#113` (`PoolFeed.pools[0..2]`), using the same dead-pool / Token-2022 filter, so `FillTaken` and `markPrice` do not systematically diverge.

## 3. What `#113` Would Need From `#114` (and `FeedRelay` / `PoolOrders`)

1. **New `SRC_POOL` source branch in `FeedRelay` and `PoolOrders` (`READ`):**
   - Recognize `PoolFeed` (`1024 B`, `MAGIC_PLOR`, `MAGIC_PLDA`, `version == 2`, owner = pinned `PoolOracle` program ID) in `readPush`/`pushState`/`feedLimit`, with no `PushFeed.set` key check (keyless source).
2. **Widened `nearMark` band (or `rawPrice`-anchored check) for `FillTaken` (`PROVEN`):**
   - `#114`'s `nearMark` currently rejects openings if `|spot(T+1) - Take.mark| > 1%` (`mark / 100`).
   - Because `#113`'s `limPrice` lags spot by ~`14 s`, `1%` `nearMark` rejects **22.3%** of honest fills in Active (`2%/min`) markets and **76.7%** in Wild (`5%/min + jumps`) markets (`PROVEN`).
   - Together, `#114` needs either: (a) `nearMark` widened to `3%–5%` for `SRC_POOL` markets (with `TAKE_ROOM` and Core's `10%` fill bound checked accordingly: `TAKE_ROOM` + `nearMark` + `TAKE_FEE` must stay inside Core's `10%` limit so Core never refuses a fill after the price is known), or (b) `minSampleGap = 6`, `minSamples = 5` (cutting lag to ~`6 s`, with `capUsd` automatically scaled by `kNeed = 3` in v2).
3. **Wider `maxConfBps` or trimmed-conf calibration in `FeedRelay` (`PROVEN`):**
   - `FeedRelay.USER_CONF_BPS = 200` was tuned for off-chain 3 s robots. In 18,000-slot Monte Carlo replays, v2 trimmed `conf` cuts Wild (`5%/min + 8% jumps`) `> 200 bp` rejections from **53.2% -> 23.7%** (Active `0.1% -> 0.0%`, Calm `0.0%`), and raising `POOL_CONF_BPS` to `350 bp` lowers Wild rejections to **11.1%**.
4. **If moving `#114` to fully keyless mode (no `T+1` servers):**
   - `TAKE_LIFE` must exceed the post-`Take` oracle window (e.g., `minGap = 6, minSamples = 5 -> 30+` slots, or `minGap = 10, minSamples = 7 -> 70+` slots, requiring `TAKE_LIFE >= 120` slots), and `TAKE_ROOM` (`600 bp`) must be enlarged to cover the longer mark drift during wait.
   - `PoolOracle` would need a small post-`Take` query/snapshot or `FillTaken` would need to verify that `minSampleSlot > takeSlot` (which `#113` would expose as one `u64` field `windowMinSlot` in its 48 reserved trailing bytes `976..1024`).
5. **No free cancellation on `capUsd` drop during wait:**
   - `#114` already checks `openLimit` (`capUsd`) ONLY at `Take` (op 27), never again at `FillTaken` (op 28). That property MUST be preserved when wiring `SRC_POOL` so an attacker cannot cancel a losing `Take` by transiently draining a pool to drop `capUsd`.
