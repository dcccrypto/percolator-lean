# Back-to-back oracle updates get exactly half a step (our fix for upstream issue #405)

**1. Half step.** Bob is short SOL and the price is falling. The market allows 5 bps per update, and half of that when two updates land in
back-to-back slots. Core computed the half as `maxMoveBps >>> 1`: 5 became 2, not 2.5. So a mark cranked every slot moves 20% slower than one cranked
every second slot, 33% slower at 3 bps, and Bob waits longer for his gain. Anyone can crank, so anyone can choose the slower speed.
Now the step is `floor(price * maxMoveBps / 20,000)` in back-to-back slots, which is `floor(full step / 2)`. Nothing changes at even values of `maxMoveBps`, or at 1 bps, which is not halved.

**2. Stuck mark.** When the largest step rounds down to 0 price units (a very low price), the oracle adapter still sent Core the unchanged mark. That renewed the
"last update" slot, so the market looked fresh while its price could not move, and the exit for a stale market never opened. Now:
- oracle_adapter: the crank fails with 104 when the feed differs from the mark and the step is 0. If only the back-to-back half step is 0, the crank works one slot later.
- FeedRelay: if only the back-to-back half step is 0, the crank succeeds and holds (nothing is written except its source smoothing). If the full step is 0 too, it fails with 104.
- Empty markets have no limit and take the feed price at once, as before.

Code: `Core/SimpleOps.lean` (op 4), `OracleAdapter.lean` (`computeCrankStep`), `companions/Companions/FeedRelay.lean:2549-2550`.
Not changed: `EwmaOracle` (not in our release set) keeps the old half step, which is never larger than Core's, and the stuck mark.

| | old | bytes | new | bytes |
|---|---|---|---|---|
| percolator.so | 8fa48c8a23afeb8f1c03f97b0b822387bc10f19c85d6aa1e74ba862e708836ae | 114152 | bad1b7b1a9904ba5e59d1a1d59c1cfe268e8d61d5afd3aa5209648d66179dffc | 114136 |
| oracle_adapter.so | 791b36e49e22e7e845ad153aae36fd7bb6344dbaa3a35b14e54274c165730248 | 25272 | aafd256a1419ae02597bf884c3bbd37f8e1f70ac0a121e25a7169457549051a8 | 25368 |
| percolator_feed_relay.so | e7564567da68cecbbedb8e7f3450c697e8c6953966724e82249b1282ac06ab76 | 52976 | 833cf95063454b00921e4c69677c3dc5a2b32fae3d73a9a1cd779e46eff45aaf | 53088 |

"Old" is the set of `../ours-406`. **Upgrade order** is the same: percolator first, then oracle_adapter and feed_relay. An old sender on the new Core only moves less than allowed.
A new sender on the old Core is refused with 104 only at odd `maxMoveBps`, one slot after an update, with the feed further away than the step; the crank one slot later lands.

**Before the upgrade, check every live market with open positions:** `mark * maxMoveBps` in price units.
- 20,000 or more: moves in every slot. At 5 bps that is $0.004.
- 10,000 to 19,999: moves every second slot.
- Below 10,000 ($0.002 at 5 bps): the mark cannot move at all. It was frozen before and looked fresh. After the upgrade every crank with the feed elsewhere is refused, and after
  `maxStaleness` **anyone can start the wind-down**. Closing and withdrawing work before, during and after. Our tests: `maxStaleness` 300, feed one unit away, wind-down started by a stranger.

**Bundles.** `[crank, liquidate]` or `[crank, close]` in one transaction now fails as a whole if the crank is refused (adapter: one slot after an update with a half step of 0; both: a full step of 0).
The liquidation or close alone works. Clients that put a crank first need a retry without it (`buildAtomicBundle` in the SDK).

**Clients that predict the step** still use the old half step and are too low at odd `maxMoveBps`: SDK / CLI / keeper `oracle-clamp.ts`, `pyth.ts`, `abi.ts`, `liquidator.ts`; app `lib/engine/addons/views/funding.ts`.

The launcher (`Launcher.lean` `resolvedU`/`headroomU`, `client/launcher.ts`) also computes the old half step for its minimum-price check. At odd values it asks for a slightly higher price than needed, so it stays as it is.

**Tests** (`verify.sh`, filter `boring_405`; all three fail on the old ELFs and pass on the new ones):
- `boring_405_half_step_is_half_of_the_full_step`: 1, 2, 3, 4, 5 and 7 bps: the adapter moves by exactly the allowed step, and the same move takes the same time cranked every slot and every second slot.
- `boring_405b_crank_without_room_is_refused`: the feed moved but the step is 0: 104, the last-update slot does not change, and the wind-down opens. An empty market still takes the feed price.
- `boring_405c_core_limit_is_exact`: Core's own limit at 1, 2, 3, 5, 7 and 99 bps: the largest step passes, one price unit more fails with 104.
- FeedRelay end to end: `FR-HD6` (half step 0: held, smoothing kept), `FR-HD7` (full step 0: 104, market unchanged), `FR-HD8` (empty market lands).

    deploy/backports/ours-405/verify.sh /path/to/clone

**Proofs** (`proofs.patch`). The step rule is restated in the Op 4 theorems. The safe-window model (`AbstractCensorshipBounds.lean`) now counts in half basis points; the safe
windows stay 71, 89, 149 and 224 slots at 25, 20, 12 and 8 bps.

**Relay lag.** On the 15 `FALL` simulation rows the relay's lag used to be compared with Core alone's, which could not follow the source at odd `maxMoveBps`. Now Core alone follows closely, so those
rows check that the relay stays within one full step. Its own lag is the same or lower on all 15. Twelve former counter-example rows are now ordinary rows. Funding paid by the relay: higher on 19 simulation rows (up to 96 points of the owed amount), more than half a point lower on 8 (at most 2.4), unchanged on the rest.

**Known limit.** The relay's far tracking hold (`farTrackU`) now applies only when the full step is an odd number of price units, where two half steps are one unit short of a full step.
