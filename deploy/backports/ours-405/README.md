# Back-to-back oracle updates get exactly half a step (our fix for upstream issue #405)

**1. Half step.** Bob is short SOL and the price is falling. The market allows 5 bps per update, and half of that when two updates land in
back-to-back slots. Core computed the half as `maxMoveBps >>> 1`: 5 became 2, not 2.5. So a mark cranked every slot moves 20% slower than one cranked
every second slot, 33% slower at 3 bps, and Bob waits longer for his gain. Anyone can crank, so anyone can choose the slower speed.
Now the step is `floor(price * maxMoveBps / 20,000)` in back-to-back slots, which is `floor(full step / 2)`. That is exact to one price unit, so at very low prices the unit still shows (see the price list below). Nothing changes at even values of `maxMoveBps`, or at 1 bps, which is not halved.

**2. Stuck mark.** When the largest step rounds down to 0 price units (a very low price), the oracle adapter still sent Core the unchanged mark. That renewed the
"last update" slot, so the market looked fresh while its price could not move, and the exit for a stale market never opened. Now:
- oracle_adapter: if only the back-to-back half step is 0, the crank fails with 104 and works one slot later. If the full step is 0 too, it fails with 104 at exactly one price:
  the first one below the smallest full step (`(mark + 1) * maxMoveBps >= 10,000`; $0.001999 at 5 bps).
- FeedRelay: the same, but where only the half step is 0 the crank succeeds and holds (nothing is written except its source smoothing).
- Empty markets have no limit and take the feed price at once, as before.

**Why one price.** With positions open the mark falls one unit at a time near the floor, so it always stops at that first price (`stuck_price_is_first_below`, kernel-checked). Its holders
came from a working price: they get the wind-down. At a lower mark the positions were opened on a price that could not move, for example after an empty market followed the feed down.
There the crank confirms the mark, as before the fix. Refusing it would let an outsider end an empty market with one tiny position against himself (test `boring_empty_market_survives_dust_405`).
For the same reason the adapter refuses nothing when `maxStaleness` is 1: the next slot's crank could come too late.

Code: `Core/SimpleOps.lean` (op 4), `OracleAdapter.lean` (`computeCrankStep`), `companions/Companions/FeedRelay.lean:2549-2550`.
Not changed: `EwmaOracle` (not in our release set) keeps the old half step, which is never larger than Core's, and the stuck mark.

| | old | bytes | new | bytes |
|---|---|---|---|---|
| percolator.so | 8fa48c8a23afeb8f1c03f97b0b822387bc10f19c85d6aa1e74ba862e708836ae | 114152 | bad1b7b1a9904ba5e59d1a1d59c1cfe268e8d61d5afd3aa5209648d66179dffc | 114136 |
| oracle_adapter.so | 791b36e49e22e7e845ad153aae36fd7bb6344dbaa3a35b14e54274c165730248 | 25272 | daac91eae75ce92fdea51629606a34dac809e15f6640ba1c58ce352b49d8bbba | 25448 |
| percolator_feed_relay.so | e7564567da68cecbbedb8e7f3450c697e8c6953966724e82249b1282ac06ab76 | 52976 | 0aff61bffc5cc2e034bc1d3bbbbe9f6a96d1c5cb78ebf8ae927f70988c83cd37 | 53128 |

"Old" is the set of `../ours-406`. **Upgrade order** is the same: percolator first, then oracle_adapter and feed_relay. An old sender on the new Core only moves less than allowed.
A new sender on the old Core is refused with 104 only at odd `maxMoveBps`, one slot after an update, when the feed is further away than the old step, or inside it and funding uses the extra room; the crank one slot later lands. The order above avoids it.

**Before the upgrade, check every live market with open positions:** `mark * maxMoveBps` in price units.
- 20,000 or more: moves in every slot. At 5 bps that is $0.004. Steps are whole price units, so cranking every slot is still slower where the full step is a small odd number: 67% of full speed at 3 units ($0.006), 80% at 5 ($0.01), 91% at 11 ($0.022).
- 10,000 to 19,999: moves every second slot.
- Below 10,000 ($0.002 at 5 bps): the mark cannot move while positions are open, before and after this fix.
  - At the first such price ($0.001999 at 5 bps) every crank with the feed elsewhere is now refused, and after `maxStaleness` **anyone can start the wind-down**. Closing and withdrawing work before,
    during and after. This is the exit for holders whose market fell through the floor. It works the same whoever holds the last position, so it also ends such a market when only a tiny position is left.
  - At any lower price nothing changes: the mark is confirmed and stays frozen until the market is empty again. Do not list a market below 20,000; the launcher refuses one.

**Bundles.** `[crank, liquidate]` or `[crank, close]` in one transaction now fails as a whole if the crank is refused (adapter: one slot after an update with a half step of 0; both: at the first frozen price).
The liquidation or close alone works. Clients that put a crank first need a retry without it (`buildAtomicBundle` in the SDK).

**Clients that predict the step** still use the old half step and are too low at odd `maxMoveBps`: SDK / CLI / keeper `oracle-clamp.ts`, `pyth.ts`, `abi.ts`, `liquidator.ts`; app `lib/engine/addons/views/funding.ts`.

The launcher (`Launcher.lean` `resolvedU`/`headroomU`, `client/launcher.ts`) also computes the old half step for its minimum-price check. At odd values it asks for a slightly higher price than needed, so it stays as it is.

**Tests** (`verify.sh`, filter `boring_405`; all four fail on the old ELFs and pass on the new ones):
- `boring_405_half_step_is_half_of_the_full_step`: 1, 2, 3, 4, 5 and 7 bps: the adapter moves by exactly the allowed step, and the same move takes the same time cranked every slot and every second slot.
- `boring_405b_crank_without_room_is_refused`: the price halves with positions open, the mark stops at 1,999 units: 104, the last-update slot does not change, and the wind-down opens. An empty market still takes the feed price.
- `boring_405c_core_limit_is_exact`: Core's own limit at 1, 2, 3, 5, 7 and 99 bps: the largest step passes, one price unit more fails with 104.
- `boring_405d_refused_at_one_price_only`: 1, 3, 5, 7 and 100 bps, up and down: 104 at the first frozen price, lower ones are confirmed.
- `boring_empty_market_survives_dust_405` (not in the filter: it also passes on the old ELFs): an outsider's tiny position on an empty market cannot start the wind-down, 4 markets, one with `maxStaleness` 1.
- FeedRelay end to end: `FR-HD6` (half step 0: held, smoothing kept), `FR-HD7` (mark 1,999: 104, market unchanged), `FR-HD8` (empty market lands), `FR-HD9` (mark 1,500: confirmed).

    deploy/backports/ours-405/verify.sh /path/to/clone

**Proofs** (`proofs.patch`). The step rule is restated in the Op 4 theorems. The safe-window model (`AbstractCensorshipBounds.lean`) now counts in half basis points; the safe
windows stay 71, 89, 149 and 224 slots at 25, 20, 12 and 8 bps.

**Changed relay rows** (515 simulation rows, 517 before).
- Lag against the source: lower on 105 rows, the same on 376, higher on 34 (at most 1.9%).
- Funding paid: higher on 19 rows (up to 96 points of the owed amount), more than half a point lower on 8 (at most 2.4), and within half a point on the rest (6 rows 0.2 to 0.4 points lower).
- The 15 `FALL` rows compared the relay's lag with Core alone's, which could not follow the source at odd `maxMoveBps`. Now it can, so they check that the relay stays within one full step at the row's start price (on the 8,000-slot falls that is 2.9 to 5.2 steps at the final, lower price; before 7.8 to 32.7). The relay's own lag is the same or lower on all 15.
- 12 rows showed that the relay can lag more than Core alone plus 5 bp. That is no longer true on them: 10 run as ordinary rows. The other 2 (relay without its far hold, which does not ship) had no other assertion and are removed.
- End to end: `FR-HC2` moves its source by 2.499 bps instead of 1.9995 (just inside the new half step). `FR-HD3`, `FR-HD4` and `FR-HD5` wait for a mark whose full step is odd or even, because the far hold now depends on that.
  The long run's `no-far-hold` row allows a hold at one slot when the half step is 0, and prints the count.

**Known limit.** The relay's far tracking hold (`farTrackU`) now applies only when the full step is an odd number of price units, where two half steps are one unit short of a full step.
