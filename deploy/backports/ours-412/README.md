# oracle_adapter: funding follows the trade premium, not the last price tick (our fix for upstream issue #412)

**Bug in the old set** (oracle_adapter `1ac67453` and every earlier one). Alice is long SOL and Bob is short, and by the market's funding rule Bob owes Alice. The adapter took the direction
of each charge from the difference between the feed and the mark, and charged nothing when they were equal. Cranking is permissionless, so:
- one extra crank just before a price change, at the unchanged price, resets the wait and Alice gets nothing for it;
- whoever picks the moment of the crank picks the last tick, and the last tick chose who pays for the whole wait;
- on a noisy feed the charges cancel: at $58 with 2 bp of noise on a slowly falling price the total was 5% of the cap cranked every slot and 32% every 30 slots.

**Fix** (`OracleAdapter.lean` only: `averagePremium`, `premiumFunding`, `crankStepAndFunding`, `wholeFunding`).
- The rate and the direction come from Core's trade premium (`Market.premiumEwma`), which fills that pay a trading fee move and `decaySlots` fades. Longs pay when fills are above the mark. This is the rule the FeedRelay already uses, at a multiplier of 1:
  premium averaged over the wait, minus the deadband, plus the base rate, at most the cap per 8 h (all from `fundingCfg`).
- Every slot since the last update is charged (up to 720,000, and up to half of the largest step), also when the price did not change.
- Funding is taken before the price step and gets at most half of the largest step. The price moves in the rest.
- Where the largest step is under 2 price units ($0.004 at 5 bps) no funding is charged.
- On a side cut by a bankruptcy (more raw basis than open interest) Core rounds a charge up per raw unit. The adapter first cuts the payer's charge to a whole number of K units per raw unit, then sends the least amount that gives the other side as much as that charge would.
  So nobody pays more than what is due, and nothing is charged while the other side gets nothing. What Core's rounding keeps on the way stays in the pool: under one K unit per raw unit of the receiving side plus one per unit of its open interest, each update. What the cut leaves out is not charged later: limit 9.
  Without this a side cut to 1/10 paid 8 times its cap at $0.0177, cranked every slot, and one cut to 1/100 64 times at $0.0225.
- `fundingBpsPerStep` of the adapter is now only an on/off switch: 0 = no funding.

| | old | bytes | new | bytes |
|---|---|---|---|---|
| oracle_adapter.so | 1ac67453658119133ef393e7c177f49a6b195662b1895fb96c1993a0478f90b8 | 25632 | d07239a61450397417c2e2d40001b350d6a480763f386e5281a139ab1d64c99c | 27728 |

"Old" is the set of `../ours-392-core`. percolator `fd9db8c6` and feed_relay `0aff61bf` do not change here (the release set has the later relay `cbe15c02`, which counts funding in K units inside). No account layout change. The adapter can be upgraded alone, before or after a crank.

**What operators and users will notice**
- A market whose fills are all at the mark, or that has no trading fee, pays no funding beyond the base rate. Before, it paid whenever the price moved.
- **Traders can move the premium with their own fills, for the price of the fee.** Core and the FeedRelay already work this way; on oracle_adapter markets it is new. Whoever receives the trading fees (`rewardRecipient`) does it for free, so only the funding cap and `maxMoveBps` protect the other side: keep the cap low (5 bps per 8 h).
- **Check `fundingCfg` of open markets before the upgrade.** The old adapter read only the cap from it. From the first crank after the upgrade the base rate (bits 0-15), the deadband (16-31), `decaySlots` (48-63) and the premium already stored count too: a market with a base rate starts to pay it.
- `decaySlots` 0 is our choice with a low cap: at a steady price extra cranks between two fills then change nothing beyond rounding (when the price moves, each update charges on the mark before it), but a premium stays until others trade against it or the market is cranked while it is empty. Above 0 it fades, but frequent cranks lower it (Core rounds it down on every update).
- With funding due, a mark that chases a far feed moves by the largest step minus the funding, rounded up to a whole price unit. At low prices a small charge therefore takes a whole unit, never more than half of the step.
- The remaining limits are in `companions/docs/funding-known-limits.md`.

**Tests** (`verify.sh`, filter `boring_412`; all four fail on the old adapter and pass on the new one):
- `boring_412_crank_timing_does_not_change_funding`: the same price path and premium with different crank times gives the same payer and the same amount.
- `boring_412b_funding_before_the_price_step`: funding first, at most half of the step, the price in the rest.
- `boring_412c_funding_edges`: less than a price unit of funding, a premium word that was never written, a wait of 20 funding periods, an empty market with a base rate.
- `boring_412d_a_reduced_side_pays_no_rounding`: 21 cases of price, cut (1/1.9 to 1/1,000, either side or both) and crank spacing. Nobody pays more than the cap, and no charge leaves the other side with nothing.
- Scenario harness: `core_funding_crank_order.rs` (six crank schedules on a zigzag feed, amounts within 0.01% of what is owed; 4 of 5 tests fail on the old adapter) and `funding_spacing_limits.rs` (`adapter_noisy_feed_pays_in_full`). `core_stuck_mark_refusal.rs` (the #405 low-price table) gives the same rows on this adapter. `funding_known_limits.rs`: the limits. The tests write the numbers and tables of `funding-known-limits.md` from what they measure and fail if it says something else; `limit_9_random_updates` checks the bounds of limit 9 on random markets. Also `a_wiped_out_market_keeps_its_price` (open interest 0 with positions left on paper: the crank lands, nobody is charged).
- Changed tests, each because of the new rule:
  - `boring_406` sets a trade premium, without which nothing is charged. The payer it expects now follows the premium, not the direction of the feed.
  - `boring_56`, part 2: the same premium. The expected mark goes from 102,100 to 101,101, because funding is served before the price step and leaves less room.
  - `funding_spacing_limits.rs`: `limit_adapter_noisy_feed`, which pinned the old loss on a noisy feed, is replaced by `adapter_noisy_feed_pays_in_full`.
  - `companions/e2e/launcher-funding-longrun-e2e.ts`: the opening fill now has a price away from the mark, so that there is a premium; the expected amounts come from the premium rule. The deadband of its markets goes from 100 to 10: a first fill lifts the premium by at most a quarter of `maxMoveBps`, which is 50 units on the market with 2 bps, so with a deadband of 100 nothing would be due there.
- The launcher still limits `fundingBpsPerStep` to 5. With this adapter that number is only an on/off switch; the limit on funding is the market's cap.

    deploy/backports/ours-412/verify.sh /path/to/clone

**Proofs** (`proofs.patch`, `AbstractCensorshipBounds.lean`): `funding_then_step_within_clamp` (funding plus price step never exceed Core's limit) and
`split_wait_pays_the_same` (at one price and one rate, an extra crank inside a wait changes the total by at most the rounding; decay, a cut at half a step and a price that moves are outside it, see limits 2 and 5). They are about the arithmetic; the tests tie it to the program.
`wholeNat_payer` (a cut side pays at most its share of the funding on top of any price move), `wholeNat_reaches` (what is sent is worth at least one K unit per raw unit to the receiving side, or is 0) and `wholeFunding_ok` (the program computes that amount). Proofs #1, #4 and #7 in `OracleAdapter.lean` are about the funding rule before this fix and say so.
