# Funding does not depend on crank spacing (our fix for upstream issue #406)

**Bug in the old set** (percolator `19499573`, oracle_adapter `2b4c1e5a`). Alice is long and Bob is short 1,724 SOL at $58 ($100,000), SOL is falling, and the
funding cap is 5 bps per 8 h, so Alice owes Bob about $1.25 per 1,800 slots. If someone cranks the oracle every slot, Bob gets $0: each crank's funding is
58,000,000 * 500 / 72,000,000,000 = 0.4 of the smallest price unit ($0.000001) per SOL, and Core and the adapter both round it down to 0. With a crank every 30 slots he gets $1.24.
Cranking is permissionless, so the side that owes can switch funding off. Below $144 (at 5 bps) an every-slot crank pays nothing.

**Fix.** The funding field of Core Op 4 (`u64` at ix+10) is now in K units, 1/10,000 of a price unit, which is the precision the market's
`K` index already has. Funding is rounded once, in K units.
- Core (`Core/SimpleOps.lean`): rate cap `floor(oldPrice * rate * slots / 7,200,000)` K, shared budget `move * 10,000 + funding <= largest move * 10,000`. The cap is the same amount in finer units.
- Adapter (`OracleAdapter.lean`): computes and sends K units under the same two caps.
- FeedRelay (`companions/Companions/FeedRelay.lean:2426`): it has its own remainder carry and still works in price units; it now sends `amount * 10,000`.
  `relay_fundK_le_core_cap` (FeedRelayVerify.lean) proves Core's cap admits it. EwmaOracle always sends 0.

| | old | bytes | new | bytes |
|---|---|---|---|---|
| percolator.so | 19499573dcb5d06a0afaf599acbd2cb8b6f9d45f40eefd24b3db7dc9c99d1568 | 114000 | 8fa48c8a23afeb8f1c03f97b0b822387bc10f19c85d6aa1e74ba862e708836ae | 114152 |
| oracle_adapter.so | 2b4c1e5a6cffe48634e00213b1ff4a4a5c15350a540b7c4b0dc0b957beba4182 | 25152 | 791b36e49e22e7e845ad153aae36fd7bb6344dbaa3a35b14e54274c165730248 | 25272 |
| percolator_feed_relay.so | a9397645897d08c04ce50010b95a1ef478d81f06638950e3503d46239148d462 | 52848 | e7564567da68cecbbedb8e7f3450c697e8c6953966724e82249b1282ac06ab76 | 52976 |

**Upgrade order.** The three programs go out together. On a live deployment: percolator first, then oracle_adapter and feed_relay.
In between, an old sender on the new Core pays 1/10,000 of the funding (no wrong direction, nothing refused). The other order makes the new senders' funded cranks fail with 104, and so does rolling back Core alone. If that lasts longer than the market's
`maxStaleness` (1,500 slots, about 10 minutes, in our test) any trader can start the wind-down. Keep the gap between the three upgrades short: funding skipped by an old sender in between is not caught up later.
Anything else that signs Op 4 with nonzero funding must multiply by 10,000. No account layout changes.
Two off-chain readers must change before the new set goes live: `percolator-indexer` `src/lean/decode.ts:886` compares the relay's `EVT_CRANK.fundE6` (price units) with the Core CPI amount
(now K units), so it would drop the row of every funded relay crank; and `oracleFundingNetE6` in the SDK / CLI (`src/lean/abi.ts:129`, used by the prize monitor) returns null when K is not a multiple of 10,000.

**Tests** (`verify.sh`, filter `boring_406`; both fail on the old ELFs and pass on the new ones):
- `boring_406_funding_does_not_depend_on_crank_spacing`: adapter + Core at $5, $58 (up and down), $100, $1,371; 1,800 slots cranked every slot and every 30 slots.
  The two totals differ by at most 1 K unit per update plus the price-path term, and the every-slot total is above 99% of the cap.
- `boring_406b_clamp_in_k_units`: one K unit over the rate cap, `u64::MAX`, funding at the largest move, and the net of price move and funding.
- `core_nets_price_and_funding_in_k_units` (scenario harness, `core_funding_units.rs`): price up, down and flat with longs or shorts paying, funding smaller and larger than the move, exact K moves on both sides, and one K unit over the cap refused.

    deploy/backports/ours-406/verify.sh /path/to/clone

rebuilds both sets from source, checks the four hashes, checks that the two patches are the whole source change, and runs the tests on both sets. CI runs the same script.

**Proofs** (`proofs.patch`). Restated in K units: the Op 4 exact rule and funding cap, the oracle chain step, and `active_funding_overcharge_bounded`
(its "at most 10% over" part now needs a payment of at least 10,000 K; below that the one-K-unit bound holds). New: `fundingK_crank_spacing`:
at a fixed price and rate, n updates of d slots charge at most n K units less than one update of n*d slots, and never more.
The whole library is built by the `proofs` workflow on branch `ci/proofs-bp406-full`; the run link is in the PR.

**Known limits**
- One K unit is still a floor. At 5 bps per 8 h, one slot of funding rounds to 0 below $0.0144 (it was $144), and 1 bps does below $0.072. At $1 every-slot cranks charge 99.3% of the cap, at $0.028 78%.
- The adapter charges funding only when the feed price differs from the mark. If the feed publishes every 30 slots and cranks run every slot, the mark reaches
  the feed at once and the other 29 cranks charge nothing: $0.04 instead of $1.25 at $58 in our replay. This is not rounding and the old set has it too.
  With a feed that moves the same way every slot the total is within 1% of the cap.
- The adapter takes the funding direction from the last price difference. On a feed that jumps around, charges in both directions cancel, and the more
  often it is cranked the more they cancel. Measured at $58 and 5 bps per 8 h, with a feed that falls 580 price units a slot: with 0.5 bp of noise longs pay 19% of the
  cap cranked every slot and 93% cranked every 30 slots; with 2 bp of noise 5% and 34%. So the side that owes can still lower its funding by cranking often.
  The old set charged 0 at every slot in all these cases.
- The FeedRelay keeps its whole-unit carry. While the source moves faster than the per-update limit (6 bp a slot at $58 in our test) every-slot cranks use the
  whole limit for the price and pay 0 of 725 units; cranks every 30 slots pay 720. Same as before this change.
- A settlement can cost each side up to 1 price atom of rounding, now also for whole-unit sizes. It is never paid short: the difference stays in the pool.
- Funding uses the mark at the start of each update, so spacing still matters by the price move inside the gap.
- A price move that uses the whole per-update limit leaves no room for funding, as before.
- `companions/ci/feedrelay-mutants.tsv`: its source hashes were regenerated for the one changed relay line (same 941 sites, same results). The kill runs were made on the relay before this change and were not repeated. The changed line has its own test: `feedrelay_funding_reaches_core_in_k_units` (scenario harness) fails with the old relay on the new Core.
