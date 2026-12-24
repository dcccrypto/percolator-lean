# Funding: known limits (for users)

Applies to the release Core, its oracle_adapter and the FeedRelay. Anyone can crank a market, so the side that owes funding can choose how often it is cranked.
In the cases below that choice changes what it pays. Missing funding is money the other side does not receive; no deposit is at risk.
All numbers are for SOL at $58, a funding cap of 5 bps per 8 hours, over 1,800 slots (about 12 minutes). They are pinned by
`tools/scenario-harness/tests/funding_spacing_limits.rs`.

1. **Noisy feeds on an oracle_adapter market.** The adapter takes the direction of each charge from the last price difference. When the feed jumps around,
   charges in both directions cancel, and frequent cranks cancel more. SOL falls 580 price units a slot; the longs owe the cap (7,250,000 K units):

   | noise per slot | cranked every slot | cranked every 30 slots |
   |---|---|---|
   | none | 99% | 99% |
   | 0.1 bp | 99% | 99% |
   | 0.5 bp | 20% | 93% |
   | 2 bp | 5% | 32% |

2. **A feed that publishes less often than the market is cranked.** The adapter charges only when the feed price differs from the mark. If the feed publishes
   every 30 slots and cranks run every slot, about 1/30 of the funding is charged.
3. **A FeedRelay market whose source moves faster than the per-update price limit.** The price uses the whole limit and nothing is left for funding. With the source
   jumping 6 bp between cranks (limit 100 bps), every-slot cranks pay 0 of 725 units and cranks every 30 slots pay 720. With a steady source they pay 720 and 712.
4. **Very low prices.** Each charge is rounded down to 1/10,000 of a price unit. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144.
5. **Settlement rounding.** Each settlement can cost each side up to one price unit ($0.000001). It is never paid short: the difference stays in the pool.
6. **Premium funding on a FeedRelay market** (`mult` above 0). Core rounds the stored premium down on every price update, so each update takes off at least one unit
   (a millionth of the price), however short the gap. With `decaySlots` 9,000, a premium of 500 units is gone after 500 updates in a row, and is still 442 after
   900 slots with an update every 60 slots. Updates in every slot therefore lower premium funding. A crank that the relay holds is not an update.
   (Computed from `oraclePremium` in Core, not pinned by a test.) The oracle_adapter does not use the premium.
