# Funding: known limits (for users)

Applies to the release Core, its oracle_adapter and the FeedRelay. Anyone can crank a market, so the side that owes funding can choose how often it is cranked.
In the cases below that choice changes what it pays. Missing funding is money the other side does not receive; no deposit is at risk.
All numbers are for SOL at $58, a funding cap of 5 bps per 8 hours, over 1,800 slots (about 12 minutes). They are pinned by
`tools/scenario-harness/tests/funding_spacing_limits.rs`.

1. **Premium decay, on oracle_adapter and FeedRelay markets.** Funding follows the premium of recent fills over the mark. Core rounds the stored premium down on every price
   update, so with `decaySlots` above 0 each update takes off at least one unit (a millionth of the price), however short the gap. With `decaySlots` 9,000, a premium of 500 units is
   gone after 500 updates in a row, and is still 442 after 900 slots with an update every 60 slots. Whoever owes funding can crank every slot to lower it. **Use `decaySlots` 0 on
   oracle_adapter markets:** then the premium changes only with fills, and crank timing does not matter. A crank that the relay holds is not an update.
   (Computed from `oraclePremium` in Core; the relay side is not pinned by a test.)
2. **A market with no fills away from the mark pays no funding** beyond the base rate (`fundingCfg` bits 0-15). Fills at the mark, or without a trading fee, leave the premium as it is.
3. **A trade just before a crank, on oracle_adapter and FeedRelay markets.** An update charges the whole gap since the last one at the premium it finds, so a fill in between
   counts for the full gap. One fill moves the premium by at most a quarter of the way to its own price (counted as at most `maxMoveBps` from the mark) and pays the trading fee.
   Anyone can crank to keep the gap short: over 30 slots at most $0.02 of funding on $100,000 is open, over 1,500 slots $1.04. (Read from Core's `fillPremium`; not pinned by a test.)
4. **A long wait at a high cap, on oracle_adapter markets.** One update pays at most half of the largest price step; what is due beyond that is lost. That needs a wait of more than
   36,000 x `maxMoveBps` / (cap in bps per 8 h) slots without any crank: 36,000 slots (4 hours) at 5 and 5, 720 slots at the launcher's extremes (2 and 100). Anyone can crank earlier.
   Below a largest step of 2 price units there is no room for funding at all ($0.004 at 5 bps).
5. **A FeedRelay market whose source moves faster than the per-update price limit.** The price uses the whole limit and nothing is left for funding. With the source
   jumping 6 bp between cranks (limit 100 bps), every-slot cranks pay 0 of 725 units and cranks every 30 slots pay 720. With a steady source they pay 720 and 712.
6. **Very low prices.** Each charge is rounded down to 1/10,000 of a price unit. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144.
7. **Settlement rounding.** Each settlement can cost each side up to one price unit ($0.000001). It is never paid short: the difference stays in the pool.

Fixed on oracle_adapter markets (percolator-lean#412): the adapter used to take the direction of each charge from the last price difference and to charge nothing at an unchanged price.
On a noisy feed the charges cancelled (2 bp of noise: 5% of the cap cranked every slot, 32% every 30 slots), an extra crank before a price change erased the wait, and the last
tick chose the payer. Now it charges the premium rate for every slot since the last update, before it moves the price.
