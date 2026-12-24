# Funding: known limits (for users)

Applies to the release Core, its oracle_adapter and the FeedRelay. Anyone can trade and anyone can crank, so traders have some influence on funding.
The cases below list how much. Funding only moves money between the two sides of a market, and never more than its cap, apart from rounding: a unit per settlement (limit 8) and, on FeedRelay markets after a bankruptcy, limit 9.
Unless a line says otherwise, numbers are for SOL at $58 and a funding cap of 5 bps per 8 hours.
Tests that fix these numbers on the shipped programs: `funding_spacing_limits.rs` (limits 1 and 6) and `funding_known_limits.rs` (2, 3, 4, 5, 7 and 9), in `tools/scenario-harness/tests/`.
The settlement example of limit 8 and limit 10 have no test of their own.

1. **Traders can set the premium with their own fills, on oracle_adapter and FeedRelay markets.** Funding follows the premium of recent fills over the mark (on a FeedRelay market times its `multBps`; at 0 only the base rate counts). Any fill that pays the trading fee counts,
   also one between two accounts of the same owner. One fill moves the premium by at most a quarter of the way to its own price (counted as at most `maxMoveBps` from the mark).
   So a trader who owes funding can pay a few fees and turn it around, and with `decaySlots` 0 the premium stays there until others trade against it.
   $100,000 a side, 8 hours, trading fee 5 bps:
   - `maxMoveBps` 100, `decaySlots` 0: one own fill of 10% of the open interest costs $5 and takes the premium from +500 to -550. The trader gains $45 after the fee; without the fill they pay $50.
     The other side pays $50 instead of receiving $50.
   - the same with `decaySlots` 9,000 and a crank every 150 slots: the premium fades, the trader gains $0.72 and the other side pays $5.72. The trader has to repeat the fill.
   - `maxMoveBps` 5, `decaySlots` 0: it takes four fills and $50 of fees. The trader is down $31.90 after 8 hours (without the fills: $50) and in profit after about 22 hours, if nobody trades against it.
   - **The fee does not stop whoever receives it.** Core pays all trading fees to the market's `rewardRecipient`, often its creator. That party gets its own $50 back in the last example: it is up $18.10 after 8 hours, and with 20 such fills up $49.50. Only the cap limits it.

   In a market with almost no open interest the same fills cost next to nothing, so the premium a new market starts with means little.
   **Keep the funding cap low (5 bps per 8 hours): it is the only limit that holds against everyone.** A small `maxMoveBps` and a trading fee make it slower and dearer for the others. At a cap of 100 bps per 8 hours the other side can lose $1,000 per $100,000 in 8 hours.
2. **Premium decay, on oracle_adapter and FeedRelay markets.** With `decaySlots` above 0 crank timing changes the funding, in both directions:
   - Core rounds the stored premium down on every price update, so each update takes off at least one unit (a millionth of the price), however short the gap. With `decaySlots` 9,000, a premium of 500 units is
     gone after 500 updates in a row, and is still 442 after 900 slots with an update every 60 slots. A crank that the relay holds is not an update.
   - One long wait fades the premium faster than several short ones. One update every 9,000 slots pays 45% less than one every 900. With a deadband a long wait can pay nothing.

   **`decaySlots` 0 or not?** With 0, extra cranks between two fills change nothing beyond rounding, but a premium set as in limit 1 stays. When the cranks come relative to the fills still counts (limit 4). Above 0 it fades, but the side that owes can crank it away. With a low cap we recommend 0.
3. **A market with no fills away from the mark pays no funding** beyond the base rate (`fundingCfg` bits 0-15). A trade that names no price, or pays no trading fee, leaves the premium as it is.
   A trade that names the mark as its price pulls the premium towards 0.
4. **Whoever holds a position at the crank pays or receives for the whole gap.** An update charges the time since the last one at the premium it finds. So a fill just before a crank counts for the full gap,
   and so does opening or closing a position. Anyone can crank to keep the gap short: over 30 slots a fill can change at most $0.04 on $100,000, over 1,500 slots $2.08 (from paying to receiving). A higher cap raises this in proportion.
5. **A long wait at a high cap, on oracle_adapter markets.** One update pays at most half of the largest price step; what is due beyond that is lost. That needs a wait of more than
   36,000 x `maxMoveBps` / (rate in bps per 8 h) slots without any crank: 36,000 slots (4 hours) at 5 and 5, 720 slots at the launcher's extremes (2 and 100). Anyone can crank earlier.
   Half a step is rounded down to a whole price unit, so near the lowest prices the cut comes sooner: just below $0.008 after 18,000 slots, at $0.008 again after 36,000. If nobody cranks for longer than `maxStaleness`, anyone can start the wind-down instead, and the whole wait is never charged.
   Where the largest step is under 2 price units there is no room for funding at all (below $0.004 at 5 bps, $0.01 at 2 bps). Cranked every slot, the largest step is half as big, so a base rate pays nothing below twice those prices.
6. **A FeedRelay market whose source moves faster than the per-update price limit.** The price uses the whole limit and nothing is left for funding. With the source
   jumping 6 bp between cranks (limit 100 bps), over 1,800 slots every-slot cranks pay 0 of 725 units and cranks every 30 slots pay 720. With a steady source they pay 720 and 712.
7. **Very low prices.** Each charge is rounded down to 1/10,000 of a price unit. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144.
8. **Settlement rounding.** Each settlement rounds against the trader, by up to one unit of the quote token ($0.000001): who pays is rounded up, who receives is rounded down, and the difference stays in the pool.
   Anyone can settle a position after every crank, so on a small one this adds up: 1 SOL settled 1,000 times in 1,000 slots pays $0.001 where the cap is $0.0004, and the other side gets nothing. Nobody gains from it.
9. **A side reduced by a bankruptcy.** Its open interest is then smaller than its positions on paper, and Core rounds each update per paper unit.
   - On oracle_adapter markets no side pays more than what is due because of it, and nothing is charged while the other side gets nothing.
   - What is lost to rounding, per update, in units of 1/10,000 of a price unit. The other side gets less than what is paid by up to one unit per paper unit it holds plus one per unit of its open interest; the difference stays in the pool.
     On oracle_adapter markets the payer is charged less than what is due by up to one unit per paper unit of each reduced side plus one per unit of open interest, and that part is lost.
     When the price moves in the same update Core rounds the two together, and it can be one more per paper unit of the paying side.
   - So it matters for cheap tokens that are cranked often, and for very deep cuts at any price. oracle_adapter, rate at the cap of 5 bps, a crank every slot:
     - one side reduced, dividing evenly, share of the cap that is paid: to 1/10 at $58 99.8%, at $0.89 97%, below $0.144 nothing. At $58 to 1/1,000 (the most Core allows before it winds the market down) 99%, to 1/806 80%.
     - on a cheap token a small cut is enough: at $0.018 a whole side pays 80%, one that lost 0.01% of its open interest pays nothing. With a crank every 30 slots a side reduced to 1/10 pays 81% at $0.0177.
     - one side reduced to 10/19, share of what is paid that arrives: 99% at $1; at $0.0177 88% with a crank every 5 slots and 99% every 30. At $0.05 the longs pay 56% of the cap with a still price and 28% with one that moves 6 bp each slot.
     - both sides reduced, share that arrives: at $58 over 97% down to 1/100, 75% at 1/1,000. Cheaper: 58% at $0.095 (10/19 and 10/33), 38% at $0.05 (10/29 and 10/11), and a third at $0.045 when the paying side is just under 1/3 and the other almost whole.
     Whoever owes can crank every slot to pay less.
   - On FeedRelay markets the relay charges in whole price units and does not make this cut: a side reduced to 1/1,000 can pay up to 10% more than its funding, at 1/100 up to 1%.
   - Price moves are rounded the same way in Core, on every market and with or without funding: a reduced side can lose up to 1/10,000 of a price unit per paper unit each time the price changes. It goes to the pool.
10. **`maxStaleness` 1.** On an oracle_adapter market with this setting a mark frozen just below the price floor is confirmed, not refused, so nobody can wind that market down while it is cranked. The launcher asks for at least 300.

Fixed on oracle_adapter markets (percolator-lean#412): the adapter used to take the direction of each charge from the last price difference and to charge nothing at an unchanged price.
On a noisy feed the charges cancelled (2 bp of noise: 5% of the cap cranked every slot, 32% every 30 slots), an extra crank before a price change erased the wait, and the last
tick chose the payer. Now it charges the premium rate for every slot since the last update, before it moves the price.
