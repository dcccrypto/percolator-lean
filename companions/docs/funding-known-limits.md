# Funding: known limits (for users)

Applies to the release Core, its oracle_adapter and the FeedRelay. Anyone can trade and anyone can crank, so traders have some influence on funding.
The cases below list how much. Funding only moves money between the two sides of a market, and never more than its cap, apart from rounding: a unit per settlement (limit 8).
Unless a line says otherwise, numbers are for SOL at $58 and a funding cap of 5 bps per 8 hours.
Tests on the shipped programs: `funding_spacing_limits.rs` (limit 1), `funding_known_limits.rs` (1 to 5 and 7 to 9) and `relay_funding_units.rs` (6, 7 and 9 on FeedRelay markets), in `tools/scenario-harness/tests/`.
They build most sentences with numbers, and the tables of limits 7 and 9, from what they measure, and fail if this text says something else. Limit 10 has no such test.

1. **Traders can set the premium with their own fills, on oracle_adapter and FeedRelay markets.** Funding follows the premium of recent fills over the mark (on a FeedRelay market times its `multBps`; at 0 only the base rate counts). Any fill that has a price and pays the trading fee counts,
   also one between two accounts of the same owner. One fill moves the premium by at most a quarter of the way to its own price (counted as at most `maxMoveBps` from the mark).
   One trade that takes over a position and then opens a new one (trade mode 4) counts as two fills: at most 7/16 of the way.
   So a trader who owes funding can pay a few fees and turn it around, and with `decaySlots` 0 the premium stays there until others trade against it.
   $100,000 a side, 8 hours, trading fee 5 bps:
   - `maxMoveBps` 100, `decaySlots` 0: one own fill of 10% of the open interest costs $5 and takes the premium from +500 to -550. The trader gains $45 after the fee; without the fill they pay $50.
     The other side pays $50 instead of receiving $50.
   - the same with `decaySlots` 9,000 and a crank every 150 slots: the premium fades, the trader gains $0.72 and the other side pays $5.72. The trader has to repeat the fill.
   - `maxMoveBps` 5, `decaySlots` 0: three own fills of 25% ($37.50 of fees) turn it, four ($50) take it to -181. After four the trader is down $31.90 after 8 hours (without the fills: $50) and in profit after about 22 hours, if nobody trades against it.
   - **The fee does not stop whoever receives it.** Core pays all trading fees to the market's `rewardRecipient`, often its creator. That party gets its own $50 back in the last example: it is up $18.10 after 8 hours, and with 20 such fills up $49.40. Only the cap and `maxMoveBps` limit it.

   In a market with almost no open interest the same fills cost next to nothing, so the premium a new market starts with means little.
   **Keep the funding cap low (5 bps per 8 hours).** The rate is never above the cap, and the part of it that comes from fills is never above `maxMoveBps` per 8 hours (on a FeedRelay market times `multBps`). These two limits hold against everyone; the trading fee does not.
   With both at 100 the other side can lose up to $1,000 per $100,000 in 8 hours.
2. **Premium decay, on oracle_adapter and FeedRelay markets.** With `decaySlots` above 0 crank timing changes the funding, in both directions:
   - Core rounds the stored premium down on every price update, so each update takes off at least one unit (a millionth of the price), however short the gap. With `decaySlots` 9,000, a premium of 500 units is
     gone after 500 updates in a row, and is still 442 after 900 slots with an update every 60 slots. A crank that the relay holds is not an update.
   - One long wait fades the premium faster than several short ones. With `decaySlots` 9,000 and a premium of 500, over 8 hours one update every 9,000 slots pays 45% less than one every 900. With a deadband a long wait can pay nothing. With a base rate against the premium the timing can even change which side pays.

   **`decaySlots` 0 or not?** With 0 and a steady price, extra cranks between two fills change nothing beyond rounding, but a premium set as in limit 1 stays. When the price moves, each update charges on the mark before it, so a market that is cranked often follows the price more closely;
   when the cranks come relative to the fills still counts (limit 4), and so do limits 5, 6, 7 and 9. Above 0 it fades, but the side that owes can crank it away. With a low cap we recommend 0.
3. **A market with no fills away from the mark pays no funding** beyond the base rate (`fundingCfg` bits 0-15). A trade between two accounts that names no price, or any trade that pays no trading fee, leaves the premium as it is. A fill through a matcher always has a price, also when the trader sets no limit.
   A trade that names the mark as its price pulls the premium towards 0.
4. **Whoever holds a position at the crank pays or receives for the whole gap.** An update charges the time since the last one at the premium it finds (faded as in limit 2). So a fill just before a crank counts for the full gap,
   and so does opening or closing a position. On oracle_adapter markets anyone can crank to keep the gap short, as long as the feed is fresh. A FeedRelay can hold a crank, so there the gap can stay longer. Over 30 slots a fill can change at most $0.04 on $100,000, over 1,500 slots $2.08 (from paying to receiving). A higher cap raises this in proportion.
5. **A long wait at a high cap, on oracle_adapter markets.** One update pays at most half of the largest price step; what is due beyond that is lost. That needs a wait of more than
   36,000 x `maxMoveBps` / (rate in bps per 8 h) slots without any crank: 36,000 slots (4 hours) at 5 and 5, 720 slots at a step of 2 and a base rate of 100. Fills alone cannot bring the rate above `maxMoveBps`, so without a base rate it is never less than 36,000. Anyone can crank earlier.
   Half a step is rounded down to a whole price unit, so near the lowest prices the cut comes sooner: just below $0.008 after 18,000 slots, at $0.008 again after 36,000. An update also counts at most 720,000 slots (80 hours).
   If nobody cranks for longer than `maxStaleness`, anyone can start the wind-down instead, and the whole wait is never charged.
   Where the largest step is under 2 price units there is no room for funding at all (below $0.004 at 5 bps, $0.01 at 2 bps). Cranked every slot, the largest step is half as big (except at `maxMoveBps` 1), so nothing is paid below twice those prices.
6. **A fast source on a FeedRelay market.** An update at which the source is further from the mark than the largest step plus 5 bp (plus half a step, if that is less) pays no funding: the price takes the whole step. (With smoothing on, the smoothed source counts.)
   What it could not pay is carried, but a later update pays at most its own cap, so in a market that keeps moving like that the carry fills up and the rest is lost. The table in limit 7 shows what this costs.
   The largest step is `maxMoveBps`, and half of it when every slot is cranked (except at `maxMoveBps` 1). Where it is under 2 price units nothing is reserved for funding either: it is paid only by updates that leave part of the step unused.
7. **Low prices.** Core rounds each charge down to 1/10,000 of a price unit, so with many cranks a low price pays less.
   - oracle_adapter: the fraction is lost at every update. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144.
   - FeedRelay carries what it cannot pay and pays it when a later update has room. One update charges at most the cap for its own gap, in whole 1/10,000 of a price unit. The carry holds the funding at the cap of `maxStaleness` minus 300 slots (at least half of `maxStaleness`, at most seven eighths): 150 slots at 300, 1,200 at 1,500;
     once it is full, whatever builds up faster than it can be charged is lost. That happens with the rate at the cap, and with a lower rate where the cap for one gap rounds down a lot.
     Usually the relay waits between updates until the loss is small. It does not wait when the source moves more than 5 bp between cranks, when the largest step is under 2 price units, or when the price move and the funding together use the whole step (a small `maxMoveBps` or a very low price).

     FeedRelay markets with a cap of 5 bps; `maxStaleness` 300, `minFundDt` 10, no smoothing, 9,000 slots; the source goes up and down by the given amount at every crank (below `maxMoveBps` 5: at every second one), or one way where it says so. Written by a test, shares rounded down.

     | price | `maxMoveBps` | source moves, bp | rate, of the cap | slots between cranks | paid, of what is due | still owed | lost |
     |---|---|---|---|---|---|---|---|
     | $58 | 100 | 0 | 100% | 1 | 99.9% | 0.0% | 0.0% |
     | $58 | 100 | 0 | 100% | 30 | 99.9% | 0.0% | 0.0% |
     | $58 | 100 | 45.0 | 100% | 1 | 99.9% | 0.0% | 0.0% |
     | $58 | 100 | 55.0 | 100% | 1 | 50.1% | 1.6% | 48.2% |
     | $58 | 100 | 98.0 | 100% | 30 | 99.9% | 0.0% | 0.0% |
     | $58 | 100 | 105.0 | 100% | 30 | 50.2% | 1.6% | 48.0% |
     | $58 | 100 | 6.0 | 100% | 1 | 99.9% | 0.0% | 0.0% |
     | $1 | 100 | 6.0 | 100% | 1 | 99.3% | 0.6% | 0.0% |
     | $0.10 | 100 | 6.0 | 100% | 1 | 86.3% | 1.6% | 11.9% |
     | $0.028 | 100 | 5.7 | 100% | 1 | 51.4% | 1.6% | 46.9% |
     | $0.01 | 100 | 6.0 | 100% | 1 | 0.0% | 1.6% | 98.3% |
     | $1 | 100 | 6.0 | 90% | 1 | 99.9% | 0.0% | 0.0% |
     | $0.10 | 100 | 6.0 | 90% | 1 | 95.9% | 1.8% | 2.1% |
     | $0.028 | 100 | 5.7 | 60% | 1 | 85.6% | 2.7% | 11.5% |
     | $0.028 | 100 | 5.7 | 50% | 1 | 99.9% | 0.0% | 0.0% |
     | $0.01 | 100 | 6.0 | 50% | 1 | 0.0% | 3.3% | 96.6% |
     | $58 | 100 | 150.0 | 100% | 1 | 50.1% | 1.6% | 48.2% |
     | $58 | 100 | 150.0 | 100% | 30 | 50.2% | 1.6% | 48.0% |
     | $58 | 5 | 6.0 | 100% | 1 | 65.8% | 1.6% | 32.4% |
     | $58 | 5 | 6.0 | 100% | 30 | 99.9% | 0.0% | 0.0% |
     | $58 | 5 | 10.0 | 100% | 30 | 50.0% | 1.6% | 48.3% |
     | $58 | 5 | 30.0 | 100% | 30 | 50.0% | 1.6% | 48.3% |
     | $58 | 5 | 5.0 one way | 100% | 30 | 99.9% | 0.0% | 0.0% |
     | $58 | 5 | 6.0 one way | 100% | 30 | 0.6% | 1.7% | 97.5% |
     | $58 | 100 | 6.0 | 1% | 1 | 99.9% | 0.0% | 0.0% |
     | $0.10 | 2 | 2.0 | 100% | 1 | 93.5% | 1.6% | 4.7% |
     | $0.028 | 2 | 1.8 | 100% | 1 | 77.1% | 1.6% | 21.1% |
     | $0.0143 | 2 | 1.4 | 100% | 1 | 50.3% | 1.6% | 47.9% |
     | $0.0099 | 2 | 0 | 100% | 2 | 87.2% | 1.6% | 11.0% |

8. **Settlement rounding.** Each settlement rounds against the trader, by up to one unit of the quote token ($0.000001): who pays is rounded up, who receives is rounded down, and the difference stays in the pool.
   Anyone can settle a position after every crank, so on a small one this adds up: 1 SOL settled 1,000 times in 1,000 slots pays $0.001 where the cap is $0.0004, and the other side gets nothing.
9. **A side reduced by a bankruptcy.** Its open interest is then smaller than its positions on paper, and Core rounds each update per paper unit.
   - No side pays more than what is due because of it, and nothing is charged while the other side gets nothing.
   - What is lost to rounding, per update, in units of 1/10,000 of a price unit. On oracle_adapter markets the other side gets less than what is paid by up to one unit per paper unit it holds plus one per unit of its open interest; the difference stays in the pool.
     There the payer is also charged less than what is due (after limit 5) by up to one unit per paper unit of each reduced side plus two per unit of open interest, and that part is lost.
     When the price moves in the same update Core rounds the two together, and it can be one more per paper unit of the paying side.
   - So it matters for cheap tokens that are cranked often, and for very deep cuts at any price. On a cheap token a small cut is enough. The table is for oracle_adapter markets with the rate at the cap of 5 bps, and is written by a test.
     "1/10" is a side whose open interest is a tenth of its positions on paper. Shares are rounded down. "6 bp" is a price that goes up and down by 6 bp. In that row more arrives than is paid: the rounding of the price move, which the pool keeps, already covers part of the funding.

     | price | side that pays | side that receives | slots between cranks | price moves each crank | paid, of the cap | arrives, of what is paid |
     |---|---|---|---|---|---|---|
     | $58 | 1/10 | whole | 1 | no | 99.8% | 100.0% |
     | $58 | 1/1,000 | whole | 1 | no | 99.3% | 100.0% |
     | $58 | 1/806 | whole | 1 | no | 80.0% | 100.0% |
     | $58 | 1/100 | 1/100 | 1 | no | 99.3% | 100.0% |
     | $58 | 1/99 | 1/100 | 1 | no | 98.3% | 98.4% |
     | $58 | 1/999 | 1/1,000 | 1 | no | 99.2% | 75.0% |
     | $58 | 10/19 | whole | 1 | no | 99.9% | 99.9% |
     | $1 | 10/19 | whole | 1 | no | 98.4% | 99.4% |
     | $1 | whole | 10/19 | 1 | no | 99.3% | 99.1% |
     | $0.89 | 1/10 | whole | 1 | no | 97.0% | 100.0% |
     | $0.143999 | 1/10 | whole | 1 | no | 0.0% | - |
     | $0.095 | 10/19 | 10/33 | 1 | no | 86.4% | 57.8% |
     | $0.05 | 10/19 | whole | 1 | no | 54.7% | 52.6% |
     | $0.05 | 10/19 | whole | 1 | 6 bp | 27.3% | 105.2% |
     | $0.05 | 10/29 | 10/11 | 1 | no | 83.5% | 37.9% |
     | $0.018 | whole | whole | 1 | no | 80.0% | 100.0% |
     | $0.018 | 10,000/10,001 | whole | 1 | no | 0.0% | - |
     | $0.0177 | 1/10 | whole | 30 | no | 81.3% | 100.0% |
     | $0.0177 | 10/19 | whole | 5 | no | 92.7% | 87.7% |
     | $0.0177 | whole | 10/19 | 5 | no | 97.6% | 95.0% |
     | $0.0177 | 10/19 | whole | 30 | no | 92.7% | 99.4% |
     | $0.0177 | whole | 10/19 | 30 | no | 94.9% | 97.7% |

     Whoever owes can often pay less by cranking every slot.
   - FeedRelay: the part it does not charge is carried and paid later, with the limits of 7. It books what Core really takes, also when the price moves in the same update.
     A side that holds R paper units per unit of open interest can only be charged in steps of R/10,000 of a price unit. If one step is more than the cap allows for one gap, that update charges nothing, and once the carry is full the rest is lost.
     While Core's rounding would add or take away 1/16 or more, the relay waits for a bigger payment, as long as the price stands still and at most as many slots as the carry holds (limit 7).
     While the source moves it often cannot wait, and never when it moves more than 5 bp. What arrives then depends on the size of the moves and on the rate: the lower the rate, the smaller each payment and the bigger the part that rounding takes.

     FeedRelay markets, cap 5 bps, `maxMoveBps` 100, `maxStaleness` 300, `minFundDt` 10, tried in every slot for 3,600 slots. Written by a test, shares rounded down. More than 100% can arrive where the rounding of the price move already covers part of the funding.

     | price | side that pays | side that receives | source moves, bp | rate, of the cap | charged, of what is due | still owed | lost | arrives, of what is charged |
     |---|---|---|---|---|---|---|---|---|
     | $0.01 | whole | 1/1.5 | 0 | 2% | 100.0% | 0.0% | 0.0% | 78.0% |
     | $0.03 | 1/1.9 | whole | 0 | 20% | 99.9% | 0.0% | 0.0% | 94.7% |
     | $1 | 1/990 | 1/999 | 0 | 50% | 99.7% | 0.2% | 0.0% | 81.6% |
     | $1 | 1/1.9 | whole | 3 | 50% | 99.9% | 0.0% | 0.0% | 99.5% |
     | $1 | whole | 1/10 | 3 | 50% | 99.9% | 0.0% | 0.0% | 100.0% |
     | $1 | 1/10.3 | 1/9.7 | 3 | 50% | 99.9% | 0.0% | 0.0% | 101.1% |
     | $1 | 1/101 | 1/103 | 0 | 50% | 99.9% | 0.0% | 0.0% | 94.6% |
     | $1 | 1/101 | 1/103 | 3 | 50% | 96.8% | 3.1% | 0.0% | 101.9% |
     | $58 | 1/1.9 | 1/3.3 | 3 | 50% | 99.9% | 0.0% | 0.0% | 99.9% |
     | $58 | whole | 1/999 | 3 | 50% | 99.9% | 0.0% | 0.0% | 100.0% |
     | $58 | 1/101 | 1/103 | 0 | 50% | 99.9% | 0.0% | 0.0% | 99.9% |
     | $58 | 1/101 | 1/103 | 3 | 50% | 99.9% | 0.0% | 0.0% | 99.4% |
     | $58 | 1/990 | 1/999 | 0 | 50% | 99.9% | 0.0% | 0.0% | 95.9% |
     | $58 | 1/990 | 1/999 | 3 | 50% | 99.9% | 0.0% | 0.0% | 100.9% |
     | $58 | 1/990 | 1/999 | 3 | 100% | 88.9% | 4.1% | 6.9% | 100.9% |
     | $58 | 1/101 | 1/103 | 8 | 100% | 97.7% | 2.2% | 0.0% | 99.3% |
     | $0.1 | 1/10.3 | 1/9.7 | 8 | 100% | 0.0% | 4.1% | 95.8% | - |
     | $0.1 | 1/10.3 | 1/9.7 | 8 | 50% | 0.0% | 8.3% | 91.6% | - |
     | $1 | 1/10.3 | 1/9.7 | 8 | 100% | 81.5% | 4.1% | 14.2% | 102.7% |
     | $1 | 1/101 | 1/103 | 8 | 100% | 0.0% | 4.1% | 95.8% | - |
     | $0.05 | 1/1.89 | whole | 6 | 60% | 45.3% | 6.9% | 47.7% | 105.8% |
     | $0.1 | 1/1.89 | whole | 9.8 | 20% | 99.9% | 0.0% | 0.0% | 52.9% |
     | $1 | 1/10.3 | 1/9.7 | 8.9 | 20% | 99.9% | 0.0% | 0.0% | 94.1% |
     | $58 | 1/10.3 | 1/9.7 | 9.8 | 20% | 99.9% | 0.0% | 0.0% | 99.5% |
     | $58 | 1/50 | 1/52.5 | 8 | 1% | 99.9% | 0.0% | 0.0% | 52.5% |
     | $58 | 1/50 | 1/52.5 | 0 | 1% | 100.0% | 0.0% | 0.0% | 94.5% |
     | $58 | 1/62.5 | 1/74.3 | 8 | 100% | 99.2% | 0.7% | 0.0% | 98.4% |
     | $58 | 1/10 | whole | 6 | 100% | 99.9% | 0.0% | 0.0% | 100.0% |
     | $1 | 1/10 | whole | 6 | 100% | 86.3% | 4.1% | 9.4% | 100.0% |
     | $0.03 | 1/10 | whole | 6 | 100% | 0.0% | 4.1% | 95.8% | - |
     | $1 | 1/10 | whole | 0 | 100% | 99.3% | 0.6% | 0.0% | 100.0% |
     | $0.03 | 1/10 | whole | 0 | 100% | 80.0% | 4.1% | 15.7% | 100.0% |

   - Price moves are rounded the same way in Core, on every market and with or without funding: a reduced side can lose up to 1/10,000 of a price unit per paper unit each time the price changes. It goes to the pool.
10. **`maxStaleness` 1.** On an oracle_adapter market with this setting a mark that is too low to move is confirmed, not refused. While it is cranked in every slot nobody can wind that market down; after one slot without a crank anyone can. The launcher does not allow this setting.

Fixed on oracle_adapter markets (percolator-lean#412): the adapter used to take the direction of each charge from the last price difference and to charge nothing at an unchanged price.
On a noisy feed the charges cancelled (2 bp of noise on a slowly falling price: 5% of the cap cranked every slot, 32% every 30 slots), an extra crank before a price change erased the wait, and the last
tick chose the payer. Now it charges the premium rate for every slot since the last update, before it moves the price.

Fixed on FeedRelay markets: the relay used to count funding in whole price units ($0.000001). What was below one unit was lost at every crank while the source moved more than 5 bp or the price was low,
so whoever owed funding could crank often and pay nothing. Now it counts in the same 1/10,000 units as Core and carries the fraction: nothing is lost while the carry is not full (limits 6, 7 and 9 for the rest).
An upgrade in place cuts a carry left by the old relay to the new limit at the first cranks. That costs less than one price unit, once per market. A market that is wound down pays no more funding: what the relay still carries is not paid.
