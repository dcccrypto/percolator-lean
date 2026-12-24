# Funding: known limits (for users)

Applies to the release Core, its oracle_adapter and the FeedRelay. Anyone can trade and anyone can crank, so traders have some influence on funding.
The cases below list how much. Funding only moves money between the two sides of a market, and never more than its cap, apart from rounding: a unit per settlement (limit 8).
Unless a line says otherwise, numbers are for SOL at $58 and a funding cap of 5 bps per 8 hours.
Tests that fix these numbers on the shipped programs: `funding_spacing_limits.rs` (limits 1 and 6) and `funding_known_limits.rs` (2, 3, 4, 5, 7 and 9), in `tools/scenario-harness/tests/`;
the FeedRelay part of 7 and 9 is in `relay_funding_units.rs`. The settlement example of limit 8 and limit 10 have no test of their own.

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
   Over 7,500 slots with a fill every 750, the same fills paid 1,196,250 K units with cranks just after each fill and 1,606,536 with cranks just before (K unit: 1/10,000 of a price unit).
5. **A long wait at a high cap, on oracle_adapter markets.** One update pays at most half of the largest price step; what is due beyond that is lost. That needs a wait of more than
   36,000 x `maxMoveBps` / (rate in bps per 8 h) slots without any crank: 36,000 slots (4 hours) at 5 and 5, 720 slots at the launcher's extremes (2 and 100). Anyone can crank earlier.
   Half a step is rounded down to a whole price unit, so near the lowest prices the cut comes sooner: at $0.008 after 18,000 slots. If nobody cranks for longer than `maxStaleness`, anyone can start the wind-down instead, and the whole wait is never charged.
   Where the largest step is under 2 price units there is no room for funding at all (below $0.004 at 5 bps, $0.01 at 2 bps). Cranked every slot, the largest step is half as big (except at `maxMoveBps` 1), so nothing at all is paid below twice those prices.
6. **A FeedRelay market whose source moves further than the largest step at each update.** The price uses the whole step and that update pays no funding. What it could not pay is carried,
   but a later update pays at most its own cap, so in a market that keeps moving like that it is lost. At `maxMoveBps` 100, source jumping back and forth, 1,800 slots, 725 units due:
   jumps of 45 bp with a crank every slot pay 726, 55 bp pay 364 (the largest step is 50 bp there); 98 bp with a crank every 30 slots pay 729, 105 bp pay 366. Smaller jumps cost nothing.
   The largest step is half as big when every slot is cranked. At `maxMoveBps` 2 that is 1 bp, so even small moves cost funding: 1.4 bp at $0.0143 pay 50% of the cap, 1.8 bp at $0.028 77%, 2 bp at $0.10 94%.
   Below the prices of limit 5 (twice those prices when every slot is cranked) nothing is reserved for funding either: it is paid only by updates that leave part of the step unused.
7. **Low prices.** Core rounds each charge down to 1/10,000 of a price unit, so with many cranks a low price pays less.
   - oracle_adapter: the fraction is lost at every update. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144.
   - FeedRelay carries what it cannot pay and pays it when a later update has room. One update can charge at most the cap for its own gap, in whole 1/10,000 of a price unit. So once the carry is full (150 slots of funding at `maxStaleness` 300),
     whatever builds up faster than that is lost: up to 1/10,000 of a price unit per update with the rate at the cap, and also with a lower rate where the cap for one gap rounds down a lot.
     Normally the relay waits long enough between updates for this to be nothing. It does not wait when the source moves more than 5 bp between cranks, or when the largest step is under 2 price units.
     Rate at a cap of 5 bps, a crank every slot, 6 bp jumps: $0.01 pays 0, $0.028 51%, $0.10 86%, $1 99.3%, $58 all but 0.02%. At $0.0099 with `maxMoveBps` 2 and a quiet source, tried every 2 slots, it pays 87%, or 73% with `minFundDt` 1.
     Rate below the cap, same jumps: at half the cap $0.01 pays 0 and $0.028 everything; at 60% of the cap $0.028 pays 86%; at 90% $0.10 pays 96% and $1 everything.
8. **Settlement rounding.** Each settlement rounds against the trader, by up to one unit of the quote token ($0.000001): who pays is rounded up, who receives is rounded down, and the difference stays in the pool.
   Anyone can settle a position after every crank, so on a small one this adds up: 1 SOL settled 1,000 times in 1,000 slots pays $0.001 where the cap is $0.0004, and the other side gets nothing. Nobody gains from it.
9. **A side reduced by a bankruptcy.** Its open interest is then smaller than its positions on paper, and Core rounds each update per paper unit.
   - No side pays more than what is due because of it, and nothing is charged while the other side gets nothing.
   - Where the two sides do not divide evenly, the other side gets a little less than what is paid: the difference is up to about 1/10,000 of a price unit per paper unit of the receiving side (per unit of open interest if it is not reduced) and update. It stays in the pool.
     At $58, rate at the cap, a crank every slot, the other side gets over 99.9% when one side is reduced; when both are, over 97% down to 1/100 and at worst 75% at 1/1,000.
     Cheaper, on the oracle_adapter with one side reduced to 10/19: 99% at $1 with a crank every slot, 88% at $0.0177 with one every 5 slots, 99% with one every 30. With both sides reduced (10/19 and 10/33) 58% at $0.095 cranked every slot.
   - oracle_adapter: the part it does not charge is lost, up to about 1/10,000 of a price unit per paper unit and update for each reduced side.
     It only matters for a cheap token cranked often. Reduced to 1/10 and cranked every slot at 5 bps: at $58 it pays 99.8% of the cap, at $0.89 97%, below $0.144 nothing. Cranked every 30 slots it pays 81% at $0.0177.
     Reduced to 1/1,000 (the most Core allows before it winds the market down) it pays 99% at $58. Whoever owes can crank every slot to pay less.
   - FeedRelay: the part it does not charge is carried and paid later, with the limits of 7. While the source is quiet it also waits until the other side gets at least 15/16 of what is paid.
     Reduced to 1/10 with a quiet source it pays 99% of the cap at $1 and 80% at $0.03 over 900 slots; the rest is still owed.
     When the source moves more than 5 bp between cranks and every slot is cranked, $58 pays 99.9%, $1 86%, and $0.03 nothing. Reduced to 1/100 at $1, funding at half the cap is lost completely.
   - Price moves are rounded the same way in Core, on every market and with or without funding: a reduced side can lose up to 1/10,000 of a price unit per paper unit each time the price changes. It goes to the pool.
10. **`maxStaleness` 1.** On an oracle_adapter market with this setting a mark frozen just below the price floor is confirmed, not refused, so nobody can wind that market down while it is cranked. The launcher asks for at least 300.

Fixed on oracle_adapter markets (percolator-lean#412): the adapter used to take the direction of each charge from the last price difference and to charge nothing at an unchanged price.
On a noisy feed the charges cancelled (2 bp of noise: 5% of the cap cranked every slot, 32% every 30 slots), an extra crank before a price change erased the wait, and the last
tick chose the payer. Now it charges the premium rate for every slot since the last update, before it moves the price.

Fixed on FeedRelay markets: the relay used to count funding in whole price units ($0.000001). What was below one unit was lost at every crank while the source moved more than 5 bp or the price was low,
so whoever owed funding could crank often and pay nothing ($58 with 6 bp jumps, every slot: 0 of 725 units; $0.10, every 30 slots: 0). Now it counts in the same 1/10,000 units as Core and carries the fraction:
nothing is lost while the carry is not full (limits 6, 7 and 9 for the rest; `relay_funding_units.rs`). An upgrade in place cuts a carry left by the old relay to the new limit at the first cranks. That costs less than one
price unit, once per market: 0.98 of a unit at $0.01 and 0.89 at $0.10 with `maxStaleness` 300, and up to 0.58 at $58 in our runs. A market that is wound down pays no more funding: what the relay still carries is not paid.
