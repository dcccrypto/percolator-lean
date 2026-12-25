# Funding: known limits (for users)

Applies to the rewritten Core (`516acf04`), its oracle_adapter and the FeedRelay of `ci/rw-elfs.sha256`. The relay on devnet is an earlier build until its next upgrade. Anyone can trade and anyone can crank, so traders have some influence on funding.
The cases below list how much. Funding moves money from one side of a market to the other (limits 8 and 9 say what can stay behind), and, apart from limit 9, never more than its cap.
Unless a line says otherwise, numbers are for SOL at $58 and a funding cap of 5 bps per 8 hours.
Limits 7 and 9 have rows in `e2e/litesvm/funding.ts` and `fundbooks.ts`. The others are measured or computed and have no test of their own on these programs; `tools/scenario-harness/tests/funding_spacing_limits.rs`
(limits 1 and 6) runs the earlier Core and relay.

1. **Traders can set the premium with their own fills, on FeedRelay markets.** (An oracle_adapter of the rewritten Core does not read the premium, see limit 12.) Funding follows the premium of recent fills over the mark. Any fill that pays the trading fee counts,
   also one between two accounts of the same owner. One fill moves the premium by at most a quarter of the way to its own price (counted as at most `maxMoveBps` from the mark).
   So a trader who owes funding can pay a few fees and turn it around, and with `decaySlots` 0 the premium stays there until others trade against it.
   $100,000 a side, 8 hours, trading fee 5 bps:
   - `maxMoveBps` 100, `decaySlots` 0: one own fill of 10% of the open interest costs $5 and takes the premium from +500 to -550. The trader gains $45 after the fee; without the fill they pay $50.
     The other side pays $50 instead of receiving $50.
   - the same with `decaySlots` 9,000 and a crank every 150 slots: the premium fades, the trader gains $0.72 and the other side pays $5.72. The trader has to repeat the fill.
   - `maxMoveBps` 5, `decaySlots` 0: it takes four fills and $50 of fees. The trader is down $31.90 after 8 hours (without the fills: $50) and in profit after about 22 hours, if nobody trades against it.

   In a market with almost no open interest the same fills cost next to nothing, so the premium a new market starts with means little.
   **Keep the funding cap low (5 bps per 8 hours) and `maxMoveBps` small, and charge a trading fee.** At a cap of 100 bps per 8 hours the other side can lose $1,000 per $100,000 in 8 hours.
2. **Premium decay, on FeedRelay markets.** With `decaySlots` above 0 crank timing changes the funding, in both directions:
   - Core rounds the stored premium down on every price update, so each update takes off at least one unit (a millionth of the price), however short the gap. With `decaySlots` 9,000, a premium of 500 units is
     gone after 500 updates in a row, and is still 442 after 900 slots with an update every 60 slots. A crank that the relay holds is not an update.
   - One long wait fades the premium faster than several short ones. One update every 9,000 slots pays 45% less than one every 900. With a deadband a long wait can pay nothing.

   **`decaySlots` 0 or not?** With 0, the premium does not depend on when somebody cranks, but a premium set as in limit 1 stays. Above 0 it fades, but the side that owes can crank it away. With a low cap we recommend 0.
3. **A market with no fills away from the mark pays no funding** beyond the base rate (`fundingCfg` bits 0-15). A trade that names no price, or pays no trading fee, leaves the premium as it is.
   A trade that names the mark as its price pulls the premium towards 0.
4. **Whoever holds a position at the crank pays or receives for the whole gap.** An update charges the time since the last one at the premium it finds. So a fill just before a crank counts for the full gap,
   and so does opening or closing a position. Anyone can crank to keep the gap short: over 30 slots a fill can change at most $0.04 on $100,000, over 1,500 slots $2.08 (from paying to receiving). A higher cap raises this in proportion.
   On a FeedRelay market the holder at the crank also pays or receives what the relay still carries from earlier updates, up to about 1,200 slots of funding at the cap (`maxStaleness` 1,500; about 3,900 at 4,500, which our markets of users' tokens have), even if the premium is 0 by then.
   The carry is paid later or set off against funding the other way; it is dropped only when a crank lands while nobody holds a position. Measured once at a cap of 100 bps after large source jumps: a new long was charged $0.14 per $100,000 in 10 slots, with $12.50 still carried. At 5 bps it is about $0.63.
5. **A long wait at a high cap, on oracle_adapter markets.** One update pays at most `fundingBps` of the price (at most 5 on a verified market) and no more than what the price move leaves of one step; what is due beyond that is lost.
   At `fundingBps` 5 and a rate of 100 bps per 8 h that begins after 3,600 slots (24 minutes) without any crank, at 5 bps after 72,000. Anyone can crank earlier.
   Where the largest step is under 2 price units there is no room for funding at all (below $0.004 at 5 bps, $0.01 at 2 bps). Cranked every slot, the largest step is half as big, so below twice those prices no funding is paid at all then, neither base rate nor premium ($0.015 at 2 bps with 100 bps due: a crank every slot pays 0, one every 2 slots pays 14,760 of 1/10,000 units).
6. **A FeedRelay source that jumps further than the largest step.** Then the price takes the whole step (half of it in the slot right after another update) and that update pays no funding. Smaller jumps cost nothing,
   however often the market is cranked. $58, `maxMoveBps` 100, 1,800 slots, 7,250,000 of 1/10,000 units due: jumps of 45 bp at each slot pay all of it, 55 bp at each slot half, 98 bp every 30 slots all, 105 bp every 30 slots half.
   Where the largest step is a single price unit (below $0.01 at 2 bps) every update that moves the price pays no funding, only updates at an unchanged price do.
   Until 24 Dec 2026 the relay counted whole price units: at $1.00 with 6 bp jumps, or at a flat $0.10, frequent cranks paid nothing at all.
7. **Very low prices.** Each charge is rounded down to 1/10,000 of a price unit. At 5 bps per 8 h an every-slot crank charges 0 below $0.0144, and at $0.10 it loses up to 14%. On oracle_adapter markets this is so from the
   first crank. A FeedRelay carries the rest over and pays it when the rate drops below the cap; only what is more than its carry can hold (1,200 slots of funding at `maxStaleness` 1,500, 150 at 300, about 3,900 at 4,500) is lost, so with the rate at the cap at $0.10 after about an hour at 1,500, after 7 minutes at 300.
   **After a long gap without a crank a FeedRelay loses funding too**: one update pays at most one price step and carries no more than that, and time beyond 720,000 slots is never charged. At a cap of 100 bps and `maxMoveBps` 2, 36,000 slots (4 hours)
   without a crank lose 93 %. A crank that the relay holds loses nothing.
   At extreme settings the carry holds less: at $1,000,000 with a cap of 1,000 bps about 97 slots.
8. **Settlement rounding.** Each settlement can cost each side up to one price unit ($0.000001). The vault is never short by it: the difference stays there.
9. **A side reduced by a bankruptcy.** Its open interest is then below its raw positions, and Core rounds per raw unit: up for the payer, down for
   the receiver. Without such a cut this rounding does not occur.
   - **FeedRelay markets.** The relay charges less to make up for it, so the payer is not charged more than is due and the vault is never short. The
     receiver can get less than the payer pays (at least 15/16 of it in the tested rows with uneven sides, all at an unchanged price). What the relay books is what Core takes, also when
     the price moves in the same crank (rows `BOOKS` of `e2e/litesvm/fundbooks.ts`, five prices from $0.01 to $87,000). Until 25 Dec 2026 it was not: with uneven cuts a part was lost at each crank.
     **On a deep cut a cheap contract still loses funding**, because the carry gets full (limit 7). Share of what is due that the payers really pay, rate at the cap, `maxStaleness` 4,500 (our markets of
     users' tokens), a crank in every slot, in the second hour, once the carry has filled up; source moving up to 3 bp / 8 bp in each slot (`LOSS=1` of `fundbooks.ts`):

     | Paper units : open interest | $0.01 | $0.10 | $1 | $10 (3 bp only) | $58 (3 bp only) |
     |---|---|---|---|---|---|
     | no cut | 99.6% / 59% | 99.5% / 93% | 99.7% / 99.5% | 100% | 100% |
     | 1.9 : 1 | 91% / 31% | 97% / 83% | 99% / 98% | 99.8% | 100% |
     | 10 : 1 | 84% / 0.3% | 87% / 53% | 95% / 92% | 99% | 99.9% |
     | 100 : 1 | 47% / 0 | 21% / 0 | 40% / 22% | 86% | 98% |
     | 1,000 : 1 | 0 / 0 | 0 / 0 | 0 / 0 | 1% | 84% |

     In the last three rows both sides are cut. At a tenth of the cap everything is paid down to a cut of 10 : 1 (but only 12% at $0.01 with 8 bp); on deeper cuts at $1 and below often nothing.
     **So count on no funding on a deep cut of a cheap token.** "$1" is the price of one contract, which for a token is the price of the number of tokens in one unit.
     Our launch server picks the unit so that one contract costs at least $0.10, for the very cheapest tokens at least $0.01.
   - **oracle_adapter markets.** Core's rounding applies as it is: with a cheap token cranked often a reduced payer can pay more than the cap, and a
     reduced receiver less, or nothing. This has not been measured again on the rewritten Core.
10. **No longer applies** (`maxStaleness` 1): the adapter of the rewritten Core refuses every crank that would have to move the mark and cannot.
11. **`maxMoveBps` 1.** The smallest value Core accepts (the launcher's smallest is 2) is not halved in the slot right after another update; 2 and more are.
12. **oracle_adapter markets on the rewritten Core: funding does not follow the premium (percolator-lean#412 is open there).** The adapter charges only when the price source differs from the mark: at most the cap for the time passed, at most `fundingBps` of the price in one crank, and nothing while the price needs its whole step. The side the price moves towards decides who pays: source above the mark, shorts pay. At an unchanged price it charges nothing, however long the wait.
    Measured with a premium of +500 (longs should pay), `fundingBps` 100 and a cap of 5 bps: 9,000 slots at an unchanged price charge 0; 9,000 more with the source up by 100 units charge the cap for those
    9,000 only, and shorts pay it. With `fundingBps` 0 there is no funding at all. Our fix for the earlier Core is not in this one. Use FeedRelay for markets that need funding; the devnet launch markets do.
