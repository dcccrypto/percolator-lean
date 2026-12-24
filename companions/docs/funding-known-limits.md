# Funding: known limits (for users)

Anyone can trade and anyone can crank, so traders have some influence on funding. These are the limits we know, for the release Core, its oracle_adapter and the FeedRelay.
Each limit names its tests (in `tools/scenario-harness/tests/`). They run the shipped programs and look up the numbers and tables they measure in this text.
Unless a line says otherwise: SOL at $58, a funding cap of 5 bps per 8 hours, oracle_adapter. Shares are rounded down.

1. **Traders can set the premium with their own fills.** Funding follows the premium of recent fills over the mark, and fills between two accounts of one owner count, for the price of the trading fee.
   One fill moves the premium by at most a quarter of the way to its own price; one trade that takes over a position and then opens a new one (mode 4) counts as two fills: at most 7/16 of the way.
   $100,000 a side, trading fee 5 bps, over 8 hours:
   - `maxMoveBps` 100, `decaySlots` 0: one own fill of 10% of the open interest costs $5 and takes the premium from +500 to -550. The trader gains $45 after the fee; without the fill they pay $50. The other side pays $50 instead of receiving $50.
   - the same with `decaySlots` 9,000 and a crank every 150 slots: the premium fades, the trader gains $0.72 and the other side pays $5.72.
   - `maxMoveBps` 5, `decaySlots` 0: three own fills of 25% ($37.50 of fees) turn it, four ($50) take it to -181. After four the trader is down $31.90 after 8 hours (without the fills: $50).
   - Whoever receives the trading fees (`rewardRecipient`, often the creator) gets them back: they are up $18.10 after the same four fills, and with 20 such fills up $49.40.

   So the fee does not protect the other side; the cap does, and on oracle_adapter markets also `maxMoveBps`. After 60 own fills of 25% the other side pays, per $100,000 in 8 hours:

   | cap, bps per 8 h | `maxMoveBps` | the other side pays |
   |---|---|---|
   | 100 | 2 | $19.60 |
   | 100 | 5 | $49.60 |
   | 100 | 100 | $999.60 |
   | 5 | 100 | $50.00 |

   **Keep the cap low (5 bps per 8 hours).** Tests: `limit_own_fills_set_the_premium`, `limit_1_one_trade_can_count_as_two_fills`, `limit_1_cap_and_max_move`.
2. **Premium decay.** With `decaySlots` above 0 the crank timing changes what the premium pays. Premium 500, 8 hours, no trades, still price:

   | `decaySlots` | slots between cranks | paid, of the cap |
   |---|---|---|
   | 9000 | 60 | 8.7% |
   | 9000 | 900 | 11.3% |
   | 9000 | 9000 | 6.2% |
   | 0 | 60 | 99.9% |
   | 0 | 900 | 100.0% |
   | 0 | 9000 | 100.0% |

   With `decaySlots` 9,000 a premium of 500 units is gone after 500 updates in a row. With a base rate against the premium the timing can even change which side pays.
   We recommend `decaySlots` 0 with a low cap; the premium then stays until others trade against it or the market is cranked while it is empty. Test: `limit_2_premium_decay`.
3. **A market with no fills away from the mark pays only the base rate** (`fundingCfg` bits 0-15). A `Trade` that names no price or pays no trading fee leaves the premium as it is; one at the mark pulls it towards 0. Test: `limit_3_fills_at_the_mark`.
4. **With `decaySlots` 0 whoever holds a position at the crank pays or receives for the whole gap since the last one** (limit 5 caps one update), at the premium the crank finds. A fill just before the crank can change what $100,000 pays by $0.04 at a gap of 30 slots and by $2.08 at 1,500 (from paying to receiving);
   who closes before the crank pays no funding for it. Test: `limit_4_whole_gap_at_the_crank`.
5. **One update pays at most half of the largest price step and counts at most 720,000 slots;** the rest is lost. At `maxMoveBps` 5 and a rate of 5 bps that starts at a gap of 36,000 slots (4 hours), at `maxMoveBps` 2 and a base rate of 100 bps at 720 slots.
   Where the largest step is under 2 price units nothing is paid at all: below $0.004 at `maxMoveBps` 5 and below $0.01 at 2, and below twice that when every slot is cranked. Test: `limit_5_long_waits_and_no_room`.
6. **A fast source on a FeedRelay market.** Such a market can pay much less than what is due. 1,800 slots:

   | `maxMoveBps` | source, per crank | slots between cranks | paid, price units | due |
   |---|---|---|---|---|
   | 100 | still | 1 | 720 | 725 |
   | 100 | still | 30 | 712 | 725 |
   | 100 | 6 bp up and down | 1 | 0 | 725 |
   | 100 | 6 bp up and down | 30 | 720 | 725 |
   | 100 | 150 bp up and down | 1 | 0 | 726 |
   | 100 | 150 bp up and down | 30 | 360 | 728 |
   | 5 | 6 bp up and down | 1 | 651 | 725 |
   | 5 | 6 bp up and down | 30 | 720 | 725 |
   | 5 | 10 bp up and down | 30 | 360 | 725 |
   | 5 | 30 bp up and down | 30 | 60 | 725 |
   | 5 | 5 bp up | 30 | 720 | 735 |
   | 5 | 6 bp up | 30 | 24 | 735 |

   Test: `limit_relay_fast_source`.
7. **Low prices.** An oracle_adapter update charges whole 1/10,000 of a price unit: cranked every slot, it charges nothing below $0.0144. A FeedRelay charges whole price units: with a still source and a crank every slot nothing below $0.96 at `maxStaleness` 300, $0.48 at 600 and $0.12 at 1,500.
   Tests: `limit_7_very_low_prices`, `limit_relay_low_prices`.
8. **Settlement rounding.** Each settlement rounds against the trader by less than one unit of the quote token ($0.000001), and anyone can settle a position after every crank. 1 SOL settled 1,000 times in 1,000 slots pays $0.001 where the cap is $0.0004, and the other side gets nothing. Test: `limit_8_settlement_rounding`.
9. **A side reduced by a bankruptcy.** Its open interest is then smaller than its positions on paper ("1/10": a tenth), and Core rounds each update per paper unit. On oracle_adapter markets no side pays more than what is due because of it, and nothing is charged while the other side gets nothing.
   What rounding takes is lost, or stays in the pool. On oracle_adapter markets, per update, in 1/10,000 of a price unit: the payer is charged less than what is due (after limit 5) by up to one per paper unit of each reduced side plus two per unit of open interest, and one more per paper unit of the payer when the price moves;
   the other side gets less than what is paid by up to one per paper unit it holds plus one per unit of its open interest. Core also rounds each price move against a reduced side, by less than one per paper unit, with or without funding.
   So it matters for cheap tokens cranked often and for very deep cuts. oracle_adapter, rate at the cap ("6 bp": the price goes up and down by 6 bp; more arrives than is paid because the rounding of the price move already covers part of the funding):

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

   Tests: `limit_9_random_updates`, `limit_9_deep_uneven_and_moving`, `limit_9_table`.
   These limits do not hold for the relay of this version.
