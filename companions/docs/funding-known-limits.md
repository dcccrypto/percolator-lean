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
6. **A fast source on a FeedRelay market (no smoothing).** An update at which the source is further from the mark than the largest step plus 5 bp (or plus half a step, if that is less) pays no funding: the price takes the whole step. The unpaid part is carried; once the carry is full the rest is lost.
   The largest step is `maxMoveBps`, and half of it in an update one slot after the last. Tests: `limit_6_beyond_the_step`, and the table in limit 7.
7. **Low prices.** Core counts funding in 1/10,000 of a price unit. An oracle_adapter update drops the fraction: cranked every slot, it charges nothing below $0.0144 (`limit_7_very_low_prices`).
   A FeedRelay carries it and pays it when a later update has room, so while a market is open and has positions it loses something only when the carry is full or the gap is over 720,000 slots. A gap over 720,000 slots counts 720,000 slots: the funding of the rest is lost, not carried (at 1% of the cap, a gap of 1,440,000 slots pays 50.0% of what is due). The first update that lands on an empty market drops the carry; a crank held within `minFundDt` slots at an unchanged price (it succeeds without an update) leaves it. 9,000 slots, `maxStaleness` 300, `minFundDt` 10, no smoothing; the source goes up and down by the given amount at every crank (at `maxMoveBps` 2 at every second one), or one way where it says so:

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

   Tests: `limits_6_and_7_table`, `limit_6_beyond_the_step`, `every_crank_books_what_core_applied`, `an_empty_market_drops_the_carry`.
8. **Settlement rounding.** Each settlement rounds against the trader by less than one unit of the quote token ($0.000001). 1 SOL settled 1,000 times in 1,000 slots pays $0.001 where the cap is $0.0004, and the other side gets nothing. Test: `limit_8_settlement_rounding`.
9. **A side reduced by a bankruptcy.** Its open interest is then smaller than its positions on paper ("1/10": a tenth), and Core rounds each update per paper unit. On oracle_adapter and FeedRelay markets no side pays more than what is due because of it, and nothing is charged while the other side gets nothing.
   What rounding takes is lost, or stays in the pool. On oracle_adapter markets, per update, in 1/10,000 of a price unit: the payer is charged less than what is due (after limit 5) by up to one per paper unit of each reduced side plus two per unit of open interest, and one more per paper unit of the payer when the price moves;
   the other side gets less than what is paid by up to one per paper unit it holds plus one per unit of its open interest. Core also rounds each price move against a reduced side, by less than one per paper unit, with or without funding.
   oracle_adapter, rate at the cap ("6 bp": the price goes up and down by 6 bp; more arrives than is paid because the rounding of the price move already covers part of the funding):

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

   FeedRelay markets carry what they do not charge (limit 7). `maxMoveBps` 100, `maxStaleness` 300, `minFundDt` 10, a crank tried in every slot, 3,600 slots:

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

   Tests: `every_crank_books_what_core_applied`, `limit_9_what_the_other_side_gets`.
