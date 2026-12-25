# Closing a position under the floor (Op 13), and what it does not solve

Our difference to Toly's Core, next to `credit` = 0. The exact sentences are in `Percolator/Core/Audit/ClearPosition.lean` and
`Percolator/Core/Audit/Headline.lean` (1a, 1b, 4, and "What is left").

**The rule.** Free money + lock + own unpaid gain of a position are less than three fifths of the margin that it needs now, the position is
settled, the price is young, and neither side is cut too far: then anybody can close it with Op 13. The other side gives up as many contracts
at the same price. The lock becomes free money, an unpaid gain stays a claim. Nobody pays a fee, and the market goes on.

**Why.** Such a position could only be taken over by somebody who wants it. In a thin market nobody does. It ran on until the lock was gone, and
the market's buffer paid the rest. Two wallets of one person could do that on purpose. With the rule the buffer pays nothing for it, if somebody
calls it (1) and if the rest of the market is not nearly empty (4).

The figures below are from runs with a maintenance margin of 10 %, a buffer of $200 and price steps of 0.8 % or 0.85 %. "Before" is the Core
without the rule.

## Known limits
1. **It works only if somebody calls it, for every wallet in trouble.** Nothing on chain does. A keeper sends Op 10 (refresh) and Op 13 in one
   transaction. That is not enough for a wallet that is broke in a second market whose price is old: the refresh is refused, so is Op 12, and
   Op 13 finds the position not settled. The keeper has to start the wind-down of that second market first (Op 14, anybody may). Anybody can
   make such a market. Without Op 14 the buffer paid $200 of $200, with it $0.
2. **A gain in another market counts only once it is paid.** Somebody is under the floor in A and has a gain in B that would cover A. A stranger
   can close A while that gain is not booked. A refresh books it and pays it, if B can pay. If B cannot pay yet, because its losers have not been
   refreshed, the gain stays booked and unpaid, and A can be closed after the refresh too: seen with $572.68 unpaid in B and $801 of money and
   claims against about $285 of margins. It costs no money and no claim, but the position is gone, at the last price. Free money that reaches
   three fifths of the margin prevents it. So does a refresh of B's losers before one's own, if they can pay.
3. **The winners are closed earlier, and somebody on both sides takes part of their place.** Every trader of the other side gives up a share of the
   contracts, not only the one who took the other end of the trade, when the loser is at 60 % of the margin and not at zero. What is won until then
   stays. An honest short of $2,000 over a fall of 30 % wins $606.67 if nobody is closed. Beside one person who holds both sides nine times as large
   it wins $340.06 (before: $423.20), and $186.20 if that person has no free money (before: $252.11).
4. **Where all others hold less than about a thousandth of a side, one person can still end the market and take its buffer.** The rule is
   refused if a side would be cut too far: less than one contract left for a thousand units. One dollar in a third wallet, on the side of the big
   position, is enough for that. The position runs on, goes broke, Op 12 closes it, the buffer pays the other wallet of the same person, and the
   market winds down. Before, the same person got the same money, and needed no third wallet.

   | position on both sides | buffer pays, of $200 | without the dollar | before, with or without it |
   |---|---|---|---|
   | $5,500, after a fall of 20 % | $6.73 | $0.00 | $6.73 |
   | $10,000 | $57.49 | $0.00 | $57.49 |
   | $30,000 | $174.46 | $0.00 | $174.46 |
   | $150,000 | $200.00 | $0.00 | $200.00 |
   | $150,000, others hold $200 on each side | $0.00 | - | $200.00 |

   What the buffer cannot cover is missing for the winners of that market. **Cuts add up:** each closing leaves the other side with fewer contracts
   for the same units, until all of that side have left. Somebody with less of a side gets there in rounds: with 90 % of a side in the fourth round
   (buffer paid $125.92), with 50 % in the tenth ($13.10).
5. **A freed lock pays losses elsewhere.** While a position is open, its lock pays only for its own market. If a stranger closes it by this rule, the
   lock is free money, and a loss in another market can take it: seen with a lock of $90.18 in A, all of it lost in B, where before A would have
   kept it. The wallet owed that loss, but without the closing B's buffer or its traders would have borne it.
6. **A jump larger than the lock** still costs the buffer: the price moves at most `maxMoveBps` in a step, but a keeper that is away for many
   steps comes too late.

For real money, 4 has to be solved in the program: below a second, lower line the closing should be allowed although it ends the market, so that the
market ends with its buffer in it.
