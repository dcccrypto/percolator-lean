# Closing a position under the floor (Op 13), and what it does not solve

Our difference to Toly's Core, next to `credit` = 0. The exact sentences are in `Percolator/Core/Audit/ClearPosition.lean` and
`Percolator/Core/Audit/Headline.lean` (1a, 1b, 4, and "What is left").

**The rule.** Free money + lock + own unpaid gain of a position are less than three fifths of the margin that it needs now, the position is
settled, the price is young, and neither side is cut too far (4): then anybody can close it with Op 13. The other side gives up as many contracts
at the same price. The lock becomes free money, an unpaid gain stays a claim. Nobody pays a fee, and the call never ends the market. If it was the
last position of its side, the other side has no contract left: the market takes no new position until everybody there is refreshed and cleared
(Op 10 and Op 13, anybody may).

**Why.** Such a position could only be taken over by somebody who wants it. In a thin market nobody does. It ran on until the lock was gone, and
the market's buffer paid the rest. Two wallets of one person could do that on purpose. With the rule the buffer pays nothing for it, unless one of
the limits 1, 4 or 6 below applies.

The figures below are from runs with a maintenance margin of 10 %, a buffer of $200 and price steps of 0.8 % or 0.85 %. "Before" is the Core
without the rule.

## Known limits
1. **It works only if somebody calls it, for every wallet in trouble.** Nothing on chain does. A keeper sends Op 10 (refresh) and Op 13 in one
   transaction. That is not enough for a wallet that is broke in a second market whose price is old: the refresh is refused, so is Op 12, and Op
   13 finds the position not settled. The keeper has to start the wind-down of that second market first (Op 14, anybody may). Anybody can make
   such a market. Without Op 14 the buffer paid $200 of $200, with it $0.
2. **A gain in another market counts only once it is paid.** Somebody is under the floor in A and has a gain in B that would cover A. A stranger
   can close A while that gain is not booked. A refresh books it and pays it, if B can pay. If B cannot pay yet, because its losers have not been
   refreshed, the gain stays booked and unpaid, and A can be closed after the refresh too: seen with $572.68 unpaid in B and $801 of money and
   claims against about $285 of margins. It costs no money and no claim, but the position is gone, at the last price. Free money that reaches
   three fifths of the margin prevents it. So does a refresh of B's losers before one's own, if they can pay.
3. **The winners are closed earlier, and somebody on both sides takes part of their place.** Every trader of the other side gives up a share of
   the contracts, not only the one who took the other end of the trade, when the loser is at 60 % of the margin and not at zero. What is won until
   then stays. An honest short of $2,000 over a fall of 30 % wins $606.67 if nobody is closed. Beside one person who holds both sides nine times
   as large it wins $340.06 (before: $423.20), and $186.20 if that person has no free money (before: $252.11).
4. **One person can still end a market and take money from its buffer: at once where all others hold less than about a thousandth of a side, in
   rounds where they hold more.** The closing is refused if a side would keep some contracts, but less than one for a thousand units. Where nobody
   else holds anything, one dollar in a third wallet, on the side of a position of more than about $1,000, is enough for that. The position runs
   on, goes broke, Op 12 closes it, the buffer pays the other wallet of the same person, and the market winds down. Before, the same person got
   the same money, and needed no third wallet.

   | position on both sides | buffer pays, of $200 | without the dollar | before, with or without it |
   |---|---|---|---|
   | $5,500, after a fall of 20 % | $6.73 | $0.00 | $6.73 |
   | $10,000 | $57.49 | $0.00 | $57.49 |
   | $30,000 | $174.46 | $0.00 | $174.46 |
   | $150,000 | $200.00 | $0.00 | $200.00 |
   | $150,000, others hold $200 on each side | $0.00 | - | $200.00 |

   What the buffer cannot cover is missing for the winners of that market. **The rounds:** each closing leaves the other side with fewer contracts
   for the same units, until all of that side have left. Somebody who opens nine times as much as the others hold gets there in the fourth round
   (buffer paid $125.92, before: all $200 in the second), somebody who opens as much as they hold in the tenth ($13.10, before: $131.02). In these
   runs the price came back to its start after each round.

   **A large buffer does not prevent the end of the market.** Op 12 ends it when a side is cut too far, whatever the buffer holds: with nobody
   else on the side, $14.05 of money in three wallets ended a market with a buffer of $5,000, which paid $0.41 (percolator-lean#481 of Toly's
   repo; not changed by this rule).
5. **A freed lock pays losses elsewhere.** While a position is open, its lock pays only for its own market, except what its margin no longer needs
   (a refresh frees that). If a stranger closes it by this rule, the lock is free money, and a loss in another market can take it: seen with a
   lock of $90.18 in A, all of it lost in B, where before A would have kept it. The wallet owed that loss, but without the closing B's buffer or
   its traders would have borne it.
6. **A jump larger than the lock** still costs the buffer: the price moves at most `maxMoveBps` in a step, but a keeper that is away for many
   steps comes too late.

For real money, 4 has to be solved in the program.
