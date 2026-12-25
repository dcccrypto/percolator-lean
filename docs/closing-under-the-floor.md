# Closing a position under the floor (Op 13), and what it does not solve

Our difference to Toly's Core, next to `credit` = 0. The exact sentences are in `Percolator/Core/Audit/ClearPosition.lean` and
`Percolator/Core/Audit/Headline.lean` (1a, 1b, 4).

**The rule.** Free money + lock + own unpaid gain of a position are less than three fifths of the margin that it needs now, the position is
settled, the price is young, and neither side is cut too far: then anybody can close it with Op 13. The other side gives up as many contracts
at the same price. The lock becomes free money, an unpaid gain stays a claim. Nobody pays a fee, and the market goes on.

**Why.** Such a position could only be taken over by somebody who wants it. In a thin market nobody does. It ran on until the lock was gone, and
the market's buffer paid the rest. Two wallets of one person could do that on purpose: up to $76 of a $200 buffer in our runs. With the rule the
buffer pays $0.00 in the same runs.

## Known limits
1. **It works only if somebody calls it.** Nothing on chain does. A keeper has to refresh every wallet in trouble and close what is under the floor,
   in one transaction (Op 10, then Op 13). Without a keeper the buffer pays as before.
2. **A gain in another market counts only once it is booked.** Somebody is under the floor in A and has a gain in B, not booked yet, that would
   cover A: a stranger can close A without a refresh. It costs the owner no money and no claim, but the position is gone, at the last price. After
   a refresh the call is refused. Free money that reaches three fifths of the margin prevents it.
3. **The winners are closed earlier.** Traders on the other side lose their share of the contracts when the loser is at 60 % of the margin, not at
   zero. They keep what they have won until then. This hits every trader of that side, not only the one who took the other end of the trade.
4. **A nearly empty market can still be ended by one person, with a full buffer.** Somebody who holds more than 99.9 % of a side goes broke, Op 12
   closes that side, and what is left of it is too small to go on: the market winds down. Seen with $5,500 of the ring against $1 and $5 of honest
   positions, after a fall of 20 %; against $20 the market lives. Nobody loses money: everybody is paid out at the last price, and $193 of the $200
   buffer are still there. Op 13 never ends a market: it is refused in that case.
5. **A jump larger than the lock** still costs the buffer: the price moves at most `maxMoveBps` in a step, but a keeper that is away for many
   steps comes too late.
