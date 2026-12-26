# A closed dex: who is in it, and what is still possible there

For traders, people who fund pools, and keeper authors. Test dollars, local simulator, Core baf7946f (percolator-lean#93) and controller 9db90da0, FeedRelay 9b841b45. The numbers of the table and of 6 and 7 come from the script named beside them (`e2e/rw/`; all at once:
`closed-page.py`), but for those that are marked. All but rows 2e, 2f and 2h assume pushers that agree on nearly every price they post. They are what we measured, **not a bound**: a pool can lose more in a way that nobody has tried.

**What it is.** A Core dex can be closed when it is made (Op 0), and then for good. In it Core opens a portfolio only if the dex's own key signs. The key of our closed dex is an address of RiskController, which signs for it only to make the dex
(its Op 26) and to open a pool or a seat (its Ops 0 and 11). So only pools and seats hold positions there. For Core this is proved, over every history: nobody gets a portfolio without the key (`Percolator/Core/Audit/ClosedDex.lean` in #93).
That the controller uses the key for nothing else is read from its code, not proved. `closed-dex.ts` tests that pools and seats get in and a wallet does not.

**What does not work there:** trading straight in Core, other matchers, PositionCustody, a wallet that takes a position over (Core Op 15). Each needs a portfolio of its own, and an ordinary wallet gets none.
**What anybody can still do:** bring the latest price on chain, refresh, close broke positions, and start the wind-down of a market without a price.

## What is still possible

"The keeper" is somebody who looks at the pool again and again and sends the controller's Ops 21, 16, 23 and 22 when they are due. Anybody may; we run one. It has to look at least every 50 slots (12 s). Since 26 Dec 2026 the pool does not lose more when it comes later, because the mark waits for the closes (`docs/pool-orders.md`, "While a pool is at its stop"). Two others do: seats that get thin (rows 3 to 5), and traders on the losing side, who cannot close while the mark waits.

| | what | how much | script |
|---|---|---|---|
| 1 | Two seats of one person; the token's own price is pushed to 30 times | the pool lost 16.2 % | `closed-pushed.ts`, A |
| 2 | One seat; the price is pushed to 15 times | the pool lost 16.6 % | `closed-pushed.ts`, B |
| 2a | One person fills both sides, the price runs up to 300 times, then the losing side leaves, one seat after the other | with a keeper that is up to 27 slots late at most 2.2 % with 1 or 2 seats on each side, 7.0 % with 5, 8.4 % with 7. If a seat leaves in 40 small parts 12.8 % with a keeper on time and 14.5 % with one 27 slots late. If the keeper leaves out Op 23, 8.2 % (86 % before the mark waited) | `orders-sides.ts` |
| 2b | One person fills both sides, the price goes to 2.5 times, the whole winning side leaves, then the price falls | the pool lost 16.9 %, with a keeper on time and with one 27 slots late. The person won $8,450 from a pool of $50,000 | `closed-turn.ts` |
| 2c | As 2a, but a first part of the losing side leaves early and the rest in many small parts while the price runs on | the pool lost 16.9 % at 100 times, 17.0 % at 300 and 17.2 % at 1,000 with a keeper 27 slots late; 17.1 % at 1,000 with one on time; 17.2 % with one that looks every 45 or 72 slots. 17.3 % at 3,000 and at 6,000 times. Each part that leaves after the stop costs a little more, without an end that we know, but it does not matter how late the keeper is | `closed-swing.ts` |
| 2e | As 2c, and the person also chooses when the price servers agree: only once in 150 slots, on a price that is already 62 slots old | the pool lost 16.9 % at 100 times, 17.0 % at 300 and 17.1 % at 1,000 with a keeper on time, 17.2 % at 1,000 with one that comes once in 27 slots, 17.0 % at 100 times with one that comes once in 72 | `closed-swing.ts`, AGE=62 |
| 2h | As 2e, but each part leaves right after a look of the keeper, and then the servers agree on the price that was held back | with a look in every slot, or every 5, 15, 25, 50 or 75: **17.0 % at 100 times, 17.2 to 17.3 % at 1,000** (31 and 39 % before the mark waited). The person won what the pool lost. It takes the power over every price of the token, both sides, and about 9,000 slots (36 minutes) | `closed-chase.ts` |
| 2f | One seat; the pool is at its stop, and one person chooses every price that the servers post and knows when the keeper looks | **the pool lost 16.4 % in all, however the keeper looks:** in every slot, every 10 to 75, at random, or away once for 250 slots (60 s). With a look every 76 or 90 slots the pool loses no more either, but the seat is still open after 1,500 slots and the mark stands (up to 74 % before) | `closed-looks.ts` |
| 2g | The token jumps, the price servers have not posted it yet, and somebody who knows has the pool close a winner at once, at the price that stands | after a fall of 10 or 30 % the pool misses 3.6 and 4.2 % of its money that it would have won back later; after a rise nobody gains or loses by it. When the pool has lost nothing but holds more than half of its money: 7.4 % and 10.6 % at 2.8 and 4 times the price. In a dip of 11 % that lasts one slot the winner is closed at a tenth from the mark and won $6,346 in place of $8,163. Once for a position, only until the keeper's next look | `closed-moment.ts` |
| 2d | One person holds both sides with thin seats and the token's price jumps faster than the mark can follow, also without anybody's doing | (measured before the mark waited) **the pool lost 3.0 % to 4.4 % after a fall of 40 % within ten minutes, 6.2 % after a rise of 40 % in a minute with one side only,** and 10.2 % when the chain stood still during the fall and the seats filled 98 % of the room (marked: from the review's own run). The mark moves 0.9 % a step, so seats go at prices on the way and the pool bears the rest | a script of the review audit-wave-1225, not in this repository |
| 2i | As 2c, but in pieces of less than a 200th of the pool's money, for which the mark does not wait | 17.5 % with a look every 50 or 150 slots, **19.4 % if nobody ever looks: the most that we know of now** | a script of the review audit-wave-1225, not in this repository |
| 3 | A seat gets thin and Op 22 comes late, prices all the time | a long seat in a fall: nothing at up to 196 slots late (about 80 seconds); at 210 slots the loss buffer paid $8.95 for a position of $2,000. A short seat in a rise: nothing at up to 168 slots; at 182 slots $4.04 | `closed-late.ts` |
| 4 | Two seats, the price falls, nobody sends Op 22, but somebody closes the broke seat in Core at once (Op 12) | the buffer paid $0.62 for a position of $500. With a keeper that comes at every 8th price: nothing | `closed-rings.ts`, 1 to 3 |
| 4b | **The same, but nobody closes the broke seat until the price is far down** | **the buffer pays the shortfall, as far as it reaches, and one person can win it.** Two seats with $2,421 in them got $3,837 after a fall of 95 %; the buffer of $5,000 paid $1,416 | `closed-silent.ts` |
| 5 | Case 4 where a speck of a third position is all that is left beside the broke seat | **the market ends**, for $94 put in and $93 got back. The money is paid out, but the market is gone. With a keeper it goes on; without one also if others hold about $10 each | `closed-rings.ts`, 4 to 4e |

Whoever can push a token's price can do 1, 2, 2a, 2b, 2c, 2e, 2f and 2h again in the next run-up. `docs/pool-orders.md` says from what size a push pays and how fast a pool opens again; row 2c is the most that we found with a keeper, 2i without. In our random attack runs with a keeper up to 27 slots late the worst was 16.8 % (`orders-attack.ts`).

**On a market of our price servers, lifting the token's price for a moment before each Op 22 does not keep a thin seat open**, as long as the pool has the money to take the position over: below Core's maintenance margin at the mark the seat is
closed whatever the source says. The buffer paid nothing, a nearly empty market went on, and the person who tried lost money (`closed-buffer.ts`).

**A pool without that money cannot take a thin seat over.** Then Op 23 closes the seat against one on the other side. If nobody sends that either, the seat stays until it is broke and the buffer pays. In one run a short of $500 and then the pool
itself went broke after a rise of 25 % at once, and the buffer paid $20.75 (keeper test `U_ALLY`, the pool set to $150 by hand). With Op 23: nothing.

**When the last position on a side was closed broke in Core, the market takes no new position, long or short** (`ArithmeticOverflow`), while seats on the other side hold units that are worth no contract. Core Op 13 for each of these seats opens it
again; anybody may send it (`closed-dead.ts`, `closed-dead12.ts`). If only the pool holds such units, the next order clears them (`orders.ts`, "bounce"). If others hold more than dust on the side of the broke one, new positions go on.
The pool's owner can take money out of a running market only when no seat has a position on record (1036 before). A position that was closed in Core stays on record until somebody sends the controller's Op 6 for it; anybody may.

**One pool for each market.** A market of the Launcher takes its creator's pool and no other. A market that somebody makes straight in Core can get several pools (`closed-onepool.ts`). Ops 21 to 23 of one pool do not see the seats of another, so
for the pools of such a market we claim no limit. Our app shows only markets of the Launcher, and of each only its creator's pool (percolator-launch, `views/read.ts`).

**6. If RiskController stops.**
- **And the price servers stop as well:** after 4,500 slots without a price strangers can wind the market down, close every position and have every gain paid, in a calm market and after a fall of 65 % (`closed-stopped.ts`).
- **While somebody still posts prices, nobody can start the wind-down (Op 14: 105), and nobody can close a healthy position directly** (`closed-posted.ts`). Op 12 on a broke one can still take contracts from it, or end the market. So whoever runs the price servers has to stop them then.
- In both cases the money lies in the portfolios of the seats and of the pool, and **leaves them only when RiskController runs again**: they belong to addresses of that program. Whoever holds the key that upgrades it can therefore lock this money, or take it. On devnet that is one key of ours.

**7. Markets on a public price feed (BTC, ETH, SOL) do not belong in a closed dex yet** (`closed-feed.ts`). The programs do not refuse them; we do not make any. On such a feed Op 22 leaves a thin seat alone if the pool does not hold the other
side, and while the feed is for a moment better than the mark; and here no wallet can take the seat over. The seat was closed only when it was broke, and the buffer paid $0.20.

## Old markets

A dex that was made open stays open, and wallets can still trade there: two of them took 95 to 98 % of a user's pool in our tests (`docs/pool-orders.md`). After the switch our app opens nothing new there. The programs refuse only a new pool of a
user's market (1021); new seats, orders and positions of wallets they take. We end the users' markets there ourselves, after notice in the app:

1. Until the date in the notice: close your position in the app, while the market still has a price.
2. After it we stop the prices for good and end each market: wind-down once the last price is older than the market's `maxStaleness`, every position closed at the last mark, then the gains that are still owed paid, as far as the market's
   money reaches. You do not have to do anything. All of these are steps that anybody may send, so it does not depend on us.
3. Take your money out of your seat or portfolio, with one withdrawal. There is no deadline for this.
