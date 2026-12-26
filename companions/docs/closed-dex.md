# A closed dex: who is in it, and what is still possible there

For traders, people who fund pools, and keeper authors. Test dollars, local simulator, Core baf7946f (percolator-lean#93) and controller 590fddb0. The numbers of the table and of 6 and 7 come from the script named beside them (`e2e/rw/`; all at once:
`closed-page.py`), but for three that are marked. All but row 2e assume pushers that agree on nearly every price they post. They are what we measured, **not a bound**: a pool can lose more in a way that nobody has tried.

**What it is.** A Core dex can be closed when it is made (Op 0), and then for good. In it Core opens a portfolio only if the dex's own key signs. The key of our closed dex is an address of RiskController, which signs for it only to make the dex
(its Op 26) and to open a pool or a seat (its Ops 0 and 11). So only pools and seats hold positions there. For Core this is proved, over every history: nobody gets a portfolio without the key (`Percolator/Core/Audit/ClosedDex.lean` in #93).
That the controller uses the key for nothing else is read from its code, not proved. `closed-dex.ts` tests that pools and seats get in and a wallet does not.

**What does not work there:** trading straight in Core, other matchers, PositionCustody, a wallet that takes a position over (Core Op 15). Each needs a portfolio of its own, and an ordinary wallet gets none.
**What anybody can still do:** bring the latest price on chain, refresh, close broke positions, and start the wind-down of a market without a price.

## What is still possible

"The keeper" is somebody who looks at the pool again and again and sends the controller's Ops 21, 16, 23 and 22 when they are due. Anybody may; we run one. **It has to look at least every 50 slots (20 s); with one that looks every 76 slots or less often no figure below holds** (row 2f).

| | what | how much | script |
|---|---|---|---|
| 1 | Two seats of one person; the token's own price is pushed to 30 times | the pool lost 16.03 % | `closed-pushed.ts`, A |
| 2 | One seat; the price is pushed to 15 times | the pool lost 16.5 % | `closed-pushed.ts`, B |
| 2a | One person fills both sides, the price runs up to 300 times, then the losing side leaves, one seat after the other | with a keeper that is up to 27 slots late at most 5.2 % with 1, 2 or 5 seats on each side, 7.5 % with 7. **If a seat leaves in 40 small parts 13.7 %,** 9.7 % with a keeper on time; **56 % and 86 % at 300 times if it leaves out Op 23** and comes 18 or 27 slots late with the others, 6.8 % on time | `orders-sides.ts` |
| 2b | One person fills both sides, the price goes to 2.5 times, the whole winning side leaves, then the price falls | the pool lost 16.8 %, and 17.1 % with a keeper 27 slots late. The person won $8,600 from a pool of $50,000 | `closed-turn.ts` |
| 2c | As 2a, but a first part of the losing side leaves early and the rest in many small parts while the price runs on | **the pool lost 18.9 % at 100 times, 19.7 % at 300 and 20.6 % at 1,000** with a keeper 27 slots late, 16.9 %, 16.9 % and 17.0 % with one on time; with one that looks every 45 slots 20.9 % at 100 times and 24.0 % at 1,000, every 72 slots 22.2 % and 26.7 %. The pool stops at about 17 %, but each part that leaves after that costs what the price moves until its close lands. So with a late keeper it goes on, without an end that we know: 21.4 % at 3,000 times, 21.9 % at 6,000 | `closed-swing.ts` |
| 2e | As 2c, and the person also chooses when the price servers agree: only once in 150 slots, on a price that is already 62 slots old, so the mark goes up 10 % at a time | **the pool lost 17.1 % at 100 times, 17.3 % at 300 and 17.5 % at 1,000 with a keeper on time, 20.1 %, 21.2 % and 22.2 % with one that comes once in 27 slots,** 23.5 % at 100 times with one that comes once in 72 | `closed-swing.ts`, AGE=62 |
| 2h | **The most that we found.** As 2e, but each part leaves right after a look of the keeper, and then the servers agree on the price that was held back, so the pool holds that part over a jump of a tenth until the next look | **with a look every 5 slots the pool lost 20.5 % at 100 times and 22.7 % at 1,000; every 15 slots 25.9 % and 31.9 %; every 50 slots 31.1 % and 38.6 %** (18.7 % and 19.9 % in every slot, no more than that every 75). The person won what the pool lost. It takes the power over every price of the token, both sides, and 8,000 to 12,000 slots (32 to 48 minutes) | `closed-chase.ts` |
| 2f | One seat; the pool is at its stop (16.5 % lost), and one person chooses every price that the servers post and knows when the keeper looks | the pool lost 17.0 % in all with a look in every slot, 18.5 % every 10 slots, **20.2 % every 25 to 75 slots, evenly or at random,** 24.2 % if the keeper is away once for 250 slots (60 s). **With a look every 76 or 90 slots 66 % and 58 % after 1,500 slots, and it goes on until the pool is empty** | `closed-looks.ts` |
| 2g | The token jumps, the price servers have not posted it yet, and somebody who knows has the pool close a winner at once, at the price that stands | after a fall of 10 or 30 % the pool misses 3.2 % of its money that it would have won back 27 slots later; after a rise the winner has 2.5 % less gain. When the pool has lost nothing but holds more than half of its money: 5.6 % and 8.0 % at 3 and 4.5 times the price, and up to 9.5 % less gain. In a dip of 11 % that lasts one slot the winner is closed at a tenth from the mark and won $6,451 in place of $8,072. Once for a position, only until the keeper's next look | `closed-moment.ts` |
| 2d | One person holds both sides with thin seats and the token's price jumps faster than the mark can follow, also without anybody's doing | **the pool lost 3.0 % to 4.4 % after a fall of 40 % within ten minutes, 6.2 % after a rise of 40 % in a minute with one side only,** and 10.2 % when the chain stood still during the fall and the seats filled 98 % of the room (marked: from the review's own run). The mark moves 0.9 % a step, so seats go at prices on the way and the pool bears the rest | a script of the review audit-wave-1225, not in this repository |
| 3 | A seat gets thin and Op 22 comes late, prices all the time | a long seat in a fall: nothing at up to 196 slots late (about 80 seconds); at 210 slots the loss buffer paid $8.95 for a position of $2,000. A short seat in a rise: nothing at up to 168 slots; at 182 slots $4.04 | `closed-late.ts` |
| 4 | Two seats, the price falls, nobody sends Op 22, but somebody closes the broke seat in Core at once (Op 12) | the buffer paid $1.38 for a position of $500. With a keeper that comes at every 8th price: nothing | `closed-rings.ts`, 1 to 3 |
| 4b | **The same, but nobody closes the broke seat until the price is far down** | **the buffer pays the shortfall, as far as it reaches, and one person can win it.** Two seats with $2,421 in them got $3,836 after a fall of 95 %; the buffer of $5,000 paid $1,416 | `closed-silent.ts` |
| 5 | Case 4 where a speck of a third position is all that is left beside the broke seat | **the market ends**, for $94 put in and $93 got back. The money is paid out, but the market is gone. With a keeper it goes on; without one also if others hold about $10 each | `closed-rings.ts`, 4 to 4e |

Whoever can push a token's price can do 1, 2, 2a, 2b, 2c, 2e, 2f and 2h again in the next run-up. `docs/pool-orders.md` says from what size a push pays and how fast a pool opens again; rows 2f (one side) and 2h (both) are the most that we found with a keeper. In our random attack runs with a keeper up to 27 slots late the worst was 17.2 % (`orders-attack.ts`).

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
