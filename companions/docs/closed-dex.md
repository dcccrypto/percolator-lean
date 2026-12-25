# A closed dex: who is in it, and what is still possible there

For traders, people who fund pools, and keeper authors. Test dollars, local simulator, the Core and controller of this commit. The numbers of the table and of 6 and 7 come from the script named beside them (`e2e/rw/`; all at once:
`closed-page.py`). They are what we measured, **not a bound**: a pool can lose more in a way that nobody has tried.

**What it is.** A Core dex can be closed when it is made (Op 0), and then for good. In it Core opens a portfolio only if the dex's own key signs. The key of our closed dex is an address of RiskController, which signs for it only to make the dex
(its Op 26) and to open a pool or a seat (its Ops 0 and 11). So only pools and seats hold positions there. For Core this is proved, over every history: nobody gets a portfolio without the key (`Percolator/Core/Audit/ClosedDex.lean`).
That the controller uses the key for nothing else is read from its code and tested (`closed-dex.ts`), not proved.

**What does not work there:** trading straight in Core, other matchers, PositionCustody, a wallet that takes a position over (Core Op 15). Each needs a portfolio of its own, and an ordinary wallet gets none.
**What anybody can still do:** bring the latest price on chain, refresh, close broke positions, and start the wind-down of a market without a price.

## What is still possible

"The keeper" is somebody who sends the controller's Ops 16, 21, 22 and 23 when they are due. Anybody may; we run one.

| | what | how much | script |
|---|---|---|---|
| 1 | Two seats of one person; the token's own price is pushed to 30 times | the pool lost 16.71 % | `closed-pushed.ts`, A |
| 2 | One seat; the price is pushed to 15 times | the pool lost 16.9 % | `closed-pushed.ts`, B |
| 2a | One person fills both sides, the price runs up to 300 times, the losing side leaves in parts | at most 6.1 % with a keeper that is up to 27 slots late; **26 % at 100 times and 98 % at 300 times if it leaves out Op 23**; 52 % at 100 times if the other three come 18 slots late as well | `orders-sides.ts` |
| 2b | One person fills both sides, the price goes to 2.5 times, the whole winning side leaves, then the price falls | the pool lost 17.3 %, and 17.7 % with a keeper 27 slots late. The person won $8,900 from a pool of $50,000 | `closed-turn.ts` |
| 3 | A seat gets thin and Op 22 comes late, prices all the time | nothing at up to 196 slots late (about 80 seconds); at 210 slots the loss buffer paid $8.95 for a position of $2,000 | `closed-late.ts` |
| 4 | Two seats, the price falls, nobody sends Op 22, but somebody closes the broke seat in Core at once (Op 12) | the buffer paid $1.38 for a position of $500. With a keeper that comes at every 8th price: nothing | `closed-rings.ts`, 1 to 3 |
| 4b | **The same, and nobody sends anything for all that time** | **the buffer pays the whole shortfall and one person can win it.** Two seats with $2,421 in them got $3,836 after a fall of 95 %; the buffer of $5,000 paid $1,416 | `closed-silent.ts` |
| 5 | Case 4 in a market where nobody else holds more than dust | **the market ends**, for $94 put in and $93 got back. The money is paid out, but the market is gone. With a keeper it goes on; without one also if others hold about $10 each | `closed-rings.ts`, 4 to 4e |

Whoever can push a token's price can do 1, 2, 2a and 2b again in the next run-up. `docs/pool-orders.md` says from what size a push pays and how fast a pool opens again; its worst day so far cost a pool 21 %.

**On a market of our price servers, lifting the token's price for a moment before each Op 22 does not keep a thin seat open**, as long as the pool has the money to take the position over: below Core's maintenance margin at the mark the seat is
closed whatever the source says. The buffer paid nothing, a nearly empty market went on, and the person who tried lost money (`closed-buffer.ts`).

**A pool without that money cannot take a thin seat over.** Then Op 23 closes the seat against one on the other side. If nobody sends that either, the seat stays until it is broke and the buffer pays: $20.75 for a short of $500 and the pool itself,
after a rise of 25 % at once, with the pool set to $150 by hand (keeper test `U_ALLY`, run on an earlier build). With Op 23: nothing.

**When the last position on a side was closed broke in Core (Op 12), the market takes no new position, long or short** (`ArithmeticOverflow`), as long as a seat on the other side holds units that are worth no contract. Somebody has to send Core
Op 13 for that seat; then new positions work. After the controller's Op 6 for it the pool's owner can take money out again (1036 before). Anybody may send both, and our keeper does. If only the pool holds such units, the next order clears them.
If others hold more than dust on the side of the broke one, nothing is blocked (`closed-dead.ts`; the pool's units: `orders.ts`, "bounce").

**One pool for each market.** A market of the Launcher takes its creator's pool and no other. A market that somebody makes straight in Core can get several pools (`closed-onepool.ts`). Ops 21 to 23 of one pool do not see the seats of another, so
for the pools of such a market we claim no limit. Our app shows only markets of the Launcher, and of each only its creator's pool.

**6. If RiskController stops.**
- **And the price servers stop as well:** after 4,500 slots without a price strangers can wind the market down, close every position and have every gain paid, in a calm market and after a fall of 65 % (`closed-stopped.ts`).
- **While somebody still posts prices, no healthy position can be closed and the market cannot be wound down** (Op 14: 105, `closed-posted.ts`). So whoever runs the price servers has to stop them then.
- In both cases the money lies in the portfolios of the seats and of the pool, and **leaves them only when RiskController runs again**: they belong to addresses of that program. Whoever holds the key that upgrades it can therefore lock this money, or take it.

**7. Markets on a public price feed (BTC, ETH, SOL) do not belong in a closed dex yet** (`closed-feed.ts`). The programs do not refuse them; we do not make any. On such a feed Op 22 leaves a thin seat alone if the pool does not hold the other
side, and while the feed is for a moment better than the mark; and here no wallet can take the seat over. The seat was closed only when it was broke, and the buffer paid $0.20.

## Old markets

A dex that was made open stays open, and wallets can still trade there: two of them took 95 to 98 % of a user's pool in our tests (`docs/pool-orders.md`). After the switch the app opens nothing new there; the programs do not refuse it. We will wind
these markets down:

1. Close your position in the app while the market still has a price.
2. When the prices stop, anybody can start the wind-down (Core Op 14) after the market's `maxStaleness`, close every position at the last mark, and then have the gains paid, as far as the market's money reaches.
3. Take your money out of your seat or portfolio. There is no deadline for this.
