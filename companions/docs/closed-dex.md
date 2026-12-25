# A closed dex: who is in it, and what is still possible there

For traders, people who fund pools, and keeper authors. Test dollars, local simulator, the Core and controller of this commit. Each number names the script that gives it (`e2e/rw/`; all at once: `closed-page.py`).

**What it is.** A Core dex can be closed when it is made (Op 0), and then for good. In it Core opens a portfolio only if the dex's own key signs. The key of our closed dex is an address of
RiskController, which signs only for its pools and its seats. So only pools and seats hold positions there. This is proved for the program, over every history (`Percolator/Core/Audit/ClosedDex.lean`).

**What does not work there:** trading straight in Core, other matchers, PositionCustody, a wallet that takes a position over (Core Op 15). Each needs a portfolio of its own and is refused (`closed-dex.ts`).
**What anybody can still do:** post prices, refresh, close broke positions, start the wind-down of a market without a price, and have every gain paid (6 below).

## What is still possible

| | what | how much | script |
|---|---|---|---|
| 1 | Two seats of one person; the token's own price is pushed to 30 times | the pool lost 16.35 % | `closed-pushed.ts`, A |
| 2 | One seat; the price is pushed to 15 times | the pool lost 16.9 % | `closed-pushed.ts`, B |
| 2a | One person fills both sides, the price runs up to 300 times, the losing side leaves in parts | at most 6.1 % with a keeper that sends Ops 16, 21, 22, 23 within 27 slots; **26 % at 100 times and 98 % at 300 times if it leaves out Op 23**; 52 % at 100 times if the other three come 18 slots late as well | `orders-sides.ts` |
| 3 | Two seats of one person; the token's price is lifted just before each Op 22, so the thin seat stays open until it is broke | the loss buffer paid 0.45 % of the position's value: $8.95 for $2,000, $35.81 for $8,000. Opening the two seats cost $44 to $84 and $272, so an outsider loses. **Who owns the pool gets most of that cost back and can gain** | `closed-buffer.ts` |
| 4 | Two seats, the price falls 53 %, nobody closes anybody for all that time | the buffer paid $1.38. With a keeper that comes at every 8th price: nothing | `closed-rings.ts`, 1 to 3 |
| 5 | The same in a market where nobody else holds more than dust | **the market ends**, for $94 put in and $93 got back. The money is paid out, but the market is gone. With a keeper it goes on; without one also if others hold about $10 each | `closed-rings.ts`, 4 to 4e |

1, 2 and 2a are the limit of every pool whose token somebody can push: a pool can lose that again in the next run-up. `docs/pool-orders.md` says what it costs to push a price, and how often.

**6. If RiskController stops** (`closed-stopped.ts`): strangers can wind the market down, close every position and have every gain paid, in a calm market and after a fall of 65 %. The money then lies in the seats' own portfolios.
**It leaves them only when RiskController runs again**: the portfolio belongs to an address of that program. Whoever holds the key that upgrades it can therefore lock this money, or take it.

**7. Markets on a public price feed do not belong in a closed dex yet** (`closed-feed.ts`). On such a feed Op 22 leaves a thin seat alone if the pool does not hold the other side, and here nobody else can take it over. The seat was closed only when it was
broke, and the buffer paid $0.20.

## Old markets

A dex that was made open stays open. Markets in it keep the old limits: there two wallets can still take 95 to 98 % of a pool (`docs/pool-orders.md`). After the switch they get no new positions from the app and are wound down:

1. Close your position in the app while the market still has a price. This works as before.
2. When the prices stop, anybody can start the wind-down (Core Op 14) after the market's `maxStaleness`. Every position is then closed at the last price and its gain is paid.
3. Take your money out of your seat or portfolio. There is no deadline for this.
