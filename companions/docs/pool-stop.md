# The stop: a pool that has lost too much takes no new positions

Files: `orders-server/loss.ts` (the rule, no network), `orders-server/server.ts` (`guard`, `shut`, `capOf`, `goOn`). Tests: `e2e/orders-loss-unit.ts`, `e2e/rw/orders-stop.ts`.

## Why

Alice puts $5,000 into a market on a token with $50,000 in its DEX pools. Bob opens a long, buys the token on the DEX until the price is 50 % higher, closes, opens a short, sells the token back, closes. The DEX keeps about $110 of that round trip; if Bob made the coin and most of the fee comes back to him, about $30. The program's own loss book forgets a tenth of the pool a day, so Bob can come back every day.

The stop does not prevent the first round. It ends the series.

## What is measured

The pool is treated like a fund: `idx` is what one dollar that was in the pool at the start is worth now. Only trading moves it.

| It moves `idx` | It does not |
|---|---|
| the pool's contracts x the move of Core's counters (price and funding) | the owner's deposits |
| what a fill paid the pool, at most 10 % of the contracts that changed hands | gifts by anybody |
| any other money that is missing | the owner's withdrawals |

- **What is a withdrawal:** the program lets the owner take money out only while its own records are empty, and it writes the slot of each fill into its loss book. Records empty and no fill since the state that the server knew: a withdrawal, however long nothing was heard. In doubt it is a loss, and the owner says go on. Open interest in Core is no sign: two wallets can trade there without the pool.
- All of it is read from the accounts of the pool and the market. Logs are not used: anybody can write a line into a transaction that names the pool.
- **Best** = the highest `idx` of the last 7 days, kept by the hour. A gain counts for nothing until the position is closed: not for the best, not for opening again, not for the room. Else a push and back would leave a high that never was money, or a push the other way would open a stopped pool. A loss counts at once, at the mark.
- **Time** is counted in slots, not by the machine's clock.
- **Younger than 7 days:** the best since the start. There is no grace time.
- **Fees of the creator** are paid beside the pool and are not in it.

## What it does

| Loss | Openings | Closing, reducing, taking money out |
|---|---|---|
| none to 10 % | a side may be worth 2 x what is left to the line, and never more than the feed's limit. The limit is signed into each fill and the program holds everybody to it | always |
| too little left for the smallest order (a pool that is too small for it without any loss is not stopped; the program refuses there) | refused, code `stop` | always |
| over 10 % | refused, code `stop`, with the loss in words | always |

It opens again by itself when the pool has won back to 8 % under its best. The best does not age while it is stopped; once open, the last 7 days count again. Otherwise the owner says go on.

Turning a position round is an opening: refused. Without the reduce-only flag a close passes as long as it does not cross zero.

## The owner says go on

The key in `lpAuth` signs a text (`goOnText`): the pool, the loss that was shown, the slot. The app shows it in My Markets. It moves no money and needs no transaction. From then on the loss is counted anew.

Refused: another key, another pool, a loss smaller than the real one by more than a point, a text signed before the loss, one that was used before, one from more than 50 slots ahead. For a market that is still open (the owner wants the larger size back) the text is good for 150 slots.

## Three servers

- Each measures for itself. A fill needs two signatures, so one server that is stopped alone holds nothing up, and one that is open alone fills nothing.
- Whoever hears the owner's word passes it on, and again to a server that comes back.
- **Memory:** a JSON file per pool in `stop.dir`, written with a rename, at once when it stops or opens and otherwise every 5 s. The state includes the best of each hour.
- **A server that was away:** what the counters did in between is worked out from the two states. If the pool had fills meanwhile, missing money counts as a loss. If it missed a stop and the owner's word, it takes the word when another server passes it on.
- **A lost file** can leave one server stopped alone, or open alone. Neither changes what fills; `stop` in the health answer shows it.
- After it such a server starts from the loss that the program's own book still remembers. The book forgets a tenth of the pool a day, so do not lose two of the three files.

## Settings

`stop: { dir, line: 0.1, back: 0.08, hours: 168, room: 2 }` in the server's configuration. Without it there is no rule; on mainnet (by genesis hash) the server does not start without it, and nowhere with a rule that makes no sense (0 < back < line < 1). Only for markets of users; a public feed has none.

## What it costs

330 runs on the real programs (25 Dec), 11 tokens, up to 7 days each, every run equal to a second calculation.

| | no rule | stop only (`room: 0`) | as built (`room: 2`) |
|---|---|---|---|
| a pusher (+50 % twice a day or +80 % once) took, share of the pool, before his DEX fees | 33 % | 14 % | 12 % |
| the pool's lowest point, worst run | 63 % | 83 % | 83 % |
| honest markets: openings kept / volume kept | 100 % | 87 % / 90 % | 86 % / 87 % |
| honest markets stopped at least once in the week | - | 19 of 55 | 18 of 55 |
| of these still shut at the end, waiting for the owner | - | 15 | 14 |

The honest markets that waited were all on new or jumpy tokens: a pool there loses a tenth without any pusher. A line at 15 % stops 8 of 55 and lets a pusher take 18 % (measured with an earlier version of the rule).

**What it costs to shut a market with it.** The loss has to be real: somebody must win a tenth of the pool. So the price is the DEX fee of the pushes less what they win.

| market | the coin's creator pushes (0.25 % of the DEX fee is lost) | anybody else (1 % is lost) |
|---|---|---|
| $1,000 in the pool, side limit 0.035 % of the token's DEX pools (`OF_CAP_SHARE` on mainnet) | costs them $38 to $1,937, median $314 | $435 to $8,026, median $1,544 |
| $1,000, side limit a tenth (devnet) | pays them on 6 to 8 of 11 tokens | pays on 4 of 11 with a push of 50 % |
| $5,000, side limit a tenth | pays them on 7 to 10 of 11 | pays on 6 to 8 of 11 |

With the size limit it always costs something, and each go-on makes them pay again. Without it the stop is not a new weapon: whoever could shut the market that way could also just take the money.

## What it does not do

- **A high that somebody makes.** When a pool holds a gain on paper, a pusher can turn it into money for the pool with a trade in and out; if the price then goes back, the pool is under that high though it has what it began with. It costs them the push and the spread, and the owner a signature.
- **The first loss.** It can pass the line by what the price moves between two looks, and by what positions opened before still win.
- **A patient pusher** who stays above the line takes up to about a tenth of the pool in 7 days and is never stopped. Only a size at which a push does not pay ends that (`OF_CAP_SHARE` in percolator-oracle-keeper).
- **An owner who always says go on** can lose a tenth each time.
- **The program** knows nothing of it. Whoever has two price keys can open past it.
- **Resting orders** (#89) take another way to a fill (`fire`). Whichever of the two is merged second must add the check there: `shut(m) && opens(...)`, and use `capOf(m)` for `m.cap` in the messages and signatures.
