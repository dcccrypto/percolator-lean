# The stop: a pool that has lost too much takes no new positions

Files: `orders-server/loss.ts` (the rule, no network), `orders-server/server.ts` (`guard`, `shut`, `capOf`, `goOn`). Tests: `e2e/orders-loss-unit.ts`, `e2e/rw/orders-stop.ts`.

## Why

Alice puts $5,000 into a market on a token with $50,000 in its DEX pools. Bob opens a long, buys the token on the DEX until the price is 50 % higher, closes, opens a short, sells the token back, closes. The DEX fee of the round trip is about $30. The program's own loss book forgets a tenth of the pool a day, so Bob can come back every day.

The stop does not prevent the first round. It ends the series.

## What is measured

The pool is treated like a fund: `idx` is what one dollar that was in the pool at the start is worth now. Only trading moves it.

| It moves `idx` | It does not |
|---|---|
| the pool's contracts x the move of Core's counters (price and funding) | the owner's deposits |
| what a fill paid the pool, at most 10 % of the contracts that changed hands | gifts by anybody |
| money that is missing while somebody holds a position | the owner's withdrawals (the program allows them only while nobody holds one) |

- All of it is read from the pool's and the market's accounts. Logs are not used: anybody can write a line into a transaction that names the pool.
- **Best** = the highest `idx` of the last 7 days, kept by the hour. A gain counts only once the position is closed; a loss counts at once, at the mark. Else a push and back would leave a high that never was money.
- **Younger than 7 days:** the best since the start. There is no grace time.
- **Fees of the creator** are paid beside the pool and are not in it.

## What it does

| Loss | Openings | Closing, reducing, taking money out |
|---|---|---|
| none to 10 % | a side may be worth 2 x what is left to the line, and never more than the feed's limit. The limit is signed into each fill and the program holds everybody to it | always |
| too little left for the smallest order | refused, code `stop` | always |
| over 10 % | refused, code `stop`, with the loss in words | always |

It opens again by itself when the pool has won back to 8 % under its best. The best does not age while it is stopped. Otherwise the owner says go on.

Turning a position round is an opening: refused. Without the reduce-only flag a close passes as long as it does not cross zero.

## The owner says go on

The key in `lpAuth` signs a text (`goOnText`): the pool, the loss that was shown, the slot. The app shows it in My Markets. It moves no money and needs no transaction. From then on the loss is counted anew.

Refused: another key, another pool, a loss smaller than the real one by more than a point, a text signed before this stop began, one that was used before, one from more than 50 slots ahead. For a market that is still open (the owner wants the larger size back) the text is good for 150 slots.

## Three servers

- Each measures for itself. A fill needs two signatures, so one server that is stopped alone holds nothing up, and one that is open alone fills nothing.
- Whoever hears the owner's word passes it on, and again to a server that comes back.
- **Memory:** a JSON file per pool in `stop.dir`, written with a rename, at once when it stops or opens and otherwise every 5 s. The state includes the best of each hour.
- **A server that was away:** what the counters did in between is worked out from the two states. Money that is missing after 90 s of silence counts as a loss, also if it was the owner's withdrawal: then the owner says go on.
- **A lost file:** the loss that the program's own book still remembers. That one forgets a tenth of the pool a day, so do not lose two of the three files.

## Settings

`stop: { dir, line: 0.1, back: 0.08, hours: 168, room: 2 }` in the server's configuration. Without it there is no rule; on mainnet (by genesis hash) the server does not start without it. Only for markets of users; a public feed has none.

## What it costs

NUMBERS

## What it does not do

- **The first loss.** It can pass the line by what the price moves between two looks, and by what positions opened before still win.
- **A patient pusher** who stays above the line takes up to about a tenth of the pool in 7 days and is never stopped. Only a size at which a push does not pay ends that (`OF_CAP_SHARE` in percolator-oracle-keeper).
- **An owner who always says go on** can lose a tenth each time.
- **The program** knows nothing of it. Whoever has two price keys can open past it.
- **Resting orders** (#89) take another way to a fill (`fire`). Whichever of the two is merged second must add the check there: `shut(m) && opens(...)`, and use `capOf(m)` for `m.cap` in the messages and signatures.
