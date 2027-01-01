# Ending a market and taking every coin out

For whoever runs a market of a user's token in our closed dex: its creator, the traders, the people who stake in its loss buffer. Programs of `ci/*.sha256` (Core 905cf265, controller b2caba49,
FeedRelay 8b6cb2c0, PushFeed f93d7ae6, Launcher 95602297, InsuranceModule 16eca38d), local simulator, test dollars, run of 1 Jan 2027. Every row comes from `e2e/rw/empty-all.ts`. With `RED=1` the rows that hold a coin which stays for ever are red there.

## What ends a market

- **No price for `maxStaleness` slots** (9,000 on a token market launched now): then anybody starts the wind-down (Core Op 14). Before that it is refused (105), also to the creator. A paused feed, a halted relay and price keys that are gone all lead here.
- **A debt larger than the buffer**: the close of a broke position (Core Op 12) ends the market by itself. So does Core's rule for a side on which almost nothing is left (`closed-dex.md`, row 5).
- **No button ends a market.** While a price lives and a seat is open, nobody can end it (105). The creator's pool is locked until seven days after his notice (controller Op 24; before that Op 5 is refused with 1056, also after the market has ended; `creator-lock.md`). After the seven days anybody may close any seat with Op 22, also one of 0.000001 contract (while mark and source are within 1 %, with no limit on that wait), and the creator takes the pool out while the price lives (with that seat open: 1036; section `locked`).

## The order that leaves the least behind

1. Stop the price, wait `maxStaleness` slots, send Core Op 14.
2. For every portfolio with a position, the pool's too: Op 12 if it is broke, else Op 10, then Op 13. Then Op 16, and Op 17 for each gain that is still owed. Anybody can send all of these; no owner is needed.
   **Close the broke ones at once, before a staker leaves.** Their debt is paid from the buffer, and a staker whose wait is over can leave first; a request never runs out. Then the winners bear it: with a debt of $186.50 the staker of $300
   got $300.00 and the winner $1,491.50, instead of $113.50 and $1,678.00 (`ahead`). Fees that `Distribute` brings into the buffer before the close help to pay the debt.
3. Launcher `Distribute`. Anybody can send it, and it belongs in front of every withdrawal of a stake: fees that still wait are no part of a share. In the test two stakers of $1 and $100 who took first got $1.00 and $100.00, and the buffer's $38.40 went to the creator's side (with fewer than 2,000 shares left the buffer gets nothing; `lastfees.unpaid`).
4. **Only now** the stakers take their money: ask (`RequestWithdraw`), wait, take, close the receipt. In a resolved market everybody gets their shares' part, also on a request that was made long before. Before that a request pays at most what it fixed.
5. The creator takes the pool's money out (controller Op 5), seven days or more after his notice (Op 24), which he can give at any time; seats take theirs (Op 13) and close (Op 19).
6. Core Op 26 deletes the market, if its buffer never got money.

## Who can empty each place

| place | who | how | what stays for ever, and why |
|---|---|---|---|
| a seat's money, a winner's gain, what a broke seat has left | the seat's wallet alone | Op 13, then Op 19. After the end no wish and no close by the pool holds it up for longer than its own time (at most 150 slots or 20 s, `pool-orders.md`) | nothing. If the owner never comes, it waits for them, also when the market is deleted or another one stands at its address |
| the creator's pool | the creator's key alone (`lpAuth`) | Op 24, seven days, then Op 5, once the market has ended or no seat has a position on record | nothing |
| gains the market still owes | anybody, into the winner's portfolio | Op 17 | nothing |
| fees: protocol, creator, liquidity | anybody, to the fixed receivers | `Distribute` | nothing |
| the buffer's part of the fees | as the stakes | as the stakes | **nothing, if the market is resolved before they take.** If everybody takes while it still runs, what came in after their requests stays: $38.40 of $240 of fees, all of the buffer's 16 % (`lastfees.running`). Cancelling and asking again before taking leaves $0.0014 (`lastfees.again`). A request counts the fees that wait when it is made, so asking before `Distribute` loses nothing (`askfirst`) |
| stakes in the loss buffer | each staker | ask, wait (1,500 slots here, the least that the Launcher takes), take, close the receipt | **$0.001 in each pool**: the first 1,000 shares belong to nobody, with their part of later gains |
| a gift to the insurance (Core Op 8) | nobody takes it back; it goes out with the fees | `Distribute` after Op 16 and the last Op 17 | nothing. After Op 16 it is refused (101) |
| a gift to the buffer (Core Op 24) | the stakers, by their shares | as the stakes | **all of it, if nobody has a stake,** also when it is given after Op 16 |
| coins sent straight to the dex's vault, or to the account through which `Distribute` pays | nobody | - | **all of them.** No instruction pays out what no record names |
| rent of a seat, its portfolio, a stake receipt | their owner | Op 19 of the controller, Op 3 of the insurance module | nothing |
| rent of the market account, 0.001421 SOL | anybody, to the creator | Core Op 26 | it stays if the buffer ever got money (119), so in every market with a stake |
| rent of the record (0.001030), relay (0.001236), feed (0.001813), buffer pool (0.000762), risk config (0.001545), the pool's portfolio (0.002657) | nobody | - | **0.009043 SOL a market.** No program has an instruction that closes them |
| rent of a seat's taker record, 0.000536 SOL; of the transit account, 0.000754 SOL | nobody | - | **0.000536 for each seat that was ever opened, 0.000754 a market** |

SOL amounts at 2,575 lamports a byte, 128 bytes on top.

## What was run

- Three ends (a fall, a rise, a debt larger than the buffer), each drained in random orders with steps left out: a seat got the same money to the atom in every order, and the vault held exactly what the records say (`orders`).
- Somebody never comes back: the creator, a winner, a loser, a seat with a wish, a staker. The others got the same money, and only that one's stayed; it was still there for them ten million slots later (`absent`).
- A stranger deletes the market while everybody's money is still in the portfolios, and a new market is made at its address: everybody took everything out, and the vault was empty (`delete`).
- Fees and stakes: asked before or after the fees came in, one stake that asked and one that did not, cancelled and asked again, taken before the end and before `Distribute`; every payout to the atom (`lastfees`, `askfirst`).
- A seat of 0.000001 contract against the creator's notice (`locked`).
- A market that never had a price (`half`); a paused feed, a halted relay, price keys removed (`stopped`); an own wish, a close by the pool, and both at once, open at the end (`wishes`).
- The set of the planned bounty, 130 in the pool, 50 in the buffer, one seat of 20, its end 9,000 slots after the last price: all of it came back at an unchanged price, up 30 % and down 30 %, but for $0.001 and the dollar of a seat that never came back (`bounty`).
- Random markets, each drained in two orders (`random`; how many fit into the time differs, 560 in the run of 1 Jan). A seat got the same in both, but for the case of step 2: the buffer was larger or smaller when a debt was closed.

**Not covered:** a program that is replaced or stopped, but for the controller (`closed-dex.md`, 6: the money waits until it runs again); BufferTranche, PositionCustody and LongTailVault, which the launch does not use; markets on
a Pyth feed; many seats at once. The page describes these files, not a promise about later ones.
