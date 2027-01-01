# Ending a market and taking every coin out

For whoever runs a market of a user's token in our closed dex: its creator, the traders, the people who stake in its loss buffer. Programs of `ci/*.sha256` (Core baf7946f, controller 6974447d,
FeedRelay 7047de28, PushFeed f93d7ae6, Launcher 3d3419e8, InsuranceModule 9c4d01fa), local simulator, test dollars. Every row comes from `e2e/rw/empty-all.ts`. With `RED=1` each coin that stays is a red row there.

## What ends a market

- **No price for `maxStaleness` slots** (4,500 on a user's market): then anybody starts the wind-down (Core Op 14). Before that it is refused (105), also to the creator. A paused feed, a halted relay and price keys that are gone all lead here.
- **A debt larger than the buffer**: the close of a broke position (Core Op 12) ends the market by itself. So does Core's rule for a side on which almost nothing is left (`closed-dex.md`, row 5).
- **There is no button for the creator.** While a price lives and one seat holds as little as 0.000001 contract, the creator cannot take the pool's money out (1036) and nobody can end the market (section `locked`).

## The order that leaves the least behind

1. Stop the price, wait `maxStaleness` slots, send Core Op 14.
2. For every portfolio with a position, the pool's too: Op 12 if it is broke, else Op 10, then Op 13. Then Op 16, and Op 17 for each gain that is still owed. Anybody can send all of these; no owner is needed.
   **Close the broke ones at once, before a staker leaves.** Their debt is paid from the buffer, and a staker whose wait is over can leave first; a request never runs out. Then the winners bear it: with a debt of $186.50 the staker of $300
   got $300.00 and the winner $1,491.50, instead of $113.50 and $1,678.00 (`ahead`). Fees that `Distribute` brings into the buffer before the close help to pay the debt.
3. Launcher `Distribute`. Anybody can send it.
4. **Only now** the stakers ask for their money (`RequestWithdraw`). Whoever asked earlier cancels and asks again. After the wait they take it and close the receipt.
5. The creator takes the pool's money out (controller Op 5); seats take theirs (Op 13) and close (Op 19).
6. Core Op 26 deletes the market, if its buffer never got money.

## Who can empty each place

| place | who | how | what stays for ever, and why |
|---|---|---|---|
| a seat's money, a winner's gain, what a broke seat has left | the seat's wallet alone | Op 13, then Op 19. After the end no wish and no close by the pool holds it up for longer than its own time (at most 150 slots or 20 s) | nothing. If the owner never comes, it waits for them, also when the market is deleted or another one stands at its address |
| the creator's pool | the creator's key alone (`lpAuth`) | Op 5, once the market has ended or no seat has a position on record | nothing |
| gains the market still owes | anybody, into the winner's portfolio | Op 17 | nothing |
| fees: protocol, creator, liquidity | anybody, to the fixed receivers | `Distribute` | nothing |
| the buffer's part of the fees | as the stakes | as the stakes | **what comes in after the last staker asked.** A request fixes the most that it pays. With $240 of fees after the last request $38.40 stayed, all of the buffer's 16 %. Asking after step 3, or cancelling and asking again, leaves $0.0014; one stake that has not asked gets it all. **It is the same in a running market:** fees that are earned but not yet paid out count as later ones, so `Distribute` belongs in front of every request (`askfirst`) |
| stakes in the loss buffer | each staker | ask, wait (1,500 slots here, 4,500 on devnet), take, close the receipt | **$0.001 in each pool**: the first 1,000 shares belong to nobody, with their part of later gains |
| a gift to the insurance (Core Op 8) | nobody takes it back; it goes out with the fees | `Distribute` after Op 16 and the last Op 17 | nothing. After Op 16 it is refused (101) |
| a gift to the buffer (Core Op 24) | the stakers, by their shares | as the stakes | **all of it, if nobody has a stake.** After Op 16 it is refused (101) |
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
- A market that never had a price (`half`); a paused feed, a halted relay, price keys removed (`stopped`); an own wish, a close by the pool, and both at once, open at the end (`wishes`).
- The set of the planned bounty, 130 in the pool, 50 in the buffer, one seat of 20, its end 9,000 slots after the last price: all of it came back at an unchanged price, up 30 % and down 30 %, but for $0.001 and the dollar of a seat that never came back (`bounty`).
- Random markets, each drained in two orders (`random`). A seat got the same in both, but for the case of step 2: the buffer was larger or smaller when a debt was closed.

**Not covered:** a program that is replaced or stopped, but for the controller (`closed-dex.md`, 6: the money waits until it runs again); BufferTranche, PositionCustody and LongTailVault, which the launch does not use; markets on
a Pyth feed; many seats at once. The page describes these files, not a promise about later ones.
