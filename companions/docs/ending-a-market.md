# Ending a market and taking every coin out

For whoever runs a market of a user's token in our closed dex: its creator, the traders, the people who stake in its loss buffer. Programs of `ci/*.sha256` (Core 905cf265, controller b2caba49,
FeedRelay 8b6cb2c0, PushFeed f93d7ae6, Launcher 95602297, InsuranceModule 16eca38d), local simulator, test dollars, run of 1 Jan 2027. Every row comes from `e2e/rw/empty-all.ts`. With `RED=1` the rows that hold a coin which stays for ever are red there; the rent of the transit account is only printed. Two kinds of steps have the same numbers: "Core Op" is an instruction of Core, "controller Op" one of the risk controller.

## What ends a market

- **No price for `maxStaleness` slots** (9,000 on a token market launched now): then anybody starts the wind-down (Core Op 14). Before that it is refused (105), also to the creator. A paused feed, a halted relay and price keys that are gone all lead here.
- **A debt as large as the buffer or larger**, so in a market without a stake or a gift every debt: the close of a broke position (Core Op 12) ends the market by itself. So does Core's rule for a side on which almost nothing is left (`closed-dex.md`, row 5).
- **No button ends a market.** While a price lives nobody can start the wind-down (105), with or without open seats. The creator's pool is locked until seven days after his notice (controller Op 24; before that Op 5 is refused with 1056, also after the market has ended; `creator-lock.md`). After the seven days anybody may close any seat with Op 22, also one of 0.000001 contract (while mark and source are within 1 %, with no limit on that wait), and the creator takes the pool out while the price lives (with that seat open: 1036; section `locked`).

## The order that leaves the least behind

This is for a market that is ended with its seats open. When only the creator leaves, `creator-lock.md` ("When the creator leaves") has the order.

1. **While the price still lives, tell the traders and let them close.** Every position that is open when the price stops is closed later at the last mark, and a position can hardly be closed by its owner after the last price (`pool-orders.md`). The mark follows
   the source in small steps: stop only when it has got there. In the test the source fell from $100 to $70 and the price stopped with the mark at $97.62: a seat with $900 and a long of 5 got $882.60. With the mark at $70 it got $744.50 (`before`).
2. **Close every broke position now, with Launcher `Distribute` in front in the same transaction.** A position is broke when it has lost more than the money behind it. The close is Core Op 12, for any portfolio; anybody can send both. `Distribute` puts the stakers' part of the fees that wait into the buffer (if its pool has 2,000 shares or more, see step 6), and the buffer pays the debt.
   One refusal stops the whole transaction. If it is `Distribute`'s (909: nothing waits; 908: the creator's fee account is closed or given away, name another token account of his), send the closes alone and do not wait. If it is a close's (122: no longer open, 116: not broke), leave that one out and send the rest again. If not all closes fit in, send the others directly after it. If nothing is broke, send `Distribute` alone.
   - *Why now:* a staker who leaves first leaves the debt to the stakers who stay, and then to the winners: with a debt of $186.50 the staker of $300 got $300.00 and the winner $1,491.50, instead of $113.50 and $1,678.00 (`ahead`, `before`; there he was the only staker).
   - *Why `Distribute` in front:* until the wind-down anybody can still stake, and fees that wait are shared by whoever has a stake when they are paid: a newcomer with as much as the buffer holds got half of the stakers' part, $19.20 of $38.40. Paid out first, he got none of it (`before`). After a debt there is less in the buffer, and the same new stake is a larger part of it (`payout`).
   - *Why in one transaction:* a staker who has asked and waited can take his money between the two, with his part of these fees and without the debt (`waited`).
3. **Send a look** (controller Op 21 with the pool's accounts alone) **and `Crank`.** If the pool held a part of the other side, the mark stands still after a close of step 2 until somebody looks; if traders held all of it, the mark goes on by itself (`stands`). While the pool is at its stop a look is not enough: the mark makes no step that would cost the pool more until the seats that win against it have been closed, which anybody may do (`pool-orders.md`; read in the source, no row). See once more that the mark is at the source before step 4.
4. Stop the price. **Look for broke positions once more at once,** and close them as in step 2: Core takes Op 12 until the last price is `maxStaleness` slots old, then not again before the wind-down (106). A stake can leave after 1,500 slots, and the market waits 9,000. Then send Core Op 14. If a close in step 2 or 4 has ended the market by itself (see above), neither the wait nor Op 14 is needed.
5. For every portfolio with a position, the pool's too: Core Op 12 if it is broke (with `Distribute` in front, as in step 2), else Core Op 10, then Core Op 13. Then Core Op 16, and Core Op 17 for each gain that is still owed. Anybody can send all of these; no owner is needed.
6. `Distribute` again if fees wait (with nothing to pay out it is refused, 909), in front of every withdrawal of a stake: fees that still wait are no part of a share. In the test two stakers of $1 and $100 who took first got $1.00 and $100.00, and the buffer's $38.40 went to the creator's side (with fewer than 2,000 shares left the buffer gets nothing; `lastfees.unpaid`).
7. Then the stakers take their money: ask (`RequestWithdraw`), wait, take, close the receipt (a part of less than one unit cannot be taken: `Forfeit`, then close). In a resolved market everybody gets their shares' part, also on a request that was made long before; before that a request pays at most what it fixed. No staker has to wait for this step:
   while a debt is not closed yet it is better for him to leave earlier, and worse for the stakers who stay and the winners. That is why steps 2 and 4 come first.
8. The creator takes the pool's money out (controller Op 5), seven days or more after his notice (controller Op 24). He can give it at any time, also when the market has ended, but he cannot take it back, and from its end on nobody can open in his pool. Seats take their money (controller Op 13) and close (controller Op 19).
9. Core Op 26 deletes the market, if its buffer is empty.

### Who gains and who loses by `Distribute` first

One staker, a winner, a broke seat with a debt of $186.50, and fees that wait, of which $39.28 are the stakers' part (`payout`, `bears`). The sums are the same with Core Op 12 and with controller Op 22, which closes a broke seat too and lets the buffer pay.

| the staker's money in the buffer | `Distribute`, then the close | the close, then `Distribute` | who gains by the second order |
|---|---|---|---|
| $190: more than the debt | staker $42.78, winner $1,678.00 | the same | nobody |
| $190, and somebody stakes $10 as soon as the first step is done | staker $42.78, winner $1,678.00 | staker **$13.68**, winner $1,678.00 | the new stake. Were it $100, the staker would keep $4.83 |
| $170: less than the debt, but with the fees more than it | staker **$22.78**, winner $1,678.00. The market goes on | staker $39.28, winner **$1,661.50**. The market has ended | the staker, $16.50 of the winner's |
| $100: with the fees still less than the debt | staker **$0.00**, winner $1,630.78 | staker $39.28, winner **$1,591.50** | the staker, $39.28 of the winner's |
| no stake | winner $1,491.50 | the same | nobody: these $39.28 go into the creator's pool |

After Core Op 14 the sums are the same, the market has ended in both orders, and nobody can stake any more (101).

**So the stakers lose by the order of this page when all debts together are larger than the buffer without these fees: at most their part of the fees that wait. The winners get it.** We choose it all the same. The buffer is there to pay debts before the winners do, these fees were earned before the debt was booked, and a `Distribute` a minute earlier would have put them there. In the other order they keep them in this case, because the close ends the market and nobody can stake any more. But when the debt is smaller than the buffer, the other order lets a new stake take most of them, and nobody is helped by it.

**What the order does not do.** No program holds anybody to it: anybody can send either step, and what lands first decides. A stake that is already there when `Distribute` comes has its part of the fees and of the debt: $10 that came just before it lost $7.36 when the debt was $186.50, and gained $0.89 when it was $21.50. Against a newcomer it helps that little waits: send `Distribute` often, not only at the end.

## Who can empty each place

| place | who | how | what stays for ever, and why |
|---|---|---|---|
| a seat's money, a winner's gain, what a broke seat has left | the seat's wallet alone | controller Op 13, then Op 19. After the end no wish and no close by the pool holds it up for longer than its own time (at most 150 slots or 20 s, `pool-orders.md`) | nothing. If the owner never comes, it waits for them, also when the market is deleted or another one stands at its address |
| the creator's pool | the creator's key alone (`lpAuth`) | controller Op 24, seven days, then Op 5, once the market has ended or no seat has a position on record | nothing |
| gains the market still owes | anybody, into the winner's portfolio | Core Op 17 | nothing |
| fees: protocol, creator, liquidity | anybody, to the fixed receivers | `Distribute` | nothing |
| the buffer's part of the fees | as the stakes | as the stakes | **nothing, if the market is resolved before they take.** If everybody takes while it still runs, what came in after their requests stays: $38.40 of $240 of fees, all of the buffer's 16 % (`lastfees.running`). Cancelling and asking again before taking leaves $0.0014 (`lastfees.again`). A request counts the fees that wait when it is made, so asking before `Distribute` loses nothing (`askfirst`). A launcher config that keeps ([market-end.md](market-end.md)): what is kept after the end comes with Launcher `Leave`, and a take by the pool alone gets none of it |
| stakes in the loss buffer | each staker | ask, wait (1,500 slots here, the least that the Launcher takes), take, close the receipt. In a market of a config that keeps, take with Launcher `Leave` once it has ended ([market-end.md](market-end.md)) | **$0.001 in each pool** that had no gift before its first stake: the first 1,000 shares belong to nobody, with their part of later gains |
| a gift to the insurance (Core Op 8) | nobody takes it back; it goes out with the fees | `Distribute` after Core Op 16 and the last Core Op 17 | nothing. After Core Op 16 it is refused (101) |
| a gift to the buffer (Core Op 24) | the stakers, by their shares | as the stakes | **all of it, if nobody has a stake when it is given,** also after Core Op 16. A staker who comes later does not get it either |
| coins sent straight to the dex's vault, or to the account through which `Distribute` pays | nobody | - | **all of them.** No instruction pays out what no record names |
| rent of a seat, its portfolio, a stake receipt | their owner | Op 19 of the controller, Op 3 of the insurance module | nothing |
| rent of the market account, 0.001421 SOL | anybody, to the creator | Core Op 26 | it stays while the buffer holds anything (119), so after nearly every stake. Only a buffer that a debt has emptied lets the market go (`ahead`). A market of a config that keeps is never closed, and its rent stays ([market-end.md](market-end.md)) |
| rent of the record (0.001030), relay (0.001236), feed (0.001813), buffer pool (0.000762), risk config (0.001545), the pool's portfolio (0.002657) | nobody | - | **0.009043 SOL a market.** No program has an instruction that closes them; for the pool's portfolio Core has one, and the controller never signs it |
| rent of a seat's taker record, 0.000536 SOL; of the transit account, 0.000754 SOL | nobody | - | **0.000536 for each seat that was ever opened, 0.000754 a market** |

SOL amounts at 2,575 lamports a byte, 128 bytes on top.

## What was run

- Three ends (a fall, a rise, a debt larger than the buffer), each drained in random orders with steps left out: a seat got the same money to the atom in every order, and the vault held exactly what the records say (`orders`).
- Somebody never comes back: the creator, a winner, a loser, a seat with a wish, a staker. The others got the same money, and only that one's stayed; it was still there for them ten million slots later (`absent`).
- A stranger deletes the market while everybody's money is still in the portfolios, and a new market is made at its address: everybody took everything out, and the vault was empty (`delete`).
- Fees and stakes: asked before or after the fees came in, one stake that asked and one that did not, cancelled and asked again, taken before the end and before `Distribute`; every payout to the atom (`lastfees`, `askfirst`).
- A seat of 0.000001 contract against the creator's notice (`locked`).
- A market that never had a price (`half`); a paused feed, a halted relay, price keys removed (`stopped`); an own wish, a close by the pool, and both at once, open at the end (`wishes`).
- What the order above is for: a debt closed while the market waits or only after it, fees paid out before the end or after it, a mark that has not reached the source (`before`).
- `Distribute` and the close of broke seats in both orders, with a new stake (`payout`), with buffers of four sizes (`bears`), with a staker whose wait is over and with two broke seats (`waited`). `ORDER=close-first` runs the rows for the order above the other way round, `ORDER=apart` in two transactions: rows are red then. The mark after such a close (`stands`).
- A small market, 130 in the pool, 50 in the buffer, one seat of 20 with a long of 0.05 (and a stranger on the other side, with 20 and a short of 0.15), its end 9,000 slots after the last price. Nothing was stuck but $0.001 and the dollar of a seat that never came back. Who got how much goes by the price (`small`):

| the price | pool | buffer | the seat | together, of 200 |
|---|---|---|---|---|
| as it was | 130.23 | 50.00 | 19.95 | 200.18 |
| up 30 % | 133.23 | 50.00 | 21.45 | 204.68 |
| down 30 % | 127.23 | 50.00 | 18.45 | 195.68 |

- Random markets, each drained in two orders (`random`; as many as fit into the time, more than 200 in the run of 1 Jan). A seat got the same in both, but for the case of steps 2 and 4: the buffer was larger or smaller when a debt was closed.

**Not covered:** a program that is replaced or stopped, but for the controller (`closed-dex.md`, 6: the money waits until it runs again); BufferTranche, PositionCustody and LongTailVault, which the launch does not use; markets on
a Pyth feed; many seats at once. The page describes these files, not a promise about later ones.
