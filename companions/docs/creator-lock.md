# The creator's lock

Programs: `Companions/PoolLock.lean`, and its calls in `RiskController.lean` (ops 0, 3, 5, 24 and every fill) and `PoolOrders.lean` (op 22). Client: `client/risk.ts` (`lockOf`, `lockEnded`, `notice`).
Proofs: `Companions/PoolLockVerify.lean`, `ci/check-lock-doors.lean`. Tests: `e2e/rw/creator-lock.ts` (`creator-lock.sh` runs its parts side by side), `e2e/rw/creator-lock-ways.ts` (the ways round it), `e2e/rw/creator-lock-old.ts` (pools made on the launch's own files that meet the update), `e2e/rw/creator-lock-seats.ts` (random markets with their terms at the limits).

A creator who starts a market of his own token puts the first money into its pool. Before this he could take it out again while the market ran, as soon as nobody held a position; only the site hid the button.

## The rules
1. Every pool that `InitRisk` makes on a market of a user (`maxMoveBps` 90) is **born locked**, and its end is "never". Pools from before and pools on a public feed have no lock and stay as they were, whatever their maker wrote into them ("Where it stands").
2. **`Notice`** (op 24, the creator signs) sets the end to 7 days from now by the chain's clock. Once, and it cannot be taken back. It needs no market: it works while people hold positions, in the wind-down, and when the market is deleted.
3. Before the end **nothing** leaves the pool by `LpWithdraw`: 1056, asked before the program looks at the market. That goes for gains and for money added later as well. The creator's part of the fees is paid out as ever.
4. From the end on **nobody opens** (1057: a new position, a larger one, a turn), and **anybody may close any seat** with op 22, as if its margin were too small, but without the liquidation fee: at the worse of the mark and the source's price, while the two are within 1 % of each other. **From a day after the end on it closes every seat that is worth a contract and that the pool can take over (op 23 first, where a side is too large), however far apart they are**, at the mark or up to 1 % worse, never further (`LAST_CALL`, 86,400 s of the chain's clock); and op 23, which needs a long and a short seat, then cuts a side down to half of the pool's money however far apart the two are, a call by no more than its two seats hold, so that the pool can take over the rest. On the first day, further apart, op 22 is what it is on any day. So while prices come that count (`FeedRelay.pushState`: fresh, and sure enough) the creator waits 7 days after the notice, up to a day more for seats of which mark and source are more than 1 % apart, and what the calls take, and somebody has to send them; without any the market winds down (below).
5. From the end on the creator takes the money out by the rules of before: no record open (1036), or the market wound down.
6. **One key.** On a market of a user `InitRisk` takes as `lpAuth` only the wallet that signs it (1028 for any other). So whoever can give notice is whoever gets the money.
7. **The market's terms cannot drain the pool** (982 from `InitRelay`, and without a relay no price): no funding, or funding with no base rate, at most 5 per 10,000 in 8 hours and a decay of 1 to 3,600 slots (every new price takes that part of the premium away that its wait is of the decay: after 3,600 slots with new prices and without new trades at most 37 % is left, and it goes on to nothing; while no price comes it stays as it is); and a least margin of at most 1,000 atoms, $0.001 in USDC. **What they let a trader who is closed lose has a limit too:** the liquidation fee is at most 1 % of the position, and the least margin has to be 10 %, which is all that a price far from the mark can take (below). `InitRisk` asks for everything that `InitRelay` asks of the market's terms, these and the older ones (start margin, least margin, step, staleness; 982 as well), so that no pool is locked on a market that an older relay took. Only the feed's limit on open interest is asked by the relay alone.

**Before a pool's end, on the first day after it while mark and source are more than 1 % apart, and always without a notice,** op 22 closes a seat that is under its margin at the mark less the liquidation fee, or at the source's price if that is worse. (On the first day, while the two are within 1 %, it takes no fee from anybody: rule 4. From a day after it on a seat under its margin goes like every other, at most 1 % from the mark and without the fee; a loss that the source shows already and the mark not yet is then not taken from that seat beyond the 1 %, where before it came out of what the seat had left; who bears it says "What a close costs while the mark is behind".) What it costs goes to the pool, the creator's. Two things can take more than a bad price of the moment:
- **The fee.** Core bounds it only by the least margin: with one of 97 % it took a fee of 88 %, and a short of $990 that had lost 2.4 % kept $91.80 of $1,008.12.
- **The price itself.** Then a seat under Core's least margin *at the mark* is closed at once, at the source's price however far from the mark that is, and at most at what the seat has left. (A seat between that line and ours, a quarter of the way up to the opening margin, waits until the two are within 1 %.) So such a trader can lose **all that is left to him, which is less than the least margin**: at 10 % at most a tenth of the position (of one under a cent up to `minMm`, $0.001; on a side that was cut, a rounding more). With one of 97 % a short of $1,017 with $981 lost $508 to one price 50 % off, while the mark stood still.

Both were so before the lock, and are so on markets whose relay stands already. New ones have a fee of at most 1 % and a least margin of 10 % (`creator-lock-seats.ts`, TRAP and GAP). On devnet all 134 markets of users have 0.5 % and 10 % (read on 30 Dec), and our site lists no user's market with more than these two (`token-costs.ts` of percolator-launch at 845ee1c, tried). The opening margin stays free from 20 % on, so a market can have less leverage.

If the price is dead at the end, anybody starts Core's wind-down, as on any day.

### What a close costs while the mark is behind
From a day after the end on op 22 closes a seat at the mark or up to 1 % worse, and the token's price can be elsewhere then: after a jump, after a time without prices, or when a jump has gone again and the mark is on its way back (it goes at most a 1,500th a slot; after a pause it has the room of 25 slots at once, at 0.9 % a crank). Who is closed then leaves at that mark, or up to 1 % worse: a seat that wins by what lies between it and the token's price leaves without that, and a seat that loses by it does not pay it. A winning seat that nobody closes can leave with less too: the pool stands in the place of a losing one that was closed, and where the price has run further than the pool's stop lets the mark go, the winner who leaves then leaves at that stop (row 26; small closes move it on, row 19). Who has it or bears it instead says the table.

**The table is what we measured, case by case, and no bound.** All of it on the real programs in the local simulator, with Core's fee; the names are the rows of `e2e/rw/creator-lock.ts`. If nothing else is said: a pool of $10,000, a long and a short of $2,000 each (a fifth of the pool, as much as a side can open), with $4,000 behind each seat in rows 1 to 7, 10 to 12, 22 to 25 and 27 (in the others what the scene gives it), "that day" is the one that begins 86,400 s after the end, and a day of waiting is 216,000 slots, as in `pool-orders.md`; days and minutes are at 0.4 s a slot, and shorter where slots are. "Before" is the program without the rule of that day (b2caba49) with the same calls. "+" and "-" are what somebody has more or less at the end, with everything closed or, where the program of before closes nobody, with everything booked. "A pair" is one person with the long and the short: the price costs the two together nothing, a close can, up to 1 %.

| # | what happens | who closes, and when | with this program | before |
|---|---|---|---|---|
| | **Two sides, and the price runs while no price comes for 4,400 slots** | | | |
| 1 | the price runs 5, 10, 25, 50 % (TABLE, PAUSE) | the losing seat at the first price, the other when the mark is there | pool -$82, -$182, -$482, -$982 (25 % down: -$471, the mark was not quite there) | pool up to -$3: nobody goes at the first price |
| 2 | the same | both at the first price, in one transaction | pool +$18 each time | $0: nobody goes |
| 3 | 25 % (PAUSE) | the losing seat at the first price, the other 20 slots later | pool -$36 up, -$35 down | $0: nobody goes |
| 4 | 25 % (FIRST) | the winning seat at the first price, the losing one when the mark is there | pool +$498, the winner $0 instead of the run | pool up to -$3 |
| 5 | 25 %, one seat of $1,500 that loses, the pool is the other side (ALONE) | at the first price; or when the mark is there | pool +$15; or +$375 | pool $0; or +$375 |
| | **A pair, and the price jumps** | | | |
| 6 | 30 %, up or down (BOTH) | they close the losing seat at once; the other goes when the mark is there | person +$580, pool -$582 | person $0, pool up to -$3 |
| 7 | the price doubles (BOTH) | the same; the pool's stop for losses holds the mark at $185.30 | person +$1,686, pool -$1,688 | person $0, pool -$4 |
| 8 | it doubles, the same money in five pairs (BOTH) | the same | person +$1,686, pool -$1,688 | person $0, pool -$4 |
| 9 | a pair that has grown with the price to $4,680 a side, then a fall of 60 % (BOTH) | the same; the stop holds the mark | person +$1,659, pool -$1,663 | person $0, pool -$2 |
| 10 | it doubles (BOTH) | both at the first price, in one transaction | person -$20, pool +$18 | nobody goes |
| 11 | 15, 30 or 100 % (LATE) | somebody closes everybody 12 slots after the losing seat has gone | person +$3, pool -$5 each time | nobody goes |
| 12 | 5 or 9 %; 12 % (BOTH) | the losing seat by an order of its own at the token's price | person $0, pool -$2; 12 % is refused (130): further than 10 % from the mark, with the opening margin of 20 % and a pool that does not hold the other side of all of it | the same |
| | **A pair whose losing seat has little margin** (MARGIN; op 22 for that seat at each look) | | | |
| 13 | $568 on $2,000, no notice or the first day after the end: +30 %; it doubles | the losing seat goes on the way, when it is under the line, for what it has; the other leaves later, as a winner over the pool's stop (ops 21 and 16) or by an order of its own, on the first day also by op 22 where mark and price are within 1 %; the pool's stop can hold the mark short of the price | person +$32, pool -$34; +$1,432, -$1,434 | the same |
| 14 | the same seat, on that day | the losing seat goes at once | person +$580, pool -$582; +$1,686, -$1,688 | as row 13 |
| 15 | $328 on $2,240, no notice or the first day | as row 13 | person +$344, pool -$346; +$1,517, -$1,519 | the same |
| 16 | the same seat, on that day | as row 14 | person +$650, pool -$652; +$1,663, -$1,665 | as row 15 |
| | **A pair, and nobody closes the winning seat for days** (SLOW) | | | |
| 17 | $4,680 a side, the price falls to a twentieth; the owner of the winning seat closes 0.001 of its 18 tokens every 10,800 slots | the losing seat at once, the other after 5 days | **pool -16.5 % after 12 minutes, -23.1 % after a day, -43.6 % after five** | pool $0 |
| 18 | the same without those small orders | the other after 2 days | pool -16.5 % after 12 minutes and after 2 days: the mark stands | pool $0 |
| 19 | $1,900 a side, the price goes to six times; twelve seats of $2 on the losing side are closed one by one in about a day | the losing seat at once, the winning one after that day | pool -$2,109 | pool +$109, what the twelve lose less fees |
| | **Somebody else's money: op 23** | | | |
| 20 | pool of $1,000, sides of $805, 25 % (PAIR) | op 23 at the first price: both seats are cut to half of the pool's money | $302 a side leaves; the run is worth $76 of it. The one that loses by the run pays $3 instead, the one that wins has $3 instead; pool $0 | no cut |
| 21 | pool of $1,000, sides of 1.9 tokens at $420, a fall of 30 %; one person has a long and a short of 0.95, two others the rest (THIRD) | that person has their long cut against the other short by op 23, $295 | person +$86, the other short $86 less than without the cut, pool $0 | no cut |
| | **The price is 30 % off for 300 slots, 2 minutes, and back again** (WICK, GONE) | | | |
| 22 | a seat that has lost by it, price down; up | it alone, while the mark is on its way back; the other side when the mark is back | the seat -$364; -$441; pool +$362; +$438 | nobody goes on the way back; pool -$2 |
| 23 | the same, up | both seats at one look | the seat that lost -$441, the other +$416, pool +$22 | nobody goes |
| 24 | a seat, or a pair, that has won by it, up | the winning seat while the mark is on its way back | the winner +$416, pool -$416; a pair: -$419 | winner $0, pool up to -$2 |
| 25 | the same | the winning seat by an order of its own, sent while the source still shows the jump; it fills at the mark of that moment | the winner +$441, pool -$441; a pair: -$443 | the same |
| | **Two people who have nothing to do with each other, and one call** (HELD) | | | |
| 26 | $1,900 a side, with $12,000 behind the losing seat, the price goes to two, three or six times | the losing seat at once, by anybody, who needs no seat of their own; nobody closes the winning one, and it leaves by an order of its own when the mark stands, at $189.79 | **the winner +$1,706 each time**, the one that was closed -$19, pool -$1,689 | the winner +$1,900, +$3,800, +$9,500, the other the same less, pool -$4 to -$11 |
| | **A pair, the price 30 % down for 300 slots and back, then 30 % up and back** (TWICE) | | | |
| 27 | both jumps | each seat while the mark is on its way back from the jump by which it wins, by op 22; or by orders of its own as in row 25 | person +$764, pool -$766; +$805, -$806 | person $0, pool -$2; the same |

What follows from it:
- **Where the price has run and stays there, and the losing seat is closed while the winning one is not until the mark is there, the pool pays** (after a jump that has gone again it gains: row 22). A keeper has to be there when that day begins: every seat of such a pool, both sides in one transaction where they fit (7 seats, 8 with a lookup table), and where they do not, those first who win by the run. Rows 2, 10 and 11 are a pool with one; rows 1, 6 to 9, 14, 16 to 19 and 26 without. Row 26 is the case where the mark stands at the stop, short of the price, when the winner leaves: the winner has less than the run. A keeper does not change that for the better: it closes both seats at the mark of that moment, and the winner has what the mark has gone by then, at the first price nothing (tried in review for row 26; the pool's side of it is row 2).
- **What is new with this program** stands between the last two columns. Not all of it is: a pair whose losing seat has little margin takes the run, as far as the pool's stop lets the mark go, less what the losing seat has lost until it is closed, at most that margin, without it too, with no notice and on the first day (where the price runs slowly, the seat is closed before it has lost all of its margin, and the pair takes more: tried in review, no row here; rows 13 and 15, and so "before" in rows 8, 9, 17 to 19 and 26 is that of a losing seat with much margin); on that day less 1 % instead of less the margin (rows 14 and 16). And an order of one's own while the source shows a jump takes what the mark went on both (row 25).
- **How the stop is worn down:** the pool's book forgets a tenth of the pool's money a day (`pool-orders.md`), of losses that are written down: by a close against the pool, or by op 21 on a winning seat of a pool at its stop. Small closes on either side do that (rows 17 and 19); with neither the mark stood for the two days that were measured (row 18).
- **Whoever calls first chooses the moment.** In rows 4, 21 to 23 and 26 a trader bears it, in rows 1, 6 to 9, 24, 26 and 27 the pool. Nobody opens after the end, so what is closed does not come back. The notice gives 7 days to leave, and the day after them is without this rule. That is why it says to close before the date.
- A seat that pays for a cut by op 23 and would then lack Core's least margin for what is left of it is cut nearer to the mark, down to the mark itself, and not refused (SLIM: 3.6 % of its position left). One that owes more than it has already is refused by op 23 (107), and op 22 clears it (tried in review, no row here).
- If no price comes for `maxStaleness` slots, anybody can start the wind-down, which settles everybody at the last mark, as on any day.

## What the lock promises, and what not
It holds the **door**, not the **amount**. The program knows wallets, not people: a second wallet of the creator is a trader like any other, and wins what any other would win with the same trades.

| | from a pool of $10,000, in the 7 days |
|---|---|
| the creator withdraws | nothing |
| a trader while the price stands still | nothing (with the terms that were allowed before rule 7: $294.50, and it went on for ever) |
| a trader who does not know where the price goes | loses $24 a bet of $1,500 on average, right or wrong by 10, 25 or 50 % |
| one bet of $1,500 by somebody who does know | $126 at 10 %, $351 at 25 %, $726 at 50 % |
| somebody who knows every day's move for a week, and they are huge (+55 to +100 %, -40 to -50 % in turn) | **about half: 49.7 % is the most that we measured** |

That last one can be anybody who moves the token's price or knows it before others. For a small token its creator is the likeliest: he holds much of it. What moving the price costs is outside this program. The brake is the pool's loss book: no openings once a fifth is lost,
and it forgets a tenth of the pool a day (`pool-orders.md`). Calculated from that: at most about 62 % in 7 days if a fifth goes at once and a tenth each day after; no theorem says so. Tightening the book from the notice on would not help, since the same can be done before the notice.
A book that never forgets would shut every pool whose traders once won a fifth. So this stays a limit, and the site must say it.

**Only for markets of our Launcher.** Whoever makes a market by hand, straight in Core, has two ways round the promise, though the pool is locked:
- **A relay program of his own.** The controller asks for a relay of the right form that the market names, not for our program. Then he sets the price himself and can win everything.
- **A second pool**, on our relay too. `Crank` stops the price for the pool that its sender names, and with two pools that can be the other one: $10,000 became $534 in a quarter of an hour on a price that went up six times, with nobody closing winners. With a keeper that looks at this pool, or with `Crank` on it, it lost 16.6 %.

A market that our Launcher made with our relay has neither (it also takes a market whose price another program signs; the fourth check below leaves those out): its relay is ours, and its fees go to the address of its record, which names one creator, so it takes one pool (`e2e/rw/closed-onepool.ts`). So the site must show this promise only if all of this is so: a record of our Launcher names the market (its address and its number, `marketId`), `onePool(launcher, record, market)` of `client/risk.ts` says yes, the market is on our USDC dex, and the relay account that signs its price (`oracleAuth`) belongs to our relay program. `onePool` alone says only that there is one pool. In the site's source of today (percolator-launch 845ee1c, `addons/launcher/reads.ts:28-32`; read, not run) a user's market is listed only with a record of our Launcher, on our dex and with our relay; `onePool` has to be added. Our keeper's list for the order servers takes its markets from the same records (read, not run).

## What the site may say
> **The creator cannot withdraw this pool's money until 7 days after a public notice.** It can still get smaller, in a bad week by about half: traders win from it, and the creator may trade too, under another name. If somebody loses more than they have, the loss buffer pays, and after it the winners get less. The buffer is $X now; $Y of it can leave at any moment, the rest [the pool's own wait; planned: 18 to 30 minutes] after its owner asks. After a notice, close before the date shown: from then on anybody can close you, while your margin is enough at up to 1 % from the market's price (up to 10 % if the pool is at its stop, as on any day). The market's price can still stand where a short jump left it, and it can stay behind the token's price when that has run far: after that date a win may not be paid in full. A position that falls under its margin can be closed before that date too, for a fee of 0.5 % (the site puts in the market's own fee, `liqFeeBps`) or at the token's price of that moment, if that is worse for you: you can lose all that is left of your margin, at most a tenth of the position. (From a day after the date shown on there is no such fee, and that close too is at most 1 % from the market's price.)

Not promised: that the pool does not get smaller, that the buffer stays, that a winner is always paid in full. And whoever holds the program's upgrade key can undo the lock, until the delay on upgrades is longer than 7 days.

## Where it stands
In the 32 bytes of the report key (200 to 231 of the pool's account), which such a pool does not have (op 3 answers 1028 there): the end at 200 (seconds, `u64`; all ones: never), zero at 208, a mark of 16 bytes at 216. **And one bit in byte 6** (`LOCK_BIT`, 128), above the cap of the attested tier, whose own values are 0 to 3. Both have to be there. The account keeps its size.

The mark alone would be no proof: the launch's controller stores any 32 bytes as the report key of a pool on a public feed. Until 30 Dec this program took them for a lock (council, F1): whoever prepared such a pool before the update had it locked from the update on, with an end that he chose, and $19,000 of somebody else stayed in for good. The bit he cannot write: `InitRisk` refuses a cap over 3 (1023), the launch's and today's, and nothing else writes that byte. So a lock counts only where this program made it.
Everybody who reads the account has to ask for both, as `lockOf` does. A new pool with a report key that ends in the mark is refused as well (1023).

Who is the creator? The pool's address is made of its market and the wallet that ran `InitRisk`, so op 24 checks the signer against the address. On these markets `lpAuth` is the same wallet (rule 6). Until 30 Dec it could be another: a lost first key then locked the money of the second for ever, and the first could end the market of the second alone. So an account that a program signs for
(a vault, a multisig) can be `lpAuth` only if that program itself sends `InitRisk`, and later `Notice` and the withdrawal; we have not tried it. If several people are to decide, the multisig has to be **the creator**, from the launch on.

| code | |
|---|---|
| 1056 | `LpWithdraw`: the pool is locked and its end has not come |
| 1057 | an order that opens, after the end |
| 1058 | `Notice`: this pool has no lock, or notice was given before |
| 1028 | `Notice` from somebody else; `Report` on a locked pool; `InitRisk` on a market of a user with another `lpAuth` than its signer |
| 982 | `InitRelay` and `InitRisk`: the market's terms, rule 7 among them |

The numbers belong to this program: others use some of them for other things (`update-1.md`).

## When the creator leaves
**After a notice** the market does not end by itself: when the creator has taken the pool's money it is empty and still active. Nobody can open in it any more, so no new fees come. The best order, and what happens otherwise:

1. Close the last seats (op 22, the keeper's list below). If fees wait, `Distribute` goes in front, in the same transaction: a seat that is broke can be among them, and the buffer pays its debt (`ending-a-market.md`, "Who gains and who loses"). If fees wait after the last close, send `Distribute` once more, in a transaction of its own. (Behind a close in the same transaction it would stop that close when nothing waits: 909.)
2. **`Distribute`, then op 5**, best in one transaction. The other way round the creator loses nothing: the pool's part of the fees comes into the empty pool, and op 5 pays it with a second call. **The stakers of the buffer can lose their part of these last fees:** a large stake that comes in just before the payout shares in it, as in every running market, but here without any risk, because no loss can come any more. It gets at most the 16 % of what waits at that moment. Our helper looks every 20 seconds, or less often if its node allows fewer requests, and pays out a market from $1 of fees on ($5 if the creator has no token account; not at all while he has given it away, see `buffer-end.md`). So while it runs, about $0.16 to $0.80 waits for the stakers in such a market; that is what we do and no bound: while it stands still, or after one large trade, more waits, and the program sets no limit. For an ended pool the keeper has to pay out in the transaction of the last op 22, whatever the amount (not built yet).
3. **Stop posting its price.** The pushers and the keeper have to leave out a market whose pool has ended and has no record open (not built yet). After `maxStaleness` anybody starts the wind-down and resolves it at once, for no position is left.
4. The stakers of the buffer take their money. While the market is active a request pays at most what the shares were worth when it was made, with their part of the fees that waited then: who asked before the last fees came waits for step 3, where that limit is gone, or asks again. A stake that comes into the empty market can leave as always; the site should not offer it.
5. If the market never had a stake or a gift it can be deleted. After one, what belongs to nobody stays in the buffer and keeps the account open (119), as in every market: a gift without a stake whole; after a stake the part of the 1,000 locked shares, a tenth of a cent at first, more after fees and gifts, less after losses. Only a buffer that a loss has emptied does not stand in the way.

If its feed serves another market too, prices go on, and whoever keeps cranking the empty one can hold up steps 3 to 5, at his own cost. No money is held by it: the creator has left, and a staker who asks again gets his full part.

**The market ends before any notice** (its price died): it winds down and resolves as every market does, the traders and the stakers take their money, and `Distribute` pays the pool's part of the fees into the pool. The pool stays locked: 1056 until the creator gives notice and 7 days have passed. Notice works in every state, so the site should offer it at once.

(`e2e/rw/creator-lock-ways.ts`, AFTER and RESOLVED.)

## What it costs
Units of the whole transaction, the smallest of 12 pools (`e2e/rw/creator-lock-cu.ts`; the search for a random address costs 1,500 a try and hides anything smaller in op 0):

| | before | with the lock |
|---|---|---|
| op 0 (once for a market) | 14,630 | 14,761 (+131) |
| fill that opens | 16,047 | 16,261 (+214) |
| fill that makes a position larger | 19,564 | 19,778 (+214) |
| fill that closes | 17,286 | 17,286 |
| op 22, 1 healthy seat | 3,329 | 3,400 (+71) |
| op 22, 7 healthy seats | 12,977 | 13,180 (+203) |
| op 5, pays | 6,295 | 6,508 (+213) |
| op 5, refused before the end | | 3,570 |
| op 24 | | 2,135 |
| op 22 after the end, closes 1 seat / 6 seats | | 12,689 / 66,953 |

## What must change around it
**Site.** Show the lock and the countdown from `lockOf(account)`; a button "Give notice" for the creator, with the date and "cannot be taken back"; "Take money out" only when `lockEnded` and no record is open; no opening from the end on (the program answers 1057). Use the chain's clock, not the browser's. On a user's market a pool with `lockOf` = null is an older one: say so, do not show the promise there. (A pool on a public feed never has a lock.) Nor where one of the four checks above fails (record, `onePool`, dex, relay). The sentence about the loss buffer holds where `bufferAuth` is the address of our InsuranceModule's pool for this market.
**SDK.** `lockOf`, `lockEnded`, `notice`, the codes above. `parseRiskCfg(..).riskKey` is empty for a locked pool, as for every user's pool before.
**Keeper.** From the end on, until no record is open: Core's op 10 (Refresh) on every seat and then on the pool, which pays the pool what the losers owe it; op 23 while a side is worth more than half of the pool; op 22 for **every** seat of the pool and not only for the thin ones, a look every 5 seconds or faster (from a day after the end on, first those on the side that the source's price favours). `Distribute` in the transaction of the last one.
A seat whose units are worth no contract any more is skipped by op 22: Core's op 10 and op 13 (ClearDeadLeg) clear it, and our op 6 (SyncRec) then its record. The pool itself can be left with such a leg after the last op 22, with $0.001 of its money locked: anybody's op 13 on the pool frees it, then op 5 pays the rest. A pool that is left with less than the least margin of a position ($0.001) cannot take over the last seats: somebody pays 1,200 atoms into it (Core's op 6), then op 22 goes on, and the money comes out again with the rest. Nobody has to run it: the creator can send all of it.
**App and launch tools.** They send these terms already (5, 3,600, no base rate, $0.001, a liquidation fee of 0.5 %, a least margin of 10 %; `lpAuth` is the creator). Of the 134 markets of users on devnet on 30 Dec none has a base rate, a limit over 5 or a larger least margin, and all 127 pools have one key. 92 of them have funding that does not fade, at 5: they run on, but a new one like that is refused.
**Order servers.** Refuse an order that opens once `lockEnded(account, the chain's clock)`, before signing (#133, not in this draft). The program refuses it as well (1057), but then the server has paid for it, and must not count it against other wallets or other markets.

**Putting the program back.** If the RiskController from before the lock is put back while the site stays, the site again keeps the creator's opening stake back while the market is open. Once a closing date has passed it does so only while a position is open. The site goes back with the program.

## Markets that run already
**They cannot be locked.** An older pool has no bit in byte 6, and `InitRisk` works once for a market and a creator. Changing the program leaves such a pool as it is: the creator can take money out as before, and the site must not show the promise there. Whoever wants the lock starts a new market, after this program is live. So the program should be in place before the first market with real money.
No account changes its size, and a relay that exists is not checked again, so running markets go on. **The order of the upgrades, the room that the program accounts need, and what cannot be taken back: `update-1.md`.**

## What is proved
About the compiled functions, for every input, in `Companions/PoolLockVerify.lean` (standard axioms only):

| | theorem |
|---|---|
| Op 0 ends with the lock and "never" on a market of a user, and takes no report key that looks like a lock | `born_locked`: every step from the first state of the instruction to its last; `initLock_ok`, `initReportKey_ok` |
| Op 0 succeeds on a market of a user only if the `lpAuth` it is given is the wallet that signs it, and only with the terms that `InitRelay` asks for, rule 7 among them | `userPool_ok`, in `born_locked` |
| `InitRelay`'s check of a market of a user passes only with no funding, or no base rate, at most 5 and a decay of 1 to 3,600 slots; a least margin of at most 1,000 atoms and of at most 10 % of the position, and a liquidation fee of at most 1 % | `userMarket_ok`, `userTerms_ok`, `userTermsU_iff` |
| A pool whose byte 6 is at most 3, as every older program left it, is not locked, whatever stands in its other bytes | `old_pool_free` |
| What the controller takes out of the byte as the cap of the attested tier (`capOfByte`) is the cap that was stored, with the bit or without | `cap_kept` |
| Op 24 succeeds only with the signature of the wallet in the pool's address, on a lock without an end; then the end is 604,800 s after the chain's clock and no other byte of any account has changed | `notice_ok` |
| Op 5 succeeds only without a lock or from the end on, whatever is passed as the market, in both of its branches | `nothing_leaves_before_the_end` |
| From the end on the check after a fill (`postFillGate`, which every fill against the pool passes; op 23 trades two seats with each other, and Core is told that both only close) succeeds only if the seat is flat, or on its side and not larger than what the program noted before the fill | `only_closes_after_the_end` |
| Before the end, and on a pool without a lock, op 22 is word for word the one of before | `closeOne_before`, `closeThin_before` |
| `dueNow`, which decides whether op 22 closes a seat without asking its margin, says no before the end; from 86,400 s after it on it says yes whatever mark and source are; in between it says yes only if they are within 1 %. That op 22 then closes the seat is tested, not proved | `endStage_ok`, `dueNow_ok`, `dueNow_last`, `dueNow_before` |
| Op 23's limit for a side is half of the pool's money from 86,400 s after the end on, wherever the source is; until then as before. That the pool then takes over whoever is left is tested (WIDE), not proved | `lastShare_ok` |
| The price of a close that only the end allows, and of every close by op 22 from a day after it on: at most 1 % from the mark, whatever the source's price is, and it takes no more than the seat has | `duePx_ok`, `duePx_near`, `duePx_pays_at_most` |
| Sums only, not about the compiled `carries`: margin and largest fee on half of the pool's money fit into it, if together they are no more than the position (Core's least margin in atoms and what an ADL adds are left out) | `half_is_carried` |
| Without a lock its checks do nothing | `lockGate_free`, `openEnded_free`, `pastEnd_free`, `endStage_free` |

By a script over the compiled definitions, not by a theorem (`ci/check-lock-doors.lean`, in CI): the pool signs a withdrawal from Core only in op 5; every trade against the pool passes the check after the fill; only ops 0 and 24 write to the 32 bytes, and only op 0 to the byte of the bit.

By tests only: that no older program writes more than 3 into byte 6 (`creator-lock-old.ts`, DIAL, on the launch's file, and its source: `InitRisk` alone writes the byte); and (`e2e/rw/creator-lock.ts`) that after op 22 the seat is flat and its record zero, which is up to Core; that a market empties to the last atom (100 random ones, and pools of $1 to $20); that the wallet of rule 6 is the one that op 5 asks for; that `InitRelay` makes the check of rule 7; that a trader who is closed far from the mark loses no more than the least margin (GAP, on a position of $1,197; for one under a cent and on a side that was cut the council's script CUT of 31 Dec: at most 9.994 % and $0.000995). With the check in the wrong place (op 5 only on a live market; the fill's check before the fill is split up) both the proofs and the tests fail.

Assumed: somebody sends the calls, a settlement (op 10) among them, our pushers go on posting prices that count, and Core never changes a market's terms.
