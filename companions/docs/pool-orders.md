# Pool orders: a fill at the first price made after the order

Program: `Companions/PoolOrders.lean` (ops 10 to 23 of the RiskController; every other op goes on to `RiskController.lean`). Client: `client/orders.ts`. Price
server: `orders-server/`. Proofs: `Companions/PoolOrdersVerify.lean`. Tests: `e2e/rw/orders.ts`, `e2e/rw/orders-fuzz.ts` (random life against a second model), `e2e/rw/orders-attack.ts` (random attacker
against the rules of the pool's loss), `e2e/orders-server-unit.ts`, `e2e/orders-server-fuzz.ts` (random trader and a bad server against the rule of the price), `e2e/speed/`.
A pool that `InitRisk` makes is of version 8 and trades only like this: op 1 answers 1040. Older pools keep op 1.

## Why
A pool that fills at the mark sells a price that is already old. A bot that reads the token's own market takes it: on 15 recorded thin tokens the best simple bot
won 23 % of a pool in 2.0 hours. Filled at the next price the same bots lose (numbers below).

## The two ways
**Fast.** The trader signs an order (96 bytes, Ed25519). Three price servers each wait for the first price made after the order reached them. One builds a
transaction with the order, its price and that of a second server; both sign the whole transaction. One transaction, one block. Nothing is written down before,
nothing is locked, nobody is fined.
**Without our servers: closing only.** `AskClose` writes the wish down. Anybody settles it (`SettleClose`): on a Pyth market at the one update that is the first of
its feed at least 12 s later (the chain's clock is up to 9.4 s behind, so less would be a price that is already known); on a market of our own pushers at a price that two of the pushers have posted at least 15 slots after the wish (a third, older post may count beside them), for 150 slots. After 20 s the trader may
drop it, free. One wish at a time; a new key ends it in its first 15 slots and after its 20 s. A wish for more than the pool has money to take is filled as far as that goes, and the rest stays asked for. Opening needs the servers.
If no price comes at all, Core's wind-down (after `maxStaleness`) is the last way out, as before. The same after a retired source, whose
mark stands for good: the price signers' prices still let out everybody whose other side the pool holds, at any distance from the mark; the rest leaves in the wind-down.
Once the mark is older than `maxStaleness` (4,500 slots) and the market still runs, Core takes a close at the mark, but none at a worse price (106). Anybody may start the wind-down then, and after that the same closes go.
A feed that asks three nodes needs longer: 2.1 s in the middle and 4.2 s at most (28 markets, measured by the feed's lane). A server gives an order up after 6 s (also when no other server is left to sign with), or after its last slot if that is sooner, and the trader hears
that it is dead. While one of the nodes is away and the two others do not say the same, the feed says two prices: a buyer pays the higher one, a seller gets the lower one.
A server that starts again refuses (`old`) every order up to the newest one that it has answered; it keeps that slot in a small file beside its settings (`<CFG>.slot`, or `memory` in them). And in any case every order whose first slot is less than 15 slots after its start (about 6 s): it does not know what it has signed before, and that can land for so long ("forgets"). The other two go on meanwhile.

## Price of a fill
Base = the worst for the trader of the two signed prices and the mark. A close of what was opened with the pool: base. Everything else: base x (1 + spread + crowd fee),
rounded against the trader; the crowd fee grows with the open interest of the side against the smaller of the pool's size and the cap, and the cap follows the
depth of the token's own pools. Core's trade fee comes on top. With dials whose spread and crowd fee together nearly reach the difference of the two margins, an opening can lie outside Core's band when
the price has run from the mark; Core refuses it then (130). Closes pay neither.

## What the program checks at a fill
| | code |
|---|---|
| the order's signature: instruction 0 is Ed25519, one signature, all in place, over these 96 bytes | 1043 |
| the signer is the wallet or one of four trading keys of the seat, not past its last slot | 1044 |
| the seat belongs to this pool and owns the portfolio; the order names this seat | 1041 |
| the number: the next one, or for a resting order a free one of the 64 of its window | 1045 |
| the order's last slot; the prices were seen at most 10 slots ago, not in the future, not before the order; the two servers signed at most 20 s ago by the chain's clock (slots do not count while the chain stands still) | 1046 |
| two different live keys of the pinned pusher set signed the transaction | 1047 |
| the two prices are within 0.50 % of each other | 1048 |
| an opening: both within 1 % of the mark | 1050 |
| a trigger: both prices have reached it | 1054 |
| reduce-only closes, never opens or turns | 1043 |
| the worst price of the order | 1049 |
| an opening: the market is not halted, its feed not paused, its Pyth source not retired, all as of this slot | 1034 |
| an opening: open interest of the market within the cap that the servers name and, on our own feeds, within the feed's own `capUsd` (`LowerCap` counts at once) | 1051 |
| no close is asked on chain | 1042 |
| the pool's own limits: size (on user markets by the loss book, below), leverage, lock | 1024, 1025, 1035 |

## Whoever can move the price
The price of a thin token follows whoever pays for it, and to the program a push looks like any other move. In review rw-programs-1224-r3 a script lifted a price by 25 % and let it fall
twelve times and took 50,000 down to 1,881 in 41 minutes. The next price does not help: the push is the next price. Nor does a cap by itself: in a constant-product pool a push pays as soon as
the position is worth more than 0.13 to 1 % of the depth, 60 to 550 dollars for a token with 50,000 of depth, and in a DEX pool of his own the push is free. After a move of 3 to 50 % the
recorded tokens gave back 0 to 15 % of it within ten minutes, so nobody pushes back in time either. What can be fixed is **how much there is to win**. So the pool of a user's market keeps a book
(`RiskController.bookLoss`):

- **Loss**: the pool's position x the move of the mark since the last look. Every fill looks first and writes down what the pool holds after it. **Core can make the pool's position smaller without us**: anybody may send its Op 12 for a broke seat, and that cuts the pool's contracts. The book then goes on with what it wrote down, and the mark waits, both ways, until somebody has looked ("When somebody goes past the controller", below). Money paid in or out does not enter this number.
  The stop below compares it with the money that the pool has now, though: somebody who pays into the pool before each look of the keeper puts the stop off. We found nobody who gains by it: the money stays in the pool and cost five to seven times what the seat won by it (160,000 paid into a pool of 50,000 kept a winner in until 66 % of the 50,000 was gone; known, for after the launch). A gain pays back a loss and never counts ahead. A tenth of the pool is forgotten a day, evenly, for all the time since the last look: after a loss of a fifth of what is left the market
  takes openings again after a day, after a half in four (`(loss / money - 10 %) / 10 %` days).
- **Size**: a side of the market may be worth `2 x (a tenth of the pool - loss)`: a fifth of the pool at first, nothing after a loss of a tenth. It counts all open interest of the side
  except the pool's own. The creator's dials cannot raise it.
- **Stop**: when more than a fifth of what is left is lost, or the pool's own position is worth more than half of its money, anybody may have the positions against the pool closed (op 21
  `CloseWinner`). They are filled at once, at the last price that the pushers agreed on or the mark, whichever is worse for them, but **never more than 10 % from the mark** (less where Core's band is narrower), and never further than the seat can pay, without a fee: such a close
  never makes the pool take contracts over, for which Core would charge its 0.1 %. The gain up to there is theirs; it only ends there. So somebody who pushes the token's price for the seconds of such a close can cost its owner
  up to 10 % of the position, not more. No lack of money of the seat or the pool refuses it. Two things can hold it up: a gain that Core still owes the seat, until those who owe it are settled (108, anybody may send Core's Refresh),
  and a mark that nobody has moved for `maxStaleness` slots, until the next Crank (106). An owner's own wish has no such end: they set a worst price themselves. What the market still owes the pool counts as its money here, so nobody makes a calm pool look poor by not settling it.
- **Two sides**: a pool with as many longs as shorts holds nothing and its book sees no loss, however far the price runs. When one side then leaves, the pool takes its place at the price of that moment, and a close has no limit of
  size. So when a side is worth more than **half of the pool's money**, anybody may have what is above closed against seats of the other side, as far as those hold contracts (op 23 `CloseTwo`), both only to close, in one Core trade without the pool and without a fee, at the source's
  price, no more than 1 % from the mark, and nearer to the mark where the seat that pays has less than that (a gain that nobody has paid yet does not count for it, and Core's Refresh is not needed before). A side opens at a fifth of the pool at most, so this begins when the price is at two and a half times what it was. A seat keeps the rest of its position, its order numbers and its wish.
  **While the mark is more than 1 % behind the source's price, only what is above all of the pool's money is closed**, not what is above half: near an old mark the seat that wins would hand the jump on that part to the one that loses,
  and the sender picks who they are. A side that was at half when the jump began reaches the whole only if the mark doubles in one go without ever catching up. Then what is above the whole is closed 1 % from a mark that is behind, and
  **the seat that wins loses the rest of the jump on that part**. The limit is needed: with no close at all while the mark is behind, one person who kept the price 8 % ahead up to 50 times grew both sides to 9.6 times the pool's money, and the buffer paid $2,263, or all of its $5,000 with a keeper 27 slots late (`closed-far.ts`; now 0).
  Whoever sends it names the seats: it ends that part of a position at that moment. With seats on one side only it does nothing: one long seat after a rise to four times the
  price was worth $39,206 against a pool of $20,776. That side stands against the pool itself, so the stop closes it. **For a keeper: op 23 before op 22.** An op 22 on a thin seat first puts all of its contracts on the pool,
  and op 23 can no longer pair them.

**A close by the pool ends by a fill, when the last slot in which it could be filled has passed** (150 slots after it began), or without a fill when nothing is left for it to close. Its owner cannot drop it, nor open anything
(`mayDrop_forced`, `forceGone_ok`, `mayFill_ok`). Money above the margin can still be taken out until then, also with a wish of the owner beside it, and op 21 uses no order number, so a close that is on its way still lands. The pool's own part is what it holds of the other side and what was opened here, so no rule for openings can refuse it (`forced_part`).
After a close whose time is over the owner can close, take money out and ask again at once; for an opening they first send one op 17 (1042 until then; it works at once, without a new wish), also when the pool is calm again.

**While a pool is at its stop, the mark waits** (`PoolOrders.markWaits`, asked by the relay's `Crank`). A step of the mark that would cost the pool more is not made. The feed goes on, and the other way the mark is free. It ends when the pool is no longer at its stop: when the seats that win against
it are closed, which anybody may do. So the pool is never further past its stop than the last step that the mark made, however late a keeper is. Nothing that the pool holds is too small for it.
*Why:* before, the mark went on while the closes were on their way, and whoever could hold up a close took more: 60 to 85 % of a pool in three rounds of the final review (26 Dec).

**One function says whether a price of the pushers counts** (`FeedRelay.pushState`): the relay moves the mark by it, and ops 16, 22 and 23 close by it, with the same age, 150 slots and 150 seconds. So there is no price that moves the mark and does not close (`the_mark_moves_only_on_a_price_that_closes`).

**The pool's close waits for nothing** (`askPrice_forced`). Op 16 may follow op 21 in the same transaction (21,395 CU, 557 bytes). From 151 slots after a close began a new one can begin, again without a wait. An owner's own wish does wait: 15 slots, and its price is at most 60 slots old.

**Ops 16, 21 and 23 with nothing to do land and change nothing**: a pool that is not at its stop, a seat that does not win against it, one that is marked already, while that close can still be filled (150 slots; after them op 21 marks it anew), or one that was closed by somebody else. So several seats fit in one transaction. **Two cases still refuse the whole of it, and an owner can bring them about:** a seat without a position that has just asked (1052), and one whose owner has closed the seat itself (1041). A caller then sends the seats one by one, as our keeper always does; the pool loses nothing meanwhile, the mark waits. A caller reads the seat afterwards to see what happened.

**The mark goes towards the price that the pushers agree on, and only an agreement of theirs pays for a move**: a 1500th for each slot since the last payment, 25 slots (1.7 %) at most, once. In any time the mark is paid for no more slots than went by, and 25 (proved: `window_pays`). What the mark does not use is lost when it has arrived. A wait changes nothing of this: the relay's `Crank` then writes nothing of the pace, so the first one after it is paid as after any quiet time, 25 slots' worth at most, in steps of 0.9 %. So one false price on which two pushers agree
moves the mark by 1.7 % at most, however long everybody is silent or disagrees afterwards, and a quiet time saves nothing up for the next jump. An agreement is as old as those who agree: its slot is that of the second newest of their posts (the `k`-th newest), and a post of a robot that does not agree, or of one alone beside older posts, renews neither price nor slot nor time (until 26 Dec the slot of every post counted: a third robot that went on with the truth made one false price move the mark by 5 to 9 %). The file before had both faults: 14 % by one false price, and $88.57 out of the loss buffer when a jump came after a quiet time and the keeper 150 slots later (review of 26 Dec; `closed-waits.ts`, "paid"; `mark-table.ts`).
(Until 26 Dec the slots were counted from post to post: after a pause an old agreement and a new one paid 25 each, 3.4 % in 6 slots, and the buffer up to $99 with a keeper 150 slots late.) With it a seat above its line is not broke within 130 slots, and not within 150 if every look closes the winners and then sends the relay's `Crank` before op 22: the mark then went 12.4 % at most, and the line is 12.5 %. If op 22 comes before that `Crank`, or while the mark still waits because winners are open, the rest of an earlier payment can come on top: 13.4 % in 150 slots were found, 14.3 % is what the rule allows. For a short of $6,027 just above its line the buffer paid nothing at 130 slots, $1.20 at 140 and $46.56 at 150, for one of $5,597 whose keeper had left the winners open $41.72 at 150 (reviews of 27 Dec). Another exception: a seat between 10 and 12.5 % that op 22 leaves alone, because the agreed price is better for it or more than 1 % from the mark. If the mark then goes against it and nobody sends op 22 again for long, the buffer pays: for a position of $6,000 at 10.2 % nothing after 105 slots (42 seconds), $44.50 after 135, $124.49 after 150.
A short with 1.6 times its position as money whose token runs to 40 times is closed 3 to 4 points of the position later than before, on average over 12 runs (single runs up to 20): it loses nearly all of it with either rule.
**What it costs:** the mark falls behind when the pushers agree less often than every 25 slots while the price moves: after 400 slots of silence and a price 30 % away it was still 5 % off after 300 slots, where the file of c40 had arrived. Our robots agree anew every 15 slots (median of 19 hours of 15 tokens; 99 % within 22; after a move of over 2 % in 36 seconds 15 % of the gaps are longer than 25).
**The relay's `Crank` has to come often too, with any rule, because Core moves a mark by at most 0.9 % in one step** (13 slots' worth): at 8 % in 150 slots the mark keeps up with a crank every 25 slots, is 6 % behind after 600 slots with one every 33, 14 to 16 % with one every 50, the same in this file and the three before it.
In a steady run of more than about 5 % in 36 seconds their averages are too far apart to agree; the mark stands until it slows down, and then follows at its speed.
It does not follow the feed's *limited* price while there are positions. That one goes on during the wait, so when the token had come back it was still far away: in a review of 26 Dec the mark rose for minutes, from 205 to 250, while all pushers agreed on 100, and an honest short lost 87 % of their money (`closed-waits.ts`, "back"; fixed the same day).

**What goes on while the mark waits:** op 22 and funding. A seat on the pool's own side that is under its line at the mark that stands can be closed by op 22, at the pushers' price, at most 10 % of the position from the mark, and the pool takes it over: at 11.6 % margin that took $586 of the $677 that were left. Funding goes on
at the market's rate, at the mark that stands, but it is only collected: the first `Crank` after the wait charges it, or one after 3,938 slots (16 minutes). Who is closed during the wait pays nothing for that time (at the app's 0.05 % in eight hours less than 0.002 % of the position).
*Until 27 Dec* a `Crank` in the wait charged it, or without a rate just told Core that the price is alive. Core takes one update a slot, so whoever cranked first in the slot of a look, the keeper itself too, kept the mark where it was; with an atom after each close for 42 minutes (a review of 27 Dec; `closed-waits.ts`, "funding").
**For a keeper: a look, ops 21 and 16 and the relay's `Crank` in one transaction, every time,** also when its last reading says that the pool holds nothing. In separate ones somebody can let an atom go between the close and the `Crank`, and that look moves nothing. A keeper that reads first, lands two slots later and sends `Crank` alone when it read "flat" can be held the same way by somebody who knows its rhythm.
Ops 21 and 16 leave out what has nothing to do, but a seat without a position that has just asked (1052) or that its owner has closed (1041) takes the `Crank` with it. Then send the look and `Crank` without that seat.
A person who holds the winning side and has their own thin seats closed that way during the wait gains next to nothing by it: in 36 pairs of runs, with and without, the pool lost at most 16.9 % in all, at most 0.33 points more than without, and the person got at most $165 more from a pool of $50,000 (`closed-takeover.ts`; no limit proved).

**Whoever is shut in by the wait can end it themselves**: ops 21 and 16 for the seats that win against the pool, then the relay's `Crank`, then their own close. No key or permission is needed for that. A winner that is itself broke at the mark that stands cannot be closed by op 21 (error 107): op 22 closes it, sent by anybody, and the buffer pays what is missing. If the buffer is too small for that, the market ends and everybody leaves by the wind-down (`closed-waits.ts`, "shut").

**It needs somebody who sends the closes, but the pool has no deadline any more.** What a pool lost to one person who chooses every post, knows each look of the keeper in advance and finds the pool at its stop with no price that may be used (`closed-looks.ts`):

| the keeper looks | the pool lost in all | the seat |
|---|---|---|
| every 1, 10, 25, 40, 50, 60 or 75 slots | 16.4 % | closed at the first look with a price that counts |
| at random, 5 to 75 slots apart | 16.4 % | the same |
| every 10 or 25 slots, and once not for 250 (60 s) | 16.7 % | closed after 185 to 485 slots; the book forgets a little meanwhile, and the mark makes one step more |
| every 76 or 90 slots | 16.7 % | **still open when the run ended: each look comes when the price is too old again, so the mark stands** |

Nobody closes at all: the pool lost 16.5 % after ten minutes (`closed-waits.ts`, "alone"). Its book forgets a tenth of its money a day, though, so without any close the mark creeps on, at most as fast as that.

**No piece is too small to wait for.** Until 27 Dec the mark went on while the pool held less than a 200th of its money. A review showed what that was worth: one person on both sides let the losing side go in pieces just below that size, one for each way of the price up or down, and took 32.6 % of a pool in 5.7 hours with nobody looking, 45 % in 11 hours, and 19 to 22 % with a look every 50 to 300 slots.
Now the mark waits for the last atom. The same runs (`closed-crumbs.ts`): 17.4 % with a look every 10 slots, 16.9 % every 50, 15.8 % every 150, 18.1 % every 300; with nobody 17.1 % after 5.7 hours with pieces of a 10,000th, and 19.6 % after 6.2 hours with pieces of half a hundredth (a review's run). Larger pieces take longer, because the mark goes on only as fast as the loss book forgets: 30.3 %, and that takes 31 hours. So what a pool loses after its stop is one step of the mark and a tenth of its money a day, however the positions are cut.
**Dust does not hold a market for long.** An atom costs the pool nothing, so the mark goes on with it as soon as the book has forgotten what the pool is past its stop: with one atom and nobody looking it stood 1,850 slots (7 minutes) once, and never again in 8 hours (a hundredth more past the stop takes 21,600 slots longer). **Nor does a person who lets a new atom go after each close:** the mark then stands from one look of the keeper to the next. Measured with a pool that stays past its stop for hours, both sides held by one person who sends a `Crank` in every slot (`closed-atoms.ts`, OVER=0.03, an hour each):

| the keeper looks | the price goes in 25 slots | longest stand | the mark behind the price, at most | an honest close was out of reach |
|---|---|---|---|---|
| every 10 slots | 0.5 % | 9 slots | 0.5 % | never |
| every 10 slots | 1.5 % | 19 slots | 1.7 % | never |
| every 13 slots | 1.5 % | 35 slots | 2.5 % | never |
| every 25 slots | 0.5 % | 44 slots | 0.7 % | never |
| every 25 slots | 1.5 % | 42 slots | 11.6 % (1.5 % without the person) | for 375 slots (90 s) at a stretch |
| every 50 slots | 0.2 or 0.5 % | 45 and 49 slots | 0.4 and 1.6 % | never |
| every 50 slots | 1.5 % | 67 slots | 13.4 % (1.5 % without the person) | for 405 slots (97 s) at a stretch |

In three hours in place of one (three pools): once 32 slots and 1.9 % with a look every 10; with one every 50 a close was out of reach for 480 slots (115 s) at a stretch. The other rows stay.

So a mark that is held this way goes one step of 0.9 % a look, and **a token that runs faster than 0.9 % from one look to the next gets away from it**, to a little more than 10 %, where no further atom can leave either. A keeper that looks every 13 slots or more often keeps the mark within 2.5 % of the price and every honest close within reach; with one every 10 it is 1.7 %.
It does not matter how the looks, the agreements and the person's cranks fall: in 180 ways out of step the longest stand was 19 slots, and the first two agreements after a wait of 3,000 slots move the mark by 26 to 28 slots' worth if the first comes within 4 slots of the wait's end (44 with one 5 and one 20 slots after it, 75 with 25 and 50: that is the time that went by), 12.1 % at most in any 150 slots (`closed-waits.ts`, "offsets" and "long-wait").
The pools lost nothing by it, no mark went more than 0.9 % in a slot, and the keeper sent three transactions a pool and look. **Nobody can open in all that time**, as in any pool past its stop.
*Until 27 Dec* a `Crank` during the wait used the pushers' agreement up. Whoever sent one between two looks and a new atom after each close held the mark for as long as the pool was past its stop, 43 minutes for half a point, with 2 seats and 0.02 SOL (a review of 27 Dec; `closed-waits.ts`, "held").

**When somebody goes past the controller.** The pool's account in Core belongs to our program, so nobody trades or takes money out of it without us. What Core lets anybody do can still change what the pool holds or has:

| Core op | what it does to the pool | what we do |
|---|---|---|
| 12, closes a seat that owes more than it has | takes contracts from the pool, up to all of them; the same if the pool itself owed more than it has | the pool holds less than at the last look: the mark waits |
| 13, clears units that are worth no contract | takes the units away; the market can then be empty, and an empty market's mark is free | the same, and `Crank` asks for the pool in an empty market too, once it has had positions |
| 15, takes over a position under Core's margin | nothing: in a closed dex no wallet has an account to do it with | - |
| 4, a new price | our relay alone sends it. The move of the mark is what the book counts. **Funding is not in the book:** at most 1 % of the position in eight hours by the market's terms, 0.05 % in our app | known, see below |
| 10, settles | moves a gain or a loss into the pool's money; the sum stays | - |
| 6, pays money in | the pool has more | not counted, else money could hide a loss |
| 14, 16, 17 | the market is over | no openings, no moves any more |

The loss up to a cut is in the book only when somebody looks. Until then the mark stands, so the look finds the whole loss, at the mark of the cut, however late it comes. **A look is op 21 with the pool's three accounts alone** (`look` in the client; anybody, no seat, no price), op 21 with any seat, and every fill. Until then the distance between the price and the mark does not stop the close of a seat that gains by the way the price has run since; one that loses by it is refused once the price is more than 10 % from the mark (130). Every such close is a look, but it is filled at the mark that stands. **A winner who wants the price sends a look and `Crank` in each slot until the mark has arrived there, and then the close; one look is not enough,** because the mark goes at its own speed. 29 contracts, 20 % up since the cut: against a close at once, one look and `Crank` brought $19, 60 of them $104 and 300 of them (72 s) all of the $417 (`closed-cuts.ts`, "late"). With a keeper the mark stands only until its next look. Openings go on while the price is within 1 % of the mark.
*Until 27 Dec* the book reckoned with what was left. Somebody bought, let the price rise, took the money out, let the price fall until the seat was broke, closed it in Core, and began again: 49 % of a pool in 42 minutes with nobody or with a look every 300 slots, 40 % with one every 200 (a review of 27 Dec). Now the review's runs take 8.4 % in 43 minutes with a look every 200 slots, 8.6 % in 61 with one every 300 and 8.5 % with nobody, where it ended after one round; ours, five rounds each, the later ones smaller, 6.3 to 7.8 % (`closed-cuts.ts`, "rounds"). One loss, not one a round.
**Can a stranger hold the mark with it, cut after cut? Yes, against a keeper that comes every 25 slots or more seldom and leaves broke seats open.** Each cut takes one seat of their own that is broke. A seat can be tiny: 60 of them held $2.40 in all, besides the rent. One is closed in Core after each look, so the mark goes one step of Core (0.9 %) a look, also when the pool is calm (`closed-cuts.ts`, "hold"; a review of 27 Dec):

| the keeper sends | how far the mark was behind | how long at a stretch by more than 10 %, when the close of a trader who loses by it is refused (130) |
|---|---|---|
| the look and `Crank` every 25 slots, no op 22; 60 seats, a run of 900 slots | 19.9 % | 450 slots (108 s) |
| **the same with 150 seats ($6.00 in all), a run of 2,600 slots** | **47.1 %** | **2,150 slots (8 min 36 s), and still so at the end of the run** |
| the look and `Crank` every 50 slots, no op 22 (the review's runs) | 12 to 32 % | up to 935 slots (3 min 44 s) |
| every 25 or 50 slots, and **op 22 for every seat that is due**; 60 and 150 seats, 900 and 2,600 slots | 1.3 to 1.5 % (3.1 % in the review's runs) | 0 |
| the look and `Crank` every 13 slots, no op 22 | 1.3 % | 0 |

**Without op 22 for all, these are the ends of runs and not limits:** the mark falls behind for as long as the price runs one way and the tiny seats last. In the longest run an honest trader with 40 contracts was still shut in at its end, and the price had cost them $1,625 since they first asked (the review).
Op 22 for some of them is not enough: with 300 such seats and two transactions of op 22 a look (16 seats) the mark was 11 to 32 % behind. The trader who is refused can end it, but not at once: a look and `Crank` in every slot, in one transaction, moves the mark at its own speed ("again"); in the review that took 217 slots (52 s) and the price cost $288 meanwhile. The pool pays nothing for it, the buffer a few dollars for the tiny seats. With `Crank` alone the mark stands until somebody looks.
**One rounding.** A side that Core has cut has more units than contracts, and a unit can be worth less than a contract. The wait, the book and the closes ask one function what the pool holds (`poolHas`), rounded down. *Until 27 Dec* the wait rounded up and the closes down: one atom on a cut side held the mark for 3,464 slots (14 minutes), and no op could close it (`closed-cuts.ts`, "dust"). If the pool holds a contract and every seat against it is worth less than one, ops 16, 21 and 22 land and close nothing, and the mark stands until Core's Op 13 has cleared those seats, sent by anybody. **A keeper that finds a seat with units that are worth no contract sends Op 10 and Op 13 for it, also when it wins.** Only atoms are left in the market then (fewer than there are such seats), so nobody is shut in with a position; but nobody can open. (`closed-cuts.ts`, "nobody-to-close"; an outside check found 3,000 of 3,000 slots without Op 13 and 24 with it.)
**A pool of the program before this one** has not written down what it held. Until its first fill a cut is not seen (a check found one of $2,200 on a pool of $50,000), and a look alone does not write it. So right after an upgrade one small order is filled in every pool that has a position; new pools need nothing (`closed-cuts.ts`, "older").

**Can somebody make the mark stand on purpose? Yes, for as long as the closes take.** They must bring the pool to its stop, so the token's price has to run, and pay for the openings and the rent of the seats. A pool of 50,000, the price goes to four times, many small winners (`closed-freeze.ts`):

| seats that win | who closes them | the mark stands |
|---|---|---|
| 40 | a keeper, 9 closes a look, a look every 13 slots | 31 slots (7 s) at a time, 81 in all |
| 100 | the same | 83 slots (20 s) |
| 300 | the same | 312 slots (75 s) |
| 200 and 300, the script of a review with a keeper of its own (measured before 27 Dec) | the seats' rent that is not paid back: 0.11 and 0.16 SOL | **299 and 442 to 467 slots (72 and up to 112 s)** |
| 100 | a keeper that does 3 closes a look | 278 slots (67 s) |
| 40 | no keeper, one trader who sends a transaction a slot | 19 slots (5 s) |

The pool lost 16.3 to 16.8 % each time. **Who pays are the traders on the losing side:** as long as the price is more than 10 % from the mark their close is refused (130), as after any jump, and nobody can open. With 300 seats an honest short could not close for 680 slots (about 163 s), the wait and the way of the mark after it together. When the token comes back during the wait, the mark goes back at once and their close is taken as soon as the price is within 10 % of it.
If one person controls every post and nobody looks within 75 slots after an agreement, the mark stands for as long as that goes on; the wind-down (4,500 slots without a price) and the registrar's halt are the ways out then.

**A keeper of thin seats still has a deadline:** op 22 has about 190 slots in a crash, from the line of a seat to the end of its money.

**What it gives away.** The pool's close goes at a price that is known, so whoever knows more than the pushers can choose its moment. That is possible once for a position, because at the stop nobody can open against the pool (`no_opening_at_the_stop`), and only until the keeper's next look:
What we measured (`closed-moment.ts`):
- The token has fallen by 10 or 30 % and the pushers have not posted it: the winner has the pool close them at the old mark. The pool misses 3.6 to 4.0 % of its money that it would have won back. It never loses more than the mark showed at the stop.
- The token has risen: the winner gets the mark, now and later. The mark waits, so nobody gains or loses by the moment.
- When the pool has lost nothing but holds more than half of its money (somebody left the other side after the price went to 2.7 or 3.8 times): after a fall it misses 6.0 or 8.6 % that it would have won; after a rise nothing changes. The pool is in profit then, and openings stay possible; the same again takes a price that goes to more than twice what it is.
- The price dips for a moment, or somebody pushes it: the winner can be closed at the dip in the same slot, as long as the pushers have not agreed on a newer price (up to 150 slots). That costs them up to 10 % of the position against the mark, as it says above under "Stop": in our scene 22 % of the gain. Before, a dip had to last 15 slots.
- A seat that is losing can be closed as well: the stop asks what the pool holds, not who has gained. Where the pool held more than half of its money and had lost nothing, a short with plenty of money was closed at 10 % from the mark and lost $3,046 more than at the mark.
- **Only the start of a close asks whether the pool is at its stop; the fill does not.** A seat that is marked can be filled for 150 slots, also when the pool is calm again by then: because the price came back, or because another seat's close was enough. In one run five seats of a side were marked in one slot and all five closed, where the first had been enough. Its owner cannot drop the close in that time, but can close by the servers. This is meant: a rule that closes only as many as the stop needs leaves the pool with nearly half of its money against the winners who stay, and one person on both sides took 13.6 % with two seats a side and 16.9 % with five, in place of 1.4 and 4.9 % (price x100, keeper on time; `orders-sides.ts`, KEEPER=pairs). **So a keeper sends op 21 for every seat first, then op 16 for each,** not both for one seat and then the next.
- The chain stood still for less than 150 s: in the first slot after it the pool's close, and ops 22 and 23, still take the price from before, if it is not older than 150 s. Whoever knows the new price by then chooses, as in the first two points. An owner's wish does not (it needs a price made after it).
Such a close does not last for good on purpose: when the pool is calm again nobody can begin a new one, and the seat is free 150 slots after the last.

**Its owner can still close all of it, with or without the price servers,** as long as the price is within 10 % of the mark and the pool has the margin to take it over. After a larger jump they have to wait until the mark has followed
("A close can be refused for some minutes" below), as everybody does.
- *With the servers:* by a reduce-only order, in part or whole. The seat is free as soon as nothing is left. That needs no new price on chain, however often somebody marks them. When the feed has been silent for more than 4,500 slots it goes at the mark only, until somebody starts the wind-down (above).
- *Without them:* by the wish on chain (op 15). It needs somebody who still posts prices. **The wish and the pool's close stand side by side, each with a clock of its own** (`askOwn_forced`, `takeOver_keeps`): the wish may come before the pool marks the seat or after, for any
  size and at any worst price. It does not put the pool's close off, and a mark does not put the wish off. The pool's part goes at once; what the owner asked for goes at the first price made 15 slots after they asked, with the pool's part if that is still there, else alone.
  So whoever marks a seat again and again does not keep its owner in, and nobody holds the pool's close up with a wish.
- The owner's part goes with the pool's if the price holds their worst price and is within 10 % of the mark, the mark is young, and the seat's and the pool's money carry it. Otherwise the pool's part goes alone and never gets smaller by it (`withOwn_ok`).
  **What is left of the wish stays asked for**, as an ordinary wish with its own time. As with every wish, anybody can send op 16 for it, and if its worst price is missed at that moment the wish ends without a fill: a worst price is good for one price, not for the next ones. A wish that stood beside a close by the pool is filled only within 10 % of the mark from then on: further away op 16 answers 1052 and the wish stays (`nearOnly`). So an app looks at the seat again after each price, and offers the drop after 20 s.
  While such a wish stands alone no order fills and no money leaves the seat, as with any wish.
- A wish whose time (150 slots) is over does not come back when the pool marks the seat. It stays until its owner drops it, a new key ends it or the pool marks the seat. Marking a seat again and again does not make its wish last longer: beside a close by the pool its age is kept exactly up to 60 slots, and to two slots above that, rounded up.
  **One exception (known, for after the launch):** a wish that the pool's close found still alive can be filled as long as that close stands, so up to 150 slots after its own time was over, by the same rules: at a new price, within 10 % of the mark. Its owner can take it back 20 s after asking (op 17), as always.
- **A new trading key** ends the order for the seat's number of now and all resting ones. It does not end orders that the wallet or another valid key has signed for later numbers; orders of the key that is gone are refused (1044). It also ends an open wish in its first 15 slots, when no price for it can exist yet, and after its 20 s. In between it stays, or a key change would be a look at the price first; from then on it is filled only within 10 % of the mark.
  **Known on public feeds (Pyth):** there the price comes 12 s after the wish, but the key change counts 15 slots too. With slots of a normal length a wish by a stolen key stays from the 15th slot on (such a key can also close at once by op 14); while the chain is slow (12 s in fewer than 15 slots) an owner can still end a wish whose price is already out.
- A wish that is larger than the pool can take over is filled as far as the pool's money goes, Core's fee for that part included, and the rest stays asked for.
- **When the chain stands still** (mainnet, 6 Feb 2024: five hours between two slots) a price from before is one slot old. So ops 16, 22 and 23 also count seconds on a feed of our pushers: at most 60 for an owner's wish, 150 for the pool's close and ops 22 and 23, one for each slot allowed (`pushState_ok`). What counts is the clock at which the pushers last agreed anew; the feed keeps it. The older of the two posts can itself be up to 30 seconds older (the set's `maxAgeSecs`). After a longer halt they answer 1052 until two pushers that agree have posted again, whoever comes first. The same when a token moves so fast (more than 0.5 % from one post to the next) that they have not agreed for a whole round, about 27 slots. The mark does not move then either: the same function decides.
- **For a keeper:** op 16 with data `[16, 1]` closes the pool's part and leaves the wish. That is for the case that Core refuses the owner's part for a reason that the program did not foresee. An op 16 for a rest that the pool has no room for answers 107 until there is room: that is no error of the keeper.
- One wish for all can fill the pool up to its opening margin in one step. With a keeper the numbers of `closed-dex.md` hold; without one a pool that is that full can lose everything in a fall.

**A new pool of a user's market stands in a closed dex** (pools from before stay where they are, in an open one). In Core a dex can be made closed, once and for good. There Core opens a portfolio only if the dex's own key signs, and that key is an address of this program,
which signs only to make the dex (op 26), for a pool (op 0) and for a seat (op 11). So nobody but pools and seats holds a position there, and a wallet can neither trade in Core nor take a position over. Clearing, refreshing, closing a
broke position and the wind-down of a market without a price work as in any dex, by anybody. While the market runs, only this program closes a healthy position directly (Core's Op 12 on a broke one can take contracts from it), and money leaves a seat only through this program. Op 0 refuses a pool of a user's market in an open dex. The reason: in an open dex two wallets can trade past the pool, and when one of them
goes broke Core cuts the other side. The pool then stands against the wallet that is left and not against a seat, and no op here reaches a wallet: it lost 95 to 98 % in our tests.

**What the pool owes at most, whoever holds what.** In a closed dex all that it can owe sits in seats, since nobody else has a portfolio there. So once the pool has lost a fifth of what it has left, or holds more than half of its money, every position against it is closed at the price of that moment:
it loses about a fifth of what is left, plus the last step of the mark. **Each part of the losing side that leaves after the stop** puts the pool against the winners once more, and the mark waits again until they are closed: in a quick run 58 to 94 such parts cost 0.3 to 0.9 % of the pool together, in a slow one more: up to what the loss book has forgotten meanwhile, a tenth of the pool in 216,000 slots.
While both sides have seats, op 23 brings a side that is worth more than half of the pool's money back to that half, as far as the other side holds contracts. That needs somebody who sends ops 21, 16, 23 and 22; anybody may.
`orders-attack.ts` looks for a way round this with random moves of somebody who has all the money, many seats and the price in their hand. `orders-sides.ts` measures one person who holds both sides, lets the price run and then
leaves with one side in parts, while the price goes on (pool 50,000). The largest loss of the pool in each run:

| the price goes to | keeper late by | one seat a side | two | five |
|---|---|---|---|---|
| x100, x300 | 0 slots | 0.0 % | 0.0 % | 1.5 % |
| the same | 18 slots | 0.1 % | 0.1 % | 10.9 % |
| the same | 27 slots | 0.1 % | 0.5 % | 2.8 % |
| x10 | 27 slots | | | 11.5 % |
| x100, x300 | 297 slots | 0.1 % | 12.4 % | 5.1 % |
| x0.05 | 0 to 27 slots | 0.3 % | 0.3 % | 0.3 % |

**Smaller or earlier parts cost the pool more, up to its stop:**

| the losing side leaves | keeper on time | 27 slots late | 297 slots late |
|---|---|---|---|
| at the top, 7 seats a side | | 7.1 % | |
| at the top, a seat in 40 parts, x100 and x300 | 9.7 % | 16.9 %, 17.0 % | |
| a first part early, the rest in many parts on the way up, x100 | 17.0 % | 17.0 % | 17.4 % |
| the same, x1,000 | 17.1 % | 17.2 % | 17.8 % |
| the same, x6,000 | | 17.4 % | |
| the person also chooses when the pushers agree, once in 150 slots, x100 | 17.7 % | 17.7 % | 18.4 % |
| the same, x1,000 | 18.4 % | 18.5 % | |
| **and leaves right after a look,** an agreement every 25 slots, x100 | 17.0 % | 17.0 % | |
| the same, x1,000 | 17.2 % | 17.4 % | |
| an agreement every 150 slots (3 hours), x100 | 18.1 % | 18.1 % | |
| the same (4.5 hours), x1,000 | 18.9 % | 18.8 % | |
| **an agreement every 600 slots** (11 hours), x100 | **21.0 %** |  | |
| the same (17 hours), x1,000 | **23.5 %** |  | |
| **an agreement every 2,000 slots** (34 hours), x100 | | **28.3 %** | |
| the same (51 hours), x1,000 (35.9 % on a relay before this one: **the most we have measured**) | | **35.2 %** | |

(`orders-sides.ts`, `closed-swing.ts`, `closed-chase.ts`.) (The rows of the last kind: a look every 1 to 5 slots, and every 25 or 50.) Before the mark waited it took 31 % and 39 % in the quick rhythm. **Slower costs the pool more,** because its loss book forgets a tenth of its money in 216,000 slots (14 hours at the 0.24 s a slot of devnet now, a day at 0.4 s; that is what "a day" means on this page), and by as much the mark may go on against each part that leaves. This is what we measured, not a limit that is proved. The settings of the attacker are those that took most, out of about 250 that were tried on earlier files. The middle of the first table jumps about: what counts is where the mark stands when a part leaves, and a small change of the rhythm moves that. None is above what the stop allows: 16.7 %, a little for each part that leaves after it, and what the book forgot in that time. A keeper that leaves out op 23 costs the pool 6.8 % at x300 where it was 86 %.

Proved (`pushes_take_a_tenth`, about rounds in which one side is opened within the size rule and the price moves; without funding, and for one side at a time): moves of up to 50 %, however many, however slow, with any number of wallets, take at most a tenth of the pool plus what the book forgets meanwhile. Measured on
the program files with the review's script (`e2e/rw/orders-week.ts`, pool 50,000):

| the price goes up and back 12 times by | before | now | in |
|---|---|---|---|
| 10 % | 14,826 left | 46,218 left | 0.4 h |
| 25 % | 536 | 45,657 | 0.9 h |
| 50 % | 1 | 45,362 | 1.6 h |
| 100 % | 0 | 41,746 | 4.9 h |
| 25 %, an hour between | 536 | 43,961 | 13 h |

One move, one side full: +10 % costs the pool 2 %, +50 % 10 %, a rug to zero 20 %; from about +83 % on the winners are closed, so a hundredfold costs about 17 %. One person on both sides who
leaves with one side at the top and lets the price turn: 16.8 %, with a keeper on time and with one 27 slots late (`closed-dex.md`). On 7 days of real prices of the
15 tokens with a crowd that always follows the last hour, a pool at full size was gone on 7 of 15 tokens, with only the size rule on 3, with the stop on none (worst fall 23 %). The price: on such
tokens openings were mostly closed 22 % of the time.
Not covered: an attack that goes on for days takes a tenth a day until somebody sets the feed's cap to 0; pools on public feeds have no book, so the registrar must take only coins there that are too large to be moved.
**Funding does not enter the book.** Who just holds the larger side pays it, to the pool. But it can be turned: with a position of 8,000 against a pool of 50,000, eight round trips of 4,000 on the other side
($352 in spread and fees) made the pool pay the seat from then on, with the price standing still: $12 a day at the limit of the app's markets (5 per 10,000 in 8 hours), $91 a day at the highest limit that the relay takes for
a user's market (100). `orders-funding.ts`. The most that a limit allows, on the value of the pool's own position, is 0.15 % a day at 5 and 3 % at 100: with a fifth of its money in a position 0.03 % or 0.6 % of the pool a day,
with a half 0.075 % or 1.5 %. The creator of the market chooses the limit, and it is the creator's own pool.

The cap counts all open interest of the market, but binds every opening: in a closed dex there is no other way to a position than this program. On a public feed's market in an open dex two users can trade with each other in Core and do not
pass this program. What binds them is Core's `maxOi`, in contracts, fixed when the market is made: set it to about the cap at the first price.

**After a deep fall the market stays small.** `maxOi` is a number of contracts and nothing raises it. After a fall of 95 % a market with a cap of $2,500 has room for $112.50 in all, after 99 % for
$22.50; more is refused by Core (114). It binds before the pool's own limits from a fall of about 91 % on (cap $2,500, pool $1,000; calculated). Holders can always leave and nothing is lost; for new
trading the token needs a new market.

**A close can be refused for some minutes when the price jumps by more than 10 % against you (130).** A close is filled at the worse of the servers' prices and the mark, and Core takes no fill further
than 10 % from the mark unless both sides close. The mark follows by at most 0.9 % a step. In 16 market runs on real prices of thin tokens: 6 of 6,929 closes, one to six minutes each, all ended by
themselves. A wish on chain has the same limit. In such a jump **a part can be refused (107) where the whole is taken**: what is left after a part must still have its margin. Then close all of it, or wait.

**A price under 112 atoms ($0.000112) no longer moves the mark**: 0.9 % of it is less than one atom. From a first price of a cent that is a fall of 98.9 %. Openings and closes that need the price are
refused (1050); the way out is the wind-down, which anybody may start after 4,500 slots without a price and which pays everybody at the last mark.

**In an open dex somebody who trades in Core directly can drain the market's loss buffer.** Two wallets of one person take opposite sides; when the loser is broke, the buffer pays the last step of the price to the
winner: $1.81 to $10.24 for positions of $2,000 to $8,000 after a fall of 20 %. With a second market of their own (Toly's percolator-lean#457) a small move is enough each time, about 0.7 % of the
position. When the buffer is empty the market ends with the next broke position and all are settled at its last price. Seats and the pool's own money are not taken by this: a seat holds one market only
and this program alone signs for it. In a closed dex there are no such wallets. Two seats of one person do not do it either while somebody sends op 22 at every step and the pool has the money to take the seat over: such a seat of
a user's market is closed below the maintenance margin whatever the source says. Before that rule a price lifted just before every op 22 kept the thin seat open until it was broke, and the buffer paid $35 for a position of $8,000
(`orders.ts`, "bounce"). The price of this rule: an honest trader under that margin can be closed just before a recovery reaches the mark. In made-up jumps there and back that cost them about 21 % of the position's size, and the pool got it;
on recorded minute prices of real tokens the rule decided none of 1,624 closes for margin (820 runs of the programs, economics-1225). On a public feed the source still saves a seat at any margin: whoever could lift such a price could keep a seat open until it is broke.

**When the last position on one side went broke in Core, units are left on the other that are worth no contract**, and Core takes no new trade, long or short (`ArithmeticOverflow`), until they are gone. If only the pool holds them, the next
order clears them. Units of a seat go with Core Op 13 and then op 6, which anybody may send; the keeper does. Until then nobody can open, and the owner of the pool cannot take money out (1036;
`orders.ts`, "bounce"). The same 1036 comes when a seat that was closed broke in Core has left: its record stands until somebody sends op 6 for it, so a keeper looks at the records and not only at the seats that are open.

## A seat whose margin is too small
Core leaves a position under its maintenance margin to somebody who takes it over with their own money, one at a time. A seat does not need anybody: the other side is the pool, and this program
signs for both. Op 22 `CloseUnder` (anybody) takes a list of up to 8 seats, 7 in a transaction without a lookup table, about 10,500 CU each, no Refresh before it. For each seat:

1. Money and gains, booked or not, reach the line at the mark, or would with the gain up to the source's price now: **left out, without an error**, so a gift to one seat does not protect the others,
   and nobody loses a position for a price that is over. On a user's market the source's price counts only while the seat has the maintenance margin at the mark. The line is the maintenance margin; on a user's market a quarter of the way from there to the opening margin (12.5 % with 10 and 20), about 34 slots
   of the mark's way before Core's. **Left out as well, on a user's market: a seat that has Core's maintenance margin at the mark while the source's price is more than 1 % from the mark** (`markBehind`, since 26 Dec). It is closed when the mark has followed, or when it is under Core's margin. Also left out: no position; a position worth no contract; it did not come from the pool (no record for all of it); the seat before has ended the market; and the pool does
   not hold the other side of all of it: on a public feed always, on a user's market only if the pool's money does not reach the opening margin of what it holds after the close and Core's fee for it. On a user's market a price of up to 150 slots is taken here, as
   long as the relay lets it move the mark; so do op 23 and the pool's close; an owner's wish wants one of the last 60.
2. It owes more than it has at the mark: Core Op 12, whatever the source says (anybody can do the same in Core). The buffer pays, and Core may end the market.
3. Else all of it is closed against the pool, at **the worse of the mark less Core's liquidation fee and the price of the market's own source now**, but never at a price that takes more than the
   seat's money (`under_pays_at_most`). A gain since its last settlement counts for 1, not here: it stays with the seat, and the pool bears that much more of a jump. The mark of a user token moves 0.9 % a step. In a crash it is above the price of the token, and closing at the mark would let the trader leave at an old
   price, which is what these pools were made against. In a slow fall both are the same: a trader at 5x keeps about half of his margin.
   **How much a push of the price can take here.** Until 26 Dec a push of an eighth, for the 20 seconds until the servers agreed on it, took everything from a seat between 10 and 12.5 % at the mark, and the pool's owner got it: $568 on a position of $4,568, where the seat kept $545 without the push.
   Now such a seat waits (1.), and the push costs it nothing. Only under Core's margin at the mark does the close take the source's price, up to all that the seat has: a limit there would be the way out at an old price. The wait has a cost: in a crash more of these seats
   are closed at the end of the move with nothing left: in 28 of the 340 scenes of our price table such a seat ended with nothing, where the rule before left it 1.8 to 5.7 % of its position. No other seat, the pool or the buffer paid for it. The buffer paid nothing in 260 runs over recorded prices with a keeper every 5 to 150 slots, and the pool earned a fifth less from these closes with a quick keeper.

The next number goes up and the 64 resting numbers are over, so all orders from before are dead, and an open wish ends. On a public feed the pool only ever gets rid of contracts here, and what is left when it is on the same side goes on until it
is broke. On a user's market the pool takes such contracts over, within Core's band round the mark (10 %) and as far as its money allows: else nobody but op 23 would take them until the seat is broke and the buffer pays.
The buffer is still needed for what jumps past its margin. Closing seats this way also keeps the market alive in a crash: Op 12 takes contracts from the other side but not
their units, and ends the market when less than a thousandth is left. The mark decides who is closed, so a push must hold for as long as the mark needs to follow; the source's price decides only
how much of the margin is lost.

## Accounts
A **seat** is an address of the program for one wallet and one pool; it owns a Core portfolio that is used in this one market. So a trader cannot make his own order
fail or stall by what he does in another market, and trouble in one market does not block another. There is no shared margin. Only the wallet takes money out,
changes keys and closes the seat. A trading key can open and close, nothing else.
**Money out.** With a position, what stays has to carry it at the pool's leverage of that moment, as an opening has to (1025; without the extra for a crowded side); without one everything can go. A position whose margin fell by losses alone
can sit above that leverage until the line of op 22: then nothing can be taken out.
**Close reduce-only.** Op 23 may have made a position smaller while an order is on its way; an order to sell that is not reduce-only would then open the other side.

**Resting orders** (limit, stop loss, take profit): flag 4, a number of their own (from 2^63, 64 at a time, one bit each), any last slot, an optional trigger price
(flag 8: at or above, else at or below). A changed key ends all orders from before, also when the same key comes back (a wish on chain ends the ordinary ones, not the resting ones). Op 20 ends any of the 64 or all. The program takes them now; the servers
do not hold them yet and answer `form`.

## Who can do what
**What is promised for devnet:**

1. Without a hacked server of ours nobody gets two fills for one number or an invented price, and nobody keeps an honest person from closing. One exception, for closes through the servers: who has some tens of addresses can keep a few holders, whose seats the servers do not know, from them for some seconds (last row of the table in "What a free look is still worth"). A close on chain needs no server.
2. With one hacked server of ours beside a cheating trader there is no invented price, and no money leaves a seat without its owner's signature.

**Not promised: that an order stands.** A trader can sometimes take an order back after its price is public. The acts that we know, how often each one works and what it is worth: "What a free look is still worth", below. An order that is taken back moves no money and gives no second fill, and the best look is worth what that table says; it is accepted for test money.
**Outside of the second are a choice between two orders and a delay.** Only somebody who has taken over one of our machines can have them, and they are on the list for mainnet. The cases that we know: while one of the two honest servers starts again (also one alone, if its node is then more than two slots behind), is cut off or answers later than 250 ms, a fill for each side for 10 slots at most; the only fill of one side in its hand, for 12 slots at most; the same as in the first case for a key that one honest server has seen a moment before the other; the same, with nobody away or slow, when the trader has signed the second order twice: a server says that it has another one, the asking server notes that for the first signature only, and the hacked one brings the order again under the second (9 of 9 within 0.8 s, not after 1.1 s; 0 of 4 with one signature; a review of 28 Dec). One of the two fills lands, at a true price; in the last slot of an order that it has got signed, one for the other side as well, if the trader has a third one waiting for later slots (one slot, plus what that server's node is behind; `e2e/two-orders-model.py` found it, it was not run with real servers); the life of one order of a close, about 16 s; and a wait before the next opening, if a refused order is brought back: one that one honest server has never seen, or one of an honest person with another portfolio written beside it, since the portfolio is not signed. The next order for the slots of the refused one then ends with "twice", and the seat waits 10 s, the next time a minute (4 of 4; a review of 28 Dec).

| who is dishonest | can do | earns |
|---|---|---|
| the trader | one thing that is almost free of charge: he can let an order fail after he has seen where the price goes ("What a free look is still worth", below). An order is taken only if the seat, as it stands then, can pay for it at the price of that moment (`pays.ts`, the sums of the programs; `orders-pays.ts` compares them), else he hears 107, 108 or 1025 at once and nobody pays a fee ("late-in"). What the seat had then is written down, and when the price is there the same question is asked with those numbers: money that comes or goes meanwhile changes nothing ("late-in-dear"). From then on a fill that the chain refuses for a reason in his seat counts against the seat, read from the result of the transaction and not from a watch of his accounts, so out and back in one slot counts too ("one-slot"). So does closing the seat ("leave", "shut"), a new number ("bump"), a wish to close that he took back ("ask-back") and two orders with one number ("two-orders"). Each of these costs the seat a wait: 10 s, a minute, five, then a quarter of an hour each time, and after an hour without one it begins anew ("waits"). A refusal counts when the chain has said it and it is known whose doing it was, about a second later: orders that come before that are still taken ("waits-a-script"). This wait is never for closes, marked as one or not (a close can wait for another reason: Known limits, 8). The wait belongs to the seat: his money can go to a seat of another wallet of his, and that one waits for nothing. An order at the edge of what the seat can pay may be eaten by the price on its way, and anybody may bring the mark up to that price: that is no ban, but from the fourth in a day on an opening needs 1 % of the position as room ("refresh"). After 20 refused fills in an hour, whoever caused them, a seat gets one try every ten seconds | what such a look is worth: below |
| one server | delay or refuse; take the first signature of another server and not answer: then it has a whole fill in its hand, and with a trader who works with it it could look where the price goes. The servers pass every order on to each other, so the other two fill it themselves: in the test with real servers after half a second at most. Of two orders with one number for the same slots the honest two sign one at most, but for the cases named above: a server that has one open says so to the one that asks for the other, which signs nothing without that word; and what stands at two servers stays, the third one gives way, but never with an order that it has signed, whatever the server that it asked says about that ("given-and-denied"; "old-objection"; "talked-over": no limit on messages keeps out the word of one about it; every order of events, with the words on their way: `e2e/two-orders-late.cpp`; the slots: `e2e/two-orders-model.py`). **But not in the one slot named above, not when the second order is signed twice, and not while one of the honest two starts again, is cut off, or is slow:** that one has forgotten what it signed, or can not say it, or says it later than the 250 ms that the other one waits (measured with 350 ms between the two). Then the hacked one can get a fill for each side from the two, for 10 slots at most, once for each such moment. A server that starts again takes no order for 14 slots; if its node is then more than two slots behind the one from before, it can sign for both sides itself (measured with six). And one that is late once can leave the hacked one with the only fill of one side, for 12 slots at most (about 1 try in 100 on a busy machine). A fill is never better than the mark and pays the spread, so half a second is worth something only in a jump. Who keeps a signature more than 5 times in an hour, and more than one in five, is asked only if no other server is connected, and for a close, marked as one or not, at last also if one is but does not sign (`rules.ts`, `Partners`; "in-a-rush": a machine that stalls signs late and is no enemy). An opening is refused then, for up to an hour, if two honest servers have each been late more than five times and the third one is connected and says no price (a server without one shows it on its status page, `priceAgeMs`). As the leader it chooses the limit, the refreshes, the slot and the block hash; the second signer refuses a limit under half of its own (openings), refreshes that do not fit the positions it sees, and a slot that is nearly over. A block hash that nobody knows costs an order about a second; whose fills fail that way more than 5 times in an hour, and more than one in five, gets no second signature while a better server is connected and has a price for the order (`coSign`, `better` in `server.ts`; "bad-lead"). One order counts once. A fill that came too late counts only if the leader left it under five slots (else it was the order's last slot, or the chain; "expired", "slow-chain"), one that nobody heard of only after the node was asked ("no-news"); only the server that has signed counts it, since it alone knows that the fill was sent. Its price counts as far as it has told it before the other one signs. Whose price is more than 0.05 % from the signer's own, or whose limit for an opening is under nine tenths of it, or whose price was on the bad side for the trader by more than 0.02 % in the middle of its last orders (ten of a day are enough), leads and signs only if nobody better is connected and answers within a quarter of a second (`off`, `Leaning`; "tax"). So a bad server takes at most 0.05 % of an order from the trader, for about ten orders at each of the other two; with one of them away, up to 0.5 % and half of the limit. With an old order of the same trader that was refused it can end the next one that was signed for some of the same slots, by saying that the old one stands there. That one hears "twice", which is never a "never": so its owner signs again for after its last slot, and nothing old reaches that ("brought-back"). It costs the life of one order, 16 s with our app, and not more; a close on chain needs no server |
| two servers, or two stolen keys | sign any price within 1 % of the mark for openings, any for closes; a fill is never better for the trader than the mark, so what they can earn is what trading at the mark earned before until the guardian removes the key: on a user market at most what the loss book lets go (a tenth, a tenth a day, a fifth in one large move), on BTC, ETH, SOL about 50 to 80 % of the pool a week; they can also drop the servers' own cap, not the feed's and not the pool's | see left |
| a trading key that was stolen | trade badly: spread, fees, up to the price the thief signs as the worst (openings within 1 % of the mark, closes within what the two servers sign) | not the money: it cannot leave |
| somebody without a position, against the servers | send orders that wait for a number or a slot, open many connections. A seat has 6 places for orders that wait, the last 1,000 of 5,000 are for closes of seats the server knows. Only a key that may trade for the seat gets one of them. An order with another key waits in a room for strangers (8 for each address) until the seat has been read once more, since the key may be new, and then it is refused ("fakes"); each address has five such reads at once and one in two seconds ("new-key"). An address (an IPv6 network of 64 bits) has 40 connections and 40 messages a second, if the server is told in which header its proxy names the caller (`via`, for Cloudflare `cf-connecting-ip`); **without `via` behind a proxy on the same machine there is no limit for an address**. Openings that are too small never reach the node, and closes of known positions have their own reads ("reads"). Two servers whose clocks are 5 s apart or more do not sign with each other: each says its time every 10 s, the status page shows how far the others are from it (`clocks`), and from 3 s on the log does. An order needs two slots until its last one. A signature is checked last and once; a wrong one ends the connection. Whoever has some tens of addresses can still use up the 100 new seats a second (40 addresses kept 1 of 8 holders, whose seats the servers did not know, from closing through them in three tries, 3.9 s; about 25 should do by the limits; a close on chain does not need the servers); seats that the server knows do not feel it ("crowd", "address") | 0 |

**Whose is a refused fill?** One table, `REFUSED` in `rules.ts`; the counting follows from it and from nothing else.
| number | whose | |
|---|---|---|
| 1041 no seat, 1044 key | the seat's | only the owner closes a seat or takes a key away. A key that runs out before the last slot of the order is refused at the door ("key-end") |
| 107, 108 money, 1025 leverage | look | an order that only makes the position smaller: nobody's (the part that stays may need more margin than is left; "part-close"). Else the seat's if less money is there than when the order was taken (without what the position won, lost or paid in funding), or if the seat as it was then could have paid at every mark since; not if the price ate it ("refresh") or the pool could not pay |
| 1042 a wish to close | look | the seat's if the owner wrote it, not if the pool closes the seat (op 21, by anybody) |
| 1045 number used | look | the seat's if no fill of ours with this number has landed: the chain is asked for each |
| 1023, 1024, 1026, 1031, 1035, 1051, 101, 114 | the pool's | no position any more, full, too young, no room, cover, limits, wind-down |
| 106, 130, 1034, 1046, 1049, 1050 | the chain's or the price's | old, too far, too late |
| 122, 1043, 1047, 1048 | the servers' | a refresh too few or too many, form, keys, prices apart |
| any other | look | the seat's if its money, its number or a wish of its owner has changed |

**Two rare ones where the count or the word is wrong,** both while the news of a fill are lost: a node more than some slots behind may not know our own first fill of an order, then the refusal of our second one (1045) counts against an honest seat like any other: 10 s for openings, a second one within the hour a minute (51 s seen); and "failed" is said when a node says that a fill was refused, so if that block is dropped, another copy of the same fill may still land. Our app ends no order on "failed": it looks at the seat.

**What the chain is sure to refuse is not sent.** The price with the spread and the crowd fee is held against the worst price of the order, exactly as the program does it, before anybody signs: past it the trader hears `worst`, and nobody pays a fee ("fee"; `orders-pays.ts` compares it with the program).

**Two orders with one number, for the same slots.** The one that is open at a server stays, and the server that brings the other one hears of it; the one that two servers have stays, and the third one gives way. So a second order that comes later does not end one that waits for its price, whatever was refused before ("three-back", "three-rate", "three-door": three honest servers and a trader who tries; "three-cross": the two meet on their way). Only when each of two servers has another one and the third has none do both wait: for a second, then they end with "twice", and that counts, but mostly not if the other order had been refused before ("two-orders"). Nobody loses by an honest second try: when two servers have refused an order and a slow one still has it open, the next one ends it there and is filled ("three-again", "tried-again").
**This is no promise.** While the servers are still telling each other of the two, both can end (two rows of the next table), and `two-orders-late.cpp` shows such an order of events with three honest servers.
**For a moment an order stands at one server alone:** until the other two have heard of it (one message; the test has 20 and 60 ms between them). A second order that reaches both others in that time is the one that is filled. Its price is one from after its own arrival, so nothing is chosen but which of the two is sent.

**What a free look is still worth.** Whoever lets an order fail when the price goes against him has a look at the price for nothing. The waits make that slower; **they do not prevent it, and there are acts that count for nobody.** What reviews have found and run (27 Dec):

| act | does it count? | measured |
|---|---|---|
| something in the seat lets an opening fail | yes, that seat waits. But the refusal has to be known first, so a script gets three or four orders in before the first wait, and all of them count then | 3 to 4 looks in a row in each run. By the sum (no hour was run), with four each time: 16 an hour, or 19 in the first one if the first three waits are taken one by one. With a jump of 2.5 % in 1 of 20 orders of $200 and 1.1 % for the round trip that is $2.20 an hour, $2.70 in the first |
| the same, and the transaction that does it pays the money into the seat of his next wallet | against a seat that is empty by then; the next one waits for nothing | 24, 20, 24 and 40 looks in a row, 0.6 s each |
| something in the seat lets a **close** fail | against openings only, for closes never wait; after 20 refused fills in an hour one try every ten seconds | 20 in 12 s, 40 in 100 s. With a long and a short seat and forced jumps of 2.5 %: +$6.89 for him, -$9.27 for the pool; the same orders with none broken: -$56.54 for him |
| a `Crank` after the price has fallen (for a sale: risen): the mark is then more than 1 % from the price of the order, 1050 | no: anybody may send it, a keeper does it by chance | needs a price well off the mark, and a fall that the pushers post in the same second. 0.6 % over the mark and a fall of 2.5 %: 4 of 4; 0.2 % or nothing over it: 1 of 4. It pays only if about 6 orders in 10 meet such a jump |
| an order at the edge of what the seat can pay, eaten by the price | three times a day not, then it needs room | |
| a **sale** that takes the last room under the limit of the market, and a `Crank` after the price: the mark goes up by a little, and the order is over the limit, 1051 | no | at the mark, with 0.12 to 0.3 %: 8 of 8, and 20 in a row by one seat, 0.55 s each. The order has to fill the limit and pays the full crowd fee (it came in 2.0 % under the mark), so for each dollar it is worth less than the next wallet |
| an accomplice takes the last room after the price | no | 0 of 2: it came too late. If it comes in time, the accomplice has the position |
| the seat's accounts are kept busy until the order's last slot (1046) | no | not run |
| a second order with the same number, sent when the price is known | if neither was refused before | none, three honest servers: 20 races with 0 to 250 ms between the servers, each one filled; and of four rows of prepared pairs (5, 5, 6, 19) the first one filled each time. With the servers of 27 Dec it was 19 of 19 |
| the same, begun before the price, while the servers still tell each other of the two: the first order is signed several times and sent under different signatures, or the second one runs out or is given up by a server just then. The first one ends after a second | mostly not if they were refused before: in the run of 42 it counted 3, 2 and 4 times at the three servers | with four signatures and 60 ms between the servers: 38 of 42 with the second one 30 ms after the first, 1 of 5 with both at once (a review of 28 Dec); 1 of 1 with 220 ms on one line. 1.13 s a look, and the next opening 0.2 s later if it is prepared, else 10.8 s. He has to begin it before the servers have heard of both, so he can choose only as far as he knows the price that much sooner than they do |
| a server goes away just when it has said that a second order stands in the way | mostly: 3 of 4 | 6 of 6: the first one ends after a second. We know of nobody outside who could bring that about |

**What it is worth on recorded prices.** 15 thin tokens, up to 35 hours, the price of 3 slots later known, only the good looks kept, no crowd fee, and no look that comes too late:

| a look each | $200 a side: mean, best token | the whole limit of the market: middle, best token |
|---|---|---|
| 10 s | about 0, $2.32 an hour | $10, $62 |
| 3 s | $0.60, $5.19 | $35, $247 |
| 0.8 s, one position at a time | $5.47, $16.13 | $177, $702 |
| 0.8 s, several stakes side by side | $3.30, $20.13 | $135, $1,047 |

(In the third row one token of $12.8 million depth is left out of the best: its limit is so large that the same sum says $31,000 there.) The next wallet makes a look each 0.6 s possible, so the last two rows are the ones that hold for somebody with a script. **It is not a limit:** it grows with the order, with the number of looks and with every slot that is known longer.
**What bounds it is not the waits** but three things. The price of a round trip: 1.1 % with spread and fees. The looks that come too late, for a fill that lands is a trade like any other: one bad one in about 1,600 takes all of the $702 away. How many land in truth on a chain, nobody has measured. And the stop of the pool, as for everything else: a tenth of its money at first and a tenth a day after that, a day being 14 hours on devnet now; up to 18.1 % went in one quick run (Known limits, 1). Pools on public feeds have no such stop. The servers pay the fee of each refused fill, about 0.09 SOL an hour at that pace.
**Why there is no more against it.** Each stronger rule that we know shuts honest people out: a ban for a day did so whenever the servers were wrong (five such cases were found and repaired on 27 Dec); a wait for whoever has just paid in would let a stranger make every newcomer wait. So on devnet, with test money, this stays as it is and is watched: each server says on its status page how many orders of the last hour were refused or let fail, of how many wallets, and how many of one (`broken`), and whoever runs them has to look at that figure on every one of the three. An order that ended on a second one with its number is not in it when nobody was to blame, so that is counted from the log, for each owner: one line each, `two orders with one number`, written when the second order is in the way, also if the first one is filled after all. Count the orders and not their numbers: orders that are taken back one after the other all have the same number. An order whose fills never land is in neither: it shows as `unheard` in `matching` (the last ten minutes), about half a minute later. Before mainnet the root has to go: that an order can fail after its price is known.

**Every order hears yes or no by its last slot and two seconds,** also if the fill never lands or its news are lost: the servers ask the chain for all its transactions at once then, with one time limit for the whole answer ("silent", with nodes of 0, 100, 200 and 700 ms and one that never answers). **Nobody hears a no while a fill with both signatures may still land:** else his next order would double the position. So a server that has sent one, has seen one of the others', or has asked another one for its signature and heard no answer (that one may have sent it) waits with every no and every "failed" until each such fill has been refused, or until the last slot has passed and it has asked ("silent", "starved"). What it cannot know: a fill of the two others that it has not heard of, and a hacked server that says it does not sign and keeps the whole fill. So the no of one server is only that server's: an app counts an order as dead when all three have said that they will never sign it, or when the chain says so. "Nothing was filled" it says only when it has read the seat itself after the last slot and the number is unused; a node that is behind does not count. (It goes by the slot that the node puts on that answer, at "processed": a node on a fork that is dropped later could mislead it.) Else the answer says that the chain has not said yet what became of it, and to look at the position. **When an order's number is free again nobody has to find out: the orders say it.** Each is signed for its slots, from the first to the last, the program holds a fill to them and takes a number once. So an order whose first slot is after the last one of the order before it can not compete with that one: each server takes it when its first slot has come there, whatever its node knows about the first order ("next-close", servers up to seven slots apart). With one slot in common, or more, it is refused while the first one may still land, and the answer names the slot. Not one slot: until 27 Dec that one was allowed, and a trader could take an order back for nothing with a second one, after he had seen the price ("taken-back"). An order needs a last slot after its first one. A copy of an order that comes when all is over hears the same yes or no. A yes carries the price and the size, or neither, if the node does not say them. The two seconds count from when the server hears of the slot: if its line to the node is silent, they come as much later (9 s of silence: 6 to 7 s). And an order of a seat that the server has never read has to wait for that read: a node that needs 3 s for it makes the no come 0.7 s late, one that needs 8 s 9 s late; nothing is signed then. One order signed twice with two signatures is one order ("two-signatures"), and what another server passes on has places of its own, so a trader cannot fill them and leave the only whole fill with a bad server ("starved").

"First price after the order" is a rule of the servers; the program cannot see when an order arrived. That is why it takes two of them.

## Waiting time
Local chain, press to the notice of the fill. Added network delay: 40 ms each way between trader, servers and chain, 2 ms between the servers:

| | orders | median | 95 % |
|---|---|---|---|
| BTC, ETH, SOL, slots of 240 ms | 300 of 300 | 379 ms | 534 ms |
| the same, slots of 400 ms | 60 of 60 | 394 ms | 684 ms |
| token without a feed, a price every 400 ms, slots of 240 ms | 250 of 250 | 566 ms | 785 ms |
| the same, slots of 400 ms | 60 of 60 | 664 ms | 906 ms |

With 40 ms between the servers too (three places far apart), on a busy machine, a token without a feed: 637 ms and 869 ms on slots of 240 ms, 100 of 100. With one server down: 347 ms and 485 ms, 100 of 100.

With real reads of the token's pools the price step takes longer than there. An order gets the state of the pools at the end of
a slot that ended at least 0.12 s after it arrived; on a free public node this took 511 ms (median), 782 ms (95 %) for 40 orders, 40 of 40. So on a token without a feed count on
about 0.85 s and 1.3 s in all.
Real devnet: a transaction of this size landed in 278 ms (median), 451 ms (95 %), 30 of 30.

**Why the slot matters.** With a price that is one slot older than what the bot sees, the bots win 20 % of a pool in 2.0 hours; with a price of the same slot or later
nothing (`LAG.md` of the lane). So the feed (`percolator-oracle-keeper`, `src/lean/orders-feed.ts`) knows from the first shreds when a slot begins and ends, and never gives an order the state
of a slot that was over when it arrived.

**No averaging of the fill price.** The mark is the average, and the fill is at the worse of both, so a short push of the token's price never makes a fill better. Averaging the
fill for 1, 2, 5 or 10 s on top saves an honest trader 0 to 5 bps and costs that much time; it did not take anything away from the bots. The same for deep and
thin tokens.

## Known limits
1. **Who can move a token's price can win a tenth of the pool from it, and a tenth more a day; in one quick run about a sixth (up to 17.8 % with a keeper, 18.1 % with small pieces and a look every 300 slots; pieces of any size with nobody looking for 31 hours: 30.3 %), in one that takes 17 hours up to 23.5 %, in 34 hours 28.3 %, in 51 hours 35.2 % (35.9 % on a relay before this one); no limit proved. "A day" is 216,000 slots, 14 hours at the 0.24 s a slot of devnet now** ("Whoever can move the price"). Pushing pays at every size that anybody would trade. The servers' cap
   (10 % of the depth of the token's pools, the lowest of the last day) limits it further on thin tokens.
   **While a pool is at its stop the mark waits for the closes.** Until they are done nobody can open, and a trader on the losing side cannot close while the price is more than 10 % away. Seconds with a keeper that looks every 10 slots; 97 s was the longest in an hour, 115 s in three, against somebody who works at it all the time and a look every 50; as long as the closes take without a keeper.
   A market that somebody makes by hand in Core can have more than one pool: there the sender of `Crank` chooses which one is asked, and in a review the other pool lost all its money that way. The Launcher's markets take one pool, their creator's (`closed-onepool.ts`), and our app shows only those. A pool from before the priced orders is refused (984). Pools on public feeds have no book, so the mark never waits there.
   **After somebody has closed a broke seat straight in Core the mark stands, both ways, until somebody looks** ("When somebody goes past the controller"), for ever if nobody does. **So a market needs a keeper, any one, that sends** the look, ops 21 and 16 and `Crank` in one transaction every time, op 23 before op 22, and Core's Op 10 and 13 for seats that are worth no contract, and that sends **op 22 for every seat that is due at each look**. (A look every 13 slots keeps the mark up as well, but a broke seat that stays open can still cost the buffer: `docs/closed-dex.md`, row 2l.) With less a stranger with tiny broke seats keeps the mark far behind for as long as the price runs and the seats last: 47 % and more than 8 minutes in our longest run. After a wait the look and `Crank` go before op 22: sent first, it closes a thin seat at the old mark (in a review with $126 left; with `Crank` first the seat stayed open, with $344). Somebody who lets go of one atom after another past the stop slows the mark to 0.9 % a look.
2. **All three servers away: no opening.** Closing takes 13 to 18 s on Pyth markets, 10 to 20 s on ours (calculated from the waits and the time between two prices, not measured), while the price is within 10 % of the mark; also while the pool closes winners. If the pool marked the seat before its owner asked, the time counts from the owner's own request.
3. **After a jump of more than 1 % openings wait** until the mark is near again. Closes against the pool do not, as long as Core's band and the pool's margin allow them.
4. **Closing a seat gives back the rent of the seat and its portfolio, not that of the pool's record** (0.0014 SOL). **A seat that is still owed a gain from a market with bad debt cannot be closed** (Core 119). Its money can be taken out.
5. **The servers see orders before they are filled.** They could trade on it elsewhere. Orders wait a third of a second there.
6. **A trader under the margin line can lose all of what is left**, when the source's price is far on the other side of the mark in the moment of the close. Whoever pushes the price down to there takes it
   from them; the push must hold for as long as the mark needs, 36 to 60 s for 10 %. A seat that still has Core's margin at the mark waits until the mark is within 1 % of the price; in a fast crash it can then end with nothing where an earlier close would have left it 1.8 to 5.7 % of its position. If the pool is on the same side as the trader on a public feed, the position goes on until it is broke.
7. The points of `docs/risk-known-limits.md` on the pool's money, on terms and on the end of a market stay.
8. **Within the slots of an order a second one with its number is refused, a close too,** while a fill that a server has signed for the first may still land. Our app does not try: it signs again when all three servers have said "never" or the chain is past the last slot, 40 slots or about 16 s. A close on the chain needs no server. **Who talks to the servers directly does the same and signs the next order for a slot after the last one of every order with this number that he has signed before** (`madeSlot`; the refusal names the slot). Only after three times "never" the next one may come at once. An order may come up to 10 slots before its first slot: the server waits; of two orders for the same slots one is filled at most, as a rule the one that two servers had first; it can be none, and the seat may then wait 10 s for its next opening. A server that has just started refuses what was signed before (`old`); that order may have been filled before the start, so whoever sends an order again by himself looks at the position first. A hacked server can keep an order from filling that it is asked to sign, and so make its owner wait until the last slot.
