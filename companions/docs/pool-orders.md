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

- **Loss**: the pool's position x the move of the mark since the last fill. Every fill looks first, and nearly only fills change the position. The one thing it misses: Core's Op 12 on a broke seat, sent straight to Core, makes the pool's position smaller without a look, so what the pool won on those contracts since the last look is not taken off its loss ($47 of $688 in the case we found; the pool is a little stricter than it had to be; known, for after the launch). Money paid in or out does not enter this number.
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
  price but at most 1 % from the mark, and nearer where the seat that pays has less than that (a gain that nobody has paid yet does not count for it, and Core's Refresh is not needed before). A side opens at a fifth of the pool at most, so this begins when the price is at two and a half times what it was. A seat keeps the rest of its position, its order numbers and its wish.
  Whoever sends it names the seats: it can cost a seat up to 1 % of the part that is closed, and the position. With seats on one side only it does nothing: one long seat after a rise to four times the
  price was worth $39,206 against a pool of $20,776. That side stands against the pool itself, so the stop closes it. **For a keeper: op 23 before op 22.** An op 22 on a thin seat first puts all of its contracts on the pool,
  and op 23 can no longer pair them.

**A close by the pool ends by a fill, when the last slot in which it could be filled has passed** (150 slots after it began), or without a fill when nothing is left for it to close. Its owner cannot drop it, nor open anything
(`mayDrop_forced`, `noLiveForce_ok`, `mayFill_ok`). Money above the margin can still be taken out until then, also with a wish of the owner beside it, and op 21 uses no order number, so a close that is on its way still lands. The pool's own part is what it holds of the other side and what was opened here, so no rule for openings can refuse it (`forced_part`).
After a close whose time is over the owner can close, take money out and ask again at once; for an opening they first send op 17 (1042 until then).

**The pool's close waits for nothing** (`askPrice_forced`). Op 16 may follow op 21 in the same transaction, and it takes any price of the pushers that the mark may still move on: up to 150 slots old, as ops 22 and 23. While a close stands, op 21 is refused (1042); from 151 slots after it began
a new one can begin, again without a wait. An owner's own wish does wait: 15 slots, and its price is at most 60 slots old.
*Why:* somebody who can make the pushers agree only now and then lets them agree when a close by the pool may not take the price. The mark goes on all the same, and the pool with it: 85 % of it with a wait at each op 21, 70 to 85 % with one wait and a keeper that looks every 26 to 35 slots (final review, 26 Dec, two rounds).

**It needs a keeper that looks at least every 50 slots (12 s at 0.24 s a slot), and never leaves more than 75 slots between two looks:** one look that is missed can cost up to 4 % of the pool more (24.2 % in all). In each look: refresh, op 21 for every seat against the pool, then op 16 (then ops 23 and 22). 75 slots is the limit of the rule: the pushers may agree on posts that are 75 slots old, and 75 slots later such a price still counts. What a pool lost to one person who chooses every post, knows each look in advance and
finds the pool at its stop (16.5 % lost) with no price that may be used (`closed-looks.ts`):

| the keeper looks | the pool lost in all |
|---|---|
| in every slot | 17.0 % |
| every 10 slots | 18.5 % |
| every 25, 40, 50, 60 or 75 slots | 20.2 % |
| at random, 5 to 75 slots apart | 20.2 % |
| every 10 or 25 slots, and once not for 250 (60 s) | 22.4 %, 24.2 % |
| every 76 or 90 slots | 66 %, 58 % after 1,500 slots, **and the seat was still open: this goes on until the pool is empty** |

**What it gives away.** The pool's close goes at a price that is known, so whoever knows more than the pushers can choose its moment. That is possible once for a position, because at the stop nobody can open against the pool (`no_opening_at_the_stop`), and only until the keeper's next look:
What we measured (`closed-moment.ts`):
- The token has fallen by 10 or 30 % and the pushers have not posted it: the winner has the pool close them at the old mark. The pool misses up to 3.2 % of its money that it would have won back. It never loses more than the mark showed at the stop.
- The token has risen: a stranger has the winner closed before the mark follows. An honest winner then has 2.5 % less gain than with a close 27 slots later.
- When the pool has lost nothing but holds more than half of its money (somebody left the other side after the price went to 3 or 4.5 times): after a fall it misses 5.6 or 8.0 % that it would have won; after a rise the winner has up to 9.5 % less gain, the more the further the mark is behind. The pool is in profit then, and openings stay possible; the same again takes a price that goes to more than twice what it is.
- The price dips for a moment, or somebody pushes it: the winner can be closed at the dip in the same slot, as long as the pushers have not agreed on a newer price (up to 150 slots). That costs them up to 10 % of the position against the mark, as it says above under "Stop": in our scene 24 % of the gain. Before, a dip had to last 15 slots.
- A seat that is losing can be closed as well: the stop asks what the pool holds, not who has gained. Where the pool held more than half of its money and had lost nothing, a short with plenty of money was closed at 10 % from the mark and lost $3,046 more than at the mark.
- **Only the start of a close asks whether the pool is at its stop; the fill does not.** A seat that is marked can be filled for 150 slots, also when the pool is calm again by then: because the price came back, or because another seat's close was enough. In one run five seats of a side were marked in one slot and all five closed, where the first had been enough. Its owner cannot drop the close in that time, but can close by the servers. This is meant: a rule that closes only as many as the stop needs leaves the pool with nearly half of its money against the winners who stay, and one person on both sides took 12.0 % with two seats a side and 16.9 % with five, in place of 0.7 and 2.5 % (price x100, keeper on time; `orders-sides.ts`, KEEPER=pairs). **So a keeper sends op 21 for every seat first, then op 16 for each,** not both for one seat and then the next.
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
- **A new trading key** ends an open wish in its first 15 slots, when no price for it can exist yet, and after its 20 s. In between it stays, or a key change would be a look at the price first; from then on it is filled only within 10 % of the mark.
  **Known on public feeds (Pyth):** there the price comes 12 s after the wish, but the key change counts 15 slots too. With slots of a normal length a wish by a stolen key stays from the 15th slot on (such a key can also close at once by op 14); while the chain is slow (12 s in fewer than 15 slots) an owner can still end a wish whose price is already out.
- A wish that is larger than the pool can take over is filled as far as the pool's money goes, Core's fee for that part included, and the rest stays asked for.
- **When the chain stands still** (mainnet, 6 Feb 2024: five hours between two slots) a price from before is one slot old. So ops 16, 22 and 23 also count seconds on a feed of our pushers: at most 60 for an owner's wish, 150 for the pool's close and ops 22 and 23, one for each slot allowed (`pushNow`, `postSince_ok`). What counts is a post from the slot in which the pushers last agreed, or before. After a longer halt they answer 1052 until two pushers that agree have posted again, whoever comes first. The same when a token moves so fast (more than 0.5 % from one post to the next) that they have not agreed for a whole round, about 27 slots. The mark can still go on then, but only as far as the last limited price that was known before: with a keeper that cranks every few slots that is a small step (2 % in the scene we tried), without any keeper for minutes it can be the whole move (34 %), and what a closer then owes more than they have is the buffer's loss. PushFeed takes a post whose time is up to `maxFutureSecs` (10 s) ahead of the clock, so the true limit is up to 10 s longer.
- **For a keeper:** op 16 with data `[16, 1]` closes the pool's part and leaves the wish. That is for the case that Core refuses the owner's part for a reason that the program did not foresee. An op 16 for a rest that the pool has no room for answers 107 until there is room: that is no error of the keeper.
- One wish for all can fill the pool up to its opening margin in one step. With a keeper the numbers of `closed-dex.md` hold; without one a pool that is that full can lose everything in a fall.

**A new pool of a user's market stands in a closed dex** (pools from before stay where they are, in an open one). In Core a dex can be made closed, once and for good. There Core opens a portfolio only if the dex's own key signs, and that key is an address of this program,
which signs only to make the dex (op 26), for a pool (op 0) and for a seat (op 11). So nobody but pools and seats holds a position there, and a wallet can neither trade in Core nor take a position over. Clearing, refreshing, closing a
broke position and the wind-down of a market without a price work as in any dex, by anybody. While the market runs, only this program closes a healthy position directly (Core's Op 12 on a broke one can take contracts from it), and money leaves a seat only through this program. Op 0 refuses a pool of a user's market in an open dex. The reason: in an open dex two wallets can trade past the pool, and when one of them
goes broke Core cuts the other side. The pool then stands against the wallet that is left and not against a seat, and no op here reaches a wallet: it lost 95 to 98 % in our tests.

**What the pool owes at most, whoever holds what.** In a closed dex all that it can owe sits in seats, since nobody else has a portfolio there. So once the pool has lost a fifth of what it has left, or holds more than half of its money, every position against it is closed at the price of that moment:
it loses about a fifth of what is left, plus what the price moves until the close lands. **That last term comes again for every part of the losing side that leaves after the stop**: each puts the pool against the winners once more. With a keeper in every slot that is next to nothing (59 parts on the way to 1,000 times: 0.2 % of the pool together), with closes 27 slots late
a small part cost about 0.06 % of the pool in our runs, and up to 1 % when the person holds the price back and lets it jump right after the part (the last table below). While both sides have seats, op 23 brings a side that is worth more than half of the pool's money back to that half, as far as the other side holds contracts.
That needs somebody who sends ops 21, 16, 23 and 22; anybody may. **For one seat a look every 75 slots is enough (above); against somebody on both sides each slot counts: look every 5 slots if you can.**
**When nobody sends them** (the keeper is down, cut off, out of money, or runs and does nothing) a pool can lose everything: with one side full before the keeper died and a price that runs, 100 % (`orders-silent.ts`). The price servers can
see it, each by itself from its own node: `orders-server/silent.ts` lists what is due (seats under their line, winners to close, a side over the half, asked closes of the pool, dead units, a mark that stands 1 % or more from the price that it follows) and since when. The age of a price counts as in the program: in slots and in seconds, whichever is more, so a halt of the chain makes it old. **The mark waits on purpose** while the price is too old for op 16 to close who asked (60 slots) and the pool would lose by the step, or a side is over the half: a gain would grow that nobody can stop. The keeper lets it wait as well. It names only what the program would do in that slot; the test compares each answer with the
program. An owner's own asked close (op 15) is not on the list: it costs the pool nothing, and a signed order closes too. Slots in which nobody could do it, because no price came, do not count and are not forgotten; and nothing is sent in them that the program would refuse for want of a price. Two settings use it, both off unless they are set: `silent: { slots, work, act, most, rpc }`.
- `slots`: when something has waited longer than that in a pool, the server signs no opening there, nor as the second signer ("Trading is paused for safety: closing works."). Reducing, closing, money out and everything on chain go on. `act: false`: only count and show it.
  A server also opens nothing in a pool that it has not seen for a minute (`undone.code` 1), in which it does not know for a minute who holds all that is open (it asks for the seats of that pool at once, then less and less often; not on a public feed, where others may trade past the pool), or in which work waited when it started. One wrong slot from its node changes nothing, nor does one answer that leaves somebody out. The market and all who hold something there are read in one answer (up to 97 seats), so a trade between two answers looks like nothing. A node may take 8 s for an answer; then that round is over and the next one asks the next node of `silent.rpc`. The servers must not all begin with the same one: when all three wait for one that hangs, nobody works.
- `work`: what has waited longer than that the server sends itself (the second one 12 slots later, the third one 24). This is what saves the pool: most of the loss comes from positions that were opened before. At most `most` (20) transactions a round: one of each pool in turn, and what was refused before stands behind the rest, so no refused work keeps the others waiting. New work of many pools does: one server alone, beside 100 pools with five new pieces each round, lost 32 % of a pool, three servers 22.7 % (measured with an earlier controller). A winner's close comes with a refresh of the pool and the largest losers: Core pays him only when they have paid (108). Up to three pairs for op 23 a round; op 22 waits for them, 20 s at most. As soon as one winner has waited too long, op 21 goes for every winner and only then op 16: after a part of them the pool is calm, op 21 is refused for the rest (1055), and those go on winning. Up to five go with both ops in one transaction; if that is refused, or there are more, op 16 follows in the next round. One whose op 21 is refused holds the others up for one round. Two things wait for nobody: op 16 for a close by the pool at a price that is 61 slots old or more (nothing but ops 16, 22 and 23 takes such a price, and not for long), and op 21 again when a close ran out unfilled, after 150 slots. So a server may send one that the keeper sends as well; one lands, and the other costs its fee. The status page says so (`keeper.worked`): set an alarm on it when it goes on, a single one may be a server that was faster than the keeper.

Measured with 12 attacks, each with the keeper dying at 10 moments, with an earlier controller (c30; worst loss of the pool's money): nobody 100 %; only openings stopped, after 27, 45 or 100 slots, 100 %; somebody does the work after 60 slots 19.6 %,
after 100 slots 56.9 %, after 150 slots 100 %; the keeper in time 17.3 %, 45 slots late 18.6 %. So `work` belongs at about 40 slots and `slots` at about 60: with a keeper 27 slots late nothing waited longer than 27 in our runs. It does not replace a
second keeper on another host: servers next to the keeper fail with it.

`orders-silent-traps.ts` has the servers alone against somebody who works against them: a seat with a wish of its own (op 15, one millionth or all of it, once or again and again), closes that were marked and ran out, a pool full of refused ops, wrong slots, empty
seats. Worst loss 17.7 %; the first version of these files lost 100 % to each of the first three.
One person on both sides whose losing side leaves seat by seat (`orders-sides.ts`, price x100) takes 1.8, 2.0 and 3.3 % of the pool from servers that work alone, with 1, 2 and 5 seats a side; when each winner was asked and closed before the next, it was 1.8, 13.6 and 17.1 %.
One person on both sides who also chooses when the pushers agree (`closed-swing.ts` with AGE=62 SRV=21) takes more from servers that work alone than from a keeper on time: 20.7 % of the pool at x100, 22.4 % at x300, 24.2 % at x1,000, in place of 17.1, 17.3 and 17.5 %. Whoever chooses every post against a seat that the pool has to close moves the mark by 1 % while one server looks every 21 slots, by up to 7.5 % when they also take the close back or begin with a price that is too old, and by 7 % with a look every 60 slots.

**The figures below assume pushers that agree on nearly every price they post.** Somebody who also chooses when they agree wins a little more, because the mark then moves 10 % at a time: 17.1 % of the pool at x100, 17.3 % at x300, 17.5 % at x1,000 with a keeper on time (20.1, 21.2 and 22.2 % with one that comes once in 27 slots), in place of 16.9, 16.9 and 17.0 % (`closed-swing.ts` with AGE=62).
`orders-attack.ts` looks for a way round both sentences with random moves of somebody who has all the money, many seats and the price in their hand. `orders-sides.ts` measures one person who holds both sides, lets the price run and then
leaves with one side in parts, while the price goes on (pool 50,000):

| the price goes to | keeper late by | one seat a side | two | five |
|---|---|---|---|---|
| x10, x50, x100, x300 | 0 slots | 0.0 % | 0.7 % | 2.5 % |
| the same | 18 slots | 0.4 % | 1.3 % | 4.2 % |
| the same | 27 slots | 0.7 % | 1.8 % | 5.2 % |
| x0.05 | 0 to 27 slots | 0.3 % | 0.3 % | 0.3 % |

(The largest loss of the pool in each run. One seat leaves after the other, each in the largest parts that the program takes.) **Smaller or earlier parts cost the pool more:**

| the losing side leaves | keeper on time | 27 slots late |
|---|---|---|
| at the top, 7 seats a side | | 7.5 % |
| at the top, a seat in 40 parts, x100 | 9.7 % | 13.7 % |
| a first part early, the rest in many parts on the way up, x100 | 16.9 % | 18.9 % |
| the same, x300 | 16.9 % | 19.7 % |
| the same, x1,000 | 17.0 % | 20.6 % |
| the same, x3,000 | 17.0 % | 21.4 % |
| the same, x6,000 | | 21.9 % |

(`orders-sides.ts`, `closed-swing.ts`.) This is what we measured, not a limit: with a late keeper every such part costs a little, so the further the price runs, the more it adds up: about half a percent more each time the price doubles, 27 slots late (tried from 100 to 6,000 times). With a keeper that looks only every 45 slots 20.9 % at x100 and 24.0 % at x1,000, every 72 slots 22.2 % and 26.7 %. The settings of the attacker are those that took most, out of about 250 that were tried on earlier files. Without op 23 the same person took 56 % at x300 with the other closes 18 slots late and 86 % with them 27 late: the keeper has to send all four.

**The most that we found** (`closed-chase.ts`): the person lets the pushers agree only once in 150 slots, so the mark can go a tenth at once, leaves with a part right after a look of the keeper, and then lets them agree. The pool holds that part over the jump until the next look (108 runs, for the best of them):

| the keeper looks | x100 | x1,000 |
|---|---|---|
| in every slot | 18.7 % | 19.9 % |
| every 5 slots | 20.5 % | 22.7 % |
| every 15 slots | 25.9 % | 31.9 % |
| every 25 slots | 30.8 % | 37.9 % |
| every 50 slots | 31.1 % | 38.6 % |
| every 75 slots | 30.3 % | 37.7 % |

It needs the power over every price of the token, both sides of the market, and 8,000 to 12,000 slots (32 to 48 minutes). Our own keeper looked every 5 slots in the middle and never left more than 25. No limit is proved for longer runs.
With both sides half full before the price moved, short leaves in between and one last push of 80 %, a day cost 21 % (on an earlier file, whose closes came later).

Proved (`pushes_take_a_tenth`, about rounds in which one side is opened within the size rule and the price moves; without funding, and for one side at a time): moves of up to 50 %, however many, however slow, with any number of wallets, take at most a tenth of the pool plus what the book forgets meanwhile. Measured on
the program files with the review's script (`e2e/rw/orders-week.ts`, pool 50,000):

| the price goes up and back 12 times by | before | now | in |
|---|---|---|---|
| 10 % | 14,826 left | 46,217 left | 0.4 h |
| 25 % | 536 | 45,657 | 0.9 h |
| 50 % | 1 | 45,360 | 1.6 h |
| 100 % | 0 | 40,884 | 2.8 h |
| 25 %, an hour between | 536 | 43,961 | 13 h |

One move, one side full: +10 % costs the pool 2 %, +50 % 10 %, a rug to zero 20 %; from about +83 % on the winners are closed, so a hundredfold costs about 17 %. One person on both sides who
leaves with one side at the top and lets the price turn: 16.8 % with a keeper on time, 17.1 % with one 27 slots late (`closed-dex.md`). On 7 days of real prices of the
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
   of the mark's way before Core's. Also left out: no position; a position worth no contract; it did not come from the pool (no record for all of it); the seat before has ended the market; and the pool does
   not hold the other side of all of it: on a public feed always, on a user's market only if the pool's money does not reach the opening margin of what it holds after the close and Core's fee for it. On a user's market a price of up to 150 slots is taken here, as
   long as the relay lets it move the mark; so do op 23 and the pool's close; an owner's wish wants one of the last 60.
2. It owes more than it has at the mark: Core Op 12, whatever the source says (anybody can do the same in Core). The buffer pays, and Core may end the market.
3. Else all of it is closed against the pool, at **the worse of the mark less Core's liquidation fee and the price of the market's own source now**, but never at a price that takes more than the
   seat's money (`under_pays_at_most`). A gain since its last settlement counts for 1, not here: it stays with the seat, and the pool bears that much more of a jump. The mark of a user token moves 0.9 % a step. In a crash it is above the price of the token, and closing at the mark would let the trader leave at an old
   price, which is what these pools were made against. In a slow fall both are the same: a trader at 5x keeps about half of his margin.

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
| who is dishonest | can do | earns |
|---|---|---|
| the trader | nothing after the order is sent, except take money out within the third of a second before it lands; the fill then fails, he has not seen the price, and after three of these in a day the servers take no more openings from the seat. Money that is back before the refusal is looked at counts too ("money-back"). Only what the chain shows to be his own doing counts (`ownDoing` in `server.ts`), also a wish that he took back at once with a new key ("ask-back"); money counts without what the position has won or lost, so a refresh by anybody is no withdrawal ("refresh"): not what the pool's limits, another server or somebody with op 21 brought about. After 20 refused fills in an hour, whoever caused them, a seat gets one try every ten seconds; closes are never locked | 0 |
| one server | delay or refuse; take the first signature of another server and not answer: then it has a whole fill in its hand, and with a trader who works with it it could look where the price goes. The servers pass every order on to each other, so the other two fill it themselves: in the test with real servers after half a second at most. Of two orders with one number the honest two sign neither once they know of both, so it never has a fill for each side. If the third server's word comes later than 250 ms, the hacked one can hold the only fill of one side, for 12 slots at most (about 1 try in 100 on a busy machine). A fill is never better than the mark and pays the spread, so half a second is worth something only in a jump. Who keeps a signature more than 5 times in an hour, and more than one in five, is asked only if no other server is connected (`rules.ts`, `Partners`; `e2e/rw/orders-servers.ts`). As the leader it chooses the limit, the refreshes, the slot and the block hash; the second signer refuses a limit under half of its own (openings), refreshes that do not fit the positions it sees, and a slot that is nearly over. A block hash that nobody knows costs an order about a second; whose fills fail that way more than 5 times in an hour, and more than one in five, gets no second signature while a better server is connected and has a price for the order (`coSign`, `better` in `server.ts`; "bad-lead"). One order counts once. A fill that came too late counts only if the leader left it under five slots (else it was the order's last slot, or the chain; "expired", "slow-chain"), one that nobody heard of only after the node was asked ("no-news"); only the server that has signed counts it, since it alone knows that the fill was sent. Its price counts as far as it has told it before the other one signs. Whose price is more than 0.05 % from the signer's own, or whose limit for an opening is under nine tenths of it, or whose price was on the bad side for the trader by more than 0.02 % in the middle of its last orders (ten of a day are enough), leads and signs only if nobody better is connected and answers within a quarter of a second (`off`, `Leaning`; "tax"). So a bad server takes at most 0.05 % of an order from the trader, for about ten orders at each of the other two; with one of them away, up to 0.5 % and half of the limit. With an old order of the same trader that was refused it can hold up the next one until the old one's last slot, some seconds; a close on chain needs no server |
| two servers, or two stolen keys | sign any price within 1 % of the mark for openings, any for closes; a fill is never better for the trader than the mark, so what they can earn is what trading at the mark earned before until the guardian removes the key: on a user market at most what the loss book lets go (a tenth, a tenth a day, a fifth in one large move), on BTC, ETH, SOL about 50 to 80 % of the pool a week; they can also drop the servers' own cap, not the feed's and not the pool's | see left |
| a trading key that was stolen | trade badly: spread, fees, up to the price the thief signs as the worst (openings within 1 % of the mark, closes within what the two servers sign) | not the money: it cannot leave |
| somebody without a position, against the servers | send orders that wait for a number or a slot, open many connections. A seat has 6 places for orders that wait, the last 1,000 of 5,000 are for closes of seats the server knows. Only a key that may trade for the seat gets one of them. An order with another key waits in a room for strangers (8 for each address) until the seat has been read once more, since the key may be new, and then it is refused ("fakes"); each address has five such reads at once and one in two seconds ("new-key"). An address (an IPv6 network of 64 bits) has 40 connections and 40 messages a second, if the server is told in which header its proxy names the caller (`via`, for Cloudflare `cf-connecting-ip`); **without `via` behind a proxy on the same machine there is no limit for an address**. Openings that are too small never reach the node, and closes of known positions have their own reads ("reads"). Two servers whose clocks are 5 s apart or more do not sign with each other: each says its time every 10 s, the status page shows how far the others are from it (`clocks`), and from 3 s on the log does. An order needs two slots until its last one. A signature is checked last and once; a wrong one ends the connection. Whoever has some tens of addresses can still use up the 100 new seats a second (40 addresses kept 1 of 8 holders, whose seats the servers did not know, from closing through them in three tries, 3.9 s; about 25 should do by the limits; a close on chain does not need the servers); seats that the server knows do not feel it ("crowd", "address") | 0 |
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
1. **Who can move a token's price can win a tenth of the pool from it, and a tenth more a day; in one long run about a sixth, and more when they hold both sides, the more the seldomer a keeper looks (at 1,000 times 22.7 % with a look every 5 slots, 38.6 % every 50; no limit proved). If nobody looks for more than 75 slots again and again, all of it** ("Whoever can move the price"). Pushing pays at every size that anybody would trade. The servers' cap
   (10 % of the depth of the token's pools, the lowest of the last day) limits it further on thin tokens.
2. **All three servers away: no opening.** Closing takes 13 to 18 s on Pyth markets, 10 to 20 s on ours (calculated from the waits and the time between two prices, not measured), while the price is within 10 % of the mark; also while the pool closes winners. If the pool marked the seat before its owner asked, the time counts from the owner's own request.
3. **After a jump of more than 1 % openings wait** until the mark is near again. Closes against the pool do not, as long as Core's band and the pool's margin allow them.
4. **Closing a seat gives back the rent of the seat and its portfolio, not that of the pool's record** (0.0014 SOL). **A seat that is still owed a gain from a market with bad debt cannot be closed** (Core 119). Its money can be taken out.
5. **The servers see orders before they are filled.** They could trade on it elsewhere. Orders wait a third of a second there.
6. **A trader under the margin line can lose all of what is left**, when the source's price is far on the other side of the mark in the moment of the close. Whoever pushes the price down to there takes it
   from them; the push must hold for as long as the mark needs, 36 to 60 s for 10 %. If the pool is on the same side as the trader on a public feed, the position goes on until it is broke.
7. The points of `docs/risk-known-limits.md` on the pool's money, on terms and on the end of a market stay.
