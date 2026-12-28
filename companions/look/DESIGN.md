# No order goes back after its price is public

Prototype, not for the devnet launch (there the door is a written limit, docs/pool-orders.md). Ops 27 to 29 in `Companions/PoolTaken.lean`.

## 1. What a look is worth, and who pays

Today a trader signs an order, two servers put a price beside it, and it lands about 0.3 to 0.5 s later. In between the price is known to the trader (they can read the token's pool as well as we can), and the order can still be made to fail:
money out, a new number or key, a wish to close, anybody's Crank (1049, 1050), the last room (1051), a second order. What is bought is a free option: keep the fill if the token has moved more than the costs since, drop it if not.

Replayed over 15 thin tokens, 35 hours, vault balances slot by slot, all costs of a round trip (1.1 %), a fill at the worse of mark and price:

| what the trader knows beyond the fill's price | worth of one look | looks kept | a kept one wins (mean; most) |
|---|---|---|---|
| 1 slot | 0.03 bps of the order | 0.03 % | 1.2 % (38 %) |
| 3 slots (today) | 0.10 | 0.08 % | 1.2 % (38 %) |
| 10 slots | 0.33 | 0.28 % | 1.2 % (40 %) |
| 10 slots, only after a move of 2 % in 10 s | 3.6 | 3.6 % | 1.0 % |

One look is worth next to nothing, but it is free and can be repeated: at one look each 0.8 s a side, with a tenth of the token's depth as stake, the middle token gives $450 an hour, Imagine $1,900 (an upper sum: every look taken, every stake fits).
On SOL-USD with 20 bps of cost it is worth nothing (0.0008 bps). **The pool pays,** that is, the creator and whoever has money in it; the servers pay the fees of the refused fills. The same orders without a choice lose 1.1 %.

## 2. Three roots against every door

A: **the chain takes the order first; its price is made after that** and anybody can bring it. B: a sum in the seat that is lost when a priced order fails by the trader's doing. C: two servers sign that they have the order before a price exists, and money leaves a seat only after a notice. (An equal delay for all closes nothing: the doors are used after the price, whenever it comes.)

| door | A take first | B bond | C receipt |
|---|---|---|---|
| money out, next wallet, seat closed | refused until the fill | costs the bond, if it is locked first | notice of 60 slots for every withdrawal |
| new number, new key, wish to close | the order is not asked again | costs the bond | must be made to wait as well |
| Crank up or down (1049, 1050) | mark and fee of the take count | **not provable: anybody may crank** | mark must be frozen: where, before it is on chain? |
| last room, accomplice, crowd fee (1051) | room is kept at the take | **not provable: another wallet** | **open:** nothing on chain keeps room |
| two orders, one number | the chain's order decides | both cost | with one hacked server **open**, also with 3 of 4 |
| accounts kept busy | the price stays the same one for 60 slots | the honest trader pays | open after 10 slots |
| one hacked server | can keep back its own signature, no more | can make honest traders pay | see above |
| honest: seconds | one landing and one to two slots more (section 4) | as today | as today, and 24 s for money out |
| honest: presses, refusals | the same press; refusals come before the price | must have the bond | the same press |
| one server down / two down | fills / the order ends after 60 slots, nothing lost | as today | fills with 2 of 3, not with 3 of 3 |

B is cheap (5 bps would end the value in every replayed moment) but only bounds the loss, and for two doors nobody can say who did it. **A is the only one that closes every row,** because it moves the decision to the one machine that nobody can hack or outrun.

## 3. The rule of root A

*What becomes of an order is a function of what the chain wrote down at the take and of one price that did not exist then.*

- **Take (27).** The signed order lands, anybody sends it. Everything that `FastFill` asks before and after its trade is asked here: money with 6 % to spare, room, limits, the pool's margin. The number is used. Written into the seat: quantity, worst price, mark, fee. The room is kept in the pool's account.
- **While it waits** (60 slots at most): no money out (1042), no wish, no second order, no closing of the seat. All else is allowed and changes nothing.
- **FillTaken (28).** The price is **the state of the token's pool at the end of the slot after the take**, signed by two servers; the program takes no other slot. It is compared with the mark *of the take*. Either it fills or this price ends the order (worst price, or more than 1 % from the mark); no gate is asked again.
- **EndTaken (29).** After 60 slots anybody frees the room.

Three rules that were missing at first, found with the model (`look/doors.py`, all orders of events, 3 servers, one hacked) or while writing:

1. **One exact slot, not "the first price that a server has".** Two honest servers that begin with different slots never sign together, and a hacked one picks between them.
2. **A server signs only beside its own price, equal to the unit.** The program lets two prices lie 1 % apart; a hacked server could name one that ends the order.
3. **An order that opens nothing at the take is reduce-only from then on.** The pool may close the position first, and the order would then open one that no gate has seen.

Model: with all rules nobody can choose (3,201 states with three honest servers, 1,409 with one down, 1,921 with one hacked). Each of nine weaker rules gives the choice back. Root C keeps a choice with one hacked server, with 3 of 3 and with 3 of 4.
Not in the model: accounts kept busy for longer than 60 slots, a fork that drops the take.

**Can a server name the state of one exact slot?** Yes: in the 35 hours of the replay one web-socket line of one node gave 136,663 pool writes, all in order; 99.9 % were there 0.11 s after the next slot began, and none came after the second next. So a server knows it at the latest two slots after it began, when the pool of the token is on the same chain as the program.
The feed of today does not say it (it reads three nodes for "a state at least 6 slots after the order").

## 4. What the prototype shows

RESULTS

## 5. What it needs before mainnet

- Proofs for the three new handlers as for ops 10 to 23, and the old doors' theorems again (the seat grows from 320 to 384 bytes: every seat is opened anew).
- Pools on public feeds: the room is kept in two words that only pools of users' tokens have free; and Pyth has a time, not a slot.
- The feed that names a slot. A rule for a token's pool that is written several times in the slot after the take: the last write of that slot counts. Nobody gains for themselves by it, since the fill is at the worse of mark and price, but they can make a stranger's order dearer or end it.
- Spam: a take that the chain refuses costs a server 5,000 lamports, and a take that fits keeps room for up to 24 s if the servers are silent.
- Left open by design: whoever keeps the pool's accounts busy for 60 slots can end an order after its price. That is 24 s of full blocks for one order, not one transaction.
