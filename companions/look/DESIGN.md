# No order goes back after its price is public

Prototype, not for the devnet launch (there the door is a written limit, docs/pool-orders.md). Ops 27 to 29 in `Companions/PoolTaken.lean`.

## 1. What a look is worth, and who pays

Today a trader signs an order, two servers put a price beside it, and it lands about 0.3 to 0.5 s later. In between the trader knows the price (they can read the token's pool as well as we can) and can still make the order fail: by any door of the table in section 2.
What is bought is a free option: keep the fill if the token has moved more than the costs since, drop it if not.

Replayed over 15 thin tokens, 35 hours, vault balances slot by slot, all costs of a round trip (1.1 %), a fill at the worse of mark and price:

| what the trader knows beyond the fill's price | worth of one look | looks kept | a kept one wins (mean; most) |
|---|---|---|---|
| 1 slot | 0.03 bps of the order | 0.03 % | 1.2 % (38 %) |
| 3 slots (today) | 0.10 | 0.08 % | 1.2 % (38 %) |
| 10 slots | 0.33 | 0.28 % | 1.2 % (40 %) |
| 10 slots, only after a move of 2 % in 10 s | 3.6 | 3.6 % | 1.0 % |

One look is worth next to nothing, but it is free and can be repeated: at one look each 0.8 s a side, with a tenth of the token's depth as stake, the middle token gives $450 an hour, Imagine $1,900 (an upper sum: every look taken, every stake fits).
On SOL-USD it is worth nothing. **The pool pays,** that is, the creator and whoever has money in it; the servers pay the fees of the refused fills.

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
| honest: seconds | about 1 s more in the harness (section 4) | as today | as today, and 24 s for money out |
| honest: presses, refusals | the same press; refusals come before the price | must have the bond | the same press |
| one server down / two down | fills / the order ends after 60 slots, nothing lost | as today | fills with 2 of 3, not with 3 of 3 |

B is cheap (5 bps end the value in every replayed moment), but for two doors nobody can say who did it. **A is the only one that closes every row,** because it moves the decision to the one machine that nobody can hack or outrun.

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

Model: with all rules nobody can choose (three honest servers, one down, one hacked; 1,409 to 3,201 states each). Each of nine weaker rules gives the choice back. Root C keeps a choice with one hacked server, with 3 of 3 and with 3 of 4.
Not in the model: accounts kept busy for 60 slots, a fork that drops the take (section 5).

**Can a server name the state of one exact slot?** Yes: in the 35 hours of the replay one web-socket line of one node gave 136,663 pool writes, all in order; 99.9 % were there 0.11 s after the next slot began, and none came after the second next. So a server knows it at the latest two slots after it began, when the pool of the token is on the same chain as the program.
The feed of today does not say it (it reads three nodes for "a state at least 6 slots after the order").

## 4. What the prototype shows

The three handlers run in the real program (lean-svm, 210 KB, all four certificates CERTIFIED) with the real Core and token pool in LiteSVM; three real server processes; the reviewers' harness with 280 ms to land.

| | program and servers of before (control) | take first |
|---|---|---|
| doors, one row each on the chain (`e2e/rw/look-doors.ts`) | 18 of 20 open | 20 of 20 shut |
| the servers' looks given up after the price | 7 of 8 | 0 of 8 |
| two orders with one number, one hacked server | open (aw25 H1, on server.ts) | 0 of 8 a choice |
| reviewers: next wallet; Crank; Crank down; crowd fee; new number | 27 of 29; 4 of 4; 4 of 4; 5 of 8; 26 of 28 | 0 of 26; 0 of 5; 0 of 4; 0 of 8; 0 of 5 |
| hacked server: silent, keeps signatures, names a bad price, is one unit off, prices before the take | not run | every order filled at the right price |
| an order fills after (three servers / one down or hacked) | 0.40 s / 0.58 s | 1.21 s / 1.93 s (worst 1.5 / 2.2) |
| compute; fee of the servers | one transaction, 15,000 lamports | take 11,000 + fill 17,500 CU at most; 20,000 lamports |

- Search: 1,343 random orders among random cranks, transfers, closes and other traders; each ended exactly as its take and its price say, and the room added up 7,759 times. A model told one lie is noticed. Five weakened programs (mark of now, no room, opens later, money leaves, any slot) are each caught by the row meant for them.
- 40 orders at once: middle 1.4 s, worst 2.1 s. Two servers down: nothing fills, the order ends after 60 slots and the money can leave.
- **What honest traders pay is 0.8 to 1.4 s in this harness.** The control has a feed without a wait there; the feed we run today waits 6 slots (about 2.1 s), so with a feed that names the slot the new way may be no slower in life. That is an estimate, not measured.
- The control rows are the reviewers' scripts, adapted by `look/adapt.py` (an order counts as filled when the chain says so, not when its number is used). Some of their FAIL lines stay, since they ask for strikes and waiting seats, which this design does not have.

## 5. What it needs before mainnet

- **Proofs** for the three new handlers as for ops 10 to 23, and the old doors' theorems again (the seat grows from 320 to 384 bytes: every seat is opened anew). None are written; what stands above is tested, not proven. The other suites have not run on the new seat size.
- **The feed that names a slot,** and a rule for a skipped slot. 0.11 % of slots had no block in the 35 hours, always four in a row; an order taken just before (about 0.03 %) has no price now and ends after 60 slots. Better: the first *block* after the take, which the program can read from SlotHashes.
- **Pools on public feeds:** the room is kept in two words that only pools of users' tokens have free; and Pyth has a time, not a slot.
- **The last write of that slot counts.** Nobody gains for themselves by it, since the fill is at the worse of mark and price, but they can make a stranger's order dearer or end it.
- **What server.ts has and this server does not:** limits for messages, addresses and money, strikes, resting orders; and a keeper job for `EndTaken`. A refused take costs a server 5,000 lamports; one that fits keeps room for up to 24 s if the servers are silent.
- **Words in the app:** "refused" by one server is not final; another may land the order until its last slot (the answer carries `until`).
- **Limits of the prototype:** a pool whose fee can pass 3 % is refused at the take; an order that turns a position round is reduce-only if the pool closes that position first.
- **Left open by design:** whoever keeps the pool's accounts busy for 60 slots can end an order after its price. That is 24 s of full blocks for one order, not one transaction. And a fork that drops the block of the take gives that one order back, with its price told; waiting for "confirmed" before a price is told closes it, for about half a second to a second more.
