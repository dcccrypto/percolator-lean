# Pool orders: a fill at the first price made after the order

Program: `Companions/PoolOrders.lean` (ops 10 to 20 of the RiskController; every other op goes on to `RiskController.lean`). Client: `client/orders.ts`. Price
server: `orders-server/`. Proofs: `Companions/PoolOrdersVerify.lean`. Tests: `e2e/rw/orders.ts`, `e2e/rw/orders-fuzz.ts`, `e2e/orders-server-unit.ts`, `e2e/speed/`.
A pool that `InitRisk` makes is of version 8 and trades only like this: op 1 answers 1040. Older pools keep op 1.

## Why
A pool that fills at the mark sells a price that is already old. A bot that reads the token's own market takes it: on 15 recorded thin tokens the best simple bot
won 20 % of a pool in 1.6 hours. Filled at the next price the same bots lose (numbers below).

## The two ways
**Fast.** The trader signs an order (96 bytes, Ed25519). Three price servers each wait for the first price made after the order reached them. One builds a
transaction with the order, its price and that of a second server; both sign the whole transaction. One transaction, one block. Nothing is written down before,
nothing is locked, nobody is fined.
**Without our servers: closing only.** `AskClose` writes the wish down. Anybody settles it (`SettleClose`): on a Pyth market at the one update that is the first of
its feed 3 s later; on a market of our own pushers at a price whose oldest counted post was made at least 15 slots after the wish. After 10 s the trader may
drop it, free. Opening needs the servers.
If no price comes at all, Core's wind-down (after `maxStaleness`) is the last way out, as before.

## Price of a fill
Base = the worst for the trader of the two signed prices and the mark. A close of what was opened with the pool: base. Everything else: base x (1 + spread + crowd fee),
rounded against the trader; the crowd fee grows with the open interest of the side against the smaller of the pool's size and the cap, and the cap follows the
depth of the token's own pools. Core's trade fee comes on top.

## What the program checks at a fill
| | code |
|---|---|
| the order's signature: instruction 0 is Ed25519, one signature, all in place, over these 96 bytes | 1043 |
| the signer is the wallet or one of four trading keys of the seat, not past its last slot | 1044 |
| the seat belongs to this pool and owns the portfolio; the order names this seat | 1041 |
| the number: the next one, or for a resting order a free one of the 64 of its window | 1045 |
| the order's last slot; the prices were seen at most 10 slots ago, not in the future, not before the order | 1046 |
| two different live keys of the pinned pusher set signed the transaction | 1047 |
| the two prices are within 0.50 % of each other | 1048 |
| an opening: both within 1 % of the mark | 1050 |
| a trigger: both prices have reached it | 1054 |
| reduce-only closes, never opens or turns | 1043 |
| the worst price of the order | 1049 |
| open interest of the pool within the cap that the servers name | 1051 |
| no close is asked on chain | 1042 |
| the pool's own limits: size, leverage, lock | 1024, 1025, 1035 |

## Accounts
A **seat** is an address of the program for one wallet and one pool; it owns a Core portfolio that is used in this one market. So a trader cannot make his own order
fail or stall by what he does in another market, and trouble in one market does not block another. There is no shared margin. Only the wallet takes money out,
changes keys and closes the seat. A trading key can open and close, nothing else.

**Resting orders** (limit, stop loss, take profit): flag 4, a number of their own (from 2^63, 64 at a time, one bit each), any last slot, an optional trigger price
(flag 8: at or above, else at or below). A key that is removed ends all orders it signed. Op 20 ends any of the 64 or all. The program takes them now; the servers
do not hold them yet and answer `form`.

## Who can do what
| who is dishonest | can do | earns |
|---|---|---|
| the trader | nothing after the order is sent, except take money out within the third of a second before it lands; the fill then fails, he has not seen the price, and after several of these the servers take no more openings from the seat | 0 |
| one server | delay or refuse; name a price against the trader, within 0.50 % of the second server's and within the worst price of the order | 0, or if it is with the owner of the pool, up to 0.50 % of an order |
| two servers, or two stolen keys | sign any price within 1 % of the mark for openings, any for closes; a fill is never better for the trader than the mark, so what they can earn is what trading at the mark earned before (20 % of a thin pool in 1.6 h, one sudden jump up to the cap) until the guardian removes the key; they can also drop the servers' own cap: the limits of the pool still hold | see left |
| a trading key that was stolen | trade badly: spread, fees, up to the price the thief signs as the worst (openings within 1 % of the mark, closes within what the two servers sign) | not the money: it cannot leave |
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

**Why the slot matters.** With a price that is one slot older than what the bot sees, the bots win 17 % of a pool in 1.6 hours; with a price of the same slot or later
nothing (`LAG.md` of the lane). So the feed (`percolator-oracle-keeper`, `src/lean/orders-feed.ts`) knows from the first shreds when a slot begins and ends, and never gives an order the state
of a slot that was over when it arrived.

**No averaging of the fill price.** The mark is the average, and the fill is at the worse of both, so a short push of the token's price never makes a fill better. Averaging the
fill for 1, 2, 5 or 10 s on top saves an honest trader 0 to 5 bps and costs that much time; it did not take anything away from the bots. The same for deep and
thin tokens.

## Known limits
1. **Who can move the token's price can still take money from the pool.** He opens, lifts the price of the token, waits until the mark has followed (at most 10 % a minute), and
   closes at the mark. If nobody trades against him, lifting a constant-product pool by 10 % and back costs about 0.05 % of its depth, and at a cap of 10 % of the
   depth he wins 0.8 % of it; by 100 % (7 minutes, a fifth of the depth tied up) 9.8 %. Next-price fills do not change this. What bounds it is the cap, the money in the
   pool, and people who sell into the push. For real money the cap should be 5 % of the depth or less, and the depth must be one that cannot be pulled out (locked, or
   the lowest of the last hour): both are settings, not in this program.
2. **All three servers away: no opening.** Closing takes 5 to 10 s on Pyth markets, 10 to 20 s on ours.
3. **After a jump of more than 1 % openings wait** until the mark is near again. Closes against the pool do not, as long as Core's band and the pool's margin allow them.
4. **Closing a seat gives back the rent of the seat and its portfolio, not that of the pool's record** (0.0014 SOL). **A seat that is still owed a gain from a market with bad debt cannot be closed** (Core 119). Its money can be taken out.
5. **The servers see orders before they are filled.** They could trade on it elsewhere. Orders wait a third of a second there.
6. The points of `docs/risk-known-limits.md` on the pool's money, on terms and on the end of a market stay.
