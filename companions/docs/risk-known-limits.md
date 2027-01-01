# RiskController: known limits, for traders and LPs

Applies to `Companions/RiskController.lean` on the rewritten Core. The pool is the LP portfolio that trades against holders. Numbers are from runs
of the council of 24 Dec 2026 on a local simulator, in test dollars. This page lists limits, not guarantees.

**Since the priced orders (`docs/pool-orders.md`) a new pool (version 8) fills nothing at the mark: every order gets the first price made after it, and
op 1 answers 1040. Points 1 and 2 below, and the summary that follows, are about pools of version 7 and older. For such a pool on a user's market the relay does not move the mark any more while there are positions (984, since 26 Dec 2026).** Point 1 of `docs/pool-orders.md`
(somebody who moves the token's price himself) is what is left of them.

**A new pool of a user's market stands in a closed dex: what we measured there is in `docs/closed-dex.md`. Pools made before stay in the open dex.**

**In short, for the devnet launch of tokens without a Pyth feed (test money).** Somebody puts his own money into the pool of a token. A bot that sees
the price move before our servers post it can win from that pool again and again. **On 15 real thin tokens, recorded for two hours, a model bot took 23 % of the pool on average, on one token 86 %** (point 2). A sudden jump that the price servers have not
seen yet is lost, less the spread and the fee. **Whoever can move the token's own price, for example its maker, can empty the pool in less than an hour.** **Put into such a pool only what may be gone.** The collateral of traders does not go this way. Money in a market's insurance pool can be lost in a crash (`docs/launcher-known-limits.md`, point 8).

## The price is the mark, and the mark can lag

The controller prices every order from the market's mark (`quotePx`). The mark moves by limited steps per crank, so after a jump it is behind the
source until enough cranks have landed. Every order that gives the pool new contracts needs a check first (`FeedCheck`, `docs/risk-spec-2.11.md`, "The
open gate"): the mark is no further from the source than the pool's spread, at most 0.30 %. Rows below: `e2e/rw/opengate.ts`; launch terms, pool 20,000.

1. **OPEN: a loser may close at a lagging mark, and the pool pays the difference.** A close that the holder's record covers fills at exactly the mark,
   needs no check, and no pool check runs after it (`postFillGate` returns first). The amount is the gap between mark and source times the size closed. The
   LP lock's stress band (`padBps`, the pad) does **not** limit it. **The gate does not stop this.** Somebody who has held both sides since before
   the jump closes the losing one at the old price and keeps the winning one. With 200 contracts a side he pays 231.70 to be in. The source falls to 95:
   he wins 756.30 in all and the pool makes -836.29; to 90: 1,756.30 and -1,836.29; to 70: 5,756.30 and -5,836.29 (rows `STR`).
   **He need not hold anything while he waits.** His record at the pool stays when he hands the position to another wallet in Core and that one closes it. The record still counts as cover: after the
   jump he takes the position again in Core at the old mark and closes it into the pool, also while the gate is shut. He wins the same as above, less 10 on 5,000 contracts. Once somebody has called
   `SyncRec` for that record (anybody may) it is refused (1031).
2. **New positions behind the source: closed by the gate**, for markets on a Pyth feed and on a pusher feed. Before it, a jump from 100 to 105 cost the
   pool 880.40 and eight moves of 5 % 5,912.79. With it the pool keeps its fees: +68.42 and +510.56, and the trader loses (rows `LAG`, `SIL`, `REP`).
   That a fill is never better for the trader than the public price is proved (`Companions/OpenGateVerify.lean`, `never_behind_the_source`).
   What this costs and what it leaves:
   - **After a jump nobody can open for a while**, in either direction: until the mark has almost arrived: it takes 81 cranks for 5 %, 437 for 30 %
     (rows `LAG`). It ends by itself.
   - **A position made in Core and closed into the pool counts as an opening**, also when the order is reduce-only. While the gate is shut it can only
     be closed against another trader (rows `ROUTE`), unless an old record covers it (point 1). For what was opened with the pool the gate asks nothing when it closes, in every state of the source (rows
     `CLOSES`). The pool must still be able to take the position over: point 9.
   - **OPEN: the source is late too, and the gate only compares with the last price on chain.** Who watches the exchange opens before the next post and keeps
     the difference less 0.30 %. How often we post decides what the gate is worth. A model of one week without a large jump (BTC, ETH, SOL; a bot that
     never misses and also picks its moment to close, half the pool per order, a crank every 1 or 5 s; `tools/open-gate-model/week.c`, `week.log`), in 7 days:

     | a Pyth price on chain every | a stranger's best bot wins | the pool loses to it | the pool loses to its creator's own bot |
     |---|---|---|---|
     | 1 s | 4 to 10 % | more than that | 43 to 64 % |
     | 20 s | 11 to 20 % | 25 to 40 % | 72 to 94 % |

     **On 24 Dec our devnet posted every 30 s, which is worse than the last row and was not modelled.** At 20 s the gate changes nothing in these numbers. It stops the sudden jumps of the rows above. The same bot on the programs themselves, ETH, seven days, the pool set
     back to 20,000 each day: it wins 14.9 % and the pool loses 30.8 %; the creator's own bot took 13 and 15 % of the pool on the two days tried. An earlier version of this page
     said 10.0 to 14.1 %: that bot did not choose when to close.

     The bot may also post a price itself that is some seconds old. The gate takes one of up to 40 s, or the relay's `maxSourceAge` if that is less. With a post every 20 s and a limit of 2 s the pool would still lose 4.0 to 7.7 % to a bot that does not choose when to close (`age.py`); every order would then have to bring its own fresh price. It is a model, not a
     test on the program.
   - **A token on a pusher feed: its price is an average of about 25 s, so whoever watches the token's own pools is always ahead.** The spread is what
     protects the pool, so it is at least 1 % there: `InitRisk` and `SetDials` refuse less (1023). At a jump of 3 % he keeps 1.88 % of the order, at 6 % 4.86 %; at
     1 % he loses 0.10 % (`usermarket.ts`, rows `J2`). **Fifteen real thin tokens** (depth $18,000 to $1.4 million) were recorded for two hours on one evening. A model bot that fills
     at the mark, with a rule chosen on the other fourteen, half the pool per order, spread 1 %, the gate and a post every 5 s, took 23 % of the pool on average (standard error 7): less than half a percent on four of them, 2 to 15 % on five, 29 to 86 % on six
     (`tools/open-gate-model/thin-tokens.md`). At that pace such a pool is gone within a day. It is one evening and a model, not a run on the programs.

     Larger tokens over one week in the same kind of model (`tools/open-gate-model/week.log`; the last column is from an earlier run that is not in the tree):

     | stand-in | the bot wins | the pool loses to its creator's own bot | the same at a spread of 0.2 % |
     |---|---|---|---|
     | AAVE | 0.9 % | 1.4 % | 17 %, 107 % |
     | ZEC | 12 % | 20 % | 87 %, 291 % |
     | SOL with four times its moves | 50 % | 87 % | 506 %, 1,058 % |

     WIF and PEPE were like AAVE; on BONK a stranger wins 4 % and the creator's own bot takes 50 %. (More than 100 % means a pool that is filled up again.) What bounds a single loss is the feed's cap on what the pool opens; five markets on one token have it five times. Our launch server sets it by the depth of
     the token's own pools on the day of the launch; no program checks that, and nobody lowers it by himself when those pools get thinner.
   - **Who moves the token's price takes the whole pool.** He buys from the pool at the fair price, moves the token's own pools up by 25 % until the mark is there, closes, sells,
     lets the price fall back, closes, and again. The gate lets every one of these orders in, because mark and source agree. A pool of 50,000 with a cap of 20,000 had 41,619 left after 5 minutes,
     16,877 after 18 and 1,882 after 41; with moves of 50 % 1,013 after 41 minutes; a pool of 20,000 had 927 after 32. What it costs him to move the token's own pools for some minutes is not in
     these numbers. It decides whether he gains, not whether the pool loses.
     The owner accepted a loss of 1 to 87 % a week on 24 Dec 2026, for test money on devnet, with a warning in the app, never for mainnet. The two hours of real tokens and the loss to
     somebody who moves the price came later and are larger; he was told on 25 Dec.
     An order priced by a later post would end nearly all of this (`docs/open-gate-later-price.md`; in the same model the bot then gains nothing). It is not in this version.
   - **A check is good until the end of its slot.** If a new price, a pause, a halt or a lower cap lands in the same slot after the check, one order can still open on it.
     It is no more than an order that lands just before. The check is used up by one order.
   - **Retiring a source is not a halt.** `RetireSource` of the relay stops the price of a market, not the pool's openings: they go on while the last mark is near the source, until the price is older than
     `maxStaleness`. Whoever retires a source has to call `SetHalt` for its markets as well.
   - **At the edge of the band the pool is a little down.** It pays Core's fee of 0.10 % itself. An order at a gap of 15 bps costs the trader 1.50 on $1,000 and
     the pool 0.50 (rows `SMALL`). Nobody wins by it.
   - The gate is shut 0.3 to 0.6 % of the time with a crank every 5 s, 2 to 3 % with one every 20 s (`band.py`, the same week).
   - **A market without positions** may rest up to 0.25 % from the source without a crank. With a spread of 0.2 % a first order can then be refused
     until somebody cranks; the crank may stand in the same transaction (rows `EMPTY`).
   - **A pool with a very small spread is often shut**: the band is the spread. With a spread of 0 the mark must equal the source (rows `EDGE`).
   - **A market whose price does not come from an account in FeedRelay's form gets no openings through the pool**, for example one on an OracleAdapter (ETH/BTC) or on
     its maker's own key: there is nothing to compare with (rows `SRC`). The controller does not ask which program wrote that account. Somebody can make a market in Core
     with a relay program of his own; then the gate compares with his own price. Such a market is not from our Launcher.
   - Users who trade with each other directly in Core are not checked.

   **The controller that ran on devnet from 24 Dec 2026 (`b431e494`) is from before the gate.** It loses at least as much as the table: 25 to 40 % of the
   pool in a week to a stranger's best bot at a post every 20 s, not the 11 to 24 % on which the owner accepted it on 24 Dec; a 5 % jump costs it about 4.4 %, a 30 % jump about 29 %. BTC, ETH and SOL are our own test
   markets with our own pools, not offered to the public. The program of this tree has the gate.

   Which markets can get a pool: the Launcher verifies only markets priced from feeds in its registry: one feed through a
   FeedRelay (`checkRelayOracle`), or through an OracleAdapter one feed or one divided by another, such as ETH/BTC (`checkAdapterOracle`). Only the
   protocol's key adds a feed; on 24 Dec the registry held the Pyth feeds of SOL, BTC and ETH and nothing else. A market of a user's token has a pusher
   feed and is not verified; its feed must be one of our set (`FeedRelay`, `RootOff.pushSet`). **The controller does not ask for a
   verified market.** Whoever launches a market and never gets it verified, or makes one directly in Core, can price it from any source, set up a
   controller and put in money. The pool's money there is the creator's or that of people who choose to go there. A reader must check
   `isOurMarket`, not the existence of a pool.

## The pool's money can be locked

3. **One open unit blocks `LpWithdraw`.** While any holder has a record (`rcLong` or `rcShort` not 0) and the market is ACTIVE, `LpWithdraw` is
   refused with 1036, whatever the amount; 0.000001 contract is enough. Lowering the pad is refused the same way. This is a recorded design
   decision (`docs/risk-spec-2.11.md`, "The LP lock while records are open"). An LP cannot close a holder's position. What the code leaves:
   - wait until every holder has closed;
   - call `SyncRec` (anybody may) for a record whose position is gone or smaller, for example after a takeover or a move to another trader. A
     position that bankruptcies on its side have left worth no contract still counts as there: refresh the portfolio, call Core's `ClearPosition`
     (anybody may, both), then `SyncRec`;
   - once the market is no longer ACTIVE, 1036 does not apply. Core lets anybody start the wind-down only when the price is older than the market's
     `maxStaleness`, so an LP cannot do it while cranks keep the price fresh. After a wind-down the size limit and LP lock still apply to what
     stays (1029).

## Closing on an old price

4. **With a price older than `maxStaleness`, a close that makes the pool's position larger is refused (106) while the market is ACTIVE.** A close that
   makes it smaller lands. Anybody may then start the wind-down, and the refused close lands after it. The pool pays Core's fee of 0.10% on such a
   close, also in the wind-down; the holder pays nothing. The client's `buildExit` puts the wind-down in front of a whole exit.
5. **A creator can still choose terms that lose his own pool's money**: a small spread on a Pyth market, much leverage, a high limit. `InitRisk` refuses a spread of more
   than 100 %, less than twice the trading fee, and less than 1 % in a market of a user's token. Controllers from before this version were not checked for the first and the last:
   read `spreadBps` before you put money into somebody's pool.

## Opening can be blocked, and a market can end

6. **Somebody can use up the room of a pool.** The limit per side counts all open positions, also those that two wallets of one person hold against each other. Measured
   on a pool of 20,000: 201 contracts, 40 in fees and 4,020 of his own money locked; then openings are refused (1024). Closing is not affected, and the room is back when he closes or
   when the pool gets more money.
7. **The first unpaid loss ends a market whose buffer is empty** (Core's rule). In a new market a stranger can make such a loss on purpose for some cents. Then nobody can open
   there, and everybody closes in the wind-down. A deposit into the insurance pool at the launch makes it dearer, not impossible: the loss must be larger than the buffer. In a review test, against a buffer of 1 it took a position of 250 between two wallets of one person and a fall of just over 20 %, and cost him nothing; against a buffer of 100 the market stayed open.
   **A full buffer does not prevent it either** (Core's rule, percolator-lean#481): when a position is closed broke and almost nothing else is left on its side, Core ends the market, although the buffer paid the debt. In a test
   one person with three wallets and about 14 dollars ended a market with 5,000 in the buffer, and one with 100,000, at no cost. Everybody then closes in the wind-down at the last mark. If the mark was still on its way after a jump, that is an old price:
   in a test on a Pyth market the price went from 100 to 140 at once, the market ended at a mark of 122.08, and a winner of 20 contracts missed $358. The one who funds the pool can also take money out at once then. It has to be changed in Core.
8. **The mark of "verified" can be lost for a while** when a Pyth feed is quiet for some minutes or the mark is more than 2 % away from it. Anybody may remove it then, and anybody may set it again once the price is
   fresh. No money moves.

## After a large rise a winner may not get out at once

9. **The pool must have the margin to take a position over.** While other holders are on the other side, the close of a winner makes the pool's own position larger, and Core asks for
   its initial margin at the new price. The size limits prepare for a move of the pad (20 % in our launch terms), not for more. Measured, pool of 10,000, one holder long
   8,000 and one short 4,000 from 1: at 2 the long closes all; at 3 "close all" is refused (107), in pieces about 7,500 of 8,000 go; at 3.4 only about 4,800, and some 3,200 contracts worth 11,000 stay open. If the price comes back, that gain is gone. It ends when the pool gets money, when somebody takes the other side in Core, or in a wind-down, which cannot be started while
   the price is fresh. **A token that triples within minutes is not rare.**
10. **Somebody with a cent in the insurance pool can keep the highest leverage of new orders one step down** (4x to 3x in the test), by taking out a single share again and again:
   the controller reads every fall of the buffer as an unpaid loss (`noteBadDebt`). Closing is not affected and no money moves.
