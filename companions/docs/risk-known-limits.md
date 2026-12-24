# RiskController: known limits, for traders and LPs

Applies to `Companions/RiskController.lean` on the rewritten Core. The pool is the LP portfolio that trades against holders. Numbers are from runs
of the council of 24 Dec 2026 on a local simulator, in test dollars. This page lists limits, not guarantees.

## The price is the mark, and the mark can lag

The controller prices every order from the market's mark (`quotePx`). The mark moves by limited steps per crank, so after a jump it is behind the
source until enough cranks have landed. Every order that gives the pool new contracts needs a check first (`FeedCheck`, `docs/risk-spec-2.11.md`, "The
open gate"): the mark is no further from the source than the pool's spread, at most 0.30 %. Rows below: `e2e/rw/opengate.ts`; launch terms, pool 20,000.

1. **OPEN: a loser may close at a lagging mark, and the pool pays the difference.** A close that the holder's record covers fills at exactly the mark,
   needs no check, and no pool check runs after it (`postFillGate` returns first). The amount is the gap between mark and source times the size closed. The
   LP lock's stress band (`padBps`, the pad) does **not** limit it. **The gate does not stop this.** Somebody who has held both sides since before
   the jump closes the losing one at the old price and keeps the winning one. With 200 contracts a side he pays 231.70 to be in. The source falls to 95:
   he wins 756.30 in all and the pool makes -836.29; to 90: 1,756.30 and -1,836.29; to 70: 5,756.30 and -5,836.29 (rows `STR`).
2. **New positions behind the source: closed by the gate**, for markets on a Pyth feed and on a pusher feed. Before it, a jump from 100 to 105 cost the
   pool 880.40 and eight moves of 5 % 5,912.79. With it the pool keeps its fees: +68.42 and +510.56, and the trader loses (rows `LAG`, `SIL`, `REP`).
   That a fill is never better for the trader than the public price is proved (`Companions/OpenGateVerify.lean`, `never_behind_the_source`).
   What this costs and what it leaves:
   - **After a jump nobody can open for a while**, in either direction: until the mark has almost arrived: it takes 81 cranks for 5 %, 437 for 30 %
     (rows `LAG`). It ends by itself.
   - **A position made in Core and closed into the pool counts as an opening**, also when the order is reduce-only. While the gate is shut it can only
     be closed against another trader (rows `ROUTE`). What was opened with the pool closes in every state of the source (rows `CLOSES`).
   - **OPEN: the source is late too, and the gate only compares with the last price on chain.** Who watches the exchange opens before the next post and keeps
     the difference less 0.30 %. How often we post decides what the gate is worth. A model of one week without a large jump (BTC, ETH, SOL; a bot that
     never misses, half the pool per order, a crank every 5 s; `tools/open-gate-model/early.py`), loss of the pool in 7 days:

     | a Pyth price on chain every | without the gate | with it |
     |---|---|---|
     | 1 s | 4.8 to 9.8 % | nothing |
     | 20 s | 11.0 to 17.2 % | 10.0 to 14.1 % |

     The bot may also post a price itself that is some seconds old. The gate takes one of up to 40 s, or the relay's `maxSourceAge` if that is less. With our post
     every 20 s, a limit of 2 s would leave 4.0 to 7.7 % (`age.py`); every order would then have to bring its own fresh price. It is a model, not a
     test on the program.
     On a pusher feed the price is an average: with a spread of 0.2 % he keeps 2.7 % of the order at a jump of 3 % (`usermarket.ts`, rows `J2`).
     An order priced by a later post would end all of this (`docs/open-gate-later-price.md`) and does not exist.
   - **At the edge of the band the pool is a little down.** It pays Core's fee of 0.10 % itself. An order at a gap of 15 bps costs the trader 1.50 on $1,000 and
     the pool 0.50 (rows `SMALL`). Nobody wins by it.
   - The gate is shut 0.3 to 0.6 % of the time with a crank every 5 s, 2 to 3 % with one every 20 s (`band.py`, the same week).
   - **A market without positions** may rest up to 0.25 % from the source without a crank. With a spread of 0.2 % a first order can then be refused
     until somebody cranks; the crank may stand in the same transaction (rows `EMPTY`).
   - **A pool with a very small spread is often shut**: the band is the spread. With a spread of 0 the mark must equal the source (rows `EDGE`).
   - **A market whose price does not come from FeedRelay gets no openings through the pool**, for example one on an OracleAdapter (ETH/BTC) or on
     its maker's own key: there is nothing to compare with (rows `SRC`).
   - Users who trade with each other directly in Core are not checked.

   **The program of the devnet launch of 27 Dec 2026 is from before the gate.** There point 2 was accepted, for test money and for BTC, ETH and SOL only. It is
   not accepted for user tokens and not for mainnet. In short: a 5 % jump can cost the pool about 4.4 % of its money, a 30 % jump about 29 %; in a week
   without big jumps a bot can cost it 0.4 to 4 % with a crank every 0.8 s, 2 to 9 % with one every 5 s and 12 to 22 % with one every 60 s (a model: BTC,
   ETH and SOL, 17-23 Dec, Binance 1 s prices, no delay of the Pyth price; one bot that never misses, one position at a time, half the pool, opening at a
   gap of 0.36 to 0.50 %; it gains 0.3 to 2.1 %, 0.9 to 4.7 % and 6 to 10 %).
   When it pays there: an order up to half the pool pays no crowd fee, only 0.30 % for the round trip (0.10 % fee twice, 0.10 % spread once), so from a gap
   of about 0.36 %. Measured with 100 contracts: at 0.30 % the trader loses 6.10, at 0.40 % gains 3.90 and the pool loses 24.31. The pool loses more than
   the trader gains, because the trading fees do not go to the pool. An order that fills the whole pool pays only from more than 0.73 % on.

   Which markets can get such a pool on that stack: the Launcher verifies only markets priced from feeds in its registry: one feed through a
   FeedRelay (`checkRelayOracle`), or through an OracleAdapter one feed or one divided by another, such as ETH/BTC (`checkAdapterOracle`). Only the
   protocol's key adds a feed; on 24 Dec the registry held the Pyth feeds of SOL, BTC and ETH and nothing else. **The controller does not ask for a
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
5. **A creator can set terms that lose his own pool's money.** `InitRisk` does not refuse a spread close to 2^64: the sum `spread + util` wraps and the
   pool then quotes 1% on the wrong side of the mark. Measured: ten round trips cost such a pool 704 (control: it gains 64). Nobody else's pool is
   touched, and the LongTailVault refuses such a controller (1125). Before you put money into somebody's pool, read `spreadBps`: more than 10,000 is
   never a real spread. The fix is one line and ships with the open gate.
