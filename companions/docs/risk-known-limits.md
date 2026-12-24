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
   - **The source is late too.** The gate compares with the last price on chain. Who knows the next one before it is posted can still open first and keep
     the difference less 0.30 %. On a Pyth market the price for an opening may be up to 40 s old, as old as our own poster may be late. On a
     pusher feed it is an average: with a spread of 0.2 % he keeps 2.7 % of the order at a jump of 3 % (`usermarket.ts`, rows `J2`). An order
     priced by a later post would end it (`docs/open-gate-later-price.md`) and does not exist.
   - How much that is on a calm market is modelled, not tested (`tools/open-gate-model/early.py`; one week of BTC, ETH and SOL with no large jump; a simple
     strategy, a better one wins more): with a post every 20 s and a crank every 5 s he makes between -0.6 and +0.34 % of the pool a week, without the
     gate +0.16 to +1.2 %. With a post every second he finds nothing. The gate is shut 0.3 to 0.6 % of the time then (`band.py`), and 2 to 3 % with a crank
     every 20 s.
   - **A market without positions** may rest up to 0.25 % from the source without a crank. With a spread of 0.2 % a first order can then be refused
     until somebody cranks; the crank may stand in the same transaction (rows `EMPTY`).
   - **A pool with a very small spread is often shut**: the band is the spread. With a spread of 0 the mark must equal the source (rows `EDGE`).
   - **A market whose price does not come from FeedRelay gets no openings through the pool**: there is nothing to compare with (rows `SRC`).
   - Users who trade with each other directly in Core are not checked.

   **The program of the devnet launch of 27 Dec 2026 is from before the gate.** There point 2 was accepted, for test money and for BTC, ETH and SOL only: a 5 %
   jump can cost the pool about 4.4 % of its money, a 30 % jump about 29 %. It is not accepted for user tokens and not for mainnet.

   Which markets can get such a pool on that stack: the Launcher marks a market as verified only when its FeedRelay reads a feed of the Launcher's
   registry (`checkRelayOracle`), and only the protocol's key adds one. The registry holds the Pyth feeds of SOL, BTC and ETH and nothing else, so a
   market launched there has one of these three prices. The controller itself does not ask for a verified market: whoever makes a market in Core with
   his own price key can set up a controller for it and put his own money in. The app does not list such a market and the keeper does not serve it.

## The pool's money can be locked

3. **One open unit blocks `LpWithdraw`.** While any holder has a record (`rcLong` or `rcShort` not 0) and the market is ACTIVE, `LpWithdraw` is
   refused with 1036, whatever the amount; 0.000001 contract is enough. Lowering the pad is refused the same way. This is a recorded design
   decision (`docs/risk-spec-2.11.md`, "The LP lock while records are open"). An LP cannot close a holder's position. What the code leaves:
   - wait until every holder has closed;
   - call `SyncRec` (anybody may) for a record whose position is gone or smaller, for example after a takeover or a move to another trader;
   - once the market is no longer ACTIVE, 1036 does not apply. Core lets anybody start the wind-down only when the price is older than the market's
     `maxStaleness`, so an LP cannot do it while cranks keep the price fresh. After a wind-down the size limit and LP lock still apply to what
     stays (1029).
