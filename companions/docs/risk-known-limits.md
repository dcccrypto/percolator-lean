# RiskController: known limits, for traders and LPs

Applies to `Companions/RiskController.lean` on the rewritten Core. The pool is the LP portfolio that trades against holders. Numbers are from runs
of the council of 24 Dec 2026 on a local simulator, in test dollars. This page lists limits, not guarantees.

## The price is the mark, and the mark can lag

The controller prices every order from the market's mark (`quotePx`) and does not read the price source. The mark moves by limited steps per crank,
so after a jump it is behind the source until enough cranks have landed.

1. **A loser may close at a lagging mark, and the pool pays the difference.** A close that the holder's record covers fills at exactly the mark, and
   no pool check runs after it (`postFillGate` returns first). The amount is the gap between mark and source times the size closed. The LP lock's
   stress band (`padBps`, the pad) does **not** limit it. Measured with 200 contracts a side and pad 4,000 (40%): source falls to 50, the pool makes
   -10,007.99 (control without the fall: -10.00).
2. **OPEN: new positions are also filled at the lagging mark.** How this will be handled is not decided. An opening order gets the mark plus or minus
   the spread and crowd fee, kept inside Core's band; nothing compares it with the source. A trader can open in the direction the mark is still
   moving and close later. Measured on the launch terms (pool 20,000, mark moves 6 bps per crank, fee 10 bps, spread 20 bps, 1x):
   - source 100 to 105: the trader makes +838.60, the pool -883.48;
   - eight 5% moves: the pool -5,929.58. A 30% move: -5,887.89;
   - controls: no jump, the trader -145.10 and the pool +105.22; opened after the mark arrived, the pool +106.98.
   It pays only while source and mark are more than about 0.73% apart. A model on one calm week of BTC, ETH and SOL (17-23 Dec, Binance 1 s prices,
   no Pyth delay or averaging) gives 0 to 0.6% of the pool per week with a crank every 0.8 s and 4.3 to 5.0% with one every 60 s. It is a model, and
   the week had no large jump.

   **Not so in markets of users on a pusher feed** (Core's `maxMoveBps` 90). There every order that can open needs a check in the same slot that
   the mark is within 0.3 % of the pushers' price and that this price is at most 100 slots old (`docs/risk-spec-2.11.md`, "User markets"). That price
   is an average and late itself: who sees the pools first still wins most of a jump (measured: 2.7 % of the order at a jump of 3 %, spread 0.2 %).
   Point 1 is the same there, and a crash takes longer to reach the mark.

## The pool's money can be locked

3. **One open unit blocks `LpWithdraw`.** While any holder has a record (`rcLong` or `rcShort` not 0) and the market is ACTIVE, `LpWithdraw` is
   refused with 1036, whatever the amount; 0.000001 contract is enough. Lowering the pad is refused the same way. This is a recorded design
   decision (`docs/risk-spec-2.11.md`, "The LP lock while records are open"). An LP cannot close a holder's position. What the code leaves:
   - wait until every holder has closed;
   - call `SyncRec` (anybody may) for a record whose position is gone or smaller, for example after a takeover or a move to another trader;
   - once the market is no longer ACTIVE, 1036 does not apply. Core lets anybody start the wind-down only when the price is older than the market's
     `maxStaleness`, so an LP cannot do it while cranks keep the price fresh. After a wind-down the size limit and LP lock still apply to what
     stays (1029).
