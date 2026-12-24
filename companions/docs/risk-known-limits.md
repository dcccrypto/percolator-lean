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
2. **New positions are also filled at the lagging mark. Accepted for the devnet launch of 27 Dec 2026 only: test money, BTC, ETH and SOL.** Not
   accepted for user tokens and not for mainnet: there an opening order must first be refused while the source is ahead of the mark (the open gate,
   designed, not built). In short: a 5% jump can cost the pool about 4.4% of its money, a 30% jump about 29%; in a week without big jumps a bot
   can cost it 0.4 to 4% with a crank every 0.8 s, 2 to 9% with one every 5 s and 12 to 22% with one every 60 s (a model, below).
   An opening order gets the mark plus or minus the spread and crowd fee, kept inside Core's band; nothing compares it with the source. A trader can open in the direction the mark is still
   moving and close later. Measured on the launch terms (pool 20,000, mark moves 6 bps per crank, fee 10 bps, spread 20 bps, 1x):
   - source 100 to 105: the trader makes +838.60, the pool -883.48;
   - eight 5% moves: the pool -5,929.58. A 30% move: -5,887.89;
   - controls: no jump, the trader -145.10 and the pool +105.22; opened after the mark arrived, the pool +106.98.
   When it pays: an order up to half the pool pays no crowd fee, only 0.30% for the round trip (0.10% fee twice, 0.10% spread once), so it pays once source and
   mark are about 0.36% apart. Measured with 100 contracts: at 0.30% the trader loses 6.10, at 0.40% gains 3.90 and the pool loses 24.31. The pool
   loses more than the trader gains, because the trading fees do not go to the pool. An order that fills the whole pool pays only from more than
   0.73% on (199 contracts at 0.73%: -12.04).
   The weekly figures are a model on one week of BTC, ETH and SOL without big jumps (17-23 Dec, Binance 1 s prices, no Pyth delay or averaging): one
   bot that never misses, one position at a time, half the pool, opening at a gap of 0.36% to 0.50%. The trader's own gain is 0.3 to 2.1% of the
   pool at 0.8 s, 0.9 to 4.7% at 5 s and 6 to 10% at 60 s. Figures published before 24 Dec 19:30Z (0 to 0.6% and 4 to 5%) took 0.73% for every
   order and were too low.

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
