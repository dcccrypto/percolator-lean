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
   Two wallets of one person can do this on purpose: one long, one short, opened before the move at 0.30% each. When the source jumps, the losing
   wallet leaves at the old mark for free and the winner stays. After that set-up it pays from a gap of 0.15% on (100 contracts each: wallets
   +9.00, pool -19.01); at 5% with 199 contracts each the wallets get +983.06 and the pool loses 1,002.97, 5.0% of its money.
   When a close makes the pool's own position larger, the pool also pays Core's trading fee of 0.10% on it (90 contracts at 100: 9.00).
2. **New positions are also filled at the lagging mark. Accepted for the devnet launch of 27 Dec 2026 only: test money, BTC, ETH and SOL.** That was
   decided on lower weekly figures (2 to 9%); the decision on the figures below is open. Not
   accepted for user tokens and not for mainnet: there an opening order must first be refused while the source is ahead of the mark (the open gate,
   built and under review, not on this stack). In short: a 5% jump can cost the pool about 4.4% of its money, a 30% jump about 29%. In a week without
   big jumps a bot can cost it 11 to 24% on a stack like ours, where a new price is posted about every 30 s; with a post every second and a crank every
   5 s it is 5 to 14% (a model, below).
   An opening order gets the mark plus or minus the spread and crowd fee, kept inside Core's band; nothing compares it with the source. A trader can open in the direction the mark is still
   moving and close later. Measured on the launch terms (pool 20,000, mark moves 6 bps per crank, fee 10 bps, spread 20 bps, 1x):
   - source 100 to 105: the trader makes +838.60, the pool -883.48;
   - eight 5% moves: the pool -5,929.58. A 30% move: -5,887.89;
   - controls: no jump, the trader -145.10 and the pool +105.22; opened after the mark arrived, the pool +106.98.
   When it pays: an order up to half the pool pays no crowd fee, only 0.30% for the round trip (0.10% fee twice, 0.10% spread once), so it pays once source and
   mark are about 0.36% apart. Measured with 100 contracts: at 0.30% the trader loses 6.10, at 0.40% gains 3.90 and the pool loses 24.31. The pool
   loses more than the trader gains, because the trading fees do not go to the pool. An order that fills the whole pool pays only from more than
   0.73% on (199 contracts at 0.73%: -12.04).
   The weekly figures are a model on one week of BTC, ETH and SOL without big jumps (17-23 Dec, Binance 1 s prices): one bot that never misses, one
   position at a time, half the pool. Pool loss in 7 days, first for a bot that closes as soon as the mark has arrived, then for one that holds until
   the next gap the other way:

   | price posted / crank | BTC | ETH | SOL |
   |---|---|---|---|
   | every 1 s / every 5 s | 4.5%, 8.5% | 9.3%, 14.2% | 5.7%, 6.7% |
   | every 30 s / every 5 s | 11.2%, 14.9% | 18.4%, 23.6% | 14.8%, 18.6% |
   | every 30 s / every 12 s | 11.8%, 15.7% | 19.3%, 23.3% | 16.3%, 20.4% |

   The trader's own gain is 1.8 to 14.6% of the pool. The same ETH week with a fresh price, run through the real programs, cost the pool 9.35% and
   11.77%. Lower figures published before (0 to 0.6% and 4 to 5%, then 2 to 9%) assumed a dearer order, then a fresh price every second and only the
   first bot. The loss is a drain on the pool's money; it does not touch the money of other traders.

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
