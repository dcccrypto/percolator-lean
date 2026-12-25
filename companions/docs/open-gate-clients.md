# The open gate: what clients and keepers must do

**Accounts.** Every order through the pool that is not a close of what was opened with the pool needs `FeedCheck` right before `Trade`, in the same
transaction: 72 bytes and 1,267 compute units more (587 to 659 bytes, 12,339 to 13,606 units; `e2e/rw/opengate.ts`, section `ticket`).
- `relayCfg`: the market's relay cfg, `oracleCfg` of the launch record.
- `feed`: `parseRelayCfg(relayCfg).sourceAccount`.
`client/risk-exit.ts`: pass both as `feedProof` in the pool's keys. `buildTrade` throws without it for an order that can open. `buildExit` adds the check only
when the holder's record does not cover the position, so an exit never waits for a price that it does not need.

**What to tell the user** (`priceGate(conn, keys)` reads the state; texts: `REFUSAL_TEXT` in `client/risk.ts`). On chain all of them are 1034:

| reason | text |
|---|---|
| `far` | The price is catching up. New positions open again when it has arrived: seconds, after a big jump minutes. This does not stop you from closing. |
| `old` | No fresh price right now. You can close, not open. |
| `no-price` | No price right now. You can close, not open. |
| `halted` | This market is paused for new positions. You can close. |
| `cap` | This market is full. (Below the price at which the market was made Core's own limit of contracts binds first: 114.) |

1033 means wrong accounts: a bug in the client. "You can close" is true for positions opened with the pool, not for those made directly in Core.

**Keeper.**
- Crank a market as soon as mark and source differ by 10 bps, also when it has no positions. (percolator-oracle-keeper `src/lean/rewrite/prices.ts`:
  `GAP_EMPTY_BPS` 25 becomes 10. It sends no orders to pools, so nothing else changes there.) At 25 bps in an empty market the first order is refused at a
  spread of 20 bps. Or the app puts the relay's crank before the order (`first` of `buildTrade`).
- The Pyth price must be posted at least every 40 s, or nothing opens. **That is the least, not the goal.** With a post every 20 s a bot that watches the
  exchange still takes nearly as much as without the gate; with one every second a bot that also picks its moment to close still takes 4 to 10 % a week (`docs/risk-known-limits.md`, point 2). Before real money:
  post every 1 to 2 s, or let the app post a fresh price with each order and give the relay a small `maxSourceAge`.
- Watch the share of time in which `priceGate` refuses. A market that is shut for minutes without a jump has a keeper or poster problem.

**Order of the upgrade.** 1. Clients that know both programs, with `feedProof: NO_GATE`. 2. The program. 3. Clients with the two accounts. Between 2 and 3 new
positions are refused and closing works. No account is changed and nothing has to be migrated. A client that forgets step 3 cannot open; it cannot lose money.
