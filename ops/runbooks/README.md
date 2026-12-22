# Runbooks (Lean beta)

Short, numbered, exact commands. Read ALERTS.md for which alert points where. Each runbook separates what the **protocol guarantees**
(holds whatever the operator does; proven in the Lean specs, `INVARIANTS.md`, `companions/docs/feed-relay-spec.md`) from what the **operator does**.

| | alert codes | runbook |
|---|---|---|
| RB-1 | `KEEPER_*`, `FEEPAYER_*` | [keeper down](RB-1-keeper-down.md) |
| RB-2 | `PRICE_*`, `RELAY_SOURCE_*`, `PYTH_*`, `STATE_REDUCE_ONLY` | [stale / dead price feed](RB-2-stale-price-feed.md) |
| RB-3 | `CONS_*` | [conservation violation](RB-3-conservation-violation.md) |
| RB-4 | `RELAY_HALTED*` | [HALT via the FeedRelay lever](RB-4-halt-feedrelay.md) |
| RB-5 | `STATE_WINDDOWN` | [wind-down of one market / all markets](RB-5-wind-down.md) |
| RB-6 | `RPC_*` | [RPC provider outage](RB-6-rpc-outage.md) |
| RB-7 | `INDEXER_*` | [indexer behind / corrupt](RB-7-indexer.md) |
| RB-8 | any, key suspected | [compromised key](RB-8-compromised-key.md) |
| RB-9 | `INTEG_*` | [bad deploy / wrong ELF](RB-9-bad-deploy.md) |

## Roles
- **On call**: holds the monitor, keeper, indexer and RPC accounts. May run every read-only command and restart services.
- **Decider**: orders a halt, a wind-down or an un-halt. For the beta this is Khubair unless he names someone in writing in the incident channel.
- **Guardian holders**: the signers of the FeedRelay guardian (the Launcher `protocolOwner`; a Squads vault on mainnet, a plain keypair on devnet). **UNRESOLVED (Khubair):** the mainnet signer set and threshold.
  Until that is decided the runbooks name the role, not people.
- Nobody except the guardian holders can halt. The relay root registrar (the Launcher `protocolOwner` in the launcher flow, mainnet key **UNRESOLVED**) can do worse: retire a source (below; `RetireSource` is final, short of a FeedRelay program upgrade, RB-8 step 2). Nobody can pause, force-resolve or change parameters of a market: Core has no admin opcode (`PRODUCT.md` section 3).

## Common setup (every command below assumes these)
```sh
cd percolator-lean            # repo root
export MANIFEST=/etc/percolator-monitor/release-manifest.json     # the release manifest in force
export RPC_FILE=/etc/percolator-monitor/rpc.urls                  # 0600 file, primary first, never pasted into a terminal or ticket
alias mon='node ops/monitor/check.mjs --manifest $MANIFEST --rpc-file $RPC_FILE --once --format text --show-ok'
mon                            # exit 0 OK, 1 WARN, 2 CRIT; the reason says which runbook step applies
```
Every incident gets a log: copy the `mon --format json` output at start and end of each step into the incident folder; it is the evidence.
Times are UTC. A slot is ~0.4 s.

## Where the lever and its limits are (read once)
What a halt does, from the Core source (`Percolator/Core/Kernels.lean:113-117` `checkOracleFresh`: `age <= maxStaleness`, called by opens at `:956` and hand-offs at `:1068`; `TradeAndLiqOps.lean:205` for liquidation) and from the drill logs (`ops/drills/evidence/*/drill.log`):
- `halt = 1` on a market's FeedRelay makes Push and Crank refuse (961). That **freezes the mark** and lets the oracle age grow. A halt does **not** make the market reduce-only: Core never reads the halt bit.
- **The window: oracle age `<= maxStaleness`.** Opens, closes and liquidations all keep working, at the frozen mark. Anyone can still open or increase positions. The window is `maxStaleness - age` slots at the moment of the halt (the age already counts from the last landed crank, not from the halt), at most `maxStaleness` slots: 600 slots = 4 min, 9000 slots (the Core maximum) = 1 h.
- **After the window (`age > maxStaleness`, strictly):** opens, hand-offs and liquidations are refused (106 `oracleStale`); closes and withdrawals still work; anyone may run Op 14 and wind the market down at the last mark (RB-5). Drill: at age 303 of 300 an open failed with 106 and a close landed (`7.open-refused-106`, `7.close-works-while-stale`). Liquidation was **not** exercised in the drill; it is read from the source.
- So a halt is a "freeze the price" lever, **not** a "stop new risk now" lever. For the whole window users can open new risk against a price that is no longer moving. Nothing shortens the window: a landed crank would reset the age (which a halt prevents) and there is no admin opcode to pause a market. What the operator does in the window is in RB-4 step 4b.
- `SetHalt(0)` while `age <= maxStaleness` resumes cranking and the mark catches up at the clamp rate. After wind-down starts there is no way back for that market.
- A stolen guardian key is therefore more than a halt (RB-8 step 3): its holder can freeze the mark when it suits them, trade against it and leave positions unliquidated at the true price for the window.
- **Irreversible actions, unlike a halt.** `RetireSource` (FeedRelay op 6, the relay root registrar only) is final: every relay on that source refuses cranks forever, so the mark freezes permanently and no un-halt undoes it, short of a FeedRelay program upgrade (RB-4 "Irreversible actions", RB-8). Wind-down after `maxStaleness` is final for that market too (RB-5). Nobody runs either as a "stronger halt".
- Markets that read a Pyth feed directly (no relay) have NO halt lever: only the stale-oracle path applies (RB-2).
