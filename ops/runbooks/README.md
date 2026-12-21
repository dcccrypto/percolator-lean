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
- Nobody except the guardian holders can halt. Nobody can pause, force-resolve or change parameters of a market: Core has no admin opcode (`PRODUCT.md` section 3).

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
- `halt = 1` on a market's FeedRelay stops pushes and cranks. The Core mark then ages. While `age <= maxStaleness` the market is reduce-only
  (closes work, opens / liquidations / hand-offs are refused). Past `maxStaleness`, anyone may run Core Op 14 and the market winds down at the last mark.
- A halt freezes the mark, so liquidations act at the frozen mark until `maxStaleness` and are refused after it: halting trades price-correct liquidation for stopping new risk.
- `SetHalt(0)` before `maxStaleness` resumes trading. After wind-down starts there is no way back for that market.
- Markets that read a Pyth feed directly (no relay) have NO halt lever: only the stale-oracle path applies (RB-2).
