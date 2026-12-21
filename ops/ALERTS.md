# Alert rules

Source of truth for severity is the code in `monitor/checks/*.mjs`; this table is what an operator needs at 3 a.m.
Every result has a stable `code`; the alert router (`monitor/alerts.mjs`) keys alerts by `check|code|subject`.
Thresholds are defaults from `monitor/config.mjs`; a manifest can override them under `monitor.thresholds`.

Who is paged: **Operator on call** = the person holding the keeper/indexer/RPC accounts. **Guardian holders** = the signers of the
FeedRelay guardian (a Squads vault on mainnet; the Launcher's `protocolOwner`). **Decider** = the person who may order a halt or
wind-down (Khubair for the beta unless he names someone). Names and chat ids live in the sink configuration, not in this repo.

Delivery rules (all in `alerts.mjs`, tested in `test/alerts.test.mjs`):
- CRIT notifies on the first pass; WARN needs 2 consecutive passes (`ALERT_CONFIRM_WARN`). A blip that clears resets the count.
- The same alert is not re-sent; it repeats as REMINDER every 30 min (CRIT) / 4 h (WARN).
- Unresolved CRIT after 30 min (`ALERT_ESCALATE_AFTER_MIN`), WARN after 4 h: ESCALATED, sent to the escalation sinks too
  (`ALERT_TELEGRAM_ESCALATION_CHAT_ID`, `ALERT_WEBHOOK_ESCALATION_URL`).
- RESOLVED after 2 clean passes.
- Flapping: 4 firings of one alert inside 30 min -> one FLAPPING notice, then silence until it is stable for 30 min.
- Dead man's switch: each completed pass pings `ALERT_HEARTBEAT_URL` (`/fail` after a failed pass) and writes `--heartbeat-file`. Configure the
  external service to alert when pings STOP; `node monitor/alerts.mjs --watch-heartbeat FILE --max-age-sec 300` is the same check for a second host.
- A broken monitor is never green: a check that throws is `MONITOR_CHECK_ERROR` (CRIT); an unreachable RPC is `RPC_UNREACHABLE` (CRIT).

| check | code | severity / threshold | paged | first action |
|---|---|---|---|---|
| conservation | `CONS_SUM` | CRIT: C+I+R+F+B != V (Dex-internal, single account, never retried) | on call + Decider | RB-3. Freeze: halt every relay (RB-4 `--all`), keep evidence |
| conservation | `CONS_VAULT_SHORT` | CRIT: SPL vault balance < V (vault insolvent) | on call + Decider | RB-3 |
| conservation | `CONS_MARKET_SUM`, `CONS_CAPITAL_SUM` | CRIT: sum over markets of buffer/rewards/insurance/realizedPool != B/F/I/R, or sum over portfolios of capital+lockedMm != C; re-read twice before reporting | on call + Decider | RB-3 |
| conservation | `CONS_SURPLUS_DECREASED` | CRIT: SPL - V fell (theorem: it never decreases) | on call + Decider | RB-3 |
| conservation | `CONS_FRONT_COUNTER`, `CONS_OI_*`, `CONS_ADL_RANGE`, `CONS_PORTFOLIO_LEGS` | CRIT: per-market / per-portfolio internal identity broken | on call + Decider | RB-3 |
| conservation | `CONS_VAULT_MINT`, `CONS_VAULT_STATE`, `CONS_VAULT_MISSING`, `CONS_DEX_*` | CRIT: vault is the wrong mint / frozen / missing, Dex missing or not owned by Core | on call + Decider | RB-3 / RB-9 |
| conservation | `CONS_SURPLUS_GREW` | WARN: tokens were sent to the vault outside the program (donation) | on call (next business day) | Identify the sender; no action if a known donation |
| conservation | `CONS_READ_ERROR` | CRIT: could not complete the check (RPC/parse) | on call | RB-6; if the RPC is fine: layout drift, RB-9 |
| freshness | `PRICE_AGE_WARN` | WARN: oracle age >= 50% of maxStaleness (relay markets: max(50%, heartbeat horizon + 5%)) | on call | RB-2 step 1-3 |
| freshness | `PRICE_AGE_CRIT` | CRIT: >= 90% of maxStaleness | on call | RB-2 |
| freshness | `PRICE_STALE_PAST_MAX` | CRIT: age >= maxStaleness: opens refused, Op 14 permissionless | on call + Decider | RB-2, decide RB-5 |
| freshness | `RELAY_SOURCE_AGE_WARN` / `_CRIT` / `RELAY_SOURCE_STALE` | WARN 50% / CRIT 90% / CRIT > maxSourceAge: the Pyth source behind a relay is old (one alert per source, lists markets) | on call | RB-2 (feed side) |
| freshness | `RELAY_SOURCE_MISSING`, `RELAY_SOURCE_INVALID` | CRIT: source account gone / not a verified PriceUpdateV2 | on call + Decider | RB-2, RB-9 |
| freshness | `PYTH_STALE_WARN` / `PYTH_STALE_CRIT` | WARN 120 s / CRIT 300 s: a manifest Pyth push feed's publishTime vs the cluster clock | on call | RB-2 |
| freshness | `PYTH_MISSING`, `PYTH_OWNER`, `PYTH_INVALID` | CRIT: feed account missing / wrong owner / not verified | on call + Decider | RB-2, RB-9 |
| state | `RELAY_HALTED` | CRIT: a FeedRelay is halted and nobody acknowledged it. Either an unrecorded operator action or a compromised guardian | on call + guardian holders | Ask the guardian holders; if nobody halted it: RB-8 |
| state | `RELAY_HALTED_ACKED` | WARN: halted and acknowledged (`--ack-halted CFG` or manifest `monitor.expectedHalted`) | on call | Track to RB-4 (un-halt) or RB-5 (wind-down) |
| state | `STATE_WINDDOWN` | WARN: a market is in WIND-DOWN | on call + Decider | RB-5 sequence |
| state | `STATE_REDUCE_ONLY` | WARN: ACTIVE market whose oracle age exceeds maxStaleness (opens refused, closes work) | on call | RB-2; `PRICE_STALE_PAST_MAX` carries the CRIT |
| keeper | `KEEPER_FILE_AGE` / `KEEPER_FILE_STALE` | WARN 60 s / CRIT 120 s: keeper health file not refreshed (lean-health.sh treats > 90 s as DOWN) | on call | RB-1 |
| keeper | `KEEPER_FILE_MISSING`, `KEEPER_FILE_CORRUPT` | CRIT | on call | RB-1 |
| keeper | `KEEPER_CODE_DEGRADED` / `KEEPER_CODE_DOWN` | WARN code 1 / CRIT code 2,3 reported by the keeper itself | on call | RB-1 |
| keeper | `KEEPER_LAST_OK_WARN` / `_CRIT` | WARN 120 s / CRIT 300 s since the last successful crank or relay tick | on call | RB-1 |
| keeper | `KEEPER_ERRORS_WARN` / `_CRIT` | WARN 3 / CRIT 10 consecutive tick errors | on call | RB-1, RB-6 if RPC errors |
| keeper | `KEEPER_STALE_MARKETS` | WARN: keeper reports markets with a stale oracle | on call | RB-2 |
| keeper | `FEEPAYER_LOW` / `FEEPAYER_CRIT_LOW` | WARN < `KEEPER_SOL_FLOOR` (0.2 SOL) / CRIT < `KEEPER_SOL_CRIT_FLOOR` (0.05 SOL): cranks stop when it hits 0 | on call | Top up from the treasury (RB-1 step 4) |
| keeper | `FEEPAYER_HIGH` | WARN > `KEEPER_SOL_CEILING` (unset by default): a hot key holds more than intended | on call | Sweep the excess; check for an unexpected inflow |
| keeper | `INDEXER_NOT_OK`, `INDEXER_UNREACHABLE` | CRIT: `/health` ok=false (no pass for 5 min) or no answer | on call | RB-7 |
| keeper | `INDEXER_PASS_AGE_WARN` / `_CRIT` | WARN 120 s / CRIT 300 s since the last pass | on call | RB-7 |
| keeper | `INDEXER_BEHIND`, `INDEXER_DEGRADED`, `INDEXER_LAST_ERROR` | WARN: catching up / gave up on transactions / last error | on call | RB-7 |
| keeper | `INDEXER_LAG_WARN` / `_CRIT` | WARN 300 / CRIT 1500 slots, only while the indexer reports `behind` (an idle chain is not lag) | on call | RB-7 |
| keeper | `KEEPER_NOT_CONFIGURED` | WARN: no keeper file / fee payer / indexer given: silence is not health | on call | Fix the monitor command line |
| integrity | `INTEG_HASH_MISMATCH` | CRIT: on-chain bytes != certified hash, wrong length, or non-zero bytes after the ELF | on call + Decider | RB-9 |
| integrity | `INTEG_AUTH_MISMATCH`, `INTEG_AUTH_CHANGED` | CRIT: upgrade authority is not the manifest's (a burned program must have none) | on call + Decider | RB-9; if the authority key is suspected: RB-8 |
| integrity | `INTEG_PROGRAM_MISSING`, `INTEG_PROGRAMDATA_INVALID`, `INTEG_NOT_UPGRADEABLE_LOADER` | CRIT | on call + Decider | RB-9 |
| integrity | `INTEG_AUTH_UNSPECIFIED`, `INTEG_NO_HASH`, `INTEG_NO_PROGRAMS` | WARN: the manifest does not state an authority policy / hash / programs | on call | Fix the manifest before launch |
| rpc | `RPC_UNREACHABLE` | CRIT: no configured endpoint answered; chain checks were skipped | on call | RB-6 |
| rpc | `RPC_FAILOVER` | WARN: the primary endpoint failed and the monitor moved to a fallback | on call | RB-6 |
| rpc | `RPC_WRONG_CLUSTER` | CRIT: RPC genesis != manifest genesis; every other result is meaningless | on call | Fix `--rpc` |
| monitor | `MONITOR_CHECK_ERROR`, `MONITOR_FAILED`, `MONITOR_UNKNOWN_CHECK` | CRIT: a check threw / the pass failed / bad `--checks` | on call | Read the reason; RB-6 if RPC |
| monitor | `MONITOR_UNPARSED_ACCOUNTS` | WARN: accounts matched a size/offset filter but did not parse (layout drift after a program upgrade) | on call | RB-9 (is the deployed program the one in the manifest?) |
| monitor | (silence) | heartbeat stops: external dead man's switch fires | on call | Check the host, the cron/launchd job and `--heartbeat-file` |

## What the thresholds assume
- Slots are ~400 ms. maxStaleness 600 slots = 4 min; 1500 slots = 10 min; 9000 slots = 1 h (the Core maximum).
- A FeedRelay market is healthy while its oracle age stays under `holdSlots(maxStaleness)` (the relay "holds" until then when the price
  has not moved, `companions/client/feedrelay.ts holdSlots`). At maxStaleness 600 that horizon is exactly 50%, so the relay-market WARN
  is `max(50%, holdSlots + 5%)`, not a flat 50%.
- Conservation is per Dex (all markets of a Dex share one vault). `V <= SPL`, not `V == SPL` (INVARIANTS.md row 1); a surplus is a donation.

## RPC cost of one pass (per Dex)
| tier | calls | bytes | when |
|---|---|---|---|
| cheap (Dex, vault, markets) | 1 getAccountInfo + 1 getMultipleAccounts + 1 getProgramAccounts(464 B x markets) | ~0.5 kB per market | every pass |
| deep (portfolio sum) | + 1 getProgramAccounts(976 B x portfolios) | ~1 kB per portfolio (10k users = ~10 MB) | `--deep-every N` (default 1; use 5-10 on a paid-per-call RPC once the user count is large) |
| freshness / state | 1 clock + 1 getProgramAccounts(relay cfgs, 352 B) + 1 getAccountInfo per distinct relay source | small | every pass |
| integrity | 2 getMultipleAccounts (Program + 45 B ProgramData headers); the full ELF (up to ~115 kB each) only when the deploy slot changed, first pass, or hourly | ~2 MB first pass, ~10 kB after | every pass |
A one-minute cron at the beta's size is a few thousand RPC calls per day (live devnet pass with 57 + 9 markets, 143 portfolios: 31 calls).
