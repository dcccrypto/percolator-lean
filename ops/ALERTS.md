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
- RESOLVED after 2 clean passes **in which the alert's own check ran to completion and actually looked at the subject**. None of these clears anything: an RPC outage; a `--checks` subset; a check that threw or reported `CONS_READ_ERROR` / `CONS_VAULT_MISSING` / `KEEPER_FILE_MISSING` / `INDEXER_UNREACHABLE`; a pass on an untrustworthy RPC (`RPC_CLOCK_LAG`, or the active host on the wrong cluster: the monitor counts NO chain check as run in that pass); a pass whose accounts were read at a slot behind the Clock slot by more than `snapshotLagSlots` (30), or at a slot older than the highest one already seen for that Dex (`CONS_STALE_SNAPSHOT` / `RPC_STALE_READ`: a lagging node behind a load-balanced url, or a failover in the middle of the pass; data never goes back in time); an integrity pass whose full ProgramData read is not the deploy its header read named (`INTEG_READ_INCONSISTENT`); the portfolio-derived codes `CONS_CAPITAL_SUM` / `CONS_PORTFOLIO_LEGS` on the passes that `--deep-every N` skips (they are "not evaluated", neither fired nor cleared). The slot rule is the default for every check: all chain reads go through one client method that returns the slot and the endpoint that answered, and a check cannot read chain state without it being recorded (`ops/test/structure.test.mjs` lists every call site).
- `CONS_SURPLUS_DECREASED` is latched: the surplus baseline is not lowered after a decrease, so the alert fires every pass until the surplus is back at the old baseline (cause gone, seen by a re-check) or an operator runs the monitor **once** with `--ack-surplus <DEX>:<SURPLUS>` and the service's `--state-file` (lowers that Dex's baseline to that value; the hand-run pass sends the audit notice `CONS_SURPLUS_ACKED` itself to the sinks in the environment). It is refused together with `--alerts`: a service line would apply the same value again after every later loss of that size. The ack names one Dex and one value, is refused with `--interval`, without `--state-file`, for `all` or for a Dex outside the manifest, and never covers a later decrease. The latch stays while the vault is short too (a surplus alert is not resolved because a shortfall replaced it). It never resolves by itself. The latch and every alert record live in `--state-file`: a lost or corrupt file pages `MONITOR_NO_STATE` on the first pass.
- A CRIT that no primary sink accepted (dead webhook, 401) is sent to the escalation sinks at once instead of waiting for an ESCALATED that a dead primary would never allow; the pass is still reported failed (`/fail`, `ok:false`) while any real sink refuses a notification. `--alerts` needs at least one **primary** sink: an escalation-only configuration is refused.
- A notification that no **real** sink accepted (HTTP 401, network error, a redirect) is not recorded as sent: it is retried every pass, the pass is reported failed (`/fail` heartbeat, `ok:false` in the heartbeat file) and the watcher pages. **stdout is a log, not a sink** (`ALERT_STDOUT=1` writes a copy and counts for nothing): a pass whose only "delivery" was stdout is undelivered.
- `--alerts` refuses to start (exit 64, a `/fail` heartbeat is sent) with no real sink (Telegram, Slack, Discord, webhook) or with a half-configured one (a token without a chat id, a `*_FILE` that is missing, unreadable or empty). The watcher (`--watch-heartbeat`) and `--test-alert` apply the same rule. Redirects are never followed for sinks, heartbeats or RPC.
- Flapping: 4 firings of one alert inside 30 min -> one FLAPPING notice, then silence until it is stable for 30 min.
- Dead man's switch: each completed pass pings `ALERT_HEARTBEAT_URL` (`/fail` after a failed pass) and writes `--heartbeat-file`. Configure the
  external service to alert when pings STOP; `node monitor/alerts.mjs --watch-heartbeat FILE --max-age-sec 300` is the same check for a second host (it needs the same sink environment as the monitor: source `monitor.env`; it exits 64 with no sink; a fresh file with `ok:false` counts as dead).
- A broken monitor is never green: a check that throws is `MONITOR_CHECK_ERROR` (CRIT); an unreachable RPC is `RPC_UNREACHABLE` (CRIT).

| check | code | severity / threshold | paged | first action |
|---|---|---|---|---|
| conservation | `CONS_SUM` | CRIT: C+I+R+F+B != V (Dex-internal, single account, never retried) | on call + Decider | RB-3. Freeze: halt every relay (RB-4 `--all`), keep evidence |
| conservation | `CONS_VAULT_SHORT` | CRIT: SPL vault balance < V (vault insolvent) | on call + Decider | RB-3 |
| conservation | `CONS_MARKET_SUM`, `CONS_CAPITAL_SUM` | CRIT: sum over markets of buffer/rewards/insurance/realizedPool != B/F/I/R, or sum over portfolios of capital+lockedMm != C (portfolio sum only on deep passes, see `--deep-every`); re-read twice before reporting | on call + Decider | RB-3 |
| conservation | `CONS_SURPLUS_DECREASED` | CRIT, latched: SPL - V fell (theorem: it never decreases); stays until the surplus is back or `--ack-surplus DEX:SURPLUS` (one-shot) | on call + Decider | RB-3 |
| conservation | `CONS_SURPLUS_ACKED` | WARN, paged on its first pass: an operator lowered a Dex's surplus baseline (audit record) | on call + Decider | RB-3 |
| conservation | `CONS_STALE_SNAPSHOT` | WARN: the Dex and vault, or the markets or portfolios (`getProgramAccounts`, also an answer with no context slot), were read at a slot older than one already seen, or more than `snapshotLagSlots` behind the Clock (the pair-only CRITs such as `CONS_VAULT_SHORT` still fire from a fresh pair): conservation was NOT evaluated and nothing clears | on call | RB-6 (single-node url, second provider); after a validator reset delete the state file |
| conservation | `CONS_FRONT_COUNTER`, `CONS_OI_*`, `CONS_ADL_RANGE`, `CONS_PORTFOLIO_LEGS` | CRIT: per-market / per-portfolio internal identity broken | on call + Decider | RB-3 |
| conservation | `CONS_VAULT_MINT`, `CONS_VAULT_STATE`, `CONS_VAULT_MISSING`, `CONS_DEX_*` | CRIT: vault is the wrong mint / frozen / missing, Dex missing or not owned by Core | on call + Decider | RB-3 / RB-9 |
| conservation | `CONS_VAULT_IDENTITY` | CRIT: the account the Dex names as vault is not owned by the SPL Token program, is not PDA(["dvlt", dex], Core), or is not the manifest's `dexVault` | on call + Decider | RB-3 / RB-9 |
| conservation | `CONS_SURPLUS_GREW` | WARN: tokens were sent to the vault outside the program (donation) | on call (next business day) | Identify the sender; no action if a known donation |
| conservation | `CONS_READ_ERROR` | CRIT: could not complete the check (RPC/parse) | on call | RB-6; if the RPC is fine: layout drift, RB-9 |
| conservation | `CONS_NOT_CONFIRMED` | WARN after 15 min, CRIT after 60 min without a COMPLETE conservation pass (portfolio sum) for this Dex (skip passes of `--deep-every` do not count). Run conservation as its own job every 15 min with `--deep-every 1` | on call | RB-6 if RPC; else run `check.mjs --checks conservation --deep-every 1` by hand |
| freshness | `PRICE_AGE_CRIT` and `PRICE_STALE_PAST_MAX` caused by a retired relay source | (no alert of its own) | on call + Decider | No monitor alert reads a retired source directly: the monitor does not read the relay root, so a `RetireSource` (irreversible, RB-8) shows only as these price-age alerts on every market of that source, while the source feed stays fresh and the keeper logs 977. RB-2, RB-8 |
| freshness | `PRICE_PAUSED_UNSERVED` | WARN (one per dex): relay markets that are not in the keeper's served file (`MONITOR_SERVED_FILE`, the keeper's `run/relay.json`; devnet serves a capped set, `LEAN_DISCOVER_MAX`) are PAUSED on purpose: no per-market PRICE_* CRIT for them. Served markets are judged as before; no file / unreadable = every market is judged | on call | RB-2 | Also paused: markets whose pubkey is listed in `MONITOR_PAUSED_FILE` (JSON array or one pubkey per line; for non-relay markets paused by choice, e.g. PushFeed pushers off). A paused market raises no PRICE_STALE/AGE CRIT and no STATE_REDUCE_ONLY (this one WARN names them). `PYTH_POSTED_FUTURE` is judged against the slot the feed was read at when the Clock (read once per pass) is older.
| freshness | `PRICE_NEW_MARKET_UNSERVED` | WARN: a market first seen ACTIVE (warm state) less than `newMarketGraceSlots` (750, ~5 min) ago is already past 90% of maxStaleness: no crank has landed yet. Replaces PRICE_AGE_CRIT / PRICE_STALE_PAST_MAX for that window only; after it the normal CRIT applies | on call | RB-2 |
| freshness | `PRICE_AGE_WARN` | WARN: oracle age >= 50% of maxStaleness (relay markets: max(50%, heartbeat horizon + 5%)) | on call | RB-2 step 1-3 |
| freshness | `PRICE_AGE_CRIT` | CRIT: >= 90% of maxStaleness | on call | RB-2 |
| freshness | `PRICE_STALE_PAST_MAX` | CRIT: age > maxStaleness (strictly; at age == maxStaleness an open still lands and Op 14 fails 105): opens refused, Op 14 permissionless | on call + Decider | RB-2, decide RB-5 |
| freshness | `PRICE_MARKET_VANISHED` | WARN: a market that was ACTIVE on the previous pass is missing from the getProgramAccounts answer (needs the state file); its price alerts are kept, not RESOLVED | on call | RB-6 (second provider), then RB-3 if it is really gone |
| freshness | `RELAY_SOURCE_AGE_WARN` / `_CRIT` / `RELAY_SOURCE_STALE` | WARN 50% / CRIT 90% / CRIT > maxSourceAge: the Pyth source behind a relay is old (one alert per source, lists markets) | on call | RB-2 (feed side) |
| freshness | `RELAY_SOURCE_MISSING`, `RELAY_SOURCE_INVALID` | CRIT: source account gone / not a verified PriceUpdateV2 | on call + Decider | RB-2, RB-9 |
| freshness | `PYTH_STALE_WARN` / `PYTH_STALE_CRIT` | WARN 120 s / CRIT 300 s: a manifest Pyth push feed's publishTime vs the cluster clock | on call | RB-2 |
| freshness | `PYTH_MISSING`, `PYTH_OWNER`, `PYTH_INVALID` | CRIT: feed account missing / wrong owner / not verified | on call + Decider | RB-2, RB-9 |
| state | `RELAY_HALTED` | CRIT: a FeedRelay is halted and nobody acknowledged it. Either an unrecorded operator action or a compromised guardian. A halt freezes the mark; it does NOT make the market reduce-only: opens, closes and liquidations continue at the frozen mark until age > maxStaleness (RB-4) | on call + guardian holders | Ask the guardian holders; if nobody halted it: RB-8 |
| state | `RELAY_AMBIGUOUS` | CRIT: two FeedRelay cfgs name one market (cannot happen today: Core sets oracleAuth once); the halt tool refuses to choose | on call + Decider | RB-4, RB-9 |
| state | `STATE_OI` | OK result with the per-market `oiLong` / `oiShort` (`mon --checks state --format json`): what to watch while a mark is frozen (RB-4 4b, RB-8) | - | RB-4, RB-8 |
| state | `RELAY_HALTED_ACKED` | WARN: halted and acknowledged (manifest `monitor.expectedHalted`; `--ack-halted CFG` is per process, it silences one run, not the service) | on call | Track to RB-4 (un-halt) or RB-5 (wind-down) |
| state | `STATE_WINDDOWN` | WARN: a market is in WIND-DOWN | on call + Decider | RB-5 sequence |
| state | `STATE_REDUCE_ONLY` | WARN: ACTIVE market whose oracle age exceeds maxStaleness (opens refused, closes work) | on call | RB-2; `PRICE_STALE_PAST_MAX` carries the CRIT |
| keeper | `KEEPER_FILE_AGE` / `KEEPER_FILE_STALE` | WARN 60 s / CRIT 120 s: keeper health file not refreshed (lean-health.sh treats > 90 s as DOWN) | on call | RB-1 |
| keeper | `KEEPER_FILE_MISSING`, `KEEPER_FILE_CORRUPT` | CRIT | on call | RB-1 |
| keeper | `KEEPER_CODE_DEGRADED` / `KEEPER_CODE_DOWN` | WARN code 1 / CRIT code 2,3 reported by the keeper itself. A tick that is only SLOW (no error, still running, < 3x the limit) is code 1 "tick slow"; code 2 needs 3 failed ticks in a row, or no tick completed and none running (keeper >= soak-ops 22 Dec) | on call | RB-1 |
| freshness | `PYTH_POSTED_FUTURE` | WARN: a feed's posted slot is more than `pythFutureSlots` (25) ahead of the Clock slot read; 2-4 slots is node skew and is not reported | on call | RB-2 |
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
| integrity | `INTEG_READ_INCONSISTENT` | WARN: the full ProgramData read (hashed only when the deploy slot changed, first pass, or hourly) is not the deploy the header read named (different deploy slot, no account, or behind the Clock), e.g. two different nodes answered: nothing was hashed or cached, the program is not counted OK, and no integrity alert is cleared by the pass | on call | RB-6 (single-node url, second provider); persistent: RB-9 |
| integrity | `INTEG_AUTH_MISMATCH`, `INTEG_AUTH_CHANGED` | CRIT: upgrade authority is not the manifest's (a burned program must have none) | on call + Decider | RB-9; if the authority key is suspected: RB-8 |
| integrity | `INTEG_PROGRAM_MISSING`, `INTEG_PROGRAMDATA_INVALID`, `INTEG_NOT_UPGRADEABLE_LOADER` | CRIT | on call + Decider | RB-9 |
| integrity | `INTEG_AUTH_UNSPECIFIED`, `INTEG_NO_HASH`, `INTEG_NO_PROGRAMS` | WARN: the manifest does not state an authority policy / hash / programs | on call | Fix the manifest before launch |
| rpc | `RPC_UNREACHABLE` | CRIT: no configured endpoint answered; chain checks were skipped | on call | RB-6 |
| rpc | `RPC_STALE_READ` | WARN: a check read accounts more than `snapshotLagSlots` (30) behind the Clock slot (lagging node behind a load-balanced url, failover in the middle of the pass), or read an answer that has no context slot, or (subject `clock`) the whole pass came from a node whose Clock slot is below the highest one this monitor already saw (kept in the state file per cluster): nothing was evaluated and nothing clears; applies to every check, conservation included | on call | RB-6 |
| rpc | `RPC_FAILOVER` | WARN on every pass that is served by a fallback endpoint, including a failover in the middle of the pass (judged after the checks) (each `--once` process starts on the primary, so a dead primary warns on every pass and pages after 2) | on call | RB-6 |
| rpc | `RPC_WRONG_CLUSTER` | CRIT: an RPC endpoint's genesis != the pinned genesis (manifest `genesisHash`, or `--cluster` / `MONITOR_CLUSTER` when the manifest has none; checked per endpoint before it is first used, and after every failure, and again on every pass against the manifest genesis or the pinned one); that endpoint is never used. With neither, a non-loopback RPC is refused at startup (exit 64): the cluster check is never silently off. Loopback urls with no genesis anywhere (local validator, tunnels) are pinned to the FIRST endpoint's genesis, a fallback on another genesis is refused, and a public cluster's genesis needs `--cluster` to name it | on call | Fix `--rpc` / the rpc file |
| rpc | `RPC_CLOCK_LAG` | CRIT: \|wall clock - cluster Clock sysvar\| > `clockLagSec` (120 s): the node is stuck/lagging (or this host's clock is wrong); ages and balances of the pass come from an old snapshot, so NO chain check counts as run in that pass (nothing is resolved by it) | on call | RB-6 |
| monitor | `MONITOR_CHECK_ERROR`, `MONITOR_FAILED`, `MONITOR_UNKNOWN_CHECK` | CRIT: a check threw / the pass failed / bad `--checks` | on call | Read the reason; RB-6 if RPC |
| monitor | `MONITOR_NO_STATE` | WARN, paged on its first pass (the alert records and the surplus latch are gone with the file; it also fires once on a first install) (service mode: `--alerts` or `--interval`; any mode when the file is corrupt): no `--state-file`, file missing or corrupt: surplus-shrink detection (`CONS_SURPLUS_DECREASED`) needs the previous pass | on call | Set `MONITOR_STATE_FILE` to a persistent path |
| config | `CONFIG_BAD_DEX` | CRIT: a manifest `dex` / `singletons.dex` / `monitor.dexes` entry or a `--dex` is not a valid public key (never dropped silently) | on call | Fix the manifest |
| monitor | `MONITOR_UNPARSED_ACCOUNTS` | WARN: accounts matched a size/offset filter but did not parse (layout drift after a program upgrade) | on call | RB-9 (is the deployed program the one in the manifest?) |
| monitor | (silence) | heartbeat stops: external dead man's switch fires | on call | Check the host, the cron/launchd job and `--heartbeat-file` |

## The rewritten Core (manifest `coreRules: "rewrite-v1"`, code in `monitor/rewrite/`)

The same five checks, another layout. The Dex holds no totals. What must hold (Core `Audit/Accounts.lean`, `VaultCovers` + `MoneyBooked`): the vault has at least the sum of every portfolio's `capital + totalLockedMm` and every market's `realizedPool + insurance + rewardAccrued + buffer`; unpaid gains are not owed. Compared to the atom. Only markets the keeper serves (launched through our Launcher, or in the manifest) are judged.

The table above applies for the codes both rule sets use. `CONS_SUM`, `CONS_MARKET_SUM`, `CONS_CAPITAL_SUM` do not exist here (`CONS_VAULT_SHORT` is the sum). New or different:

| code | severity and meaning | runbook |
|---|---|---|
| `CONS_VAULT_SHORT` | CRIT: the vault holds less than the accounts record (`delta` = how much) | RB-3 |
| `CONS_VAULT_MOVING` | WARN: money moved during every reading, the sum was not compared (escalates as `CONS_NOT_CONFIRMED`) | RB-6 |
| `CONS_LEG_MARKET`, `CONS_PORTFOLIO_LEGS`, `CONS_OI_IMBALANCE`, `CONS_OI_OVER_BASIS`, `CONS_MARKET_LIMITS`, `CONS_MARKET_PARTS` | CRIT: something Core keeps true of every account it wrote is not true | RB-3 |
| `PRICE_NEVER_SET` | CRIT: a served market has no price at all | RB-2 |
| `PRICE_UNSERVED_MARKET` | markets somebody else made, which the keeper does not serve, have no young price. WARN if somebody holds a position in one, else OK (only said) | none needed |
| `STATE_MARKET_NOT_SERVED`, `STATE_MARKET_MISSING` | CRIT: a market of the manifest that the keeper will refuse, or that is not there | RB-9 |
| `STATE_MAKER_BROKEN` / `STATE_MAKER_MARKET` | CRIT: the stack's PropAmm maker cannot quote / WARN: does not quote a manifest market | RB-9 |
| `STATE_BUFFER_FELL` | WARN: the loss buffer of a served market lost a fifth or more (and at least $1) within about an hour. Either positions went broke (Core #457: one person can do that on purpose with two wallets), or its owners withdrew | look at the op 12 transactions of the market |
| `STATE_BUFFER_EMPTY` | CRIT: it is empty while positions are open: the next broke position ends the market | RB-5 |
| `KEEPER_NOT_LIVE` | CRIT: the keeper's health file says it does not sign (dry mode) | RB-1 |
| `KEEPER_MARKETS_LEFT_OUT` | CRIT: the keeper has no room for all markets (`markets.cut` in its health file); the price stands still in those left out | RB-1 |
| `KEEPER_BROKE_OPEN`, `KEEPER_TAKEOVER_OPEN` | WARN after `keeperOpenWarnSlots` (300), CRIT after `keeperOpenCritSlots` (750): a portfolio Core would let the keeper liquidate or take over is still open (takeovers in user markets stay WARN: the keeper caps them) | RB-1 |

A pass is 10 RPC requests for any number of markets (20 when the program bytes are hashed again, once an hour): 1 genesis (+1 by the client), the Clock, 1 `getMultipleAccounts` (Dex and vault), 3 `getProgramAccounts` (Core, FeedRelay cfgs, Launcher records), 1 `getMultipleAccounts` per 100 price sources, 2 for integrity; +1 `getBalance` with a fee payer, +1 per extra vault reading when money moved. Run all five checks in one job: they share the reads.

`tools/halt-relay.mjs` (RB-4) reads Markets in the old layout: it does NOT work on the rewritten Core yet.

## What the thresholds assume
- Slots are ~400 ms. maxStaleness 600 slots = 4 min; 1500 slots = 10 min; 9000 slots = 1 h (the Core maximum).
- A FeedRelay market is healthy while its oracle age stays under `holdSlots(maxStaleness)` (the relay "holds" until then when the price
  has not moved, `companions/client/feedrelay.ts holdSlots`). At maxStaleness 600 that horizon is exactly 50%, so the relay-market WARN
  is `max(50%, holdSlots + 5%)`, not a flat 50%.
- Conservation is per Dex (all markets of a Dex share one vault). `V <= SPL`, not `V == SPL` (INVARIANTS.md row 1 at the pinned Core rev percolator-lean a653dcf; the INVARIANTS.md on int/lean-1217 is the older 4-bucket text); a surplus is a donation.
- Every manifest Dex is monitored (top-level `dex`, `singletons.dex`, `singletons.launcherGated.dex`, `monitor.dexes`); two different Dexes never overwrite each other.

## RPC cost of one pass (per Dex)
| tier | calls | bytes | when |
|---|---|---|---|
| cheap (Dex, vault, markets) | 1 getAccountInfo + 1 getMultipleAccounts + 1 getProgramAccounts(464 B x markets) | ~0.5 kB per market | every pass |
| deep (portfolio sum) | + 1 getProgramAccounts(976 B x portfolios) | ~1 kB per portfolio (10k users = ~10 MB) | `--deep-every N` (default 1; use 5-10 on a paid-per-call RPC once the user count is large). On the skipped passes `CONS_CAPITAL_SUM` / `CONS_PORTFOLIO_LEGS` are "not evaluated": a firing one stays active and is neither re-sent nor resolved |
| freshness / state | 1 clock + 1 getProgramAccounts(relay cfgs, 352 B) + 1 getAccountInfo per distinct relay source | small | every pass |
| integrity | 2 getMultipleAccounts (Program + 45 B ProgramData headers); the full ELF (up to ~115 kB each) only when the deploy slot changed, first pass, or hourly | ~2 MB first pass, ~10 kB after | every pass |
A one-minute cron at the beta's size is a few thousand RPC calls per day (live devnet pass with 57 + 9 markets, 143 portfolios: 31 calls).
