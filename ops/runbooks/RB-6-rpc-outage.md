# RB-6 RPC provider outage / failover
**Alerts:** `RPC_UNREACHABLE`, `RPC_FAILOVER`, `RPC_CLOCK_LAG`, `RPC_WRONG_CLUSTER`, `CONS_READ_ERROR`, `CONS_NOT_CONFIRMED`, `KEEPER_ERRORS_*` with RPC errors, `INDEXER_*` with RPC errors. **Who:** on call.

**Protocol guarantee:** the chain does not depend on any RPC provider. An outage blinds the monitor, keeper and indexer, not the protocol. Users on another provider (or their own node) are unaffected.
**Operator action:** restore sight and cranking; never act on a CRIT that only one provider reports.

1. Is it the provider or the chain? `curl -s -m 5 -X POST -H 'content-type: application/json' --data '{"jsonrpc":"2.0","id":1,"method":"getHealth"}' "$(cut -d, -f1 $RPC_FILE | tr -d '\n')"` (the command substitution keeps the key out of your shell history; do not paste the url anywhere). Compare with the fallback and with the public status page of the cluster.
2. Monitor: it fails over by itself in the order of the url list (`RPC_FAILOVER` WARN says it did: it is raised on EVERY pass that is served by a fallback, so with a dead primary and one process per pass (cron, launchd, systemd) it appears each minute and pages after the 2 confirming passes). `RPC_UNREACHABLE` means every url failed: nothing is being checked, escalate by phone, not chat. Expected after fixing the list: next pass is a normal result.
2b. `RPC_CLOCK_LAG` (CRIT): the node's Clock sysvar is more than `clockLagSec` (120 s) away from this host's wall clock. Either the node is stuck/lagging (every age and balance in that pass is from an old snapshot: the whole pass is treated as unknown: the monitor counts none of its chain checks as run, so no earlier alert is RESOLVED by it and no clean result in it means anything; switch provider) or this host's clock is wrong (`timedatectl` / `sntp`). `RPC_WRONG_CLUSTER` with a host subject: that url serves another cluster than the manifest; the monitor did not use it; remove it from the list.
3. Fix the list: edit `$RPC_FILE` (primary first, at least two providers from different companies). No restart needed for the monitor in cron / launchd / systemd mode (the list is read each pass); a monitor started with `--interval` reads it once: restart it. Check `mon` prints `rpc <host>` of the provider you expect.
4. Keeper: the keeper has its own failover (`rpc-failover.ts`, `parseFallbackUrls`); set its fallback env to the same list and restart it (RB-1 step 4). Verify `KEEPER_LAST_OK_*` clears.
5. Indexer: restart after changing its RPC env; if it fell behind, RB-7.
6. Rate limited (429) rather than down: lower the load: `--deep-every 10` on the monitor (the portfolio sum is the expensive call, ALERTS.md "RPC cost"), keep the cheap tier every minute.
7. Time budget: markets keep their `maxStaleness` clock while cranks cannot land. If the keeper has had no RPC for more than half of the smallest `maxStaleness`, tell the Decider (RB-2 step 5).
8. After an outage longer than 10 minutes, run `mon --checks conservation,integrity` against BOTH providers and compare slots and numbers before declaring all clear.

**Done when:** two providers healthy, `RPC_*` RESOLVED, keeper and indexer green.
