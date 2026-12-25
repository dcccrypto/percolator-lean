# RB-1 Keeper down / stalled / out of gas
**Alerts:** `KEEPER_FILE_*`, `KEEPER_CODE_*`, `KEEPER_LAST_OK_*`, `KEEPER_ERRORS_*`, `KEEPER_STALE_MARKETS`, `FEEPAYER_*`. **Who:** on call. Decider only if step 6 is reached.

**Protocol guarantee:** nothing in custody depends on the keeper. Without cranks the Core mark ages; once the age exceeds `maxStaleness` opens are refused (reduce-only) and anyone may wind the market down (Op 14). Cranks, Push and Op 14 are permissionless: anybody can run the keeper's job.
**Operator action:** get prices and liquidations flowing again before maxStaleness (RB-2 has the clock).

1. Read the alert reason, then `mon`. Note which of `KEEPER_FILE_*` / `KEEPER_LAST_OK_*` / `FEEPAYER_*` fired and the smallest `maxStaleness` among relay markets (the `PRICE_*` lines): that is your time budget.
2. Is the process alive? launchd: `launchctl print gui/$(id -u)/<keeper-label> | head`; systemd: `systemctl status <keeper-unit>`; devnet reference: `bash ~/leanmig/svc/lean-keeper/scripts/lean-health.sh ~/leanmig/svc/lean-devnet` prints one JSON line (`status` DOWN/DEGRADED/OK, exit 2/1/0).
3. Fee payer empty? `solana balance <KEEPER_FEE_PAYER> --url "$(cat $RPC_FILE | cut -d, -f1)"` (do not echo the url). Below `KEEPER_SOL_CRIT_FLOOR`: top up from the treasury key (a human with that key, never the keeper). Expected: `FEEPAYER_OK` on the next pass.
4. Restart: launchd `launchctl kickstart -k gui/$(id -u)/<keeper-label>`; systemd `systemctl restart <keeper-unit>`. Expected within 2 minutes: `KEEPER_FILE_STALE` gone, `KEEPER_LAST_OK_*` gone, `PRICE_*` ages falling back under the WARN line.
5. If it restarts and dies again: read the last 50 lines of the keeper log; consecutive RPC errors mean RB-6; "layout"/"magic" errors after a program upgrade mean RB-9; a wrong-cluster or wrong-manifest error means someone changed config.
6. If prices cannot be restored before the smallest `maxStaleness` runs out: tell the Decider. Options: (a) run the keeper job by hand from another machine (permissionless: the keeper binary with a different funded key), (b) accept reduce-only and let the protocol's stale path run, (c) RB-4/RB-5 if the Decider wants an orderly stop.
7. Monitor itself silent (no heartbeat)? The dead man's switch paged you: check the monitor host, `launchctl list | grep percolator.monitor` / `systemctl status percolator-monitor.timer`, the state file path, disk space. Until it runs again nobody is watching: run `mon` by hand every 5 minutes.

**Done when:** `mon` shows no `KEEPER_*`/`FEEPAYER_*` WARN/CRIT for 10 minutes and RESOLVED notifications arrived.

## Markets left out
`KEEPER_MARKETS_LEFT_OUT`: the keeper runs, but serves only `LEAN_MAX_MARKETS` markets. Raise it above the number of markets, and `LEAN_RPC_PER_MIN` with it (100 and 240 were enough for 56 markets), restart the keeper, and check `cut: 0` in its health file. On 25 Dec 16 of 56 markets stood still for at least 19 minutes behind a WARN.

## Slow tick vs failing tick (22 Dec soak finding)
`KEEPER_CODE_DEGRADED` with "tick slow: running Ns" is not an outage: the tick is progressing but RPC calls are paced (relay: one `getSignatureStatuses` per crank). Check `delayed N (S s)` in the keeper's `health code` log line. If the primary is a keyed provider, make sure `LEAN_RPC_HOST_SCALE=<host>=<factor>` raises the pacer's free-tier limits for it; otherwise 40+ relay markets cannot all be cranked inside 60 s. `KEEPER_CODE_DOWN` ("ticks failing (N in a row)" or "no tick completed for N s") is the real outage: go to step 1.
