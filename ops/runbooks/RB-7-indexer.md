# RB-7 Indexer behind or corrupt
**Alerts:** `INDEXER_NOT_OK`, `INDEXER_UNREACHABLE`, `INDEXER_PASS_AGE_*`, `INDEXER_BEHIND`, `INDEXER_DEGRADED`, `INDEXER_LAG_*`, `INDEXER_LAST_ERROR`. **Who:** on call.

**Protocol guarantee:** the indexer is a read model of chain history. Losing or corrupting it loses no money and no position; the chain is the source of truth and the indexer can always be rebuilt from it. Trading, withdrawals and keeper work do not depend on it. (The app/history UI does.)
**Operator action:** get a correct read model back; never "repair" rows by hand.

1. `curl -s http://127.0.0.1:8791/health` (reference devnet port). Fields: `ok`, `status` (ok | catching-up | degraded | stale), `behind`, `lastPassAgeSec`, `lastError`, `newestSlot`, `skippedSignatures`, `counts`. 503 / `ok:false` = no pass for 5 min.
2. `catching-up` / `behind`: let it run; expect `lastPassAgeSec` small and `newestSlot` rising. If it does not move in 10 minutes: restart (launchd `launchctl kickstart -k gui/$(id -u)/<indexer-label>`, devnet label `com.percolator.lean-indexer-devnet`).
3. `lastError` names the RPC: RB-6. Names a parse/layout error after a program upgrade: RB-9 (is the deployed program the manifest's?), then upgrade the indexer parsers.
4. `degraded` (`skippedSignatures > 0`): it gave up on transactions (RPC pruned them or kept failing). Rebuild (step 6) after RPC is healthy.
5. **Corrupt** (counts go backwards, duplicate or missing rows, chain-vs-index mismatch found by `ops` or by the app): do not edit the database.
6. **Rebuild from chain:** stop the indexer; keep the old database file as evidence (rename, never delete in the incident); start a fresh database with `backfill` from the first slot of the Core program (the manifest's deploy slot, `ProgramData.slot`); wait for `status: ok` and `behind: false`. Use an RPC that keeps full history (a paid archival provider), or the public archive; the indexer reports `skippedSignatures` for anything it could not fetch.
7. Verify the rebuild against the chain: `counts.markets` equals the number of Market accounts of the Dex (`mon` conservation line prints the market count), and a spot check of three portfolios (capital from the indexer == `getAccountInfo`).
8. Tell users only if the app showed wrong history: "history view was delayed/incorrect between T1 and T2; balances and positions on chain were never affected".

**Done when:** `INDEXER_OK` for 10 minutes and counts match the chain.
