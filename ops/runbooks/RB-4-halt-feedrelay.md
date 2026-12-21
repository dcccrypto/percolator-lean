# RB-4 HALT via the FeedRelay lever
**Alerts:** `RELAY_HALTED` (unacknowledged) / `RELAY_HALTED_ACKED`. **Who:** the **Decider** orders; **guardian holders** sign. On call prepares and verifies.
**Authority:** `SetHalt` (FeedRelay op 2, data `[2, halt]`, accounts `cfg(W)`, `guardian(S)`) is accepted only from the cfg's `guardian`, which the Launcher pins to its `protocolOwner` (`feed-relay-spec.md`, Launcher `checkRelayOracle`: "guardian = protocolOwner"). Mainnet: a Squads vault. **UNRESOLVED (Khubair):** signer set and threshold; **UNRESOLVED:** whether the halt guardian and the program upgrade authority are the same multisig.

**Protocol guarantee (spec "Invariants (halt gate)"):** with `halt = 1` Push and Crank refuse (961) and write nothing; `handleSetHalt` writes only the halt bit. Core then ages: reduce-only until `maxStaleness`, wind-down possible after. `SetHalt(0)` before `maxStaleness` resumes. A halt does not touch funds, positions or withdrawals.
**Not available:** markets on a direct Pyth feed (no relay) cannot be halted; relays whose guardian is a different key need their own signer (the tool refuses a mixed set).

1. Decider states the scope in the incident channel: which markets (or all) and why. Write it down.
2. Dry run (default; sends nothing, simulates):
   ```sh
   node ops/tools/halt-relay.mjs --manifest $MANIFEST --rpc-file $RPC_FILE --cluster mainnet-beta --all
   ```
   Mainnet needs `--i-have-approval` AND `PERCOLATOR_MAINNET_HALT_APPROVED=yes` even for the dry run (the tool refuses otherwise, exit 3). Expected output (JSON lines): `plan` (action HALT, guardian, relays with `haltNow: 0`), `simulate ... ok: true`, `done ok: true sent: false`.
   One market only: `--market <MARKET_PUBKEY>`; one relay: `--cfg <RELAY_CFG>`. `--all` is limited to relays of the Dexes in the manifest.
3. Send, one of:
   - Guardian is a keypair (devnet/local): add `--send --keypair <guardian.json>`. Expected: `sent` with a signature, `verified ... halt: 1 ok: true` per relay, exit 0. The tool refuses a key that is not the cfg guardian (would fail 962).
   - Guardian is a Squads vault: `--emit-unsigned halt.json`, create the proposal from `instructions` (program, accounts, data `0201`), collect signatures, execute. Then verify with step 4.
4. Verify: `mon --checks state` shows `RELAY_HALTED` per relay (CRIT); acknowledge so it stops paging as unexplained: re-run the monitor with `--ack-halted <cfg1,cfg2>` (or list them under `monitor.expectedHalted` in the manifest). Within `maxStaleness` slots: `PRICE_*` ages climb, opens are refused, closes work.
5. Tell users, facts only: "Market X trading is paused by the protocol guardian at <UTC>. Existing positions can be closed and collateral withdrawn. Opening is disabled. Next update at <UTC>." No cause speculation.
6. Decide the end state before `maxStaleness` runs out (slotsLeft is in the `PRICE_*` reason):
   - Resume: fix the cause, then `--unhalt` (same flags). Expected `verified ... halt: 0`; cranks land again; the mark catches up at the clamp rate; opens work again.
   - Wind down: do nothing; after `maxStaleness` anyone runs Op 14: RB-5.
7. Un-halt checklist: cause fixed and written down, `mon` has no CRIT, keeper alive (RB-1), source feed fresh (RB-2), Decider approval recorded.

**Rehearsed:** `ops/drills/drill-halt-winddown.sh` (local validator) and the devnet drill; evidence under `ops/drills/evidence/`.
