# RB-3 Conservation violation (money invariant broken)
**Alerts:** any `CONS_*` CRIT. **Who:** on call starts; **Decider** decides everything after step 3. This is the worst alert the monitor has: treat it as a possible loss of user funds until proven a monitor fault.

**Protocol guarantee (what a violation contradicts):** `C + I + R + F + B = V <= SPL vault` on every Dex (INVARIANTS.md row 1, Lean `vault_never_insolvent`), and the per-market / per-portfolio sums match the Dex totals. A real break means the deployed bytes are not the proven ones, or an account was written by something that is not Core. The proofs do not cover the operator: there is no admin opcode that can move vault tokens.
**Operator action:** freeze, preserve evidence, find out which side is wrong (chain or monitor), let the Decider choose.

1. Confirm in 60 seconds, from a second RPC provider: `node ops/monitor/check.mjs --manifest $MANIFEST --rpc-file $RPC_FILE_2 --once --format json --checks conservation,integrity > /tmp/rb3-confirm.json`. Same CRIT code and delta on both providers = real. `CONS_READ_ERROR` is not a violation (RB-6).
   - `CONS_SURPLUS_GREW` is a donation, not an incident.
   - Cross-account sum mismatches are re-read twice before they alert; one that persists is real.
2. **Freeze (stops new risk; does not touch funds):** halt every relay of the affected Dex. Decider approves, guardian holders sign:
   `node ops/tools/halt-relay.mjs --manifest $MANIFEST --rpc-file $RPC_FILE --cluster mainnet-beta --all`  (dry run: prints the plan and simulation; read it)
   then `--send --keypair <guardian.json> --i-have-approval` with `PERCOLATOR_MAINNET_HALT_APPROVED=yes`, or `--emit-unsigned halt.json` for a Squads proposal. Expected: each cfg `verified halt=1`; `mon` shows `RELAY_HALTED` (ack it with `--ack-halted`). Existing positions can still close; withdrawals still work (they are Core, not relay).
   Pause the keeper's liquidations? **No**: leave it running unless the Decider says otherwise; liquidations are what keep the book solvent. Stop only a keeper whose key you suspect (RB-8).
3. **Preserve evidence before anything changes:** (a) `getProgramAccounts` dumps of the Dex, vault, markets and portfolios at the current slot (`mon --format json` has slot and the numbers; add `solana account <dex> --output json --url ...` for the Dex and vault), (b) the last 500 signatures of the Core program and of the vault token account (`solana transaction-history`), (c) `INTEG` result and the ProgramData hash, (d) the monitor state file and log. Hash and copy off the host. Do not restart services that hold logs.
4. Triage (on call, 30 minutes max, then hand the findings to the Decider):
   - `INTEG_*` also CRIT: the code is not the certified code: RB-9 (and RB-8 if the upgrade authority is not the expected one).
   - `CONS_VAULT_SHORT` with vault authority intact: tokens left the vault. Find the transaction: compare the vault's token transaction history with Dex `vaultBalance` movements; an outflow not matched by a Core withdraw/liquidation/claim is theft.
   - `CONS_SUM` or sums off by small deltas right after a program upgrade: layout drift between deployed program and manifest (RB-9).
   - Only `CONS_OI_*`/`CONS_FRONT_COUNTER`/`CONS_PORTFOLIO_LEGS`: accounting inside one market is inconsistent while custody is intact: freeze (step 2) and wind that market down (RB-5) after the Decider agrees.
5. **Decide (Decider):** (a) false alarm (monitor bug, layout drift): fix the monitor, un-halt (RB-4 `--unhalt`), post "no loss" with the evidence; (b) real, custody intact: keep halted, wind down affected markets (RB-5), let users close and withdraw; (c) real, tokens missing: keep halted, do not wind down anything that makes the shortfall worse without the Decider, notify users with facts only (amount if known, what is frozen, what users can do), engage whoever needs to know. Nobody else announces anything.
6. Closing the incident needs the Decider's written note, the evidence folder and a green `mon --checks conservation` for 30 minutes.

**What you cannot do:** change a market, move vault funds, force-resolve. If it is not in this list, Core cannot do it.
