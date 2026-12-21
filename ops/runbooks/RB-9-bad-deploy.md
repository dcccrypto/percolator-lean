# RB-9 Bad deploy / wrong ELF detected
**Alerts:** `INTEG_HASH_MISMATCH`, `INTEG_AUTH_MISMATCH`, `INTEG_AUTH_CHANGED`, `INTEG_PROGRAM_MISSING`, `INTEG_PROGRAMDATA_INVALID`, `INTEG_NOT_UPGRADEABLE_LOADER`, `MONITOR_UNPARSED_ACCOUNTS`, sometimes `CONS_*`. **Who:** on call; **Decider** at step 3.

**Protocol guarantee:** the Lean certificates apply to the certified ELF hashes only (`companions/ci/*-elf-hashes.txt`, Core `TypedCertified*.lean`). Any other bytes carry no guarantee. A program whose upgrade authority is burned cannot change; one with an authority can be replaced by whoever holds it.
**Operator action:** establish which bytes are live and whether the change was authorised, and tell the Decider. There is no on-chain pause: a halt (RB-4) freezes the marks, it does not stop trading and does not stop replaced code from touching the vault. The containment is the authority (RB-8 step 2) and a roll-forward to the certified ELF (step 4).

1. Read the alert data: `program`, `onchain` hash, `certified` hash, deploy `slot`. Re-run from a second provider: `node ops/monitor/check.mjs --manifest $MANIFEST --rpc-file $RPC_FILE_2 --once --format json --checks integrity`.
2. Was this deploy planned? Check the deploy log / release ticket and the upgrade transaction (`solana program show <program_id> --url ...` prints authority, last deploy slot, data length; do not print keyed urls).
   - Planned and the manifest is out of date: update the manifest through review, never silence the check. The release is not done until `INTEG_SUMMARY` is OK.
   - Planned but wrong ELF (built from the wrong commit/toolchain): go to 4.
   - Not planned: security incident. RB-8 step 2 first (authority; no on-chain pause exists), keep evidence (RB-3 step 3). Freezing the marks (RB-4, Decider approval) is a separate decision with its own window and risks: it does not stop trading.
3. Decider chooses: (a) roll forward to the certified ELF, (b) freeze the marks (RB-4: this does not stop trading, opens and liquidations keep running at the frozen mark until `maxStaleness`) and wind down (RB-5) while the cause is found, (c) accept (only if the new bytes are certified and the manifest is updated).
4. Roll forward (authority holders only): rebuild the certified ELF with the recorded recipe (`companions/build*.sh`, `companions/ci/check-*-elf.sh`, Core `a653dcf` + lean-svm `24dcb46`), verify `sha256sum` equals the certified hash BEFORE deploying, deploy with the authority, then `mon --checks integrity`. Expected: `INTEG_SUMMARY 15/15` (or the manifest's count). The deploy tooling is `deploy/` (other lane); this runbook only specifies the verification.
5. Authority wrong (`INTEG_AUTH_MISMATCH`): if the authority should have been burned and is not, or is a key not in the manifest, treat as RB-8 step 2. To burn (an irreversible mainnet action: Decider only): `solana program set-upgrade-authority <program_id> --final`.
6. `MONITOR_UNPARSED_ACCOUNTS` without hash mismatch: accounts matched our size/offset filters but failed magic/size: a layout change with the same hash is impossible, so check the filters (manifest points at a different Core than the one deployed?).
7. Write down the incident: which hash was live for how long, who deployed, what ran against it (liquidations, trades in that window: `getSignaturesForAddress` on the program between the deploy slot and now).

**Done when:** `INTEG_SUMMARY` OK for all programs, `CONS_OK`, and the Decider's note is filed.
