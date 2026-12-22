# Backport: vault dust request pins the AMM exit (Toly #194)

Merging this folder changes no program. The release set moves to these bytes in percolator-lean#47 (together with #45).

**Bug in the release** (`percolator_vault.so` 593c60c7, Toly a653dcf). Bob deposits $1 in an LP vault, queues a withdrawal of
1 share and never comes back. Alice queues 60% and the AMM exit is armed (Op 7, anyone). Alice is paid. Bob's share is still
queued, so Op 8 (`CancelVaultAmmExit`) fails 515 forever (`PercolatorVault.lean:1761`, `require (pendSh == 0)`) and every new
position against the vault fails 600. Only Bob can clear his request. No funds are lost, but the vault never opens risk again.

**Fix**: Toly's commit `14c4c52`, a clean cherry-pick with its proofs. New Op 9 `SettleMaturedWithdrawVault`: anyone can settle a
matured request; the payout goes only to a token account owned by the request owner. Other ops are unchanged.

| | sha256 | bytes |
|---|---|---|
| release | 593c60c71659f3d562efa83f6765a81bb02de784a616705c823cc99bdb4d1066 | 63288 |
| backport | abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2 | 69120 |

The backport ELF is the one Toly pinned at `14c4c52` (`TypedCertifiedPercolatorVault.lean:23`).

**Test**: `boring_96_vault_dust_pending...` (in `fix.patch`). One change from Toly's version: the "Op 9 before unlock" check is
asserted after the 515 / 600 symptom, so the release run shows the bug and not just a missing opcode.

    deploy/backports/toly-194/verify.sh /path/to/clone

rebuilds both ELFs from source, checks both hashes, and requires fail on release / pass on backport. CI runs the same script.

**Known limits** (user docs: these are Toly's design, kept as pinned)
- Anyone can settle a matured request at the vault's current NAV. A holder who queued and waits cannot keep the request open past its unlock slot; the payout is `min(live value, the exit cap snapshot)`.
- A queued request can still be kept alive: a top-up on the receipt re-locks it (`lastDepositSlot`), and Op 6 + Op 5 re-queues it with a fresh timer. Each costs the holder gas and a share. So Op 9 closes the "never comes back" case, not the "keeps coming back" case. Filed upstream as percolator-lean #367. This backport does not reject deposits onto a receipt with a queued withdrawal: that closes only the top-up half (a re-queue is as cheap), and it would change the vault ELF away from Toly's pinned `abffc019` and its proofs.
- Op 9 pays only to a token account owned by the request owner in the vault's quote mint. If that account does not exist or is closed, Op 9 fails (111/112) and the request stays; the owner (or anyone, by creating the owner's ATA) can fix it.
- A vault that still has open positions needs the market accounts appended (as Op 3 does); our keeper settles flat vaults only.

**To adopt**
- percolator-lean#47 updates `release.json` and every place that pinned 593c60c7.
- The program grows by 5,832 bytes: a devnet upgrade needs `solana program extend` first (steps in the release PR's UPGRADE.md).
- The keeper sends Op 9 for matured requests, then Op 8 when `matcherCtx` is configured (percolator-oracle-keeper#573, off by default).
