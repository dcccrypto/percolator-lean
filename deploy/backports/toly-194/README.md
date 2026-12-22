# Backport: vault dust request pins the AMM exit (Toly #194)

Not adopted yet: `release.json` is unchanged. Merging this folder changes no program.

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

**To adopt**
- The program grows by 5,832 bytes: a devnet upgrade needs `solana program extend` first.
- Update the vault entry in `release.json` and the other places that pin 593c60c7 (`git grep 593c60c7`).
- The keeper must send Op 9 for matured requests, then Op 8. The SDK stops at Op 8 today. Without a caller the fix does nothing.
- Lite council.
