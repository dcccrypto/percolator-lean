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

**Known limits** (Toly's design, kept as pinned; the vault ELF is exactly his `abffc019`)
- Anyone can settle a matured request at the vault's current NAV, at a slot of their choosing. A holder cannot defer it past its unlock slot.
- The payout is `min(live value, the exit cap taken at request time)`, always. On a vault with `withdrawDelaySlots > 0` that is also what Op 3 pays for a queued request. On a vault with `withdrawDelaySlots = 0`, Op 3 pays the live value but Op 9 pays the capped value: a NAV rise after the request goes to the remaining holders, and a caller who can move NAV in the same transaction (a large deposit) can profit from that. Do not rely on Op 9 for delay-0 vaults. On 22 Dec all 10 vaults of our devnet vault program have a delay of 6 or 30 slots, none 0. Our keeper skips delay-0 vaults.
- A queued request can still be kept alive, at the cost of transaction fees only: a top-up of the receipt re-locks it (`lastDepositSlot`, only when the vault has `lockupSlots > 0`; our 10 devnet vaults have lockup 0), and Op 6 + Op 5 re-queue it with a fresh timer (only when `withdrawDelaySlots > 0`). So Op 9 closes the "never comes back" case, not the "keeps coming back" case. Filed upstream as percolator-lean #367. This backport does not reject deposits onto a receipt with a queued withdrawal: it would close only the top-up half, the re-queue is as cheap, our own EarnTranche deposits onto a receipt while an exit batch is open, and the change would move the vault ELF away from Toly's pinned `abffc019` and its proofs.
- Op 9 pays only to a token account owned by the request owner in the vault's quote mint. A wrong owner fails 111, a wrong mint 112, a missing or closed payout account fails 505 and the request stays queued; the owner, or anyone creating the owner's token account, can fix that.
- A vault that still has open positions needs the market accounts appended (as Op 3 does); our keeper settles flat vaults only.
- The owner wallet account (account 2) only receives the rent refund of an emptied receipt. The program checks it equals the receipt owner (`PErr.ownerMismatch`); no test covers that check on its own.

**To adopt**
- percolator-lean#47 updates `release.json` and every place that pinned 593c60c7.
- The program grows by 5,832 bytes: a devnet upgrade needs `solana program extend` first (steps in `deploy/UPGRADE-devnet-bp1222.md`, added by #47).
- The keeper sends Op 9 for matured requests, then Op 8 when `matcherCtx` is configured (percolator-oracle-keeper#573, off by default).
