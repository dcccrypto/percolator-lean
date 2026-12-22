# Backport: vault dust request pins the AMM exit (Toly #194)

Merging this folder changes no program. Moving `deploy/release.json` to these bytes requires a separate vault release PR (`dcccrypto/percolator-lean#47` is Core-only and leaves `percolator_vault.so` at `593c60c7`).

**Bug in the release** (`percolator_vault.so` 593c60c7, Toly a653dcf). Bob deposits $1 in an LP vault, queues a withdrawal of
1 share and never comes back. Alice queues 60% and the AMM exit is armed (Op 7, anyone). Alice is paid. Bob's share is still
queued, so Op 8 (`CancelVaultAmmExit`) fails 515 forever (`PercolatorVault.lean:1761` in release / `:1763` patched, `require (pendSh == 0)`)
and every new position against the vault fails 600. Only Bob can clear his request. No funds are lost, but the vault never opens risk again.

**Fix**: Toly's commit `14c4c52`, a clean cherry-pick onto `6e14984` with its proofs (no changes to program source). New Op 9
`SettleMaturedWithdrawVault`: anyone can settle a matured request; the payout goes only to an initialized SPL Token / Token-2022
account owned by the request owner in the vault's quote mint, and an emptied receipt's rent goes only to the receipt owner's wallet.
Other ops are unchanged.

| | sha256 | bytes |
|---|---|---|
| release | 593c60c71659f3d562efa83f6765a81bb02de784a616705c823cc99bdb4d1066 | 63288 |
| backport | abffc0196a2bdc86a626a7eb5907c8e02cafad9fe3747482a328303d870ec4e2 | 69120 |

The backport ELF is the one Toly pinned at `14c4c52` (`TypedCertifiedPercolatorVault.lean:21-23`).

**Test**: `boring_96_vault_dust_pending...` (in `fix.patch`). Changes from Toly's `14c4c52` version:
- The "Op 9 before unlock" check (`514`) is asserted after the `515` / `600` symptom, so the release run shows the bug and not just a missing opcode (`Custom(123)`).
- Added Op 9 guard checks covering all previously untested non-equivalent guards: wrong owner wallet paired with the owner's valid token account (`111`, mutant M05), missing payout account (`505`), lockup gate (`501`, M06), same-slot NAV guard with open legs (`501`, M07) plus open-leg Op 9 settlement, exit-cap payout limit after a +50% NAV gain (M09), foreign-vault receipt (`506`, M10), and full-receipt closure rent refund to the receipt owner.

    deploy/backports/toly-194/verify.sh /path/to/clone

rebuilds all four release ELFs (`percolator.so`, `oracle_adapter.so`, `oracle_amm_matcher.so`, `percolator_vault.so`) and the
patched `percolator_vault.so` from source, checks every hash, and requires `boring_96` to fail on the release ELF and pass on
the backport ELF. CI (`.github/workflows/backport-toly-194.yml`) runs the same script; Toly's Lean proof modules in `fix.patch`
are not kernel-built by this workflow.

**Known limits** (Toly's design, kept as pinned; the vault ELF is exactly his `abffc019`)
- Anyone can settle a matured request at the vault's current **realized** NAV (`totCap = capital + totalLockedMm`, `PercolatorVault.lean:749-763, :1857` — unsettled positive PnL `posPnlSum` is excluded while losses are reflected, matching Op 3), at a slot of their choosing. A passive holder cannot defer settlement past `withdrawUnlockSlot` simply by waiting (for active deferral, see the `#367` bullet below).
- The payout is `min(live value, exitCapPayout taken at request time)`, unconditionally (`pvExitCapLimit`, `PercolatorVault.lean:1865`). On a vault with `withdrawDelaySlots > 0`, Op 3 applies the same cap (`pvQueuedPayout`, `:1427, :924-925`). On a vault with `withdrawDelaySlots = 0`, Op 3 pays the live value (`livePayout`) while Op 9 still pays the request-time cap: if NAV rises after `RequestWithdrawVault`, an external Op 9 forces the holder out at the stale cap and leaves `livePayout - exitCapPayout` in the vault for remaining holders. On a flat vault with `lockupSlots = 0`, an outsider can bundle `[Op 2 large deposit, Op 9 on the queued receipt, Op 3 withdraw all]` in one transaction to dilute the share pool right before Op 9 and capture most of that spread (with `lockupSlots > 0` or open legs, existing LPs capture it pro rata). Do not rely on Op 9 on delay-0 vaults; skipping delay-0 vaults in a keeper does not stop permissionless callers. Local deployment manifests configure `withdrawDelaySlots` of 300 (devnet) or 2800 (mainnet dry-run); the 22 Dec devnet read recorded 10 vaults with delay 6 or 30 slots and lockup 0, none delay 0.
- A queued request can still be kept open: Op 6 + Op 5 re-queues it with a fresh timer at the cost of transaction fees only (no shares burned; requires `withdrawDelaySlots > 0`), and a top-up via Op 2 resets `lastDepositSlot` at the cost of transaction fees plus deposited quote capital that stays the holder's minted shares (only delays Op 9 when `lockupSlots > 0`). So Op 9 closes the "never comes back" case, not the "keeps coming back" case (filed upstream as `aeyakovenko/percolator-lean#367`, closed). This backport does not reject deposits onto a receipt with a queued withdrawal: doing so closes only the top-up half (Op 6 + Op 5 is cheaper), breaks our own `EarnTranche` which intentionally deposits onto a receipt while an exit batch is open (`companions/earn-tranche/Companions/EarnTranche.lean:1814-1823, :2344-2347`), and would fork the vault ELF away from Toly's pinned `abffc019` and its proofs.
- Op 9 pays only to an initialized SPL Token or Token-2022 account (`dataLen >= 165`, state byte `108 == 1`) owned by the request owner in the vault's quote mint (`PercolatorVault.lean:618-621, :1826-1831`). A missing, closed, short-data, or uninitialized payout account fails `505` (`VErr.feeTokBad`); a wrong token-account owner fails `111` (`PErr.ownerMismatch`); a wrong mint fails `112` (`PErr.mintMismatch`). On `505`, the request stays queued until the owner (or anyone creating the owner's token account) creates it.
- A vault with open positions (`totalIm > 0`) needs the market accounts, matcher context, and live feeds appended (as Op 3 does), and enforces the same-slot NAV guard (`501`) and `/ 5` exit IM gate (`510`).
- The owner wallet account (account 2) is writable and only receives the rent refund of an emptied receipt. `PercolatorVault.lean:1822` checks it equals `receipt.owner` (`111`, `PErr.ownerMismatch`), directly tested in `boring_96` (mutant M05).

**To adopt**
- Open a separate vault release PR (not `dcccrypto/percolator-lean#47`, which is Core-only and keeps `percolator_vault.so` at `593c60c7`) to update `deploy/release.json` and certified hash pins from `593c60c7` to `abffc019`.
- The program grows by 5,832 bytes (`63288` -> `69120`): a devnet upgrade needs `solana program extend` first (plus a vault upgrade runbook in that release PR; `deploy/UPGRADE-devnet-bp1222.md` in `#47` covers Core only).
- Keeper automation for Op 9 (and Op 8 when `matcherCtx` is configured) was drafted in `percolator-oracle-keeper#573` (closed; follow-up deferred after `percolator-oracle-keeper#576`) and must stay off until the vault program is upgraded, settling flat `withdrawDelaySlots > 0` vaults only.
