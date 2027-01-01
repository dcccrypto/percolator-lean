# OracleAmmMatcher, PercolatorVault, EarnTranche: follow-ups to #94, #95, #96 and #97

Three programs of an older devnet set. None belongs to the current set (`deploy/`), and the site offers none of them. This folder records a change
for each of them, with its tests. **Nothing here is deployed**, and the programs in `companions/tools/scenario-harness/elfs` stay the ones on devnet.

| | devnet | bytes | with this change | bytes |
|---|---|---|---|---|
| oracle_amm_matcher.so | 767549734d3f9ecfc237cc0936a9c65d2fc69ec99903e1e779cf34cc4e068636 | 35928 | 580eeece1aaf591cbb1b7412c15308503d7c0b25e234cdbf63d47f1fa6894bd1 | 36008 |
| percolator_vault.so | f0e07408e7b7145f8bf0cee6b6ea0fb8cde92b606cc0d27bfe193cf080fc85a9 | 74480 | e3a43f1b53b047d666d08756513944778d932e37bb4a9c9fc7610b7c14f48089 | 76344 |
| earn_tranche.so | 1798d50e2f7fdc44e374a7850db3bb46120ccf05647e77070cd0c93ccd16bf8f | 89032 | 7ba24518e441672a54cf6b865c5b7a867ad5267838b4adf0aedf600302edf238 | 89632 |

**OracleAmmMatcher** (`Percolator/Matchers/Impl/OracleAmmDsl.lean`)
- `mode = 4` and the skew rebate follow one rule in a wind-down, on a stale market and under ADL: `mode = 4` answers 600, and a close is filled without the rebate.
- The volume counters stand still while ADL has changed a side.
- Not in this change: the inventory cap under ADL (#95). The matcher would need the ADL ratio, and Core does not send it.

**PercolatorVault** (`Percolator/PercolatorVault.lean`, `Percolator/Vault/Impl/VaultDsl.lean`)
- New Op 10 `ReleaseEarlyRequest`, open to all. Accounts `vault (W)`, `receipt (W)`, data `[10]`. It takes one queued request out of the count that Op 8 waits for, if the request is older
  than the current stop, was made at least 150 slots ago and cannot be paid yet, and if everything queued outside the count (made after the stop, released before, and this request) is at most a quarter of the shares left once
  the others in the count are paid. The request keeps its shares, date and payout cap. The next Op 7 counts it again.
- A request made later is not limited by this. With a lockup no longer than the delay it is due at least 150 slots after a released one; with a longer lockup it can be due first.
- Refusals: 502 more than a quarter together, 512 nothing queued before the stop, 514 younger than 150 slots, 515 already due (Op 3 or Op 9 pays it).
- A released request counts as made after the stop, so its owner can cancel it with Op 6.
- No account changes its layout.

**EarnTranche** (`earn.patch`, for `companions/earn-tranche/Companions/EarnTranche.lean`)
- `InitPins` and every read of the pins account accept one address, the PDA of `["etpn"]` with the canonical bump, as in `BufferTranche`. Anything else answers 1103.
- It is a patch and not an edit, so that the source in this branch stays the source of the program on devnet.

**Tests.** Every row fails on the devnet program and passes on the new one.

    deploy/backports/ours-companions-0101/verify-core.sh /path/to/clone    # vault and matcher: 13 rows, svm-runner/src/matcher_vault_tests.rs
    deploy/backports/ours-companions-0101/verify-earn.sh                   # EarnTranche: companions/tools/scenario-harness/tests/addon_earn_pins.rs

Both rebuild the two versions from source and compare the hashes. CI runs the same scripts.

**Proofs** (`proofs.patch`). The statements about the matcher's flags name both bits now; the dispatch table of the vault has the new row. New: `vault_op10_coreRely`, Op 10 leaves Core's accounts alone. What Op 10 checks and writes in the vault is covered by the tests only. `AbstractCensorshipBounds.lean` (from `../ours-405`) gets the two new names of `if_pos` and `if_neg`, so that the whole set builds with `--wfail`; no statement changes. The modules that import the two programs are built in CI on the branches `ci/matcher-vault-proofs-0101` and `ci/matcher-vault-proofs2-0101`; the run links are in the PR.

**Before this goes anywhere:** the full review for programs that hold money. Op 10 is new and open to all; start there.
