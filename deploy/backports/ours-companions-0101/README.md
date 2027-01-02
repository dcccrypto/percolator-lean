# OracleAmmMatcher, EarnTranche: follow-ups to #94, #95 and #97

Two programs of an older devnet set. Neither belongs to the current set (`deploy/`), and the site offers neither of them. This folder records a change
for each of them, with its tests. **Nothing here is deployed**, and the programs in `companions/tools/scenario-harness/elfs` stay the ones on devnet.

| | devnet | bytes | with this change | bytes |
|---|---|---|---|---|
| oracle_amm_matcher.so | 767549734d3f9ecfc237cc0936a9c65d2fc69ec99903e1e779cf34cc4e068636 | 35928 | 580eeece1aaf591cbb1b7412c15308503d7c0b25e234cdbf63d47f1fa6894bd1 | 36008 |
| earn_tranche.so | 1798d50e2f7fdc44e374a7850db3bb46120ccf05647e77070cd0c93ccd16bf8f | 89032 | 7ba24518e441672a54cf6b865c5b7a867ad5267838b4adf0aedf600302edf238 | 89632 |

**OracleAmmMatcher** (`Percolator/Matchers/Impl/OracleAmmDsl.lean`)
- `mode = 4` and the skew rebate follow one rule in a wind-down, on a stale market and under ADL: `mode = 4` answers 600, and a close is filled without the rebate.
- The volume counters stand still while ADL has changed a side.
- Not in this change: the inventory cap under ADL (#95). The matcher would need the ADL ratio, and Core does not send it.

**PercolatorVault** stays as it is; `verify-core.sh` rebuilds it with the changed source and compares the hash with the devnet program. #96 is not part of this change.

**EarnTranche** (`earn.patch`, for `companions/earn-tranche/Companions/EarnTranche.lean`)
- `InitPins` and every read of the pins account accept one address, the PDA of `["etpn"]` with the canonical bump, as in `BufferTranche`. Anything else answers 1103.
- It is a patch and not an edit, so that the source in this branch stays the source of the program on devnet.

**Tests.** Every row fails on the devnet program and passes on the new one.

    deploy/backports/ours-companions-0101/verify-core.sh /path/to/clone    # matcher: 3 rows, svm-runner/src/matcher_tests.rs
    deploy/backports/ours-companions-0101/verify-earn.sh                   # EarnTranche: companions/tools/scenario-harness/tests/addon_earn_pins.rs

Both rebuild the two versions from source and compare the hashes. CI runs the same scripts.

**Proofs** (`proofs.patch`). The statements about the matcher's flags name both bits now. `AbstractCensorshipBounds.lean` (from `../ours-405`) gets the two new names of `if_pos` and `if_neg`, so that the whole set builds with `--wfail`; no statement changes. The modules that import the program are built in CI on the branch `ci/matcher-0102`.

**Before this goes anywhere:** the full review for programs that hold money.
