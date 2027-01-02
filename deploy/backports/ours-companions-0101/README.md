# OracleAmmMatcher, EarnTranche: follow-ups to #94 and #97

Two programs of an older devnet set; the site offers neither of them. `deploy/release.json` and `deploy/devnet-track.json` still list both, without the change recorded here, so a release made from those files does not contain it.
This folder records a change for each of them, with its tests. **Nothing here is deployed**, and the programs in `companions/tools/scenario-harness/elfs` stay the ones on devnet.

| | devnet | bytes | with this change | bytes |
|---|---|---|---|---|
| oracle_amm_matcher.so | 767549734d3f9ecfc237cc0936a9c65d2fc69ec99903e1e779cf34cc4e068636 | 35928 | 81193a94be0673ebea45b27ce53cffd6edfd88e99f8e40c6d41566e8c4345504 | 35928 |
| earn_tranche.so | 1798d50e2f7fdc44e374a7850db3bb46120ccf05647e77070cd0c93ccd16bf8f | 89032 | 7ba24518e441672a54cf6b865c5b7a867ad5267838b4adf0aedf600302edf238 | 89632 |

**OracleAmmMatcher** (`Percolator/Matchers/Impl/OracleAmmDsl.lean`)
- `mode = 4` and the skew rebate follow one rule in a wind-down, on a stale market and under ADL: `mode = 4` answers 600, and a close is filled without the rebate.
- Not in this change: #95, the inventory cap and the volume counters under ADL. The matcher would need the ADL ratio, and Core does not send it.

**PercolatorVault** stays as it is; `verify-core.sh` rebuilds it with the changed source and compares the hash with the devnet program. #96 is not part of this change.

**EarnTranche** (`earn.patch`, for `companions/earn-tranche/Companions/EarnTranche.lean`)
- `InitPins` and every read of the pins account accept one address, the PDA of `["etpn"]` with the canonical bump, as in `BufferTranche`. Anything else answers 1103.
- It is a patch and not an edit, so that the source in this branch stays the source of the program on devnet.

**Tests.** Each row tells the two versions apart.

    deploy/backports/ours-companions-0101/verify-core.sh /path/to/clone    # matcher: 2 rows, svm-runner/src/matcher_tests.rs
    deploy/backports/ours-companions-0101/verify-earn.sh                   # EarnTranche: companions/tools/scenario-harness/tests/addon_earn_pins.rs

Both rebuild the two versions from source and compare the hashes. CI runs the same scripts.

**Proofs** (`proofs.patch`). The statements about the matcher's flags name both bits now. `AbstractCensorshipBounds.lean` (from `../ours-405`) gets the two new names of `if_pos` and `if_neg`, so that the whole set builds with `--wfail`; no statement changes. The modules that import the program are built in CI on the branch `ci/matcher-0102`.

**Before this goes anywhere:** the full review for programs that hold money.
