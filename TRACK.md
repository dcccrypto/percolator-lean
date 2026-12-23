# Devnet track

This branch is upstream `main` with two changes: the sibling-gain credit for opening trades (upstream #342) is taken out, and funding
is counted in K units (our fix for upstream #406).
Upstream #380 and #381 are open against it.

- Opens and buys (Ops 11 and 23) need full initial margin in real money (`requirePortfolioIm`), as before upstream `b6d44bbb`.
- Core Op 4 takes funding (`u64` at ix+10) in K units, 1/10,000 of a price atom; the oracle adapter sends the same unit. Upstream takes whole
  price atoms, so an old sender on this Core pays 1/10,000 of the funding and a new sender on an old Core is refused with 104.
- Everything else is upstream. Upstream docs still describe the credit; for this branch this file is right.
- `Percolator/Verify/TypedCertifiedCore.lean` and `TypedCertifiedIndex.lean` pin the Core bytes of this branch; `TypedCertifiedOracleAdapter.lean` and the index pin its oracle adapter.
