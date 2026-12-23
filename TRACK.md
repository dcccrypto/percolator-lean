# Devnet track

This branch is upstream `main` with three changes: the sibling-gain credit for opening trades (upstream #342) is taken out, funding
is counted in K units (our fix for upstream #406), and the step in back-to-back slots is exactly half of the full step (#405).
Upstream #380 and #381 are open against it.

- Opens and buys (Ops 11 and 23) need full initial margin in real money (`requirePortfolioIm`), as before upstream `b6d44bbb`.
- Core Op 4 takes funding (`u64` at ix+10) in K units, 1/10,000 of a price atom; the oracle adapter sends the same unit. Upstream takes whole
  price atoms, so an old sender on this Core pays 1/10,000 of the funding and a new sender on an old Core is refused with 104.
- One slot after the last update Core allows `floor(price * maxMoveBps / 20000)`. Upstream halves whole bps (5 becomes 2). The oracle adapter refuses (104) a crank
  that should move the mark but whose step is 0, so a frozen price goes stale. `EwmaOracle` is unchanged; its step is never larger than Core's.
- Everything else is upstream. Upstream docs still describe the credit; for this branch this file is right.
- `Percolator/Verify/TypedCertifiedCore.lean` and `TypedCertifiedIndex.lean` pin the Core bytes of this branch; `TypedCertifiedOracleAdapter.lean` and the index pin its oracle adapter.
