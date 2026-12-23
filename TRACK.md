# Devnet track

This branch is upstream `main` with one change: the sibling-gain credit for opening trades (upstream #342) is taken out.
Upstream #380 and #381 are open against it.

- Opens and buys (Ops 11 and 23) need full initial margin in real money (`requirePortfolioIm`), as before upstream `b6d44bbb`.
- Everything else is upstream. Upstream docs still describe the credit; for this branch this file is right.
- `Percolator/Verify/TypedCertifiedCore.lean` and `TypedCertifiedIndex.lean` pin the Core bytes of this branch.
