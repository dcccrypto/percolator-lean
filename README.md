# Percolator on Lean

The on-chain programs of [Percolator](https://devnet.percolator.trade), an exchange for perpetual futures on Solana. The engine is [Toly's Percolator engine](https://github.com/aeyakovenko/percolator-lean), whose repository name ours keeps; the exchange around it (launching a market, pricing, leverage, order fills, the creator's stake) is ours. The programs are written in [Lean 4](https://lean-lang.org) and compiled to Solana with [lean-svm](https://github.com/aeyakovenko/lean-svm).

**Not audited. It runs on devnet with test money only.**

- Try it: [devnet.percolator.trade](https://devnet.percolator.trade)
- Program ids and the source of each deployed program: [devnet.percolator.trade/developers](https://devnet.percolator.trade/developers)

## What devnet runs

| Program | What it does | Source |
|---|---|---|
| Engine | Holds the markets, the money and the positions, and settles trades | [`Percolator/Core`](https://github.com/dcccrypto/percolator-lean/tree/0a696c46/Percolator/Core) |
| Vault pricing | Quotes a price and a size to trades matched against a pool | [`PropAmm.lean`](https://github.com/dcccrypto/percolator-lean/blob/0a696c46/Percolator/PropAmm.lean) |
| Oracle | Writes a market's price from other price sources | [`Percolator/Oracle`](https://github.com/dcccrypto/percolator-lean/tree/0a696c46/Percolator/Oracle) |
| Insurance | Pools that cover a market's losses; people put money in and hold shares | [`Percolator/Insurance`](https://github.com/dcccrypto/percolator-lean/tree/0a696c46/Percolator/Insurance) |
| Rewards | Rounds in which people bid for the fees a market has earned | [`Percolator/Reward`](https://github.com/dcccrypto/percolator-lean/tree/0a696c46/Percolator/Reward) |
| Launcher | Makes a market in one step and splits its trade fees | [`Launcher.lean`](companions/Companions/Launcher.lean) |
| Leverage and orders | The market's own pool (its vault) takes the other side of trades, with limits that follow its money | [`RiskController.lean`](companions/Companions/RiskController.lean), [`PoolOrders.lean`](companions/Companions/PoolOrders.lean) |
| Token price feed | Price robots post a token's price; it counts when enough of them agree | [`PushFeed.lean`](companions/Companions/PushFeed.lean) |
| Token price relay | Passes that price into its market, and can stop it | [`FeedRelay.lean`](companions/Companions/FeedRelay.lean) |
| Opening stake | Holds the creator's opening stake | [`OpeningStake.lean`](companions/Companions/OpeningStake.lean) |
| Creator's first-loss stake | Deployed from an older commit than this branch; the website does not use it | [`BufferTranche.lean`](https://github.com/dcccrypto/percolator-lean/blob/196f6e99/companions/Companions/BufferTranche.lean) |

The **add-ons** (the rows from Launcher down) are on this branch, in [`companions/`](companions). So are the price servers that fill orders ([`companions/orders-server`](companions/orders-server)); they are TypeScript, not Lean. The price servers on devnet run a pinned commit (see below), so this branch can be ahead of them.

The **engine** devnet runs, at commit `0a696c46`, is Toly's with about 65 lines of program code changed ([comparison](https://github.com/dcccrypto/percolator-lean/compare/78333d06...0a696c46), which also shows proofs, tests and docs). The add-ons are built against the commit named as `CORE_REV` in [`.github/workflows/companions.yml`](.github/workflows/companions.yml).

> The `Percolator/` folder on this branch, and `ARCHITECTURE.md`, `PROOFS.md` and `INVARIANTS.md` beside it, describe an **earlier engine**. Devnet does not run it, and the add-ons do not build against it.

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (the Lean toolchain manager), and git. The two blocks below ran through on a GitHub runner with 16 GB of memory and 20 GB of swap, in under half an hour.

Build the engine's Core and check its program proofs:

```bash
git clone -b rw/launch https://github.com/dcccrypto/percolator-lean && cd percolator-lean
git clone https://github.com/dcccrypto/percolator-lean src/percolator-lean-a653dcf
git -C src/percolator-lean-a653dcf checkout "$(sed -n 's/^  CORE_REV: //p' .github/workflows/companions.yml)"
cd src/percolator-lean-a653dcf
lake build Percolator.Core.Proofs.Program
```

Rebuild one deployed add-on and compare it with ours (the script uses `sha256sum`; on macOS it comes with `coreutils`):

```bash
lake build Percolator.Core.Program lean-svm:lean-svm
cd ../../companions
PIN_DIR="$PWD/../src/percolator-lean-a653dcf" ./ci/certify-addon.sh Launcher
cat certified/launcher.so.sha256
grep ' launcher.so$' ci/rw-elfs.sha256
```

The last two lines should show the same hash. (The folder name `percolator-lean-a653dcf` is historical; the commit inside it is `CORE_REV`.)

What CI runs on every change, including the tests against the real program files, is in [`companions.yml`](.github/workflows/companions.yml).

## What the proofs do and do not say

A Lean theorem holds for every input it quantifies over, under the assumptions it states, and about nothing else. The proofs are not an audit. The website, the keeper, the price servers and the indexer are not proved.

## The other repositories

| Repository | What it is | Branch devnet runs |
|---|---|---|
| **percolator-lean** (here) | Programs and proofs | `rw/launch` |
| [percolator-launch](https://github.com/dcccrypto/percolator-launch/tree/longtail/ux-1226) | The website | `longtail/ux-1226` |
| [percolator-sdk](https://github.com/dcccrypto/percolator-sdk/tree/rw/core-rewrite/lean) | TypeScript client (`lean/`) | `rw/core-rewrite` |
| [percolator-oracle-keeper](https://github.com/dcccrypto/percolator-oracle-keeper/tree/rw/longtail-keeper) | Keeper, and [price robots](https://github.com/dcccrypto/percolator-oracle-keeper/tree/rw/feed-room-devnet) | `rw/longtail-keeper`, `rw/feed-room-devnet` |
| [percolator-indexer](https://github.com/dcccrypto/percolator-indexer/tree/idx/pool-closes) | Trade history and public data | `idx/pool-closes` |
| [percolator-infra](https://github.com/dcccrypto/percolator-infra) | Hosting | `main` |

Devnet's servers run pinned commits of these branches (named in percolator-infra's [`images.yml`](https://github.com/dcccrypto/percolator-infra/blob/main/.github/workflows/images.yml)), so a branch can be ahead of what runs.

## Found a bug?

Thank you, please tell us. [Open an issue](https://github.com/dcccrypto/percolator-lean/issues) with what you did, what you expected and what you saw; a transaction signature helps a lot.

If it could lose someone money, or let someone do what they should not, please **report it privately** instead: [report a vulnerability](https://github.com/dcccrypto/percolator-launch/security/advisories/new). That one form covers the website, the programs and the servers.

## Licence

[Apache-2.0](LICENSE).
