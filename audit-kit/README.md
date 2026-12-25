# Audit kit

Everything needed to attack the long-tail devnet launch on your own machine. Test money only.

**Version in this branch:** controller c33 (`risk_controller.so` 2b40f484), Core baf7946f, code of percolator-lean#85 at 5ad4e37ce.
**c34 replaces it on 26 December** (it fixes the first two rows of KNOWN.md). Pull again before you file.

## Start (Node 22 or newer, git, macOS or Linux)
```
git clone --depth 1 -b audit/kit https://github.com/dcccrypto/percolator-lean
cd percolator-lean
audit-kit/run.sh closed-dex          # 39 checks, seconds
audit-kit/run.sh orders wave         # 316 checks, under a minute
audit-kit/run.sh orders-attack       # our random attacker, about 4 minutes
```
The first run installs the packages and fetches the Core's source. Suites are files in `companions/e2e/rw/`; copy one, write your attack, run it by its name. `world.ts`, `launch-stack.ts` and `risk-kit.ts` build a dex, a pool and seats for you.
Known: `orders-fuzz` stops with one difference between the program and our model at seed 1; we are looking at it.

## Where things are
| Part | Code |
|---|---|
| Controller: seats, orders, forced closes, loss limit | `companions/Companions/PoolOrders.lean`, `RiskController.lean` |
| Price feed, relay, launcher | `companions/Companions/PushFeed.lean`, `FeedRelay.lean`, `Launcher.lean` |
| Price servers | `companions/orders-server/` (newest with the safeguard: percolator-lean#98) |
| Core (Toly's, plus five lines for a closed dex) | branch `rw/closed-dex`, percolator-lean#93 |
| Keeper and price robots | percolator-oracle-keeper#595, `src/lean/rewrite`, `src/lean/pushfeed` |
| SDK | percolator-sdk#964, `lean/` |
| App, faucet, registrar | percolator-launch#4140, `app/` |
| Indexer | percolator-indexer#595 |
| AWS | percolator-infra, `aws/`, `images/devnet-one/` |

What we promise: `companions/docs/closed-dex.md` and `companions/docs/pool-orders.md`. A true sentence there is a limit we know. A false one is a finding.
What we know already: [KNOWN.md](KNOWN.md). Please write down your own ideas **before** you read it.
