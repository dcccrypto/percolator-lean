# Audit kit

Everything needed to attack the long-tail devnet launch on your own machine. Test money only.

**Version in this branch:** controller c34e (`risk_controller.so` feda1b01), Core baf7946f, code of percolator-lean#85 at 30b0b6f3. This controller is final for the launch unless somebody finds something serious. The price servers, keeper, app and SDK still get fixes until 26 December, 20:00 London: read their pull requests for the newest code.

## Start (Node 22 or newer, git, macOS or Linux)
```
git clone --depth 1 -b audit/kit https://github.com/dcccrypto/percolator-lean
cd percolator-lean
audit-kit/run.sh closed-dex          # 39 checks, seconds
audit-kit/run.sh orders wave         # 320 checks, under a minute
audit-kit/run.sh orders-attack       # our random attacker, about 4 minutes
audit-kit/run.sh orders-fuzz         # random life against a second model, about 2 minutes
```
The first run installs the packages and fetches the Core's source. Suites are files in `companions/e2e/rw/`; copy one, write your attack, run it by its name. `world.ts`, `launch-stack.ts` and `risk-kit.ts` build a dex, a pool and seats for you.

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
