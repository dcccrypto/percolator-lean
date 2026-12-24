# No margin-gated exit at an old price; reward rate floor (our fixes for upstream #389, #404, #408)

**#389, #404.** Alice has $5,000 and is long 100 at $100 against Bob. The price feed stops. The real price is $70, so Alice owes $3,000.
Core still counts her position at $100, whatever its age, so she can take out her free cash: withdraw $3,980, or pay it to her own second
portfolio by closing a small position in another market at $4,080. When $70 arrives, only $1,020 is
left for Bob's $3,000, and he gets it after the market has wound down.

**Fix** (`Core/Kernels.lean:289`, `requireYoungPrice`). Every initial-margin check now needs, for each of the trader's positions in an ACTIVE
market, a price no older than that market's `maxStaleness` (error 106). This covers Withdraw (Op 7), Trade and TradeWithMatcher (Op 11, 23:
opening, hand-off, and the payer of a partial close at another price) and the taker in Liquidate mode 1 (Op 12).

Still possible at an old price: closing at the market's own price, closing the last position at any price, withdrawing without positions,
liquidating a bankrupt position in another market, and everything once the old market winds down.

**What it does not stop.** Anyone may start the wind-down at the same age, also Alice, in the same transaction as her withdrawal. She then leaves at the last
price and Bob gets $0 (#387, the old programs have this too). The check protects Bob only if the price is
back before she acts.

**#408.** RewardModule keeps a lowest reserve rate of 1,000 target atoms per 10^6 quote atoms. For a token with a high price per atom (gold at
$4,400 with 6 decimals, BTC at $120,000 with 8) the fair rate is below that, nobody bids, and the fees stay in the module: $0 of $25,000 spent
in 25 epochs. **Fix:** the lowest rate is 1 (`RewardModule.lean:51`).

| | old | bytes | new | bytes |
|---|---|---|---|---|
| percolator.so | bad1b7b1a9904ba5e59d1a1d59c1cfe268e8d61d5afd3aa5209648d66179dffc | 114136 | 4458ccbe3888d4b69f3735aa85ff8b90bd0f18ec7c37a161d80bf17cde29d52b | 114360 |
| reward_module.so | 90d26feb8c8fe1aa06a8996db790700d1595ae8a6e2c246ae9ca5804d4bfc097 | 38280 | 3ca1aa91110c7b2dd7bbaa2d0a4308213eeb59b08ce7e378085be9f376612ce8 | 38280 |

No account layout or instruction changes. The two programs can be upgraded in any order.

**What users and keepers will notice.** A trader with a position in a market whose price is too old gets 106 on withdraw or on a new trade in any
market until a price arrives or that market winds down. A takeover account that holds such a position gets 106 on Liquidate mode 1, so the
keeper should prefer another account.
A close away from the market's own price in market B is refused while the same trader's price in market A is too old. Closing at the market price, a deposit, or
winding down A still work.
LongTailVault (`ExecRedeem`, v5) and PercolatorVault (`WithdrawVault`) withdraw through Core, so with an open LP position a redemption now waits for a new price
(anyone can crank it) or the wind-down. LongTailVault has a copy of the changed Core function in its own file. `companions/build-ltv.sh` builds it from the
older `Core/Kernels.lean`, so its certified file does not change; Core makes the check when the vault withdraws.

**Tests** (`svm-runner/src/release_fixes_tests.rs`, `verify.sh`). Six tests fail on the old files and pass on the new ones. The other tests are
controls (what must stay possible) and known limits.

    deploy/backports/ours-389-408/verify.sh /path/to/clone

rebuilds both sets from source, checks the four hashes, checks that the two patches are the whole source change, and runs the tests on both sets.

**Proofs** (`proofs.patch`). New: `requireYoungPrice_ok_iff`. `verifyLegFreshAgainstMkt_spec` and the Withdraw result (`LiveLeg` in
`TypedVaultSpecs.lean`) now state the price age. `op7_withdraw_open_leg_stale_oracle` now covers a market that is winding down, and the two-market
exit needs a young sibling price or a sibling that is winding down: with the fix, the old statements are false.

**Known limits** (the numbers are pinned by the `known_limit` tests in the Core source of `../ours-392-core`)
- A price that is young but behind the real one is not covered. After an outage that lasts longer than `maxStaleness`: the price comes back in steps of
  at most `maxMoveBps` per update, and a trader can leave with the first of them ($3,921.70 out at $99.13 while the real price is $70, Bob gets $1,078.30).
- A trader can close at the market's own price at any age against a portfolio of their own, opened before, and then withdraw.
- On oracle_adapter markets the age counts from the last crank, so `maxFeedAge` comes on top of `maxStaleness`.
- A trader can still move free cash by losing it in a market where they control the price, if that position was open before (#366, #398).
- A reward target whose fair rate is below 1 target atom per 10^6 quote atoms still cannot be sold (an atom worth more than $1).
- The reward auction needs a second bidder: a single one can buy the fees far under the market price after quiet epochs. After a long quiet
  time the lower floor makes this much cheaper than before ($44 instead of $1,301 for about $20,000 of fees after 20 quiet epochs).
- #384 and #387 are not fixed by a program change: see `KNOWN-LIMITS.md` for the evidence, the keeper rules and the text for the bounty rules.
