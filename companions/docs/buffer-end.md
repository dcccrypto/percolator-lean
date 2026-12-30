# The loss buffer at the end of a market: three repairs

For the first program update after the launch. Not deployed. Core and InsuranceModule: branch `rw/core-bufferfix`; Launcher, tests and this page: branch `rw/launch-bufferfix`.
Tests: `e2e/litesvm/bufferend.ts` (rows BE). The rows marked "red before" fail on the launch files (Core baf7946f, InsuranceModule 9c4d01fa, Launcher 3d3419e8).

## What was wrong, and what changes

| | Before | After | Where |
|---|---|---|---|
| 1 | Anybody resolves a market. When that happened before the fees were paid out, the stakers' 16 % went to the creator's pool. The creator could wind down, resolve, pay out and withdraw in one transaction: $80 of $500 in the test. | The buffer gets its part whatever the status is, if its pool has 20,000 shares. | Launcher Op 2: no question about the status. Core Op 24: the buffer of a resolved market takes money if it has a key. |
| 2 | Losses leave one unit in a buffer. A few dollars then make so many shares that every later deposit overflows, for good. | A pool whose share is worth less than a thousandth of a unit takes no deposit (508). Fees, a gift, or giving up worthless shares open it again. | InsuranceModule Op 1. Upstream's own repair, e976d100 (#431). |
| 3 | After a total loss a staker gives up a worthless stake while fees wait in the market. The fees come a moment later, and somebody with $0.02 gets 95 % of them. | Shares are not given up (516) while their part of the buffer and of all waiting fees together is one unit or more. Pay out first, then the stake is worth something. | InsuranceModule Op 6. Ours, not upstream's. |

**Not done, on purpose: "resolve only when no fees wait".** It is one line, but then whoever holds the reward key of a market, or anything that makes the payout fail, holds up the resolve, and with it every trader's gain (Op 17).
And the Launcher's line alone would have been worse than nothing: Core refused money for the buffer of a resolved market, so every payout there would fail and all four parts stay locked.

**What stays.** Whoever has asked to leave gets no more than the stake was worth then; fees that come later go to those who stay (pay out first, then ask). In a market whose fees nobody pays out, worthless receipts
stay open (rent about 0.002 SOL); with our Launcher anybody can pay out. A gift into the buffer of a resolved market keeps the market account open until it is taken out; a gift before the resolve always did.
Upstream #486 (the thousandth is rounded down, so 1,999 shares for one unit still pass, and the next deposit may be refused until money comes in) is open there and is as open here.

## What it means for the app, the SDK and the keeper

- **Accounts, instructions and account lists: unchanged.** No new error numbers. 508 and 516 now also mean what the table says (`core2/errors.ts`).
- **SDK** (`lean/src/pool.ts`): `quoteDeposit` refuses when `totalShares / 1000 > cash`. `poolCloseIxs` counts `rewardAccrued` of the market with the buffer and says "pay out the fees first". New texts for 508 and 516.
- **App**: `launcher/earnings.ts` `takes()` drops its question about the status, or the creator is shown 16 % too much in a resolved market with stakers. `planBufferClose` puts `planPayoutFirst` in front, and when that gives
  the stake a value, offers to withdraw it in place of closing. `planBufferAsk` puts `planPayoutFirst` in front as well (it is worth doing today: it also helps on the old programs).
- **Keeper**: nothing has to change. `rewrite/payouts.ts` pays out every 5 minutes in each market with $1 or more of fees, and sooner in a resolved one. `rewrite/liquidator.ts` resolves without
  paying out first; on the new programs that costs the stakers nothing. Fees under $1 wait until somebody else pays them out, and they too can hold up a "close" (516): that is why the app pays out first.
- **Old clients on the new programs** work: at worst a press on "close" is refused with 516, and the creator's number is too high in the case above. **New clients on the old programs** work too.
- Lists of file hashes (stack manifest, monitor, `verify-onchain`) take the new hashes of the three files on the day of the update.

## Markets that are running when the update comes

No account changes its size or layout, so nothing has to be migrated and no market has to stop.

1. Before: pay out every market with fees and stakers (`Distribute`), so that nothing old is decided by the old rule.
2. Replace the files in this order: **Core, InsuranceModule, Launcher.** With the new Launcher on the old Core, a payout in a resolved market with stakers is refused; the fees wait there and nothing is lost. All other mixtures behave as before the update. The way back is the other direction.
3. After: compare the bytes on chain with `ci/rw-core-elfs.sha256` and `ci/rw-elfs.sha256`, pay out once in a running market, once in a resolved one.

- **Pools that are already below a thousandth of a unit a share** take no deposit until money has come in. Their stakers can leave as before. `totalShares / 1000 > buffer` finds them.
- **A pool that somebody already brought near the end of its count** (2^64 shares) stays unusable for deposits until the buffer has a thousandth of its shares, or those shares have left. The update does not shrink the count.
  Such a market needs a new one. Look for one before the update; this page did not look on chain.
- **Fees that went the wrong way before the update** do not come back.
- Open requests, waiting times and receipts go on unchanged.
