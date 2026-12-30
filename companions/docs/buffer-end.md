# The loss buffer at the end of a market: four repairs

For the first program update after the launch. Not deployed. Core and InsuranceModule: branch `rw/core-bufferfix`; Launcher, tests and this page: branch `rw/launch-bufferfix`.
Tests: `e2e/litesvm/bufferend.ts` (rows BE). The rows marked "red before" fail on the launch files (Core baf7946f, InsuranceModule 9c4d01fa, Launcher 3d3419e8).

## What was wrong, and what changes

| | Before | After | Where |
|---|---|---|---|
| 1 | Anybody resolves a market. When that happened before the fees were paid out, the stakers' 16 % went to the creator's pool. The creator could wind down, resolve, pay out and withdraw in one transaction: $80 of $500 in the test. | The buffer gets its part whatever the status is, if its pool has 20,000 shares. | Launcher Op 2: no question about the status. Core Op 24: the buffer of a resolved market takes money if it has a key. |
| 2 | Losses leave one unit in a buffer. A few dollars then make so many shares that every later deposit overflows, for good. | A pool with more than 1,000 shares for each unit takes no deposit (508). Fees, a gift, or giving up worthless shares open it again, and no deposit shuts it for the next one. | InsuranceModule Op 1. Upstream's repair e976d100 (#431) and ours of its rounding (#486, still open there). |
| 3 | After a total loss a staker gives up a worthless stake while fees wait in the market. The fees come a moment later, and somebody with $0.02 gets 95 % of them. | Shares are not given up (516) while their part of the buffer and of all waiting fees together is one unit or more. They can be asked for instead. | InsuranceModule Op 6. Ours, not upstream's. |
| 4 | A staker asks to leave while fees wait. When they are paid out later, their part stays behind; if nobody else has a stake, for ever ($80 of $500 in the test). | The limit of a request counts the fees that wait. A payout before the withdrawal, or in the same transaction in front of it, still reaches them. | InsuranceModule Op 4. Ours, not upstream's. |

**Not done, on purpose: "resolve only when no fees wait".** It is one line, but then whoever holds the reward key of a market, or anything that makes the payout fail, holds up the resolve, and with it every trader's gain (Op 17).
And the Launcher's line alone would have been worse than nothing: Core refused money for the buffer of a resolved market, so every payout there would fail and all four parts stay locked.

**What stays.**

- **Fees that nobody pays out before the staker has left** go to those who still have a stake or, when nobody has, to the creator's side. Anybody may call `Distribute`, also the staker, in front of the
  request or of the withdrawal (rows BE4); our app has to do it, because a keeper may sleep. A withdrawal is not refused while fees wait: a payout that fails would then lock the stake.
- The limit of a request counts **all** waiting fees, not only the buffer's 16 %: the InsuranceModule does not know the split. So somebody who has asked can also get a part of later gains, up to that much, and never more than their shares' part.
- **A gift into the buffer of a market without stakes** stays for ever and keeps the market account open (Core 119). A gift of $0.000001 did that before the resolve; it now does it after the resolve too. The cost is the creator's rent for that account.
- **Insurance that somebody gave a launched market** turns into fees when the market ends. It is not counted when shares are given up before that. Our Launcher's markets have no insurance unless somebody gives it.
- In a market whose fees nobody pays out, worthless receipts stay open (rent about 0.002 SOL each); with our Launcher anybody can pay out.

## What it means for the app, the SDK and the keeper

- **Accounts, instructions and account lists: unchanged.** No new error numbers. 508 and 516 now also mean what the table says (`core2/errors.ts`).
- **SDK** (`lean/src/pool.ts`): `quoteDeposit` refuses when `totalShares > 1000 * cash`. `PoolView` gets the market's `rewardAccrued`; `poolCloseIxs` counts it and says "ask for them". New texts for 508 and 516.
- **App**
  - `addons/buffer.ts`: `planBufferAsk`, `planBufferTake` and `planBufferClose` put `planPayoutFirst` in front, as `planBufferAdd` does. **Worth doing today:** in front of the request it also helps on the old programs, as long as the market is not resolved.
  - `addons/launcher/earnings.ts`: `takes()` drops its question about the status, or the creator is shown 16 % too much in a resolved market with stakers.
  - `program-errors.ts`: 508 says "has lost everything" and 516 "withdraw them instead". Both are wrong while the buffer is empty and fees wait.
  - `BufferPanel.tsx`: a stake that is worth nothing now only has the button "Get the SOL back", which is refused (516) while fees wait. It has to offer the withdrawal then.
- **Keeper: has to change, and not only for this update.**
  - `rewrite/payouts.ts:57` (rw/launch-keeper ee424137c) sends `Distribute` 13 accounts. A market with a part for the creator's pool (`liquidityBps` above 0, every closed-dex launch) needs 14, or 15 once there is a pool: the pool's config, and its
    portfolio. So **our keeper pays out no fees in these markets today**; they wait until somebody stakes or claims through the app. `client/launcher.ts` `distribute` takes them as `liquidity`.
  - `rewrite/keeper.ts:130` stops serving a resolved market when every gain is paid, also when fees are left. It has to look at `rewardAccrued` as well.
  - `rewrite/liquidator.ts` resolves without paying out first. On the new programs that costs the stakers nothing.
- **Old clients on the new programs** work: at worst a press on "close" is refused with 516, a deposit into a nearly empty pool with 508, and the creator's number is too high in the case above. **New clients on the old programs** work too.
- Lists of file hashes (stack manifest, monitor, `verify-onchain`) take the new hashes of the three files on the day of the update.

## Markets that are running when the update comes

No account changes its size or layout, so nothing has to be migrated and no market has to stop.

1. Before: pay out (`Distribute`) every market with fees and stakers that is **running or winding down**. **Not the resolved ones**: the old Launcher sends their stakers' part to the creator. They wait for step 3.
2. Replace the files in this order: **Core, InsuranceModule, Launcher.** With the new Launcher on the old Core, a payout in a resolved market with stakers is refused; the fees wait there and nothing is lost. All other mixtures behave as before the update. The way back is the other direction.
3. After: compare the bytes on chain with `ci/rw-core-elfs.sha256` and `ci/rw-elfs.sha256`, pay out once in a running market, then all resolved ones.

- **Pools that are already below a thousandth of a unit a share** take no deposit until money has come in. Their stakers can leave as before. `totalShares > 1000 * buffer` finds them.
- **A pool that somebody already brought near the end of its count** (2^64 shares) stays unusable for deposits until the buffer has a thousandth of its shares, or those shares have left. The update does not shrink the count.
  Such a market needs a new one. Look for one before the update; this page did not look on chain.
- **Fees that went the wrong way before the update** do not come back.
- Open requests, waiting times and receipts go on unchanged. A request from before the update keeps its old limit; whoever has fees waiting can cancel and ask again, and the wait starts anew.
