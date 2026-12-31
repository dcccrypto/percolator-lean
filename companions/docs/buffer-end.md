# The loss buffer at the end of a market: six repairs

**All ways out on one page: `buffer-exits.md`.**

For the first program update after the launch. Not deployed. Core and InsuranceModule: branch `rw/core-bufferfix`; Launcher, tests and this page: branch `rw/launch-bufferfix`.
Tests: `e2e/litesvm/bufferend.ts` (rows BE). The rows marked "red before" fail on the launch files (Core baf7946f, InsuranceModule 9c4d01fa, Launcher 3d3419e8).

## What was wrong, and what changes

| | Before | After | Where |
|---|---|---|---|
| 1 | Anybody resolves a market. When that happened before the fees were paid out, the stakers' 16 % went to the creator's pool. The creator could wind down, resolve, pay out and withdraw in one transaction: $80 of $500 in the test. | The buffer gets its part whatever the status is, if its pool has enough shares (row 6). | Launcher Op 2: no question about the status. Core Op 24: the buffer of a resolved market takes money if it has a key. |
| 2 | Losses leave one unit in a buffer. A few dollars then make so many shares that large later deposits overflow (after $3 into a pool that had $1,000, those over about $18,000; after a second such loss, those over about $0.006); only a withdrawal or shares given up make the count smaller. | A pool with more than 1,000 shares for each unit takes no deposit (508), and no deposit shuts it for the next one. It opens again as soon as the buffer holds a unit for each 1,000 shares: by a gift; by fees, while the pool has 2,000 shares; or when enough worthless shares are given up while the buffer still holds something. An empty buffer opens only by money. | InsuranceModule Op 1. Upstream's repair e976d100 (#431) and ours of its rounding (#486, still open there). |
| 3 | After a total loss a staker gives up a worthless stake while fees wait in the market. The fees come a moment later, and somebody with $0.02 gets 95 % of them. | Shares are not given up (516) while their part of the buffer and of all waiting fees together is one unit or more. They can be asked for instead. | InsuranceModule Op 6. Ours, not upstream's. |
| 4 | A staker asks to leave while fees wait. When they are paid out later, their part stays behind; if nobody else has a stake, for ever ($80 of $500 in the test). | The limit of a request counts the fees that wait. A payout before the withdrawal, or in the same transaction in front of it, still reaches them. | InsuranceModule Op 4. Ours, not upstream's. |
| 5 | A staker asks to leave, and the market ends. Fees that came in after the request, or only with the last claim, are not paid with it. If nobody else has a stake they stay for ever: $80 of $500 in the test. | The limit of a request does not count in a resolved market. Everybody gets their shares' part, in any order. While the market runs it counts as before. | InsuranceModule Op 8 and Op 2. Ours, not upstream's. |
| 6 | The creator is first in, gives the buffer money and leaves with 95 % of it. The shares of those who stay are then so few that the pool is under the line of 20,000, and their 16 % go to the creator's side for good: $1,000 lent and $50 spent shut out stakes of up to $949. | The line is 2,000 shares: twice the locked ones. To shut out one stake costs at least as much as it is worth, and a few cost nearly that (each one's rounding takes less than a share off). Only for many stakes that each round down to one share it can be nearly nothing (with two shares each it is still half): what their rounding costs them goes to whoever is in, and that is he. 999 stakes of one share each, worth $100 to $200, are shut out for $99.90 if his own first stake was just over $0.001, for $9.19 if it was $0.011, for $1.09 if it was $0.101; he has to lend $100, $1,100 and $10,100 for it (rows MANY of `buffer-model.ts`). One more share ends it. | Launcher `MIN_POOL_SHARES`. |

**Not done, on purpose: "resolve only when no fees wait".** It is one line, but then whoever holds the reward key of a market, or anything that makes the payout fail, holds up the resolve, and with it every trader's gain (Op 17).
And the Launcher's line alone would have been worse than nothing: Core refused money for the buffer of a resolved market, so every payout there would fail and all four parts stay locked.

**What stays.**

- **Fees that nobody pays out before the staker has left** go to those who still have a stake or, when nobody has, to the creator's side. Anybody may call `Distribute`, also the staker, in front of the
  request or of the withdrawal (rows BE4); our app has to do it, because a keeper may sleep. A withdrawal is not refused while fees wait: a payout that fails would then lock the stake.
- The limit of a request counts **all** waiting fees, not only the buffer's 16 %: the InsuranceModule does not know the split. So somebody who asked while $500 waited can also get later fees, up to $420 more than the 16 %. That is never more than their shares' part, but those who stay get that much less than with an exact limit. Paying out in front of the request makes it exact.
- **A gift into the buffer of a market without stakes** stays for ever and keeps the market account open (Core 119). A gift of $0.000001 did that before the resolve; it now does it after the resolve too. It costs the creator the rent of that account, as much as was paid in when it was made: 0.0038 SOL with our own tool (`core2/create.ts`). After a stake the locked shares do the same without any gift.
- **A gift of $0.000002 to a buffer that is used up** makes the shares worth one unit again: giving them up is refused (516), and the way out is to ask, wait the pool's waiting time and withdraw. Once after the resolve, for nothing can take the unit away again; before it, once after each loss.
- **A market of another launcher** whose reward key never collects: shares worth nothing cannot be given up while fees wait there. That holds the receipt's rent, about 0.002 SOL. With our Launcher anybody can pay out.
- **Insurance that somebody gave a launched market** turns into fees when the market ends. It is not counted when shares are given up before that. Our Launcher's markets have no insurance unless somebody gives it.
- **What of the Launcher is proved, and what is tested.** For every input: `Distribute` answers "pay the buffer" exactly for our pool of this market with 2,000 shares or more (`bufHeld_ok`), and a `Distribute` that succeeds has then had Core take exactly the buffer's part of what was owed when it began, with no condition on the status (`distribute_pays_the_buffer`: every step of the run, from its first state to its last), and the four parts are the whole (`split_conserves`). That Core credits it in a resolved market is Core's own theorem (`PayIn`). The table's "red before" and what stakers get in the end are tests.
- In a market whose fees nobody pays out, worthless receipts stay open (rent about 0.002 SOL each); with our Launcher anybody can pay out.

## What it means for the app, the SDK and the keeper

- **Accounts, instructions and account lists: unchanged.** No new error numbers. 508 and 516 now also mean what the table says (`core2/errors.ts`).
- **SDK** (`lean/src/pool.ts`, lines as of 28 Dec)
  - `PoolView` gets the market's `rewardAccrued` and whether it is resolved.
  - `view().closed` (:66) also when `totalShares > 1000 * cash`; `quoteDeposit` (:135) refuses then. The program answers 508.
  - `poolRequestIxs` (:189) throws when the buffer is empty, also when fees wait for it. It must count them as the program does.
  - `quotePayout` (:149): no limit in a resolved market. And a way to say "after a payout in front": `poolWithdrawIxs` (:205) quotes on the cash before the payout and throws when that is 0.
  - `poolCloseIxs` (:215) counts waiting fees and says "ask for them". `companions/launcher.ts:151`: `MIN_POOL_SHARES` is 2,000. New texts for 508 and 516.
- **App**
  - `addons/buffer.ts`: `planBufferAsk` (:64), `planBufferTake` (:76) and `planBufferClose` (:67) put `planPayoutFirst` in front, as `planBufferAdd` does. **Worth doing today:** in front of the request it also helps on the old programs, as long as the market is not resolved.
    The whole of a first payout, withdrawal and closing is 1,093 bytes and fits; so do not leave the payout out silently, as `planBufferAdd` does when it is too long.
  - **Somebody else pays out first: 909.** Then the whole transaction is refused. All three need what `sendBufferAdd` has: once more without the payout. Nobody loses anything by it.
  - `addons/launcher/earnings.ts:118` makes a token account only if it was missing when it looked. Always send `createAssociatedTokenAccountIdempotent`: a creator who closes an empty one in between makes the payout fail (908).
    And a creator can give their usual account to another key; then it is there and is refused for good (908). Look at its owner, and take a new token account of the creator's in that case. **This is worth money to the creator**: the fees wait, the stakers leave without them, and the next payout gives their 16 % to the creator's side.
    Our helper (`saver/helper.ts:66`) only says that the fees wait; it needs the same.
  - `addons/launcher/earnings.ts:27`: `takes()` drops its question about the status, or the creator is shown 16 % too much in a resolved market with stakers. `launcher/split.ts:23`: `MIN_POOL_SHARES` is 2,000 from the update on.
  - `addons/buffer.ts` `cameLater` and `stakeNow`: in a resolved market nothing is held back.
  - `program-errors.ts:62,70`: 508 says "has lost everything" and 516 "withdraw them instead". Both are wrong while the buffer is empty and fees wait.
  - `BufferPanel.tsx`: a stake that is worth nothing now only has the button "Get the SOL back" (:57), which is refused (516) while fees wait; and "Withdraw" is off when it pays 0 before the payout (:70). Both have to count the waiting fees.
- **Keeper: nothing for these six repairs in what runs** (the creator's lock gives it work: `creator-lock.md`). On devnet the helper (`src/lean/saver/helper.ts`, keeper#612) pays the fees out, with the pool's accounts, and drops no market, also not a resolved one.
  Other branches cannot take its place as they are: `rewrite/payouts.ts` there sends `Distribute` without the accounts of the creator's pool (a market with `liquidityBps` above 0 needs 14 or 15 accounts, not 13), and `rewrite/keeper.ts` drops a resolved
  market while fees are left. keeper#664 (an open draft) repairs both for `rw/launch-keeper`. `rewrite/liquidator.ts` resolves without paying out first; on the new programs that costs the stakers nothing.
- **Old clients on the new programs** work: at worst a press on "close" is refused with 516, a deposit into a nearly empty pool with 508, and the creator's number is too high in the case above. **New clients on the old programs** need the old rules until the programs are replaced: a request's limit also after the resolve (else a quote that is used as the minimum gets 515), the old 508 and 516, the line of 20,000 shares, and no part for the buffer of a resolved market (the old Launcher sends it to the creator's side; the new `feeParts` does not ask for the status). So the app goes out after the programs.
- Lists of file hashes (stack manifest, monitor, `verify-onchain`) take the new hashes of the three files on the day of the update.

## Markets that are running when the update comes

**The whole update, with the relay, the controller and the room that the program accounts need (`solana program extend`, for Core and InsuranceModule too): `update-1.md`.**

No account changes its size or layout, so nothing has to be migrated and no market has to stop.

1. Before: pay out (`Distribute`) every market with fees that is **running or winding down and whose pool has 20,000 shares or more**. **Not the resolved ones, and none with 2,000 to 19,999 shares**: the old Launcher sends their stakers' part to the creator. They wait for step 3.
2. Replace the files in this order: **Core, InsuranceModule, Launcher.** With the new Launcher on the old Core, a payout in a resolved market with stakers is refused; the fees wait there and nothing is lost. In the other mixtures each program already has its own repairs: with the new Core and InsuranceModule and the old Launcher rows 2 and 3 are closed, and row 4 as long as the market is not resolved. Rows 1 and 6 need the Launcher, and so do rows 4 and 5 for fees that are paid out after the resolve: the old one sends the stakers' part to the creator. With the new Launcher on the old Core a staker who leaves a resolved market before Core is replaced leaves without his part of the fees that wait. The way back is the other direction.
3. After: compare the bytes on chain with `ci/rw-core-elfs.sha256` and `ci/rw-elfs.sha256`, pay out once in a running market, then all resolved ones and the pools with 2,000 to 19,999 shares.

- **Pools that are already below a thousandth of a unit a share** take no deposit until money has come in. Their stakers can leave as before. `totalShares > 1000 * buffer` finds them.
- **A pool that somebody already brought near the end of its count** (2^64 shares) stays unusable for deposits until the buffer has a thousandth of its shares, or those shares have left. The update does not shrink the count.
  Such a market needs a new one. Look for one before the update; this page did not look on chain.
- **Fees that went the wrong way before the update** do not come back.
- Open requests, waiting times and receipts go on unchanged. A request from before the update keeps its old limit; whoever has fees waiting can cancel and ask again, and the wait starts anew. In a resolved market the limit does not matter any more.
