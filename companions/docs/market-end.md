# The end of a market on a Core that takes no payment into the buffer then

Design of Launcher `Leave` (op 10) and of what `Distribute` does after the end in a config that keeps. Tests: `e2e/litesvm/marketend.ts` (rows END).

## Why

Toly's Core takes no payment into the buffer of a resolved market (101). `Distribute` pays all four parts or none, so it must not try.

## Which markets

Only those of a config whose `InitLauncher` asked for it: the longest form of the instruction, 256 bytes, with 1 as its last word
(`CfgOff.keepsAtEnd`; client `initLauncher({ keepsAtEnd: true })`). Every other config, the older ones included, works as before, also after
the end (END.10). Ask for it only for a Core that takes no such payment: on a Core that does, `Distribute` pays the buffer and needs nothing
new. It cannot be changed later.

Of such a config only a market that cannot be closed has something kept for it: one that names the Clock sysvar as `rentTo` (below, "The
market stays"). A market that names somebody else, as one launched by a Launcher from before would, is paid as under a config that did not ask: on a
Core that takes no payment into the buffer then, that is a refusal (101) (END.21).

**Before the first such config is used:** the site that sends `Leave` and `Distribute` with `[2, 1]` must be live, and so must whatever pays
out markets by itself. Once the market has ended, a plain `[2]` is refused whenever something would be kept (1139).

## What changes

- **`Distribute` in a resolved market.** The stakers' part is not paid into the buffer. It moves to a token account of the market's fee
  address, and the record counts it (`RecOff.kept`) and names that account (`RecOff.keptAt`). The first payout that keeps something names the
  account (the `bufTok` it was given); later ones take no other (908). The other parts are paid as before. When the buffer's pool has fewer
  than `MIN_POOL_SHARES`, its part goes where it went before. It keeps only on data `[2, 1]`: a `[2]` signed while the market ran asked for
  the buffer to be paid, and is refused (1139), together with what was signed in the same transaction. With nothing to keep (the pool has
  fewer than `MIN_POOL_SHARES`, or the market can be closed) a `[2]` does what it did before.
- **`Leave`.** A staker gives up shares of the buffer pool and gets, in the same call, their part of `kept`:
  `floor(kept * burned / totalShares)`, `totalShares` read before the call and `burned` read off the pool after it.
  Data `[10, shares u64, least u64]`. With `shares > 0` the Launcher calls the pool's `Withdraw(shares, least)`; with `shares = 0` it calls
  `Forfeit`, the way out when the shares are worth nothing in the buffer (the pool refuses it otherwise, 516).
  Accounts: `cfg, record (W), core, dex, market (W), feeAddress, mint, vault (W), token, poolProgram, pool (W), receipt (W), owner (S),
  dest (W), keptAt (W)`. `dest` is a token account of the owner. Both parts arrive there.
- **The market stays.** What is kept is paid by a receipt's shares, which only the pool program burns, and it reads the market at the
  record's key. So `LaunchMarket` of such a config names the Clock sysvar as the market's `rentTo` (a config that does not keep names the
  creator, as before). Core op 26 pays a closed market's rent to `rentTo`, and no instruction can write a sysvar: the market is never
  closed, and its key makes no second market. Its rent, about 0.004 SOL, stays (END.17).

## The questions

- **Who signs.** The staker, the owner of the receipt. The Launcher passes that signature to the pool, which checks it against the receipt,
  and signs the transfer out of `keptAt` with the market's fee address. Nobody else can take somebody's part.
- **Who can be first.** It does not matter for the money. Everybody gets their shares' part of what is counted, and the part per share of
  those who stay never falls. Fees that become free later (the last winner claims, and what is left of the insurance turns into fees) go to
  those who still have shares then, as today. Whoever sends the first payout picks the account: any token account of the fee address for this
  mint. Only the Launcher signs for it, and once it holds money it cannot be closed, because it never gets empty again.
- **Fees that nobody has split yet.** `Leave` refuses while `rewardAccrued` is not 0 (`payFirst`), so nobody leaves part of their money
  behind by accident. Put `Distribute` in front in the same transaction; anybody may send it.
- **A gift into the buffer.** Anybody may put money into the buffer. A staker whose shares are then worth something asks, waits and leaves
  with `Leave(shares)`; otherwise `Leave(0)` (END.15).
- **Rounding.** Down, for the one who leaves. The rest stays counted. Leaving in small steps never gives more than leaving at once.
- **The last staker.** The first deposit locked 1,000 shares that nobody holds. Their part of `kept` stays in the account for good, as their
  part of the buffer does.
- **A stake made after the end.** Not possible: the pool takes deposits only in an active market.
- **Called a thousand times.** Every successful `Leave` gives up shares, so nothing is paid twice. `Distribute` with nothing new to split
  says 909.

## What it does not do

- A staker who leaves by the pool program alone (`Withdraw`, or `Forfeit` when the shares are worth nothing in the buffer) gets the buffer
  part and not their part of `kept`. That part then raises what the others get; if nobody is left, it stays in the account. The site uses
  `Leave` once the market has ended, also while nothing is kept yet (END.22).
- A withdrawal by the pool alone that is signed before the end and lands after it is such a case: fees that were still on their way at the
  signature stay with the others (a press during the wind-down or while the market runs pays the amount shown, and no part of what is kept).
  The site says so before the press. A stake that is used up in the buffer and is given up before the end gets nothing of what is kept later;
  the site says that before the press too.
- A stake that is used up in the buffer leaves only whole: `Leave(0)` gives up all its shares, so what is kept later (the last winner claims, fees
  that waited) goes to those who still have shares. Whoever waits gets more; whoever takes early is done.
- A receipt that a program owns is not served. `OpeningStake` (on devnet) calls the pool itself: a creator's locked opening stake in a config
  that keeps takes no part of `kept`, and that part stays for the others. The site says so, with the amount, before the withdrawal. It would
  take a change of `OpeningStake` to call `Leave`.
- The limit that a request fixed still counts in Toly's pool program after the end: ask again (the site's button).
- The creator does not get the rent of such a market back, and neither does anybody else.
