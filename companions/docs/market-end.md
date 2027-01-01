# The end of a market on a Core that takes no payment into the buffer then

Design of Launcher `Leave` (op 10) and of what `Distribute` does after the end in a config that keeps. Tests: `e2e/litesvm/marketend.ts` (rows END).

## Why

Toly's Core takes no payment into the buffer of a resolved market (101). `Distribute` pays all four parts or none, so it must not try.

## Which markets

Only those of a config whose `InitLauncher` asked for it: the longest form of the instruction, 256 bytes, with 1 as its last word
(`CfgOff.keepsAtEnd`; client `initLauncher({ keepsAtEnd: true })`). Every other config, the older ones included, works as before, also after
the end (END.10). Ask for it only for a Core that takes no such payment: on a Core that does, `Distribute` pays the buffer and needs nothing
new. It cannot be changed later.

**Before the first such config is used:** the site that sends `Leave` and `Distribute` with `[2, 1]` must be live, and so must whatever pays
out markets by itself. A plain `[2]` is refused once the market has ended (1139).

## What changes

- **`Distribute` in a resolved market.** The stakers' part is not paid into the buffer. It moves to a token account of the market's fee
  address, and the record counts it (`RecOff.kept`) and names that account (`RecOff.keptAt`). The first payout that keeps something names the
  account (the `bufTok` it was given); later ones take no other (908). The other parts are paid as before. When the buffer's pool has fewer
  than `MIN_POOL_SHARES`, its part goes where it went before. It keeps only on data `[2, 1]`: a `[2]` signed while the market ran asked for
  the buffer to be paid, and is refused (1139), together with what was signed in the same transaction.
- **`Leave`.** A staker gives up shares of the buffer pool and gets, in the same call, their part of `kept`:
  `floor(kept * burned / totalShares)`, `totalShares` read before the call and `burned` read off the pool after it.
  Data `[10, shares u64, least u64]`. With `shares > 0` the Launcher calls the pool's `Withdraw(shares, least)`; with `shares = 0` it calls
  `Forfeit`, the way out when the shares are worth nothing in the buffer (the pool refuses it otherwise, 516).
  Accounts: `cfg, record (W), core, dex, market (W), feeAddress, mint, vault (W), token, poolProgram, pool (W), receipt (W), owner (S),
  dest (W), keptAt (W)`. `dest` is a token account of the owner. Both parts arrive there.
- **A market that is gone.** Anybody may close a resolved market that holds no money and no fees, and its key can be used again. `Leave`
  then takes the pool by itself: the buffer pool of the record's market and number, at the one address that `LaunchMarket` named, with
  `shares = 0` (there is no buffer left). The pool program's `Forfeit` counts nothing for a market that is gone.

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
  `Leave` in a resolved market.
- A receipt that a program owns is not served. `OpeningStake` (on devnet) calls the pool itself: a creator's locked opening stake in a config
  that keeps takes no part of `kept`, and that part stays for the others. The site says so, with the amount, before the withdrawal. It would
  take a change of `OpeningStake` to call `Leave`.
- The limit that a request fixed still counts in Toly's pool program after the end: ask again (the site's button).
- Only the holder of the market's key can make an account there again. If, after a close, they make a market of the same number at that key
  in another dex and put money in its buffer, the pool program reads that money as the pool's and keeps the shares of those who have not left:
  their part stays kept. Nobody gets it.
