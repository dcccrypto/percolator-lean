# The end of a market: the stakers' part waits in the market

Design of Launcher `Leave` (op 10) and of what `Distribute` does after the end. Tests: `e2e/litesvm/marketend.ts` (rows END).

## Why

Toly's Core takes no payment into the buffer of a resolved market (101). `Distribute` pays all four parts or none, so it must not try.

## What changes

Only markets of a **config made from now on** (`InitLauncher` writes one byte, `CfgOff.keepsAtEnd`). A config made before has 0 there and
its markets work as before, also after their end. No market that runs changes: the new branch asks for status RESOLVED.

- **`Distribute` in a resolved market.** The stakers' part is not paid into the buffer. It stays in the market's own fee account
  (`rewardAccrued`) and the record counts it (`RecOff.kept`). The other parts are paid as before. What is counted is never split again:
  `Distribute` splits `rewardAccrued - kept`. When the buffer's pool has fewer than `MIN_POOL_SHARES`, its part goes where it went before.
- **`Leave`.** A staker gives up shares of the buffer pool and gets, in the same call, their part of `kept`:
  `floor(kept * burned / totalShares)`, `totalShares` read before the call and `burned` read off the pool after it.
  Data `[10, shares u64, least u64]`. With `shares > 0` the Launcher calls the pool's `Withdraw(shares, least)`; with `shares = 0` it calls
  `Forfeit`, the way out when the shares are worth nothing in the buffer (the pool refuses it otherwise, 516).
  Accounts: `cfg, record (W), core, dex, market (W), feeAddress, mint, vault (W), token, poolProgram, pool (W), receipt (W), owner (S), dest (W)`.
  `dest` is a token account of the owner. Both parts arrive there.

## The questions

- **Who signs.** The staker, the owner of the receipt. The Launcher passes that signature to the pool, which checks it against the receipt,
  and signs the fee claim with the market's fee address. Nobody else can take somebody's part.
- **Who can be first.** It does not matter. Everybody gets their shares' part of what is counted, and the part per share of those who stay
  never falls. Fees that become free later (the last winner claims, and what is left of the insurance turns into fees) go to those who
  still have shares then, as today.
- **Fees that nobody has split yet.** `Leave` refuses while `rewardAccrued` is more than `kept` (`payFirst`), so nobody leaves part of
  their money behind by accident. Put `Distribute` in front in the same transaction; anybody may send it.
- **Rounding.** Down, for the one who leaves. The rest stays counted. Leaving in small steps never gives more than leaving at once.
- **The last staker.** The first deposit locked 1,000 shares that nobody holds. Their part of `kept` stays in the market for good, as their
  part of the buffer does.
- **A stake made after the end.** Not possible: the pool takes deposits only in an active market.
- **Called a thousand times.** Every successful `Leave` gives up shares, so nothing is paid twice. `Distribute` with nothing new to split
  says 909.

## What it does not do

- A staker who leaves by the pool program alone (`Withdraw` or `Forfeit` sent straight to it) gets the buffer part and not their part of
  `kept`. That part then raises what the others get; if nobody is left, it stays in the market. The site uses `Leave` in a resolved market.
- A receipt that a program owns is not served: `OpeningStake` (not deployed) calls the pool itself and would have to call `Leave`.
- While `kept` is not zero the market account cannot be closed (Core asks for no fees in it). The locked shares' part of the buffer already
  does that in a market that ever had a stake.
- A keeper that runs `Distribute` when `rewardAccrued` is high must look at `rewardAccrued - kept`, or it tries for nothing (909).
- The limit that a request fixed still counts in Toly's pool program after the end: ask again (the site's button).
