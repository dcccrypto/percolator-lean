# The creator's lock

Programs: `Companions/PoolLock.lean`, and its calls in `RiskController.lean` (ops 0, 3, 5, 24 and every fill) and `PoolOrders.lean` (op 22). Client: `client/risk.ts` (`lockOf`, `lockEnded`, `notice`).
Proofs: `Companions/PoolLockVerify.lean`, `ci/check-lock-doors.lean`. Tests: `e2e/rw/creator-lock.ts` (`creator-lock.sh` runs its parts side by side).

A creator who starts a market of his own token puts the first money into its pool. Before this he could take it out again while the market ran, as soon as nobody held a position; only the site hid the button.

## The rules
1. Every pool that `InitRisk` makes on a market of a user (`maxMoveBps` 90) is **born locked**, and its end is "never". Pools from before and pools on a public feed have no lock and stay as they were.
2. **`Notice`** (op 24, the creator signs) sets the end to 7 days from now by the chain's clock. Once, and it cannot be taken back. It needs no market: it works while people hold positions, in the wind-down, and when the market is deleted.
3. Before the end **nothing** leaves the pool by `LpWithdraw`: 1056, asked before the program looks at the market. That goes for gains and for money added later as well. The creator's part of the fees is paid out as ever.
4. From the end on **nobody opens** (1057: a new position, a larger one, a turn), and **anybody may close any seat** with op 22, as if its margin were too small, but without the liquidation fee: at the worse of the mark and the source's price, and only while the two are within 1 % of each other. Further apart, op 22 is what it is on any day.
5. From the end on the creator takes the money out by the rules of before: no record open (1036), or the market wound down.

If the price is dead at the end, anybody starts Core's wind-down, as on any day.

## What the site may say
> **The creator cannot withdraw this pool's money until 7 days after a public notice.** It can still get smaller: traders win from it, and the creator may trade too. If somebody loses more than they have, the loss buffer pays, and after it the winners get less. The buffer is $X now; $Y of it can leave at any moment, the rest 18 to 30 minutes after its owner asks. After a notice, close before the date shown: from then on anybody can close you, at up to 1 % from the market's price (up to 10 % if the pool is at its stop, as on any day).

Not promised: that the pool does not get smaller, that the buffer stays, that a winner is always paid in full. And whoever holds the program's upgrade key can undo the lock, until the delay on upgrades is longer than 7 days.

## Where it stands
In the 32 bytes of the report key (200 to 231 of the pool's account), which such a pool does not have (op 3 answers 1028 there): the end at 200 (seconds, `u64`; all ones: never), zero at 208, a mark of 16 bytes at 216. `InitRisk` refuses a report key that ends in the mark (1023), so no other pool looks locked. The account keeps its size.

Who is the creator? The pool's address is made of its market and the wallet that ran `InitRisk`, so op 24 checks the signer against the address. Not `lpAuth`: that can be a program's account which has no way to sign this op, and such a pool would be shut for ever.

| code | |
|---|---|
| 1056 | `LpWithdraw`: the pool is locked and its end has not come |
| 1057 | an order that opens, after the end |
| 1058 | `Notice`: this pool has no lock, or notice was given before |
| 1028 | `Notice` from somebody else; `Report` on a locked pool |

## What it costs
Units of the whole transaction, the smallest of 12 pools (`e2e/rw/creator-lock-cu.ts`; the search for a random address costs 1,500 a try and hides anything smaller in op 0):

| | before | with the lock |
|---|---|---|
| op 0 (once for a market) | 14,630 | 14,661 |
| fill that opens | 16,047 | 16,257 (+210) |
| fill that makes a position larger | 19,564 | 19,774 (+210) |
| fill that closes | 17,286 | 17,286 |
| op 22, 1 healthy seat | 3,329 | 3,387 (+58) |
| op 22, 7 healthy seats | 12,977 | 13,167 (+190) |
| op 5, pays | 6,295 | 6,504 (+209) |
| op 5, refused before the end | | 3,566 |
| op 24 | | 2,133 |
| op 22 after the end, closes 1 seat / 6 seats | | 12,605 / 66,694 |

## What must change around it
**Site.** Show the lock and the countdown from `lockOf(account)`; a button "Give notice" for the creator, with the date and "cannot be taken back"; "Take money out" only when `lockEnded` and no record is open; no opening from the end on (the program answers 1057). Use the chain's clock, not the browser's. A pool with `lockOf` = null is an older one: say so, do not show the promise there.
**SDK.** `lockOf`, `lockEnded`, `notice`, the codes above. `parseRiskCfg(..).riskKey` is empty for a locked pool, as for every user's pool before.
**Keeper.** From the end on send op 22 for **every** seat of the pool and not only for the thin ones, op 23 first while a side is worth more than half of the pool, and op 6 for records that a seat closed in Core has left behind; go on until no record is open. Nobody has to run it: the creator can send all of it.
**Order servers.** Nothing has to change: a fill that opens after the end fails with 1057. Better: refuse such an order before signing.

## Markets that run already
**They cannot be locked.** An older pool has no mark, and `InitRisk` works once for a market and a creator. Changing the program leaves such a pool as it is: the creator can take money out as before, and the site must not show the promise there. Whoever wants the lock starts a new market, after this program is live. So the program should be in place before the first market with real money.
The program is upgraded in place; no account changes its size. The new file is 192,176 bytes, 4,024 more than the one before. If the program's account was made without spare room, `solana program extend` comes first (it costs the rent of these bytes).

## What is proved
About the compiled functions, for every input, in `Companions/PoolLockVerify.lean` (standard axioms only):

| | theorem |
|---|---|
| Op 0 ends with the lock and "never" on a market of a user, and takes no report key that looks like a lock | `born_locked`, `initLock_ok`, `initReportKey_ok` |
| Op 24 succeeds only with the signature of the wallet in the pool's address, on a lock without an end; then the end is 604,800 s after the chain's clock and no other byte of any account has changed | `notice_ok` |
| Op 5 succeeds only without a lock or from the end on, whatever is passed as the market, in both of its branches | `nothing_leaves_before_the_end` |
| From the end on a fill succeeds only if the seat is flat after it, or on its side and not larger | `only_closes_after_the_end` |
| Before the end, and on a pool without a lock, op 22 is word for word the one of before | `closeOne_before`, `closeThin_before` |
| Its price from the end on: at most 1 % from the mark, and it takes no more than the seat has | `dueNow_ok`, `duePx_near`, `duePx_pays_at_most` |
| A pool can carry a side worth half of its money | `half_is_carried` |
| Without a lock the three checks do nothing | `lockGate_free`, `openEnded_free`, `pastEnd_free` |

By a script over the compiled definitions, not by a theorem (`ci/check-lock-doors.lean`, in CI): the pool signs a withdrawal from Core only in op 5; every trade against the pool passes the check after the fill; only ops 0 and 24 write to the 32 bytes.

By tests only (`e2e/rw/creator-lock.ts`): that after op 22 the seat is flat and its record zero, which is up to Core; that a market empties to the last atom (100 random ones). With the check in the wrong place (op 5 only on a live market; the fill's check before the fill is split up) both the proofs and the tests fail.

Assumed: somebody sends the calls, and the source does not stay more than 1 % from the mark for ever.
