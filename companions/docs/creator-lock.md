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
@@CU@@

## What must change around it
**Site.** Show the lock and the countdown from `lockOf(account)`; a button "Give notice" for the creator, with the date and "cannot be taken back"; "Take money out" only when `lockEnded` and no record is open; no opening from the end on (the program answers 1057). Use the chain's clock, not the browser's. A pool with `lockOf` = null is an older one: say so, do not show the promise there.
**SDK.** `lockOf`, `lockEnded`, `notice`, the codes above. `parseRiskCfg(..).riskKey` is empty for a locked pool, as for every user's pool before.
**Keeper.** From the end on send op 22 for **every** seat of the pool and not only for the thin ones, op 23 first while a side is worth more than half of the pool, and op 6 for records that a seat closed in Core has left behind; go on until no record is open. Nobody has to run it: the creator can send all of it.
**Order servers.** Nothing has to change: a fill that opens after the end fails with 1057. Better: refuse such an order before signing.

## Markets that run already
**They cannot be locked.** An older pool has no mark, and `InitRisk` works once for a market and a creator. Changing the program leaves such a pool as it is: the creator can take money out as before, and the site must not show the promise there. Whoever wants the lock starts a new market, after this program is live. So the program should be in place before the first market with real money.
The program is upgraded in place; no account changes its size. @@SIZE@@

## What is proved
@@PROOF@@
