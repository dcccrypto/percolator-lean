# OpeningStake: the first money in a market's buffer stays until the market ends

Program: `Companions/OpeningStake.lean`. Promises: `Companions/OpeningStakePromises.lean`. Proofs: `Companions/OpeningStakeVerify.lean`.
Client: `client/opening-stake.ts`. Test: `e2e/litesvm/openingstake.ts`. Not deployed.

## Why

Who launches a market puts the first money into its loss buffer. The InsuranceModule gives the receipt to the depositor, and the owner of a
receipt can ask for his money and take it after the waiting time, while people trade. So the money that is meant to protect the market can
leave it.

## The rule

The opening stake leaves only after the market is RESOLVED: trading has ended and every position is closed. Then its creator gets what is
left of it. Losses are paid from it as before. What he deposits later has a receipt of its own and is not locked.

## How

The receipt belongs to the lock, an address of this program: `["opst", market, creator]`. No change to Core, the InsuranceModule or the Launcher.

| op | name | when | what |
|---|---|---|---|
| 0 | `Open` | before the launch | makes the record. The creator signs and pays the rent |
| 1 | `Lock` | in the launch, in the place of the deposit | deposits the creator's approved money with the lock as the owner. Once |
| 2 | `Ask` | RESOLVED, creator signs | starts the waiting time of the pool |
| 3 | `Take` | RESOLVED, creator signs, after the wait | pays to the token account that he names |

There is no instruction that changes or removes a lock, and no key that can. A launch sends `Open` and an SPL Token `Approve` of exactly the
stake with the transaction that makes the empty accounts. The transaction that makes the market has 1,210 bytes of 1,232 (1,144 with the plain
deposit of today), with a heap request, a compute limit and a price.

## What is proved

For any sequence of instructions of any programs, on the source that the certified ELF is built from:

* `LockStaysForever`: once a lock holds a stake, no byte of it changes.
* `StakeStays`: a receipt that a lock owns stays byte for byte, unless this program is called with the signature of the recorded creator while
  the recorded market is RESOLVED. It uses the InsuranceModule's own `MyReceiptStaysMine`.
* `OpenIsEmpty`, `LocksOnce`, `AsksOnlyAtTheEnd`, `TakesOnlyAtTheEnd`: what each instruction needs, writes and calls.

Not proved, and said here so that nobody reads more into it:

* That a call which is allowed also succeeds. The test shows it on the real programs.
* That the deposit which `Lock` makes gives the receipt to the lock. `LocksOnce` proves what is asked for; that the InsuranceModule does it is its
  own promise, and the test reads it.
* That the receipt keeps its value. It does not: losses are paid from the buffer.
* That Core writes RESOLVED only when all positions are closed. That is Core's promise.
* Anything after an upgrade of this program, the InsuranceModule or Core by who holds the key.

## What a page that shows a lock has to do

The program stores the InsuranceModule, the Core and the pool that `Lock` was given, and does not know which are the right ones. Use
`lockedStake` of the client: it compares them with the market and answers 0 for a lock that does not count. A launch without a lock, or
with a smaller one, is still possible: whether such a market is listed is for the page to decide.

## Limits

* It works for new markets only. A stake that was deposited before belongs to its owner's receipt and cannot be moved into a lock.
* The rent of the record and of the receipt (together about 0.004 SOL) stays: there is no instruction that closes them.
* As for every pool, 0.001 USDC of the first deposit stays in the pool.
* If a market never ends, the stake never leaves.
