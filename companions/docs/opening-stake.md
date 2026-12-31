# OpeningStake: the first money in a market's buffer stays while people trade

Program: `Companions/OpeningStake.lean`. Promises: `Companions/OpeningStakePromises.lean`. Proofs: `Companions/OpeningStakeVerify.lean`.
Client: `client/opening-stake.ts`. Tests: `e2e/litesvm/openingstake.ts`, `e2e/rw/opening-stake-end.ts`. Not deployed. First version by Squid (#126).

## Why

Who launches a market puts the first money into its loss buffer. The InsuranceModule gives the receipt to the depositor, and the owner of a
receipt can ask for his money and take it after the waiting time, while people trade. So the money that is meant to protect the market can
leave it.

## The rule

The opening stake is free
1. when the market is **RESOLVED**: trading has ended and every position is closed; or
2. when the **creator's notice** for his pool has run out (7 days, `creator-lock.md`), nobody holds a position against the pool, and no
   position at all is open in the market (Core's own count, `activeLegs`).

Then its creator asks, waits as long as every staker does, and gets what is left of it. Losses are paid from it as before. What he deposits
later has a receipt of its own and is not locked.

So one notice frees both of the creator's stakes: his pool and this one. From the end of the notice on nobody opens a position against the
pool (1057), and anybody may close the ones that are open (op 22 of the RiskController), while the market is active and the pool can take the position over,
on the first day a healthy one only while the mark is within 1 % of the source (`creator-lock.md`). A pool without the money for that leaves a long and a short seat open; op 23, from anybody, then closes
what is too much for it against each other, and op 22 the rest (SMALL). A seat that is closed in Core already, by Core's own liquidation or in a wind-down, leaves
its record in the RiskController: op 22 passes it by, and anybody clears it with op 6 (`SyncRec`), after Core op 10, then 13, if units worth no contract are left (DUST, DOWN). So whoever keeps a position and keeps the price moving can delay the creator until a
day after the end, as long as prices come. Passing the price on is not enough any more.

**Why not RESOLVED alone**, as in #126. Without bad debt a market is RESOLVED only after its price has stopped. While the token's price is posted, for a second
market of the same token say, anybody can pass it on to the first one for cents a day. The creator has given notice, closed every seat and
taken his pool, and the stake stays in for as long as a stranger likes (`opening-stake-end.ts`, HELD: red on the program of #126).
"Nobody holds a position against the pool" is the question that the pool itself asks before it pays its creator (op 5, 1036). The pool of a user's market
stands in a closed dex, where nobody trades without the pool (`closed-dex.md`).

**Why Core's count as well.** When the price dies after the notice, the traders' positions can be cleared first and the pool's own stays open, with a loss
that nobody has booked. If the pool owes more than it has, the buffer pays the winners, and the stake is part of the buffer. So the stake waits until the
pool's side is closed too, which anybody can do (Core op 10, then 13; or op 12 alone if it owes more than it has). In a running market the pool's side goes with the last seat; when that one went broke
units worth no contract can be left, and op 13 clears them (DUST). It is the count that Core itself asks for before it writes RESOLVED. After that
nobody has a position left that the stake could pay for (`opening-stake-end.ts`, DOWN and OWES).

**Only a market whose terms allow a pool with a notice** takes a stake, or a stranger could hold it as above: a user's (`maxMoveBps` 90) in a closed dex,
on terms on which the RiskController makes a pool (1410 for any other), and one that is made after its lock's record: `Open` is refused when the market is there (1411). So no market from before
the update of the RiskController gets a lock: its pool never has a notice.

The trading terms of a market never change, so `Lock` asks for all that the RiskController will ask of them (`poolTerms`): the opening margin at least 20 %, the least
margin 10 %, staleness 1,500 to 9,000 slots, a liquidation fee of at most 1 %, `minMm` at most 1,000, funding none or small, fading and without a base
rate, and a trade fee that leaves room for a pool: its spread is at least two fees and has to fit between the two margins. With 20 % and 10 % the
highest fee is 4.99 %. `opening-stake-end.ts`, TERMS, asks both programs at each of these lines and gets the same answer.

**What is a market?** Its address, its dex and its number. Each dex counts its own markets, and an address can be used again once its market is
deleted. So an address can have the same number twice, in two dexes. The record keeps all three, and `Ask` and `Take` compare all three, for the market and for the pool that frees the stake.

| | the pool (`creator-lock.md`) | the opening stake |
|---|---|---|
| the market runs, no notice | locked | locked |
| the notice has run out, nobody holds a position against the pool | free | free, once no position is open in Core |
| the price died, RESOLVED, no notice | locked until 7 days after a notice | free: nobody has a position that it could protect |

A creator can kill the price of his own token and end the market in under an hour. Then the stake is free early, and the pool is not.

## How

The receipt belongs to the lock, an address of this program: `["opst", market, creator]`. No change to Core, the InsuranceModule, the Launcher or
the RiskController.

| op | name | when | what |
|---|---|---|---|
| 0 | `Open` | before the market is made | makes the record, with the RiskController whose notice counts. The creator signs and pays the rent |
| 1 | `Lock` | in the launch, in the place of the deposit | deposits the creator's approved money with the lock as the owner. Once |
| 2 | `Ask` | free, creator signs | starts the waiting time of the buffer, for the whole stake |
| 3 | `Take` | free, creator signs, after the wait | pays the stake or a part of it to the token account that he names |

`Ask` and `Take` get the creator's pool account and the chain's clock as their last two accounts. When the market is RESOLVED they are not read.

`Ask` fixes the most that he gets while the market runs or winds down: what the shares are worth at that moment, with their part of the fees that wait then, as for every staker (`buffer-exits.md`).
`Ask` is for all shares. There is no way to take a request back, and one for a few shares that lose their last unit would hold the rest.

There is no instruction that changes or removes a lock, and no key that can, short of the program's upgrade key. A launch sends `Open` and an SPL Token `Approve` of exactly the
stake with the transaction that makes the empty accounts.

**Room.** The transaction that makes the market has 1,210 of 1,232 bytes with `Lock` in it (1,144 with today's deposit), and about 20,000 to 60,000 units: each try
for one of its addresses costs 1,500. A wallet
that adds instructions of its own does not fit into 22 bytes. Then `Lock` goes into a transaction of its own right after: the market's has 310
bytes free, that one 558. Give `minShares` some room there: a stranger who deposits first and gives money to the
buffer lowers the number, for about $0.001 a time. Below `minShares` the call is refused (510) and has to be sent with a new one; no money is lost. If it never comes, the market runs without a stake and `lockedStake` answers 0. (`openingstake.ts`, OS1 and OS8.)

| code | |
|---|---|
| 1400 | the stake is locked, or the account given is not the ended pool of this market |
| 1402, 1403, 1404, 1407 | another number or dex, pool, program or receipt than the record's. Another creator or market address: `InvalidSeeds`, before 1401 |
| 1405 | `Lock`: it holds a stake already. A lock that holds none answers 1404 to `Ask` and `Take`, before 1406 |
| 1408 | the notice has run out, but somebody holds a position against the pool, its record was not cleared yet (op 6), or one is still open in Core |
| 1409 | the last account is not the chain's clock |
| 1410 | `Lock`: not a market of a user, in an open dex, or on terms on which no pool can be made |
| 1411 | `Open`: the market is there already |

## What is proved

On the source that the certified ELF is built from, for every order of instructions, of other programs too:

* `LockStaysForever`: once a lock holds a stake, no byte of it changes.
* `StakeStays`: a receipt that a lock owns stays byte for byte, unless this program is called with the signature of the recorded creator while the
  stake is free (`StakeFree`, the two cases above). It uses the InsuranceModule's own `MyReceiptStaysMine`, and with it two
  conditions: the InsuranceModule of our source was the first program at its address, and the lock names that one.
* `OpenIsEmpty`, `LocksOnce`, `AsksOnlyWhenFree`, `TakesOnlyWhenFree`: what each instruction needs, writes and calls.

Not proved, and said here so that nobody reads more into it:

* `StakeStays` where the InsuranceModule replaced an older one in place, as step 2 of the update does (`update-1.md`). There it holds if the accounts
  that the older one left are such as this source could have left.
* `StakeStays` for a lock that names another module, of the maker's own, which passes the lock's signature on. `lockedStake` answers 0 for it.
* That a call which is allowed also succeeds. The tests show it on the real programs.
* That the deposit which `Lock` makes gives the receipt to the lock. `LocksOnce` proves what is asked for; that the InsuranceModule does it is its
  own promise, and the test reads it.
* That the receipt keeps its value. It does not: losses are paid from the buffer.
* That Core writes RESOLVED only when all positions are closed. That is Core's promise. That a notice ends 7 days after it was given and that
  nobody opens against the pool afterwards is the RiskController's (`PoolLockVerify`: `notice_ok`, `only_closes_after_the_end`).
* Anything after an upgrade of this program, the InsuranceModule, Core or the RiskController by who holds the key.

## What a page that shows a lock has to do

The program stores the InsuranceModule, the Core, the RiskController and the pool that it was given, and does not know which are the right ones.
Whoever names a RiskController of his own needs no notice: he can free his stake at any moment at which no position is open in Core. Use `lockedStake` of the client. It compares the programs with the ids
that the page gives it (its own, never the ones that stand in the lock) and the pool, the dex and the number with the market. It answers 0 for a lock
that does not count, and from the moment when the creator has asked for his stake.

Two more things before a page says "locked":
* the four checks of `creator-lock.md` for the pool hold: a record of our Launcher, `onePool`, our dex, **our relay**. On a relay of his own the
  creator sets the price, and can win the stake or end the market when he likes.
* `stakeFree` does not answer "free". It says whether the market is RESOLVED or the pool has ended without positions, and reads neither the lock nor
  the receipt. A stake that is put in after a notice has run out is counted by `lockedStake` and is free without a new notice, as soon as no position is open.

A launch without a lock, or with
a smaller one, is still possible: whether such a market is listed is for the page to decide.

## Limits

* **It holds the door, not the amount.** The stake pays losses, and a second wallet of the creator is a trader like any other.
* **The market needs a new address.** A creator has one pool account for each address. If he makes a second market where he had one with a pool, he
  cannot make another pool there, so he has no notice, and his stake is free only when the market is RESOLVED. Our client makes a new key for every
  market; only the holder of the market's key can make one at its address, so nobody else can bring him there.
* It works for new markets only (1411). A stake that was deposited before belongs to its owner's receipt and cannot be moved into a lock.
* **By hand a maker can shut in his own stake** until the market is RESOLVED: in a closed dex of his own, with fees that go to an address that cannot make
  a pool (1039), or with another program as the RiskController in `Open`. `Lock` looks at the terms, not at who owns the dex or gets the fees.
* A creator who loses his key loses the stake: it stays in the buffer and pays losses. No instruction frees it for anybody else.
* **One pool for each market** is what our Launcher gives: only the creator in its record can make one. Who makes a market by hand can name a record
  program of his own and make a second, empty pool, give notice for that one, and take the stake after those 7 days at a moment when no position is open,
  while the first pool stays open for trading. So a page shows a lock only after the four checks above.
* Somebody else can lock money in a market too. The notice of the market's creator, or RESOLVED, frees it, not his own.
* Whoever holds the upgrade key of this program, the InsuranceModule, Core or the RiskController can undo it.
* The rent of the record and of the receipt stays: there is no instruction that closes them.
* As for every pool, 0.001 USDC of the first deposit stays in the pool.
* The program has to come after the RiskController of the update (`update-1.md`, step 5): older pools have no notice.
