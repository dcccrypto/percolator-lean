# The first program update, step by step

One update of five programs: #128 (Core, InsuranceModule), #129 (Launcher), #132 (FeedRelay, RiskController). What changes and why: `buffer-end.md`, `buffer-exits.md`, `creator-lock.md`. No account changes its size or layout, no market stops, PushFeed stays as it is.

## Before
1. **Room.** On devnet the account of each program is exactly as long as its file of today (read on 30 Dec), so every file that grows is refused until `solana program extend` has run. Do it for all four, with room for the next update:

| program | today | new | grows by |
|---|---|---|---|
| `percolator.so` | 244,752 | 244,824 | 72 |
| `insurance_module.so` | 46,640 | 46,864 | 224 |
| `launcher.so` | 72,328 | 72,208 | shorter, nothing to do |
| `feed_relay.so` | 73,864 | 74,288 | 424 |
| `risk_controller.so` | 188,152 | 193,032 | 4,880 |

2. **Fees.** Pay out (`Distribute`) every market with fees and stakers that runs or winds down. **Not the resolved ones:** the old Launcher sends their stakers' 16 % to the creator, for good. Stop the helper's payouts there until step 3 is done.
3. **Launches off, before step 1.** Close "create a market" in the app and open it when step 5 is checked: a pool that is made before step 5 can never be locked.
4. **Steps 1 to 3 close together.** Until step 3 anybody, the creator too, can still resolve a market and pay it out with the old Launcher, as today.

## The order

| step | program | why here | the way back |
|---|---|---|---|
| 1 | **Core** | the new Launcher needs it: on the old Core its payout in a resolved market with stakers is refused | the file of before, last of all |
| 2 | **InsuranceModule** | | the file of before |
| 3 | **Launcher** | then pay out once in a running market, then all resolved ones | the file of before; not while resolved markets have fees |
| 4 | **FeedRelay** | before the controller: it refuses the terms that drain a pool | the file of before |
| 5 | **RiskController** | from here on every new pool of a user's market is locked | the file of before **opens every locked pool**: it does not know the lock. Only while there is none |
| 6 | order servers, then app, SDK, keeper, lists of file hashes | below | |

After each step compare the bytes on chain with `ci/rw-core-elfs.sha256` and `ci/rw-elfs.sha256` before the next one.

**If 4 and 5 are taken the wrong way round, no pool is lost.** The controller asks for the relay's terms itself when it makes a pool (982). A market that the old relay took with other terms gets no pool and never shows a lock; its creator has lost the rent and starts again. (`e2e/rw/creator-lock-ways.ts`, ORDER.)

**What cannot be taken back:** a payout in a resolved market before step 3; a pool made before step 5 (never locked) or after it (locked); a notice.

## With step 6
- **Order servers refuse an opening once the pool's end has come** (`lockEnded(account, chain's clock)`), before they sign. The program refuses it too (1057), but then the server has paid for the transaction, and a server that counts refused orders against all wallets together can be shut for everybody by one wallet that sends such orders to one ended pool. They know 1057 as the pool's own answer.
- **App and SDK:** texts for 1056, 1057, 1058, and the new sense of 508 and 516 (`buffer-end.md`).
- **Keeper:** the lists in `creator-lock.md` and `buffer-end.md`.

## Numbers belong to a program
An error or event number means something only together with the program that sent it. Read `(program, number)`, never a flat list.

| number | in this update | elsewhere |
|---|---|---|
| 982 | FeedRelay and, with the same meaning, RiskController | PositionCustody, another meaning; not deployed with this set |
| 1056, 1057, 1058 | RiskController: the lock | LongTailVault, other meanings, as 1040 to 1055 before; not deployed with this set |
| event 173 | RiskController: notice | PushFeed: pausers. The two share 161 to 172 as well |
