# The first program update, step by step

One update of five programs: #128 (Core, InsuranceModule), #129 (Launcher), #132 (FeedRelay, RiskController). What changes and why: `buffer-end.md`, `buffer-exits.md`, `creator-lock.md`. No account changes its size or layout, no market stops, PushFeed stays as it is.

## Before
1. **Room.** On devnet the account of each program is exactly as long as its file of today (read on 30 Dec), so every file that grows is refused until `solana program extend` has run. Do it for all four, with room for the next update:

| program | today | new | grows by |
|---|---|---|---|
| `percolator.so` | 244,752 | 244,824 | 72 |
| `insurance_module.so` | 46,640 | 46,864 | 224 |
| `launcher.so` | 72,328 | 72,208 | shorter, nothing to do |
| `feed_relay.so` | 73,864 | 74,592 | 728 |
| `risk_controller.so` | 188,152 | 193,416 | 5,264 |

2. **Fees.** Pay out (`Distribute`) every market with fees that runs or winds down and whose buffer pool has 20,000 shares or more. **Not the resolved ones, and none with 2,000 to 19,999 shares:** the old Launcher sends their stakers' 16 % to the creator, for good. Our helper (`src/lean/saver/helper.ts` of the keeper) pays every market and has no switch for these: stop the whole process before step 1 and start it again after step 3. No pool and no seat needs it in that hour (the saver goes on); wishes to close that were asked for on the chain wait, or anybody sends op 16.
3. **Launches off, before step 1.** Close "create a market" in the app and open it when step 5 is checked: a pool that is made before step 5 can never be locked.
4. **Steps 1 to 3 close together.** Until step 3 anybody, the creator too, can still resolve a market and pay it out with the old Launcher, as today.

## The order

| step | program | why here | the way back |
|---|---|---|---|
| 1 | **Core** | the new Launcher needs it: on the old Core its payout in a resolved market with stakers is refused | the file of before, last of all |
| 2 | **InsuranceModule** | | the file of before; not while a resolved market has requests open (below) |
| 3 | **Launcher** | then pay out once in a running market, then all resolved ones and the pools with 2,000 to 19,999 shares | the file of before; not while resolved markets have fees (what comes back: below) |
| 4 | **FeedRelay** | before the controller: it refuses the terms that drain a pool, or a trader who is closed | the file of before |
| 5 | **RiskController** | from here on every new pool of a user's market is locked | the file of before **opens every locked pool**: it does not know the lock. Only while there is none |
| 6 | order servers, then app, SDK, keeper, lists of file hashes | below | |

After each step compare the bytes on chain with `ci/rw-core-elfs.sha256` and `ci/rw-elfs.sha256` before the next one. The account of a program is as long as its longest file so far or longer: hash its first bytes, as many as the file has (`head -c SIZE dump.so | sha256sum`), and see that every byte after them is 0. The hash of the whole dump is another one wherever there is room left, for `launcher.so` also without any (its new file is shorter).

**If 4 and 5 are taken the wrong way round, no pool is lost.** The controller asks for the relay's terms itself when it makes a pool (982). A market that the old relay took with other terms gets no pool and never shows a lock; its creator has lost the rent and starts again. (`e2e/rw/creator-lock-ways.ts`, ORDER.)

**Between two steps.** With 1 done and 3 not, a resolved market is paid out by the old Launcher as before: its stakers' 16 % go to the creator. With 3 done and 1 not, that payout is refused; nothing is lost while it waits, but a staker who leaves meanwhile leaves without his part. So keep the order, and do 1 to 3 close together.

**After step 5 read every market of a user again, and every pool on one.** Closing the site keeps nobody from sending the instructions himself: until step 4 the old relay takes a liquidation fee of just over 90 %, a least margin of just over 99 % of a position (Core's own bounds), a base rate or a large smallest margin, and until step 5 the old controller makes an unlocked pool on it. Such a market runs on after the update (`InitRelay` and `InitRisk` look only once). On 30 Dec there was none among 134. Nobody can change its terms: Core never does. If its relay hangs on our root, new positions can be stopped on the chain: the feed's limit set to 0 (`LowerCap`) or the feed paused, which stops every market on that feed, or the relay halted, which stops this market's price as well. We keep that for a case of need. A relay of somebody else's program we cannot stop. What we can do first is keep others out of it:
- **The site** does part of it: it lists no market with a liquidation fee over 0.5 %, a least margin over 10 % or $0.001, or a limit over 5, and sends no opening in one. **It does not see a base rate**: such a market is listed, and openings go out. At a standing price a trader with $1,900 took $19 from a pool of $10,000 in 7 days that way. (`marketCostsMore` and `costBlock` in `app/lib/engine/addons/launcher/token-costs.ts` of percolator-launch 845ee1c, run by the council of 31 Dec; which version the public site serves was not looked at.) With step 6 it has to ask `termsDrain` too. Not `userTermsOk` in its new form: that refuses the 92 markets whose funding does not fade as well, and whoever holds something there must still find them.
- **The order servers** of today do not. With step 6 they sign no opening in a market with a liquidation fee over 1 %, a least margin over 10 % or $0.001, a base rate or a limit over 5; what they still sign there is an order marked reduce-only, which the program never lets open anything (`termsDrain` in `client/feedrelay.ts`, asked in `orders-server/server.ts`; scene `drains`). So an app has to mark its closes. Funding that does not fade, with no base rate, is no reason: 92 markets have it, and it moves at most 5 per 10,000 in 8 hours. An opening needs two of the three servers, so none lands there once two of them run this. Until then only the site keeps people out, and of a market with a base rate nobody does: so do the next point right after step 5, and once more before step 6. #133 changes the same file and has to keep the line.
- **Whoever reads the markets after step 5** goes by the same function (`termsDrain`, and `lockOf` for the pool). If one is found: it stays off the site and out of the servers' list, and whoever holds a position in it is told to close.

**What cannot be taken back:** a payout in a resolved market before step 3; a pool made on a user's market before step 5 (never locked) or after it (locked); a notice.

## Old bytes under new programs
What somebody prepares today with the old programs is read tomorrow by the new ones. Every place where a new program reads bytes that an old one wrote and does something else with them than the old one did; places that are not named are read as before.

| who reads | what, written by whom before the update | what is new | what a prepared one can do |
|---|---|---|---|
| RiskController, ops 3, 5, 22, 24 and every fill | the pool's bytes 200 to 231: any report key, chosen by the maker of a pool on a public feed; zeros in the pool of a user's market | with the bit in byte 6 they are the lock | nothing: byte 6 is 0 to 3 in every older pool, so it is no lock (`old_pool_free`; `creator-lock-old.ts`, MARK, PLANTED, SHOWN, DIAL). Repaired on 30 Dec |
| RiskController, op 0 | the market's terms (Core); the relay that the old FeedRelay made is not looked at | the terms are asked again; the money's key has to be the signer; a report key that ends in the mark is refused | no pool, so no lock: 982, 1028, 1023 (`creator-lock-ways.ts`, ORDER and KEYS). The maker has lost the market's rent |
| RiskController, op 0 | an account that the old op 8 has prepared, or lamports at its address | nothing: it has to be empty, and is set to zero before the lock is written | nothing |
| RiskController, the leverage of a pool | the cap of the attested tier, byte 6 | read without the bit | nothing: 0 to 3 stay 0 to 3 (`cap_kept`) |
| RiskController, op 24 | the market's key in the pool, and the pool's address | the signer is compared with the address | nothing: the address was the maker's before as well; without a lock 1058 |
| FeedRelay, op 0 | the market's terms (Core) | funding, its fade, the least margin (in dollars and in percent) and the liquidation fee have limits | 982. A relay that stands is not asked again: see "After step 5" |
| Launcher, Distribute | the shares of the buffer pool (old InsuranceModule) | 2,000 are enough, 20,000 were | pools of 2,000 to 19,999 shares get the 16 %. A buffer that nobody owns can be prepared for $0.002 instead of $0.02 (`buffer-exits.md`, BE8): a known limit |
| Launcher, Distribute | the market's status (Core) | not read any more | the stakers of a market that is resolved already get the 16 % of what still waits (`creator-lock-old.ts`, RESOLVED) |
| InsuranceModule, ops 4 and 6 | fees that wait in the market (Core) | they count as money of the buffer | a request may ask for more, never for more than its shares' part; shares are not given up while fees wait. In a market made straight in Core, whose fees go to somebody who never takes them, a staker of an empty buffer cannot close his receipt: 0.002 SOL of rent (read, not run); in ours anybody can pay the fees out |
| InsuranceModule, ops 2 and 8 | the limit in a request (old op 4) | not used once the market is resolved; before that as ever | an old request gets its shares' full part after the resolve (LIVE) |
| InsuranceModule, op 1 | shares and cash of the pool | refused at more than 1,000 shares for a unit | a pool that is there already takes no stake until money comes in; its stakers can leave (`buffer-end.md`) |
| Core, op 24 | the market's buffer key, of a launched market the buffer pool, else any wallet | a resolved market with a key takes money | who pays into the buffer of a stranger's market gives it to that key, as before the resolve. One unit keeps the market's account open (its rent, as much as was paid in: 0.0038 SOL with `core2/create.ts`), two units hold up the giving up of worthless shares by the pool's waiting time (`buffer-end.md`, "What stays") |

## If a step is taken back
- **RiskController.** Every locked pool is open: the creator takes the money out as soon as no record is open, and in an ended pool everybody can trade again. A pool that is made meanwhile has no lock, for good, and is not asked for its terms. The old program reads the lock's 32 bytes as a report key that nobody can sign for, and the bit as part of the attested tier's cap, which counts only with a report: such a pool has none. It writes neither, so a lock that is there stands again when the new program comes back (`creator-lock-old.ts`, BACK); what was taken out in between is gone.
- **FeedRelay.** The old limits. The controller still asks for the new ones when it makes a pool.
- **Launcher.** A resolved market pays its stakers' 16 % to the creator again. And the line is 20,000 shares again: a buffer with 2,000 to 19,999 shares gets nothing of any payout, also in running markets; its 16 % go to the creator's side.
- **InsuranceModule.** In a resolved market an open request pays again no more than its limit; the rest goes to those who stay, and with the last staker it stays behind. Shares can be given up past waiting fees, and a pool with more than 1,000 shares for a unit takes deposits again. So first let the stakers of resolved markets out. (Read; these are the rows BE2 to BE5 on the launch's files.)
- **Core.** Not while the new Launcher runs: its payout in a resolved market is refused then.

## With step 6
- **Order servers refuse an opening once the pool's end has come** (#133, not in #132) (`lockEnded(account, chain's clock)`), before they sign. The program refuses it too (1057), but then the server has paid for the transaction, and a server that counts refused orders against all wallets together can be shut for everybody by one wallet that sends such orders to one ended pool. They have to know 1057 as the pool's own answer.
- **The site** asks `termsDrain` for every market of a user, for the list and for an opening ("After step 5"), and `onePool` before it shows the promise.
- **App and SDK:** texts for 1056, 1057, 1058, and the new sense of 508 and 516 (`buffer-end.md`).
- **Keeper:** the lists in `creator-lock.md` and `buffer-end.md`.

## Numbers belong to a program
An error or event number means something only together with the program that sent it. Read `(program, number)`, never a flat list.

| number | in this update | elsewhere |
|---|---|---|
| 982 | FeedRelay and, with the same meaning, RiskController | PositionCustody, another meaning; not deployed with this set |
| 1056, 1057, 1058 | RiskController: the lock | LongTailVault, other meanings, as 1040 to 1055 before; not deployed with this set |
| event 173 | RiskController: notice | PushFeed: pausers. The two also share 161, 162 and 169 to 172 |
