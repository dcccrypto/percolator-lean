# Launcher: known limits (for users)

Applies to the Launcher program (`Companions/Launcher.lean`, hash of `launcher.so` in `ci/rw-elfs.sha256`, client `client/launcher.ts`). Written
for the add-on product-safety checklist (PROD-052, item 6). Each line says what the Launcher does not do, or does only under a stated condition.
It lists limits; the claims the Launcher does make are the theorem statements. The header comment
of `Companions/Launcher.lean` still describes the build for the earlier Core (its pin, hash file and mutant counts); limits 13 and 14 apply instead.

## Where it runs

1. **Devnet only.** On the devnet stack of 24 Dec 2026 the Launcher is `AcJrdUVAEEvxg7StF7LvyWf6ALH2wY7kKf7vkxR2T5Rt`. It is not deployed on mainnet. **That program is an earlier build
   (`94a559c2`, read there on 26 Dec): it does not ask whose a buffer pool is (point 7) and knows no liquidity share (points 4 to 7).** Both hold there only after the upgrade to the file of `ci/rw-elfs.sha256`.
2. **Core is not changed by the Launcher.** The Launcher is a companion over the rewritten Core, `dcccrypto/percolator-lean` at `516acf04` (Toly's
   `78333d06` with one change in the program: an unpaid gain counts 0 towards initial margin). A market the Launcher created follows Core's rules for trading,
   takeover, settlement and resolution; the Launcher's checks apply at its own instructions.
3. **The program is upgradeable.** The devnet program has an upgrade authority, which can replace the file. `ci/rw-elfs.sha256` is the build of this
   repository; anyone who relies on it must compare the on-chain bytes (`solana program dump`, then `shasum -a 256`).

## What the Launcher moves

4. **What `Distribute` pays out is Core's `rewardAccrued`, which can be more than trade fees.** `Distribute` claims all of it (`ClaimReward`,
   signed by the split PDA) and splits it into the protocol, buffer and creator shares, and on a market launched with the split of four parts also the
   liquidity share. The buffer share is deposited into the market's buffer and the liquidity share into the portfolio of the creator's pool in the same instruction. Core credits `rewardAccrued` in two ways.
   (a) Trade fees: a trader pays on the contracts he opens or takes over from the other side; closing and handing over are free. The fee of a
   takeover (liquidation) goes to the taker, not to `rewardAccrued`.
   (b) In a RESOLVED market, once no unpaid gain is left (`totalPosPnl == 0`), the dust of the pool and the whole insurance go to `rewardAccrued`,
   because a Launcher market has no `insuranceAuth`. Insurance that anyone deposited straight into such a market is split too: **he can never take it out again.** (The insurance pool, point 8, is another pot; from that one people can leave.)
   The buffer does not move this way: a Launcher market's `bufferAuth` is its buffer pool.
   Traders' collateral and open positions never pass through the Launcher.
5. **The split uses floor division.** The protocol and buffer shares are floored; the creator receives the remainder (`planCreator`, theorems
   `plan_conserves`, `plan_creator_independent`). A creator's share is therefore not exactly the percentage shown when the amount is small.
   With a liquidity share the protocol and the buffer are rounded down too. If the creator has a pool, his share is rounded down as well and the liquidity gets the rest; without a pool
   the creator gets the rest (`split_new`, `split_conserves`).
6. **The liquidity share belongs to the owner of the pool, and that is the creator.** On a market with the split 48 % liquidity, 16 % creator, 16 % buffer, 20 % protocol, the 48 % are paid into the
   creator's pool on the RiskController, where they back the traders' gains until he withdraws them. The program does not keep them there. So a creator with a pool has 64 % of the fees, and pays 36 % of the fee when he trades with himself.
   A market without such a pool pays that share to the creator. The pool is found by its one address, from the market's key and the record's creator; a config there that was made for another dex, Core or market number counts as no pool.
7. **The buffer share can go to somebody else.** On a market with a liquidity share: to the liquidity, or without a pool to the creator, never to the protocol owner. On the older markets (three parts): to the protocol owner. That is so while the market's
   insurance pool has fewer than 2,000 shares, about $0.002 (no pool yet, no deposit yet, or everybody has left). Otherwise most of that money would belong to nobody:
   the first 1,000 shares ($0.001) are locked, nobody holds them, and they own their part of whatever is paid in: half of it at the line, a twentieth at 20,000 shares, a millionth in a pool that began with $1,000. **So a pool with fewer than 2,000 shares earns nothing**, about $0.002 in a new one. After losses that can be less,
   after fees or gifts more: **a stranger who is first in with $0.001 and gives the pool some money keeps it from earning until others hold 999 shares too (1,000 if he takes his own out): one stake as large as his gift and $0.001 is enough, many small ones take more, since each is rounded down to whole shares** (rows `PW7.a-gift-of` of `e2e/litesvm/poolwaits.ts`).
   **On a market with a liquidity share the creator gains by that**: as long as the pool is under the line, the buffer's 16 % go to his side, and he has 80 % of the fees instead of 64 % (and pays 20 % of the fee instead of 36 % when he trades with himself). He can keep it so himself, with the same gift: about half of his gift, or all of it, stays in the pool for good. That is at least as much as one stake that he shuts out, and nearly as much as a few; hundreds of stakes of one share each he can shut out for next to nothing, if he lends enough (row 6 of `buffer-end.md`).
   (Up to and including the Launcher 3d3419e8 the line was 20,000 shares: then he got 95 % of the gift back, and it shut out up to 19 times what stayed; row BE7 of `e2e/litesvm/bufferend.ts`.) The app and anyone else can read the number of shares; under 2,000 the loss buffer does not grow from fees. A launch that makes the pool and puts the first dollar in within one transaction leaves him no room.
   Money that somebody gives to the buffer directly, before the first deposit, does stay there for good, and locks one share for each unit: from $0.001 on the pool is over the line also when everybody has left (row BE8 of `e2e/litesvm/bufferend.ts`).
   **A buffer pool that is not this market's gets nothing and cannot be verified.** The pool's address says only the market's key and the waits, and a key can be used again: first for a market on another dex, or for an older one on ours.
   `Activate` (911) and `Distribute` compare dex, Core, coin, market key and market number (`LauncherVerify.bufOurs_ok`, rows `FP` of `e2e/litesvm/foreignpool.ts`). The Launcher 94a559c2 did not: with it such a market could be verified, and its buffer's part was lost.
   **A market whose buffer ever got money can be resolved but not closed** (Core wants an empty buffer, 119): the creator does not get the rent of the market account back. Anybody can do that to him with a gift of $0.000001, also when no pool was made, and also after the market is resolved.
   **The market's status does not matter**: also a resolved market pays the buffer's part to those who have a stake (`e2e/litesvm/bufferend.ts`, BE1), except in a config that keeps that part for them instead and pays it by `Leave` (`market-end.md`). Up to and including the Launcher 3d3419e8 it did not, and
   whoever resolved a market before its fees were paid out sent the stakers' part to the creator; he could do both in one transaction. It needs a Core that takes money into the buffer of a resolved market.
8. **Anyone may call `Distribute`, and it pays all shares or none.** A stranger can pay for it; the destination accounts are checked, so the caller
   chooses the time, not the recipients. If one destination or the buffer deposit is refused, the fees stay in the market until a later call succeeds.
   Whoever has a share of the insurance pool at that moment gets a part of it.
   **The insurance pool has waiting times**: InitLauncher and LaunchMarket refuse fewer than 150 slots from the last deposit and fewer than 1,500 slots from the
   request to the exit (907); on devnet the plan is 4,500, 18 to 30 minutes, by how fast the network makes slots. So nobody is in it for one transaction (rows `PW1`, `PW2`, `PW8`, `PW9` of `e2e/litesvm/poolwaits.ts`).
   What the waits do not stop:
   (a) somebody deposits while fees wait, calls `Distribute`, requests at once and leaves after the wait with his part of those fees; meanwhile a loss would hit him too.
   The less often `Distribute` is called, the more there is to take.
   (b) A request does not expire. Whoever has waited it out can leave at any moment, also just before a loss that he sees coming. While he waits, his payout is
   capped at what the shares were worth when he asked, with their part of all the fees that waited then and not only of the buffer's 16 %; what comes in later is paid to him only up to that (`e2e/litesvm/bufferend.ts`, BE4), until the market is resolved: then everybody gets their shares' part (BE5; in Toly's pool program the limit still counts, ask again). The rest goes to those who stay. If nobody stays and he leaves while the market still runs, it belongs to nobody, for good, and one share is then so dear
   that the pool earns nothing until somebody has put in about as much as was left behind. A deposit that stays prevents it (row `PW7.the-rest-has-an-owner`). For the devnet launch we put $1 of ours into each new pool; no program does it, so look whether a
   pool has it.
   (c) Markets made by a Launcher from before this rule keep their pool without waits.
   **What a crash costs the insurance pool** (measured on markets of users' tokens, rows `CRASH` of `e2e/litesvm/poolloss.ts`). It pays for accounts that went broke before somebody closed them. Somebody can trade with himself in Core at the late mark and let the losing side go
   broke, again and again while the mark follows the price. A fall of 95 %, 20,000 contracts, 5,000 in the insurance pool: closed one crank late it has 4,558 left, three late 4,116, ten late 2,754. In a closed dex
   (every market of a user that is made now) there are no such wallets; what happens there is in `docs/closed-dex.md`.
   So the money there depends on a keeper that closes broke accounts within seconds. We mean to run one; nothing on chain makes sure of it.
   BufferTranche needs a pool without waits, so it does not work with this Launcher; it is not part of the devnet launch, and neither is PositionCustody.
   An earlier BufferTranche with a known fault is on devnet: do not use it.

## What "verified" means

9. **Verified is a checked state at one moment, not a promise about the future.** `Activate` sets it after the oracle, mark, identity and buffer
   pool checks. `Unverify` (a feed that was retired, or whose owner, format or id changed) and `UnverifyMark` (market identity, mark or distance to the source) are
   permissionless and clear it; until someone calls them the record can still say verified (theorems `unverify_*`, `verified_now_*`). A halted relay
   cannot be activated (913; rows `RH1` of `e2e/litesvm/launcher.ts`). **A label from before stays**: a market that the Launcher 94a559c2 verified with somebody else's buffer pool (point 7) is still verified
   after the upgrade. `Activate` answers 915, neither of the two clears it for that reason, and `isOurMarket` does not look at the pool; ask `isOurBufferPool`. Its buffer gets nothing from fees any more.
   On 26 Dec 2026 none of the 33 verified markets on devnet was such a market; the look is repeated at the upgrade. **Pyth markets only:** when Pyth's account no longer says "fully verified", neither of the two clears the
   record; it stays until the mark is too old (found by an audit on 25 Dec 2026; the launch has no Pyth markets for the public). A reader that
   needs the current state should use the client's `isOurMarket`, not the stored flag alone. The Launcher's `verifiedNow` rule is
   not an instruction: no transaction runs it. BufferTranche has its own copy, for FeedRelay markets only, and that copy does not look at the
   registry, so it does not see a retired feed.
10. **The Launcher checks the feed, not the price.** It accepts a Pyth push feed that the protocol owner registered, from an allow-listed owner
    program, fresh and within the confidence limits in `CANON_*`. It does not judge whether a publisher's price is right. Chainlink and Switchboard
    feeds are refused (`notPinnable`, 1131).
11. **The protocol owner has powers.** One key (`protocolOwner`, set at `InitLauncher` by the upgrade authority) signs `RegisterFeed`, `RetireFeed`
    and `RefreshFeed`. A retired feed can make markets that use it unverifiable; `RefreshFeed` puts it back in use. A FeedRelay market is only
    verified if this key is also the relay's guardian, and a guardian can halt the relay: no new price until it is lifted. Where the key is also the
    relay's registrar it can retire a source for good. Under a verified FeedRelay market the owner can therefore stop the price,
    and once it is older than `maxStaleness` anybody can end the market at that old price.

## What is proved and what is tested

12. **Theorems cover models.** A theorem tagged MODEL-LEVEL names no function a handler reaches. The handlers are tested by
    `e2e/litesvm/launcher.ts` beside the real Core, OracleAdapter, InsuranceModule and FeedRelay, not proved one by one.
13. **The older suites do not describe this program.** The `e2e/launcher-*-e2e.ts` suites were written for the earlier Core and layout.
    `e2e/litesvm/launcher.ts` takes over their money and authority rows, not every row.
14. **Only the newest checks have a current mutation result**: the waits and the payout into the pool (`pw_*` in `e2e/rw/mutants.py`; the results are not kept in the repository). `ci/launcher-mutants.tsv` was made for an
    earlier `Launcher.lean` (the hash in its first line differs), and the CI of this tree does not run `ci/check-launcher-mutants.sh`. Its counts say nothing about this program.
