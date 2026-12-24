# Launcher: known limits (for users)

Applies to the Launcher program (`Companions/Launcher.lean`, hash of `launcher.so` in `ci/rw-elfs.sha256`, client `client/launcher.ts`). Written
for the add-on product-safety checklist (PROD-052, item 6). Each line says what the Launcher does not do, or does only under a stated condition.
It lists limits; the claims the Launcher does make are the theorem statements. The header comment
of `Companions/Launcher.lean` still describes the build for the earlier Core (its pin, hash file and mutant counts); limits 13 and 14 apply instead.

## Where it runs

1. **Devnet only.** On the devnet stack of 24 Dec 2026 the Launcher is `AcJrdUVAEEvxg7StF7LvyWf6ALH2wY7kKf7vkxR2T5Rt`. It is not deployed on mainnet.
2. **Core is not changed by the Launcher.** The Launcher is a companion over the rewritten Core, `dcccrypto/percolator-lean` at `81cc0621` (Toly's
   `78333d06` with one change: an unpaid gain counts 0 towards initial margin). A market the Launcher created follows Core's rules for trading,
   takeover, settlement and resolution; the Launcher's checks apply at its own instructions.
3. **The program is upgradeable.** The devnet program has an upgrade authority, which can replace the file. `ci/rw-elfs.sha256` is the build of this
   repository; anyone who relies on it must compare the on-chain bytes (`solana program dump`, then `shasum -a 256`).

## What the Launcher moves

4. **What `Distribute` pays out is Core's `rewardAccrued`, which can be more than trade fees.** `Distribute` claims all of it (`ClaimReward`,
   signed by the split PDA) and splits it into the protocol, buffer and creator shares. The buffer share is deposited into the market's buffer in
   the same instruction. Core credits `rewardAccrued` in two ways.
   (a) Trade fees: a trader pays on the contracts he opens or takes over from the other side; closing and handing over are free. The fee of a
   takeover (liquidation) goes to the taker, not to `rewardAccrued`.
   (b) In a RESOLVED market, once no unpaid gain is left (`totalPosPnl == 0`), the dust of the pool and the whole insurance go to `rewardAccrued`,
   because a Launcher market has no `insuranceAuth`. Insurance that anyone deposited into such a market and that is left at that point is split too.
   The buffer does not move this way: a Launcher market's `bufferAuth` is its buffer pool.
   Traders' collateral and open positions never pass through the Launcher.
5. **The split uses floor division.** The protocol and buffer shares are floored; the creator receives the remainder (`planCreator`, theorems
   `plan_conserves`, `plan_creator_independent`). A creator's share is therefore not exactly the percentage shown when the amount is small.
6. **No longer applies** (the LP share). There is no LP share, LP bucket or `BindVault`; the bytes that held them are reserved and zero.
7. **The buffer share can go to the protocol owner.** When the market's status is neither ACTIVE nor WINDDOWN, the buffer share is paid to the
   protocol owner (`planProtocol`).
8. **Anyone may call `Distribute`, and it pays all shares or none.** A stranger can pay for it; the destination accounts are checked, so the caller
   chooses the time, not the recipients. If one destination or the buffer deposit is refused, the fees stay in the market until a later call succeeds.
   Whoever has money in the buffer pool at that moment gets the buffer share. When the cfg gives buffer pools no waiting times (cooldown 0 and delay
   0, as on the devnet stack of 24 Dec 2026), a stranger can deposit, call `Distribute` and withdraw in one transaction, and take most of it
   (BufferTranche limit 16). With a waiting time the withdrawal is refused (505), but BufferTranche then refuses the pool.

## What "verified" means

9. **Verified is a checked state at one moment, not a promise about the future.** `Activate` sets it after the oracle, mark, identity and buffer
   pool checks. `Unverify` (a feed that was retired, or whose owner, format or id changed) and `UnverifyMark` (market identity, mark or distance to the source) are
   permissionless and clear it; until someone calls them the record can still say verified (theorems `unverify_*`, `verified_now_*`). A reader that
   needs the current state should use the client's `isOurMarket`, not the stored flag alone. The Launcher's `verifiedNow` rule is
   not an instruction: no transaction runs it. BufferTranche has its own copy, for FeedRelay markets only, and that copy does not look at the
   registry, so it does not see a retired feed.
10. **The Launcher checks the feed, not the price.** It accepts a Pyth push feed that the protocol owner registered, from an allow-listed owner
    program, fresh and within the confidence limits in `CANON_*`. It does not judge whether a publisher's price is right. Chainlink and Switchboard
    feeds are refused (`notPinnable`, 1131).
11. **The protocol owner has powers.** One key (`protocolOwner`, set at `InitLauncher` by the upgrade authority) signs `RegisterFeed`, `RetireFeed`
    and `RefreshFeed`. A retired feed can make markets that use it unverifiable; `RefreshFeed` puts it back in use. A FeedRelay market is only
    verified if this key is also the relay's guardian, and a guardian can halt the relay: no new price until it is lifted. Where the key is also the
    relay's registrar it can retire a source for good. Under a verified FeedRelay market the owner can therefore stop the price.

## What is proved and what is tested

12. **Theorems cover models.** A theorem tagged MODEL-LEVEL names no function a handler reaches. The handlers are tested by
    `e2e/litesvm/launcher.ts` beside the real Core, OracleAdapter, InsuranceModule and FeedRelay, not proved one by one.
13. **The older suites do not describe this program.** The `e2e/launcher-*-e2e.ts` suites were written for the earlier Core and layout.
    `e2e/litesvm/launcher.ts` takes over their money and authority rows, not every row.
14. **There is no current mutation result.** `ci/launcher-mutants.tsv` was made for an earlier `Launcher.lean` (the hash in its first line differs),
    and the CI of this tree does not run `ci/check-launcher-mutants.sh`. Its counts say nothing about this program.
