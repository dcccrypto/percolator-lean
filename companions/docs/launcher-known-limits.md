# Launcher: known limits (for users)

Applies to the Launcher program (`Companions/Launcher.lean`, ELF `ci/elf-hashes.txt`, client `client/launcher.ts`). Written for the add-on
product-safety checklist (PROD-052, item 6). Each line says what the Launcher does not do, or does only under a stated condition, and where to
check it. It lists limits; the claims the Launcher does make are the theorem statements and the header of `Companions/Launcher.lean`.

## Where it runs

1. **Devnet only.** The Launcher is deployed on devnet (`H6i59rTwGHj4sSWnSar18K79X2ag5xhD5o6Q9X2sS7bN`). It is not deployed on mainnet.
2. **Core is Toly's, unmodified.** The Launcher is a companion over Core at pin `a653dcf`. It does not change a Core rule. A market the Launcher
   created follows Core's rules for trading, liquidation, settlement and resolution; the Launcher's checks apply at the instructions listed below.
3. **The program is upgradeable.** The devnet program is owned by the upgradeable loader and has an upgrade authority, which can replace the ELF.
   The certified hash in `ci/elf-hashes.txt` is the build of this repository; on-chain bytes must be compared with it by anyone who relies on it
   (`solana program dump`, then `shasum -a 256`).

## What the Launcher moves

4. **What `Distribute` pays out is Core's `rewardAccrued`, which is more than trade fees.** `Distribute` claims the market's `rewardAccrued`
   from Core (`ClaimReward`, signed by the split PDA) and pays it out in the same instruction. Core credits `rewardAccrued` with the market's
   trade-fee share and also, because the Launcher sets `insuranceAuth` to zero, with the market's `realizedPool` dust once no position has
   positive PnL and, after the market is RESOLVED, with the market's whole `Market.insurance` (Core `sweepResolvedDust`, a653dcf
   Percolator/Core/Kernels.lean:120-145). Core's `DepositInsurance` is permissionless, so insurance someone deposited into a Launcher market
   is split by `Distribute` once the market resolves. Trading collateral and open positions never pass through the Launcher.
   Every split PDA is the canonical program address of `["lspl", record]` (checked at `LaunchMarket`, theorems `verifySplitPda_ok`,
   `verifyCanonicalPda2_offCurve` in `Companions/LauncherVerify.lean`), so the Launcher can always sign `ClaimReward` for it.
5. **The split uses floor division.** Protocol, buffer and LP shares are floored; the creator receives the remainder (`planCreator`, theorems
   `plan_conserves`, `plan_creator_independent`). A creator's share is therefore not exactly the percentage shown when the amount is small.
6. **The LP share is paid out over time.** While the LP bucket is larger than `lpDripSlots`, one `Distribute` pays at most 1/8 of it
   (`lpDripSlots` is at least 8 x `minLpLockup`: row `L0.drip-below-8-lockups`; theorem `plan_drip_capped`). When the bucket is at most
   the number `lpDripSlots` (the bucket in base units compared with the slot count: default 9,000, at most 216,000), one `Distribute` pays the whole bucket (`dripPay`, theorem `plan_dust_drains`).
   The part not paid stays in Core's `rewardAccrued` until a later `Distribute`; the instruction
   fails (`birthMismatch`) unless `rewardAccrued` after the claims equals the amount it records as held.
7. **Some shares go to the protocol owner.** When the market's status is neither ACTIVE nor WINDDOWN, the buffer share is paid to the protocol
   owner; the LP share also goes to the protocol owner unless the bound LP vault holds live shares (`planProtocol`, `planLpProto`, `toProto`).
8. **Anyone may call `Distribute`.** A stranger can pay for it (row `D2`); the destination accounts are checked (rows `D1`),
    so the caller chooses the time, not the recipients.

## What "verified" means

9. **Verified is a checked state at one moment, not a promise about the future.** `Activate` sets it after the oracle, mark and identity checks.
   `Unverify` (feed no longer registered or readable) and `UnverifyMark` (mark off the feed band) are permissionless and clear it; until someone
   calls them the record can still say verified (theorems `unverify_*`, `verified_now_*`). A reader that needs the current state should use the
   client's `isOurMarket` and the on-chain `verifiedNow` rule, not the stored flag alone.
10. **The Launcher checks the feed, not the price.** It accepts a Pyth V2 push feed that the protocol owner registered, from an allow-listed
    owner program, fresh and within the confidence limits in `CANON_*`. It does not judge whether a publisher's price is right.
    Chainlink and Switchboard feeds are refused for pinning (`notPinnable`, 1131).
11. **The protocol owner has powers.** One key (`protocolOwner`, set by the upgrade authority at `InitLauncher`) signs `RegisterFeed`,
    `RetireFeed` and `BindVault`. A retired feed can make markets that use it unverifiable.

## What is proved and what is tested

12. **Theorems cover models.** A theorem tagged MODEL-LEVEL names no function a handler reaches. The handlers are checked by the end-to-end
    suites on a local simnet with the live mainnet feature set, and by the automatic mutant set (`ci/launcher-mutants.tsv`), not by a proof
    of each handler.
13. **Tests that do not run everywhere.** Row `P0` of `e2e/launcher-findings4-e2e.ts` reads the live devnet Pyth feeds and fails when Pyth's devnet
    ETH feed is stale (disclosed in the summary header). The BufferTranche suites that call `Launcher.verifiedNow` run in the BufferTranche
    lane, not here. The relay class (class 1) close-and-re-create has native cases and no e2e row.
14. **The mutant set covers the program, not the client.** `ci/launcher-mutants.tsv` has one row per `SolanaM.require`, per call of a guard
    helper (`check*`, `verify*`, `require*` returning `SolanaM Unit`, and `regDupLoop`) and per `if` (also the dependent `if h :`) of the Lean
    program, as `ci/gen_launcher_mutants.py` finds them; the TypeScript client has its own mutants (`ci/check-launcher-client-mutants.sh`). CI
    regenerates the site list, rebuilds a sample of the mutants and checks the table; the end-to-end kills (`e2e/out/launcher-mutants-summary.txt`)
    were run on a local simnet, not in CI. 52 of the 632 mutants are argued equivalent in writing (`ci/launcher-mutants-equivalent.tsv`, 43) or
    build a byte-identical ELF (9); those arguments rest on reading the code and Core's behaviour, not on a test.
