updated: 2026-12-23 (user limits re-checked sentence by sentence against FR and the pinned Core); 2026-12-21 (r19: parser-based prose lock; Core-behaviour sentences re-audited, premium-decay and Kernels line-offset sentences corrected; r17: two independent statement audits of this file at 6d01bec8, audit/SPEC-AUDIT-A.md and -B.md of lane addon-feedrelay-pass; every non-TRUE item fixed or deleted; the per-row test table replaced by pointers to the rows' own assertions)

> **On the rewritten Core (24 Dec 2026, devnet stack of 27 Dec).** The text below was written for the old Core; line numbers `SO:`, `OA:`, `EO:` name old files. What differs:
> Core Op 4 is `Percolator/Core/Impl/NewPrice.lean`. Half of the largest step, in the slot right after the last price, is `maxMoveBps >>> 1` (5 bps gives 2, so take an even value).
> A market has no price when it is created: the first crank gives it, from the next slot on, and the relay refuses a first price below 10,000 (one cent, error 973).
> The helpers of the old `OracleAdapter` (feed reads, EWMA, step, `wholeFunding`) are in `Companions/OldOracle.lean`. Every record a caller supplies must hold lamports (`requireFunded`).
> `funding-known-limits.md` is not in this branch yet. Tests: `companions/e2e/litesvm/{crankmath,feedrelay,funding,launcher}.ts`.
# Spec: FeedRelay (`Companions/FeedRelay.lean`): halt bit + long-tail spot source for Toly's OracleAdapter

Sources cited (all line numbers at these pins):
- FR = `Companions/FeedRelay.lean` of this repository.
- Toly's Lean stack is aeyakovenko/percolator-lean at d8dee78 (the e2e loads its ELFs, hash-gated) and a653dcf (the CI build pin, `.github/actions/setup-pin`); the two give the same text at every SO / TL / Ly / OA / EO / OAM / PV line cited here, and K line numbers are those of d8dee78 (from about K:500 on, a653dcf's `Kernels.lean` is one line higher: its line N+1 is d8dee78's line N; the two files also differ around K:490-500 (the ADL close rule), which no line cited here covers). SO = `Percolator/Core/SimpleOps.lean`, K = `Percolator/Core/Kernels.lean`, TL = `Percolator/Core/TradeAndLiqOps.lean`, Ly = `Percolator/Layout.lean`, OA = `Percolator/OracleAdapter.lean`, EO = `Percolator/EwmaOracle.lean`, OAM = `Percolator/OracleAmmMatcher.lean`, PV = `Percolator/PercolatorVault.lean` of that repository.
- The `Percolator/` tree at the root of this repository is a different, older Core (its Op 4 refuses `fundE6 ≠ 0` in every branch, `Percolator/Program.lean:1009, 1028, 1043`, so a mode-1 crank that sends nonzero funding fails against it); nothing in this spec refers to it.

Copy patterns from:
- OracleAdapter (OA): Custom feed format, `parseOracleFeed`, crank.
- EwmaOracle (EO): config-keyed PDA, sha256 verify (EO:174-196).
Mode 0 smoothing is **Toly's**: the OracleAdapter's own EWMA (`AdpOff.ewmaAlphaBps@288`, `ewmaMaxDevBps@304`; theorems `ewmaBlendNat_bounds` OA:236, `ewma_ratio_crank_within_clamp` OA:280) when the adapter is initialised with `ewmaAlphaBps > 0` (alpha 0 passes the price through; FeedRelay does not check the adapter's terms), plus Core's per-update clamp (SO:211-215). Mode 1 (premium funding, below) has math of its own: `smoothSource` (an outlier clamp around the previous EWMA, then Toly's `ewmaBlendU64`), `avgPremU64` (the premium averaged over the gap) and `pricePlanU` (the reserve plan that moves the target).

## Purpose
1. **Pause / reduce-only / forced retire** for launcher markets (PRODUCT §3).
   - The guardian sets `halt = 1`. Mode 0: Push writes nothing; once the FEED is older than the adapter's `maxFeedAge`, a non-hybrid adapter's crank fails stale (OA:421-424; a hybrid after-hours adapter instead carries its EWMA mark for up to the market's `maxStaleness`, OA:698-719, 812-818). Mode 1 (the launcher relay class): Crank fails `halted` 961 (FR:2511). In mode 1, and in mode 0 with a non-hybrid adapter, no Op 4 lands, so the Core mark ages (after market creation, SO:123, only Op 4 writes `lastOracleSlot`, SO:258). A hybrid after-hours adapter still lands Op 4 with its carried EWMA mark (OA:812-818, 858) within the same `maxStaleness` horizon, so halting does not stop its Core mark from being refreshed there; the launcher's `Activate` refuses Custom feeds (`Launcher.lean:2176-2178`), so it activates no mode 0 market.
   - Once the mark is older than `maxStaleness`, an ACTIVE market refuses opens (K:952-955), liquidations (TL:203-205) and hand-offs (K:1066-1067), but Core's trade mode 1 (a reduce agreed between a long and a short) still works (K:1018-1022): reduce-only. Before that all of them continue at the ageing mark.
   - After `maxStaleness` anyone may wind the market down (Op 14, SO:272-284).
2. **Long-tail price source**: re-publish the price of a registered Pyth push feed into a Custom FEED that Toly's adapter consumes (mode 0), or use it as the market's oracle authority with premium funding (mode 1, below). Pyth push feeds are the only source type the relay accepts (Chainlink and Switchboard are refused with `notPinnable` 981).

## Known limits (for users)
Each line restates a fact from the section it names; nothing here is a new claim. Statements about Toly's programs are about the versions pinned at the top of this file. A crank "lands" when it updates the Core market; a held crank succeeds without updating it.
- **Sources.** The relay accepts Pyth push feeds and, for markets of users, feeds of our own pushers (next section); Chainlink and Switchboard are refused (`notPinnable` 981) and DEX spot sources are not implemented (§Purpose, §Not implemented).
- **Liquidity.** A FeedRelay market, mode 0 or mode 1, gets no liquidity from a Toly Earn vault that uses Toly's AMM matcher, and a mode 1 market cannot use that AMM. An Earn vault set up with another matcher program is not covered by this statement (§Known conflict, §Conflict with Toly's AMM liquidity).
- **Upgrade trust.** An upgrade of FeedRelay can change what it writes, so the program must be frozen or timelocked before it serves a market that holds real funds (§Custom money logic not covered by Toly's proofs, K4).
- **Halt, or a price source that stops (mode 1).** While the guardian halts the relay, or the source is stale, too wide in confidence or retired, or no crank lands for any other reason, an active market gets no new price and its mark ages. Opens and liquidations continue at that ageing mark until it is older than the market's `maxStaleness`. Past that both are refused until a crank lands again, and anyone can start a wind-down. A wind-down is final for that market, even if the halt is lifted or the source comes back (§Purpose).
- **Halt, or a price source that stops (mode 0).** Only pushes stop at once. The adapter's cranks can still update the mark from the last pushed price until that push is older than the adapter's `maxFeedAge`; a hybrid after-hours adapter can go on using its carried EWMA for up to the market's `maxStaleness` after the last new push it used. From the last crank that lands, the mark ages as in mode 1 (§Purpose).
- **Price lag.** The market price can trail the source, and Core's per-update move limit is not the only reason. The source price may itself be up to `maxSourceAge` seconds old, price smoothing (EWMA alpha; in mode 0 the adapter's) adds delay, and in mode 1 the funding reserve and the hold gate can add more. Example, computed for mode 1 with one crank per slot, open positions, a 100 bps move limit, zero funding rate and a 5% source step: the mark is within 10 bp of the source after 10 slots (rise) or 11 (fall) with smoothing off (alpha 0) or at alpha 5000, and after 385 or 395 slots at alpha 100. `InitRelay` accepts any alpha up to 10000; the launcher's `Activate` requires 0 or at least 5000. No bound on the lag is claimed outside the premises of the listed theorems (§Crank: funding carry, hold gate and price lag, §Named-row facts and what is not claimed).
- **Very low prices.** While positions are open, an update cannot move the mark if the move limit rounds down to 0 price units. Falling with positions open, a mark can only stop at the first such price, one unit below the smallest price with a full step (`(mark + 1) * maxMoveBps ≥ 10⁴`; `AbstractCensorshipBounds.stuck_price_is_first_below`). There, if the source is elsewhere, the crank fails with 104 and the price goes stale, so after `maxStaleness` anyone can start the wind-down and the holders can leave (upstream issue #405; before that fix the frozen mark counted as fresh for ever). At a lower mark the positions were opened on a price that could not move, for example after an empty market followed the source down: the crank confirms the mark as before the fix, because a refusal would let one dust position end an empty market. An outsider can still do that to an empty market in two ways: with a tiny position opened at exactly the first such price, or with one opened at any working price before the source falls below it, because the mark then walks down and stops there (`stuck_mark_5_dust_before_the_fall`). Where the half step is 0 (any mark below `2 * 10⁴ / maxMoveBps`) a crank one slot after an update holds, so a keeper needs a gap of at most `maxStaleness - 1` slots: at exactly `maxStaleness`, one outsider crank in the slot before turns the keeper's crank into a hold and the market goes stale. The hold gate does the same at any price when the source is close to the mark (measured at 4,000 units with the source 1 or 2 units away and at $1 and $100 with it 3 bp away) (`core_stuck_mark_refusal.rs`, table in `deploy/backports/ours-405/README.md`). At 100 bps that first price is 99 units ($0.000099); under 200 units an update in the slot right after the previous one cannot move the mark (§Crank: funding carry, hold gate and price lag).
- **Funding (mode 1).** A crank that lands sends at most Core's funding cap for that update, which is 0 when the price step uses the whole move limit. The relay carries the rest up to a limit and drops what is beyond it; dropped units are not counted on chain. The first crank that lands after a gap accrues funding for the whole gap, up to 720,000 slots, and charges it to whoever holds positions then. In mode 0 the relay sends no funding; the adapter applies its own (§Lean design, §Crank: funding carry, hold gate and price lag).
- **Unpaid funding (mode 1).** Funding still owed (the carry) is stored in the relay, not in the market. It is paid only by later cranks that land on an active market with open positions and funding on, and it is charged to whoever holds positions then, not to those who held them when it accrued. A crank that lands while the market is empty or has funding off sets it to 0. A market that has left active pays no more of it, but the relay keeps it (next line; §Lean design).
- **Re-created market (mode 1).** The relay knows its market by the Core market key, `marketId` and `oracleAuth`, and Core counts ids per Dex. Once a market is resolved and closed, whoever holds its keypair can create a new one at the same key on another Dex, with the same id and `oracleAuth` and other terms. The relay serves it like the old one and still holds the old carry and the old smoothed price. If no crank lands while the new market is empty (anyone can send one), one side of its positions is charged the old carry and the other side, which can include the keypair holder, is credited. Per unit of position the charge is at most Core's funding cap for the first crank that lands, plus the relay's carry limit there (under 1.1% of the mark for any terms Core accepts), plus one price unit. With smoothing on, the first prices are also blended with the old smoothed price (§Lean design).
- **Registrar trust.** The registrar named in the relay root decides which Pyth push accounts can be sources, and the relay does not stop it from registering a hostile feed. It can also retire a source at any time, and no instruction undoes that: every relay that uses the source then refuses `Push` and, on an active market, `Crank` (§Source identity, §Instructions).
- **Core.** What Core does with an accepted funding amount is Core's code and is not examined here (§Custom money logic not covered by Toly's proofs (funding)).
- **Evidence.** The end-to-end runs that CI checks (main, long and atk) used a local simnet with the mainnet feature set recorded in this repository; they are not runs on mainnet (§Tests).

## Source type 4: a pusher feed (markets of users)
For tokens without a Pyth feed. The source is a feed of our PushFeed program (`docs/pushfeed-spec.md`), mode 1 only. It has no entry in the root's
list: the relay accepts it because of what it is.
- **What is accepted** (`InitRelay`). The feed belongs to the program and the pusher set that the registrar named with op 7 `SetPush` (else 976 /
  978), and it has a price (973). The cfg keeps program, set and feed key; a later `SetPush` does not move an existing market.
- **Fixed terms** (982, also from the RiskController when it makes the pool). The market: `maxMoveBps` exactly 90, initial margin at least 20 %, maintenance margin exactly 10 %, liquidation fee at most 1 %, `maxStaleness` 1,500 to
  9,000 slots, the least margin (`minMm`) at most 1,000 atoms ($0.001). Funding: none, or no base rate, at most 5 bps in 8 hours,
  and a premium with a decay of 1 to 3,600 slots. The relay: no smoothing, `maxSourceAge` 150 slots, `maxConfBps` 200, `multBps` at most 20,000. The
  guardian is the root's registrar: a creator who could halt could freeze a falling price and end the market at the old one.
- **The marker.** `maxMoveBps` 90 tells RiskController that an order needs `FeedCheck`. So a market on a Pyth feed cannot have it (982).
- **The cap** (983). The market's `maxOi` at the price of now is inside the feed's `capUsd`, which only the feed's admin raises, after a day.
- **Crank.** It moves the mark, while there are positions towards the price that the pushers agree on, in an empty market towards the feed's *limited* price but never past the agreed one (`aimU`), and only while the pushers' own price is there, at most `maxSourceAge` slots old and
  inside `maxConfBps`. One function decides that (`pushState`), and the RiskController closes seats by the same one. The age counts slots and seconds. All else (halt, funding, Core's move limit per slot) is as with a Pyth feed.
- **The mark waits for a pool at its stop.** Once the market has had positions (byte 273 of the cfg, written by the first `Crank` that finds some), `Crank` takes two accounts more behind the root: the pool's config and its portfolio (read only). The config must belong to the controller that the root names and to this market (key, dex and number: a creator can make a second
  market with the same key), and the portfolio must be the one that it names; else 984. If the pool holds fewer contracts than at the controller's last look (`wasCut`: somebody closed a broke seat in Core), or is at its stop, holds at least one contract and would lose by the step, the step is towards the mark itself, so the mark stays, and the log has event 129. Such a `Crank` holds like any other hold (event 127, only the average of the premium is written) until `holdDt` slots after the last one that landed; then one lands, with the funding (`docs/pool-orders.md`, "Whoever can move the price").
- **The mark's own speed.** Only a new agreement of the pushers (the feed's `aggCount` is another than at the last payment, `paceAgg`) pays for a move: a 1500th for each slot since the crank that paid last (`paceSlot`), 25 slots at most, once. So in any time the mark is paid for no more slots than went by, and 25 (`window_pays`). While the mark is on its way the rest stays (`paceLeft`), 25 slots' worth at most in all; when it has arrived it is lost. While the mark waits nothing of this is written, and every `Crank` holds until `holdDt` slots after the last one that landed (`wait_takes_no_slot` proves it for the gate function; that `handleCrank` gives it `holdDt` is tested, not proved): Core takes one update a slot, and the `Crank` after the closes needs it. Funding of that time is charged by the first `Crank` that lands, at the rate that holds then: a trade just before it can raise the rate for the whole wait, up to the market's limit (0.055 % of a position after 3,900 slots at the highest limit, 100; found: $0.16 on $2,000, and the trade cost $89). The first two words are those of mode 0's `lastPushSlot` and `pushCount`; `paceAgg` is 4 bytes at 276 that were never used. An empty market jumps to the feed as before.
- **The market's dex** stands in bytes 40 to 72 of the cfg (mode 0 keeps its feed there). `InitRelay` writes it and `Crank` compares it (969): the terms were looked at for the market on that dex. Zero in a cfg from before: not compared.
- **Never verified.** `Launcher.Activate` and LongTailVault still accept Pyth sources only.
- Below, "Pyth push feeds only" is about `RegisterSource` and mode 0.

| op | name | accounts | data | effect |
|---|---|---|---|---|
| 7 | SetPush | root(W), registrar(S) | `[7, pad×7, pushProg, pushSet]` | names the program and the set for new relays; both zero = none. They sit in the root fields that were called `ownerChainlink` and `ownerSwitchboard` and that nothing used |
| 8 | SetControl | root(W), registrar(S) | `[8, pad×7, program]` | names our RiskController, **once**: a second call is refused (975), the zero key too (963). Before it `InitRelay` on a pusher feed answers 976, and `Crank` with positions 984. It stands behind the last entry (offset 9,872) |

Tests: `e2e/rw/usermarket.ts`, `ci/check-identity-native.lean`, mutants `um_*` in `e2e/rw/mutants.py`.

## Accounts / PDAs
- `RelayCfg` (client pre-created, signs init, magic "FRLY"):
  - `percProg` (mode 1: `Crank` requires the passed Core program to equal it, `progMismatch` 960, and to own the market; otherwise info);
  - `feed` (FEED account key);
  - `version` 3 (Push / SetHalt / Crank refuse any other version with `cfgMismatch` 968);
  - `sourceType` (1 Pyth V2 only: InitRelay refuses 2 Chainlink and 3 Switchboard with `notPinnable` 981);
  - `rootIdx` u8 @346 (the source's entry in the relay root, below);
  - `sourceAccount`, `sourceOwner`, `sourceFeedId`, `maxSourceAge`, `maxConfBps`;
  - `guardian` (any nonzero key at InitRelay; the launcher relay class requires `protocolOwner`, LongTailVault requires `root.oracleGuardian`; production convention: a Squads vault PDA);
  - `halt` u8; `lastPushSlot`.
- `Feed` (32 B, **Toly's Custom layout**, owned by FeedRelay; client pre-created, signs init): `magic "FEED" (0x44454546)@0`, `price u64@8`, `conf u64@16`, `publishSlot u64@24` (OA:38, OA:96-101). The adapter pins `feedAccount` and `feedOwner` at its init (AdpOff 72, 128).
- `RelayRoot`: THE canonical PDA `["frrt"]` of the relay program, 10,048 B, magic "FRRT", created by the program itself in `InitRoot` (one system CPI per call; an address that already holds lamports takes two calls: Allocate, then Assign). Header: `registrar`, `pythPushProg`, one allowed owner program per source type (`ownerPyth` is the only one in use; `ownerChainlink` / `ownerSwitchboard` stay in the layout, unused), `count`. Up to 55 entries of 176 B, the same layout as launcher v8 `FeedRegistry` entries: `feedAccount, feedOwner, feedId, ctl1, ctl2, feedType, status (1 live / 2 retired, final), shard, regSlot`.
- No other PDA authority is needed for mode 0: the relay writes its own account.

## Instructions
| op | name | accounts | data | effect |
|---|---|---|---|---|
| 0 | InitRelay | cfg(W,S), percProg, sourceAccount, guardian, feed(W,S) or market, root | source params (96 B, `rootIdx` u8 @88) | parameters fixed at init; the fields the handlers write later are `halt` (SetHalt), `lastPushSlot` and `pushCount` (Push), `ewmaPrice`, `ewmaTag`, `crankCount`, `fundCarry`, `carrySign` and `cumFundK` (Crank; K units, before this change whole price units); the source must be live root entry `rootIdx` (`checkSourceIdentity`); mode 0: feed magic set, price 0; mode 1: the market binding is written (market, PDA bump, EWMA terms, `multBps`, `minFundDt`) |
| 1 | Push | cfg(W), feed(W), sourceAccount, root | `[1]` | mode 0 only (`wrongMode` 970); permissionless; `require halt == 0`; `(p, c) = OracleAdapter.parseOracleFeed(source, ...)` (imported from `Percolator.OracleAdapter`, unmodified; OA:404-426 is its Custom branch, the Pyth branch starts at OA:428); `checkSourceIdentity`; `p > 0` (`badSource` 973) and `c` within `maxConfBps` (`wideConf` 965); write `price=p, conf=c, publishSlot=curSlot` |
| 2 | SetHalt | cfg(W), guardian(S) | `[2, halt u8]` | guardian only; sets `halt` to the data byte (0 or 1; `badParams` otherwise); writes no price |
| 3 | Crank | cfg(W), market(W), sourceAccount, relayPda, percProg, root; on a pusher feed with positions also the pool's config and portfolio | `[3]` | mode 1 (premium funding, below). Order (FR:2494-2535): account count, distinct and writable accounts, `checkCfg` (owner, size, magic, version 968), source type 981, mode, halted 961, program 960, market, PDA; any of these fails the crank. Then a market that is not ACTIVE is a hold (FR:2525-2528). On an ACTIVE market Toly's parser reads the source (`readSource`; its own errors, e.g. stale 300) and then `checkSourceIdentity` (975-978), `badSource` 973 and `wideConf` 965 run |
| 4 | InitRoot | root(W) = PDA ["frrt"], upgrade authority(S,W; pays the rent when it creates the account), systemProgram, relay program, its programData | `[4, pad×7, registrar, pythPushProg, ownerPyth, ownerChainlink, ownerSwitchboard]` | only the relay program's upgrade authority; creates the one root (an address that already holds lamports: Allocate in one call, then Assign in the next); final |
| 5 | RegisterSource | root(W), registrar(S), source | `[5, type, shard u16, bump]` | registrar only; Pyth push feeds only (`notPinnable` 981 for Chainlink / Switchboard), the launcher's `RegisterFeed` identity rule (below); each account at most once |
| 6 | RetireSource | root(W), registrar(S) | `[6, idx u8]` | registrar only; final; a relay on the entry refuses (`sourceRetired` 977) at its next Push, or Crank on an ACTIVE market, that passes the earlier checks (cfg, not halted, ...) and Toly's parser |

## Source identity [V: FeedRelay.lean]
- **What is pinned.** The cfg pins its source by root entry `rootIdx`: the exact account key, owner program, source type and Pyth feed id (`checkSourceIdentity`). Toly's `parseOracleFeed` (OA:410-411, 428-512) checks key, owner, format and freshness (for Pyth also the feed id, when the caller passes `pinFid`, which FR does when the cfg's feed id is nonzero; Pyth freshness is in seconds, the other types in slots); it does not check who controls the price. Who can write a registered account is not examined in this repository.
- **Rule (the launcher's `RegisterFeed` rule; entry layout identical, Launcher.lean:179-190).** Pyth push feeds only. The root's registrar registers exact accounts:
  - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard u16 LE, feed_id]` under `root.pythPushProg` (`verifyPushPda`). The entry keeps the feed id and shard; the relay cfg pins the same feed id.
  - The account's owner must be the root's `ownerPyth` (the launcher uses an allowlist; the relay pins one owner per type in the root).
  - Chainlink and Switchboard are refused at `RegisterSource` and at `InitRelay` (`notPinnable` 981), and at every Push / Crank (`relayAcceptsType`).
- **One rule, checked.** The CI job `feedrelay` runs `ci/check-identity-rule.sh` (step "Identity rule (kernel + live-call term check + native execution)") and `ci/check-identity-mutants.sh` (step "Identity-rule mutants are killed"). What they check is in `ci/check-identity-rule.lean` and `ci/check-identity-native.lean`.
- **Enforced on every use.** `InitRelay`, `Push` and `Crank` require the cfg's entry to list this exact account, owner, type and Pyth feed id (`notRegistered` 976), to be live (`sourceRetired` 977), and the account to keep the owner, the discriminator and the feed id it was registered with and a size of at least `PythOff.minSize` (`sourceDrift` 978). In `Push` and `Crank` Toly's parser reads the source first (`readSource`) and refuses with its own error (for example a stale source, 300) before this check; for a Pyth source with a nonzero cfg feed id it pins the same owner, key and feed id, so `ctlState` is defence in depth. A `Crank` reaches the source read only on an ACTIVE market (Instructions, op 3). A failure refuses the whole instruction; no write persists.
- **Root trust.** The root is the canonical `["frrt"]` PDA, created by the program, and `InitRoot` requires the upgrade authority's signature. `checkRoot` accepts an account only if it is owned by the program, is root-sized and has magic "FRRT". `handleRegisterSource` and `handleRetireSource` require the registrar's signature; `handleRegisterSource` writes an entry only at index `count`; `handleRetireSource` changes an entry's status only from 1 (live) to 2 (retired). `root_retired_final`, `root_entry_stable` and `root_unsigned_noop` are theorems about the model `RootM`; no lemma links `RootM` to the handlers. e2e `ID6.fake-root-refused` passes a program-owned, root-sized, never-initialised account as the root to `Push` and expects `badRoot` 975.
- **Consumers.** `Launcher.checkRelayOracle` requires the relay cfg version `RELAY_VERSION` (Launcher.lean:2396, `badRelay`) and `LongTailVault` requires it (LongTailVault.lean:911, `badRelayVer` 1124). The relay re-checks the type on every Push / Crank (`notPinnable` 981 before any parse) and refuses a cfg whose version is not `RELAY_VERSION` (3) with `cfgMismatch` 968.
- **Not covered.** A registrar that registers a hostile feed (the registrar is whatever `InitRoot` wrote into the root).
- **Not covered: who posts to a Pyth push feed.** `Push` and `Crank` read the price held by the registered account at the call (`readSource`, `maxSourceAge`); the relay does not choose among updates.
- **Capacity.** One root holds 55 entries for the program's life: retired entries are not reused. Adding a second root page needs a program upgrade; cfg byte 347 is free for a page index. Several markets can share one registered source.

## CPIs
- Mode 0: none. The market's oracleAuth is Toly's OracleAdapter PDA; its permissionless Crank (OA:752) reads our FEED and CPIs Core Op 4 (OA:728-746).
- Mode 1: `Crank` CPIs Core Op 4 (`cpiUpdateOracle`, signed by the relay PDA). `InitRoot` makes one system-program CPI per call.

## Invariants (halt gate)
- Model theorems, about the pure model `RelayModel` (no lemma links the model to the handlers): `push_halted_noop` (PH1), `push_writes_source` (PH2), `setHalt_preserves_feed` (PH3, PH4), `pushes_halted_noop`, `price_provenance` (PROV). Their signatures are in `Companions/FeedRelay.lean`.
- Code: `handlePush` requires `halt == 0` before it reads the source or writes anything; it writes `price` and `conf` from `readSource` (the output of `parseOracleFeed`) with no other transform, and `publishSlot = curSlot` (the slot of the push, not the source's own publish time; the adapter's freshness check therefore counts from the push, and the source may already be up to `maxSourceAge` old then); `handleSetHalt` writes only `cfg.halt` (and a log line).

## Tests
The tests are the e2e rows of `e2e/feedrelay-e2e.ts` (main), `e2e/feedrelay-longrun-e2e.ts` (long), `e2e/feedrelay-atk-r8-e2e.ts` (atk), `e2e/feedrelay-identity-e2e.ts` (id), `e2e/feedrelay-crankmath-e2e.ts` (cm), `e2e/feedrelay-extra-e2e.ts` (ex) and `e2e/feedrelay-guards-e2e.ts` (gd, guards) and the sim rows of `tests/FeedRelayFundingSim.lean`. Each row's assertion is its own source line, and each run prints `ok` or `FAIL` for each asserted row with the values it compared, and NOTE / INFO lines that assert nothing; this spec does not restate them. The committed GREEN e2e runs are listed in `ci/feedrelay-evidence.txt` (runs of main, long and atk; it lists no run of id, cm, ex or gd), and CI checks that each names the certified ELF, that every file it recorded inside this repo (the test file and the client mirror) equals the committed file, and that its run log shows the live mainnet feature set; the CLI helper files outside the repo are recorded but not checked (`ci/check-feedrelay-elf.sh`). CI runs the sim (`lake env lean --run tests/FeedRelayFundingSim.lean both`). Row ids named elsewhere in this spec (FR-NA1, FR-RB1, FR-I0, ...) are those rows.

## Dependencies
- Toly's OracleAdapter (unmodified). Its parser offsets and discriminators are used by `ctlState`; the controller offsets are CL owner@10 / writer@74 and SB authority@2056 / feed_hash@2120.
- Launcher `Activate` (relay class) and `FeedRegistry`: one identity rule, compared by `companions/ci/check-identity-rule.sh`.
- LongTailVault: pins the FeedRelay program and reads `FeedRelay.CfgOff`.
- A Pyth push-oracle program (`root.pythPushProg`), pinned at `InitRoot`.

## Known conflict [V]
- Toly's PercolatorVault prices a market through its matcher's context and rejects a Custom feed type there (PV:530, 583, 820). With Toly's OracleAmmMatcher as the vault's matcher no FeedRelay market (mode 0 or 1) gets Earn-vault liquidity; `InitVault` accepts any executable matcher program (PV:1128-1129, 1153), and what another matcher's context would allow is not examined here. OracleAmmMatcher pins `mkt.oracleAuth` to an OracleAdapter PDA (OAM:540-566) and accepts a Custom feed type (OAM:699): that excludes mode-1 markets (oracle authority = the relay PDA), not mode-0 markets.
- Default: FeedRelay is used for long-tail launcher markets with our own maker. Blue-chip markets use Pyth directly (no halt lever; gated by capital caps).

## Custom money logic not covered by Toly's proofs
- Mode 0: the halt gate and the choice of source account. The source is an exact account registered by the root's registrar.
- Mode 0 has no price math of its own: parsing is Toly's `parseOracleFeed`, smoothing the adapter's EWMA (when its alpha is above 0), bounds Core's clamp. Mode 1 has its own price math (see Premium funding).
- Price-trust note: an upgrade of FeedRelay can change what it writes, so it must be frozen or timelocked (K4).

## Not implemented
- DEX spot sources (Raydium / Orca pools): the relay accepts Pyth push feeds only.

## Premium funding: FundingRelay mode (mode 1) [V = verified at d8dee78]

Premium-based funding with a multiplier, a carry and a hold gate. Toly's Core (at the pins above) needs no change. Since the fix for percolator-lean#412 the release oracle_adapter also charges the trade premium (`premiumFunding`, multiplier 1, no carry); before, it charged a flat `fundingBpsPerStep` in the direction of the last price difference.

### What Core already gives [V]
- Op 4 `UpdateOracle` (SO:179-258): the market's birth-set `oracleAuth` signs `(newPrice u64@1, fundSign u8@9, fund u64@10)`. At d8dee78 `fund` is in whole price units (`fundE6`); at the release pin (`release-src/core-406-1223`, upstream issue #406) it is in K units, 1/10,000 price unit (`fundK`), and the relay computes in K units from the start and sends that amount as it is (`fundK`, FR:2426). The bullets below state the d8dee78 rule in price units; at the release pin the same rule holds in K units (`D` = 7.2e6 for the time term, the remaining budget times 10,000). The relay's cap is Core's own cap, not a rounding of it: `relay_cap_eq_core_cap`, `relay_fundK_le_core_cap` (FeedRelayVerify.lean).
- Core accepts `fundE6 <= fundCap`, where (SO:217-229):
  - `fundCap = min(maxFundDelta, maxAllowed - diff)`;
  - `maxFundDelta = ⌊oldPrice · maxFund8hBps·100 · min(dt, 10·72000) / (1e6 · 72000)⌋`, and 0 when `remBudget = maxAllowed - diff` is 0 (SO:226);
  - `maxAllowed = ⌊oldPrice · maxMoveBps / moveDen⌋`, where `moveDen` is 2e4 (half of the full step) when `dt == 1` and `maxMoveBps > 1`, else 1e4 (SO:212-214);
  - `diff = |newPrice - oldPrice|`.
- Core also requires (SO:209-229):
  - empty market (`oiL = oiS = rL = rS = 0`) or `fundingCfg == 0` ⇒ `fundSign = fundE6 = 0`;
  - `fundSign <= 1`.
- Sign convention [V] (SO:236-247): `fundSign = 0` ⇒ longs pay shorts (when price rises the long gain is cut by `fundE6`), and `fundSign = 1` ⇒ shorts pay longs. Toly's OA uses the same convention: `sign := if oldP > feedPrice then 0 else 1` (OA:681), so mark above spot ⇒ longs pay.
- `fundingCfg` (Ly:289) = `baseIntE6 u16 | deadbandE6 u16<<16 | maxFund8hBps u16<<32 | decaySlots u16<<48`, immutable.
  - Core validates only `1 <= maxFund8hBps <= 1000` (K:84-87; MAX_FUND_8H_BPS Ly:36 = 10%/8h).
  - Core uses `fundingCfg ≠ 0` as the funding on/off switch (SO:218, K:748), and of its fields only `maxFund8hBps` (the cap) and `decaySlots` (premium decay, SO:170-176).
  - **`baseIntE6` and `deadbandE6` are stored but never read by Core** [V: grep at d8dee78 finds no reader outside Ly:37/289]. So they are free birth parameters for the oracleAuth program, bounded by convention (`deadbandE6 <= MAX_FUND_DEADBAND_E6 = 50,000`, Ly:37).
- `premiumEwma` (Ly:290, biased by `PREM_ZERO = 2^62`, E6, 100 = 1 bps):
  - updated by `updatePremiumEwma` (K:735-753), only by a fill that charges a fee above 0 (K:996-1003, 1104-1109) and only when the market's `fundingCfg`, the fill price, the mark and the open interest are all nonzero (K:746-748): sample `(exec - mark)/mark` clamped to `maxMoveBps·100`, weight `min(qty/oiRef, 25%)`;
  - decayed toward neutral on every oracle update when `decaySlots > 0`: an update `dt` slots after the previous one scales the distance from neutral by `(decaySlots - dt) / decaySlots` (floored) and sets it to neutral when `dt >= decaySlots` (SO:170-176, applied at SO:254-256). The factor is linear in `dt` for one update; successive updates multiply their factors and each update floors (SO:175-176), and this spec makes no claim about how many slots a premium takes to reach neutral. With `decaySlots = 0` it is not decayed (SO:173), and neither Core nor the launcher refuses 0;
  - reset to neutral by an oracle update on an empty market (SO:172).
  - It is Core's own fill-price-versus-mark premium, moved only by fills that charge a fee (K:735-753, 996-1003, 1104-1109; decay SO:170-176). The relay only reads it.

### Lean design (thin; reuses Core's premium and Core's own cap formula)
FeedRelay gains a second market class, **relay-as-oracleAuth** (`RelayCfg.mode = 1`):
- `oracleAuth = PDA ["frly", relayCfg, bump]` of the FeedRelay program, set at market birth (by the launcher for launcher markets; Core takes any `oracleAuth` key from the market creator).
- `Crank` (permissionless) does four things:
  1. **Price**: reads the source with Toly's `OracleAdapter.parseOracleFeed` (imported, unmodified), smooths it (`smoothSource`: an outlier clamp around the previous EWMA, then Toly's `ewmaBlendU64`) and pulls the target back by the reserve (`pricePlanU`, see Reserve). It computes the clamped step with Toly's `OracleAdapter.computeCrankStep oldP target' rawMaxMove 0 0 curSlot lastSlot isEmpty` (FR:2579), where `target'` is that relay target; passing `fundBps = 0` returns `(np, 0, 0)` (OA:651-684; the fund branch at OA:669 needs `fundBps > 0`). So the clamp step is Toly's function; the target is the relay's. On an ACTIVE market of an un-halted relay, when the source is stale the parser refuses and the crank fails: there is no CPI and the Core mark ages; past `maxStaleness` the market is reduce-only (as after a halt, §Purpose).
  2. **Funding rate** (signed, E6 per 8h; `relayRateU64`): with `prem = premiumEwma - PREM_ZERO`, read before the CPI (a stored word 0 reads as neutral):
     - `premAvg = avgPremU64(|prem|, dt, decaySlots)`: the premium averaged over the gap with Core's per-update linear decay (one update of `dt` slots) (`dt` is capped at 2^40; `decaySlots = 0` or `dt = 0` returns `|prem|`);
     - `mag = ⌊max(0, premAvg - deadbandE6) · multBps / 1e4⌋`;
     - `prem ≥ 0`: sign 0 and `rate = min(mag + baseIntE6, maxFund8hBps·100)`; `prem < 0`: sign 0 and `min(base - mag, cap)` when `base ≥ mag`, else sign 1 and `min(mag - base, cap)` (`cap = maxFund8hBps·100`);
     - `multBps` is the `InitRelay` data word u64 @72. The client sends 0 unless the caller passes one (`p.multBps ?? 0n` in `client/feedrelay.ts`); with 0 the premium term is 0 and the rate is `min(baseIntE6, cap)`. `Launcher.checkRelayOracle` requires `CANON_MIN_MULT_BPS` ≤ `multBps` ≤ `CANON_MAX_MULT_BPS` (5,000 to 20,000).
  3. **Funding amount** (`handleCrank`):
     - `dtCap = min(dt, 720000)`. The accrual `oldP · rate · dtCap` over `D = 1e6 · 72000 / 10⁴ = 7.2e6` (`FUND_DEN` = Core's `FUND_DEN_K`) is whole K units `aW` plus a fraction (1 K unit = 1/10,000 price unit); it accrues only on an active market (not empty, `fundingCfg ≠ 0`) with `rate ≠ 0` and `dtCap ≠ 0`;
     - `netCarry` nets it against the stored carry `cfg.fundCarry` / `cfg.carrySign` (read as 0 on an inactive market): the same direction adds, the opposite direction subtracts and keeps the direction of the larger; the result is `oW` whole K units in direction `oDir`;
     - `fundCap = min(maxFundDelta, remBudget)`, the expression of SO:221-229 in K units (`remBudget = (maxAllowed - |step|) · 10⁴`; `maxFundDelta` is 0 when `remBudget = 0`, else `pCap`);
     - `wholeFunding` (FR:2584, `OldOracle.lean`): `whole` is `min(oW, fundCap)`. When a side has more raw basis than open interest (after a bankruptcy) it is less: first the payer's charge is cut to a whole number of K units per raw unit, then the least amount that gives the receiver as much as the cut charge would is taken. Core rounds a charge up per raw unit, so without the cut a reduced side pays more than its cap; in this order nothing is charged while the receiver gets nothing (`wholeNat_payer`, `wholeNat_reaches` in the Core source);
     - `payerCharge` (FR:2583): on a reduced payer, what Core takes per raw unit for `whole` in this very crank. Core rounds the price move and the funding once, together (Core `NewPrice.lean`, `move`, `up`, `down`), so with a moving price that is one step or none less than with a still one (`payerCharge_eq`, `chargeN_near`: less than one step from `whole` either way);
     - `payerExtra` (FR:2596): the difference between that charge and `whole`, in `1 / FUND_DEN` K units. What Core takes beyond `whole` comes off the owed amount as well; what it takes less goes back to it. So each crank books what Core applied and the payer pays what is due once (`payerExtra_covers`: rounded so that the carry never keeps a part that was charged);
     - `fundSplitU`: `fundK = min(oW, whole)` (L2 `fundSplitU_eq`; `fundStep_le_cap` is the model's statement; `oW` here is the owed amount less or plus `payerExtra`), the rest is carried (see Carry); `handleCrank` sets `fundSign = 0` if `fundK = 0`, else `oDir` (FR:2586);
     - `lossyPay` (FR:2481, FR:2595): on a market with a reduced side, a payment of which Core's rounding would keep a sixteenth or more counts as 0 in the gate. A quiet market then holds and pays more at once (`lossyPay_false`); a crank that lands for another reason still sends it;
     - a stored carry counts at a landing even when `rate = 0`, and is paid up to that landing's `fundCap`. An empty market or `fundingCfg = 0` accrues nothing, reads the carry as 0 and sends `(0, 0)`, and the landing then stores carry 0 (the stores follow the CPI, FR:2600-2603): the stored carry is forfeited. A held crank (gate hold, `dt = 0`), a crank on a market that is not ACTIVE, and no crank at all leave `cfg.fundCarry` / `cfg.carrySign` unchanged. Only a later landing on an ACTIVE, non-empty market with `fundingCfg ≠ 0` pays it, at most `fundCap` per landing. A market that has left ACTIVE pays no more of it: Op 4 requires ACTIVE (SO:186), and the only write of ACTIVE is at creation (SO:117). The carry then stays in the cfg, which no instruction closes or re-initialises (FR:2270);
     - **re-created market**: `Crank` binds the market by key (FR:2513), `marketId` (FR:2518) and `oracleAuth` (FR:2522), not by Dex. After Op 16 and Op 19 (any signer may close a drained resolved market, SO:314-350) the holder of the market keypair can create a market at the same key on a second Dex (Op 0 is permissionless) whose next id is the same, with the same `oracleAuth` and any terms Core accepts; the checks `InitRelay` made on the old terms (`minFundDt`, `maxMoveBps`) are not repeated. On one Dex this cannot happen, because its ids only grow (SO:111-112). The cfg keeps `fundCarry`, `carrySign`, `ewmaPrice` and the counters. A landing on the new market while it is empty stores carry 0; otherwise the first landing pays at most its `fundCap` and keeps at most `carryMaxW` whole K units of the rest, at the new mark and terms, plus the fraction, and later landings pay from that. `carryMaxW` is at most `pCap(holdDt)`, and `maxStaleness ≤ 9000` (SO:95) and `maxFund8hBps ≤ 1000` (K:84-87) make that at most 1.094% of the mark (0.0167% at the launcher's largest terms, 1% per 8h and 1500 slots). With `ewmaAlphaBps > 0` the first smoothed price blends the source into the old `ewmaPrice` (FR:2439). In mode 0 the relay binds no market; Toly's adapter checks the market key but no `marketId` (OA:771).
  4. CPI Core Op 4, PDA-signed (same builder as EO `cpiUpdateOracle` EO:213-230, but with fund bytes 9-17 filled).
- **Skew term: none.** The relay has no skew input (no cfg field, no code); a skew term would have to parse a designated LP portfolio's legs, which is not implemented.
- `halt` applies to both classes: while halted, Push writes nothing (code, and PH1 in the model) and Crank fails with `halted` 961 before any CPI (FR:2511).

### Price-move budget interaction [V from SO:221-229, OA:669-677]
- Funding shares the per-update budget `maxAllowed` with the price step: Core's `fundCap = min(maxFundDelta, remBudget)` with `remBudget = maxAllowed - |step|` and `maxFundDelta = 0` once the step used the whole budget (SimpleOps:226-228). Toly's adapter has the same property (`remBudget` OA:669-677).
- The relay reserves part of the budget for the funding: see "Reserve" in the crank section below (`plan_reserve_le`, `plan_full_reserve`, `reserve_room`, `reserve_pays`, `reserve_pays_exact`). The reserve moves the mark at most `min(reserve, maxAllowed)` atoms less than Core's own clamp (`reserve_lag_le`).
- Core's time term of the per-update funding cap is `pCap = ⌊oldP · maxFund · min(dt, 720000) / 7.2e6⌋` K units (`maxFund = maxFund8hBps·100`; `maxFundDelta`, Lean `pCapNat`). Core's cap on an update is `min(pCap, remBudget)` (both in K units), which is 0 once the price step used the whole move budget (see above). `pCap` is floored per update, so short gaps at a low `oldP · maxFund` give `pCap = 0`. Example: $0.50 at a 1%/8h cap gives 694 K units a slot; `pCap = 0` in every slot only below 720 price units ($0.00072) at that cap, and below $0.0144 at 5 bps/8h. Until upstream issue #406 was fixed here in Core, adapter and relay, the amounts were whole price units and the first example gave 0 for `dt < 15`.

### Crank: funding carry, hold gate and price lag [V: FeedRelay.lean, FeedRelayVerify.lean]
Mechanism: what `handleCrank` does. Theorem statements are in §Theorems; what the sim and e2e rows assert is in §Named-row facts and §Tests. A claim backed by none of those and by no cited function is not made here. There is no fitted or empirical bound (PROD-021).
- **Carry.** `handleCrank` accrues `oldP · rate · dtCap` (numerator over `D = 7.2e6`, `dtCap = min(dt, 720000)`) and nets it against the stored carry (`netCarry`; `netOwed_exact` is the statement about the model of that step, and no lemma links the two). It sends `fundK = min(oW, fundCap)`, less on a market with a reduced side (`wholeFunding`, `payerCharge`, `payerExtra`: see Funding amount) (`fundSplitU`, L2 `fundSplitU_eq`) and carries the rest, the fraction of a K unit included, in `cfg.fundCarry` with its direction in `cfg.carrySign`. The stored word is the numerator `price · rate · slots`, the same before and after the change to K units, so an in-place upgrade needs no migration; the first landing cuts a carry of the old relay to the limit below, less than one price unit less (`funding-known-limits.md`). The carry keeps at most `carryMaxW = min(capHold, CARRY_MAX_UNITS)` whole K units, where `capHold` is Core's time term at the hold horizon (`pCap(holdDt)`, `holdDt = holdHznOf(maxStaleness)`) (`fundSplitU` keeps `min(rest, carryMaxW)`); the rest of the owed units is dropped. Nothing on chain counts dropped units (no config field, no event); the model, the sim and the long-run e2e (`*.conservation`) count them off chain. A landing while the market is empty or `fundingCfg` is 0 stores carry 0.
- **Conservation and shortfall.** `fundRunB_conserve` (R-CONS) and `fundRunB_gap_le` (R-GAP): statements in §Theorems, about the unsigned run model `fundStep` (no netting, no averaging); e2e `*.conservation`, `*.gap-exact-bound`.
- **Core-inherent zero.** `pCap(dt) = ⌊oldP·maxFund·min(dt, 720000)/D⌋` K units is Core's cap. When `dt * (oldP * mf) < D` it is 0 (`pCap_zero_below_G`), and `fundCap` is then 0, so `fundK` is 0; the same for every `dt ≤ maxStal` when `maxStal * (oldP * mf) < D` (`pCap_unfundable`). What is owed below that is carried (see Carry). A later landing pays it only if it has room under its own cap, which is whole K units for its own gap (whole K units per raw unit on a reduced side). With the rate at the cap none has; with a lower rate none has either when that rounding takes more than the difference. What does not fit the carry is dropped (`funding-known-limits.md`, limits 7 and 9).
- **Hold or land.** A crank that passes the checks before the CPI either lands (Core Op 4 CPI), holds (success, no CPI, `EVT_HOLD` 127; only the relay EWMA and its slot tag are written: e2e `*.holds-write-only-ewma`), fails with 104 before the CPI (`computeCrankStep`; the market's last-update slot is not renewed: e2e FR-HD7), or fails because Core refuses the Op 4 CPI (FR:2433-2434 `require rc == 0`; for example Core's notional cap, SO:231-234). On an ACTIVE market whose source passes the checks (Instructions, op 3), it holds when the back-to-back half step is 0 units on a non-empty market (`halved && !isEmpty && maxAllowed == 0`, very low prices only: nothing could move or be paid in this slot; e2e FR-HD6; an empty market has no limit and lands, FR-HD8). It fails with 104 when even the full step is 0, the mark is the first such price (`(oldP + 1) * maxMoveBps ≥ 10⁴`, `OracleAdapter.refusesStuck`) and the source is elsewhere, at every other `dt`, 0 included; at a lower mark it confirms the mark (e2e FR-HD9). In all other cases it holds exactly when `crankHoldsU`: `dt = 0`, or `near` and `gateRefusesU` refuses (L6 `crankHoldsU_eq`, L1 `gateRefusesU_eq`, `crank_same_slot_held`). `near` is `nearU` (target less than `H = ⌈oldP·5/10⁴⌉` atoms from the mark, L8 `nearU_eq`) or the far tracking hold `farTrackU` (L10 `farTrackU_eq`). `H` is 5 bp rounded up to a whole atom: 10 bp at 1000 atoms, 67 bp at 150 atoms. A crank on a market that is not ACTIVE is a hold only after the earlier checks pass: the account, cfg (968), source type, mode, halted (961), program, market and PDA checks run first and fail the crank (FR:2494-2522), and the status hold is FR:2525. So after `SetHalt(1)` and then WINDDOWN, a bundled [crank, close] fails 961 as a whole transaction, and a close alone works; with the relay un-halted the crank holds and the bundle closes (e2e FR-NA1).
- **Reserve.** Before Toly's `computeCrankStep` the price plan (`pricePlanU`, L5 `pricePlanU_eq`) pulls the target back by the reserve `reserveOf = min(⌈pCap⌉, ⌈oW⌉, maxAllowed/2)` price units, where `⌈x⌉` is the number of price units that hold `x` K units (`unitsCeil`, `unitsCeil_eq`; less than one price unit too much, `ceilK_covers`) (`plan_reserve_le`; `reserveOf_eq`: it is `min ⌈pCap⌉ ⌈oW⌉` when `2 * ⌈pCap⌉ ≤ maxAllowed`), cut so that, when `dist ≤ maxAllowed + lc`, a landing leaves the mark at most `lc = min(H, maxAllowed/2)` behind the target (`plan_post_le`; `H` as in Hold or land). When `dist + reserveOf ≤ maxAllowed + lc` the reserve is the whole `reserveOf` (`plan_full_reserve`). With `2 * ⌈pCap⌉ ≤ maxAllowed` and a full reserve, Core's remaining budget lets the landing send `min(oW, pCap)` (`reserve_room` for any reserve; `reserve_pays` and `reserve_pays_exact` for the reserve `min ⌈pCap⌉ ⌈oW⌉` with the premise `⌈pCap⌉ ≤ maxAllowed`). Where `maxAllowed` is 1 price unit, half of it is 0: nothing is reserved, and a landing that uses the step pays nothing. With `dist > maxAllowed + lc` the reserve is 0: a landing on a non-empty market then moves Core's full clamp, `remBudget` is 0, `fundK` is 0, and the owed K units go to the carry up to `carryMaxW` (e2e FR-RB1).
- **Tracking theorems** T1H `trk_hold_dist_bound`, T1H-C `relay_vs_core_alone`, T1R `trk_gate_run_bound`, T1S `trk_raw_bound`: statements, premises and scope in §Theorems.
- **Far tracking hold** (`farTrackU`, L10 `farTrackU_eq`): applies to a halved crank (dt = 1 and Core `maxMoveBps > 1`) on a non-empty market whose plan has `trackLim`; its remaining conditions are the inequalities of `farTrackU` (read the function). It is one of the two ways `near` is true (see Hold or land), so the crank is held only if `gateRefusesU` also refuses it. What a held slot costs, from a state with `s.2 = 0` (premise `h0`): `far_hold_cost` (§Theorems).
- **Named rows and lag outside the theorems' premises:** §Named-row facts.
- **Sources of price lag.** (1) Core's clamp: one update moves a non-empty market's mark by at most `maxAllowed = floor(oldP * maxMoveBps / moveDen)` (SO:211-215; `moveDen` is 2e4 when `dt = 1` and `maxMoveBps > 1`, else 1e4); an empty market takes the target at once (OA:651-684). (2) Smoothing: in mode 1 `smoothSource` (an outlier clamp, then `ewmaBlendU64`) when `ewmaAlphaBps > 0`; in mode 0 the adapter's EWMA. `InitRelay` requires `ewmaAlphaBps <= 10000` and no minimum; the launcher requires 0 or at least `CANON_MIN_ALPHA_BPS` = 5000 (`Launcher.lean:798`). (3) Mode 1 only: the reserve and the hold gate (above). Arithmetic from these formulas, asserted by no sim or e2e row: mark 100,000,000 atoms, source stepping to 105,000,000, `maxMoveBps` 100, one crank per slot, open positions, rate 0: within 10 bp of the source after 10 slots at alpha 0 or 5000; at alpha 100 the gap is multiplied by about 0.99 per slot and it takes 385 slots. For a step down to 95,000,000 the same model gives 11, 11 and 395 slots. When `floor(oldP * maxMoveBps / 1e4) = 0` (at 100 bps: `oldP < 100` atoms) `maxAllowed` is 0 at every `dt`, so a non-empty market's mark does not move. With the source elsewhere, a crank at `dt = 1` holds. A later crank fails with 104 at the first such price only (`(oldP + 1) * maxMoveBps >= 1e4`, `refusesStuck`) and does not write `lastOracleSlot`; at lower prices it lands and confirms the mark (FR-HD7, FR-HD9), and so it does with the source equal to the mark (`stuck_mark_6_quiet_at_the_first_frozen_price`). An update at `dt = 1` uses half the limit, so at 100 bps it cannot move a mark under 200 atoms.
- **Hold horizon.** The runtime uses `holdHznOf ms = ms − max(max(1, ms/8), min(ms/2, 300))` (L9 `holdHznOf_eq`); its theorem is G16 `hold_tolerance` (§Theorems); e2e `*.within-horizon`. The heartbeat window: `relay_heartbeat_window_hzn` (its own Lean statement; not one of the §Theorems guarantees).
- **Bounds.** `InitRelay` (mode 1) requires `1 ≤ minFundDt ≤ maxStaleness/2` (`minFundDtOk`, `minFundDtOk_eq_launcher`; e2e FR-I0 / FR-I2).
- **Premium over a held gap.** A landing's rate is computed once, from Core's stored `premiumEwma` at the landing, averaged over the gap with Core's own per-update linear decay (`avgPremU64`; its model is `avgPremAbs` with `avgPrem_le`, and no lemma links the two). Core decays the premium at the end of each update, so the total charged over a span can depend on how often cranks land. No ratio between cadences, and no direction, is claimed. Each landing's `fundK` is at most Core's `fundCap` (`fundSplitU`, L2 `fundSplitU_eq`).

### Theorems cited by FeedRelay (canonical statements)

Each block below copies the Lean signature and the model
definitions it mentions VERBATIM (`file:line` is where the text sits at this round's source; CI compares every block with the source: `check-funding-claims.py` (its default check, which includes `blocks`) requires the block to equal the source lines from the cited line on, the last line up to its `:=`).
A theorem's guarantee is its Lean signature with every
hypothesis, nothing less. Where a block carries a "Reading" line, the line is an aid; the signature governs.


Scope of this section: the theorems listed below. Every other theorem or lemma that a FeedRelay file names (plan, reserve, link and K-lemmas, and the rest) is stated only by its own Lean signature in `Companions/FeedRelay.lean` / `FeedRelayVerify.lean`; this spec adds no premise to it.

Scope of the run-model theorems: T1H, T1H-C, T1R (both theorems of its block), T1R-C, T1S, T1S0 and T2 are about the RUN MODEL `gStep` (an every-slot keeper: one crank that lands or holds in every slot, on an ACTIVE market; a crank that fails, or a hold because the market is not ACTIVE, is a missed slot); T1 is about the older run model `trkStep`; `far_hold_cost` is about one slot of `gStep` (`gRoom`, `moveToward`). A keeper that misses a slot is outside
every one of them. G10 `gate_halved_tracking_held` and G15 `crankHolds_near` are statements about ONE crank's decision (`gateRefuses`, `crankHolds`; no run model, no cadence); their signatures govern. No lemma states that `handleCrank`'s whole state step is `gStep`; runtime pieces equal their models only under each link lemma's own hypotheses (read its signature; for example L1
`gateRefusesU_eq`, L6 `crankHoldsU_eq`, L8 `nearU_eq`, L9 `holdHznOf_eq`, L10 `farTrackU_eq` have none; L5 `pricePlanU_eq` needs a non-empty market (its last argument is `false`), `maxAllowed < oldP` and `oldP + maxAllowed < 2^64`, and the second component only as `min (distNat ..) maxAllowed`; L2 `fundSplitU_eq` needs `oF < FUND_DEN_NAT` and `carryMaxW ≤ 0x8000000 * 10000`; `ewmaBlendU64_eq` needs prices below 2^50). "PROVEN" means
kernel-checked (the CI `theorems` job builds every `Companions/*.lean` module with `lake build` and fails on a `sorry` warning; `ci/axioms.sh` prints the axioms of every theorem and CI runs it on every `Companions/*.lean`; the committed `logs/axioms-feedrelay-r16.log`, made by `AXIOMS_FILES="Companions/FeedRelay.lean Companions/FeedRelayVerify.lean" ci/axioms.sh`, lists every theorem of those two files, standard axioms only) for this signature and nothing more.

Model definitions shared by the blocks (verbatim):

`Companions/FeedRelay.lean:906`
```lean
def distNat (a b : Nat) : Nat := if a ≤ b then b - a else a - b
```

`Companions/FeedRelay.lean:1086`
```lean
def landX (f r l d : Nat) : Nat := if f + l < d then f else f - min (min r (f + l - d)) f
```

`Companions/FeedRelay.lean:1088`
```lean
def landF (sl : GSlot) (d : Nat) : Nat := landX sl.fF sl.rsv sl.lr d
```

`Companions/FeedRelay.lean:1090`
```lean
def landH (sl : GSlot) (d : Nat) : Nat := landX sl.fH sl.rsvH sl.lrH d
```

`Companions/FeedRelay.lean:1064`
```lean
structure GSlot where
  x : Nat
  fH : Nat
  rsvH : Nat := 0
  lrH : Nat := 0
  rmF : Nat
  fF : Nat := rmF
  rsv : Nat := 0
  lr : Nat := 0
  hd : Nat
  farOk : Bool := false
  minFundDt : Nat
  holdDt : Nat
  fits : Bool
  owes : Bool
  owesW : Bool
  pCap : Nat
  remBudget : Nat
  need : Nat
  capHold : Nat
  fundE6 : Nat
```

Reading (moved from the Lean field docstrings; the signature governs): `hd` is the hold distance `⌈oldP·HOLD_DIST_BPS/10⁴⌉` at this slot (`nearU`), and a held slot is within it or far-held (`gHeld_near`). `farOk`: the bounded far tracking hold may apply at this slot (runtime `farTrackU` without its distance term: halved, tracking limited, a cadence-2 gain `2·fH < fF` and a one-slot cost `fH < hd`); arbitrary in every theorem.

`Companions/FeedRelay.lean:1097`
```lean
def gRoom (s : Nat × Nat) (sl : GSlot) : Nat :=
  if s.2 = 0 then landH sl (distNat s.1 sl.x) else landF sl (distNat s.1 sl.x)
```

`Companions/FeedRelay.lean:1100`
```lean
def gHeld (s : Nat × Nat) (sl : GSlot) : Bool :=
  let thr := if s.2 = 0 then landH sl (distNat s.1 sl.x) else sl.rmF
  (decide (distNat s.1 sl.x < sl.hd) || (decide (s.2 = 0) && sl.farOk && decide (sl.hd + sl.fF < distNat s.1 sl.x))) &&
  gateRefuses (s.2 + 1) sl.minFundDt sl.holdDt (decide (moveToward s.1 sl.x (gRoom s sl) = s.1)) (decide (s.2 = 0))
    (decide (thr ≤ distNat s.1 sl.x)) sl.fits sl.owes sl.owesW sl.pCap sl.remBudget sl.need sl.capHold sl.fundE6
```

`Companions/FeedRelay.lean:1106`
```lean
def gStep (s : Nat × Nat) (sl : GSlot) : Nat × Nat :=
  if gHeld s sl then (s.1, s.2 + 1) else (moveToward s.1 sl.x (gRoom s sl), 0)
```

`Companions/FeedRelay.lean:1110`
```lean
def gInv (C v xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev + v ≤ C else distNat s.1 xPrev ≤ C
```

`Companions/FeedRelay.lean:1112`
```lean
def gInv2 (A B xPrev : Nat) (s : Nat × Nat) : Prop := if s.2 = 0 then distNat s.1 xPrev ≤ A else distNat s.1 xPrev ≤ B
```

`Companions/FeedRelay.lean:1205`
```lean
def gChain (v : Nat) : Nat → List GSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ gChain v sl.x tl
```

`Companions/FeedRelay.lean:1209`
```lean
def gOk (C : Nat) : Nat × Nat → List GSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (gStep s sl).1 sl.x ≤ C ∧ gOk C (gStep s sl) tl
```

`Companions/FeedRelay.lean:1291`
```lean
def jChain (v : Nat) : Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | xp, p :: tl => distNat xp p.1.x ≤ v ∧ jChain v p.1.x tl
```

`Companions/FeedRelay.lean:1295`
```lean
def jOk (D : Nat) : Nat × Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | s, c, p :: tl => distNat (gStep s p.1).1 (moveToward c p.1.x p.2) ≤ D ∧ jOk D (gStep s p.1) (moveToward c p.1.x p.2) tl
```

`Companions/FeedRelay.lean:1463`
```lean
def rChain (a v : Nat) : Nat → Nat → List (GSlot × Nat) → Prop
  | _, _, [] => True
  | e, rp, p :: tl => 0 < p.2 ∧ distNat rp p.2 ≤ v ∧ p.1.x = ewmaBlendNat e p.2 a ∧ rChain a v p.1.x p.2 tl
```

`Companions/FeedRelay.lean:1467`
```lean
def rOk (D : Nat) : Nat × Nat → List (GSlot × Nat) → Prop
  | _, [] => True
  | s, p :: tl => distNat (gStep s p.1).1 p.2 ≤ D ∧ rOk D (gStep s p.1) tl
```

`Companions/FeedRelay.lean:1009`
```lean
structure TrkSlot where
  x : Nat
  rmH : Nat
  rmF : Nat
  wantHold : Bool
```

`Companions/FeedRelay.lean:1015`
```lean
def trkStep (s : Nat × Bool) (sl : TrkSlot) : Nat × Bool :=
  if sl.wantHold && (s.2 || decide (distNat s.1 sl.x < sl.rmF)) then (s.1, false)
  else (moveToward s.1 sl.x (if s.2 then sl.rmH else sl.rmF), true)
```

`Companions/FeedRelay.lean:1019`
```lean
def trkInv (C v xPrev : Nat) (s : Nat × Bool) : Prop := if s.2 then distNat s.1 xPrev ≤ C else distNat s.1 xPrev ≤ C + v
```

`Companions/FeedRelay.lean:1040`
```lean
def trkChain (v : Nat) : Nat → List TrkSlot → Prop
  | _, [] => True
  | xp, sl :: tl => distNat xp sl.x ≤ v ∧ trkChain v sl.x tl
```

`Companions/FeedRelay.lean:1044`
```lean
def trkOk (C v : Nat) : Nat × Bool → List TrkSlot → Prop
  | _, [] => True
  | s, sl :: tl => distNat (trkStep s sl).1 sl.x ≤ C + v ∧ trkOk C v (trkStep s sl) tl
```

`Companions/FeedRelay.lean:1314`
```lean
def gTrkCount : Nat × Nat → List GSlot → Nat
  | _, [] => 0
  | s, sl :: tl => (if s.2 ≠ 0 ∧ sl.rmF ≤ distNat s.1 sl.x ∧ gHeld s sl = false then 1 else 0) + gTrkCount (gStep s sl) tl
```

`Companions/FeedRelay.lean:1318`
```lean
def gTV : Nat → List GSlot → Nat
  | _, [] => 0
  | xp, sl :: tl => distNat xp sl.x + gTV sl.x tl
```

`Companions/FeedRelay.lean:640`
```lean
def growOf (c a k : Nat) : Nat := (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k
```

`Companions/FeedRelay.lean:652`
```lean
def fundRunB (c : Nat) : List (Nat × Nat × Nat) → Nat × Nat × Nat × Nat
  | [] => (0, c, 0, 0)
  | (a, k, b) :: tl =>
    let r := fundRunB (fundStep (c + a) k b).2 tl
    ((fundStep (c + a) k b).1 + r.1, r.2.1, dropOf (c + a) k b + r.2.2.1, growOf c a k + r.2.2.2)
```

#### T1H  (`trk_hold_dist_bound`)

Reading: the hypotheses are exactly those of the signature, including `H + sl.fH ≤ sl.hd + sl.fF` on every slot (an example where that one alone fails and the conclusion fails: `tests/FeedRelaySA11.lean`, elaborated by the CI job `feedrelay`). In the runtime, `hd` is a slot's hold distance `⌈oldP·5/10⁴⌉`, `fH` is Core's dt = 1 half clamp at the mark (half only when `maxMoveBps > 1`; otherwise equal to the full clamp) and `fF` its full clamp at the mark; `H` is one constant for the run.

`Companions/FeedRelay.lean:1277`
```lean
theorem trk_hold_dist_bound (H v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    gChain v xPrev l → (∀ sl ∈ l, v ≤ sl.fH ∧ v ≤ sl.fF ∧ sl.lr ≤ H ∧ sl.lrH ≤ H ∧ sl.hd ≤ H ∧ H + sl.fH ≤ sl.hd + sl.fF) → gOk H s l
```

#### T1H-C  (`relay_vs_core_alone`)

Reading: the hypotheses and the conclusion `jOk H s xPrev l` are exactly those of the signature and of `jOk` above: Core alone's mark starts at `xPrev` and moves `moveToward c p.1.x p.2` each slot, `p.2` being a per-slot room that the signature leaves free subject to `v ≤ p.2` (the oracles take it as Core alone's dt = 1 half clamp at its own mark; half only when `maxMoveBps > 1`).

`Companions/FeedRelay.lean:1300`
```lean
theorem relay_vs_core_alone (H v : Nat) : ∀ (l : List (GSlot × Nat)) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    jChain v xPrev l → (∀ p ∈ l, v ≤ p.2 ∧ v ≤ p.1.fH ∧ v ≤ p.1.fF ∧ p.1.lr ≤ H ∧ p.1.lrH ≤ H ∧ p.1.hd ≤ H ∧ H + p.1.fH ≤ p.1.hd + p.1.fF) →
    jOk H s xPrev l
```

#### T1R  (`trk_gate_run_bound`)

Reading: the block holds two theorems, `trk_gate_run_bound` (T1R) first and `trk_gate_run_bound2` (labelled T1R2 in the source, cited under this id) second; for each, the hypotheses are exactly those of its own signature (T1R includes `v ≤ sl.fH ∨ B < sl.hd` and `2 ≤ sl.holdDt` on every slot).

`Companions/FeedRelay.lean:1227`
```lean
theorem trk_gate_run_bound (B v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv B v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ B ∧ sl.lr + v ≤ B ∧ sl.lrH + v ≤ B ∧ (v ≤ sl.fH ∨ B < sl.hd) ∧ 2 ≤ sl.holdDt) :
    gOk B s l
```

`Companions/FeedRelay.lean:1214`
```lean
theorem trk_gate_run_bound2 (A B v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), gInv2 A B xPrev s →
    gChain v xPrev l → (∀ sl ∈ l, A + v ≤ B ∧ B + v ≤ sl.fF + A ∧ sl.rmF ≤ B ∧ sl.lr ≤ A ∧ sl.lrH ≤ A ∧ (v ≤ sl.fH ∨ A + v < sl.hd) ∧
      2 ≤ sl.holdDt) → gOk B s l
```

#### T1R-C  (`trk_gate_run_bound_C`)



`Companions/FeedRelay.lean:1240`
```lean
theorem trk_gate_run_bound_C (C v : Nat) (l : List GSlot) (xPrev : Nat) (s : Nat × Nat) (hi : gInv C v xPrev s) (hch : gChain v xPrev l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.fF ≤ C ∧ sl.rmF ≤ sl.fF ∧ sl.lr ≤ sl.fF / 2 ∧ sl.lrH ≤ sl.fF / 2 ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧
      2 ≤ sl.holdDt) : gOk C s l
```

#### T1S / T1S0  (`trk_raw_bound`, `trk_raw_bound_alpha0`)

Reading: the hypotheses are exactly those of the signature (the first block is T1S, the second T1S0, which is T1R with `B = C` on the raw source). `e` is the EWMA as the plain blend `ewmaBlendNat` (no `ewmaMaxDevBps` outlier clamp; the runtime `smoothSource` clamps first, so the model matches the runtime only while that clamp does not bind and prices are below 2^50, `ewmaBlendU64_eq`) and `r` the raw source.

`Companions/FeedRelay.lean:1472`
```lean
theorem trk_raw_bound (C L v a : Nat) (ha : 0 < a) (hk : (10000 - a) * v ≤ a * L) :
    ∀ (l : List (GSlot × Nat)) (e r : Nat) (s : Nat × Nat), 0 < e → distNat e r ≤ L →
      gInv C (((L + v) * a + 9999) / 10000) e s → rChain a v e r l →
      (∀ p ∈ l, 2 * (((L + v) * a + 9999) / 10000) ≤ p.1.fF ∧ p.1.rmF ≤ C ∧ p.1.lr + ((L + v) * a + 9999) / 10000 ≤ C ∧
        p.1.lrH + ((L + v) * a + 9999) / 10000 ≤ C ∧ (((L + v) * a + 9999) / 10000 ≤ p.1.fH ∨ C < p.1.hd) ∧
        2 ≤ p.1.holdDt) → rOk (C + L) s l
```

`Companions/FeedRelay.lean:1494`
```lean
theorem trk_raw_bound_alpha0 (C v : Nat) (l : List GSlot) (r0 : Nat) (s : Nat × Nat) (hi : gInv C v r0 s) (hch : gChain v r0 l)
    (hr : ∀ sl ∈ l, 2 * v ≤ sl.fF ∧ sl.rmF ≤ C ∧ sl.lr + v ≤ C ∧ sl.lrH + v ≤ C ∧ (v ≤ sl.fH ∨ C < sl.hd) ∧ 2 ≤ sl.holdDt) : gOk C s l
```

#### T1  (`trk_run_bound` (superseded by T1R))



`Companions/FeedRelay.lean:1049`
```lean
theorem trk_run_bound (C v : Nat) : ∀ (l : List TrkSlot) (xPrev : Nat) (s : Nat × Bool), trkInv C v xPrev s →
    trkChain v xPrev l → (∀ sl ∈ l, v ≤ sl.rmH ∧ 2 * v ≤ sl.rmF ∧ sl.rmF ≤ C) → trkOk C v s l
```

#### T2  (`trk_count_bound`)



`Companions/FeedRelay.lean:1323`
```lean
theorem trk_count_bound (rmin : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat),
    (∀ sl ∈ l, rmin ≤ sl.rmF ∧ sl.rmF ≤ sl.fF - min sl.rsv sl.fF) →
    gTrkCount s l * rmin ≤ distNat s.1 xPrev + gTV xPrev l
```

#### G10  (`gate_halved_tracking_held`)



`Companions/FeedRelay.lean:862`
```lean
theorem gate_halved_tracking_held (dt minFundDt holdDt : Nat) (pu ft ow owW : Bool) (pCap remBudget need capHold fe : Nat)
    (hd : dt < holdDt) :
    gateRefuses dt minFundDt holdDt pu true true ft ow owW pCap remBudget need capHold fe = true
```

#### G15  (`crankHolds_near`)



`Companions/FeedRelay.lean:1985`
```lean
theorem crankHolds_near (dt minFundDt holdDt : Nat) (nr pu ha tl ft ow owW : Bool) (pCap remBudget need capHold fe : Nat) (h : 0 < dt)
    (hh : crankHolds dt minFundDt holdDt nr pu ha tl ft ow owW pCap remBudget need capHold fe = true) : nr = true
```

#### G16  (`hold_tolerance`)



`Companions/FeedRelay.lean:766`
```lean
theorem hold_tolerance (ms : Nat) :
    holdHznNat ms ≤ holdDtNat ms ∧ min (ms / 2) HOLD_TOL_NAT ≤ ms - holdHznNat ms ∧ (1 ≤ ms → max 1 (ms / 8) ≤ ms - holdHznNat ms) ∧
    holdHznNat 300 = 150 ∧ holdHznNat 600 = 300 ∧ holdHznNat 1500 = 1200
```

#### far_hold_cost  (`far_hold_cost` (FeedRelayVerify.lean))

Reading: the conclusion compares the held mark with `moveToward s.1 sl.x (gRoom s sl)`, the mark the relay's own landing at the same slot would leave; Core alone does not appear.

`Companions/FeedRelayVerify.lean:14`
```lean
theorem far_hold_cost (s : Nat × Nat) (sl : GSlot) (h0 : s.2 = 0) :
    distNat s.1 sl.x ≤ distNat (moveToward s.1 sl.x (gRoom s sl)) sl.x + sl.fH
```

#### E1  (`ewma_step`)

Reading: the hypotheses are exactly those of the signature; T1S uses it for the EWMA's lag term `L`.

`Companions/FeedRelay.lean:1423`
```lean
theorem ewma_step (e r' a L v : Nat) (he : 0 < e) (hD : distNat e r' ≤ L + v) (hk : (10000 - a) * v ≤ a * L) (ha0 : 0 < a) :
    distNat (ewmaBlendNat e r' a) r' ≤ L ∧ distNat e (ewmaBlendNat e r' a) ≤ ((L + v) * a + 9999) / 10000
```

#### R2  (`held_landing_grow`)

Reading: the hypotheses are `hab : a ≤ b` and `hf : 2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed` (`maxAllowed` in price units, the funding amounts in K units, `ceilK` = price units that hold them); the conclusion bounds `growOf c a K` by 1 for the cap term `K` written in the signature (it contains `reserveOf (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed`). The signature says nothing about a landing outside that term; the sim and e2e count landings beyond the move budget apart as `cut` and do not apply the per-landing check to them (spec §Named-row facts, Cut landings).

`Companions/FeedRelay.lean:980`
```lean
theorem held_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hf : 2 * ceilK (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed
      (stepNat oldP target maxAllowed (reserveOf (ceilK (b / FUND_DEN_NAT)) (ceilK ((c + a) / FUND_DEN_NAT)) maxAllowed))) ≤ 1
```

#### R-GROW  (`grow_le_one`)



`Companions/FeedRelay.lean:697`
```lean
theorem grow_le_one (c a b k : Nat) (hab : a ≤ b) (hk : b / FUND_DEN_NAT ≤ k) :
    (c + a) / FUND_DEN_NAT - c / FUND_DEN_NAT - k ≤ 1
```

#### R-CONS  (`fundRunB_conserve`)



`Companions/FeedRelay.lean:659`
```lean
theorem fundRunB_conserve (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (fundRunB c l).1 * FUND_DEN_NAT + (fundRunB c l).2.1 + (fundRunB c l).2.2.1 * FUND_DEN_NAT = c + (l.map Prod.fst).sum
```

#### R-GAP  (`fundRunB_gap_le`)



`Companions/FeedRelay.lean:672`
```lean
theorem fundRunB_gap_le (l : List (Nat × Nat × Nat)) : ∀ c : Nat,
    (c + (l.map Prod.fst).sum) / FUND_DEN_NAT ≤ (fundRunB c l).1 + c / FUND_DEN_NAT + (fundRunB c l).2.2.2
```

#### Definitions named by the signatures and not copied

These are Nat model functions and constants; each is defined once in `Companions/` at the line shown, and the signatures above use them as written there. `ewmaBlendNat` here is FeedRelay's (namespace `Companions.FeedRelay`), not Toly's `OracleAdapter.ewmaBlendNat` (OA:219), which is a different function.

| name | defined at |
|---|---|
| `SLOTS_8H_NAT` | `Companions/FeedRelay.lean:235` |
| `POS_SCALE_NAT` | `Companions/FeedRelay.lean:236` |
| `FUND_DEN_NAT` | `Companions/FeedRelay.lean:349` |
| `fundStep` | `Companions/FeedRelay.lean:364` |
| `dropOf` | `Companions/FeedRelay.lean:435` |
| `gateRefuses` | `Companions/FeedRelay.lean:712` |
| `holdDtNat` | `Companions/FeedRelay.lean:726` |
| `HOLD_TOL_NAT` | `Companions/FeedRelay.lean:761` |
| `holdHznNat` | `Companions/FeedRelay.lean:763` |
| `stepNat` | `Companions/FeedRelay.lean:908` |
| `fundCapNat` | `Companions/FeedRelay.lean:911` |
| `reserveOf` | `Companions/FeedRelay.lean:931` |
| `moveToward` | `Companions/FeedRelay.lean:1001` |
| `ewmaBlendNat` | `Companions/FeedRelay.lean:1355` |
| `crankHolds` | `Companions/FeedRelay.lean:1956` |

### Named-row facts and what is not claimed (canonical, fix round 12)

Each item is a fact about NAMED sim / e2e rows, with the row selection stated. None is a general bound. Outside §Theorems' premises NO bound on the relay's lag is claimed, neither against the target nor against Core alone; named rows print the lags (INFO). The relay can track a source that moves faster than `fH` per slot faster than Core alone does (sim INFO lines; not a claim), and when the source comes back it can be further from the target than Core alone, with or without the far hold.

- **Counter-example rows** (assert that "relay lag ≤ Core-alone lag + H" is FALSE on the row). Sim: ATK (48 rows from the council r10 traces: the 40 at maxMove 3, 4, 5, 10 and 11 (8 rows each) are counter-examples; the 8 at maxMove 100 are not and are not named), CTRL (2, mm5, far hold off in the sim), TINY (4, 150-1000 atoms), LIN (2). That is 48 rows. Sim `r10claim` (also run inside `both`, so in CI) has 49 rows: these 48 plus FAR-EDGE (1 row, LIN p137000 mm2 v14, 14 atoms), which breaks only the round-10 far bound, not "lag ≤ Core-alone lag + H". Since Core halves the exact move limit (`⌊p0 · maxMove / 20000⌋`, not `⌊maxMove / 2⌋` whole bps) 12 former rows are no longer counter-examples: ZZ (6) and REV-L (4) run as ordinary rows, and CTRL at mm3 (2) is removed, because a CTRL row (the relay without its far hold, which does not ship) asserts nothing but the counter-example, and there the relay is now inside the bound by 5430 and 5124 atoms. The e2e prints the same quantity as a NOTE (`*.vs-core-alone-h-counter` on REV5, REV3, ZZ11, TINY, REVL) and does not assert it.
- **FALL rows** (council r11 #1: the source falls `⌊fF(mark)/2⌋` every slot, funding at the cap). Row selection: ONLY odd maxMove. Sim: 3 Attacker rows (3000 slots at mm5 / mm7 $100, mm9 $123.456789) and 12 Risk rows ($100 mm5 / mm7 / mm9, falling 1000-8000 slots, then 200 flat) = 15 rows; e2e FALL5, FALL7, FALL9 (adaptive to the live mark, per attempt) = 3 rows. Asserted on these 18 rows only: the relay's largest lag ≤ one full move step at the row's start price, `⌊p0 · maxMove / 10000⌋` (sim mm5 $100: 34501 of 50000 atoms; mm9 $123.456789: 55555 of 111111). With Core's old half step (`⌊maxMove / 2⌋` whole bps) the same rows went past it (mm5 $100: 67961 atoms). The relay is NOT closer than Core alone here: Core alone's largest lag is lower on every sim row (mm5 $100, 3000 slots: 9712 atoms), and the relay is further from the target on 6513-8004 of the slots of the 8000-slot rows, because it holds slots to pay the funding that Core alone does not pay at this speed. The old statement (relay's largest lag ≤ Core alone's) held only while Core alone could not follow the source. NOT claimed at even maxMove: no even-maxMove FALL row is in the sim or the e2e.
- **FARB deleted** (fix round 11, PROD-021). The round-10 far-regime bound was fitted to the sim and is not claimed. No far-regime bound replaces it. What is stated in the far regime is `far_hold_cost` (one held slot) and the named rows' printed lags.
- **Funding at Core's speed limit (G8X, sim).** 128 rows ($100 / $1.37 × maxMove 2/4/20/100 × cap 1% / 5 bp per 8h × fall / rise at the dt = 1 half clamp × 4 run lengths). Core alone pays 0 units on all 128 rows (each line prints `Core alone 0`). At the row's START price (the price moves along each row, so this says nothing about later slots): Core's time term `pCap(1)` is above 0 on every row (95 K units a slot at $1.37 and 5 bp per 8h). The relay pays more than 0 on all 128 rows (before it counted K units: on 65); this count comes from running `FeedRelayFundingSim.lean both`, it is not asserted by the sim; the share of the formula the relay collects ranges from 0.8% to just under 100% by row (table: sim `G8X SWEEP`). The sim asserts `relay paid ≥ Core alone paid` on each row, which cannot fail while Core alone is 0. No per-maxMove lag figure is claimed.
- **Cut landings.** The sim and the e2e classify a landing whose price step took Core's move budget below the reserve (units beyond the budget go to the carry up to `carryMaxW = min(capHold, CARRY_MAX_UNITS)`; `fundSplitU` drops the rest, at a cut landing as at any landing) as `cut`, count its unpaid units apart (carried or dropped; sim `cut=`, e2e `*.loss-per-landing` line) and leave it out of the per-landing check. `held_landing_grow` (§Theorems R2) is stated for the landing on the full reserve; where the largest step is under 2 price units nothing can be reserved, and the sim counts those landings apart too (`step<2[..]`) and checks that none loses more than the period's cap plus 1 K unit; no per-landing bound is claimed for a cut landing (a sim row prints `cut=215210615065/881L`, in K units).
- **G8 sweep (G8-T, sim).** 4 rows (G8-T2500 / T4500 / T9000 / T18000: $100, maxMove 2, cap 1% per 8h, maxStaleness 1500, source falling 1.0 bp per slot, rate = cap). The sim line `G8 SWEEP` prints `ok` only when the relay's total paid is the same on all 4 rows (one lump: it does not grow with the run length) and is at least Core alone paid and the cadence-2 paid on each row; otherwise it prints `FAIL` with `NOT-A-LUMP` or `NOT-GE`. That is all the sim asserts here; the printed amounts are not a bound.
- **Prose lock: stated limits** (what `ci/check-funding-claims.py` does not see). Text a program builds at run time from several literals (Lean `++`, `s!` holes, `String.intercalate`): each literal is registered on its own, and the joining code is pinned by the strip check (`ci/feedrelay-code-hashes.txt`: the audit pin 8e5c4965, the sim re-pinned in r17 after edits to string literals only), which fails on any code change unless the pin is regenerated. Which binders of an FC theorem are premises is read from the source text, not from Lean's elaborator. Spec text outside the allow-list section is not registered; it is reviewed by hand. Closed in r17: strings of any length are registered; space, separator, format and blank characters other than U+0020 and TAB (U+00A0, U+200B, U+2028, U+2800, ...) are refused in the scoped files and in this whole spec, and so is every other non-ASCII character that is not on the checker's list of the math and punctuation symbols in use (combining marks, look-alike letters; Greek alpha only as a standalone token), and `\u` / `\x` escapes are refused in the scoped files; the TS lexer must extract exactly what the TypeScript 5.9.3 scanner sees in `client/feedrelay.ts` (`crosscheck`). Changed in r19: the checker no longer approximates its readers with line rules. (1) This spec is parsed by markdown-it 14.1.0 (pinned in `package-lock.json`; `ci/feedrelay_mdscan.mjs`); the checker accepts only the node types heading, paragraph, bullet / ordered list, list item, table, strong, emphasis, inline code, text, soft line break, a link whose visible text is its target, and a code fence whose info string has `lean` as its first word; any other node (HTML, block quote, thematic break, indented code, image, hard break, strikethrough, backslash escape, entity, task item, link reference definition) is refused, headings and tables only at the top level; the headings, the allow-list section, its table rows and every code block (at any nesting) come from that parse, and every code block must be a labelled verbatim copy of the source. `ci/test-md-oracle.py` compares that parse with GitHub's cmark-gfm on a generated corpus of Markdown edge cases (the checker accepts a document only if both parsers agree on its headings, allow-list row ids and code blocks). (2) Every scoped file, the spec, the lock and the code-hash file are read as bytes; a carriage return (also a lone one) or a NUL byte is refused. (3) The Lean files are read by a lexer that must classify every character as Lean's own parser does (`ci/feedrelay_leanscan.lean`, `check-funding-claims.py leancross` on the four scoped Lean files, and `ci/test-lean-corpus.py` on a generated corpus), with the text of an interpolation hole `s!"..{e}.."` read as code; `strip` blanks comment characters instead of deleting them, so line breaks and columns are compared too. (4) The e2e evidence manifest records repo-relative exact paths with the sha256 of the test file and every in-repo module it imports, and the hash of the surfpool feature flags (`ci/feedrelay-evidence.py`). Not covered: a Markdown or Lean construct that markdown-it, cmark-gfm or Lean read the same way but that the generated corpora do not contain; the corpora are finite.

### Funding-claim allow-list (PROC-040 v2, 19 Dec 2026; checked by `ci/check-funding-claims.py`)

Rule: each comment line, each TS string / template literal and each Lean string literal with a visible character in the scoped FeedRelay sources (the checker header lists them), and each line of this section (its heading and sub-headings included), is registered by its exact text and occurrence count in `ci/feedrelay-prose.tsv` with a class: POINTER, PLAIN, OUTPUT (Lean strings) or FC-n. The lock lists the lines of a file in the order of their first occurrence: a registered line moved to another place fails until the lock is regenerated.
A comment line of class FC-n is `[FC-n]` and the sentence of row FC-n of the table, word for word; a Lean string of class FC-n holds the row id and the quoted assertion, and no other text that the screen reads as a claim. Each row names exactly one theorem (`thm:<name>`) or sim row (`row:<id>`).
For a theorem the premises cell quotes, verbatim, every premise binder of the Lean signature (any binder that does not bind data: hypotheses, capitalised Prop binders, instance binders) and no other, plus `spec §Theorems <id>` when the theorem has one or the phrase `no §Theorems id, stated by its own Lean signature`; the conclusion cell is the Lean text after the binder colon, and the sentence is exactly `<name>`: if `P1` and `P2`, then `C`. For a row the premises cell is exactly `the <N> named rows of "<label>" only`, with `<label>` a bold item label of this spec; the conclusion cell is the assertion text found on one sim / e2e line with the row id, and the sentence is exactly `<id>: <assertion>`.
A row is true as stated or it is deleted. `e2e/feedrelay-*.ts` are not in this scope; `e2e/feedrelay-e2e.ts`, `e2e/feedrelay-longrun-e2e.ts` and `e2e/feedrelay-atk-r8-e2e.ts` are bound by hash to the committed runs in `ci/feedrelay-evidence.txt`.

| id | sentence (exact) | theorem / row | premises | conclusion |
|---|---|---|---|---|
| FC-1 | `pCap_zero_below_G`: if `dt * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G | `(h : dt * (oldP * mf) < FUND_DEN_NAT)`; no §Theorems id, stated by its own Lean signature | `pCapNat oldP mf dt = 0` |
| FC-2 | `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0`. | thm:pCap_unfundable | `(h : maxStal * (oldP * mf) < FUND_DEN_NAT)`; no §Theorems id, stated by its own Lean signature | `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0` |
| FC-3 | G8X: relay paid >= Core alone paid on every row | row:G8X | the 128 named rows of "Funding at Core's speed limit (G8X, sim)" only | `relay paid >= Core alone paid on every row` |
| FC-5 | G8 SWEEP: relay paid equal on every row, and >= Core alone paid and >= cadence-2 paid on each row | row:G8 SWEEP | the 4 named rows of "G8 sweep (G8-T, sim)" only | `relay paid equal on every row, and >= Core alone paid and >= cadence-2 paid on each row` |

### Conflict with Toly's AMM liquidity [V]
- `OracleAmmMatcher` pins `mkt.oracleAuth` to the OracleAdapter PDA by sha256 (OAM:540-566, :719-724). `PercolatorVault` builds on OAM slots and rejects Custom feeds (PV:530, 583, 820).
- So a **relay-as-oracleAuth market cannot use Toly's AMM, nor an Earn vault whose matcher is that AMM** (another matcher: §Known conflict). On launcher markets, the relay's premium funding and Toly's AMM liquidity are mutually exclusive per market.
- **Reversible default (keeps current product behaviour where it exists):**
  - majors with Toly AMM/Earn use the OracleAdapter class (at the release pin: funding from the same trade premium for every slot since the last update, `fundingBpsPerStep` above 0 turns it on);
  - long-tail / own-maker launcher markets use the relay class with premium funding.
- **dep K5 (new sub-item K5b)**: whether majors should give up Toly AMM for premium funding.
- Our release oracle_adapter has a premium mode since percolator-lean#412, so a market with Toly's AMM gets premium funding too. Upstream does not have it.

### Funding model theorems F1-F5 (carry-free model; no lemma links it to the code)
The theorems below are about the pure `Nat` model `relayRate`, `relayFund` (definitions verbatim below); `relayFund`'s `capCore` is a free parameter, so F1 bounds the model's payment by whatever cap is passed, not by Core's cap. The model has NO stored carry, NO netting of an accrual against a carry, NO premium averaging and NO reserve. No lemma links it to `handleCrank`. They state nothing about what the relay sends on chain; that is the Funding amount and Carry text above. Link lemmas (`fundSplitU_eq`, `gateRefusesU_eq`, `pricePlanU_eq`, `ewmaBlendU64_eq`, ...) relate runtime pieces to models, each under its own hypotheses (§Theorems scope).

`Companions/FeedRelay.lean:245`
```lean
def relayRate (premPos : Bool) (premAbs dead mult base cap : Nat) : Bool × Nat :=
  let mag := (premAbs - dead) * mult / 10_000
  if premPos then (true, min (mag + base) cap)
  else if base ≥ mag then (true, min (base - mag) cap)
  else (false, min (mag - base) cap)
```

`Companions/FeedRelay.lean:251`
```lean
def relayFund (empty off : Bool) (oldP rate dt capCore : Nat) : Nat :=
  if empty ∨ off ∨ rate = 0 then 0
  else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT / K_SCALE_NAT)) capCore
```

F1 `relay_fund_le_cap`: `Companions/FeedRelay.lean:267`
```lean
theorem relay_fund_le_cap (empty off : Bool) (oldP rate dt capCore : Nat) :
    relayFund empty off oldP rate dt capCore ≤ capCore
```

F3 `relay_fund_zero_when_empty`: `Companions/FeedRelay.lean:275`
```lean
theorem relay_fund_zero_when_empty (off : Bool) (oldP rate dt capCore : Nat) :
    relayFund true off oldP rate dt capCore = 0
```

F4 `relay_rate_bounded`: `Companions/FeedRelay.lean:256`
```lean
theorem relay_rate_bounded (premPos : Bool) (premAbs dead mult base cap : Nat) :
    (relayRate premPos premAbs dead mult base cap).2 ≤ cap
```

F2a `relay_sign_pos`: `Companions/FeedRelay.lean:288`
```lean
theorem relay_sign_pos (premAbs dead mult base cap : Nat) :
    (relayRate true premAbs dead mult base cap).1 = true
```

F2b `relay_sign_neg`: `Companions/FeedRelay.lean:293`
```lean
theorem relay_sign_neg (premAbs dead mult base cap : Nat)
    (h : base < (premAbs - dead) * mult / 10_000) :
    (relayRate false premAbs dead mult base cap).1 = false
```

F5a `relay_rate_mono`: `Companions/FeedRelay.lean:302`
```lean
theorem relay_rate_mono (a1 a2 dead mult base cap : Nat) (h : a1 ≤ a2) :
    (relayRate true a1 dead mult base cap).2 ≤ (relayRate true a2 dead mult base cap).2
```

F5b `relay_fund_mono`: `Companions/FeedRelay.lean:310`
```lean
theorem relay_fund_mono (empty off : Bool) (oldP r1 r2 dt capCore : Nat) (h : r1 ≤ r2) :
    relayFund empty off oldP r1 dt capCore ≤ relayFund empty off oldP r2 dt capCore
```

### Tests
See §Tests above: each row's assertion is its own source line, and this spec does not restate it.

### Custom money logic not covered by Toly's proofs (funding)
- The rate formula (deadband, multiplier, base, clamp) and the `fundK` sizing.
- Core's own check refuses a `fundE6` above its `fundCap` (SO:217-229); at the release pin amount and cap are K units. The relay's `fundK` is `min(oW, fundCap)` or, on a market with a reduced side, less (`wholeFunding`, `payerCharge`, `payerExtra`, `fundSplitU`; L2 `fundSplitU_eq`), within Core's K-unit cap (`relay_fundK_le_core_cap`). What Core does with an accepted amount is Core's code, not examined here.
- The relay picks the direction: `fundSign` is the direction of the netted owe (`oDir`), or 0 when `fundK` is 0 (`handleCrank`, FR:2586; e2e rows FR-S1, FR-S2, FR-K2).
- Upgrade trust: same as the halt (K4: freeze or timelock).

### Launcher interaction
- `LongTailVault.checkRelayOracle` requires the relay cfg version `RELAY_VERSION` (`badRelayVer` 1124, LongTailVault.lean:911) and the relay's own accepted type set, Pyth only (1120), before the PDA chain (CI: `ci/check-ltv-relay-native.lean`, 7 cases, run by `ci/check-identity-rule.sh`).
- `Launcher.checkRelayOracle` (Launcher.lean:2390-2426) requires the cfg version `RELAY_VERSION` (`badRelay`) and, for the relay class: Pyth push sources only (otherwise `feedNotAllowed` 914 for an owner outside the allowlist or the Chainlink type, `notPinnable` 1131 for a Switchboard source whose owner passes the allowlist); the relay cfg owned by `cfg.feedRelayProg`, mode 1, bound to the market, guardian = `protocolOwner`, canonical age / conf / EWMA terms, `multBps` within `CANON_MIN_MULT_BPS`..`CANON_MAX_MULT_BPS`, `minFundDt` within `CANON_MIN_FUND_DT`..`CANON_MAX_FUND_DT` and `2·minFundDt ≤ maxStaleness`, and the relay's source a live entry of the launcher's own FeedRegistry (same identity rule as the relay root).
