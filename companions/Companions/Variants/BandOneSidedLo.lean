/-
  Companions.Launcher
  Percolator market launcher + trade-fee splitter, a companion program over UNMODIFIED
  Toly Core (`percolator-lean` d8dee78), written in the style of his companions
  (`RewardModule`, `InsuranceModule`, `EwmaOracle`): zero admin after init, client
  pre-created program-owned accounts that must sign their own initialization,
  a PDA authority derived from a record key, raw CPIs into Core.

  Why a companion can capture fees at all (Core facts, d8dee78):
  - Core Op 2 `CreateMarket` reads no signer; `rewardRecipient` is an immutable birth field
    (`Core/SimpleOps.lean:66-143`, stored at `:137`).
  - 100% of every trade fee is credited to `Market.rewardAccrued` (`Core/Kernels.lean:857-860`).
  - Only `rewardRecipient` may claim it, by signing Core Op 21 `ClaimReward`
    (`Core/VaultOps.lean:243-272`; amount `0` means "everything", `:263`).
  So a market whose `rewardRecipient` is a PDA of this program pays its fees ONLY through
  this program's `Distribute`, which splits them by a ratio frozen at market birth.

  Instructions (1-byte opcode), v2:
  0. `InitLauncher` — one-shot, immutable: `(percProg, dex, quoteMint, protocolOwner, insModuleProg,
     oracleAdapterProg, protocolBps, bufferBps, minTradeFeeBps, bufCooldown, bufDelay, allowed feed owners)`.
  1. `LaunchMarket` — creator signs; CPIs Core Op 2 with `rewardRecipient = splitPda`
     (`["lspl", rec.key, bump]`, verified by SHA-256 like `RewardModule.verifyRewAuthPda`),
     `maxFrontBps = 0` (insurance fronting OFF, RC rule), `insuranceAuth = 0`,
     `bufferAuth = ` Toly's InsuranceModule buffer pool PDA `["buf_pool", mkt, cooldown(, delay)]`
     (stake-as-first-loss, IM unmodified) and `tradeFeeBps >= minTradeFeeBps`;
     records `(cfg, market, marketId, creator, protocolBps, bufferBps)` in a fresh `MarketRecord`.
  2. `Distribute` — permissionless; reads `avail = mkt.rewardAccrued`, pays
     `p = ⌊avail · protocolBps / 10000⌋` to a token account of `protocolOwner`,
     `b = ⌊avail · bufferBps / 10000⌋` back into the market's buffer (Op 21 to a splitter-owned
     token account, then Core Op 24 `DepositBuffer` signed by the splitter: staker yield), and
     `avail - p - b` to a token account of the creator. A zero share is skipped (Core reads
     amount `0` as "claim everything"). Op 24 needs ACTIVE/WINDDOWN (VaultOps.lean:191), so on a
     RESOLVED market `b := 0` and the creator receives the remainder.
  3. `Activate` — permissionless: marks the record `verified` once the market's `oracleAuth` is
     the PDA `["orac", adapterCfg]` of the pinned OracleAdapter program, that adapter is bound to
     this market, and its pinned feed owner is on the launcher's allowlist.
  4. `BindVault` (v3) — one-shot, signed by `protocolOwner` (v5): pins the Core portfolio of a Toly
     `PercolatorVault` that lists this market. From then on `Distribute` also pays
     `l = ⌊avail · lpBps / 10000⌋` into that portfolio by Core Op 6 `DepositCollateral` (a pro-rata
     donation to the vault's LPs, `PercolatorVault.pv_donation_attack_unprofitable`).

  v5 (council lean-launcher-r1 fixes, 14 Dec 2026):
  - F1: `BindVault` needs the `protocolOwner` signature, and the vault must be public (`depositCap = 0`)
    with `lockupSlots >= cfg.minLpLockup` (no stranger/creator pre-emption, no private vault).
  - F2: `InitLauncher` must be signed by the launcher program's upgrade authority (read from its
    BPF-upgradeable `ProgramData`), so every cfg owned by this program id is ours; bounds on all params.
  - F3: a leg that cannot be paid is never given to the creator: the LP leg is held in Core
    (`Market.rewardAccrued`, claimable only by `splitPda`) and counted in `record.heldLp` until a vault is
    bound; on a RESOLVED/TOMBSTONED market the buffer leg goes to the protocol. The creator's amount is
    the same whether or not the other legs are deliverable (`plan_creator_independent`).
  - F4: `minLpLockup >= LP_LOCKUP_FLOOR` slots on the bound vault: Toly's `WithdrawVault` refuses a
    withdrawal before `lastDepositSlot + lockupSlots` (PercolatorVault.lean:1392-1393), which closes the
    same-slot deposit → Distribute → withdraw skim of the LP donation.
  - F5: `LaunchMarket` pins `oracleAuth` at birth to the PDA of a named oracle cfg under Toly's
    OracleAdapter (class 0) or our FeedRelay (class 1); `Activate` then only accepts that cfg.
  - F6: `Distribute` computes its amounts with the pure `plan*` functions; the theorems are about them.

  v6 (council lean-launcher-r2 + FeedRelay r1 #3 fixes, 14 Dec 2026). Deploy at a FRESH program id.
  - r2 #1 (veto): `Activate` checks the whole price path of the pinned oracle, not only the base feed owner:
    every leg (base, and quote when `FLAG_HAS_QUOTE`) is Pyth V2 / Chainlink / Switchboard with an allowlisted
    owner, a Pyth leg pins its feed id; age, confidence and EWMA terms are canonical; no Hybrid After-Hours; a
    smoothing adapter is unseeded (`checkAdapterOracle`). `BufferTranche` reads `record.verified`, so it inherits this.
  - FeedRelay r1 #3: the relay class checks the relay's birth terms against the same canonical ranges, plus
    `multBps` and `minFundDt < mkt.maxStaleness` (`checkRelayOracle`).
  - r2 #2: `BindVault` needs live LP shares in the vault; `Distribute` reads the bound vault and keeps the LP bucket
    in Core while it has none (no donation into dead shares).
  - r2 #4: the LP bucket drips into the vault, `min(dt, lpDripSlots) / lpDripSlots` of it per Distribute
    (`plan_drip_bound`), so a deposit just before a Distribute cannot take the held lump.
  - r2 #5: `checkCfg` requires cfg version 6; on a terminal market with no vault bound the LP bucket goes to the
    protocol, so `rewardAccrued` can always reach 0 (Core market close).
  - Proof count (r2 LOW): 20 public theorems, 14 numbered (THEOREM 1-14) plus 6 lemmas (`launcher_layout_sizes_valid`,
    `bpsShare_toNat`, `dripShare_toNat`, `planCreator_toNat`, `lpBucket_toNat`, `drip_le`); all standard axioms only
    (logs/axioms-launcher-v6.log).

  v7 (council lean-launcher-r3 fixes, 15 Dec 2026). Deploy at a FRESH program id. Root cause of the r2/r3 vetoes: pinning a
  feed by its owner PROGRAM (and a Pyth feed id) is not pinning its IDENTITY; anyone can create, post or reconfigure a feed
  under the Chainlink store / Switchboard / Pyth receiver programs. v7 pins identity:
  - Feed registry (r3 #1, #2): one `FeedRegistry` per cfg (pinned at InitLauncher) lists exact feed ACCOUNTS. Only
    `protocolOwner` registers (`RegisterFeed`) or retires (`RetireFeed`) them. Registration reads the account: a Pyth leg must be
    the push-oracle price-feed PDA `[shard u16 LE, feed_id]` under the cfg-pinned push program (`verifyPushPda`; only the push
    oracle writes it, monotonic in publish time, anyone may refresh it), never a keypair `PriceUpdateV2`; Chainlink snapshots the
    store feed's owner and writer, Switchboard its authority and feed_hash. `Activate` requires every leg (adapter base and
    quote, relay source) to be a live registry entry with the same account, owner, type and Pyth feed id and an unchanged
    controller (`checkRegisteredLeg`); a permissionless `Unverify` clears `verified` once an entry is retired or a controller
    changed. Anything else still launches and trades on Core, UNVERIFIED.
  - Mark terms (r3 #3): `Activate` bounds Core `maxStaleness`, `maxMoveBps` (> 0), the Core funding cap and the adapter
    `fundingBpsPerStep` (`checkMarkTerms`); the relay class needs `2 * minFundDt <= maxStaleness`, FeedRelay's own bound (r3 #9).
  - Dead shares (r3 #4): `BindVault` proves `seedReceipt.shares + DEAD_PV_SHARES == totalShares` (the vault's dead shares are
    exactly 1,000), so `totalShares > DEAD_PV_SHARES` in `Distribute` means a live LP exists.
  - Drip after a gap (r3 #5): one Distribute pays at most `min(dt, minLpLockup) / lpDripSlots` of the bucket, with
    `lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup` (`plan_drip_capped`: at most 1/8 per call); a tail of at most
    `lpDripSlots` atoms is paid whole so the bucket reaches 0 (`plan_dust_drains`).
  - Terminal market (r3 #6): no live LP on a RESOLVED/TOMBSTONED market sends the LP bucket to the protocol.
  - Proof count: 24 public theorems (16 numbered, THEOREM 1-16, plus 8 lemmas); standard axioms only (logs/axioms-launcher-v7.log).

  v8 (council lean-launcher-r4 fixes, 15 Dec 2026). Deploy at a FRESH program id. r4 veto: v7 checked WHO feeds the oracle and the
  mark TERMS, never the mark itself; a creator's `initPrice` (3x the feed), held in place by a trade before the first crank, became the
  mark of a market labelled verified and crawled to the feed at `maxMoveBps` per crank.
  - Mark state (r4 #1, veto): `Activate` reads the registered leg(s) NOW with Toly's own parser (`OracleAdapter.parseOracleFeed`:
    fresh, confidence within the oracle cfg's bound, feed id), computes the price the oracle cfg targets (base, or base / quote as
    the adapter's Crank does; the relay's source) and requires the Core mark within ONE Core clamp step of it
    (`|mark - spot| <= mark * maxMoveBps / 10000`, `checkMarkSynced`, THEOREM 17), so the next crank reaches the feed. A smoothing
    oracle's EWMA must be unseeded or within the same step of the spot (replaces v6's `ewmaPrice == 0`, so a market can be re-activated).
    Order does not matter: an empty market at a creator price must be cranked (Core fast-snaps it to the feed) before `Activate`;
    a market with OI held at a creator price stays unverified until the clamp has walked the mark to the feed.
  - Verified = Pyth push feeds only (r4 #2): a Chainlink store feed's price is controlled by its store owner (transferable without a
    feed byte changing) and a writer that can be swapped and restored in one transaction; a Switchboard feed's by its authority and an
    unpinned queue and config. Neither can be pinned by account bytes, so `RegisterFeed` refuses them (`notPinnable` 1131) and
    `Activate` refuses any non-Pyth leg or relay source. They can return once a controller model exists. `ctlState` keeps its
    Chainlink/Switchboard branches (FeedRelay's identity rule is kernel-checked equal to it, ci/check-identity-rule.lean).
  - Re-attest (r4 #4): `RefreshFeed` (Op 8, `protocolOwner`) re-validates entry `idx` against the live account (owner allowlisted,
    Pyth format, same feed id, still the push PDA) and makes it live again (a retired entry can be revived; its slot is reused).
    Re-`Activate` after `Unverify` works (the EWMA rule above).
  - Live LP floor (r4 #5): the LP leg pays a bound vault only while it has at least `LP_MIN_LIVE_SHARES` (100 x the dead shares)
    live shares, so dead shares take under 1% of any drip; `BindVault` needs the same.
  - Proof count (v8): 26 public theorems (17 numbered, THEOREM 1-17, plus 9 lemmas).

  v9 (council lean-launcher-r5 fixes, 15 Dec 2026). Deploy at a FRESH program id. r5 veto: a verified mark could freeze. Core's step
  `⌊mark · maxMoveBps / 10⁴⌋` (halved to `maxMoveBps >> 1` when cranks land in consecutive slots) is 0 for a low price at a small
  `maxMoveBps`; with OI open the mark then never moves, whatever the feed does.
  - Clamp resolution (r5 #1, veto, and the LOW [5000, 10000) band): `Activate` requires a nonzero Core step at the HALVED rate, at the
    mark and at the feed (`resolvedU`: `p · (maxMoveBps >> 1) >= 10⁴`), refused `markResolution` 1132. A verified market whose mark
    later loses it (or whose Core status leaves ACTIVE) is un-verified by anyone with `UnverifyMark` (Op 9). THEOREM 19: with
    resolution, every crank moves the mark toward the target by at least one unit, without overshoot (Toly's `clampedStepNat`).
  - EWMA at Activate (r5 #2): a seeded EWMA must be within HALF a Core step (`mv >> 1`) of the raw base reading now (unseeded is
    still fine: the first crank seeds it from the feed). v8's full step let a creator's `initEwma` stand up to 1% off; under the
    canonical terms each later crank at least halves the rest (THEOREM 21). Honest flow unchanged: InitAdapter + Crank + Activate
    in one tx; a re-activation is [Crank, Activate] in one tx (the crank's blend brings a lagging EWMA inside the band).
  - EWMA terms (r5 #3): `alpha ∈ [CANON_MIN_ALPHA_BPS = 5000, 10⁴]` and the outlier clamp off or `alpha · maxDev >= maxMoveBps · 10⁴`,
    so one crank of the EWMA either halves its distance to the feed or closes at least one Core step of it (THEOREM 21); the
    EWMA is never slower than Core's own clamp (v8's floors, alpha 100 / maxDev 10, crawled 10 ppm per crank). Core's clamp stays
    the anti-manipulation smoothing.
  - Code ties (r5 #4): the Activate checks are the pure `withinStepU` / `resolvedU` / `ewmaTermsU`, each proven equal to its `Nat`
    statement (`withinStepU_iff`, `resolvedU_iff`, `ewmaTermsU_spec`); THEOREM 18 shows a synced mark's next full-step crank lands
    on the feed in Toly's `clampedStepNat` (replaces the v8 lemma that restated its hypothesis); THEOREM 20 ties Toly's
    `ewmaBlendU64` to its `Nat` reading. No claim of "two cranks" at consecutive slots (false for odd `maxMoveBps`).
  - Core status (r5 #6): `Activate` needs the Core market ACTIVE (`mktNotActive` 1133).
  - Proof count: 38 public theorems (21 numbered, THEOREM 1-21, plus 17 lemmas); standard axioms only (logs/axioms-launcher-v9.log).

  v10 (council lean-launcher-r6 fixes, 15 Dec 2026). Deploy at a FRESH program id. r6 veto: v9 detected ONE cause of a frozen mark
  (Core's step 0), not the symptom. Any other reason the oracle's crank is refused after Activate (the feed above Core's MAX_PRICE, a
  confidence wider than a creator-chosen bound, a stale feed, Core's OI notional cap, a relay halt) left a verified, listable,
  tradable market at a mark that no longer follows the feed, and `UnverifyMark` refused to clear it.
  - Symptom first (r6 root, #1, #2, LOW #5): one pure rule `markLiveU`: ACTIVE, the mark updated by its oracle within
    `CANON_MAX_MARK_AGE` (150 slots, ~60 s, the canonical feed age), the mark at most `CANON_MAX_MARK`, resolution with headroom.
    `UnverifyMark` (Op 9, anyone) clears `verified` exactly when it is false (THEOREM 24: a stale mark, whatever stopped it;
    THEOREM 25: a mark above the cap); `Activate` checks every clause (THEOREM 23), refusing a stale mark (`markStale` 1135); the
    client's `isOurMarket` applies `markLive` at the current slot and drops the label at once. With Toly's adapter unmodified a
    mark can still stop (upstream refusals are by design); what v10 guarantees is that a verified mark that stops updating is
    un-verifiable by anyone within 150 slots and is never labelled ours by the client after that.
  - Relay class age limit (`markAgeLimitU`, THEOREM 26): FeedRelay legitimately holds cranks (relay r7+: a successful crank without the
    Core CPI) while `dt < holdDt = maxStaleness - maxStaleness/8` (a flat source, funding owed, cap-limited holds), so its limit is `maxStaleness -
    maxStaleness/16` (282..1407 slots for canonical `maxStaleness`): above the hold window, below Core's Op 14 wind-down. The
    adapter class cranks every slot and keeps 150.
  - Ceiling (r6 #1, veto): `Activate` refuses a mark or feed above `CANON_MAX_MARK` = MAX_PRICE / 2 (`markHeadroom` 1134), and
    `UnverifyMark` clears `verified` once the mark passes it, before the mark can reach the ceiling.
  - Two-sided oracle terms (r6 #2, both classes): `maxFeedAge` / `maxSourceAge` equal the canonical 60 s, `maxConfBps` in
    [`CANON_MIN_CONF_BPS` = 50, 200] (a creator's 1-3 bps bound let Activate pass on a tight print and then refused every wider one).
  - Seeded EWMA (r6 #3): within half a Core step AND within the base leg's published confidence of the raw feed. THEOREM 18's doc
    now says the crank lands on its TARGET (the EWMA blend when alpha > 0), which `Activate` keeps inside the feed's confidence.
  - Resolution headroom (r6 #4): `Activate` needs Core's halved step >= 2 at the mark and the feed (`headroomU`), so the price can halve
    before the step is 0 (THEOREM 22), and `UnverifyMark` fires on losing headroom, while the mark still moves.
  - Proof count (v10): 47 public theorems (26 numbered, THEOREM 1-26, plus 21 lemmas); standard axioms only (logs/axioms-launcher-v10.log).

  v10 r7 revision (council lean-launcher-r7: FAIL 6.7, no veto, 15 Dec 2026). Same cfg / record layout and `LAUNCHER_VERSION` 10;
  a new ELF (the hash is the revision). Four findings:
  - Seeded EWMA (r7 #1, G3): `Activate` needs an adapter's seeded EWMA to EQUAL the raw base feed (`checkMarkSynced`, `markOffFeed`
    1130), no tolerance: v10's `min(conf, half step)` let a creator's `initEwma` pull an on-feed mark 24/12/6/3 bps off over four cranks.
    THEOREM 28: with EWMA == raw the crank's outlier clamp and blend are the identity, so the crank targets the feed. Unseeded (0)
    passes (the first crank seeds it from the feed: honest [Crank, Activate] gives equality); the ceiling blend reaches equality on a flat feed
    with every-slot cranks (the keeper duty of THEOREM 24). On a feed that ticks before EVERY crank the EWMA lags by about a tick and
    `Activate` is refused until it settles (accepted: it costs the ticker a Pyth update per slot, moves no money, leaves the label off).
    A relay cfg has no `initEwma` (only its Crank writes `ewmaPrice`), so the relay class has no EWMA clause.
  - Deviation (r7 #2; r8: replaced by the distance band `markBandU`): `trackingU` (THEOREM 27): the mark is within `CANON_MAX_DEV_SLOTS` (150) slots of Core's own catch-up rate
    `⌊p · ⌊mv/2⌋ / 10⁴⌋` per slot of the price the registered oracle targets. `UnverifyMark` (Op 9) in its EXTENDED form (oracle cfg + live
    feed accounts appended, `adapterSpot` / `relaySpot`, the same reader as Activate) clears `verified` when it fails; anyone may send it.
    `Activate`'s one-step mark check implies it (THEOREM 27). It catches a mark that still moves but is far from the feed (r7 A3: mv 2, feed
    -10%: 1013 bps off, age 1). The 3-account Op 9 keeps the state rule only.
  - Relay class window (r7 #3): kept at `ms - ms/16` and documented exactly: FeedRelay legitimately refuses cranks for up to
    `ms - ms/8` slots, so a flat 150 would strip honest relay holds. What it cannot hide is a frozen relay mark under a MOVING source: the
    deviation rule clears that as soon as the gap exceeds 150 slots of catch-up, long before the age window ends.
  - On-chain byte (r7 #4): `verified` never expires on its own (only `Activate` / Op 7 / Op 9 write it). BufferTranche `InitTranche` no longer
    trusts the raw byte: it also requires `markLiveU` of the Core market (status, mark age against the class limit, ceiling, headroom).
    A deviation-only strip needs the feed, which `InitTranche` cannot read; consumers that need it send the extended Op 9 first or use the client
    (`isOurMarket` now needs `feedData`).
  - Proof count: 51 public theorems (THEOREM 1-28); standard axioms only (logs/axioms-launcher-v10r7.log).

  v10 r8 revision (council lean-launcher-r8: FAIL 4.2, 1 veto, 15 Dec 2026). Same cfg / record layout and `LAUNCHER_VERSION` 10; a new ELF.
  - Distance, not catch-up time (r8 #1, HIGH): r7's `trackingU` bounded how long Core's clamp needs to catch up (150 slots x `⌊mv/2⌋` bps of
    the mark: 1.5% at mv 2, 75% at mv 100; a mark at 3.81x its feed kept the label). Replaced by ONE protocol constant
    `CANON_MAX_MARK_DEV_BPS` = 200 and `markBandU`: `|mark - spot| · 10⁴ ≤ 200 · spot`, the mark within 2% OF THE SOURCE PRICE the pinned
    oracle reads now, for every `maxMoveBps` (THEOREM 29 `band_bounds`). `Activate`'s one-step check implies it (THEOREM 30
    `within_step_band`: at most 1.0102% at mv 100), so a fresh label is never strippable in its own slot. `UnverifyMark` (Op 9) extended form
    clears `verified` exactly when it fails; anyone may send it; `Activate` re-grants once the mark is back within one step.
  - Relay class (r8 veto): the same band, measured against the relay's Pyth SOURCE (`relayClassRead`), not the relay's EWMA or last push:
    FeedRelay fix5 lands one price crank per `ms - ms/8` on a trend at rate == cap, and the age window (`ms - ms/16`, unchanged) never fires;
    the band strips the label once the held mark is 2% behind. Separable: one reader per class (`adapterClassRead` / `relayClassRead`) and
    one dispatcher (`oracleReadNow`); the adapter path does not use the relay code, and a cfg with `feedRelayProg = 0` has no class-1 records.
  - One rule for every consumer (r8 #3): `verifiedNow` = `markLiveU` AND `markBandU` against the live oracle; BufferTranche `InitTranche`
    calls it (accounts 15-18: launcher cfg, oracle cfg, legs) instead of `markLiveU` alone. The client mirrors it (`markBandOk`,
    `oracleSpotChecked`: key, owner, format, feed id, freshness, confidence as the chain reads the legs, r8 LOW #5).
  - Proof count: 52 public theorems (THEOREM 1-26, 28-30; THEOREM 27 and `trackingU_iff` removed with `trackingU`); standard axioms only
    (logs/axioms-launcher-v10r8.log).

  v10 r9 revision (council lean-launcher-r9: FAIL 7.83, 0 vetoes, 15 Dec 2026). Same cfg / record layout and `LAUNCHER_VERSION`; a new ELF.
  - Unreadable price (r9 #4, owner decision): the pinned oracle is read in one of three classes (`READ_OK` / `READ_GAP` /
    `READ_UNREADABLE`, `legRead`, `adapterRead`, `relayRead`, `oracleReadNow`). Op 9 extended strips when the price is genuinely
    unreadable: older than the grace `graceAgeU maxAge` = 2 x 60 s = 120 s (r11: `maxAge + 120 s` = 180 s), confidence wider than the cfg's bound, a base / quote ratio
    outside `(0, MAX_PRICE]`, or a halted relay (THEOREM 31). A plain gap (60-120 s) never strips (THEOREM 32: no flapping on 66 s Pyth
    gaps). Identity first: a forged or wrong leg (key, owner, format, feed id) still fails the transaction and never strips. `Activate`
    and `verifiedNow` keep `maxAge` = 60 s (THEOREM 34b: a gap is not verified now).
  - One decision function each (r9 #6, U6): Op 9 = `unverifyDecideU` (THEOREM 33: on a readable price it strips exactly when the band
    fails; numeric form: a kept readable label is within 2% of the source), `verifiedNow` = `verifiedRuleU` (THEOREM 34: what BufferTranche
    admits, Op 9 cannot strip). One Toly parse per leg at the grace age; the 60 s test on the same bytes (THEOREM 36 `pyth_age_split`).
  - Proof count: 61 public theorems (THEOREM 1-26, 28-36); standard axioms only (logs/axioms-launcher-v10r9.log).

  v10 r10 revision (council lean-launcher-r10: PASS WITH NOTES 7.6, 0 vetoes, 15 Dec 2026; owner decision PROD-009 refines PROD-007). Same cfg
  / record layout and `LAUNCHER_VERSION`; a new ELF. No new state.
  - PROD-009: one wide-confidence or otherwise unreadable print does NOT strip an honest label at once. Op 9 strips on the oracle only when no
    readable in-band price has existed for longer than the 120 s grace, derived from the feed's own publish time: the pinned account's print
    is older than the grace (`pastGraceU`; the Pyth push oracle only overwrites with a newer publish time, so no print of any kind is newer;
    THEOREM 38 `unverify_strip_prod009`; r11: the premise is the push oracle, not the receiver, and the threshold is `maxAge + 120 s`). A bad print inside the grace (confidence wider than the bound, a price Toly cannot scale or outside
    `(0, MAX_PRICE]`, an out-of-range ratio, a publish time ahead of the clock) is `READ_GAP` (keep; `verifiedNow` false). A RUN of bad prints
    strips through the state rule: Toly's Crank refuses each one (feedWideConf / invalidParams / feedStale), so the Core mark stops, and Op 9
    judges its age at `unverifyAgeLimitU` = 2 x 150 slots for the adapter class (THEOREM 34c: `verifiedNow` and `Activate` keep 150).
    ASSUMED: an honest crank lands whenever a readable price allows, and a slot is ~400 ms (300 slots ~ 120 s; r11: 316 slots, >= 120 s at
    >= 380 ms slots, and the relay class too, see v10 r11 below). Exact edges (r10): 119 / 120 s keep,
    121 s strips (`grace_edges`); confidence equal to the bound is readable, one E6 unit over is a bad print; mark age 300 keeps, 301 strips.
  - Reader (council r10 #1): `legRead` no longer calls Toly's `parseOracleFeed`; it checks identity and format exactly as he does (key, owner,
    length, discriminator, verification level, pinned feed id: still a revert, so a forged account never strips), then reads the print with no
    further revert: his freshness test (`tolyFreshU` + posted slot), his scaling and range as one pure function (`pythScaleU`, THEOREM 37
    `pyth_scale_range`), the cfg's confidence bound. `relayRead` reads the pinned relay cfg's `halt` byte FIRST (a halted relay strips
    whatever its source holds; a halt is the guardian's act, not a print, so the grace does not apply to it).
  - Future publish time: a print more than 30 s ahead of the cluster clock fails Toly's test (his Crank refuses it, `feedStale`), so it is a
    bad print: Op 9 keeps the label (never past the grace), `verifiedNow` is false, and a lasting run strips by the 300-slot state rule.
  - Relay cfg version (FeedRelay lane fix6 hand-off): `checkRelayOracle` (Activate) requires `FeedRelay.RELAY_VERSION`.
  - Equivalence of the owner / size pins in `adapterClassRead` / `relayClassRead` (r9 argument) is VERSION-DEPENDENT: it holds because
    OracleAdapter d8dee78 (InitAdapter, Crank) and FeedRelay ops 0-6 (InitRelay, Push, SetHalt, Crank, InitRoot, RegisterSource,
    RetireSource; relay cfg version 3) cannot close, reallocate or reassign a cfg account. A program upgrade that adds such an op must
    re-establish it (the pins stay as defence in depth). r11 (council r11 #2): the grace on the publish time (path A) also depends on the
    Pyth push oracle program (newer-only writes to its price-feed PDAs); see v10 r11.
  - Relay class (r10): Op 9's age limit stayed `markAgeLimitU`; a bad source inside the relay's heartbeat window (`holdDt`..`ms - ms/16`)
    could strip through the state rule before 120 s. Closed in r11 (below): the relay class gets the same 120 s rule.
  - Proof count: 69 public theorems (THEOREM 1-26, 28-38 and lemmas; r9's THEOREM 35 `leg_class_spec` / 36 `pyth_age_split` replaced with
    the per-print rule); standard axioms only.

  v10 r11 revision (council lean-launcher-r11 lite: FAIL 7.4, 0 vetoes, G3 partial for the relay class, 15 Dec 2026; owner decision PROD-011:
  relay-class markets, oracle = our FeedRelay with real premium funding, SHIP in the beta). Same cfg / record layout and `LAUNCHER_VERSION`;
  a new ELF. No new state. Op 9 only: `Activate`, `verifiedNow` (BufferTranche `InitTranche`) and the client keep `markAgeLimitU` and the
  60 s `maxAge` (fail closed; their decisions are unchanged).
  - PROD-009 for BOTH classes (r11 #1): Op 9 strips an honest label on the oracle only when no readable in-band price has existed for more
    than 120 s, on either path, counted from ONE origin, the last moment a readable price existed (r11 #7):
    - path A (extended form, the pinned print itself): the print is older than `graceAgeU maxAge = maxAge + 120 s` (180 s at the canonical
      60 s; r9 / r10: `2 · maxAge` = 120 s from the publish time, only 60 s after the print stopped being readable). THEOREM 39a.
    - path B (the state rule, both forms): the Core mark is older than `unverifyAgeLimitU cls ms = holdHorizonU cls ms + CANON_GRACE_SLOTS`.
      The hold horizon is how long an honest oracle may legitimately not land while a readable price exists: 0 for Toly's adapter,
      FeedRelay's `holdDt = ms - max(1, ms/8)` for the relay (`holdDtOf`, FeedRelay.lean:2451; the relay never holds at `dt >= holdDt`, THEOREM 39d
      from its G1). r10 kept the relay at `ms - ms/16` (Launcher.lean r10 :1033-1034, :1120-1121): after an honest hold to `holdDt` a bad
      source run of `ms/16` slots (7-38 s) stripped. Now: adapter 316; relay 579 / 841 / 1629 slots at ms 300 / 600 / 1500.
      THEOREMS 39b, 39c, 39 (`op9_state_strip_120s`), `op9_limit_canonical`, `op9_relay_limits`.
  - Slot time (r11 #3): `CANON_GRACE_SLOTS` = 316 slots, at least 120 s whenever a slot lasts at least 380 ms (316 x 380 ms = 120.08 s;
    r10's 300 slots were 114 s at 380 ms). ASSUMED: slots of at least 380 ms (faster slots shorten the grace in seconds), and an honest
    keeper that cranks every slot (a sparse keeper makes path B strip EARLY: its mark ages without any bad print; path A does not depend on
    a keeper). THEOREM 38 is the decision table; THEOREM 39 is the 120 s property itself, with these premises as hypotheses.
  - Core's wind-down (`Op 14`, `age > ms`): for every canonical `ms` (300-1500) the relay limit is above `ms` (THEOREM 41b). For the adapter class r11 had its limit
    above `ms` for `ms < 316`; r12 refuses those at Launch and Activate (THEOREM 41). No 120 s rule can sit below Core's wind-down for the
    relay class: after a full honest hold, a bad source run shorter than Op 9's 316-slot grace already lets anyone wind the market down
    (its length is arithmetic on the relay ELF's `holdHznOf`, not a theorem; its one statement is the "Relay horizon" bullet of the v10 r12
    section below), whatever the launcher does (r13: the r11 text here gave the older relay's figure and is withdrawn). Then the market is not ACTIVE and Op 9 strips at
    once (`markLiveU` status). (r12, council r12 #2: r11 called this "the label never outlives the market"; that was false: a closed or
    re-created market kept it. The exact statement is in the v10 r12 section below.) The relay's window to Op 14 under a bad source is a
    market-liveness property of the relay, owned by the FeedRelay lane.
  - THEOREM 38's premise (r11 #2): the Pyth PUSH ORACLE program (`cfg.pythPushProg`, `update_price_feed`) writes a price-feed PDA only with a
    strictly newer print, and only push-oracle PDAs can be pinned (`verifyPushPda`, `handleRegisterFeed`). The Pyth receiver alone does not
    give this (its write authority can post an older print). Version dependency: the push oracle is an upgradeable third-party program; an
    upgrade that lets the PDA move back in time would break path A's soundness (the band and state rules do not depend on it).
  - Two-leg ratio base (r11 note 6): `adapterRead` classes the base / quote ratio on the RAW base leg, while Toly's Crank divides his EWMA
    base (OracleAdapter.lean:833-834). Carried by design, fail closed: Activate requires the EWMA equal to the raw feed (THEOREM 28), and a
    ratio outside `(0, MAX_PRICE]` is a bad print (`READ_GAP`, kept) while Toly refuses the crank, so the state rule takes over.
  - One out-of-band print (r11 note 8): a readable print outside the 2% band strips at once (the r8 band rule, THEOREM 33). That is by
    design and outside PROD-009, which is about UNREADABLE prints: a readable price says where the market is.
  - Relay class: SHIPS in the beta (PROD-011); the r10 "ships off" note is withdrawn.
  - Proof count (r11 #4, from the axioms log, not by hand): Launcher.lean has 80 public theorems (r10: 69; r11 adds THEOREM 39, 39a-39d,
    `op9_limit_canonical`, `op9_relay_limits` and four lemmas); `ci/axioms.sh` over Companions/*.lean reports 431 theorems on the
    6ede8479 base and 466 after the rebase onto main 9599af1f (FeedRelay r8 and RiskController v7b add theorems), standard axioms only
    (no `bv_decide`: it would add `Lean.ofReduceBool`). (r10's "420" was not from a log; its CI log said 351, before
    RiskController v7 merged.)

  v10 r12 revision (council lean-launcher-r12 lite: FAIL 6.4, VETO held, 16 Dec 2026). Same cfg layout and `LAUNCHER_VERSION`; the record's
  unused byte 7 becomes `oracleBump`; a new ELF (and a new BufferTranche ELF: it calls `verifiedNow`).
  - Identity binding (r12 #1, veto). r11 keyed the label by the market ADDRESS only: a stranger's one transaction [Core Op 14, Op 16, Op 19]
    closed an empty verified market, Op 9 then reverted on the missing account, and the creator re-created the same address with his
    wallet as `oracleAuth`; the label (and the client's `ours`) stayed. Now the label is bound to the market's identity as `Activate` saw it
    (`identityU`): the account exists as a Core market (owner `cfg.percProg`, size, magic), its dex is `cfg.dex`, its `marketId` is
    `record.marketId`, and its `oracleAuth` is `PDA[tag(cls), record.adapterCfg, record.oracleBump]` under the class's pinned program
    (`Activate` writes the bump it verified). Op 9 checks it first, in both forms, and strips on a mismatch of any conjunct (event 252;
    native ci/check-launcher-identity-native.lean: one case per conjunct, both classes, size and magic included but with no mutant; e2e findings12 I1 / I1b gone, X5 foreign owner, I2 marketId, I3 dex, I4 oracleAuth; mutants IdGoneReverts, IdNoOwner, IdNoMarketId,
    IdNoDex, IdNoAuth die on those rows). `verifiedNow` is false on a mismatch (BufferTranche pins key, owner, size, magic; findings8 BT17
    oracleAuth, BT18b marketId, BT18c dex; mutants Bt12VnIdNoAuth, Bt12VnIdNoMarketId, Bt12VnIdNoDex). The client's `isOurMarket` answers
    ours = false (`marketIdentity`; client unit rows launcher-client12 U1.*, client mutants make-client-mutants-launcher.sh). r13: THEOREMS
    40a / 40c state this for the models `op9DecideU` / `verifiedNowRuleU`, which the handlers inline rather than call; the rows and mutants
    above, not the theorems, tie it to the ELF. The dex is bound because Core numbers markets per dex (`Dex.nextMarketId`,
    SimpleOps.lean:64, :111-112): a fresh dex can reproduce the recorded `marketId` at the old address (rows I3, A0, BT18c; THEOREM 40e
    models only the numbering inside one dex). Under Core d8dee78 the one write of `oracleAuth` we found is in `CreateMarket` (:121; code
    read), so it follows from the others; it is bound anyway (it is what the label certifies, and it does not rely on Core never adding a
    setter; row I4 injects the change).
  - Records activated before r12 (r13, council r13 Risk, stated exactly; code read): their byte 7 is 0, so `oracleAuthBound` compares
    `oracleAuth` with `PDA[tag, adapterCfg, 0]`. When the oracle cfg's own PDA bump is not 0 that differs and the label fails the
    identity (fail closed) until a re-Activate records the bump (e2e findings12 X1: strip 252, ours false, then Activate restores it).
    OracleAdapter and FeedRelay take the bump from instruction data (Toly's Percolator/OracleAdapter.lean:578; our Companions/FeedRelay.lean:2689), so a cfg can have bump
    0. Then a pre-r12 record's 0 IS the true bump, and the label passes the identity for that same instance (dex and marketId still bind:
    rows I2, I3). For such an adapter-class label with ms 300-315 (launched before r12) r11's window remains: Core's Op 14
    can wind the market down at mark age `ms + 1` (301-316) while Op 9's state rule keeps to 316; once wound down Op 9 strips at once (not
    ACTIVE). Activate's floor refuses to grant it again after a strip (row A1). Not reproduced on chain (it needs a pre-r12 ELF and an
    adapter cfg with bump 0).
  - The guarantee, exactly (r12 #2; r11's "the label never outlives the market" was false):
    - the label is strippable AT ONCE, by anyone, (a) after Core's Op 14 has wound the market down (not ACTIVE, `markLiveU`), (b) after the
      market account is closed, re-created or reassigned (identity), (c) on the r9-r11 rules (band, unreadable past the grace, state rule at
      `unverifyAgeLimitU`). It is not stripped by itself: the byte stays set until someone sends Op 9.
    - between mark age `ms` and Op 9's state-rule limit the market can be wound down while Op 9's state rule still keeps the label: relay
      class `(ms, holdDt + 316]` for every canonical `ms` (`relay_limit_above_ms`); adapter class: no such window for a market Launch
      admits (THEOREM 41: `launchStaleOkU` implies Op 9's limit <= `ms`; rows W0 / W1), and Activate grants no adapter market with ms
      below 316 (row A1); the one exception is the pre-r12 bump-0 record above. A stranger can wind it down and then strip it ([Op 14], then [Op 9]:
      row RA3).
    - consumers fail closed: `verifiedNow` (BufferTranche) and `isOurMarket` never trust the byte alone: they recompute the mark's age at
      `markAgeLimitU` (below `ms`), the 2% band against the pinned oracle's live price, and the identity. (`Activate` grants only from
      `verified = 0`.)
    - `Activate` grants only under the same identity (r12 self-attack SA-1: it checked marketId and the oracle PDA but not the dex, so a
      stripped record could be re-granted on a market re-created on a fresh dex numbered up to the recorded marketId; Op 9 stripped it
      again and every consumer failed closed, but the byte was wrong). It now requires `instanceBound` before writing `verified`
      (`LErr.mktMismatch`; THEOREM 40f / 40g, e2e findings12 A0) and the adapter-class staleness floor below (findings12 A1).
  - Adapter class (r12 #4, owner decision via the orchestrator): `LaunchMarket` refuses an adapter-class `maxStaleness` below
    `CANON_GRACE_SLOTS` (316; `launchStaleOkU`, `LErr.markTerms`), so Op 9's adapter limit (316) is at most Core's wind-down horizon: the
    120 s grace fits inside it and Op 9 can strip at every age Op 14 can wind the market down (THEOREM 41; e2e findings12 W0 / W1). r11 let
    ms 300-315 be wound down at 301 slots (114 s at 380 ms) before Op 9 could strip. Relay class: unchanged (Activate's `[300, 1500]`).
    `Activate` applies the same floor (self-attack A5), so a market launched by an older ELF with adapter ms 300-315 is never (re-)granted.
  - Relay horizon (r12 #3, owned by the FeedRelay lane): with FeedRelay fix9 9411878f (the head pin; hold horizon `holdHznOf = ms -
    max(max(1, ms/8), min(ms/2, 300))`), after a full legitimate hold a bad source run or keeper stall of `max(ms/8, min(ms/2, 300)) + 1`
    slots (151 at ms 300, about 57 s at 380 ms; 301 at ms 600-1500, about 114 s) opens Core's Op 14 to anyone. This is arithmetic on
    `holdHznOf` and Core's `age > ms` rule (r13: row RA4 holds to age 299, runs a bad source from age 300, and asserts that Op 9 keeps at
    age `ms + 1` = 601 (Op 14 already open) and at its limit `u`, and strips at `u + 1` with `u + 1 - 300 >= 316`; it does not land Op 14;
    row RA3 lands Op 14 at age `ms + 2`). This bullet is the launcher's one statement of the relay's window. The launcher cannot change that (on the older relay 1269e52b it was `max(1, ms/8) + 1`: 38-188 slots). Op 9 keeps `holdDtOf`
    as the relay hold bound, an upper bound on the relay's hold (`holdHznOf <= holdDtOf`, FeedRelay G16), so THEOREMS 39, 39b, 39d stay
    sound (conservative).
  - THEOREM 39b / 39d premises (r12 #5): the honest-keeper premise also fails when the relay refuses a crank on a retired root source
    (FeedRelay.lean:2545) or Core refuses an update past its OI notional cap (SimpleOps.lean:232-234); both make Op 9 strip EARLY (safe).
  - New theorems: THEOREM 40 (`identity_iff`), 40a-40g, 41 (`adapter_grace_in_winddown`), 41a, 41b (`relay_limit_above_ms`). r13
    (council r13 Risk / Clerk): 40a-40d, 40f and 40g are MODEL-LEVEL. They are about `op9DecideU`, `op9ShortDecideU`, `verifiedNowRuleU`
    and `activateOkU`, which no handler calls: `handleUnverifyMark` inlines `marketBound` then `unverifyDecideU`, `verifiedNow` inlines
    `instanceBound` then `verifiedRuleU`, and `handleActivate` requires `instanceBound` and `launchStaleOkU` as separate lines. They prove
    the decision tables, not the handlers; the handlers are tied to them by the e2e rows and mutants named in the identity bullet above.
    40e is a model of Core's numbering inside one dex only (premise ASSUMED from Core d8dee78). 41, 41a and 41b are about `launchStaleOkU`
    and `unverifyAgeLimitU`, which the handlers call.
  - Proof count (from the axioms log, ci/axioms.sh): Launcher.lean has 91 public theorems (r11: 80; r12 adds the 11 above); the
    Companions library has 509 at the synced head, standard axioms only.

  v10 r13 revision (councils lean-launcher-r13 lite FAIL 8.0 and lean-buffertranche-r7 PASS WITH NOTES 8.0, 16 Dec 2026; lane
  lean-launcher-fix13). Comments, rows and mutants only; no code change, so the ELF is r12c's (ci/elf-hashes.txt).
  - One killing row per identity conjunct: the owner of `ex` (mutant IdNoOwner, row X5: the same bytes at the same address under a
    non-Core owner; control X6: the same bytes Core-owned are kept); verifiedNow's dex and marketId (BufferTranche findings8 BT18c / BT18b,
    mutants Bt12VnIdNoDex / Bt12VnIdNoMarketId, each re-created so that only that conjunct differs); the client's `marketIdentity` (one
    client mutant per conjunct, killed by client unit rows).
  - Wording: one statement of the relay window (the r12 "Relay horizon" bullet); the pre-r12 bump-0 record stated exactly; THEOREMS
    40a-40d marked model-level next to 40f / 40g; 40e cited for one dex only.
-/
import LeanSVM
import Percolator.Layout
import Percolator.InsuranceModule
import Percolator.OracleAdapter
import Companions.FeedRelay
import Percolator.PercolatorVault

namespace Companions.Variants.BandOneSidedLo

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

def MAGIC_LCFG : UInt32 := 0x46434C50 -- "PLCF"
def MAGIC_LREC : UInt32 := 0x524D4C50 -- "PLMR"
def TAG_SPLIT  : UInt32 := 0x6C70736C -- "lspl"
def EVT_LAUNCH     : UInt64 := 91
def EVT_DISTRIBUTE : UInt64 := 92
def EVT_ACTIVATE   : UInt64 := 93
def EVT_BIND_VAULT : UInt64 := 94
def EVT_LP_SHARE   : UInt64 := 95
def EVT_REGISTER   : UInt64 := 96
def EVT_RETIRE     : UInt64 := 97
def EVT_UNVERIFY   : UInt64 := 98
def EVT_REFRESH    : UInt64 := 99
def MAGIC_LREG : UInt32 := 0x52464C50 -- "PLFR" (v7 FeedRegistry)

namespace LErr
  def progMismatch   : UInt64 := 900
  def dexMismatch    : UInt64 := 901
  def mintMismatch   : UInt64 := 902
  def mktMismatch    : UInt64 := 903
  def cfgMismatch    : UInt64 := 904
  def badSplitPda    : UInt64 := 905
  def feeTooLow      : UInt64 := 906
  def badParams      : UInt64 := 907
  def badDestination : UInt64 := 908
  def nothingAccrued : UInt64 := 909
  def birthMismatch  : UInt64 := 910
  def badBufferAuth  : UInt64 := 911
  def badInsuranceAuth : UInt64 := 912
  def badAdapter     : UInt64 := 913
  def feedNotAllowed : UInt64 := 914
  def alreadyActive  : UInt64 := 915
  def vaultAlreadyBound : UInt64 := 916
  def badVault       : UInt64 := 917
  def gateMismatch   : UInt64 := 918 -- BetaGate hook (beta-gate/launcher-gate-hook.patch)
  def notAuthorized  : UInt64 := 919 -- v5: InitLauncher not by the upgrade authority / BindVault not by protocolOwner
  -- the FeedRelay oracle class reports `badAdapter` (913): the 900-919 band is full
  def badRelay       : UInt64 := 913
  -- v6: band 1090-1099 (900-919 is full; 1090+ is free: RC 1020-1039, LTV 1040-1059, BufferTranche 1060-1089)
  def oracleTerms    : UInt64 := 1090 -- oracle age/conf/EWMA/relay terms outside the canonical range, or hybrid/seeded EWMA
  def feedNotPinned  : UInt64 := 1091 -- a Pyth leg without its feed-id pin
  def badVersion     : UInt64 := 1092 -- cfg version != LAUNCHER_VERSION
  def vaultEmpty     : UInt64 := 1093 -- BindVault: the vault has no live LP shares (totalShares <= DEAD_PV_SHARES)
  -- v7 (council lean-launcher-r3)
  def feedNotRegistered : UInt64 := 1094 -- a leg is not a live registry entry, or differs from it, or its controller changed
  def markTerms      : UInt64 := 1095 -- Core maxStaleness / maxMoveBps / funding cap or adapter fundingBpsPerStep out of range
  def badRegistry    : UInt64 := 1096 -- wrong / uninitialized registry, full, duplicate feed, bad index or feed format
  def stillValid     : UInt64 := 1097 -- Unverify: every leg is still a live, unchanged registry entry
  def deadShares     : UInt64 := 1098 -- BindVault: the seed receipt does not account for every non-dead share
  def notPushFeed    : UInt64 := 1099 -- RegisterFeed: a Pyth account that is not the push-oracle PDA of its feed id
  -- v8 (council lean-launcher-r4): band 1130-1139 (1100-1119 EarnTranche, 1120-1129 LongTailVault)
  def markOffFeed    : UInt64 := 1130 -- Activate: the Core mark (or the oracle's EWMA) is more than one clamp step from the feed
  def notPinnable    : UInt64 := 1131 -- a Chainlink / Switchboard leg: who controls its price cannot be pinned (v8: Pyth push only)
  -- v9 (council lean-launcher-r5)
  def markResolution : UInt64 := 1132 -- Activate: Core's halved clamp step is 0 at the mark or the feed (the mark could freeze)
  def mktNotActive   : UInt64 := 1133 -- Activate: the Core market is not ACTIVE
  -- v10 (council lean-launcher-r6)
  def markHeadroom   : UInt64 := 1134 -- Activate: the mark or the feed is above CANON_MAX_MARK (no room below Core's MAX_PRICE)
  def markStale      : UInt64 := 1135 -- Activate: the Core mark was last updated more than CANON_MAX_MARK_AGE slots ago
end LErr

/-- v5: minimum `lockupSlots` of a bound PercolatorVault (~1 min at 400 ms/slot); the cfg value
    `minLpLockup` must be in `[LP_LOCKUP_FLOOR, MAX_PV_LOCKUP]`. -/
def LP_LOCKUP_FLOOR : UInt64 := 150

/-- v6 (council lean-launcher-r2 #4): the LP bucket (held legs + new LP legs) is paid into the bound vault as a drip,
    `bucket · min(dt, lpDripSlots) / lpDripSlots` per Distribute; `lpDripSlots ∈ [minLpLockup, LP_DRIP_MAX]`. -/
def LP_DRIP_MAX : UInt64 := 216_000

/-! v6 canonical oracle terms of a `verified` market (council lean-launcher-r2 #1, FeedRelay r1 #3). Both oracle classes
    must meet them at `Activate`; Toly's own deployment uses 60 s / 50 bps (percolator-cli `_r10-liq-deploy.ts:265`). -/
/-- Max source age: Pyth legs are in seconds. -/
def CANON_MAX_AGE_SECS  : UInt64 := 60
/-- Max source age: slot-based legs (Chainlink, Switchboard), ~60 s. -/
def CANON_MAX_AGE_SLOTS : UInt64 := 150
/-- Max confidence interval accepted by the oracle, in bps of the price. -/
def CANON_MAX_CONF_BPS  : UInt64 := 200
/-- v10 (council r6 #2): min confidence bound of a verified market's oracle cfg (bps of the price). A tighter, creator-chosen bound
    lets `Activate` pass on a tight print and then refuses every wider one (OA:789-791, :818, 301), so the mark stops moving.
    50 bps is 6x the calm BTC / ETH Pyth confidence (7.5-8.8 bps) and 13x SOL's (2.9-3.8 bps) sampled by the r6 checker. -/
def CANON_MIN_CONF_BPS  : UInt64 := 50
/-- EWMA weight on the latest spot when smoothing is on (0 = pass-through is also allowed). v9 (r5 #3): 5000, so one crank at least
    halves the EWMA's distance to the feed inside its outlier clamp (v8: 100, a ~1% gap took ~900 cranks). -/
def CANON_MIN_ALPHA_BPS : UInt64 := 5_000
/-- Per-update outlier clamp around the EWMA when on (0 = off is also allowed); v9 also needs `alpha · maxDev >= maxMoveBps · 10⁴`. -/
def CANON_MIN_DEV_BPS   : UInt64 := 10
/-- FeedRelay premium multiplier range (10000 = 1x per 8h, spec default). -/
def CANON_MIN_MULT_BPS  : UInt64 := 5_000
def CANON_MAX_MULT_BPS  : UInt64 := 20_000
/-- FeedRelay `minFundDt` range (slots); it must also be below the market's `maxStaleness`. -/
def CANON_MIN_FUND_DT   : UInt64 := 1
def CANON_MAX_FUND_DT   : UInt64 := 600
/-- Launcher cfg/ABI version written by InitLauncher and required by every other instruction (council r2 #5). -/
def LAUNCHER_VERSION    : UInt8 := 10

/-! v7 canonical Core mark terms of a verified market (council lean-launcher-r3 #3), checked at `Activate` for both classes.
    Toly's deployment uses maxMove 5, a 5 bps/8h funding cap and fundingBpsPerStep 1 (percolator-cli `_r10-liq-deploy.ts:54`, :81). -/
/-- Core `maxStaleness` (slots): trading needs `age <= maxStaleness` (Kernels.lean:113-117) and Op 14 winds the market down
    permissionlessly beyond it (SimpleOps.lean:271-284). Below ~2 min a keeper stall ends the market; above ~10 min it trades
    on an old mark. -/
def CANON_MIN_STALENESS : UInt64 := 300
def CANON_MAX_STALENESS : UInt64 := 1_500
/-- v10 (council r6 #1, #2, root): a verified mark must have been updated by its oracle within this many slots (~60 s, the
    canonical feed age `CANON_MAX_AGE_SECS`; half of `CANON_MIN_STALENESS`). Every refused crank (feed above `MAX_PRICE`,
    confidence wider than the bound, stale feed, Core's OI notional cap, a relay halt) stops `lastOracleSlot`; `Activate` refuses
    an older mark (`markStale` 1135) and `UnverifyMark` (Op 9) clears `verified` once it is older, whatever the cause. -/
def CANON_MAX_MARK_AGE  : UInt64 := 150
/-- v10 r8 (council lean-launcher-r8 #1, #2, veto): the most a VERIFIED mark may be from its source price, in bps OF THE SOURCE PRICE,
    for every market and both oracle classes: 2% (`markBandU`, THEOREM 29: `|mark - spot| ≤ 2% · spot`). A protocol constant, not a function
    of the creator's `maxMoveBps` or of Core's catch-up rate (r7's `trackingU` allowed `150 · ⌊mv/2⌋` bps: 1.5% at mv 2, 75% at mv 100).
    Twice the widest one-step band `Activate` accepts (`mv ≤ CANON_MAX_MOVE_BPS` = 1%, THEOREM 30), so a fresh label is never strippable
    in its own slot. `UnverifyMark` (Op 9, extended form, anyone) clears `verified` once the mark is further than this from the price the
    pinned oracle reads now; `Activate` re-grants it once the mark is back within one step. -/
def CANON_MAX_MARK_DEV_BPS : UInt64 := 200
/-- v10 (council r6 #1, veto): the highest mark / feed price of a verified market, half of Core's `MAX_PRICE` (1e12): Core and the
    adapter refuse a price above `MAX_PRICE` (SimpleOps.lean:197, OA:454, :833-834), so a verified price needs room to double before
    the ceiling. `Activate` refuses above it (`markHeadroom` 1134); `UnverifyMark` clears `verified` once the mark passes it, before
    the mark can reach the ceiling. -/
def CANON_MAX_MARK      : UInt64 := 500_000_000_000
/-- Core `maxMoveBps` (per-update clamp, SimpleOps.lean:211-215): 0 freezes the mark with OI open; Core allows up to 1500. -/
def CANON_MIN_MOVE_BPS  : UInt64 := 2
def CANON_MAX_MOVE_BPS  : UInt64 := 100
/-- Core funding cap `(fundingCfg >> 32) & 0xFFFF` in bps per 8 h (Kernels.lean:84-87, Core allows up to 1000; 0 = no funding). -/
def CANON_MAX_FUND_8H_BPS : UInt64 := 100
/-- OracleAdapter `fundingBpsPerStep` (bps of the mark per crank, OracleAdapter.lean:670-680; OA allows up to 10000). -/
def CANON_MAX_FUND_STEP_BPS : UInt64 := 5
/-- v7 (r3 #5): `lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup`, so one Distribute (at most `minLpLockup` slots of drip)
    pays at most 1/8 of the LP bucket. -/
def LP_DRIP_MIN_STEPS   : UInt64 := 8
/-- v7 registry capacity (entries; v8: a retired entry is revived in place by `RefreshFeed`, a cfg needing more feeds is rotated). -/
def REG_MAX             : UInt64 := 64
/-- v8 (r4 #5): live LP shares a bound vault needs before the LP leg pays it (100 x `DEAD_PV_SHARES`: dead shares then hold
    under 1/101 of the vault, so under 1% of any drip is locked in them). -/
def LP_MIN_LIVE_SHARES  : UInt64 := 100_000
/-- Chainlink store `Transmissions` header (Anchor disc 8, version u8 @8, state u8 @9, then): owner @10, writer @74
    (decimals @138 is Toly's anchor, OracleAdapter.lean:121). -/
def CL_OWNER  : UInt64 := 10
def CL_WRITER : UInt64 := 74
/-- Switchboard On-Demand `PullFeedAccountData` (disc 8, 32 submissions x 64 B, then): authority @2056, feed_hash @2120
    (field order: @switchboard-xyz/on-demand 3.10.1 pullFeed.d.ts:30-48; Toly's anchor `CurrentResult` @2264, OracleAdapter.lean:133). -/
def SB_AUTHORITY : UInt64 := 2056
def SB_FEEDHASH  : UInt64 := 2120

/-! ### Exact byte offsets: `LauncherCfg` (544 B), `MarketRecord` (272 B), `FeedRegistry`; layouts are append-only -/

namespace CfgOff
  def size              : UInt64 := 544
  def magic             : UInt64 := 0   -- u32 "PLCF"
  def version           : UInt64 := 4   -- u8 (2)
  def percProg          : UInt64 := 8   -- Pubkey
  def dex               : UInt64 := 40  -- Pubkey
  def quoteMint         : UInt64 := 72  -- Pubkey
  def protocolOwner     : UInt64 := 104 -- Pubkey (owner of the protocol's quote token accounts)
  def insModuleProg     : UInt64 := 136 -- Pubkey (Toly's InsuranceModule program: buffer pools)
  def oracleAdapterProg : UInt64 := 168 -- Pubkey (Toly's OracleAdapter program)
  def protocolBps       : UInt64 := 200 -- u64 (share of trade fees to the protocol)
  def bufferBps         : UInt64 := 208 -- u64 (share of trade fees donated to the market buffer)
  def minTradeFeeBps    : UInt64 := 216 -- u64 (1..1000, floor on a launched market's tradeFeeBps)
  def bufCooldown       : UInt64 := 224 -- u64 (buffer pool cooldownSlots, in the pool PDA seeds)
  def bufDelay          : UInt64 := 232 -- u64 (buffer pool withdrawDelaySlots, in the seeds if > 0)
  def marketCount       : UInt64 := 240 -- u64 (markets launched)
  def feedOwner0        : UInt64 := 248 -- Pubkey (allowed adapter feed owner; zero = unused)
  def feedOwner1        : UInt64 := 280 -- Pubkey
  def feedOwner2        : UInt64 := 312 -- Pubkey
  def betaGateProg      : UInt64 := 344 -- Pubkey (reserved for BetaGate; zero = no gate)
  def feedRelayProg     : UInt64 := 376 -- Pubkey (reserved for the FeedRelay market class; zero = off)
  def vaultProg         : UInt64 := 416 -- Pubkey (Toly's PercolatorVault program: LP fee leg)
  def lpBps             : UInt64 := 448 -- u64 (share of trade fees donated to the market's vault LPs)
  def minLpLockup       : UInt64 := 456 -- u64 (v5: minimum lockupSlots of a bound vault)
  def lpDripSlots       : UInt64 := 464 -- u64 (v6: LP bucket drip window, slots)
  def feedRegistry      : UInt64 := 472 -- Pubkey (v7: this cfg's FeedRegistry account)
  def pythPushProg      : UInt64 := 504 -- Pubkey (v7: Pyth push-oracle program; zero = no Pyth leg can be registered)
end CfgOff

-- v7 `FeedRegistry`: a 64 B header and `REG_MAX` entries of 176 B.
namespace RegOff
  def size    : UInt64 := 11_328 -- 64 + 64 * 176
  def magic   : UInt64 := 0   -- u32 "PLFR"
  def version : UInt64 := 4   -- u8 (7)
  def count   : UInt64 := 8   -- u64 (entries in use)
  def cfg     : UInt64 := 16  -- Pubkey (the cfg this registry belongs to)
  def entries : UInt64 := 64
end RegOff

namespace EntOff
  def size        : UInt64 := 176
  def feedAccount : UInt64 := 0   -- Pubkey (the exact feed account)
  def feedOwner   : UInt64 := 32  -- Pubkey (its owning program at registration, allowlisted)
  def feedId      : UInt64 := 64  -- [u8;32] (Pyth feed id; zero otherwise)
  def ctl1        : UInt64 := 96  -- Pubkey (Chainlink owner / Switchboard authority; zero for Pyth)
  def ctl2        : UInt64 := 128 -- [u8;32] (Chainlink writer / Switchboard feed_hash; zero for Pyth)
  def feedType    : UInt64 := 160 -- u8 (OracleAdapter enum: 1 Pyth V2, 2 Chainlink, 3 Switchboard)
  def status      : UInt64 := 161 -- u8 (1 = live, 2 = retired; retired is final)
  def shard       : UInt64 := 162 -- u16 (Pyth push-oracle shard)
  def regSlot     : UInt64 := 168 -- u64
end EntOff

namespace RecOff
  def size          : UInt64 := 272
  def magic         : UInt64 := 0   -- u32 "PLMR"
  def splitBump     : UInt64 := 4   -- u8
  def verified      : UInt64 := 5   -- u8 (1 after `Activate`; 2 = FeedRelay class)
  def oracleClass   : UInt64 := 6   -- u8 (v5: 0 = Toly OracleAdapter, 1 = FeedRelay; pinned at launch)
  def oracleBump    : UInt64 := 7   -- u8 (v10 r12: bump of `oracleAuth = PDA[tag, adapterCfg, bump]` as `Activate` verified it;
                                    --  0 on a record never activated by r12; identity binding, council lean-launcher-r12 #1)
  def cfg           : UInt64 := 8   -- Pubkey
  def market        : UInt64 := 40  -- Pubkey
  def creator       : UInt64 := 72  -- Pubkey (owner of the creator's quote token accounts)
  def marketId      : UInt64 := 104 -- u64 (Core marketId: binds this Market instance)
  def protocolBps   : UInt64 := 112 -- u64 (snapshot at birth; never changes)
  def cumProtocol   : UInt64 := 120 -- u64 (quote atoms claimed to the protocol)
  def cumCreator    : UInt64 := 128 -- u64 (quote atoms claimed to the creator)
  def distributions : UInt64 := 136 -- u64
  def launchSlot    : UInt64 := 144 -- u64
  def tradeFeeBps   : UInt64 := 152 -- u64 (birth tradeFeeBps, informational)
  def bufferBps     : UInt64 := 160 -- u64 (snapshot at birth)
  def cumBuffer     : UInt64 := 168 -- u64 (quote atoms donated to the market buffer)
  def adapterCfg    : UInt64 := 176 -- Pubkey (v5: pinned at launch; the oracle cfg whose PDA is `oracleAuth`)
  def lpPortfolio   : UInt64 := 208 -- Pubkey (PercolatorVault's Core portfolio, set by `BindVault`)
  def lpBps         : UInt64 := 240 -- u64 (snapshot at birth)
  def cumLp         : UInt64 := 248 -- u64 (quote atoms donated to the vault LPs)
  def heldLp        : UInt64 := 256 -- u64 (v5: LP leg held in Core `rewardAccrued` until a vault is bound;
                                    --  v6: the LP bucket not yet dripped into the bound vault)
  def lastLpSlot    : UInt64 := 264 -- u64 (v6: drip clock; set at BindVault, advanced when a drip is paid)
end RecOff

-- `LaunchMarket` instruction data offsets (184 B; v5 adds the oracle pin).
namespace LaunchIx
  def size         : UInt64 := 184
  def bump         : UInt64 := 1
  def bufBump      : UInt64 := 2   -- bump of the InsuranceModule buffer pool PDA
  def oracleClass  : UInt64 := 3   -- u8 (v5: 0 = Toly OracleAdapter, 1 = FeedRelay)
  def oracleBump   : UInt64 := 4   -- u8 (v5: bump of `oracleAuth` = PDA[tag, oracleCfg, bump])
  def initPrice    : UInt64 := 8
  def imBps        : UInt64 := 16
  def mmBps        : UInt64 := 24
  def liqFeeBps    : UInt64 := 32
  def tradeFeeBps  : UInt64 := 40
  def maxMoveBps   : UInt64 := 48
  def maxOi        : UInt64 := 56
  def maxStaleness : UInt64 := 64
  def minMm        : UInt64 := 72
  def fundingCfg   : UInt64 := 80
  def insuranceAuth : UInt64 := 88  -- Pubkey (32)
  def bufferAuth   : UInt64 := 120 -- Pubkey (32)
  def oracleCfg    : UInt64 := 152 -- Pubkey (32, v5: adapter cfg / relay cfg key)
end LaunchIx

theorem launcher_layout_sizes_valid :
    CfgOff.lpDripSlots + 8 ≤ CfgOff.feedRegistry ∧ CfgOff.pythPushProg + 32 ≤ CfgOff.size ∧ CfgOff.size % 8 == 0 ∧
    RegOff.entries + REG_MAX * EntOff.size = RegOff.size ∧ EntOff.regSlot + 8 = EntOff.size ∧ EntOff.size % 8 == 0 ∧
    RecOff.lastLpSlot + 8 = RecOff.size ∧ RecOff.size % 8 == 0 ∧
    LaunchIx.oracleCfg + 32 = LaunchIx.size := by
  decide

/-! ### Pure fee-split model and its proofs (0 `sorry`, 0 custom axioms) -/

/-- Protocol share of `avail` accrued quote atoms at `bps` basis points (floor). -/
def protocolShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- Creator share: the exact remainder. -/
def creatorShareNat (avail bps : Nat) : Nat := avail - protocolShareNat avail bps

/-- **THEOREM 1 (`split_conserves`)**: one distribution pays out exactly what accrued:
    `protocol + creator = avail`, and the protocol share never exceeds `avail`. -/
theorem split_conserves (avail bps : Nat) (hbps : bps ≤ 10_000) :
    protocolShareNat avail bps ≤ avail ∧
    protocolShareNat avail bps + creatorShareNat avail bps = avail := by
  unfold creatorShareNat protocolShareNat
  have hm : avail * bps ≤ avail * 10_000 := Nat.mul_le_mul_left avail hbps
  have hd : (avail * bps) / 10_000 ≤ avail := by
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  exact ⟨hd, by omega⟩

/-- **THEOREM 2 (`protocol_share_exact`)**: the protocol share is the exact floor of its
    configured fraction: `p · 10⁴ ≤ avail · bps < (p + 1) · 10⁴`. -/
theorem protocol_share_exact (avail bps : Nat) :
    protocolShareNat avail bps * 10_000 ≤ avail * bps ∧
    avail * bps < (protocolShareNat avail bps + 1) * 10_000 := by
  unfold protocolShareNat
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have := Nat.lt_div_mul_add (a := avail * bps) (b := 10_000) (by decide)
  rw [Nat.add_mul, Nat.one_mul]
  exact this

/-- **THEOREM 3 (`creator_share_floor`)**: the creator never receives less than its configured
    fraction: `creator · 10⁴ ≥ avail · (10⁴ − bps)` (rounding dust goes to the creator). -/
theorem creator_share_floor (avail bps : Nat) (hbps : bps ≤ 10_000) :
    creatorShareNat avail bps * 10_000 ≥ avail * (10_000 - bps) := by
  have h1 := (protocol_share_exact avail bps).1
  have h2 := (split_conserves avail bps hbps).2
  have h3 : avail * (10_000 - bps) + avail * bps = avail * 10_000 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hbps]
  have h4 : creatorShareNat avail bps * 10_000 + protocolShareNat avail bps * 10_000 =
      avail * 10_000 := by rw [← Nat.add_mul, Nat.add_comm, h2]
  omega

private theorem sum_floor_div_le (D : Nat) (xs : List Nat) :
    (xs.map (fun x => x / D)).sum ≤ xs.sum / D := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hD : D = 0
    · subst hD; simp at ih ⊢; exact ih
    · have hpos : 0 < D := by omega
      have h1 : x / D * D ≤ x := Nat.div_mul_le_self _ _
      have h2 : tl.sum / D * D ≤ tl.sum := Nat.div_mul_le_self _ _
      have h3 : (x / D + tl.sum / D) * D ≤ x + tl.sum := by
        rw [Nat.add_mul]; omega
      have h4 : x / D + tl.sum / D ≤ (x + tl.sum) / D :=
        (Nat.le_div_iff_mul_le hpos).mpr h3
      omega

private theorem sum_map_mul (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => a * bps)).sum = xs.sum * bps := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp [List.sum_cons, ih, Nat.add_mul]

/-- **THEOREM 4 (`split_additive_bound`)**: splitting in several distributions never pays the
    protocol more than splitting once: `Σ ⌊aᵢ·bps/10⁴⌋ ≤ ⌊(Σ aᵢ)·bps/10⁴⌋`, so a cranker who
    distributes often can only move rounding dust toward the creator, never away. -/
theorem split_additive_bound (bps : Nat) (xs : List Nat) :
    (xs.map (fun a => protocolShareNat a bps)).sum ≤ protocolShareNat xs.sum bps := by
  have hmap : xs.map (fun a => protocolShareNat a bps) =
      (xs.map (fun a => a * bps)).map (fun x => x / 10_000) := by
    simp [List.map_map, Function.comp_def, protocolShareNat]
  rw [hmap]
  have := sum_floor_div_le 10_000 (xs.map (fun a => a * bps))
  rw [sum_map_mul] at this
  exact this

/-- v2 buffer share (floor), the staker yield donated into the market buffer. -/
def bufferShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- v2 creator share: the exact remainder after protocol and buffer. -/
def creatorShare3Nat (avail pb bb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb

/-- **THEOREM 5 (`split3_conserves`)**: the 3-way split pays out exactly what accrued and the two
    floored shares never exceed it, whenever `protocolBps + bufferBps ≤ 10⁴` (checked at init). -/
theorem split3_conserves (avail pb bb : Nat) (h : pb + bb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + creatorShare3Nat avail pb bb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb ≤ avail * (pb + bb) / 10_000 := by
    unfold protocolShareNat bufferShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    rw [Nat.add_mul, Nat.mul_add]; exact Nat.add_le_add h1 h2
  have hle : avail * (pb + bb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare3Nat; omega

/-- **THEOREM 6 (`split3_extends_v1`)**: with the buffer leg off (`bufferBps = 0`, or a RESOLVED
    market where Op 24 is refused) the v2 split is exactly the v1 split. -/
theorem split3_extends_v1 (avail pb : Nat) :
    bufferShareNat avail 0 = 0 ∧ creatorShare3Nat avail pb 0 = creatorShareNat avail pb := by
  simp [bufferShareNat, creatorShare3Nat, creatorShareNat]

/-- v3 LP share (floor), donated into the market's PercolatorVault portfolio. -/
def lpShareNat (avail bps : Nat) : Nat := (avail * bps) / 10_000

/-- v3 creator share: the exact remainder after protocol, buffer and LP. -/
def creatorShare4Nat (avail pb bb lb : Nat) : Nat :=
  avail - protocolShareNat avail pb - bufferShareNat avail bb - lpShareNat avail lb

/-- **THEOREM 7 (`split4_conserves`)**: the 4-way split pays out exactly what accrued and the three
    floored shares never exceed it, whenever `protocolBps + bufferBps + lpBps ≤ 10⁴` (checked at init). -/
theorem split4_conserves (avail pb bb lb : Nat) (h : pb + bb + lb ≤ 10_000) :
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤ avail ∧
    protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb +
      creatorShare4Nat avail pb bb lb = avail := by
  have hsum : protocolShareNat avail pb + bufferShareNat avail bb + lpShareNat avail lb ≤
      avail * (pb + bb + lb) / 10_000 := by
    unfold protocolShareNat bufferShareNat lpShareNat
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have h1 := Nat.div_mul_le_self (avail * pb) 10_000
    have h2 := Nat.div_mul_le_self (avail * bb) 10_000
    have h3 := Nat.div_mul_le_self (avail * lb) 10_000
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
  have hle : avail * (pb + bb + lb) / 10_000 ≤ avail := by
    have hm : avail * (pb + bb + lb) ≤ avail * 10_000 := Nat.mul_le_mul_left avail h
    have := Nat.div_le_div_right (c := 10_000) hm
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  refine ⟨by omega, ?_⟩
  unfold creatorShare4Nat; omega

/-- **THEOREM 8 (`split4_extends_split3`)**: with no vault bound (`lpBps` leg 0) the v3 split is
    exactly the v2 split. -/
theorem split4_extends_split3 (avail pb bb : Nat) :
    lpShareNat avail 0 = 0 ∧ creatorShare4Nat avail pb bb 0 = creatorShare3Nat avail pb bb := by
  simp [lpShareNat, creatorShare4Nat, creatorShare3Nat]

/-! ### v6 Distribute plan: the exact `UInt64` functions `handleDistribute` calls, and their proofs

`handleDistribute` reads `total = mkt.rewardAccrued` and `held = record.heldLp` (the LP bucket kept in Core), splits only
the NEW accrual `a = total - held`, and claims exactly `planProtocol + planBuffer + planLpPay + planLpProto + planCreator`,
leaving `planHeld` in Core (checked on chain: `rewardAccrued == planHeld` after the claims).
- `bufOk`: Op 24 can be paid (ACTIVE/WINDDOWN).
- `toProto`: terminal market (not `bufOk`) and no vault bound: the LP bucket goes to the protocol (end state, r2 #5).
- `lpOk`: a vault is bound AND it has live LP shares (`totalShares > DEAD_PV_SHARES`, r2 #2).
- `num / den = min(dt, W) / W`: the drip fraction since the last LP payment (r2 #4). -/

/-- `⌊a · bps / 10⁴⌋` without a 128-bit intermediate; exact for `bps ≤ 10⁴` (`bpsShare_toNat`). -/
def bpsShare (a bps : UInt64) : UInt64 := (a / 10000) * bps + ((a % 10000) * bps) / 10000

/-- `⌊x · num / den⌋` without a 128-bit intermediate; exact for `num ≤ den ≤ 2³²` (`dripShare_toNat`). -/
def dripShare (x num den : UInt64) : UInt64 := (x / den) * num + ((x % den) * num) / den

/-- Protocol: its own share, plus the buffer share when Op 24 can no longer be paid (terminal market). -/
def planProtocol (a pb bb : UInt64) (bufOk : Bool) : UInt64 :=
  if bufOk then bpsShare a pb else bpsShare a pb + bpsShare a bb
/-- Buffer (staker yield, Core Op 24): only while the market is ACTIVE/WINDDOWN. -/
def planBuffer (a bb : UInt64) (bufOk : Bool) : UInt64 := if bufOk then bpsShare a bb else 0
/-- The LP bucket: the LP legs not yet paid plus this Distribute's new LP leg. -/
def lpBucket (a held lb : UInt64) : UInt64 := held + bpsShare a lb
/-- LP bucket to the protocol: only on a terminal market with no vault bound. -/
def planLpProto (a held lb : UInt64) (toProto : Bool) : UInt64 := if toProto then lpBucket a held lb else 0
/-- v7: the drip paid from a bucket `x` for `num` slots of a `den`-slot window: nothing for `num = 0`; the whole bucket once it
    is at most `den` atoms (the dust tail, so `rewardAccrued` can reach 0); otherwise `⌊x · num / den⌋`. -/
def dripPay (x num den : UInt64) : UInt64 :=
  if num == 0 then 0 else if x ≤ den then x else dripShare x num den
/-- LP paid now into the bound vault (Core Op 6): the drip of the bucket, only while it has live LP shares. -/
def planLpPay (a held lb : UInt64) (toProto lpOk : Bool) (num den : UInt64) : UInt64 :=
  if toProto then 0 else if lpOk then dripPay (lpBucket a held lb) num den else 0
/-- LP bucket left in Core after this Distribute. -/
def planHeld (a held lb : UInt64) (toProto lpOk : Bool) (num den : UInt64) : UInt64 :=
  if toProto then 0
  else if lpOk then lpBucket a held lb - dripPay (lpBucket a held lb) num den
  else lpBucket a held lb
/-- Creator: the exact remainder of the NEW accrual. Takes no delivery flag at all. -/
def planCreator (a pb bb lb : UInt64) : UInt64 := a - bpsShare a pb - bpsShare a bb - bpsShare a lb

theorem bpsShare_toNat (a bps : UInt64) (h : bps.toNat ≤ 10000) :
    (bpsShare a bps).toNat = a.toNat * bps.toNat / 10000 := by
  have ha := a.toNat_lt
  have hq : (a / 10000).toNat = a.toNat / 10000 := UInt64.toNat_div a 10000
  have hr : (a % 10000).toNat = a.toNat % 10000 := UInt64.toNat_mod a 10000
  have hrl : a.toNat % 10000 < 10000 := Nat.mod_lt _ (by decide)
  have hm1 : (a / 10000 * bps).toNat = a.toNat / 10000 * bps.toNat := by
    rw [UInt64.toNat_mul, hq]
    apply Nat.mod_eq_of_lt
    have : a.toNat / 10000 * bps.toNat ≤ a.toNat / 10000 * 10000 := Nat.mul_le_mul_left _ h
    have := Nat.div_mul_le_self a.toNat 10000
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  have hm2 : (a % 10000 * bps).toNat = a.toNat % 10000 * bps.toNat := by
    rw [UInt64.toNat_mul, hr]
    apply Nat.mod_eq_of_lt
    have : a.toNat % 10000 * bps.toNat ≤ 10000 * 10000 := Nat.mul_le_mul (Nat.le_of_lt hrl) h
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  have hd2 : (a % 10000 * bps / 10000).toNat = a.toNat % 10000 * bps.toNat / 10000 := by
    rw [UInt64.toNat_div, hm2]; rfl
  have key : a.toNat * bps.toNat / 10000 = a.toNat / 10000 * bps.toNat + a.toNat % 10000 * bps.toNat / 10000 := by
    have e : a.toNat * bps.toNat = 10000 * (a.toNat / 10000 * bps.toNat) + a.toNat % 10000 * bps.toNat := by
      have := Nat.div_add_mod a.toNat 10000
      calc a.toNat * bps.toNat = (10000 * (a.toNat / 10000) + a.toNat % 10000) * bps.toNat := by rw [this]
        _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  have hsum : (a / 10000 * bps + a % 10000 * bps / 10000).toNat =
      a.toNat / 10000 * bps.toNat + a.toNat % 10000 * bps.toNat / 10000 := by
    rw [UInt64.toNat_add, hm1, hd2]
    apply Nat.mod_eq_of_lt
    rw [← key]
    have : a.toNat * bps.toNat / 10000 ≤ a.toNat := by
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_left a.toNat h
      rw [Nat.mul_comm 10000 a.toNat]; exact this
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  unfold bpsShare; rw [hsum, key]

/-- The drip window hypotheses, checked on chain: `num = min(dt, W) ≤ W = den`, `0 < W ≤ LP_DRIP_MAX < 2³²`. -/
structure DripOk (num den : UInt64) : Prop where
  le  : num.toNat ≤ den.toNat
  pos : 0 < den.toNat
  fit : den.toNat ≤ 4294967296

theorem dripShare_toNat (x num den : UInt64) (h : DripOk num den) :
    (dripShare x num den).toNat = x.toNat * num.toNat / den.toNat := by
  have hx := x.toNat_lt
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hn := h.le
  have h0 := h.pos
  have hd := h.fit
  have hq : (x / den).toNat = x.toNat / den.toNat := UInt64.toNat_div x den
  have hr : (x % den).toNat = x.toNat % den.toNat := UInt64.toNat_mod x den
  have hrl : x.toNat % den.toNat < den.toNat := Nat.mod_lt _ h0
  have hm1 : (x / den * num).toNat = x.toNat / den.toNat * num.toNat := by
    rw [UInt64.toNat_mul, hq]
    apply Nat.mod_eq_of_lt
    have : x.toNat / den.toNat * num.toNat ≤ x.toNat / den.toNat * den.toNat := Nat.mul_le_mul_left _ hn
    have := Nat.div_mul_le_self x.toNat den.toNat
    omega
  have hm2 : (x % den * num).toNat = x.toNat % den.toNat * num.toNat := by
    rw [UInt64.toNat_mul, hr]
    apply Nat.mod_eq_of_lt
    have h1 : x.toNat % den.toNat * num.toNat ≤ x.toNat % den.toNat * den.toNat := Nat.mul_le_mul_left _ hn
    have h2 : x.toNat % den.toNat * den.toNat < den.toNat * den.toNat := Nat.mul_lt_mul_of_pos_right hrl h0
    have h3 : den.toNat * den.toNat ≤ 4294967296 * 4294967296 := Nat.mul_le_mul hd hd
    omega
  have hd2 : (x % den * num / den).toNat = x.toNat % den.toNat * num.toNat / den.toNat := by
    rw [UInt64.toNat_div, hm2]
  have key : x.toNat * num.toNat / den.toNat =
      x.toNat / den.toNat * num.toNat + x.toNat % den.toNat * num.toNat / den.toNat := by
    have e : x.toNat * num.toNat = den.toNat * (x.toNat / den.toNat * num.toNat) + x.toNat % den.toNat * num.toNat := by
      have := Nat.div_add_mod x.toNat den.toNat
      calc x.toNat * num.toNat = (den.toNat * (x.toNat / den.toNat) + x.toNat % den.toNat) * num.toNat := by rw [this]
        _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
    rw [e, Nat.add_comm, Nat.add_mul_div_left _ _ h0, Nat.add_comm]
  have hle : x.toNat * num.toNat / den.toNat ≤ x.toNat := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left x.toNat hn
    rw [Nat.mul_comm den.toNat x.toNat]; exact this
  have hsum : (x / den * num + x % den * num / den).toNat =
      x.toNat / den.toNat * num.toNat + x.toNat % den.toNat * num.toNat / den.toNat := by
    rw [UInt64.toNat_add, hm1, hd2]
    apply Nat.mod_eq_of_lt
    rw [← key]
    omega
  unfold dripShare; rw [hsum, key]

/-- Hypotheses shared by the plan theorems: the record's bps snapshot (checked at InitLauncher) and
    `held ≤ total` so that `a + held = total` is a `u64`. -/
structure PlanOk (a held pb bb lb : UInt64) : Prop where
  bps : pb.toNat + bb.toNat + lb.toNat ≤ 10000
  fits : a.toNat + held.toNat < 2^64

/-- The creator subtraction never underflows: `(planCreator a pb bb lb).toNat = a - P - B - L` (Nat). -/
theorem planCreator_toNat (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (planCreator a pb bb lb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 - a.toNat * lb.toNat / 10000 ∧
    a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 + a.toNat * lb.toNat / 10000 ≤ a.toNat := by
  have hp := bpsShare_toNat a pb (by have := h.bps; omega)
  have hb := bpsShare_toNat a bb (by have := h.bps; omega)
  have hl := bpsShare_toNat a lb (by have := h.bps; omega)
  have hsum : a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 + a.toNat * lb.toNat / 10000 ≤ a.toNat := by
    have := (split4_conserves a.toNat pb.toNat bb.toNat lb.toNat h.bps).1
    simpa only [protocolShareNat, bufferShareNat, lpShareNat] using this
  have s1 : (a - bpsShare a pb).toNat = a.toNat - a.toNat * pb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hp]; omega)), hp]
  have s2 : (a - bpsShare a pb - bpsShare a bb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [s1, hb]; omega)), s1, hb]
  have s3 : (a - bpsShare a pb - bpsShare a bb - bpsShare a lb).toNat =
      a.toNat - a.toNat * pb.toNat / 10000 - a.toNat * bb.toNat / 10000 - a.toNat * lb.toNat / 10000 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [s2, hl]; omega)), s2, hl]
  exact ⟨s3, hsum⟩

/-- The LP bucket never wraps: `(held + l).toNat = held + ⌊a·lb/10⁴⌋`. -/
theorem lpBucket_toNat (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (lpBucket a held lb).toNat = held.toNat + a.toNat * lb.toNat / 10000 := by
  have hl := bpsShare_toNat a lb (by have := h.bps; omega)
  have ⟨_, hsum⟩ := planCreator_toNat a held pb bb lb h
  have hfit := h.fits
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  unfold lpBucket; rw [UInt64.toNat_add, hl]; apply Nat.mod_eq_of_lt; omega

/-- The drip never exceeds what it drips from, and the remainder is the exact Nat difference. -/
theorem drip_le (x num den : UInt64) (hd : DripOk num den) :
    (dripShare x num den).toNat ≤ x.toNat ∧
    (x - dripShare x num den).toNat = x.toNat - (dripShare x num den).toNat := by
  have hdr := dripShare_toNat x num den hd
  have hle : x.toNat * num.toNat / den.toNat ≤ x.toNat := by
    apply Nat.div_le_of_le_mul
    have := Nat.mul_le_mul_left x.toNat hd.le
    rw [Nat.mul_comm den.toNat]; exact this
  have h1 : (dripShare x num den).toNat ≤ x.toNat := by rw [hdr]; exact hle
  exact ⟨h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)⟩

/-- The v7 drip (with its zero and dust cases) never exceeds the bucket, and the remainder is the exact Nat difference. -/
theorem dripPay_le (x num den : UInt64) (hd : DripOk num den) :
    (dripPay x num den).toNat ≤ x.toNat ∧
    (x - dripPay x num den).toNat = x.toNat - (dripPay x num den).toNat := by
  have h1 : (dripPay x num den).toNat ≤ x.toNat := by
    unfold dripPay
    split
    · simp
    · split
      · exact Nat.le_refl _
      · exact (drip_le x num den hd).1
  exact ⟨h1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)⟩

/-- The drip is at most the pro-rata `⌊x · num / den⌋`, unless the whole bucket is dust (`x ≤ den`). -/
theorem dripPay_bound (x num den : UInt64) (hd : DripOk num den) :
    (dripPay x num den).toNat * den.toNat ≤ x.toNat * num.toNat ∨
      (dripPay x num den = x ∧ x.toNat ≤ den.toNat) := by
  unfold dripPay
  split
  · left; simp
  · split
    · rename_i h; right; exact ⟨rfl, UInt64.le_iff_toNat_le.mp h⟩
    · left; rw [dripShare_toNat x num den hd]; exact Nat.div_mul_le_self _ _

/-- **THEOREM 9 (`plan_conserves`)**: what one Distribute claims plus what stays held is exactly the new accrual plus
    the previously held LP bucket: `p + b + lPay + lProto + c + held' = a + held` (no fee lost, none paid twice), for
    every combination of deliverable legs and every drip fraction. -/
theorem plan_conserves (a held pb bb lb : UInt64) (bufOk toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planProtocol a pb bb bufOk).toNat + (planBuffer a bb bufOk).toNat +
      (planLpPay a held lb toProto lpOk num den).toNat + (planLpProto a held lb toProto).toNat +
      (planCreator a pb bb lb).toNat + (planHeld a held lb toProto lpOk num den).toNat = a.toNat + held.toNat := by
  have hp := bpsShare_toNat a pb (by have := h.bps; omega)
  have hb := bpsShare_toNat a bb (by have := h.bps; omega)
  have ⟨hcre, hsum⟩ := planCreator_toNat a held pb bb lb h
  have hbk := lpBucket_toNat a held pb bb lb h
  have ⟨hdl, hsub⟩ := dripPay_le (lpBucket a held lb) num den hd
  have hfit := h.fits
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hpb : (bpsShare a pb + bpsShare a bb).toNat = a.toNat * pb.toNat / 10000 + a.toNat * bb.toNat / 10000 := by
    rw [UInt64.toNat_add, hp, hb]; apply Nat.mod_eq_of_lt; omega
  cases bufOk <;> cases toProto <;> cases lpOk <;>
    simp only [planProtocol, planBuffer, planLpPay, planLpProto, planHeld, Bool.false_eq_true, ite_false, ite_true,
      hcre, hpb, hp, hb, hbk, hsub, UInt64.toNat_zero] <;> omega

/-- **THEOREM 10 (`plan_creator_independent`)**: the creator's amount is the v3 model's creator share of
    the new accrual, whatever is deliverable: running Distribute before a vault is bound, or after the
    market resolved, never moves an LP or buffer leg to the creator (council r1 finding 3). -/
theorem plan_creator_independent (a held pb bb lb : UInt64) (h : PlanOk a held pb bb lb) :
    (planCreator a pb bb lb).toNat = creatorShare4Nat a.toNat pb.toNat bb.toNat lb.toNat := by
  have ⟨hcre, _⟩ := planCreator_toNat a held pb bb lb h
  rw [hcre]; rfl

/-- **THEOREM 11 (`plan_lp_kept`)**: the LP side never loses a leg: `lPay + lProto + held' = held + l`; the protocol
    takes the bucket only on a terminal market with no vault (`toProto`), and then nothing stays held. -/
theorem plan_lp_kept (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planLpPay a held lb toProto lpOk num den).toNat + (planLpProto a held lb toProto).toNat +
      (planHeld a held lb toProto lpOk num den).toNat = held.toNat + lpShareNat a.toNat lb.toNat ∧
    (toProto = true → planHeld a held lb toProto lpOk num den = 0) := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have ⟨hdl, hsub⟩ := dripPay_le (lpBucket a held lb) num den hd
  unfold lpShareNat
  refine ⟨?_, fun ht => by subst ht; simp [planHeld]⟩
  cases toProto <;> cases lpOk <;>
    simp only [planLpPay, planLpProto, planHeld, Bool.false_eq_true, ite_false, ite_true, hbk, hsub,
      UInt64.toNat_zero] <;> omega

/-- **THEOREM 12 (`plan_drip_bound`)**: one Distribute pays the vault at most `num/den` of the LP bucket
    (`lPay · den ≤ bucket · num`), where on chain `num = min(dt, W, minLpLockup)` slots since the last LP payment; the only
    exception is a dust bucket of at most `den` atoms, paid whole. A deposit made just before a Distribute shares only that drip,
    never the held lump (council lean-launcher-r2 #4). -/
theorem plan_drip_bound (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) :
    (planLpPay a held lb toProto lpOk num den).toNat * den.toNat ≤
      (held.toNat + a.toNat * lb.toNat / 10000) * num.toNat ∨
    (planLpPay a held lb toProto lpOk num den).toNat ≤ den.toNat := by
  have hbk := lpBucket_toNat a held pb bb lb h
  cases toProto <;> cases lpOk <;>
    simp only [planLpPay, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_le, true_or]
  rcases dripPay_bound (lpBucket a held lb) num den hd with hb | ⟨he, hx⟩
  · left; rw [← hbk]; exact hb
  · right; rw [he]; exact hx

/-- **THEOREM 15 (`plan_drip_capped`)**: with the v7 cap (`num ≤ minLpLockup` and `8 · minLpLockup ≤ W`), one Distribute pays the
    vault at most 1/8 of the LP bucket, or a dust bucket of at most `W` atoms: after an idle gap a deposit+Distribute takes at
    most 1/8 of the bucket pro rata, the rest streams to whoever holds shares over the next calls (council lean-launcher-r3 #5). -/
theorem plan_drip_capped (a held pb bb lb : UInt64) (toProto lpOk : Bool) (num den : UInt64)
    (h : PlanOk a held pb bb lb) (hd : DripOk num den) (hcap : num.toNat * 8 ≤ den.toNat) :
    (planLpPay a held lb toProto lpOk num den).toNat * 8 ≤ held.toNat + a.toNat * lb.toNat / 10000 ∨
    (planLpPay a held lb toProto lpOk num den).toNat ≤ den.toNat := by
  rcases plan_drip_bound a held pb bb lb toProto lpOk num den h hd with hb | hb
  · left
    have h0 := hd.pos
    have h1 : (planLpPay a held lb toProto lpOk num den).toNat * 8 * den.toNat ≤
        (held.toNat + a.toNat * lb.toNat / 10000) * den.toNat := by
      calc (planLpPay a held lb toProto lpOk num den).toNat * 8 * den.toNat
          = (planLpPay a held lb toProto lpOk num den).toNat * den.toNat * 8 := by rw [Nat.mul_right_comm]
        _ ≤ (held.toNat + a.toNat * lb.toNat / 10000) * num.toNat * 8 := Nat.mul_le_mul_right 8 hb
        _ = (held.toNat + a.toNat * lb.toNat / 10000) * (num.toNat * 8) := by rw [Nat.mul_assoc]
        _ ≤ (held.toNat + a.toNat * lb.toNat / 10000) * den.toNat := Nat.mul_le_mul_left _ hcap
    exact Nat.le_of_mul_le_mul_right h1 h0
  · right; exact hb

/-- **THEOREM 16 (`plan_dust_drains`)**: a bucket of at most `W` atoms is paid whole by the next Distribute with `num > 0` into a
    live vault, so a bound market's `rewardAccrued` always reaches 0 (Core market close, SimpleOps.lean:339). -/
theorem plan_dust_drains (a held pb bb lb num den : UInt64) (h : PlanOk a held pb bb lb) (hn : 0 < num.toNat)
    (hx : held.toNat + a.toNat * lb.toNat / 10000 ≤ den.toNat) :
    planHeld a held lb false true num den = 0 := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have hne : (num == 0) = false := by
    cases hq : (num == 0)
    · rfl
    · have := (beq_iff_eq.mp hq); subst this; simp at hn
  have hle : lpBucket a held lb ≤ den := UInt64.le_iff_toNat_le.mpr (by rw [hbk]; exact hx)
  simp only [planHeld, Bool.false_eq_true, ite_false, ite_true, dripPay, hne, hle, UInt64.sub_self]

/-- **THEOREM 13 (`plan_drip_full`)**: a full window (`num = den`) pays the whole bucket and nothing stays held. (v7: on chain
    `num ≤ minLpLockup ≤ W / 8`, so draining goes through the capped drip and the dust tail, `plan_dust_drains`; this
    theorem ties the plan to the v3 split, THEOREM 14.) -/
theorem plan_drip_full (a held pb bb lb den : UInt64) (h : PlanOk a held pb bb lb) (hd : DripOk den den) :
    planHeld a held lb false true den den = 0 ∧
    (planLpPay a held lb false true den den).toNat = held.toNat + a.toNat * lb.toNat / 10000 := by
  have hbk := lpBucket_toNat a held pb bb lb h
  have hdr := dripShare_toNat (lpBucket a held lb) den den hd
  have hfull : (lpBucket a held lb).toNat * den.toNat / den.toNat = (lpBucket a held lb).toNat :=
    Nat.mul_div_cancel _ hd.pos
  have heqs : dripShare (lpBucket a held lb) den den = lpBucket a held lb :=
    UInt64.toNat_inj.mp (by rw [hdr, hfull])
  have hne : (den == 0) = false := by
    cases hq : (den == 0)
    · rfl
    · have := (beq_iff_eq.mp hq); subst this; have := hd.pos; simp at this
  have heq : dripPay (lpBucket a held lb) den den = lpBucket a held lb := by
    unfold dripPay; rw [hne]; simp only [Bool.false_eq_true, ite_false]
    split
    · rfl
    · exact heqs
  refine ⟨?_, ?_⟩
  · simp only [planHeld, Bool.false_eq_true, ite_false, ite_true, heq, UInt64.sub_self]
  · simp only [planLpPay, Bool.false_eq_true, ite_false, ite_true, heq, hbk]

/-- **THEOREM 14 (`plan_extends_split4`)**: with every leg deliverable, nothing held and a full drip window, the v6
    plan is exactly the v3 4-way split. -/
theorem plan_extends_split4 (a pb bb lb den : UInt64) (h : PlanOk a 0 pb bb lb) (hd : DripOk den den) :
    (planProtocol a pb bb true).toNat = protocolShareNat a.toNat pb.toNat ∧
    (planBuffer a bb true).toNat = bufferShareNat a.toNat bb.toNat ∧
    (planLpPay a 0 lb false true den den).toNat = lpShareNat a.toNat lb.toNat ∧
    (planCreator a pb bb lb).toNat = creatorShare4Nat a.toNat pb.toNat bb.toNat lb.toNat := by
  refine ⟨?_, ?_, ?_, plan_creator_independent a 0 pb bb lb h⟩
  · simp only [planProtocol, ite_true]; exact bpsShare_toNat a pb (by have := h.bps; omega)
  · simp only [planBuffer, ite_true]; exact bpsShare_toNat a bb (by have := h.bps; omega)
  · have := (plan_drip_full a 0 pb bb lb den h hd).2
    rw [this]; simp [lpShareNat]

/-! ### Runtime helpers -/

/-! ### v8 mark state (council r4 #1), v9 clamp resolution and EWMA terms (council r5 #1-#4) -/

/-- `p` (the Core mark) is within one Core clamp step of `t` (the feed's price), measured as Core measures it at `p`:
    `|p - t| <= ⌊p · mv / 10⁴⌋` (`maxAllowed`, SimpleOps.lean:211-216). The runtime check is `withinStepU` (`withinStepU_iff`). -/
def withinStepNat (p t mv : Nat) : Prop := (if p ≥ t then p - t else t - p) ≤ p * mv / 10_000

/-- THEOREM 17 (`mark_synced_bounds`): a mark `Activate` accepts is within `mv` bps of the feed price on both sides,
    `p·(10⁴ − mv) ≤ t·10⁴ ≤ p·(10⁴ + mv)` (with `mv <= CANON_MAX_MOVE_BPS = 100`: within 1%). -/
theorem mark_synced_bounds (p t mv : Nat) (h : withinStepNat p t mv) :
    p * (10_000 - mv) ≤ t * 10_000 ∧ t * 10_000 ≤ p * (10_000 + mv) := by
  unfold withinStepNat at h
  have hd : p * mv / 10_000 * 10_000 ≤ p * mv := Nat.div_mul_le_self _ _
  rw [Nat.mul_sub, Nat.mul_add]
  generalize p * mv / 10_000 = d at h hd
  generalize p * mv = q at hd ⊢
  split at h <;> omega

/-- v9: Core's clamp step at mark `p`, `⌊p · mv / 10⁴⌋` (exact in `UInt64` for `p <= MAX_PRICE`, `mv <= 10⁴`: `stepU_toNat`). -/
def stepU (p mv : UInt64) : UInt64 := p * mv / BPS_DEN
/-- v9: the Activate mark check (`checkMarkSynced`): `|p - t| <= stepU p mv`. -/
def withinStepU (p t mv : UInt64) : Bool := (if p ≥ t then p - t else t - p) ≤ stepU p mv
/-- v9 (r5 #1, veto): Core's step at `p` is nonzero even at the HALVED rate it uses for consecutive-slot cranks
    (`effMaxMove = mv >>> 1`, SimpleOps.lean:212-213, OracleAdapter.lean:656-657). -/
def resolvedU (p mv : UInt64) : Bool := stepU p (mv >>> 1) ≥ 1
/-- v10 (r6 #4): resolution WITH HEADROOM: Core's halved step at `p` is at least 2, so the price can halve before the step is 0
    (THEOREM 22). `Activate` needs it at the mark and the feed; `UnverifyMark` clears `verified` once the mark loses it, while
    the mark still moves (v9 cleared it only after the step was already 0). -/
def headroomU (p mv : UInt64) : Bool := stepU p (mv >>> 1) ≥ 2
/-- v10: the slots since the oracle last updated the Core mark, as Core measures it for Op 14 (SimpleOps.lean:276). -/
def markAgeU (curSlot lastSlot : UInt64) : UInt64 := if curSlot ≥ lastSlot then curSlot - lastSlot else 0
/-- v10 (council r6 root): the LIVE predicate of a verified market's Core state, symptom first: the market is ACTIVE, its mark was
    updated within `lim` slots (`markAgeLimitU`: 150 adapter, relay below) (a mark that stops updating fails this whatever stopped it), it has room below the
    ceiling (`CANON_MAX_MARK`) and resolution with headroom. `UnverifyMark` (Op 9) clears `verified` exactly when it is false;
    `Activate` checks every clause (THEOREM 23 `activate_checks_live`); the client's `markLive` mirrors it. -/
def markLiveU (st : UInt8) (p mv age lim : UInt64) : Bool :=
  st == STATUS_ACTIVE && p ≤ CANON_MAX_MARK && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && headroomU p mv
/-- v10 (relay class): the mark-age limit of `markLiveU` by oracle class. The adapter class cranks every slot, so
    `CANON_MAX_MARK_AGE`. FeedRelay legitimately HOLDS cranks (a successful crank without the Core CPI, `EVT_HOLD`; relay rounds 7-8) while
    `dt < holdDt = maxStaleness - max(1, maxStaleness/8)` (a flat source before `minFundDt` or, while funding is owed, before `holdDt`;
    cap-limited holds; any crank at `dt = 0`; FeedRelay `gateRefuses`, `crankHolds_pos`), and never holds in `[holdDt, maxStaleness]`
    (`relay_heartbeat_window`), so its limit is `maxStaleness - maxStaleness/16`: above `holdDt`, below Core's wind-down
    (THEOREM 26 `relay_age_window`). -/
def markAgeLimitU (cls : UInt8) (ms : UInt64) : UInt64 :=
  if cls == 1 then ms - (ms >>> 4) else CANON_MAX_MARK_AGE
/-- v10: `|x - y|` in `UInt64` (no underflow). -/
def distU (x y : UInt64) : UInt64 := if x ≥ y then x - y else y - x
/-- v10 r8 (council lean-launcher-r8 #1, #2, veto): the DISTANCE rule of a verified mark `p` against the source price `t` the pinned
    oracle reads now (adapter: base, or base / quote; relay: its Pyth source): `|p - t| · 10⁴ ≤ CANON_MAX_MARK_DEV_BPS · t`, i.e. within
    2% of the source (THEOREM 29), whatever the market's `maxMoveBps`, the oracle class, or why the mark is behind (Core's clamp on a
    fast feed, a FeedRelay hold, a halt). Both prices at most `MAX_PRICE` (no `UInt64` overflow: 10¹² · 10⁴ < 2⁶⁴); a price above it is
    outside the band. Replaces r7's `trackingU` (a catch-up TIME bound of `150 · ⌊mv/2⌋` bps of the mark). `UnverifyMark` (Op 9, extended
    form) clears `verified` exactly when it is false; `Activate`'s one-step check implies it (THEOREM 30); BufferTranche `InitTranche`
    requires it (`verifiedNow`); the client's `markBandOk` mirrors it. -/
def markBandU (p t : UInt64) : Bool :=
  p ≤ MAX_PRICE && t ≤ MAX_PRICE && distU p t * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * t
/-! ### v10 r9 (council lean-launcher-r9 #4, owner decision): reading classes of the pinned oracle for `UnverifyMark` / `verifiedNow`
    A pinned leg (or relay source) whose identity checks pass (key, owner, Pyth format, feed id: a forged or wrong account still fails the
    transaction and never strips) is read in one of three classes:
    - `READ_OK`: readable now (age within the cfg's `maxAge`, confidence within its bound, ratio in `(0, MAX_PRICE]`): the band applies;
    - `READ_GAP`: a plain gap, `maxAge < age <= graceAgeU maxAge` (r9 / r10: `2 · maxAge` = 120 s; r11: `maxAge + 120 s` = 180 s at the
      canonical 60 s), confidence within the bound: no strip
      (real Pyth gaps reach 66 s: no flapping), and `verifiedNow` is false (fail closed: `Activate` and `verifiedNow` keep `maxAge` = 60 s);
    - `READ_UNREADABLE`: genuinely unreadable: older than the grace, confidence wider than the bound, a ratio outside `(0, MAX_PRICE]`,
      or a halted relay: `UnverifyMark` strips (THEOREM 31).
    v10 r10 (owner decision PROD-009, refines PROD-007): one wide-confidence or otherwise unreadable print does NOT strip at once. The
    classes are now per print (`printClassU`): `READ_UNREADABLE` only when the pinned account's print is older than the grace (no print of
    any kind for 120 s: THEOREM 38) or the relay is halted (the guardian's act, read before the source); a bad print inside the grace (wide
    confidence, out-of-range or unscalable price, a ratio outside `(0, MAX_PRICE]`, a publish time ahead of the clock) is `READ_GAP` (keep).
    A run of bad prints strips through the state rule: Toly's Crank refuses every bad print, so the Core mark stops; Op 9 judges the mark's
    age at `unverifyAgeLimitU` (r10 adapter class: 2 x 150 slots; r11 both classes: the hold horizon + 316 slots) instead of 150. -/
def READ_OK         : UInt8 := 0
def READ_GAP        : UInt8 := 1
def READ_UNREADABLE : UInt8 := 2
/-- v10 r11 (owner decisions PROD-009 / PROD-011, council lean-launcher-r11 #1, #3, #7): PROD-009's grace, both oracle classes, both strip
    paths: no readable in-band price for longer than 120 s. Path A (the pinned print's publish time, `graceAgeU`) counts it in seconds;
    path B (the Core mark's age, `unverifyAgeLimitU`) in slots, `CANON_GRACE_SLOTS`. -/
def CANON_GRACE_SECS : UInt64 := 120
/-- v10 r11 (council r11 #3): the state-rule grace in slots. 316 slots last at least 120 s whenever a slot lasts at least 380 ms
    (316 x 380 ms = 120.08 s; ASSUMED slot time, THEOREM 39c `grace_slots_secs`); r10 used 300 slots (120 s only at 400 ms, 114 s at 380 ms).
    Faster slots shorten the grace in seconds (a strip can come early), slower ones lengthen it. -/
def CANON_GRACE_SLOTS : UInt64 := 316
/-- v10 r11 (council r11 #7, ONE grace origin): the publish age past which the pinned print is past the grace, `maxAge + 120 s`
    (saturating; 180 s at the canonical 60 s). The origin of both strip paths is the last moment a readable price could have existed: a
    print is readable only while at most `maxAge` old (`tolyFreshU`; a print ahead of the clock is younger still), and the Pyth push oracle
    overwrites its account only with a newer print, so no readable price existed after `publishTime + maxAge` (THEOREM 39a). r9 / r10
    used `2 · maxAge` from the publish time, which ends only 60 s after the last readable moment. -/
def graceAgeU (m : UInt64) : UInt64 := if m ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SECS then m + CANON_GRACE_SECS else 0xFFFFFFFFFFFFFFFF
/-- Toly's Pyth freshness test at age `m` without the posted-slot clause (age-independent), as `parseOracleFeed` evaluates it
    (OracleAdapter.lean:442-445): the publish time at most `m` behind the clock, or at most 30 s ahead of it. -/
def tolyFreshU (curTs pubTime m : UInt64) : Bool :=
  (pubTime >>> 63) == 0 && (curTs >>> 63) == 0 &&
    ((curTs >= pubTime && (curTs - pubTime) <= m) || (pubTime > curTs && (pubTime - curTs) <= 30))
/-- v10 r10 (owner decision PROD-009): the pinned account's print is older than the grace `g`: published at or before the clock and more
    than `g` seconds ago. The Pyth PUSH ORACLE (`update_price_feed`) only writes a print with a NEWER publish time over its price-feed PDA,
    and only such PDAs can be pinned (`verifyPushPda`; r11, council r11 #2: the Pyth receiver alone does not give this, its write authority
    can post an older print to an account it owns), so no print of any kind (readable or not) has been posted for more than `g` seconds,
    and the last readable one is at least as old (THEOREM 39a; at `g = graceAgeU maxAge` no readable price for more than 120 s). A publish time ahead of the clock (Solana's clock lagging Pythnet's, or a print more than 30 s
    ahead, which Toly's test refuses) is never past the grace: such a print is a bad fresh print (a gap). -/
def pastGraceU (curTs pubTime g : UInt64) : Bool := pubTime ≤ curTs && curTs - pubTime > g
/-- v10 r10 (council lean-launcher-r10 #1): Toly's Pyth price scaling (`parseOracleFeed` PYTH_V2 branch, OracleAdapter.lean:433-464, with
    `scaleU64ToE6` / `scaleU64ToE6Ceil` :352-371) as one pure function `(good, priceE6, confE6)`. Every case in which his parser fails the
    transaction on the price or its scaling (a raw price <= 0 or with the i64 sign bit, an exponent below -18 or above +6, a scaling
    overflow, a price that scales to 0 or above `MAX_PRICE`, a confidence that overflows) is `good = false` here: `legRead` reads such a
    print as a bad print instead of failing the transaction (Toly's Crank refuses it, so the Core mark does not move on it). -/
def pythScaleRawU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  if !(rawPrice > 0 && (rawPrice >>> 63) == 0) then (false, 0, 0)
  else if (rawExpo &&& 0x80000000) != 0 then
    let negExp := (0 - rawExpo).toUInt64
    if negExp > 18 then (false, 0, 0)
    else if negExp == 6 then (true, rawPrice, rawConf)
    else if negExp > 6 then
      let dv := OracleAdapter.pow10Loop 1 (negExp - 6)
      (true, rawPrice / dv, rawConf / dv + (if rawConf % dv != 0 then 1 else 0))
    else
      let mult := OracleAdapter.pow10Loop 1 (6 - negExp)
      let pr := rawPrice * mult
      let cf := rawConf * mult
      (pr / mult == rawPrice && cf / mult == rawConf, pr, cf)
  else
    let posExp := rawExpo.toUInt64
    if posExp > 6 then (false, 0, 0)
    else
      let mult := OracleAdapter.pow10Loop 1 (posExp + 6)
      let pr := rawPrice * mult
      let cf := rawConf * mult
      (pr / mult == rawPrice && (rawConf == 0 || cf / mult == rawConf), pr, cf)
/-- `pythScaleRawU` and the range Toly requires of the scaled price (`pE6 > 0 && pE6 <= MAX_PRICE`, OracleAdapter.lean:455, :463). -/
def pythScaleU (rawPrice rawConf : UInt64) (rawExpo : UInt32) : Bool × UInt64 × UInt64 :=
  let r := pythScaleRawU rawPrice rawConf rawExpo
  (r.1 && r.2.1 > 0 && r.2.1 ≤ MAX_PRICE, r.2.1, r.2.2)
/-- v10 r10 (PROD-009): the class of one print: past the grace (`pastGraceU`) -> `READ_UNREADABLE` (Op 9 strips); fresh at `maxAge` (Toly's
    test, posted slot not ahead) and good (`pythScaleU` good, confidence within the cfg's bound) -> `READ_OK`; otherwise -> `READ_GAP`: a
    plain gap (60-120 s) OR a bad print inside the grace (wide confidence, a price Toly cannot scale or outside `(0, MAX_PRICE]`, a publish
    time ahead of the clock): one such print never strips at once (THEOREM 32), and `verifiedNow` is false on it (fail closed). -/
def printClassU (old fresh good : Bool) : UInt8 :=
  if old then READ_UNREADABLE else if fresh && good then READ_OK else READ_GAP
/-- v10 r11 (council r11 #1, owner decision PROD-011): the oracle class's HOLD HORIZON: how many slots past the Core mark's last update an
    honest oracle may still legitimately not land while a readable price exists. Adapter class 0: Toly's Crank lands every slot a readable
    price allows (it has no hold). Relay class 1: FeedRelay holds a crank (a successful crank without the Core CPI) only while
    `dt < holdDt = ms - max(1, ms/8)` (`FeedRelay.holdDtOf`, the relay's own function; G1 `gate_open_after_hold`: never at `dt >= holdDt`). -/
def holdHorizonU (cls : UInt8) (ms : UInt64) : UInt64 := if cls == 1 then FeedRelay.holdDtOf ms else 0
/-- v10 r10 / r11 (owner decisions PROD-009, PROD-011): the mark-age limit `UnverifyMark` (Op 9) judges the state rule at: the class's hold
    horizon plus the grace, `holdHorizonU cls ms + CANON_GRACE_SLOTS` (saturating), never below `markAgeLimitU` (so THEOREM 34c holds for
    every `ms`). Toly's Crank and FeedRelay's Crank refuse every bad print (wide confidence, an unscalable or out-of-range price, a stale
    source), so while bad prints last the Core mark stops. With an honest keeper (a crank every slot; it lands whenever a readable price
    exists and the class does not hold) a mark age above the limit means no slot of the last 316 had a readable price (THEOREM 39b), i.e.
    no readable price for more than 120 s at slots of at least 380 ms (THEOREM 39c). Canonical values: adapter 316; relay 579 (ms 300),
    841 (ms 600), 1629 (ms 1500). r10 kept the relay class at `markAgeLimitU` (`ms - ms/16`): after an honest hold to `holdDt` a bad
    source run of only `ms/16` slots (7-38 s) stripped (council r11 #1). Relay and adapter limits can exceed Core's wind-down horizon
    `ms` (Op 14 `age > ms`) for the relay class (`relay_limit_above_ms`); r12: the adapter class cannot (LaunchMarket needs `ms ≥ 316`,
    THEOREM 41). A market Op 14 winds down is no longer ACTIVE, and Op 9 strips it at once (`markLiveU` status): the label is strippable at
    once after Op 14, and (r12) at once after the market account is closed or re-created (`identityU`); it is not stripped by itself (the
    byte stays until someone sends Op 9). `Activate`, `verifiedNow` and the client never trust the byte alone: they recompute the mark at
    `markAgeLimitU` (below `ms`), the 2% band and (r12) the identity, and fail closed. -/
def unverifyAgeLimitU (cls : UInt8) (ms : UInt64) : UInt64 :=
  let h := holdHorizonU cls ms
  let g := if h ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SLOTS then h + CANON_GRACE_SLOTS else 0xFFFFFFFFFFFFFFFF
  let m := markAgeLimitU cls ms
  if m ≤ g then g else m
/-- v10 r9: the class of two legs read together: the worse one (unreadable > gap > ok). -/
def worstU (a b : UInt8) : UInt8 := if a ≥ b then a else b
/-- v10 r9: Op 9's decision codes. -/
def UM_KEEP       : UInt8 := 0
def UM_STRIP_STATE : UInt8 := 1
def UM_STRIP_UNREADABLE : UInt8 := 2
def UM_STRIP_BAND : UInt8 := 3
/-- v10 r9: `UnverifyMark`'s whole decision (extended form) as a pure function of the Core state rule `live` (`markLiveU`), the oracle's
    reading class `k` and price `t`, and the mark `p`: strip when the state rule fails, when the price is genuinely unreadable, or when it is
    readable and the mark is outside the band; keep otherwise (a plain gap keeps). The handler calls exactly this (THEOREMS 31-34). -/
def unverifyDecideU (live : Bool) (k : UInt8) (p t : UInt64) : UInt8 :=
  if !live then UM_STRIP_STATE
  else if k == READ_UNREADABLE then UM_STRIP_UNREADABLE
  else if k == READ_OK && !markBandU p t then UM_STRIP_BAND
  else UM_KEEP
/-- v10 r9: `verifiedNow`'s rule as a pure function: live, readable now, inside the band. -/
def verifiedRuleU (live : Bool) (k : UInt8) (p t : UInt64) : Bool := live && k == READ_OK && markBandU p t
/-- v10 r12 (council lean-launcher-r12 #1, veto): the IDENTITY of a verified label: the market account at `record.market` is the Core
    instance `Activate` judged, with the oracle authority `Activate` judged. Conjuncts: `ex` the account exists as a Core market (owned by
    `cfg.percProg`, `MktOff.size`, `MAGIC_MARKET`); `dx` its dex is `cfg.dex`; `mi` its `marketId` is `record.marketId`; `oa` its
    `oracleAuth` is `PDA[tag(cls), record.adapterCfg, record.oracleBump]` under the class's pinned program. Core numbers markets per dex
    (`Dex.nextMarketId`, SimpleOps.lean:64, :111-112), so `(dex, marketId)` names one instance; Core writes `oracleAuth` only in
    `CreateMarket` (:121), so under Core d8dee78 `oa` follows from `ex ∧ dx ∧ mi` (kept: it is the property the label certifies, and it
    does not depend on Core never adding an `oracleAuth` setter). -/
def identityU (ex dx mi oa : Bool) : Bool := ex && dx && mi && oa
/-- v10 r12: Op 9's decision code for a label whose identity no longer holds (event `(marketId, 252, 0, 0)`). -/
def UM_STRIP_IDENTITY : UInt8 := 4
/-- v10 r12: `UnverifyMark`'s whole decision (extended form): identity first (no oracle read on a foreign or missing market), then the
    r9-r11 rule `unverifyDecideU`. The short form strips on `!ident` or `!live` and keeps otherwise. -/
def op9DecideU (ident live : Bool) (k : UInt8) (p t : UInt64) : UInt8 :=
  if !ident then UM_STRIP_IDENTITY else unverifyDecideU live k p t
/-- v10 r12: Op 9's short form (3 accounts, no oracle): strip on a broken identity or a failed state rule. -/
def op9ShortDecideU (ident live : Bool) : UInt8 :=
  if !ident then UM_STRIP_IDENTITY else if !live then UM_STRIP_STATE else UM_KEEP
/-- v10 r12: `verifiedNow`'s rule with identity: the instance fields (`dx`, `mi`, `oa`; the caller pins key, owner, size, magic) AND
    `verifiedRuleU`. -/
def verifiedNowRuleU (ident live : Bool) (k : UInt8) (p t : UInt64) : Bool := ident && verifiedRuleU live k p t
/-- v10 r12 (council lean-launcher-r12 #4, owner decision): `LaunchMarket`'s staleness rule: an adapter-class market (0) needs
    `maxStaleness ≥ CANON_GRACE_SLOTS` (316), so Op 9's adapter limit (316, `op9_age_canonical`) is never above Core's wind-down horizon
    (Op 14 `age > ms`): the 120 s grace fits inside it (THEOREM 41). The relay class keeps Activate's `[300, 1500]`. -/
def launchStaleOkU (cls : UInt8) (ms : UInt64) : Bool := cls != 0 || ms ≥ CANON_GRACE_SLOTS
/-- v9 (r5 #3): canonical EWMA terms of a verified market (`requireEwmaTerms`): pass-through, or
    `alpha ∈ [CANON_MIN_ALPHA_BPS, 10⁴]` with the outlier clamp off or `maxDev ∈ [CANON_MIN_DEV_BPS, 10⁴]` and
    `alpha · maxDev >= mv · 10⁴` (one crank's reach at the clamp covers a Core step). -/
def ewmaTermsU (alpha maxDev mv : UInt64) : Bool :=
  alpha == 0 || (alpha >= CANON_MIN_ALPHA_BPS && alpha <= BPS_DEN &&
    (maxDev == 0 || (maxDev >= CANON_MIN_DEV_BPS && maxDev <= BPS_DEN && alpha * maxDev >= mv * BPS_DEN)))

/-- Lemma: the runtime EWMA-terms check gives THEOREM 21's hypotheses. -/
theorem ewmaTermsU_spec (alpha maxDev mv : UInt64) (hm : mv.toNat ≤ 10_000) (h : ewmaTermsU alpha maxDev mv = true)
    (ha : alpha ≠ 0) :
    5_000 ≤ alpha.toNat ∧ alpha.toNat ≤ 10_000 ∧ (maxDev.toNat = 0 ∨ mv.toNat * 10_000 ≤ alpha.toNat * maxDev.toNat) := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  unfold ewmaTermsU at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, ha, false_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : 5_000 ≤ alpha.toNat := UInt64.le_iff_toNat_le.mp h1
  have h2' : alpha.toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp h2
  refine ⟨h1', h2', ?_⟩
  rcases h3 with h3 | ⟨⟨_, h4⟩, h5⟩
  · left; rw [h3]; rfl
  · right
    have h4' : maxDev.toNat ≤ 10_000 := UInt64.le_iff_toNat_le.mp h4
    have e1 : (alpha * maxDev).toNat = alpha.toNat * maxDev.toNat := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
      have : alpha.toNat * maxDev.toNat ≤ 10_000 * 10_000 := Nat.mul_le_mul h2' h4'
      omega
    have e2 : (mv * BPS_DEN).toNat = mv.toNat * 10_000 := by
      rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt; have : BPS_DEN.toNat = 10_000 := rfl; rw [this]; omega
    have := UInt64.le_iff_toNat_le.mp h5
    rw [e1, e2] at this; exact this

/-- Lemma: `stepU` is the `Nat` floor `⌊p · mv / 10⁴⌋` (no overflow for `p <= MAX_PRICE`, `mv <= 10⁴`). -/
theorem stepU_toNat (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    (stepU p mv).toNat = p.toNat * mv.toNat / 10_000 := by
  unfold stepU
  have hmul : (p * mv).toNat = p.toNat * mv.toNat := by
    rw [UInt64.toNat_mul]; apply Nat.mod_eq_of_lt
    have : p.toNat * mv.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul hp hm
    have : (2:Nat)^64 = 18446744073709551616 := rfl
    omega
  rw [UInt64.toNat_div, hmul]; rfl

/-- Lemma: the runtime band check is exactly `withinStepNat`. -/
theorem withinStepU_iff (p t mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    withinStepU p t mv = true ↔ withinStepNat p.toNat t.toNat mv.toNat := by
  unfold withinStepU withinStepNat
  have hs := stepU_toNat p mv hp hm
  rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, hs]
  by_cases h : p ≥ t
  · have h' : p.toNat ≥ t.toNat := UInt64.le_iff_toNat_le.mp h
    simp only [h, h', ite_true, UInt64.toNat_sub_of_le _ _ h]
  · have h' : ¬ p.toNat ≥ t.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
    have hlt : p ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
    simp only [h, h', ite_false, UInt64.toNat_sub_of_le _ _ hlt]

/-- Lemma: the runtime resolution check is `10⁴ <= p · ⌊mv / 2⌋`. -/
theorem resolvedU_iff (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    resolvedU p mv = true ↔ 10_000 ≤ p.toNat * (mv.toNat / 2) := by
  unfold resolvedU
  have hsh : (mv >>> 1).toNat = mv.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs := stepU_toNat p (mv >>> 1) hp (by rw [hsh]; omega)
  rw [hsh] at hs
  rw [decide_eq_true_iff, ge_iff_le, UInt64.le_iff_toNat_le, hs]
  have h1 : (1:UInt64).toNat = 1 := rfl
  rw [h1, Nat.le_div_iff_mul_le (by decide)]

/-- Lemma (v10): the runtime headroom check is `2 · 10⁴ <= p · ⌊mv / 2⌋`. -/
theorem headroomU_iff (p mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (hm : mv.toNat ≤ 10_000) :
    headroomU p mv = true ↔ 20_000 ≤ p.toNat * (mv.toNat / 2) := by
  unfold headroomU
  have hsh : (mv >>> 1).toNat = mv.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hs := stepU_toNat p (mv >>> 1) hp (by rw [hsh]; omega)
  rw [hsh] at hs
  rw [decide_eq_true_iff, ge_iff_le, UInt64.le_iff_toNat_le, hs]
  have h2 : (2:UInt64).toNat = 2 := rfl
  rw [h2, Nat.le_div_iff_mul_le (by decide)]

/-- Lemma (v10): headroom implies resolution. -/
theorem headroomU_resolved (p mv : UInt64) (h : headroomU p mv = true) : resolvedU p mv = true := by
  unfold headroomU at h; unfold resolvedU
  simp only [decide_eq_true_eq, ge_iff_le] at h ⊢
  rw [UInt64.le_iff_toNat_le] at h ⊢
  have e1 : (1:UInt64).toNat = 1 := rfl
  have e2 : (2:UInt64).toNat = 2 := rfl
  omega

/-- THEOREM 22 (`headroom_keeps_resolution`, r6 #4): a mark with headroom (`2 · 10⁴ <= p · h`, `headroomU_iff`) keeps resolution
    (`10⁴ <= q · h`, `resolvedU_iff`) at every price `q >= p / 2`: the price can halve before Core's halved step is 0, so
    `UnverifyMark` (which fires once headroom is lost) can clear `verified` while the mark still moves. -/
theorem headroom_keeps_resolution (p q h : Nat) (hh : 20_000 ≤ p * h) (hq : p ≤ 2 * q) : 10_000 ≤ q * h := by
  have : p * h ≤ 2 * q * h := Nat.mul_le_mul_right h hq
  rw [Nat.mul_assoc] at this; omega

/-- Lemma (v10): `markAgeU` is the truncated slot difference `curSlot - lastSlot`. -/
theorem markAgeU_toNat (c l : UInt64) : (markAgeU c l).toNat = c.toNat - l.toNat := by
  unfold markAgeU
  by_cases h : c ≥ l
  · simp only [h, ite_true]; rw [UInt64.toNat_sub_of_le _ _ h]
  · have h' : ¬ l.toNat ≤ c.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
    simp only [h, ite_false]; show (0:UInt64).toNat = _; rw [show (0:UInt64).toNat = 0 from rfl]; omega

/-- THEOREM 23 (`activate_checks_live`, council r6 root): the clauses `Activate` requires (Core status ACTIVE `mktNotActive`, mark at
    most `CANON_MAX_MARK` `markHeadroom`, canonical `mv` `markTerms`, mark age at most the class limit `lim` (`markAgeLimitU`) `markStale`, headroom
    `markResolution`) make `markLiveU` true: `Activate` never grants a label that `UnverifyMark` could clear in the same slot. -/
theorem activate_checks_live (st : UInt8) (p mv age lim : UInt64) (hs : st = STATUS_ACTIVE) (hp : p ≤ CANON_MAX_MARK)
    (hm : mv ≤ CANON_MAX_MOVE_BPS) (ha : age ≤ lim) (hh : headroomU p mv = true) :
    markLiveU st p mv age lim = true := by
  unfold markLiveU; simp [hs, hp, hm, ha, hh]

/-- THEOREM 24 (`stale_not_live`, council r6 #1, #2, LOW #5): a mark not updated for more than its class limit `lim` slots is not live,
    whatever the cause (feed above `MAX_PRICE`, confidence wider than the bound, stale feed, OI notional cap, relay halt), so
    `UnverifyMark` clears `verified` (anyone may send it) and the client's `markLive` drops the label at once. -/
theorem stale_not_live (st : UInt8) (p mv age lim : UInt64) (ha : lim < age) : markLiveU st p mv age lim = false := by
  unfold markLiveU
  have : ¬ age ≤ lim := fun h => absurd (UInt64.lt_of_lt_of_le ha h) (UInt64.lt_irrefl _)
  simp [this]

/-- THEOREM 25 (`ceiling_not_live`, council r6 #1, veto): a mark above `CANON_MAX_MARK` (half of Core's `MAX_PRICE`) is not live, so
    `UnverifyMark` clears `verified` before the mark can reach the ceiling where Core and the adapter refuse every crank. -/
theorem ceiling_not_live (st : UInt8) (p mv age lim : UInt64) (hp : CANON_MAX_MARK < p) : markLiveU st p mv age lim = false := by
  unfold markLiveU
  have : ¬ p ≤ CANON_MAX_MARK := fun h => absurd (UInt64.lt_of_lt_of_le hp h) (UInt64.lt_irrefl _)
  simp [this]

/-- THEOREM 26 (`relay_age_window`, v10 relay class): for a canonical `maxStaleness` (`[CANON_MIN_STALENESS, CANON_MAX_STALENESS]`),
    the relay limit `ms - ms/16` is above FeedRelay's hold window `holdDtNat ms` (by at least 18 slots of keeper slack, so an
    honest relay mark is never un-verifiable: a crank lands by `holdDt`) and below `ms` (by at least 18 slots, so `UnverifyMark`
    can clear the label before Core's Op 14 wind-down at the frozen mark), and above any `minFundDt` the relay class accepts. -/
theorem relay_age_window (ms fdt : Nat) (h1 : 300 ≤ ms) (h2 : ms ≤ 1_500) (hf : 2 * fdt ≤ ms) :
    FeedRelay.holdDtNat ms + 18 ≤ ms - ms / 16 ∧ ms - ms / 16 + 18 ≤ ms ∧ fdt < ms - ms / 16 := by
  unfold FeedRelay.holdDtNat
  have hm : max 1 (ms / 8) = ms / 8 := by simp only [Nat.max_def]; split <;> omega
  rw [hm]; omega

/-- Lemma (v10): the relay-class limit is `ms - ms >>> 4` and the adapter-class limit is `CANON_MAX_MARK_AGE`. -/
theorem markAgeLimitU_cases (cls : UInt8) (ms : UInt64) :
    markAgeLimitU cls ms = (if cls = 1 then ms - (ms >>> 4) else CANON_MAX_MARK_AGE) := by
  unfold markAgeLimitU; by_cases h : cls = 1 <;> simp [h]

/-- THEOREM 18 (`synced_crank_lands_on_feed`): from a mark within one step of a target `t` (`withinStepNat`), one crank at the full
    step (a non-consecutive slot) lands exactly on `t` in Toly's crank model `clampedStepNat` (OracleAdapter.lean:161, the step his
    `computeCrankStep` takes, OA:651-667). At a consecutive slot Core halves the step; THEOREM 19 still applies.
    v10 (council r6 #3): `t` is the price the crank TARGETS. With pass-through (alpha 0) that is the feed. With smoothing
    (alpha > 0) it is the EWMA blend (OA:806-808), not the raw feed: v9's doc said "lands on the feed", which is false there.
    `Activate` bounds a seeded EWMA to the feed's own published confidence (`|ewma - raw| <= conf`, and half a Core step), so the
    target is within the feed's confidence interval and the gap at least halves per crank (THEOREM 21). -/
theorem synced_crank_lands_on_feed (p t mv : Nat) (ht : 1 ≤ t) (h : withinStepNat p t mv) :
    (OracleAdapter.clampedStepNat p t mv).1 = t := by
  unfold withinStepNat at h; unfold OracleAdapter.clampedStepNat
  generalize p * mv / 10_000 = m at h ⊢
  by_cases h1 : t ≥ p
  · simp only [h1, ite_true]; split at h <;> omega
  · simp only [h1, ite_false]; split at h
    · split <;> omega
    · omega

/-- THEOREM 19 (`resolved_crank_moves`): with clamp resolution at the step in use (`10⁴ <= p · eff`; `resolvedU` gives it for
    both `eff = mv` and `eff = mv >>> 1`), every crank toward a different target `t` moves the mark strictly toward it and never
    past it (Toly's `clampedStepNat`). So a verified market's mark cannot freeze while it keeps resolution (r5 #1). -/
theorem resolved_crank_moves (p t eff : Nat) (hr : 10_000 ≤ p * eff) (hne : t ≠ p) (ht : 1 ≤ t) :
    (if t ≥ p then p < (OracleAdapter.clampedStepNat p t eff).1 ∧ (OracleAdapter.clampedStepNat p t eff).1 ≤ t
     else t ≤ (OracleAdapter.clampedStepNat p t eff).1 ∧ (OracleAdapter.clampedStepNat p t eff).1 < p) := by
  unfold OracleAdapter.clampedStepNat
  have hm : 1 ≤ p * eff / 10_000 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  generalize p * eff / 10_000 = m at hm ⊢
  by_cases h1 : t ≥ p
  · simp only [h1, ite_true]; omega
  · simp only [h1, ite_false]; split <;> omega

/-- Toly's `ewmaBlendU64` read in `Nat` (OracleAdapter.lean:390-399): ceiling step, never overshoots. -/
def ewmaCeilNat (prev spot a : Nat) : Nat :=
  if prev = 0 ∨ a = 0 ∨ a ≥ 10_000 then spot
  else if spot > prev then prev + min (((spot - prev) * a + 9_999) / 10_000) (spot - prev)
  else prev - min (((prev - spot) * a + 9_999) / 10_000) (prev - spot)

/-- THEOREM 20 (`ewmaBlendU64_toNat`): Toly's runtime EWMA blend `ewmaBlendU64` (OracleAdapter.lean:390-399, also FeedRelay's)
    is exactly `ewmaCeilNat` for prices up to `MAX_PRICE` and `alpha <= 10⁴`. -/
theorem ewmaBlendU64_toNat (prev spot a : UInt64) (hp : prev.toNat ≤ 1_000_000_000_000) (hs : spot.toNat ≤ 1_000_000_000_000)
    (ha : a.toNat ≤ 10_000) :
    (OracleAdapter.ewmaBlendU64 prev spot a).toNat = ewmaCeilNat prev.toNat spot.toNat a.toNat := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hB : (BPS_DEN).toNat = 10_000 := rfl
  unfold OracleAdapter.ewmaBlendU64 ewmaCeilNat
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ BPS_DEN
  · have h0' : prev.toNat = 0 ∨ a.toNat = 0 ∨ a.toNat ≥ 10_000 := by
      rcases h0 with h | h | h
      · left; rw [h]; rfl
      · right; left; rw [h]; rfl
      · right; right; rw [← hB]; exact UInt64.le_iff_toNat_le.mp h
    have : (prev == 0 || a == 0 || a >= BPS_DEN) = true := by
      rcases h0 with h | h | h <;> simp [h]
    simp only [this, ite_true, h0', ite_true]
  · have h0' : ¬ (prev.toNat = 0 ∨ a.toNat = 0 ∨ a.toNat ≥ 10_000) := by
      intro h; apply h0
      rcases h with h | h | h
      · left; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
      · right; left; exact UInt64.toNat_inj.mp (by rw [h]; rfl)
      · right; right; exact UInt64.le_iff_toNat_le.mpr (by rw [hB]; exact h)
    have : (prev == 0 || a == 0 || a >= BPS_DEN) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not]
      exact ⟨⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr (Or.inl h))⟩, fun h => h0 (Or.inr (Or.inr h))⟩
    simp only [this, Bool.false_eq_true, ite_false, h0', ite_false]
    have ha' : a.toNat < 10_000 := by omega
    by_cases h1 : spot > prev
    · have h1' : spot.toNat > prev.toNat := UInt64.lt_iff_toNat_lt.mp h1
      simp only [h1, h1', ite_true]
      have hd : (spot - prev).toNat = spot.toNat - prev.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h1)
      have hm : ((spot - prev) * a).toNat = (spot.toNat - prev.toNat) * a.toNat := by
        rw [UInt64.toNat_mul, hd]; apply Nat.mod_eq_of_lt
        have : (spot.toNat - prev.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      have hq : (((spot - prev) * a + (BPS_DEN - 1)) / BPS_DEN).toNat = ((spot.toNat - prev.toNat) * a.toNat + 9_999) / 10_000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, hm]
        have : (BPS_DEN - 1).toNat = 9_999 := rfl
        rw [this, hB, Nat.mod_eq_of_lt]
        have : (spot.toNat - prev.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      generalize ((spot - prev) * a + (BPS_DEN - 1)) / BPS_DEN = q at hq ⊢
      by_cases h2 : q < spot - prev
      · have h2' : q.toNat < spot.toNat - prev.toNat := by rw [← hd]; exact UInt64.lt_iff_toNat_lt.mp h2
        simp only [h2, ite_true]
        rw [UInt64.toNat_add, hq, Nat.mod_eq_of_lt (by omega)]; omega
      · have h2' : ¬ q.toNat < spot.toNat - prev.toNat := by rw [← hd]; exact fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [h2, ite_false]
        rw [UInt64.toNat_add, hd, Nat.mod_eq_of_lt (by omega)]; omega
    · have h1' : ¬ spot.toNat > prev.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr h)
      have hle : spot ≤ prev := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [h1, h1', ite_false]
      have hd : (prev - spot).toNat = prev.toNat - spot.toNat := UInt64.toNat_sub_of_le _ _ hle
      have hm : ((prev - spot) * a).toNat = (prev.toNat - spot.toNat) * a.toNat := by
        rw [UInt64.toNat_mul, hd]; apply Nat.mod_eq_of_lt
        have : (prev.toNat - spot.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      have hq : (((prev - spot) * a + (BPS_DEN - 1)) / BPS_DEN).toNat = ((prev.toNat - spot.toNat) * a.toNat + 9_999) / 10_000 := by
        rw [UInt64.toNat_div, UInt64.toNat_add, hm]
        have : (BPS_DEN - 1).toNat = 9_999 := rfl
        rw [this, hB, Nat.mod_eq_of_lt]
        have : (prev.toNat - spot.toNat) * a.toNat ≤ 1_000_000_000_000 * 10_000 := Nat.mul_le_mul (by omega) ha
        omega
      generalize ((prev - spot) * a + (BPS_DEN - 1)) / BPS_DEN = q at hq ⊢
      by_cases h2 : q < prev - spot
      · have h2' : q.toNat < prev.toNat - spot.toNat := by rw [← hd]; exact UInt64.lt_iff_toNat_lt.mp h2
        simp only [h2, ite_true]
        have hql : q ≤ prev := UInt64.le_iff_toNat_le.mpr (by omega)
        rw [UInt64.toNat_sub_of_le _ _ hql, hq]; omega
      · have h2' : ¬ q.toNat < prev.toNat - spot.toNat := by rw [← hd]; exact fun h => h2 (UInt64.lt_iff_toNat_lt.mpr h)
        simp only [h2, ite_false]
        have hql : prev - spot ≤ prev := UInt64.le_iff_toNat_le.mpr (by rw [hd]; omega)
        rw [UInt64.toNat_sub_of_le _ _ hql, hd]; omega

/-- OA Crank's outlier clamp (OracleAdapter.lean:797-805): the raw base is held within `⌈prev · d / 10⁴⌉` of the EWMA. -/
def ewmaClampNat (prev raw d : Nat) : Nat :=
  if d > 0 ∧ prev > 0 then
    if raw > prev then (if raw - prev > (prev * d + 9_999) / 10_000 then prev + (prev * d + 9_999) / 10_000 else raw)
    else (if prev - raw > (prev * d + 9_999) / 10_000 then
            (if prev > (prev * d + 9_999) / 10_000 then prev - (prev * d + 9_999) / 10_000 else 1) else raw)
  else raw

/-- `|x - y|` in `Nat`. -/
def distN (x y : Nat) : Nat := if x ≥ y then x - y else y - x

/-- Lemma (v10 r8): the runtime band check is `|p - t| · 10⁴ ≤ 200 · t` in `Nat` (for `p, t ≤ MAX_PRICE`). -/
theorem markBandU_iff (p t : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000) :
    markBandU p t = true ↔ distN p.toNat t.toNat * 10_000 ≤ 200 * t.toNat := by
  have h64 : (2:Nat)^64 = 18446744073709551616 := rfl
  have hpu : p ≤ MAX_PRICE := UInt64.le_iff_toNat_le.mpr (by rw [show MAX_PRICE.toNat = 1_000_000_000_000 from rfl]; exact hp)
  have htu : t ≤ MAX_PRICE := UInt64.le_iff_toNat_le.mpr (by rw [show MAX_PRICE.toNat = 1_000_000_000_000 from rfl]; exact ht)
  have hd : (distU p t).toNat = distN p.toNat t.toNat := by
    unfold distU distN
    by_cases h : p ≥ t
    · have h' : p.toNat ≥ t.toNat := UInt64.le_iff_toNat_le.mp h
      simp only [h, h', ite_true, UInt64.toNat_sub_of_le _ _ h]
    · have h' : ¬ p.toNat ≥ t.toNat := fun hh => h (UInt64.le_iff_toNat_le.mpr hh)
      have hlt : p ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
      simp only [h, h', ite_false, UInt64.toNat_sub_of_le _ _ hlt]
  have hdle : distN p.toNat t.toNat ≤ 1_000_000_000_000 := by unfold distN; split <;> omega
  have e1 : (distU p t * BPS_DEN).toNat = distN p.toNat t.toNat * 10_000 := by
    rw [UInt64.toNat_mul, hd, show BPS_DEN.toNat = 10_000 from rfl]; apply Nat.mod_eq_of_lt; rw [h64]; omega
  have e2 : (CANON_MAX_MARK_DEV_BPS * t).toNat = 200 * t.toNat := by
    rw [UInt64.toNat_mul, show CANON_MAX_MARK_DEV_BPS.toNat = 200 from rfl]; apply Nat.mod_eq_of_lt; rw [h64]; omega
  unfold markBandU
  simp only [hpu, htu, decide_true, Bool.true_and, decide_eq_true_eq, UInt64.le_iff_toNat_le, e1, e2]

/-- THEOREM 29 (`band_bounds`, council lean-launcher-r8 #1): a mark inside the band is within 2% of the source price on both sides,
    `t · 9_800 ≤ p · 10⁴ ≤ t · 10_200` (`10⁴ ∓ CANON_MAX_MARK_DEV_BPS`): the guarantee a `verified` label carries, the same for every
    `maxMoveBps` and both oracle classes (r7's `trackingU` allowed 75% at mv 100). -/
theorem band_bounds (p t : Nat) (h : distN p t * 10_000 ≤ 200 * t) :
    t * 9_800 ≤ p * 10_000 ∧ p * 10_000 ≤ t * 10_200 := by
  unfold distN at h
  split at h <;> omega

/-- THEOREM 30 (`within_step_band`, council lean-launcher-r8 #1): a mark `Activate` accepts (within one Core step of the feed at a
    canonical `mv ≤ CANON_MAX_MOVE_BPS` = 100) is inside the band (at most 1.0102% < 2% of the source): `Activate` never grants a label
    that `UnverifyMark`'s distance rule could clear in the same slot. -/
theorem within_step_band (p t mv : Nat) (hm : mv ≤ 100) (h : withinStepNat p t mv) : distN p t * 10_000 ≤ 200 * t := by
  unfold withinStepNat at h; unfold distN
  have h1 : p * mv / 10_000 * 10_000 ≤ p * mv := Nat.div_mul_le_self _ _
  have h2 : p * mv ≤ p * 100 := Nat.mul_le_mul_left p hm
  generalize p * mv / 10_000 = s at h h1
  generalize p * mv = q at h1 h2
  have h3 : s * 100 ≤ p := by omega
  clear h1 h2
  split at h <;> split <;> omega

/-- THEOREM 30, runtime form: `withinStepU` (Activate's mark check) at a canonical `mv` implies `markBandU`. -/
theorem withinStepU_band (p t mv : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000)
    (hm : mv.toNat ≤ 100) (h : withinStepU p t mv = true) : markBandU p t = true := by
  rw [markBandU_iff p t hp ht]
  exact within_step_band p.toNat t.toNat mv.toNat hm ((withinStepU_iff p t mv hp (by omega)).mp h)

/-- THEOREM 31 (`unverify_unreadable_strips`, council lean-launcher-r9 #4, owner decision): while the Core state rule holds, a pinned price
    that is genuinely unreadable (older than the grace, confidence too wide, ratio outside `(0, MAX_PRICE]`, relay halted) strips. -/
theorem unverify_unreadable_strips (p t : UInt64) : unverifyDecideU true READ_UNREADABLE p t = UM_STRIP_UNREADABLE := by
  unfold unverifyDecideU; simp [READ_UNREADABLE]

/-- THEOREM 32 (`unverify_gap_keeps`): a plain gap (`maxAge < age <= graceAgeU maxAge`, confidence within the bound) never strips through the
    oracle, whatever the mark: no flapping on real 66 s Pyth gaps (the state rule `markLiveU` still applies). -/
theorem unverify_gap_keeps (p t : UInt64) : unverifyDecideU true READ_GAP p t = UM_KEEP := by
  unfold unverifyDecideU; simp [READ_GAP, READ_UNREADABLE, READ_OK]

/-- THEOREM 33 (`unverify_readable_band_iff`): on a readable price Op 9 strips exactly when the mark is outside the band. -/
theorem unverify_readable_band_iff (p t : UInt64) : unverifyDecideU true READ_OK p t ≠ UM_KEEP ↔ markBandU p t = false := by
  unfold unverifyDecideU
  cases h : markBandU p t <;> simp [READ_OK, READ_UNREADABLE, UM_KEEP, UM_STRIP_BAND]

/-- THEOREM 33, numeric form: a readable label Op 9 keeps (with live Core state) has its mark within 2% of the source on both sides. -/
theorem unverify_keep_readable_bounds (p t : UInt64) (hp : p.toNat ≤ 1_000_000_000_000) (ht : t.toNat ≤ 1_000_000_000_000)
    (h : unverifyDecideU true READ_OK p t = UM_KEEP) :
    t.toNat * 9_800 ≤ p.toNat * 10_000 ∧ p.toNat * 10_000 ≤ t.toNat * 10_200 := by
  have hb : markBandU p t = true := by
    cases hb : markBandU p t
    · exact absurd h ((unverify_readable_band_iff p t).mpr hb)
    · rfl
  exact band_bounds _ _ ((markBandU_iff p t hp ht).mp hb)

/-- THEOREM 34 (`verified_now_not_strippable`): what BufferTranche admits (`verifiedNow` true) Op 9 cannot strip at the same reading: the
    consumer rule and the strip rule never disagree in the consumer's favour. -/
theorem verified_now_not_strippable (live : Bool) (k : UInt8) (p t : UInt64) (h : verifiedRuleU live k p t = true) :
    unverifyDecideU live k p t = UM_KEEP := by
  unfold verifiedRuleU at h; unfold unverifyDecideU
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hl, hk⟩, hb⟩ := h
  subst hl; subst hk; simp [hb, READ_OK, READ_UNREADABLE]

/-- THEOREM 34b: `verifiedNow` is false on a gap and on an unreadable price (fail closed at the canonical `maxAge`). -/
theorem verified_now_needs_readable (live : Bool) (k : UInt8) (p t : UInt64) (h : k ≠ READ_OK) : verifiedRuleU live k p t = false := by
  unfold verifiedRuleU; simp [h]

/-- THEOREM 35 (`print_class_spec`, r10): a print is `READ_UNREADABLE` exactly when it is past the grace, `READ_OK` exactly when it is
    inside the grace, fresh at `maxAge` and good, and `READ_GAP` otherwise (a gap, or a bad print inside the grace). -/
theorem print_class_spec (o f g : Bool) :
    (printClassU o f g = READ_UNREADABLE ↔ o = true) ∧
    (printClassU o f g = READ_OK ↔ o = false ∧ f = true ∧ g = true) ∧
    (printClassU o f g = READ_GAP ↔ o = false ∧ (f = false ∨ g = false)) := by
  cases o <;> cases f <;> cases g <;> decide

/-- THEOREM 36 (`past_grace_iff`, r10): `pastGraceU` is exactly "published at or before the clock and more than `g` seconds ago". -/
theorem past_grace_iff (c p g : UInt64) : pastGraceU c p g = true ↔ p.toNat ≤ c.toNat ∧ g.toNat < c.toNat - p.toNat := by
  unfold pastGraceU
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := UInt64.le_iff_toNat_le.mp h1
    have h2' := UInt64.lt_iff_toNat_lt.mp h2
    rw [UInt64.toNat_sub_of_le _ _ h1] at h2'
    exact ⟨h1', h2'⟩
  · rintro ⟨h1, h2⟩
    have h1' : p ≤ c := UInt64.le_iff_toNat_le.mpr h1
    refine ⟨h1', ?_⟩
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [UInt64.toNat_sub_of_le _ _ h1']
    exact h2

/-- The grace's exact edges at the canonical `graceAgeU 60` = 180 s (r11: `maxAge` + 120 s): 179 and 180 s keep, 181 s is past it; a
    publish time ahead of the clock never is. -/
theorem grace_edges : pastGraceU 1000 821 (graceAgeU 60) = false ∧ pastGraceU 1000 820 (graceAgeU 60) = false ∧
    pastGraceU 1000 819 (graceAgeU 60) = true ∧ pastGraceU 1000 1031 (graceAgeU 60) = false := by decide

/-- THEOREM 37 (`pyth_scale_range`, r10 #1): a print `pythScaleU` calls good has a price in `(0, MAX_PRICE]`. -/
theorem pyth_scale_range (a c : UInt64) (e : UInt32) (h : (pythScaleU a c e).1 = true) :
    0 < (pythScaleU a c e).2.1.toNat ∧ (pythScaleU a c e).2.1.toNat ≤ 1_000_000_000_000 := by
  have hM : MAX_PRICE.toNat = 1_000_000_000_000 := by decide
  unfold pythScaleU at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  exact ⟨UInt64.lt_iff_toNat_lt.mp h1, hM ▸ UInt64.le_iff_toNat_le.mp h2⟩

/-- THEOREM 38 (`unverify_strip_prod009`, owner decision PROD-009): with the Core state rule holding, Op 9 strips a print exactly when it
    is past the grace (no print of any kind, so no readable in-band price, for longer than the grace) or it is fresh, good and the mark is
    outside the band. A bad print inside the grace, or a plain gap, never strips. -/
theorem unverify_strip_prod009 (o f g : Bool) (p t : UInt64) :
    unverifyDecideU true (printClassU o f g) p t ≠ UM_KEEP ↔ (o = true ∨ (f = true ∧ g = true ∧ markBandU p t = false)) := by
  cases o <;> cases f <;> cases g <;> cases h : markBandU p t <;>
    simp [unverifyDecideU, printClassU, h, READ_OK, READ_GAP, READ_UNREADABLE, UM_KEEP, UM_STRIP_BAND, UM_STRIP_UNREADABLE]

/-- THEOREM 38b: the worse class of two legs is unreadable exactly when one leg is (the ratio of two legs strips only when a leg is past the
    grace; an out-of-range ratio of two readable legs is a gap, `adapterRead`). -/
theorem worst_unreadable_iff (a b : UInt8) (ha : a ≤ READ_UNREADABLE) (hb : b ≤ READ_UNREADABLE) :
    worstU a b = READ_UNREADABLE ↔ (a = READ_UNREADABLE ∨ b = READ_UNREADABLE) := by
  unfold worstU
  have ha' := UInt8.le_iff_toNat_le.mp ha; have hb' := UInt8.le_iff_toNat_le.mp hb
  split <;> rename_i h
  · have h' := UInt8.le_iff_toNat_le.mp h
    constructor
    · intro e; exact Or.inl e
    · rintro (e | e)
      · exact e
      · subst e; exact UInt8.toNat_inj.mp (by simp [READ_UNREADABLE] at ha' h' ⊢; omega)
  · have h' : ¬ b.toNat ≤ a.toNat := fun x => h (UInt8.le_iff_toNat_le.mpr x)
    constructor
    · intro e; exact Or.inr e
    · rintro (e | e)
      · subst e; exact absurd (by simp [READ_UNREADABLE] at hb' ⊢; omega) h'
      · exact e

/-- Lemma (r10): `markLiveU` is monotone in its age limit. -/
theorem markLiveU_mono (st : UInt8) (p mv age lim lim' : UInt64) (hl : lim ≤ lim') (h : markLiveU st p mv age lim = true) :
    markLiveU st p mv age lim' = true := by
  unfold markLiveU at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, UInt64.le_trans h4 hl⟩, h5⟩

/-- Lemma (r10, r11): Op 9's age limit is never below `Activate` / `verifiedNow`'s (`markAgeLimitU`), for every class and `ms`. -/
theorem op9_age_limit_ge (cls : UInt8) (ms : UInt64) : markAgeLimitU cls ms ≤ unverifyAgeLimitU cls ms := by
  have hmax : ∀ m g : UInt64, m ≤ (if m ≤ g then g else m) := fun m g => by
    split
    · assumption
    · exact UInt64.le_refl _
  unfold unverifyAgeLimitU
  exact hmax _ _

/-- r11: the adapter class's Op 9 limit is `CANON_GRACE_SLOTS` = 316 (no hold), whatever `ms`. -/
theorem op9_age_canonical (ms : UInt64) : unverifyAgeLimitU 0 ms = 316 := by
  unfold unverifyAgeLimitU holdHorizonU markAgeLimitU; rfl

/-- r11: the relay class's Op 9 limit at canonical `maxStaleness` values: `holdDt + 316` (579 at ms 300, 841 at ms 600, 1629 at ms 1500),
    above `markAgeLimitU` (282 / 563 / 1407) and above Core's wind-down horizon `ms` (see `unverifyAgeLimitU`). -/
theorem op9_relay_limits : unverifyAgeLimitU 1 300 = 579 ∧ unverifyAgeLimitU 1 600 = 841 ∧ unverifyAgeLimitU 1 1500 = 1629 ∧
    FeedRelay.holdDtOf 300 = 263 ∧ FeedRelay.holdDtOf 600 = 525 ∧ FeedRelay.holdDtOf 1500 = 1313 ∧
    markAgeLimitU 1 300 = 282 ∧ markAgeLimitU 1 600 = 563 ∧ markAgeLimitU 1 1500 = 1407 := by decide

/-- Lemma (r11): FeedRelay's hold horizon at a canonical `maxStaleness` is `ms - ms/8` (`FeedRelay.holdDtNat`'s value there). -/
theorem holdDtOf_toNat (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (FeedRelay.holdDtOf ms).toNat = ms.toNat - ms.toNat / 8 := by
  have hs : (ms >>> 3).toNat = ms.toNat / 8 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hw : ¬ (ms >>> 3 < 1) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; simp at this; omega
  have hgt : ms >>> 3 < ms := UInt64.lt_iff_toNat_lt.mpr (by rw [hs]; omega)
  unfold FeedRelay.holdDtOf
  simp only [hw, ite_false, gt_iff_lt, hgt, ite_true]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hgt), hs]

/-- Lemma (r11): the same value as FeedRelay's `Nat` model `holdDtNat` (the one its gate theorems G1 / G2 use). -/
theorem holdDtOf_eq_nat (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (FeedRelay.holdDtOf ms).toNat = FeedRelay.holdDtNat ms.toNat := by
  rw [holdDtOf_toNat ms h1 h2]; unfold FeedRelay.holdDtNat; rw [Nat.max_eq_right (by omega)]

/-- THEOREM 39d (`relay_hold_horizon_open`, r11): the relay half of THEOREM 39b's honest-keeper premise is FeedRelay's own gate: at a
    canonical `maxStaleness` with `Activate`'s relay term `2 · minFundDt ≤ ms`, a crank at `dt ≥ holdHorizonU 1 ms` is never held
    (`gateRefuses` false, FeedRelay G1 `gate_open_after_hold`; `dt > 0`, so not the same-slot hold either), whatever the price and the
    funding. What stays ASSUMED is that a keeper sends it, and that the source is readable to the relay and Core accepts the update (r12,
    council r12 #5: the relay refuses a retired root source, FeedRelay.lean:2545, and Core refuses an update past its OI notional cap,
    SimpleOps.lean:232-234; both make Op 9 strip early, the safe direction). Horizon (r12, council r12 #3): `holdHorizonU` is `holdDtOf`,
    the hold bound of FeedRelay before fix9 (1269e52b); the fix9 relay at the head pin 9411878f holds for less (`holdHznOf ≤ holdDtOf`, G16) and still never
    holds at `dt ≥ holdDtOf`, so this theorem and Op 9's limit stay sound for it (the limit is then conservative). -/
theorem relay_hold_horizon_open (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) (minFundDt dt : Nat)
    (hf : 2 * minFundDt ≤ ms.toNat) (hdt : (holdHorizonU 1 ms).toNat ≤ dt) (pu ha tl ft ow owW : Bool) (pc rb nd ch fe : Nat) :
    0 < dt ∧ FeedRelay.gateRefuses dt minFundDt (FeedRelay.holdDtNat ms.toNat) pu ha tl ft ow owW pc rb nd ch fe = false := by
  have hh : (holdHorizonU 1 ms).toNat = FeedRelay.holdDtNat ms.toNat := by
    unfold holdHorizonU; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]; exact holdDtOf_eq_nat ms h1 h2
  rw [hh] at hdt
  have hv : FeedRelay.holdDtNat ms.toNat = ms.toNat - ms.toNat / 8 := by
    unfold FeedRelay.holdDtNat; rw [Nat.max_eq_right (by omega)]
  refine ⟨by omega, FeedRelay.gate_open_after_hold dt minFundDt _ pu ha tl ft ow owW pc rb nd ch fe (by omega) hdt⟩

/-- Lemma (r11): the relay class's `markAgeLimitU` is `ms - ms/16`. -/
theorem markAgeLimitU_relay_toNat (ms : UInt64) : (markAgeLimitU 1 ms).toNat = ms.toNat - ms.toNat / 16 := by
  have hs : (ms >>> 4).toNat = ms.toNat / 16 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hle : ms >>> 4 ≤ ms := UInt64.le_iff_toNat_le.mpr (by rw [hs]; omega)
  unfold markAgeLimitU; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]
  rw [UInt64.toNat_sub_of_le _ _ hle, hs]

/-- Lemma (r11): the hold horizon by class at a canonical `maxStaleness`. -/
theorem holdHorizon_toNat (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (holdHorizonU cls ms).toNat = if cls = 1 then ms.toNat - ms.toNat / 8 else 0 := by
  unfold holdHorizonU
  by_cases hc : cls = 1
  · subst hc; simp only [show ((1 : UInt8) == 1) = true from rfl, ite_true]; exact holdDtOf_toNat ms h1 h2
  · simp [hc]

/-- r11: for every canonical `maxStaleness` (`[CANON_MIN_STALENESS, CANON_MAX_STALENESS]`) and both classes, Op 9's limit is EXACTLY the
    hold horizon plus the grace (no saturation, and `markAgeLimitU` never binds). -/
theorem op9_limit_canonical (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    (unverifyAgeLimitU cls ms).toNat = (holdHorizonU cls ms).toNat + 316 := by
  have hh := holdHorizon_toNat cls ms h1 h2
  have hhb : (holdHorizonU cls ms).toNat ≤ 1500 := by rw [hh]; split <;> omega
  have hG : CANON_GRACE_SLOTS.toNat = 316 := by decide
  have hnov : holdHorizonU cls ms ≤ 0xFFFFFFFFFFFFFFFF - CANON_GRACE_SLOTS :=
    UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_sub_of_le _ _ (by decide)]; rw [hG]; simp; omega)
  have hadd : (holdHorizonU cls ms + CANON_GRACE_SLOTS).toNat = (holdHorizonU cls ms).toNat + 316 := by
    rw [UInt64.toNat_add, hG]; exact Nat.mod_eq_of_lt (by omega)
  have hm : markAgeLimitU cls ms ≤ holdHorizonU cls ms + CANON_GRACE_SLOTS := by
    apply UInt64.le_iff_toNat_le.mpr; rw [hadd]
    by_cases hc : cls = 1
    · subst hc; rw [markAgeLimitU_relay_toNat, hh]; simp; omega
    · have : markAgeLimitU cls ms = CANON_MAX_MARK_AGE := by unfold markAgeLimitU; simp [hc]
      rw [this]; have : CANON_MAX_MARK_AGE.toNat = 150 := by decide
      omega
  unfold unverifyAgeLimitU
  simp only [hnov, ite_true, hm]
  exact hadd

/-- THEOREM 34c (r10): what `verifiedNow` admits (state rule at `markAgeLimitU`), Op 9 cannot strip at the same reading (state rule at
    `unverifyAgeLimitU`). -/
theorem verified_now_not_strippable_ages (st : UInt8) (p mv age : UInt64) (cls : UInt8) (ms : UInt64) (k : UInt8) (t : UInt64)
    (h : verifiedRuleU (markLiveU st p mv age (markAgeLimitU cls ms)) k p t = true) :
    unverifyDecideU (markLiveU st p mv age (unverifyAgeLimitU cls ms)) k p t = UM_KEEP := by
  have hl : markLiveU st p mv age (markAgeLimitU cls ms) = true := by
    unfold verifiedRuleU at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  have hl' := markLiveU_mono st p mv age _ _ (op9_age_limit_ge cls ms) hl
  rw [hl']; rw [hl] at h; exact verified_now_not_strippable true k p t h

theorem grace_canonical : graceAgeU CANON_MAX_AGE_SECS = 180 ∧ CANON_GRACE_SECS = 120 ∧ CANON_GRACE_SLOTS = 316 := by decide

/-! ### v10 r11 (owner decisions PROD-009 / PROD-011; council lean-launcher-r11 #1, #2, #3, #7): what the 120 s grace means, both paths
    THEOREM 38 is the decision table. THEOREM 39 states the property PROD-009 asks for, "no readable in-band price for more than 120 s",
    for each strip path in a model, with its premises named: path A rests on the Pyth push oracle writing only newer prints (39a), path B on
    an honest keeper (39b) and on slots of at least 380 ms (39c). Both paths count from ONE origin: the last moment a readable price existed. -/

/-- THEOREM 39a (`account_grace_no_readable`, path A). Model of one pinned Pyth push account: `posted` are the publish times of every
    print the account has held, `cur` the one it holds now. Premise (council r11 #2): the Pyth PUSH ORACLE (`update_price_feed`) writes an
    account only with a strictly newer print, and only push-oracle PDAs can be pinned (`verifyPushPda`; the Pyth receiver alone can post
    an older print to an account its writer owns), so every print it held is at most `cur`. A print is readable at time `t` only if
    `t ≤ pub + m` (`tolyFreshU` at `maxAge = m`). If the current print is more than `m + G` seconds old (`pastGraceU` at `graceAgeU m`, `G`
    = 120 s), then at no time in the last `G` seconds was any print the account held readable. -/
theorem account_grace_no_readable (posted : List Nat) (cur now m G : Nat) (hnew : ∀ p ∈ posted, p ≤ cur)
    (hgrace : m + G < now - cur) : ∀ p ∈ posted, ∀ t, now - G ≤ t → ¬ t ≤ p + m := by
  intro p hp t ht h
  have := hnew p hp
  omega

/-- THEOREM 39b (`state_grace_no_readable`, path B). Model of the Core mark: `readable s` = a readable in-band price exists at slot `s`;
    `last` = Core's `lastOracleSlot`. Premise (ASSUMED, honest keeper): a crank is sent every slot, and it lands whenever a readable price
    exists and the class does not legitimately hold (`last + hold ≤ s`, `hold = holdHorizonU`), so `last` is at least every such slot.
    r12 (council r12 #5): the premise also fails, in the SAFE direction only (Op 9 strips EARLY, never late), when a crank is refused although
    the price is readable to Op 9: FeedRelay refuses a crank on a source its root has RETIRED (`checkSourceIdentity`, FeedRelay.lean:2545;
    Op 9's `legRead` reads the bytes, not the root), and Core refuses an `UpdateOracle` whose open-interest notional at the new price exceeds
    `MAX_MKT_NOTIONAL` (`oiLimitExceeded`, Core SimpleOps.lean:232-234). The mark then ages while a readable price exists, so the state rule
    can strip sooner than 120 s after the last readable price; a keeper that cranks less than every slot does the same.
    If the mark age exceeds `hold + G` (`unverifyAgeLimitU`, `op9_limit_canonical`), no slot of the last `G` had a readable price. -/
theorem state_grace_no_readable (readable : Nat → Prop) (last now hold G : Nat)
    (honest : ∀ s, last + hold ≤ s → s ≤ now → readable s → s ≤ last) (hage : hold + G < now - last) :
    ∀ s, now - G ≤ s → s ≤ now → ¬ readable s := by
  intro s h1 h2 hr
  have := honest s (by omega) h2 hr
  omega

/-- THEOREM 39c (`grace_slots_secs`). Premise (ASSUMED slot time): `tsMs` gives each slot's cluster time in ms, and a slot lasts at least
    380 ms. Then a slot at most 120 s before `now` is one of the last `CANON_GRACE_SLOTS` = 316 slots. -/
theorem grace_slots_secs (tsMs : Nat → Nat) (hslot : ∀ a b, a ≤ b → tsMs a + 380 * (b - a) ≤ tsMs b) (now s : Nat) (hs : s ≤ now)
    (hw : tsMs now ≤ tsMs s + 120_000) : now - CANON_GRACE_SLOTS.toNat ≤ s := by
  have h := hslot s now hs
  have hg : CANON_GRACE_SLOTS.toNat = 316 := by decide
  rw [hg]; omega

/-- THEOREM 39 (`op9_state_strip_120s`): Op 9's state rule at a canonical `maxStaleness`, either class: when it strips on the mark's age
    (`age > unverifyAgeLimitU cls ms`), then under the honest keeper (39b) and slots of at least 380 ms (39c) no readable in-band price
    existed at any slot of the last 120 s. Path A's counterpart is 39a (no premise beyond the push oracle). -/
theorem op9_state_strip_120s (cls : UInt8) (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) (readable : Nat → Prop)
    (tsMs : Nat → Nat) (last now : Nat) (hslot : ∀ a b, a ≤ b → tsMs a + 380 * (b - a) ≤ tsMs b)
    (honest : ∀ s, last + (holdHorizonU cls ms).toNat ≤ s → s ≤ now → readable s → s ≤ last)
    (hage : (unverifyAgeLimitU cls ms).toNat < now - last) :
    ∀ s, s ≤ now → tsMs now ≤ tsMs s + 120_000 → ¬ readable s := by
  rw [op9_limit_canonical cls ms h1 h2] at hage
  intro s hs hw
  have hg := grace_slots_secs tsMs hslot now s hs hw
  have hgs : CANON_GRACE_SLOTS.toNat = 316 := by decide
  rw [hgs] at hg
  exact state_grace_no_readable readable last now (holdHorizonU cls ms).toNat 316 honest hage s hg hs

/-! ### v10 r12 (council lean-launcher-r12 #1 veto, #2, #4): the label is bound to the market's identity -/

/-- THEOREM 40 (`identity_iff`): the identity holds exactly when every conjunct holds (exists as a Core market, the launcher's dex, the
    recorded marketId, the recorded oracle authority). -/
theorem identity_iff (ex dx mi oa : Bool) : identityU ex dx mi oa = true ↔ ex = true ∧ dx = true ∧ mi = true ∧ oa = true := by
  unfold identityU; cases ex <;> cases dx <;> cases mi <;> cases oa <;> decide

/-- THEOREM 40a (`op9_identity_strips`, MODEL-LEVEL: `op9DecideU` / `op9ShortDecideU`, which `handleUnverifyMark` inlines rather than
    calls): whatever the Core state, the oracle's reading and the mark, the model's decision for a failed identity is the identity strip
    (extended and short form). The handler is tied to it by e2e findings12 I1-I5 / X5 and their mutants, not by this proof. -/
theorem op9_identity_strips (live : Bool) (k : UInt8) (p t : UInt64) :
    op9DecideU false live k p t = UM_STRIP_IDENTITY ∧ op9ShortDecideU false live = UM_STRIP_IDENTITY ∧ UM_STRIP_IDENTITY ≠ UM_KEEP := by
  refine ⟨rfl, rfl, by decide⟩

/-- THEOREM 40b (`op9_identity_conservative`, MODEL-LEVEL like 40a): with the identity intact Op 9 decides exactly as r11 (`unverifyDecideU`; THEOREMS 31-39 are
    unchanged), and its short form strips exactly on a failed state rule. -/
theorem op9_identity_conservative (live : Bool) (k : UInt8) (p t : UInt64) :
    op9DecideU true live k p t = unverifyDecideU live k p t ∧ (op9ShortDecideU true live = UM_KEEP ↔ live = true) := by
  refine ⟨rfl, ?_⟩; cases live <;> decide

/-- THEOREM 40c (`verified_now_identity`, MODEL-LEVEL: `verifiedNowRuleU`, which `verifiedNow` inlines rather than calls): the model is
    false whenever the identity fails, and with it intact it is the r10 rule. The runtime link is findings8 BT17 / BT18b / BT18c and the
    Bt12VnId* mutants. -/
theorem verified_now_identity (live : Bool) (k : UInt8) (p t : UInt64) :
    verifiedNowRuleU false live k p t = false ∧ verifiedNowRuleU true live k p t = verifiedRuleU live k p t := by
  constructor <;> rfl

/-- THEOREM 40d (`verified_now_identity_not_strippable`, MODEL-LEVEL like 40a / 40c): THEOREM 34c with identity: what the
    `verifiedNowRuleU` model admits, the `op9DecideU` model keeps. -/
theorem verified_now_identity_not_strippable (ident : Bool) (st : UInt8) (p mv age : UInt64) (cls : UInt8) (ms : UInt64) (k : UInt8)
    (t : UInt64) (h : verifiedNowRuleU ident (markLiveU st p mv age (markAgeLimitU cls ms)) k p t = true) :
    op9DecideU ident (markLiveU st p mv age (unverifyAgeLimitU cls ms)) k p t = UM_KEEP := by
  cases ident
  · simp [verifiedNowRuleU] at h
  · exact verified_now_not_strippable_ages st p mv age cls ms k t h

/-- THEOREM 40e (`dex_ids_distinct`, model of Core's numbering inside ONE dex; premise ASSUMED from Core d8dee78; r13: it says nothing
    about a second dex, which restarts at 1: that case is why the dex is bound, rows I3 / A0 / BT18c): a dex hands out `marketId`s from a
    counter that only increases (`InitDex` sets 1, `CreateMarket` takes it and adds 1, SimpleOps.lean:64, :111-112; a dex account is never
    closed, `CloseAccount` takes portfolios and markets only, :314-344). The `i`-th and `j`-th markets of one dex have different ids, so
    a re-created account at the same address on the SAME dex (another `CreateMarket` there) gets another id (as the model states it). -/
theorem dex_ids_distinct (start i j : Nat) (h : i ≠ j) : start + i ≠ start + j := by omega

/-- THEOREM 41 (`adapter_grace_in_winddown`, council r12 #4): an adapter-class market `LaunchMarket` admits (`launchStaleOkU`) has Op 9's
    state-rule limit (316) at most Core's wind-down horizon `ms` (Op 14 needs `age > ms`): Op 9 can strip at every age Op 14 can wind the
    market down. The relay class is the opposite (`relay_limit_above_ms`). -/
theorem adapter_grace_in_winddown (ms : UInt64) (h : launchStaleOkU 0 ms = true) :
    (unverifyAgeLimitU 0 ms).toNat ≤ ms.toNat := by
  have hl : (316 : UInt64) ≤ ms := by
    unfold launchStaleOkU at h; simp at h; exact h
  rw [op9_age_canonical]; exact UInt64.le_iff_toNat_le.mp hl

/-- THEOREM 41a (`launch_stale_edges`): the Launch rule at its edges: adapter 315 refused, 316 admitted; the relay class unaffected. -/
theorem launch_stale_edges : launchStaleOkU 0 315 = false ∧ launchStaleOkU 0 316 = true ∧ launchStaleOkU 1 300 = true := by decide

/-- THEOREM 41b (`relay_limit_above_ms`, council r12 #2 wording): for every canonical `maxStaleness` the relay class's Op 9 limit is above
    `ms`: Core's Op 14 can wind a relay market down (`age > ms`) while Op 9's state rule still keeps the label; after Op 14 the market is not
    ACTIVE and Op 9 strips at once (`markLiveU` status). -/
theorem relay_limit_above_ms (ms : UInt64) (h1 : 300 ≤ ms.toNat) (h2 : ms.toNat ≤ 1500) :
    ms.toNat < (unverifyAgeLimitU 1 ms).toNat := by
  rw [op9_limit_canonical 1 ms h1 h2, holdHorizon_toNat 1 ms h1 h2]; simp; omega

/-- v10 r12 (self-attack SA-1 / A5): `Activate`'s grant decision beyond the r5-r11 checks: the instance identity (`instanceBound`, the
    same `identityU` Op 9 and `verifiedNow` read) and the launch staleness floor (`launchStaleOkU`). This is a MODEL: `handleActivate`
    does not call it; it requires the same two conjuncts as two separate `SolanaM.require` lines before it writes `verified`. The link
    to the runtime is by code reading plus e2e findings12 A0 / A1 and the mutants ActNoIdentity / ActNoStale / ActStale315. -/
def activateOkU (ident : Bool) (cls : UInt8) (ms : UInt64) : Bool := ident && launchStaleOkU cls ms

/-- THEOREM 40f (`activate_grant_identity`, self-attack SA-1): a grant implies the identity and, for the adapter class, `ms >= 316`.
    It restates the model's hypothesis (`activateOkU` is the conjunction); it proves nothing about the handler beyond the model above. -/
theorem activate_grant_identity (ident : Bool) (cls : UInt8) (ms : UInt64) (h : activateOkU ident cls ms = true) :
    ident = true ∧ (cls = 0 → CANON_GRACE_SLOTS ≤ ms) := by
  unfold activateOkU launchStaleOkU at h
  simp at h
  refine ⟨h.1, fun hc => ?_⟩
  rcases h.2 with h2 | h2
  · exact absurd hc h2
  · exact h2

/-- THEOREM 40g (`activate_then_op9_no_identity_strip`): what `Activate` grants, Op 9 never strips for identity while the instance is
    unchanged (both forms); with THEOREM 40b, Op 9 then decides exactly as the r11 age/state rule. Model-level, like 40f. -/
theorem activate_then_op9_no_identity_strip (ident : Bool) (cls : UInt8) (ms : UInt64) (live : Bool) (k : UInt8) (p t : UInt64)
    (h : activateOkU ident cls ms = true) :
    op9DecideU ident live k p t = unverifyDecideU live k p t ∧ op9ShortDecideU ident live ≠ UM_STRIP_IDENTITY := by
  have hi := (activate_grant_identity ident cls ms h).1
  subst hi
  refine ⟨rfl, ?_⟩
  unfold op9ShortDecideU UM_STRIP_IDENTITY UM_STRIP_STATE UM_KEEP
  cases live <;> decide


/-- THEOREM 28 (`ewma_synced_fixed`, council r7 #1): when the adapter's EWMA equals the raw base (what `Activate` now requires of a
    smoothing oracle: the EWMA is derived from the registered feed, not a creator's seed), the crank's outlier clamp and blend both
    leave it there: the crank targets exactly the feed (pass-through). -/
theorem ewma_synced_fixed (p a d : Nat) : ewmaClampNat p p d = p ∧ ewmaCeilNat p p a = p := by
  constructor
  · unfold ewmaClampNat
    split
    · split <;> split <;> omega
    · rfl
  · unfold ewmaCeilNat
    split
    · rfl
    · split <;> omega

/-- Lemma: with `alpha >= 5000` the ceiling step is at least half the gap. -/
theorem ceil_half (x a : Nat) (ha : 5_000 ≤ a) : x ≤ 2 * ((x * a + 9_999) / 10_000) := by
  have h1 : x * 5_000 ≤ x * a := Nat.mul_le_mul_left _ ha
  have h2 := Nat.lt_div_mul_add (a := x * a + 9_999) (b := 10_000) (by decide)
  have h3 : (x * a + 9_999) / 10_000 * 10_000 + 10_000 > x * a + 9_999 := by
    have := Nat.div_add_mod (x * a + 9_999) 10_000; have := Nat.mod_lt (x * a + 9_999) (show 10_000 > 0 by decide); omega
  omega

/-- the blend toward a target `c`: distance to `c` shrinks to at most half (alpha >= 5000), or to 0 (alpha >= 10⁴). -/
theorem blend_half (prev c a : Nat) (hp : 1 ≤ prev) (ha : 5_000 ≤ a) :
    2 * distN (ewmaCeilNat prev c a) c ≤ distN prev c ∧
    distN (ewmaCeilNat prev c a) c + distN prev (ewmaCeilNat prev c a) = distN prev c := by
  unfold ewmaCeilNat distN
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ 10_000
  · simp only [h0, ite_true]; split <;> omega
  · simp only [h0, ite_false]
    by_cases h1 : c > prev
    · simp only [h1, ite_true]
      have := ceil_half (c - prev) a ha
      generalize ((c - prev) * a + 9_999) / 10_000 = q at this ⊢
      split <;> split <;> split <;> omega
    · simp only [h1, ite_false]
      have := ceil_half (prev - c) a ha
      generalize ((prev - c) * a + 9_999) / 10_000 = q at this ⊢
      split <;> split <;> split <;> omega

/-- one blend step toward `c` at distance `C` moves at least `⌊prev · mv / 10⁴⌋` (when `prev · mv <= C · a`, `C · a <= C · 10⁴`). -/
theorem blend_reach (prev c a k C : Nat) (ha2 : a ≤ 10_000)
    (hC : distN prev c = C) (hk : k ≤ C * a) :
    k / 10_000 ≤ distN prev (ewmaCeilNat prev c a) := by
  have hq : k / 10_000 ≤ (C * a + 9_999) / 10_000 := Nat.div_le_div_right (by omega)
  have hca : C * a ≤ C * 10_000 := Nat.mul_le_mul_left _ ha2
  have hkC : k / 10_000 ≤ C := by
    have : k / 10_000 ≤ (C * 10_000) / 10_000 := Nat.div_le_div_right (by omega)
    rwa [Nat.mul_div_cancel _ (by decide)] at this
  unfold ewmaCeilNat; unfold distN at hC ⊢
  by_cases h0 : prev = 0 ∨ a = 0 ∨ a ≥ 10_000
  · simp only [h0, ite_true]; split at hC <;> split <;> omega
  · simp only [h0, ite_false]
    by_cases h1 : c > prev
    · simp only [h1, ite_true]
      have e : c - prev = C := by split at hC <;> omega
      rw [e]; generalize (C * a + 9_999) / 10_000 = q at hq ⊢
      split <;> omega
    · simp only [h1, ite_false]
      have e : prev - c = C := by split at hC <;> omega
      rw [e]; generalize (C * a + 9_999) / 10_000 = q at hq ⊢
      split <;> omega

/-- Lemma: an upward clamped crank closes the distance it moved. -/
theorem clamp_up_step (prev raw C n f : Nat) (hup : raw > prev) (hcl : raw - prev > C)
    (hb : distN n (prev + C) + distN prev n = distN prev (prev + C)) (hr : f ≤ distN prev n) :
    distN n raw + f ≤ distN prev raw := by
  unfold distN at hb hr ⊢
  by_cases h1 : n ≥ prev + C <;> by_cases h2 : prev ≥ n <;> by_cases h3 : prev ≥ prev + C <;> by_cases h4 : n ≥ raw <;>
    by_cases h5 : prev ≥ raw <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at hb hr ⊢ <;> omega

/-- Lemma: a downward clamped crank closes the distance it moved. -/
theorem clamp_down_step (prev raw C n f : Nat) (hdn : ¬ raw > prev) (hcl : prev - raw > C) (hpc : prev > C)
    (hb : distN n (prev - C) + distN prev n = distN prev (prev - C)) (hr : f ≤ distN prev n) :
    distN n raw + f ≤ distN prev raw := by
  unfold distN at hb hr ⊢
  by_cases h1 : n ≥ prev - C <;> by_cases h2 : prev ≥ n <;> by_cases h3 : prev ≥ prev - C <;> by_cases h4 : n ≥ raw <;>
    by_cases h5 : prev ≥ raw <;> simp only [h1, h2, h3, h4, h5, ite_true, ite_false] at hb hr ⊢ <;> omega

/-- THEOREM 21 (`ewma_canon_tracks`, r5 #3): under the v9 canonical EWMA terms (`ewmaTermsU_spec`), one crank of the
    adapter's EWMA (outlier clamp then Toly's blend) either halves its distance to the raw feed or closes at least one Core clamp step
    `⌊prev · mv / 10⁴⌋` of it: the EWMA is never slower than Core's own clamp (v8's alpha 100 / maxDev 10 moved 10 ppm per crank). -/
theorem ewma_canon_tracks (prev raw a d mv : Nat) (hp : 1 ≤ prev) (ha : 5_000 ≤ a) (ha2 : a ≤ 10_000)
    (hd : d = 0 ∨ mv * 10_000 ≤ a * d) :
    2 * distN (ewmaCeilNat prev (ewmaClampNat prev raw d) a) raw ≤ distN prev raw ∨
    distN (ewmaCeilNat prev (ewmaClampNat prev raw d) a) raw + prev * mv / 10_000 ≤ distN prev raw := by
  -- not clamped: the target is the raw base itself
  have plain : ewmaClampNat prev raw d = raw → 2 * distN (ewmaCeilNat prev raw a) raw ≤ distN prev raw := fun _ =>
    (blend_half prev raw a hp ha).1
  by_cases hdz : d > 0
  · have hd' : mv * 10_000 ≤ a * d := by omega
    have hCd : prev * d ≤ (prev * d + 9_999) / 10_000 * 10_000 := by
      have := Nat.div_add_mod (prev * d + 9_999) 10_000; have := Nat.mod_lt (prev * d + 9_999) (show 10_000 > 0 by decide); omega
    generalize hCdef : (prev * d + 9_999) / 10_000 = C at hCd
    -- prev * mv <= C * a
    have hk : prev * mv ≤ C * a := by
      have h1 : prev * mv * 10_000 ≤ prev * (a * d) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hd'
      have h2 : prev * (a * d) = a * (prev * d) := by rw [← Nat.mul_assoc, Nat.mul_comm prev a, Nat.mul_assoc]
      have h3 : a * (prev * d) ≤ a * (C * 10_000) := Nat.mul_le_mul_left _ hCd
      have h4 : a * (C * 10_000) = C * a * 10_000 := by ac_rfl
      have h5 : prev * mv * 10_000 ≤ C * a * 10_000 := by rw [← h4]; exact Nat.le_trans h1 (h2 ▸ h3)
      exact Nat.le_of_mul_le_mul_right h5 (by decide)
    have hC1 : 1 ≤ C := by
      have : 1 ≤ prev * d := Nat.mul_pos hp hdz
      omega
    unfold ewmaClampNat
    simp only [hdz, show prev > 0 by omega, and_self, ite_true]
    rw [hCdef]
    by_cases hup : raw > prev
    · simp only [hup, ite_true]
      by_cases hcl : raw - prev > C
      · simp only [hcl, ite_true]; right
        have hr := blend_reach prev (prev + C) a (prev * mv) C ha2 (by unfold distN; split <;> omega) hk
        have hb := (blend_half prev (prev + C) a hp ha).2
        exact clamp_up_step prev raw C _ _ hup hcl hb hr
      · simp only [hcl, ite_false]; left; exact (blend_half prev raw a hp ha).1
    · simp only [hup, ite_false]
      by_cases hcl : prev - raw > C
      · simp only [hcl, ite_true]
        have hpc : prev > C := by omega
        simp only [hpc, ite_true]; right
        have hr := blend_reach prev (prev - C) a (prev * mv) C ha2 (by unfold distN; split <;> omega) hk
        have hb := (blend_half prev (prev - C) a hp ha).2
        exact clamp_down_step prev raw C _ _ hup hcl hpc hb hr
      · simp only [hcl, ite_false]; left; exact (blend_half prev raw a hp ha).1
  · have : ewmaClampNat prev raw d = raw := by unfold ewmaClampNat; simp [show ¬ d > 0 from hdz]
    left; rw [this]; exact (blend_half prev raw a hp ha).1

def requireNonDup (acc : AccountView) : SolanaM Unit :=
  AccountView.requireNonDup acc PErr.aliasedAccounts

def getSlot : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidAccountData
  loadU64 buf 0

/-- Seeds `["lspl", recKey, bump]` in `sbuf` (72 B): returns the 1-entry signer array. -/
def writeSplitSeeds (sbuf : Ptr) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Ptr := do
  let seedsArr   := sbuf + 8
  let signersArr := sbuf + 56
  storeU32 sbuf 0 TAG_SPLIT
  storeU8  sbuf 4 bump
  storeU64 seedsArr 0  sbuf;       storeU64 seedsArr 8  4
  storeU64 seedsArr 16 recKeyPtr;  storeU64 seedsArr 24 32
  storeU64 seedsArr 32 (sbuf + 4); storeU64 seedsArr 40 1
  storeU64 signersArr 0 seedsArr
  storeU64 signersArr 8 3
  return signersArr

/-- `SHA-256(tag4 ‖ key ‖ bump ‖ prog ‖ "ProgramDerivedAddress") == *expectPtr`: the 3-seed
    `[tag, key, bump]` PDA check of Toly's `RewardModule.verifyRewAuthPda` / `EwmaOracle.verifyEwoPda`.
    Like those, this does not prove the digest is off-curve (see `verifySplitPda`). -/
@[noinline] def verifyPda3 (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr)
    (err : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) err

/-- v10 r12: the Bool form of `verifyPda3` (same digest): `PDA[tag, key, bump]` under `prog` equals `*expectPtr`; a failed hash is false. -/
@[noinline] def pda3Eq (tag : UInt32) (keyPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Bool := do
  let buf ← stackAlloc 144
  storeU32 buf 0  tag
  storeU8  buf 4  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  4
  storeU64 vec 16 keyPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 4); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  if rc != 0 then return false
  pubkeyEq outPtr expectPtr

/-- `splitPda` must be the exact PDA `SHA-256("lspl" ‖ rec.key ‖ bump ‖ progId ‖ "ProgramDerivedAddress")`
    and must not sign. A client that passes a non-canonical bump whose digest is on-curve creates a
    market whose fees can never be claimed (the SDK derives the canonical bump with
    `findProgramAddressSync`; the e2e checks a real claim). -/
def verifySplitPda (mrec splitPda : AccountView) (bump : UInt8) (progId : Ptr) :
    SolanaM Unit := do
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  verifyPda3 TAG_SPLIT (AccountView.keyPtr mrec) bump progId (AccountView.keyPtr splitPda) LErr.badSplitPda

/-- `*expectPtr` must be Toly's InsuranceModule buffer pool PDA for `mkt`:
    `["buf_pool", mkt, cooldown_le8, (delay_le8 iff delay > 0), bump]` under `imProg`
    (`InsuranceModule.writeInsPoolPdaSeedsD`, IM:276-289; CLI `deriveInsPool`). IM's `InitPool`
    creates the pool at exactly this address with a runtime-checked PDA signature (IM:452-462). -/
@[noinline] def verifyBufPoolPda (mktKeyPtr : Ptr) (cooldown delay : UInt64) (bump : UInt8)
    (imProgPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 208
  storeU64 buf 0  InsuranceModule.TAG_BUF_POOL
  storeU64 buf 8  cooldown
  storeU64 buf 16 delay
  storeU8  buf 24 bump
  storeU64 buf 32 0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 40 0x6441646576697265 -- "erivedAd"
  storeU32 buf 48 0x73657264         -- "dres"
  storeU8  buf 52 0x73               -- "s"
  let vec := buf + 56
  storeU64 vec 0  buf;        storeU64 vec 8  8
  storeU64 vec 16 mktKeyPtr;  storeU64 vec 24 32
  storeU64 vec 32 (buf + 8);  storeU64 vec 40 8
  let outPtr := buf + 168
  let rc ← if delay > 0 then do
      storeU64 vec 48 (buf + 16); storeU64 vec 56 8
      storeU64 vec 64 (buf + 24); storeU64 vec 72 1
      storeU64 vec 80 imProgPtr;  storeU64 vec 88 32
      storeU64 vec 96 (buf + 32); storeU64 vec 104 21
      sysSha256 vec 7 outPtr
    else do
      storeU64 vec 48 (buf + 24); storeU64 vec 56 1
      storeU64 vec 64 imProgPtr;  storeU64 vec 72 32
      storeU64 vec 80 (buf + 32); storeU64 vec 88 21
      sysSha256 vec 6 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) LErr.badBufferAuth

/-- v7 (council r3 #2): `*expectPtr` is the Pyth push-oracle price-feed PDA `[shard u16 LE, feedId, bump]` under `progPtr`
    (Toly, percolator-cli src/lean/pyth.ts:62-66 `derivePythPriceFeedAccount`; the receiver owns it, :5-9). Only the push program
    signs for that address, so only it can create or write the account (it takes newer verified updates for that feed id, from
    anyone, :13-14); a keypair `PriceUpdateV2` a creator posts and alone refreshes can never pass. Like `verifyPda3`, this compares
    the SHA-256 digest: an account that exists at a digest address was created by the program that signs for it. -/
@[noinline] def verifyPushPda (shard : UInt16) (fidPtr : Ptr) (bump : UInt8) (progPtr expectPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 160
  storeU16 buf 0  shard
  storeU8  buf 2  bump
  storeU64 buf 8  0x446d6172676f7250 -- "ProgramD"
  storeU64 buf 16 0x6441646576697265 -- "erivedAd"
  storeU32 buf 24 0x73657264         -- "dres"
  storeU8  buf 28 0x73               -- "s"
  let vec := buf + 32
  storeU64 vec 0  buf;       storeU64 vec 8  2
  storeU64 vec 16 fidPtr;    storeU64 vec 24 32
  storeU64 vec 32 (buf + 2); storeU64 vec 40 1
  storeU64 vec 48 progPtr;   storeU64 vec 56 32
  storeU64 vec 64 (buf + 8); storeU64 vec 72 21
  let outPtr := buf + 112
  let rc ← sysSha256 vec 5 outPtr
  SolanaM.require (rc == 0) Err.invalidAccountData
  SolanaM.require (← pubkeyEq outPtr expectPtr) LErr.notPushFeed

/-- All 32 bytes zero. -/
def keyIsZero (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return (a ||| b ||| c ||| d) == 0

/-- `keyPtr` equals a NONZERO allowlist entry at `cData + off` (a zero entry is unused: it would
    otherwise match the System program id). -/
def allowEntry (cData : Ptr) (off : UInt64) (keyPtr : Ptr) : SolanaM Bool := do
  if ← keyIsZero (cData + off) then return false
  pubkeyEq (cData + off) keyPtr

/-- `p` holds the BPF upgradeable loader id `BPFLoaderUpgradeab1e11111111111111111111111`. -/
def isUpgradeableLoader (p : Ptr) : SolanaM Bool := do
  let a ← loadU64 p 0; let b ← loadU64 p 8; let c ← loadU64 p 16; let d ← loadU64 p 24
  return a == 0xb0a1884e91f6a802 && b == 0x2bae63f73e1510e2 && c == 0xd224c1163db9c200 &&
    d == 0x00008004107a53c0

/-- v5 (F2): `authority` signs and is the upgrade authority of THIS program. `progAcc.key == progId`,
    owned by the upgradeable loader, state `Program { programdata }` (u32 tag 2 @0, programdata @4);
    `programData` owned by the loader, state `ProgramData { slot, Some(authority) }` (u32 tag 3 @0,
    slot @4, option tag 1 @12, authority @13). A program with no upgrade authority (frozen) can create no
    new cfg. -/
def requireUpgradeAuthority (progAcc programData authority : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (AccountView.keyPtr progAcc) progId) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr progAcc)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen progAcc) >= 36) LErr.notAuthorized
  let pa := AccountView.dataPtr progAcc
  SolanaM.require ((← loadU32 pa 0) == 2) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pa + 4) (AccountView.keyPtr programData)) LErr.notAuthorized
  SolanaM.require (← isUpgradeableLoader (AccountView.ownerPtr programData)) LErr.notAuthorized
  SolanaM.require ((← AccountView.dataLen programData) >= 45) LErr.notAuthorized
  let pd := AccountView.dataPtr programData
  SolanaM.require ((← loadU32 pd 0) == 3) LErr.notAuthorized
  SolanaM.require ((← loadU8 pd 12) == 1) LErr.notAuthorized
  SolanaM.require (← pubkeyEq (pd + 13) (AccountView.keyPtr authority)) LErr.notAuthorized

def checkCfg (cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_LCFG) PErr.invalidMagic
  -- v6 (council r2 #5): an older cfg under this program id (e.g. after an in-place upgrade) is never accepted.
  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == LAUNCHER_VERSION) LErr.badVersion

def checkRec (mrec cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) RecOff.magic) == MAGIC_LREC) PErr.invalidMagic
  requireKeyEq (AccountView.dataPtr mrec + RecOff.cfg) (AccountView.keyPtr cfg) LErr.cfgMismatch

/-- v7: `reg` is THIS cfg's FeedRegistry (the key pinned at InitLauncher), initialized by this program. -/
def checkRegistry (reg cfg : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireKeyEq (AccountView.keyPtr reg) (AccountView.dataPtr cfg + CfgOff.feedRegistry) LErr.badRegistry
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr reg) progId) LErr.badRegistry
  SolanaM.require ((← AccountView.dataLen reg) == RegOff.size) LErr.badRegistry
  let g := AccountView.dataPtr reg
  SolanaM.require ((← loadU32 g RegOff.magic) == MAGIC_LREG) LErr.badRegistry
  requireKeyEq (g + RegOff.cfg) (AccountView.keyPtr cfg) LErr.badRegistry

/-- v7: no entry `i ∈ [i0, count)` of the registry at `g` lists the feed account `keyPtr` (each feed is registered once, so its
    entry, and its retirement, are unique). -/
def regDupLoop (g keyPtr : Ptr) (count i : UInt64) : SolanaM Unit := do
  if h : i >= count then
    return ()
  else
    let e := g + RegOff.entries + i * EntOff.size
    SolanaM.require (!(← pubkeyEq (e + EntOff.feedAccount) keyPtr)) LErr.badRegistry
    regDupLoop g keyPtr count (i + 1)
termination_by (count - i).toNat
decreasing_by
  have hlt : i.toNat < count.toNat := by
    have : ¬ (i >= count) := h
    exact Nat.lt_of_not_ge (fun hge => this (UInt64.le_iff_toNat_le.mpr hge))
  have hc : count.toNat < 18446744073709551616 := count.toNat_lt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (count - (i + 1)).toNat < (count - i).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

/-- v7: 0 while the live feed account still has the identity its registry entry `e` recorded; 1 once it is closed, re-owned or
    re-formatted, its Pyth feed id differs, its Chainlink owner/writer or its Switchboard authority/feed_hash changed. -/
@[noinline] def ctlState (feed : AccountView) (ftype : UInt8) (e : Ptr) : SolanaM UInt64 := do
  if !(← pubkeyEq (AccountView.ownerPtr feed) (e + EntOff.feedOwner)) then return 1
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    if dLen < OracleAdapter.PythOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_PYTH_V2 then return 1
    if !(← pubkeyEq (fData + OracleAdapter.PythOff.feedId) (e + EntOff.feedId)) then return 1
    return 0
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    if dLen < OracleAdapter.ChainlinkOff.headerTotal then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_CHAINLINK then return 1
    if !(← pubkeyEq (fData + CL_OWNER) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + CL_WRITER) (e + EntOff.ctl2)) then return 1
    return 0
  else
    if dLen < OracleAdapter.SwitchboardOff.minSize then return 1
    if (← loadU64 fData 0) != OracleAdapter.DISC_SWITCHBOARD then return 1
    if !(← pubkeyEq (fData + SB_AUTHORITY) (e + EntOff.ctl1)) then return 1
    if !(← pubkeyEq (fData + SB_FEEDHASH) (e + EntOff.ctl2)) then return 1
    return 0

/-- v7 (council r3 #1, #2): registry entry `idx` describes this price leg (same account, owner, type, and Pyth feed id as the
    oracle cfg pinned) and `feed` is that account (refused `feedNotRegistered` otherwise). Returns 0 when the entry is live and the
    feed's identity unchanged (`ctlState`), 1 when the entry is retired or the identity drifted. -/
@[noinline] def legState (g : Ptr) (idx : UInt64) (legKey legOwner : Ptr) (ftype : UInt8) (fidPtr : Ptr) (feed : AccountView) :
    SolanaM UInt64 := do
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.feedNotRegistered
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (e + EntOff.feedAccount) legKey LErr.feedNotRegistered
  requireKeyEq (e + EntOff.feedOwner) legOwner LErr.feedNotRegistered
  SolanaM.require ((← loadU8 e EntOff.feedType) == ftype) LErr.feedNotRegistered
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    requireKeyEq (e + EntOff.feedId) fidPtr LErr.feedNotRegistered
  requireKeyEq (AccountView.keyPtr feed) legKey LErr.feedNotRegistered
  if (← loadU8 e EntOff.status) != 1 then return 1
  ctlState feed ftype e

/-- A genuine Core `Dex` / `Market` owned by `percProg`. -/
def checkCoreDex (dex percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dex) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen dex) == DexOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr dex) DexOff.magic) == MAGIC_DEX) PErr.invalidMagic

def checkCoreMarket (mkt percProg : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic

/-- Destination: an initialized SPL / Token-2022 account of `mint` whose token owner is the
    pubkey stored at `ownerKeyPtr` (protocol owner or creator, both pinned). -/
def checkDestTok (tokAcc tokProg mint : AccountView) (ownerKeyPtr : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokAcc) (AccountView.keyPtr tokProg)) LErr.badDestination
  SolanaM.require ((← AccountView.dataLen tokAcc) >= 165) LErr.badDestination
  let tData := AccountView.dataPtr tokAcc
  SolanaM.require (← pubkeyEq tData (AccountView.keyPtr mint)) LErr.badDestination
  SolanaM.require (← pubkeyEq (tData + 32) ownerKeyPtr) LErr.badDestination
  SolanaM.require ((← loadU8 tData 108) == 1) LErr.badDestination -- AccountState::Initialized

/-- v6 (council r2 #2): the bound vault of a record. `lpPfl == record.lpPortfolio`; `pv` is a PercolatorVault of the pinned
    program whose `vaultPortfolio` is that portfolio (each PV creates its own fresh portfolio at InitVault, PV:1151-1160);
    returns 2 when it has live LP shares (`totalShares > DEAD_PV_SHARES`, PV:62: the first deposit locks 1,000 dead
    shares, PV:1311-1316, so a donation into a vault without live shares is locked for good), else 1. (A UInt64
    state, not a Bool: lean-svm cannot lower the closures the compiler builds for combined Bool helpers.) -/
@[noinline] def vaultState (cData : Ptr) (pv lpPfl : AccountView) (recPfl : Ptr) : SolanaM UInt64 := do
  requireKeyEq (AccountView.keyPtr lpPfl) recPfl LErr.badVault
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pv) (cData + CfgOff.vaultProg)) LErr.badVault
  SolanaM.require ((← AccountView.dataLen pv) == PercolatorVault.PvOff.size) LErr.badVault
  let vData := AccountView.dataPtr pv
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) recPfl LErr.badVault
  let ts ← loadU64 vData PercolatorVault.PvOff.totalShares
  -- v8 (r4 #5): live means at least LP_MIN_LIVE_SHARES live shares (a 1-share LP would let dead shares take 1000/1001 of a drip)
  return (if ts >= PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES then 2 else 1)

/-- Outlined unsigned 4-account CPI into Core `CreateMarket` (Op 2):
    `[dex(w), mkt(w), mint, oracleAuth]`, 187 B data with the launcher's fixed fields. -/
@[noinline] def cpiCreateMarket (percProg dex mkt mint oracleAuth splitPda : AccountView)
    (ixPtr : Ptr) : SolanaM Unit := do
  let buf ← stackAlloc 520
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 IxOp.createMarket
  storeU64 data 1  (← loadU64 ixPtr LaunchIx.initPrice)
  storeU64 data 9  (← loadU64 ixPtr LaunchIx.imBps)
  storeU64 data 17 (← loadU64 ixPtr LaunchIx.mmBps)
  storeU64 data 25 (← loadU64 ixPtr LaunchIx.liqFeeBps)
  storeU64 data 33 (← loadU64 ixPtr LaunchIx.tradeFeeBps)
  storeU64 data 41 (← loadU64 ixPtr LaunchIx.maxMoveBps)
  storeU64 data 49 (← loadU64 ixPtr LaunchIx.maxOi)
  storeU64 data 57 0                                         -- reserved
  storeU64 data 65 (← loadU64 ixPtr LaunchIx.maxStaleness)
  storeU64 data 73 (← loadU64 ixPtr LaunchIx.minMm)
  pubkeyCopy (data + 81) (AccountView.keyPtr splitPda)       -- rewardRecipient := splitPda
  storeU64 data 113 (← loadU64 ixPtr LaunchIx.fundingCfg)
  storeU16 data 121 0                                        -- maxFrontBps = 0: insurance fronting OFF
  pubkeyCopy (data + 123) (ixPtr + LaunchIx.insuranceAuth)
  pubkeyCopy (data + 155) (ixPtr + LaunchIx.bufferAuth)
  writeMeta metas        dex        1 0
  writeMeta (metas + 16) mkt        1 0
  writeMeta (metas + 32) mint       0 0
  writeMeta (metas + 48) oracleAuth 0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) oracleAuth
  writeInstruction buf (AccountView.keyPtr percProg) metas 4 data 187
  let rc ← sysInvokeSignedC buf infos 4 0 0
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `ClaimReward` (Op 21)
    `[dex(w), mkt(w), splitPda(s), mint, dexVault(w), destTok(w), tokProg]` (same shape as
    `RewardModule.cpiClaimReward`). `amount` must be nonzero: Core reads `0` as "all". -/
@[noinline] def cpiClaimReward (percProg dex mkt splitPda mint dexVault destTok tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.claimReward
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mint     0 0
  writeMeta (metas + 64) dexVault 1 0
  writeMeta (metas + 80) destTok  1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mint
  writeAccountInfo (infos + 224) dexVault
  writeAccountInfo (infos + 280) destTok
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `DepositBuffer` (Op 24, VaultOps.lean:175-200)
    `[dex(w), mkt(w), splitPda(s), bufTok(w), mint, dexVault(w), tokProg]`: the splitter donates
    `amount > 0` from its own token account into `Market.buffer` (`B_m`). -/
@[noinline] def cpiDepositBuffer (percProg dex mkt splitPda bufTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositBuffer
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) mkt      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) bufTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  mkt
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) bufTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 7-account PDA-signed CPI into Core `DepositCollateral` (Op 6, VaultOps.lean:36-58)
    `[dex(w), pfl(w), splitPda(s), srcTok(w), mint, dexVault(w), tokProg]`: any signer may deposit
    into any portfolio of the Dex (the owner check is on withdraw only, VaultOps.lean:71). -/
@[noinline] def cpiDepositCollateral (percProg dex pfl splitPda srcTok mint dexVault tokProg : AccountView)
    (amount : UInt64) (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 632
  let metas := buf + 40
  let infos := buf + 152
  let data  := buf + 544
  let sbuf  := buf + 560
  storeU8  data 0 IxOp.depositCollateral
  storeU64 data 1 amount
  writeMeta metas        dex      1 0
  writeMeta (metas + 16) pfl      1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) srcTok   1 0
  writeMeta (metas + 64) mint     0 0
  writeMeta (metas + 80) dexVault 1 0
  writeMeta (metas + 96) tokProg  0 0
  writeAccountInfo infos         dex
  writeAccountInfo (infos + 56)  pfl
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) srcTok
  writeAccountInfo (infos + 224) mint
  writeAccountInfo (infos + 280) dexVault
  writeAccountInfo (infos + 336) tokProg
  writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 7 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Outlined 5-account PDA-signed CPI into BetaGate `RecordLaunch` (op 6):
    `[gateCfg, permit(w), splitPda(s), mrec, mkt]`. `splitPda` is this launcher's `["lspl", mrec, bump]` PDA: only this
    program can sign it, which is how the gate authenticates the caller (a replay or forgery by a third party is impossible).
    (Merged from lane lean-co-beta-gate, beta-gate/launcher-gate-hook.patch.) -/
@[noinline] def cpiRecordLaunch (gateProg gateCfg permit splitPda mrec mkt : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 496
  let metas := buf + 40
  let infos := buf + 120
  let data  := buf + 400
  let sbuf  := buf + 408
  storeU8 data 0 6
  writeMeta metas        gateCfg  0 0
  writeMeta (metas + 16) permit   1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mrec     0 0
  writeMeta (metas + 64) mkt      0 0
  writeAccountInfo infos         gateCfg
  writeAccountInfo (infos + 56)  permit
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mrec
  writeAccountInfo (infos + 224) mkt
  writeInstruction buf (AccountView.keyPtr gateProg) metas 5 data 1
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 5 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Instructions -/

/-- Op 0 (`InitLauncher`): one-shot immutable launcher configuration.
    Accounts (10): `0. cfg (W, S)` fresh 480 B owned by this program, `1. percProg`,
    `2. dex` (Core `Dex` owned by `percProg`), `3. protocolOwner`, `4. insModuleProg`
    (Toly's InsuranceModule), `5. oracleAdapterProg` (Toly's OracleAdapter), `6. vaultProg`
    (Toly's PercolatorVault), v5: `7. launcherProg` (this program's account), `8. programData`
    (its BPF-upgradeable ProgramData), `9. authority (S)` = its upgrade authority (F2).
    Ix data (232 B): `[0, pad×7, protocolBps:u64, bufferBps:u64, minTradeFeeBps:u64,
    bufCooldown:u64, bufDelay:u64, feedOwner0:32, feedOwner1:32, feedOwner2:32, gateCfg:32, lpBps:u64,
    feedRelayProg:32, minLpLockup:u64, lpDripSlots:u64, pythPushProg:32]` (264 B; v7: `lpDripSlots ∈
    [LP_DRIP_MIN_STEPS · minLpLockup, LP_DRIP_MAX]`). `gateCfg` (144..176) is the BetaGate pin (zero = no gate);
    `feedRelayProg` (184..216) enables the FeedRelay oracle class (zero = off); `pythPushProg` (232..264) is the Pyth push-oracle
    program whose price-feed PDAs may be registered (zero = no Pyth leg can be registered).
    v7: `10. registry (W, S)` fresh `RegOff.size` B owned by this program: this cfg's FeedRegistry. -/
def handleInitLauncher (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 264) Err.invalidInstructionData
  let percProg      ← AccountView.nextCursor cfg
  let dex           ← AccountView.nextCursor percProg
  let protocolOwner ← AccountView.nextCursor dex
  let imProg        ← AccountView.nextCursor protocolOwner
  let oaProg        ← AccountView.nextCursor imProg
  let pvProg        ← AccountView.nextCursor oaProg
  let launcherProg  ← AccountView.nextCursor pvProg
  let programData   ← AccountView.nextCursor launcherProg
  let authority     ← AccountView.nextCursor programData
  let registry      ← AccountView.nextCursor authority
  requireNonDup cfg; requireNonDup percProg; requireNonDup dex; requireNonDup protocolOwner
  requireNonDup imProg; requireNonDup oaProg; requireNonDup pvProg
  requireNonDup launcherProg; requireNonDup programData; requireNonDup authority; requireNonDup registry
  SolanaM.require (← AccountView.isSigner cfg) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0) Err.accountAlreadyInitialized
  -- v7: the cfg's FeedRegistry, a fresh program-owned account that signs its own initialization
  SolanaM.require (← AccountView.isSigner registry) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable registry) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr registry) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen registry) == RegOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr registry) 0) == 0) Err.accountAlreadyInitialized
  -- F2: only this program's upgrade authority creates cfgs, so every cfg owned by this program id is ours.
  requireUpgradeAuthority launcherProg programData authority progId
  checkCoreDex dex percProg
  -- the pinned Toly programs are deployed programs; the protocol fee owner is a real key
  SolanaM.require (← AccountView.isExecutable percProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable imProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable oaProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable pvProg) LErr.badParams
  SolanaM.require (!(← keyIsZero (AccountView.keyPtr protocolOwner))) LErr.badParams
  let protocolBps    ← loadU64 ix.ptr 8
  let bufferBps      ← loadU64 ix.ptr 16
  let minTradeFeeBps ← loadU64 ix.ptr 24
  let bufCooldown    ← loadU64 ix.ptr 32
  let bufDelay       ← loadU64 ix.ptr 40
  let lpBps          ← loadU64 ix.ptr 176
  let minLpLockup    ← loadU64 ix.ptr 216
  let lpDripSlots    ← loadU64 ix.ptr 224
  SolanaM.require (protocolBps <= BPS_DEN && bufferBps <= BPS_DEN - protocolBps &&
                   lpBps <= BPS_DEN - protocolBps - bufferBps) LErr.badParams
  SolanaM.require (minTradeFeeBps >= 1 && minTradeFeeBps <= 1000) LErr.badParams
  SolanaM.require (bufCooldown <= InsuranceModule.MAX_COOLDOWN_SLOTS &&
                   bufDelay <= InsuranceModule.MAX_WITHDRAW_DELAY_SLOTS) LErr.badParams
  -- F4: the bound vault's lockup floor (closes the same-slot LP-donation skim)
  SolanaM.require (minLpLockup >= LP_LOCKUP_FLOOR && minLpLockup <= PercolatorVault.MAX_PV_LOCKUP) LErr.badParams
  -- v6 (r2 #4) / v7 (r3 #5): the LP bucket drips over at least LP_DRIP_MIN_STEPS lockup windows (one call: <= 1/8 of it)
  SolanaM.require (lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams
  let cData := AccountView.dataPtr cfg
  zeroWords cData 0 (CfgOff.size >>> 3)
  storeU32 cData CfgOff.magic MAGIC_LCFG
  storeU8  cData CfgOff.version LAUNCHER_VERSION
  pubkeyCopy (cData + CfgOff.percProg)          (AccountView.keyPtr percProg)
  pubkeyCopy (cData + CfgOff.dex)               (AccountView.keyPtr dex)
  pubkeyCopy (cData + CfgOff.quoteMint)         (AccountView.dataPtr dex + DexOff.quoteMint)
  pubkeyCopy (cData + CfgOff.protocolOwner)     (AccountView.keyPtr protocolOwner)
  pubkeyCopy (cData + CfgOff.insModuleProg)     (AccountView.keyPtr imProg)
  pubkeyCopy (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oaProg)
  storeU64 cData CfgOff.protocolBps protocolBps
  storeU64 cData CfgOff.bufferBps bufferBps
  storeU64 cData CfgOff.minTradeFeeBps minTradeFeeBps
  storeU64 cData CfgOff.bufCooldown bufCooldown
  storeU64 cData CfgOff.bufDelay bufDelay
  pubkeyCopy (cData + CfgOff.feedOwner0) (ix.ptr + 48)
  pubkeyCopy (cData + CfgOff.feedOwner1) (ix.ptr + 80)
  pubkeyCopy (cData + CfgOff.feedOwner2) (ix.ptr + 112)
  -- BetaGate pin (ix data 144..176): the GateCfg account (owned by the gate program) every launch must pass; zero = no gate.
  -- Pinning the cfg (not only the program) stops anyone from substituting their own open, uncapped GateCfg.
  pubkeyCopy (cData + CfgOff.betaGateProg) (ix.ptr + 144)
  pubkeyCopy (cData + CfgOff.vaultProg) (AccountView.keyPtr pvProg)
  storeU64 cData CfgOff.lpBps lpBps
  -- FeedRelay oracle class (ix data 184..216; zero = off)
  pubkeyCopy (cData + CfgOff.feedRelayProg) (ix.ptr + 184)
  storeU64 cData CfgOff.minLpLockup minLpLockup
  storeU64 cData CfgOff.lpDripSlots lpDripSlots
  -- v7: the Pyth push-oracle program (ix data 232..264) and the cfg's FeedRegistry
  pubkeyCopy (cData + CfgOff.pythPushProg) (ix.ptr + 232)
  pubkeyCopy (cData + CfgOff.feedRegistry) (AccountView.keyPtr registry)
  let g := AccountView.dataPtr registry
  zeroWords g 0 (RegOff.entries >>> 3)
  storeU32 g RegOff.magic MAGIC_LREG
  storeU8  g RegOff.version LAUNCHER_VERSION
  pubkeyCopy (g + RegOff.cfg) (AccountView.keyPtr cfg)

/-- Op 1 (`LaunchMarket`): create a Core market whose fees only this program can claim.
    Accounts (9): `0. cfg (W)`, `1. mrec (W, S)` fresh 256 B owned by this program,
    `2. creator (S)`, `3. percProg`, `4. dex (W)`, `5. mkt (W)` fresh 464 B owned by `percProg`,
    `6. mint`, `7. oracleAuth`, `8. splitPda` (`["lspl", mrec, bump]`); when the cfg pins a BetaGate:
    `9. gateProg`, `10. gateCfg`, `11. permit (W)`.
    Ix data (184 B, `LaunchIx`). v5 (F5): `oracleAuth` must be `PDA[tag, oracleCfg, oracleBump]` under
    Toly's OracleAdapter (`oracleClass 0`, tag "orac") or the pinned FeedRelay (`oracleClass 1`, tag "frly"),
    so no wallet can ever push a price; `Activate` later accepts only that `oracleCfg`. -/
def handleLaunchMarket (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 9 && ix.len >= LaunchIx.size) Err.invalidInstructionData
  let mrec        ← AccountView.nextCursor cfg
  let creator    ← AccountView.nextCursor mrec
  let percProg   ← AccountView.nextCursor creator
  let dex        ← AccountView.nextCursor percProg
  let mkt        ← AccountView.nextCursor dex
  let mint       ← AccountView.nextCursor mkt
  let oracleAuth ← AccountView.nextCursor mint
  let splitPda   ← AccountView.nextCursor oracleAuth
  requireNonDup cfg; requireNonDup mrec; requireNonDup creator; requireNonDup percProg
  requireNonDup dex; requireNonDup mkt; requireNonDup mint; requireNonDup oracleAuth
  requireNonDup splitPda
  SolanaM.require (← AccountView.isWritable cfg) Err.invalidAccountData
  checkCfg cfg progId
  -- `mrec` must sign (blocks a 2-tx front-run that binds someone else's record).
  SolanaM.require (← AccountView.isSigner mrec) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mrec) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mrec) == RecOff.size) Err.invalidAccountData
  SolanaM.require ((← loadU32 (AccountView.dataPtr mrec) 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature

  let cData := AccountView.dataPtr cfg
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  checkCoreDex dex percProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner

  let bump ← loadU8 ix.ptr LaunchIx.bump
  verifySplitPda mrec splitPda bump progId
  let tradeFeeBps ← loadU64 ix.ptr LaunchIx.tradeFeeBps
  SolanaM.require (tradeFeeBps >= (← loadU64 cData CfgOff.minTradeFeeBps)) LErr.feeTooLow
  -- Fronting is off (RC rule), so insurance has no withdraw role: `insuranceAuth = 0`.
  SolanaM.require (← keyIsZero (ix.ptr + LaunchIx.insuranceAuth)) LErr.badInsuranceAuth
  -- The buffer (first-loss, staker yield) belongs to Toly's InsuranceModule buffer pool of
  -- THIS market with the launcher's cooldown/delay: nobody else can ever withdraw `B_m`.
  verifyBufPoolPda (AccountView.keyPtr mkt) (← loadU64 cData CfgOff.bufCooldown)
    (← loadU64 cData CfgOff.bufDelay) (← loadU8 ix.ptr LaunchIx.bufBump)
    (cData + CfgOff.insModuleProg) (ix.ptr + LaunchIx.bufferAuth)
  -- F5: oracleAuth = the PDA of a named oracle cfg under Toly's OracleAdapter (default) or our FeedRelay.
  let oClass ← loadU8 ix.ptr LaunchIx.oracleClass
  let oBump  ← loadU8 ix.ptr LaunchIx.oracleBump
  SolanaM.require (!(← keyIsZero (ix.ptr + LaunchIx.oracleCfg))) LErr.badAdapter
  -- v10 r12 (council r12 #4, owner decision): an adapter-class market needs maxStaleness >= 316, so Op 9's 120 s grace fits inside Core's
  -- wind-down horizon (THEOREM 41)
  SolanaM.require (launchStaleOkU oClass (← loadU64 ix.ptr LaunchIx.maxStaleness)) LErr.markTerms
  if oClass == 0 then
    verifyPda3 OracleAdapter.TAG_ORAC_AUTH (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter
  else
    SolanaM.require (oClass == 1) LErr.badAdapter
    SolanaM.require (!(← keyIsZero (cData + CfgOff.feedRelayProg))) LErr.badAdapter
    verifyPda3 FeedRelay.TAG_FRLY (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.feedRelayProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter

  -- Core validates every risk parameter and the fresh market account (SimpleOps.lean:66-143).
  cpiCreateMarket percProg dex mkt mint oracleAuth splitPda ix.ptr

  -- Read back the birth fields this program relies on (written by Core, immutable from now on).
  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  requireKeyEq (mData + MktOff.dex) (AccountView.keyPtr dex) LErr.birthMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.birthMismatch
  SolanaM.require ((← loadU16 mData MktOff.maxFrontBps) == 0) LErr.birthMismatch
  SolanaM.require ((← loadU64 mData MktOff.tradeFeeBps) == tradeFeeBps) LErr.birthMismatch
  requireKeyEq (mData + MktOff.bufferAuth) (ix.ptr + LaunchIx.bufferAuth) LErr.birthMismatch
  SolanaM.require (← keyIsZero (mData + MktOff.insuranceAuth)) LErr.birthMismatch
  let marketId ← loadU64 mData MktOff.marketId

  let protocolBps ← loadU64 cData CfgOff.protocolBps
  let rData := AccountView.dataPtr mrec
  zeroWords rData 0 (RecOff.size >>> 3)
  storeU32 rData RecOff.magic MAGIC_LREC
  storeU8  rData RecOff.splitBump bump
  pubkeyCopy (rData + RecOff.cfg)     (AccountView.keyPtr cfg)
  pubkeyCopy (rData + RecOff.market)  (AccountView.keyPtr mkt)
  pubkeyCopy (rData + RecOff.creator) (AccountView.keyPtr creator)
  storeU64 rData RecOff.marketId marketId
  storeU64 rData RecOff.protocolBps protocolBps
  storeU64 rData RecOff.launchSlot (← getSlot)
  storeU64 rData RecOff.tradeFeeBps tradeFeeBps
  storeU64 rData RecOff.bufferBps (← loadU64 cData CfgOff.bufferBps)
  storeU64 rData RecOff.lpBps (← loadU64 cData CfgOff.lpBps)
  storeU8  rData RecOff.oracleClass oClass
  pubkeyCopy (rData + RecOff.adapterCfg) (ix.ptr + LaunchIx.oracleCfg)
  -- BetaGate hook (extra accounts `9. gateProg`, `10. gateCfg`, `11. permit (W)`): when a gate is pinned, the launch
  -- must pass `RecordLaunch` (caps on the born market; permit when the gate is closed). Atomic with the launch.
  if !(← keyIsZero (cData + CfgOff.betaGateProg)) then
    SolanaM.require (n >= 12) Err.notEnoughAccountKeys
    let gateProg ← AccountView.nextCursor splitPda
    let gateCfg  ← AccountView.nextCursor gateProg
    let permit   ← AccountView.nextCursor gateCfg
    requireNonDup gateProg; requireNonDup gateCfg; requireNonDup permit
    requireKeyEq (AccountView.keyPtr gateCfg) (cData + CfgOff.betaGateProg) LErr.gateMismatch   -- the pinned GateCfg
    requireKeyEq (AccountView.keyPtr gateProg) (AccountView.ownerPtr gateCfg) LErr.gateMismatch  -- = the program that owns it
    cpiRecordLaunch gateProg gateCfg permit splitPda mrec mkt (AccountView.keyPtr mrec) bump
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.marketCount) 1
  storeU64 cData CfgOff.marketCount cnt
  log64 EVT_LAUNCH marketId protocolBps tradeFeeBps cnt

/-- Op 2 (`Distribute`): permissionless split of everything accrued on a launched market.
    Accounts (12): `0. cfg`, `1. mrec (W)`, `2. percProg`, `3. dex (W)`, `4. mkt (W)`,
    `5. splitPda`, `6. mint`, `7. dexVault (W)`, `8. protocolTok (W)`, `9. creatorTok (W)`,
    `10. tokProg`, `11. bufTok (W)` (token account of `splitPda`, transit for the buffer and LP
    shares), `12. lpPfl (W)` (the bound vault portfolio; ignored while no vault is bound), v6: `13. pvVault` (the bound
    PercolatorVault whose `vaultPortfolio` is `lpPfl`; ignored while no vault is bound).
    Ix data (1 B): `[2]`. -/
def handleDistribute (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 14) Err.notEnoughAccountKeys
  let mrec        ← AccountView.nextCursor cfg
  let percProg    ← AccountView.nextCursor mrec
  let dex         ← AccountView.nextCursor percProg
  let mkt         ← AccountView.nextCursor dex
  let splitPda    ← AccountView.nextCursor mkt
  let mint        ← AccountView.nextCursor splitPda
  let dexVault    ← AccountView.nextCursor mint
  let protocolTok ← AccountView.nextCursor dexVault
  let creatorTok  ← AccountView.nextCursor protocolTok
  let tokProg     ← AccountView.nextCursor creatorTok
  let bufTok      ← AccountView.nextCursor tokProg
  let lpPfl       ← AccountView.nextCursor bufTok
  let pvVault     ← AccountView.nextCursor lpPfl
  requireNonDup cfg; requireNonDup mrec; requireNonDup percProg; requireNonDup dex
  requireNonDup mkt; requireNonDup splitPda; requireNonDup mint; requireNonDup dexVault
  requireNonDup protocolTok; requireNonDup creatorTok; requireNonDup tokProg; requireNonDup bufTok
  requireNonDup lpPfl; requireNonDup pvVault
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) LErr.progMismatch
  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) LErr.dexMismatch
  requireKeyEq (AccountView.keyPtr mint) (cData + CfgOff.quoteMint) LErr.mintMismatch
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  checkCoreMarket mkt percProg
  let mData := AccountView.dataPtr mkt
  -- Same Core market instance as at birth, and its immutable recipient is our PDA.
  SolanaM.require ((← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch
  requireKeyEq (mData + MktOff.rewardRecipient) (AccountView.keyPtr splitPda) LErr.badSplitPda
  SolanaM.require (!(← AccountView.isSigner splitPda)) LErr.badSplitPda
  LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
  checkDestTok protocolTok tokProg mint (cData + CfgOff.protocolOwner)
  checkDestTok creatorTok tokProg mint (rData + RecOff.creator)
  checkDestTok bufTok tokProg mint (AccountView.keyPtr splitPda)

  -- v6 (F3/F6, r2 #2/#4/#5): split only the NEW accrual `a = rewardAccrued - heldLp` with the proven `plan*` functions.
  -- An undeliverable leg never goes to the creator. The LP bucket stays in Core (claimable only by `splitPda`) and drips
  -- into the bound vault only while it has live LP shares; on a terminal market with no vault bound it goes to the
  -- protocol; on a RESOLVED/TOMBSTONED market (Op 24 refused, VaultOps.lean:191) the buffer leg goes to the protocol.
  let total ← loadU64 mData MktOff.rewardAccrued
  let held  ← loadU64 rData RecOff.heldLp
  let a ← checkedSub64 total held
  let pb ← loadU64 rData RecOff.protocolBps
  let bb ← loadU64 rData RecOff.bufferBps
  let lb ← loadU64 rData RecOff.lpBps
  SolanaM.require (pb <= BPS_DEN && bb <= BPS_DEN && lb <= BPS_DEN && pb + bb + lb <= BPS_DEN) LErr.badParams
  let st ← loadU8 mData MktOff.status
  let bufOk := st == STATUS_ACTIVE || st == STATUS_WINDDOWN
  let bound := !(← keyIsZero (rData + RecOff.lpPortfolio))
  -- vault state: 0 = no vault bound, 1 = bound but no live LP shares, 2 = bound and live
  let vs ← if bound then vaultState cData pvVault lpPfl (rData + RecOff.lpPortfolio) else pure 0
  -- v7 (r3 #6): a terminal market without a live LP sends the LP bucket to the protocol (unbound, or bound with only dead shares)
  let toProto := !bufOk && vs != 2
  let lpOk := vs == 2
  -- drip fraction `num / W = min(dt, W, minLpLockup) / W` since the last LP payment (DripOk: num ≤ W, 0 < W ≤ LP_DRIP_MAX < 2^32).
  -- v7 (r3 #5): an idle gap pays at most `minLpLockup` slots of drip (≤ 1/8 of the bucket, `plan_drip_capped`); the rest of
  -- the gap is not carried, so no lump builds up for a deposit+Distribute to take.
  let w ← loadU64 cData CfgOff.lpDripSlots
  SolanaM.require (w > 0 && w <= LP_DRIP_MAX) LErr.badParams
  let cap ← loadU64 cData CfgOff.minLpLockup
  let now ← getSlot
  let last ← loadU64 rData RecOff.lastLpSlot
  let dt := if now > last then now - last else 0
  let dtw := if dt < w then dt else w
  let num := if dtw < cap then dtw else cap
  let pAmt := planProtocol a pb bb bufOk
  let bAmt := planBuffer a bb bufOk
  let lAmt := planLpPay a held lb toProto lpOk num w
  let xAmt := planLpProto a held lb toProto
  let cAmt := planCreator a pb bb lb
  let heldNew := planHeld a held lb toProto lpOk num w
  -- a bound vault with no live LP restarts the drip clock (nobody is there to earn it), so the call is allowed
  SolanaM.require (a > 0 || lAmt > 0 || xAmt > 0 || vs == 1) LErr.nothingAccrued
  let bump ← loadU8 rData RecOff.splitBump
  let protoAmt ← checkedAdd64 pAmt xAmt
  if protoAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg protoAmt
      (AccountView.keyPtr mrec) bump
  if bAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg bAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg bAmt
      (AccountView.keyPtr mrec) bump
  if lAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg lAmt
      (AccountView.keyPtr mrec) bump
    cpiDepositCollateral percProg dex lpPfl splitPda bufTok mint dexVault tokProg lAmt
      (AccountView.keyPtr mrec) bump
  if cAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault creatorTok tokProg cAmt
      (AccountView.keyPtr mrec) bump
  -- Core debited exactly `pAmt + xAmt + bAmt + lAmt + cAmt = a + held - heldNew` (VaultOps.lean:266, `plan_conserves`).
  SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == heldNew) LErr.birthMismatch
  if lAmt > 0 || vs == 1 then
    storeU64 rData RecOff.lastLpSlot now

  storeU64 rData RecOff.heldLp heldNew
  storeU64 rData RecOff.cumProtocol (← checkedAdd64 (← loadU64 rData RecOff.cumProtocol) protoAmt)
  storeU64 rData RecOff.cumBuffer   (← checkedAdd64 (← loadU64 rData RecOff.cumBuffer) bAmt)
  storeU64 rData RecOff.cumLp       (← checkedAdd64 (← loadU64 rData RecOff.cumLp) lAmt)
  storeU64 rData RecOff.cumCreator  (← checkedAdd64 (← loadU64 rData RecOff.cumCreator) cAmt)
  let nd ← checkedAdd64 (← loadU64 rData RecOff.distributions) 1
  storeU64 rData RecOff.distributions nd
  log64 EVT_DISTRIBUTE pAmt bAmt cAmt nd
  log64 EVT_LP_SHARE lAmt heldNew xAmt nd

/-- `keyPtr` is one of the cfg's three (nonzero) allowed feed owners (refused `feedNotAllowed` otherwise). -/
def requireAllowedOwner (cData keyPtr : Ptr) : SolanaM Unit := do
  let ok0 ← allowEntry cData CfgOff.feedOwner0 keyPtr
  let ok1 ← allowEntry cData CfgOff.feedOwner1 keyPtr
  let ok2 ← allowEntry cData CfgOff.feedOwner2 keyPtr
  SolanaM.require (ok0 || ok1 || ok2) LErr.feedNotAllowed

/-- v6 (council r2 #1): one price leg of a verified market is a signed oracle-network feed: type Pyth V2, Chainlink or
    Switchboard (never Toly's unsigned `Custom` FEED), its pinned owner on the allowlist, and a Pyth leg pins its
    `feed_id`. v7 (council r3 #1, #2): and it is the exact feed ACCOUNT of a live registry entry with an unchanged controller
    (`legState`; registry index `idx`, live account `feed`): owner, type and feed id alone do not say who writes the price.
    v8 (council r4 #2): the leg is a Pyth feed (`notPinnable` for Chainlink / Switchboard). -/
@[noinline] def checkOracleLeg (cData g : Ptr) (idx : UInt64) (ftype : UInt8) (keyPtr ownerPtr fidPtr : Ptr) (pinned : Bool)
    (feed : AccountView) : SolanaM Unit := do
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  -- v8 (r4 #2): verified legs are Pyth push feeds only (who controls a Chainlink / Switchboard price cannot be pinned)
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData ownerPtr
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (pinned && !(← keyIsZero fidPtr)) LErr.feedNotPinned
  SolanaM.require ((← legState g idx keyPtr ownerPtr ftype fidPtr feed) == 0) LErr.feedNotRegistered

/-- v8 (council r4 #1, veto), v9 (council r5 #1, #2): the mark state of the market agrees with the registered feed NOW. `spot` is
    the price the oracle cfg targets, read from the live registered leg account(s) by Toly's `OracleAdapter.parseOracleFeed` (key,
    owner, Pyth format, feed id, freshness) with the cfg's confidence bound; `ewma` is the cfg's smoothing state whenever alpha > 0
    (OA's outlier clamp reads it even at alpha 10⁴; 0 = unseeded: the first crank seeds it from the feed); `rawBase` is the base reading it smooths. Requires (refused
    `markOffFeed` 1130 / `markResolution` 1132):
    - the Core mark within one Core clamp step of `spot` (`withinStepU`, = `withinStepNat` by `withinStepU_iff`; THEOREM 17 bounds
      it to `mv` bps, THEOREM 18: the next full-step crank lands on the feed);
    - v9 (r5 #1, veto): clamp resolution at the mark and at the feed (`resolvedU`: Core's step is nonzero even halved), so the
      mark cannot freeze with OI open (THEOREM 19); `UnverifyMark` (Op 9) withdraws `verified` if the mark later loses it;
    - v9 (r5 #2): a seeded EWMA within HALF a Core step of `rawBase` (`withinStepU` at `mv >> 1`; v8 allowed a full step, so a
      creator's `initEwma` could stand up to 1% off). Under the canonical terms each crank at least halves the rest (THEOREM 21),
      so the EWMA is never behind Core's own clamp; exact equality would block re-activation on any live feed.
    v10 (council r6): the clauses of `markLiveU` (THEOREM 23), so `Activate` grants only a label `UnverifyMark` keeps:
    - resolution WITH HEADROOM at the mark and the feed (`headroomU`, halved step >= 2, `markResolution` 1132; r6 #4): the price
      can halve before the step is 0 (THEOREM 22);
    - room below the ceiling at the mark and the feed (`<= CANON_MAX_MARK`, `markHeadroom` 1134; r6 #1, veto);
    - a live mark: the oracle updated it within `markAgeLimitU` slots (150; relay `ms - ms/16`) (`markStale` 1135; r6 root); honest flow
      [Crank, Activate] gives age 0;
    - a seeded EWMA also within the base leg's published confidence `conf` of `rawBase` (r6 #3): a creator's `initEwma` can sit
      at most inside the feed's own uncertainty, so the crank target is too (THEOREM 18 doc); v9's half step let it pull a mark that
      sat on the feed 25 bps off.
    v10 r7 (council lean-launcher-r7 #1): a seeded EWMA must EQUAL the raw base (`ewma == rawBase`, `markOffFeed` 1130; THEOREM 28: the
    crank then targets the feed itself). A tolerance, however small and whether scaled by the feed's confidence (v10) or by Core's step
    (v9), let the creator's `initEwma` pull the mark; unseeded (0) passes (the first crank seeds from the feed), and the adapter's
    ceiling blend reaches exact equality on a flat feed (every-slot cranks, the keeper duty of THEOREM 24). The gap the old two clauses bounded
    is now 0, so `conf` is no longer an input. -/
@[noinline] def checkMarkSynced (mData : Ptr) (spot ewma rawBase curSlot lim : UInt64) : SolanaM Unit := do
  let mv ← loadU64 mData MktOff.maxMoveBps
  let p ← loadU64 mData MktOff.markPrice
  -- the theorems' bounds (Core keeps `mark <= MAX_PRICE`; `checkMarkTerms` already bounds mv)
  SolanaM.require (p <= MAX_PRICE && spot <= MAX_PRICE && mv <= CANON_MAX_MOVE_BPS) LErr.markOffFeed
  SolanaM.require (withinStepU p spot mv) LErr.markOffFeed
  -- v10 (r6 #4): resolution with headroom (v9: `resolvedU`, the bare threshold)
  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution
  -- v10 (r6 #1, veto): room below Core's MAX_PRICE
  SolanaM.require (p <= CANON_MAX_MARK && spot <= CANON_MAX_MARK) LErr.markHeadroom
  -- v10 (r6 root): the mark is live (the oracle's last update is recent; [Crank, Activate] gives age 0)
  SolanaM.require (markAgeU curSlot (← loadU64 mData MktOff.lastOracleSlot) <= lim) LErr.markStale
  -- v10 r7 (r7 #1): a seeded EWMA is the feed's own price (THEOREM 28: the crank then targets the feed); v10 allowed
  -- `min(conf, half a step)` off, which pulled an on-feed mark 24/12/6/3 bps off over four cranks
  if ewma != 0 then
    SolanaM.require (ewma == rawBase) LErr.markOffFeed

/-- v8: one fresh registered leg reading, as the oracle's Crank parses it, with its confidence bound (`maxConfBps` of the price).
    v10: returns the price and its confidence. -/
@[noinline] def legSpot (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8) (pinned : Bool)
    (maxAge maxConfBps curSlot curTs : UInt64) : SolanaM (UInt64 × UInt64) := do
  let (p, c) ← OracleAdapter.parseOracleFeed feed keyPtr ownerPtr fidPtr ftype pinned false maxAge curSlot curTs
  SolanaM.require (c <= (← mulDiv64 p maxConfBps BPS_DEN)) LErr.markOffFeed
  return (p, c)

/-- v7 (council r3 #3): the Core terms that move the mark of a verified market are canonical (both oracle classes):
    `maxStaleness ∈ [CANON_MIN_STALENESS, CANON_MAX_STALENESS]`, `maxMoveBps ∈ [CANON_MIN_MOVE_BPS, CANON_MAX_MOVE_BPS]`
    (0 would freeze the clamp with OI open, SimpleOps.lean:211-215), funding cap `<= CANON_MAX_FUND_8H_BPS` (0 = off). -/
@[noinline] def checkMarkTerms (mData : Ptr) : SolanaM Unit := do
  let ms ← loadU64 mData MktOff.maxStaleness
  SolanaM.require (ms >= CANON_MIN_STALENESS && ms <= CANON_MAX_STALENESS) LErr.markTerms
  let mv ← loadU64 mData MktOff.maxMoveBps
  SolanaM.require (mv >= CANON_MIN_MOVE_BPS && mv <= CANON_MAX_MOVE_BPS) LErr.markTerms
  let fc ← loadU64 mData MktOff.fundingCfg
  SolanaM.require (((fc >>> 32) &&& 0xFFFF) <= CANON_MAX_FUND_8H_BPS) LErr.markTerms

/-- v6: the canonical age bound of a leg set: seconds when any leg is Pyth, else slots (both ~60 s). -/
def canonMaxAge (anyPyth : Bool) : UInt64 := if anyPyth then CANON_MAX_AGE_SECS else CANON_MAX_AGE_SLOTS

/-- v6: EWMA terms: pass-through (`alpha = 0`), or `alpha ∈ [CANON_MIN_ALPHA_BPS, 10⁴]` with the outlier clamp off or
    `>= CANON_MIN_DEV_BPS` (refused `oracleTerms` otherwise). v9 (r5 #3): `ewmaTermsU` at the market's `mv`: alpha >= 5000 and a
    clamp with `alpha · maxDev >= mv · 10⁴` (THEOREM 21: the EWMA is never slower than Core's clamp). -/
def requireEwmaTerms (alpha maxDev mv : UInt64) : SolanaM Unit := do
  SolanaM.require (mv <= CANON_MAX_MOVE_BPS && ewmaTermsU alpha maxDev mv) LErr.oracleTerms

/-- v10 r7: the price the OracleAdapter cfg `aData` targets NOW, read from its live registered feed account(s) exactly as Toly's Crank
    does (`legSpot`: key, owner, Pyth format, pinned feed id, freshness, the cfg's confidence bound; base, or base / quote). Returns
    `(spot, rawBase)`. Shared by `Activate` (`checkAdapterOracle`) and `UnverifyMark`'s deviation rule (`handleUnverifyMark`). -/
@[noinline] def adapterSpot (aData : Ptr) (bFeed qFeed : AccountView) : SolanaM (UInt64 × UInt64) := do
  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let hasQuote := (flags &&& OracleAdapter.FLAG_HAS_QUOTE) != 0
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  let maxAge ← loadU64 aData OracleAdapter.AdpOff.maxFeedAge
  let maxConf ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  let (baseP, _) ← legSpot bFeed (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) bType ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) maxAge maxConf curSlot curTs
  let spot ← if hasQuote then do
      let (qP, _) ← legSpot qFeed (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
        (aData + OracleAdapter.AdpOff.quoteFeedId) qType ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) maxAge maxConf curSlot curTs
      let r ← mulDiv64 baseP POS_SCALE qP
      SolanaM.require (r > 0 && r <= MAX_PRICE) LErr.markOffFeed
      pure r
    else pure baseP
  pure (spot, baseP)

/-- v10 r7: the price a FeedRelay mode-1 cfg `rData` targets NOW: its (Pyth) source read with the relay's age / confidence terms. -/
@[noinline] def relaySpot (rData : Ptr) (src : AccountView) : SolanaM UInt64 := do
  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  let (spot, _) ← legSpot src (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner)
    (rData + FeedRelay.CfgOff.sourceFeedId) (← loadU8 rData FeedRelay.CfgOff.sourceType) true
    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs
  pure spot

/-! ### v10 r8 / r9: the distance rule's oracle reading, by class (council lean-launcher-r8 #1-#3, r9 #4)
    One reader per oracle class, then one dispatcher. The adapter class (`adapterClassRead`) does not use or depend on the relay class:
    a deployment without FeedRelay-funded markets sets `feedRelayProg = 0` at `InitLauncher`, so no class-1 record can exist
    (`LaunchMarket` refuses class 1, `badAdapter`) and `relayClassRead` is never reached. -/

/-- v10 r10 (council lean-launcher-r10 #1, owner decision PROD-009): one pinned leg (or relay source) read in its class (`printClassU`).
    Identity and format first, exactly as Toly's `parseOracleFeed` checks them (OracleAdapter.lean:410-432: key, owner, length, Pyth
    discriminator, verification level Full, pinned feed id): a forged or wrong account fails the transaction and never strips. Then the
    print, with no further failure: Toly's freshness test at `maxAge` (`tolyFreshU`, posted slot not ahead of the clock), the grace on the
    print's own publish time (`pastGraceU` at `graceAgeU maxAge`, r11: `maxAge + 120 s`), his price scaling and range (`pythScaleU`: a raw price <= 0, a price that
    scales to 0 or above `MAX_PRICE`, an exponent or confidence he refuses are a BAD print, not a revert) and the cfg's confidence bound
    (`confE6 <= priceE6 · maxConfBps / 10⁴`, inclusive). Returns `(class, price)`; the price is 0 on a bad print. -/
@[noinline] def legRead (feed : AccountView) (keyPtr ownerPtr fidPtr : Ptr) (ftype : UInt8) (pinned : Bool)
    (maxAge maxConfBps curSlot curTs : UInt64) : SolanaM (UInt8 × UInt64) := do
  -- every verified leg and relay source is a Pyth `PriceUpdateV2` (`checkOracleLeg` / `checkRelayOracle`: `notPinnable` otherwise)
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  SolanaM.require (← pubkeyEq (AccountView.keyPtr feed) keyPtr) OracleAdapter.OErr.feedMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr feed) ownerPtr) Err.illegalOwner
  let fData := AccountView.dataPtr feed
  SolanaM.require ((← AccountView.dataLen feed) >= OracleAdapter.PythOff.minSize) Err.accountDataTooSmall
  SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) OracleAdapter.OErr.badFeedFormat
  SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) OracleAdapter.OErr.badFeedFormat
  if pinned then
    SolanaM.require (← pubkeyEq (fData + OracleAdapter.PythOff.feedId) fidPtr) OracleAdapter.OErr.badFeedId
  let pubTime ← loadU64 fData OracleAdapter.PythOff.publishTime
  let (sOk, pg, cg) := pythScaleU (← loadU64 fData OracleAdapter.PythOff.price) (← loadU64 fData OracleAdapter.PythOff.conf)
    (← loadU32 fData OracleAdapter.PythOff.expo)
  let good := sOk && cg <= (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN)
  let fresh := tolyFreshU curTs pubTime maxAge && (← loadU64 fData OracleAdapter.PythOff.postedSlot) <= curSlot
  return (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge)) fresh good, if good then pg else 0)

/-- v10 r9 / r10: the OracleAdapter cfg `aData` read in its class: base, or base / quote (the worse leg class; r10, PROD-009: a ratio
    outside `(0, MAX_PRICE]` from two readable legs is a bad print inside the grace, `READ_GAP`, which Toly's Crank refuses, `invalidParams`
    OracleAdapter.lean:834). Same legs, pins and terms as `adapterSpot` (Activate). -/
@[noinline] def adapterRead (aData : Ptr) (bFeed qFeed : AccountView) : SolanaM (UInt8 × UInt64) := do
  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  let maxAge ← loadU64 aData OracleAdapter.AdpOff.maxFeedAge
  let maxConf ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  let (kb, baseP) ← legRead bFeed (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) bType ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) maxAge maxConf curSlot curTs
  if (flags &&& OracleAdapter.FLAG_HAS_QUOTE) == 0 then return (kb, baseP)
  let (kq, qP) ← legRead qFeed (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
    (aData + OracleAdapter.AdpOff.quoteFeedId) qType ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) maxAge maxConf curSlot curTs
  let k := worstU kb kq
  if k != READ_OK then return (k, 0)
  let r ← mulDiv64 baseP POS_SCALE qP
  if r == 0 || r > MAX_PRICE then return (READ_GAP, 0)
  return (READ_OK, r)

/-- v10 r9 / r10: a FeedRelay mode-1 cfg `rData` read in its class: its Pyth source with the relay's own age / confidence terms. A halted
    relay (the guardian's `halt` byte in the PINNED relay cfg: no crank lands, the mark is frozen) is unreadable; r10 (council r10 #1) reads
    the halt byte FIRST, so a halted relay strips whatever its source holds (the source account is not read). A halt is the guardian's act,
    not a print, so PROD-009's grace does not apply to it. -/
@[noinline] def relayRead (rData : Ptr) (src : AccountView) : SolanaM (UInt8 × UInt64) := do
  if (← loadU8 rData FeedRelay.CfgOff.halt) != 0 then return (READ_UNREADABLE, 0)
  let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
  legRead src (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner)
    (rData + FeedRelay.CfgOff.sourceFeedId) (← loadU8 rData FeedRelay.CfgOff.sourceType) true
    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs

/-- Adapter class (0): the pinned OracleAdapter cfg `oc` (owner, size) read in its class (`adapterRead`: base, or base / quote; key, owner,
    feed id, freshness, confidence as Toly's Crank reads them). `hasF1`: the quote leg's live account was supplied (required when the cfg
    has one). -/
@[noinline] def adapterClassRead (cData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) : SolanaM (UInt8 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oc) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
  SolanaM.require ((← AccountView.dataLen oc) >= OracleAdapter.AdpOff.size) LErr.badAdapter
  let ocData := AccountView.dataPtr oc
  -- a quote leg's account is required whenever the cfg has one (`adapterRead` reads it)
  SolanaM.require (hasF1 || ((← loadU8 ocData OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_HAS_QUOTE) == 0) Err.notEnoughAccountKeys
  adapterRead ocData f0 f1

/-- Relay class (1, FeedRelay mode 1): the pinned relay cfg `oc` (owner, size) read in its class (`relayRead`: its Pyth source with the
    relay's terms, unreadable while halted). The mark is measured against the SOURCE, not the relay's EWMA or its last pushed price, so a
    relay that holds its cranks while the source moves loses the label once the gap passes the band (council r8 veto). -/
@[noinline] def relayClassRead (cData : Ptr) (oc f0 : AccountView) : SolanaM (UInt8 × UInt64) := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oc) (cData + CfgOff.feedRelayProg)) LErr.badRelay
  SolanaM.require ((← AccountView.dataLen oc) == FeedRelay.CfgOff.size) LErr.badRelay
  relayRead (AccountView.dataPtr oc) f0

/-- v10 r8 / r9: the record's PINNED oracle cfg (`record.adapterCfg`, of the class pinned at launch) read now from its live leg accounts,
    with its reading class (`READ_OK` / `READ_GAP` / `READ_UNREADABLE`). A forged leg or another market's cfg is refused (key, owner and feed
    pins). Shared by `UnverifyMark` (Op 9) and `verifiedNow` (BufferTranche `InitTranche`). -/
@[noinline] def oracleReadNow (cData rData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) : SolanaM (UInt8 × UInt64) := do
  requireKeyEq (AccountView.keyPtr oc) (rData + RecOff.adapterCfg) LErr.badAdapter
  if (← loadU8 rData RecOff.oracleClass) == 1 then relayClassRead cData oc f0
  else adapterClassRead cData oc f0 f1 hasF1

/-- v10 r12 (council lean-launcher-r12 #1): the recorded oracle authority: `mkt.oracleAuth == PDA[tag, record.adapterCfg, record.oracleBump]`
    under the class's pinned program (adapter: "orac" under `cfg.oracleAdapterProg`; relay: "frly" under `cfg.feedRelayProg`), the PDA
    `Activate` verified and recorded. -/
@[noinline] def oracleAuthBound (cData rData mData : Ptr) : SolanaM Bool := do
  let bump ← loadU8 rData RecOff.oracleBump
  if (← loadU8 rData RecOff.oracleClass) == 1 then
    pda3Eq FeedRelay.TAG_FRLY (rData + RecOff.adapterCfg) bump (cData + CfgOff.feedRelayProg) (mData + MktOff.oracleAuth)
  else
    pda3Eq OracleAdapter.TAG_ORAC_AUTH (rData + RecOff.adapterCfg) bump (cData + CfgOff.oracleAdapterProg) (mData + MktOff.oracleAuth)

/-- v10 r12: the instance conjuncts of `identityU` on a Core market's data (`dx`, `mi`, `oa`); `ex` is the caller's. -/
@[noinline] def instanceBound (cData rData mData : Ptr) : SolanaM Bool := do
  let dx ← pubkeyEq (mData + MktOff.dex) (cData + CfgOff.dex)
  let mi := (← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)
  let oa ← oracleAuthBound cData rData mData
  return identityU true dx mi oa

/-- v10 r12 (council lean-launcher-r12 #1, veto): `identityU` of the account at `record.market` (the caller pins its key): it exists as a
    Core market (`ex`: owner `cfg.percProg`, size, magic; a closed, re-assigned or foreign account is false, never a revert) and its
    instance fields are the recorded ones (`instanceBound`). -/
@[noinline] def marketBound (cData rData : Ptr) (mkt : AccountView) : SolanaM Bool := do
  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return false
  if (← AccountView.dataLen mkt) != MktOff.size then return false
  let mData := AccountView.dataPtr mkt
  if (← loadU32 mData MktOff.magic) != MAGIC_MARKET then return false
  instanceBound cData rData mData

/-- v10 r8 (council lean-launcher-r8 #3; r9): the whole `verified` rule NOW, for a program that reads a launcher record and must not
    trust its byte alone (BufferTranche `InitTranche`): `verifiedRuleU`: the Core market is live (`markLiveU`: ACTIVE, mark age within the
    class limit, below the ceiling, headroom) AND the pinned oracle is readable now (`READ_OK`: at the canonical `maxAge`; a gap or an
    unreadable price is false, fail closed) AND the mark is inside the band (`markBandU`) against that price. THEOREM 34: what it admits,
    Op 9 cannot strip. `lProg` is the launcher program id (pinned by the caller), `lcfg` the record's launcher cfg (checked: owner, size,
    magic, version, the record's cfg). The caller passes every account through `requireNonDup`. Refuses (fails the transaction) on a wrong
    account. Registry retirement of a leg is enforced through `Unverify` (Op 7), not here. v10 r12 (council r12 #1): false unless the
    market data is the instance the label was granted to (`instanceBound`: `cfg.dex`, `record.marketId`, the recorded `oracleAuth` PDA;
    THEOREM 40c); the caller pins the market's key (`record.market`), owner, size and magic (BufferTranche `InitTranche` does). -/
@[noinline] def verifiedNow (lProg : Ptr) (lcfg : AccountView) (rData mData : Ptr) (oc f0 f1 : AccountView) (hasF1 : Bool) :
    SolanaM Bool := do
  checkCfg lcfg lProg
  requireKeyEq (rData + RecOff.cfg) (AccountView.keyPtr lcfg) LErr.cfgMismatch
  -- v10 r12 (council r12 #1): the label's identity (dex, marketId, oracleAuth as Activate recorded it); false on any mismatch
  if !(← instanceBound (AccountView.dataPtr lcfg) rData mData) then return false
  let p ← loadU64 mData MktOff.markPrice
  let age := markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot)
  let lim := markAgeLimitU (← loadU8 rData RecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness)
  let live := markLiveU (← loadU8 mData MktOff.status) p (← loadU64 mData MktOff.maxMoveBps) age lim
  if !live then return false
  let (k, spot) ← oracleReadNow (AccountView.dataPtr lcfg) rData oc f0 f1 hasF1
  return verifiedRuleU live k p spot

/-- Toly OracleAdapter class (0). Bound to THIS market and Core, `mkt.oracleAuth == PDA["orac", adp, pdaBump]`, and
    (v6, council r2 #1) every term that decides the mark is canonical:
    - base leg and, with `FLAG_HAS_QUOTE`, the quote leg pass `checkOracleLeg` (Crank prices `base / quote`, OA:823-835);
    - `maxFeedAge <= canonMaxAge`, `maxConfBps <= CANON_MAX_CONF_BPS` (v10, r6 #2: `maxFeedAge == canonMaxAge`,
      `maxConfBps >= CANON_MIN_CONF_BPS`);
    - no Hybrid After-Hours (it carries the stored EWMA, which the creator seeds at InitAdapter, while the feed is stale);
    - EWMA terms canonical (v6 also required `ewmaPrice == 0`; v8 replaced that with `checkMarkSynced`; v9: the EWMA is unseeded or
      within half a Core step of the live raw base, so a creator-chosen `initEwma` (OA:623, :631) cannot stand off the feed; a
      re-activation is [Crank, Activate] in one tx).
    - v8 (council r4 #1): the Core mark is within one clamp step of the price Crank targets now (`checkMarkSynced`).
    - v7: each leg is a live registry entry (`checkOracleLeg`: registry `g`, entry `bIdx` / `qIdx`, live accounts `bFeed` /
      `qFeed`), and `fundingBpsPerStep <= CANON_MAX_FUND_STEP_BPS`. -/
@[noinline] def checkAdapterOracle (cData g : Ptr) (adp mkt : AccountView) (mData : Ptr) (bIdx qIdx : UInt64)
    (bFeed qFeed : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
  SolanaM.require ((← AccountView.dataLen adp) >= OracleAdapter.AdpOff.size) LErr.badAdapter
  let aData := AccountView.dataPtr adp
  SolanaM.require ((← loadU32 aData OracleAdapter.AdpOff.magic) == OracleAdapter.MAGIC_ADAPTER) LErr.badAdapter
  requireKeyEq (aData + OracleAdapter.AdpOff.market) (AccountView.keyPtr mkt) LErr.badAdapter
  requireKeyEq (aData + OracleAdapter.AdpOff.percProg) (cData + CfgOff.percProg) LErr.badAdapter
  verifyPda3 OracleAdapter.TAG_ORAC_AUTH (AccountView.keyPtr adp)
    (← loadU8 aData OracleAdapter.AdpOff.pdaBump) (cData + CfgOff.oracleAdapterProg)
    (mData + MktOff.oracleAuth) LErr.badAdapter
  let flags ← loadU8 aData OracleAdapter.AdpOff.flags
  let bType ← loadU8 aData OracleAdapter.AdpOff.feedType
  checkOracleLeg cData g bIdx bType (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
    (aData + OracleAdapter.AdpOff.feedId) ((flags &&& OracleAdapter.FLAG_PIN_FID) != 0) bFeed
  let hasQuote := (flags &&& OracleAdapter.FLAG_HAS_QUOTE) != 0
  let qType ← loadU8 aData OracleAdapter.AdpOff.quoteFeedType
  if hasQuote then
    checkOracleLeg cData g qIdx qType (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
      (aData + OracleAdapter.AdpOff.quoteFeedId) ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) qFeed
  let anyPyth := bType == OracleAdapter.FEED_PYTH_V2 || (hasQuote && qType == OracleAdapter.FEED_PYTH_V2)
  -- v10 (r6 #2): two-sided terms: the age bound is the canonical one, the confidence bound at least CANON_MIN_CONF_BPS (a creator's
  -- tighter bound would let Activate pass on a tight print and then refuse every wider one, freezing the mark)
  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) == canonMaxAge anyPyth) LErr.oracleTerms
  let mcb ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  SolanaM.require (mcb >= CANON_MIN_CONF_BPS && mcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  SolanaM.require ((flags &&& OracleAdapter.FLAG_HYBRID_AH) == 0) LErr.oracleTerms
  let alpha ← loadU64 aData OracleAdapter.AdpOff.ewmaAlphaBps
  requireEwmaTerms alpha (← loadU64 aData OracleAdapter.AdpOff.ewmaMaxDevBps) (← loadU64 mData MktOff.maxMoveBps)
  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.fundingBpsPerStep) <= CANON_MAX_FUND_STEP_BPS) LErr.markTerms
  -- v8 (r4 #1, veto): the mark (and a seeded EWMA) agree with the registered feed now; the spot is what Crank targets
  -- (OA:783-835: base, or base / quote, each fresh and within maxConfBps)
  let (curSlot, _) ← OracleAdapter.getClockSlotAndTs
  let (spot, baseP) ← adapterSpot aData bFeed qFeed
  let ewma ← loadU64 aData OracleAdapter.AdpOff.ewmaPrice
  checkMarkSynced mData spot (if alpha > 0 then ewma else 0) baseP curSlot (markAgeLimitU 0 0)

/-- FeedRelay class (1): the market's `oracleAuth` is the PDA of a FeedRelay mode-1 cfg (FeedRelay.lean).
    The relay cfg must be owned by the pinned FeedRelay program, bound to THIS market instance and
    this Core, guarded by the protocol key (`protocolOwner`; production: Squads vault), its source owner
    on the allowlist, and `mkt.oracleAuth == PDA["frly", relayCfg, pdaBump]` under the relay program.
    v6 (FeedRelay r1 #3): its birth terms are canonical: source Pyth V2 (feed id pinned) or Switchboard,
    `maxSourceAge <= canonMaxAge`, `maxConfBps <= CANON_MAX_CONF_BPS`, EWMA terms canonical (the relay seeds its EWMA
    from the first live source, never from init data), `multBps ∈ [CANON_MIN_MULT_BPS, CANON_MAX_MULT_BPS]`, and
    `minFundDt ∈ [CANON_MIN_FUND_DT, CANON_MAX_FUND_DT]` and (v7, r3 #9) `2 · minFundDt <= mkt.maxStaleness`, FeedRelay's own
    bound (FeedRelay InitRelay refuses `minFundDt > maxStaleness / 2`), so a flat-price crank is always possible before Core's
    permissionless Op 14 wind-down (SimpleOps.lean:271-284).
    v7 (council r3 #1): the relay's source account is a live registry entry (`legState`, entry `sIdx`, live account `src`).
    v8 (council r4): a Pyth source only (#2), and the mark agrees with the source now (`checkMarkSynced`, #1). -/
@[noinline] def checkRelayOracle (cData g : Ptr) (relay mkt : AccountView) (mData : Ptr) (marketId sIdx : UInt64)
    (src : AccountView) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr relay) (cData + CfgOff.feedRelayProg)) LErr.badRelay
  SolanaM.require ((← AccountView.dataLen relay) == FeedRelay.CfgOff.size) LErr.badRelay
  let rData := AccountView.dataPtr relay
  SolanaM.require ((← loadU32 rData FeedRelay.CfgOff.magic) == FeedRelay.MAGIC_FRLY) LErr.badRelay
  -- v10 r10 (FeedRelay lane fix6 hand-off, council lean-feedrelay-r6 #5): only the relay's current cfg version; the relay refuses an older
  -- cfg on every Push and Crank (RErr.cfgMismatch 968), so a market verified on it would freeze
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelay
  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.mode) == 1) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) LErr.badRelay
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.marketId) == marketId) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.percProg) (cData + CfgOff.percProg) LErr.badRelay
  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (cData + CfgOff.protocolOwner) LErr.badRelay
  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rData FeedRelay.CfgOff.pdaBump)
    (cData + CfgOff.feedRelayProg) (mData + MktOff.oracleAuth) LErr.badRelay
  requireAllowedOwner cData (rData + FeedRelay.CfgOff.sourceOwner)
  let sType ← loadU8 rData FeedRelay.CfgOff.sourceType
  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2 || sType == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  -- v8 (r4 #2): a Pyth push source only
  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  SolanaM.require (!(← keyIsZero (rData + FeedRelay.CfgOff.sourceFeedId))) LErr.feedNotPinned
  SolanaM.require ((← legState g sIdx (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner) sType
    (rData + FeedRelay.CfgOff.sourceFeedId) src) == 0) LErr.feedNotRegistered
  let age ← loadU64 rData FeedRelay.CfgOff.maxSourceAge
  -- v10 (r6 #2, relay sibling): two-sided terms, as the adapter class
  SolanaM.require (age == canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms
  let rcb ← loadU64 rData FeedRelay.CfgOff.maxConfBps
  SolanaM.require (rcb >= CANON_MIN_CONF_BPS && rcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  requireEwmaTerms (← loadU64 rData FeedRelay.CfgOff.ewmaAlphaBps) (← loadU64 rData FeedRelay.CfgOff.ewmaMaxDevBps)
    (← loadU64 mData MktOff.maxMoveBps)
  let mult ← loadU64 rData FeedRelay.CfgOff.multBps
  SolanaM.require (mult >= CANON_MIN_MULT_BPS && mult <= CANON_MAX_MULT_BPS) LErr.oracleTerms
  let fdt ← loadU64 rData FeedRelay.CfgOff.minFundDt
  SolanaM.require (fdt >= CANON_MIN_FUND_DT && fdt <= CANON_MAX_FUND_DT) LErr.oracleTerms
  SolanaM.require (fdt * 2 <= (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms
  -- v8 (r4 #1, veto): the mark (and a seeded relay EWMA) agree with the registered source now (FeedRelay Crank targets the
  -- smoothed source, read by Toly's parser with the relay's age / confidence terms)
  let (curSlot, _) ← OracleAdapter.getClockSlotAndTs
  let spot ← relaySpot rData src
  -- v10 r7: no EWMA clause for the relay class: a relay cfg has no `initEwma` (InitRelay never writes `ewmaPrice`; only its Crank does,
  -- FeedRelay.lean:2876-2890 at 9411878f), so its EWMA cannot be a creator's seed. Distance to the source is bounded by `markBandU` (Op 9) instead.
  checkMarkSynced mData spot 0 spot curSlot
    (markAgeLimitU 1 (← loadU64 mData MktOff.maxStaleness))

/-- Op 3 (`Activate`): permissionless; marks a launched market `verified` once its two
    remaining birth roles are Toly's companions, bound to THIS market:
    - `mkt.oracleAuth == PDA_OA(["orac", adapterCfg, pdaBump])` of the pinned OracleAdapter,
      the adapter is bound to `(percProg, mkt)` and (v6) its whole price path is canonical (`checkAdapterOracle`),
      or the pinned FeedRelay mode-1 cfg with canonical terms (`checkRelayOracle`);
    - `mkt.bufferAuth` is an initialized InsuranceModule buffer pool (`poolKind = 1`) of this
      market instance with the launcher's cooldown/delay (IM wrote it, so its PDA is runtime-checked).
    v7 (council r3): every price leg is a live entry of the cfg's FeedRegistry with an unchanged controller, and the Core mark
    terms are canonical (`checkMarkTerms`).
    v8 (council r4): every leg is a Pyth push feed, and the Core mark is within one clamp step of the price the oracle cfg targets
    from those legs NOW (`checkMarkSynced`). Honest flow: InitAdapter, Crank (an empty market fast-snaps to the feed), Activate,
    in one transaction. Works again after `Unverify` once the legs are live (`RefreshFeed`) and a smoothing oracle's EWMA is
    within half a Core step of the feed (crank, then Activate in the same transaction).
    v9 (council r5): the Core market is ACTIVE (`mktNotActive` 1133), Core's halved clamp step is nonzero at the mark and the feed
    (`markResolution` 1132), a seeded EWMA is within half a Core step of the raw feed, and EWMA terms meet `ewmaTermsU`.
    v10 (council r6): every clause of `markLiveU` (THEOREM 23): resolution headroom at the mark and the feed (1132), both at most
    `CANON_MAX_MARK` (`markHeadroom` 1134), the mark updated within its class limit `markAgeLimitU` (`markStale` 1135); two-sided oracle
    terms (age = 60 s, conf in [50, 200] bps); a seeded EWMA also within the feed's confidence.
    Accounts (7 or 8): `0. cfg`, `1. mrec (W)`, `2. mkt`, `3. adapterCfg`, `4. bufPool`, v7: `5. registry`, `6. baseFeed`
    (the adapter's feed account, or the relay's source account), `7. quoteFeed` (only for an adapter with a quote leg).
    Ix data (3 B): `[3, baseIdx:u8, quoteIdx:u8]` (registry entry indexes). -/
def handleActivate (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 7 && ix.len >= 3) Err.notEnoughAccountKeys
  let mrec    ← AccountView.nextCursor cfg
  let mkt     ← AccountView.nextCursor mrec
  let adp     ← AccountView.nextCursor mkt
  let bufPool ← AccountView.nextCursor adp
  let reg     ← AccountView.nextCursor bufPool
  let bFeed   ← AccountView.nextCursor reg
  -- the quote leg's live account follows when present; otherwise `bFeed` stands in (never read)
  let qFeed   ← if n >= 8 then AccountView.nextCursor bFeed else pure bFeed
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup adp; requireNonDup bufPool
  requireNonDup reg; requireNonDup bFeed; requireNonDup qFeed
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) == 0) LErr.alreadyActive
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch
  -- v9 (r5 #6): only a live Core market (Core's UpdateOracle needs ACTIVE too, SimpleOps.lean:186)
  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) LErr.mktNotActive

  -- Oracle: the cfg pinned at launch (F5), of the class pinned at launch: Toly's OracleAdapter (0) or a
  -- FeedRelay mode-1 cfg (1). Both: bound to THIS market, allowed source owner.
  requireKeyEq (AccountView.keyPtr adp) (rData + RecOff.adapterCfg) LErr.badAdapter
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let bIdx := (← loadU8 ix.ptr 1).toUInt64
  let qIdx := (← loadU8 ix.ptr 2).toUInt64
  let isRelay := (← loadU8 rData RecOff.oracleClass) == 1
  -- v7 (r3 #3): the Core mark terms the creator chose at launch are canonical (v8: checked first; the mark check uses maxMoveBps)
  checkMarkTerms mData
  -- v10 r12 (self-attack A5): LaunchMarket's adapter-class floor (maxStaleness >= 316) also at Activate, so a market launched by an older
  -- ELF with adapter ms 300-315 cannot be (re-)activated under r12 (council r12 #4 stays closed for every label r12 grants)
  SolanaM.require (launchStaleOkU (← loadU8 rData RecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness)) LErr.markTerms
  if isRelay then
    checkRelayOracle cData g adp mkt mData marketId bIdx bFeed
  else
    checkAdapterOracle cData g adp mkt mData bIdx qIdx bFeed qFeed

  -- Buffer: the initialized IM buffer pool of this market instance.
  requireKeyEq (AccountView.keyPtr bufPool) (mData + MktOff.bufferAuth) LErr.badBufferAuth
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr bufPool) (cData + CfgOff.insModuleProg)) LErr.badBufferAuth
  SolanaM.require ((← AccountView.dataLen bufPool) == InsuranceModule.InsPoolOff.size) LErr.badBufferAuth
  let pData := AccountView.dataPtr bufPool
  SolanaM.require ((← loadU32 pData InsuranceModule.InsPoolOff.magic) == InsuranceModule.MAGIC_INS_POOL) LErr.badBufferAuth
  SolanaM.require ((← loadU8 pData InsuranceModule.InsPoolOff.poolKind) == 1) LErr.badBufferAuth
  requireKeyEq (pData + InsuranceModule.InsPoolOff.market) (AccountView.keyPtr mkt) LErr.badBufferAuth
  SolanaM.require ((← loadU64 pData InsuranceModule.InsPoolOff.marketId) == marketId) LErr.badBufferAuth

  -- v10 r12 (council r12 #1): record the oracle authority's bump the oracle check just verified (`mkt.oracleAuth == PDA[tag, adp, bump]`),
  -- so Op 9 / verifiedNow / the client can bind the label to it (`oracleAuthBound`)
  storeU8 rData RecOff.oracleBump (← loadU8 (AccountView.dataPtr adp)
    (if isRelay then FeedRelay.CfgOff.pdaBump else OracleAdapter.AdpOff.pdaBump))
  -- v10 r12 (self-attack SA-1): grant only to an instance Op 9 / verifiedNow would keep: the SAME `instanceBound` (dex, marketId,
  -- oracleAuth = PDA[tag, adp, the bump just recorded]); a market re-created on a fresh dex numbered up to the recorded marketId is refused
  SolanaM.require (← instanceBound cData rData mData) LErr.mktMismatch
  storeU8 rData RecOff.verified (if isRelay then 2 else 1) -- 1 = OracleAdapter class, 2 = FeedRelay class (v4)
  log64 EVT_ACTIVATE marketId 0 0 0

/-- Op 4 (`BindVault`): one-shot, signed by the cfg's `protocolOwner` (v5, F1). Pins the Core portfolio of a
    Toly `PercolatorVault` as the LP-share destination of a launched market. The vault must be owned by the
    pinned vault program, bound to the same Core program and Dex, list this market's `marketId` in
    its immutable `allowedMarkets` (PV:103, :469), and `lpPfl` must be its `vaultPortfolio` (PV:96).
    v5 terms (F1/F4): public (`depositCap == 0`, PV:99) and `lockupSlots >= cfg.minLpLockup` (PV:98; enforced by
    Toly's `WithdrawVault`, PV:1392-1393). v6: it has live LP shares (`totalShares > DEAD_PV_SHARES`, r2 #2), and the
    LP bucket held before the bind drips into it over `cfg.lpDripSlots` from the bind slot (r2 #4).
    v7 (council r3 #4): `6. seedReceipt` is a VaultReceipt of this vault holding every share but the 1,000 dead ones
    (`shares + DEAD_PV_SHARES == totalShares`). Toly's first deposit locks `navDep + 1000` dead shares (PV:139-149, :1312-1316)
    and no later step creates unowned shares, so this proves the dead count is exactly 1,000 and `totalShares > DEAD_PV_SHARES`
    (Distribute's live test) means a live LP exists; a vault seeded after a donation can never be bound.
    Accounts (7): `0. cfg`, `1. mrec (W)`, `2. mkt`, `3. pvVault`, `4. lpPfl`, `5. protocolOwner (S)`, `6. seedReceipt`.
    Ix data: `[4]`. -/
def handleBindVault (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mrec  ← AccountView.nextCursor cfg
  let mkt   ← AccountView.nextCursor mrec
  let pv    ← AccountView.nextCursor mkt
  let lpPfl ← AccountView.nextCursor pv
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let binder ← AccountView.nextCursor lpPfl
  let seedRec ← AccountView.nextCursor binder
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt; requireNonDup pv; requireNonDup lpPfl
  requireNonDup binder; requireNonDup seedRec
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  -- F1: only the protocol (cfg.protocolOwner; production: a Squads vault) chooses the LP vault.
  SolanaM.require (← AccountView.isSigner binder) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr binder) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  SolanaM.require (← keyIsZero (rData + RecOff.lpPortfolio)) LErr.vaultAlreadyBound
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let marketId ← loadU64 mData MktOff.marketId
  SolanaM.require (marketId == (← loadU64 rData RecOff.marketId)) LErr.mktMismatch

  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pv) (cData + CfgOff.vaultProg)) LErr.badVault
  SolanaM.require ((← AccountView.dataLen pv) == PercolatorVault.PvOff.size) LErr.badVault
  let vData := AccountView.dataPtr pv
  SolanaM.require ((← loadU32 vData PercolatorVault.PvOff.magic) == PercolatorVault.MAGIC_PVAULT) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.percProg) (cData + CfgOff.percProg) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.dex) (cData + CfgOff.dex) LErr.badVault
  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) (AccountView.keyPtr lpPfl) LErr.badVault
  -- F1/F4 vault terms: public, and deposits locked for at least `minLpLockup` slots.
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.depositCap) == 0) LErr.badVault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.lockupSlots) >= (← loadU64 cData CfgOff.minLpLockup)) LErr.badVault
  let cnt := (← loadU8 vData PercolatorVault.PvOff.allowedCount).toUInt64
  let a := vData + PercolatorVault.PvOff.allowedMarkets
  let h0 ← if cnt > 0 then pure ((← loadU64 a 0)  == marketId) else pure false
  let h1 ← if cnt > 1 then pure ((← loadU64 a 8)  == marketId) else pure false
  let h2 ← if cnt > 2 then pure ((← loadU64 a 16) == marketId) else pure false
  let h3 ← if cnt > 3 then pure ((← loadU64 a 24) == marketId) else pure false
  let h4 ← if cnt > 4 then pure ((← loadU64 a 32) == marketId) else pure false
  let h5 ← if cnt > 5 then pure ((← loadU64 a 40) == marketId) else pure false
  let h6 ← if cnt > 6 then pure ((← loadU64 a 48) == marketId) else pure false
  let h7 ← if cnt > 7 then pure ((← loadU64 a 56) == marketId) else pure false
  SolanaM.require (h0 || h1 || h2 || h3 || h4 || h5 || h6 || h7) LErr.badVault
  -- v6 (r2 #2): a live LP exists (the protocol seeds the vault before binding), so the LP bucket never drips into dead shares.
  -- v8 (r4 #5): at least LP_MIN_LIVE_SHARES live shares (dead shares then hold under 1% of the vault).
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.totalShares) >=
    PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES) LErr.vaultEmpty
  -- v7 (r3 #4): the dead shares are exactly DEAD_PV_SHARES (one receipt of this vault holds all the others)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr seedRec) (cData + CfgOff.vaultProg)) LErr.deadShares
  SolanaM.require ((← AccountView.dataLen seedRec) == PercolatorVault.PvRecOff.size) LErr.deadShares
  let sData := AccountView.dataPtr seedRec
  SolanaM.require ((← loadU32 sData PercolatorVault.PvRecOff.magic) == PercolatorVault.MAGIC_PVREC) LErr.deadShares
  requireKeyEq (sData + PercolatorVault.PvRecOff.vault) (AccountView.keyPtr pv) LErr.deadShares
  let owned ← checkedAdd64 (← loadU64 sData PercolatorVault.PvRecOff.shares) PercolatorVault.DEAD_PV_SHARES
  SolanaM.require (owned == (← loadU64 vData PercolatorVault.PvOff.totalShares)) LErr.deadShares

  pubkeyCopy (rData + RecOff.lpPortfolio) (AccountView.keyPtr lpPfl)
  -- v6 (r2 #4): the held LP bucket drips from the bind on (one Distribute right after the bind pays ~nothing of it).
  storeU64 rData RecOff.lastLpSlot (← getSlot)
  log64 EVT_BIND_VAULT marketId 0 0 0

/-- Op 5 (`RegisterFeed`, v7): `protocolOwner` adds one exact feed ACCOUNT to the cfg's FeedRegistry (council r3 #1, #2).
    The account must be owned by an allowlisted program, have the format of its type, and not be listed yet:
    - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard, its feed_id]` under `cfg.pythPushProg`
      (`verifyPushPda`); entry keeps the feed id and shard;
    - Chainlink: a store `Transmissions` v2 feed; the entry snapshots its owner and writer;
    - Switchboard: a `PullFeedAccountData`; the entry snapshots its authority and feed_hash.
    v8 (council r4 #2): only Pyth is accepted (`notPinnable` 1131 for Chainlink / Switchboard). The v7 claim that `Unverify`
    withdraws `verified` when a Chainlink / Switchboard controller changes did not hold: a Chainlink store-owned feed's authority is
    the store owner (transferable with no feed byte changing), its owner can swap the writer, post and restore it in one
    transaction, and a Switchboard feed's queue and config are not in the snapshot. The Chainlink / Switchboard branches below stay
    for a later controller model but cannot be reached. Accounts (4): `0. cfg`, `1. registry (W)`, `2. protocolOwner (S)`, `3. feed`.
    Ix data (5 B): `[5, feedType:u8, shard:u16 LE, pdaBump:u8]` (shard and bump only for Pyth). -/
def handleRegisterFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 5) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  let feed  ← AccountView.nextCursor owner
  requireNonDup cfg; requireNonDup reg; requireNonDup owner; requireNonDup feed
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let count ← loadU64 g RegOff.count
  SolanaM.require (count < REG_MAX) LErr.badRegistry
  regDupLoop g (AccountView.keyPtr feed) count 0
  let ftype ← loadU8 ix.ptr 1
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
  -- v8 (council r4 #2): Chainlink / Switchboard cannot be registered (their price controller is not pinned by account bytes)
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData (AccountView.ownerPtr feed)
  let e := g + RegOff.entries + count * EntOff.size
  zeroWords e 0 (EntOff.size >>> 3)
  pubkeyCopy (e + EntOff.feedAccount) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) LErr.badRegistry
    SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) LErr.badRegistry
    let fid := fData + OracleAdapter.PythOff.feedId
    SolanaM.require (!(← keyIsZero fid)) LErr.badRegistry
    SolanaM.require (!(← keyIsZero (cData + CfgOff.pythPushProg))) LErr.notPushFeed
    let shard ← loadU16 ix.ptr 2
    verifyPushPda shard fid (← loadU8 ix.ptr 4) (cData + CfgOff.pythPushProg) (AccountView.keyPtr feed)
    pubkeyCopy (e + EntOff.feedId) fid
    storeU16 e EntOff.shard shard
  else if ftype == OracleAdapter.FEED_CHAINLINK then
    SolanaM.require (dLen >= OracleAdapter.ChainlinkOff.headerTotal + OracleAdapter.ChainlinkOff.entrySize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_CHAINLINK) LErr.badRegistry
    SolanaM.require ((← loadU8 fData OracleAdapter.ChainlinkOff.version) == 2) LErr.badRegistry
    pubkeyCopy (e + EntOff.ctl1) (fData + CL_OWNER)
    pubkeyCopy (e + EntOff.ctl2) (fData + CL_WRITER)
  else
    SolanaM.require (dLen >= OracleAdapter.SwitchboardOff.minSize) LErr.badRegistry
    SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_SWITCHBOARD) LErr.badRegistry
    pubkeyCopy (e + EntOff.ctl1) (fData + SB_AUTHORITY)
    pubkeyCopy (e + EntOff.ctl2) (fData + SB_FEEDHASH)
  storeU8  e EntOff.feedType ftype
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getSlot)
  storeU64 g RegOff.count (count + 1)
  log64 EVT_REGISTER count ftype.toUInt64 0 0

/-- Op 6 (`RetireFeed`, v7): `protocolOwner` retires registry entry `idx` (v8: `RefreshFeed` can revive it in place; it can never
    be registered a second time, `regDupLoop`). New `Activate`s refuse it, and `Unverify` withdraws `verified` from every market that uses it.
    Accounts (3): `0. cfg`, `1. registry (W)`, `2. protocolOwner (S)`. Ix data (2 B): `[6, idx:u8]`. -/
def handleRetireFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  requireNonDup cfg; requireNonDup reg; requireNonDup owner
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  SolanaM.require ((← loadU8 e EntOff.status) == 1) LErr.badRegistry
  storeU8 e EntOff.status 2
  log64 EVT_RETIRE idx 0 0 0

/-- Op 7 (`Unverify`, v7, permissionless): clears `record.verified` once a price leg of the market's pinned oracle cfg is no
    longer a live, unchanged registry entry (entry retired, or the feed's controller / owner / format changed: `legState` 1).
    Refused `stillValid` when every passed leg is still valid. A later `Activate` re-checks everything.
    Accounts (5 or 6): `0. cfg`, `1. mrec (W)`, `2. oracleCfg` (record.adapterCfg), `3. registry`, `4. leg0` (adapter base feed or
    relay source), `5. leg1` (adapter quote feed, only to test the quote leg). Ix data (3 B): `[7, idx0:u8, idx1:u8]`. -/
def handleUnverify (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 3) Err.invalidInstructionData
  let mrec ← AccountView.nextCursor cfg
  let adp  ← AccountView.nextCursor mrec
  let reg  ← AccountView.nextCursor adp
  let f0   ← AccountView.nextCursor reg
  let f1   ← if n >= 6 then AccountView.nextCursor f0 else pure f0
  requireNonDup cfg; requireNonDup mrec; requireNonDup adp; requireNonDup reg; requireNonDup f0; requireNonDup f1
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) != 0) LErr.stillValid
  requireKeyEq (AccountView.keyPtr adp) (rData + RecOff.adapterCfg) LErr.badAdapter
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let i0 := (← loadU8 ix.ptr 1).toUInt64
  let i1 := (← loadU8 ix.ptr 2).toUInt64
  let aData := AccountView.dataPtr adp
  let bad ← if (← loadU8 rData RecOff.oracleClass) == 1 then do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.feedRelayProg)) LErr.badRelay
      SolanaM.require ((← AccountView.dataLen adp) == FeedRelay.CfgOff.size) LErr.badRelay
      legState g i0 (aData + FeedRelay.CfgOff.sourceAccount) (aData + FeedRelay.CfgOff.sourceOwner)
        (← loadU8 aData FeedRelay.CfgOff.sourceType) (aData + FeedRelay.CfgOff.sourceFeedId) f0
    else do
      SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) (cData + CfgOff.oracleAdapterProg)) LErr.badAdapter
      SolanaM.require ((← AccountView.dataLen adp) >= OracleAdapter.AdpOff.size) LErr.badAdapter
      let s0 ← legState g i0 (aData + OracleAdapter.AdpOff.feedAccount) (aData + OracleAdapter.AdpOff.feedOwner)
        (← loadU8 aData OracleAdapter.AdpOff.feedType) (aData + OracleAdapter.AdpOff.feedId) f0
      if s0 != 0 then pure s0
      else if n >= 6 && ((← loadU8 aData OracleAdapter.AdpOff.flags) &&& OracleAdapter.FLAG_HAS_QUOTE) != 0 then
        legState g i1 (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
          (← loadU8 aData OracleAdapter.AdpOff.quoteFeedType) (aData + OracleAdapter.AdpOff.quoteFeedId) f1
      else pure 0
  SolanaM.require (bad != 0) LErr.stillValid
  storeU8 rData RecOff.verified 0
  log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) i0 i1 0

/-- Op 9 (`UnverifyMark`, v9, permissionless; council r5 #1): clears `record.verified` once the market's Core state no longer meets
    `Activate`'s state rules: Core's halved clamp step at the mark is 0 (`resolvedU` false: with OI open the mark would freeze), or
    the Core market is not ACTIVE. Refused `stillValid` while both hold. A later `Activate` re-checks everything.
    v10 (council r6 root): the rule is `markLiveU`, symptom first: also once the mark has not been updated for more than
    its class limit (v10: `markAgeLimitU`; r11: `unverifyAgeLimitU`, adapter 316, relay holdDt + 316; THEOREM 24: any refused crank, whatever its cause), once the mark is above `CANON_MAX_MARK`
    (THEOREM 25: before the MAX_PRICE ceiling), and once it loses resolution headroom (THEOREM 22: while it still moves).
    v10 r7 (council lean-launcher-r7 #2, #3): the DEVIATION rule, for a mark that still moves but is far from the feed, in the extended form
    (the oracle's cfg and live feed account(s) appended). v10 r8 (council lean-launcher-r8 #1, #2): the rule is the DISTANCE band
    `markBandU`: Op 9 clears `verified` once the mark is more than 2% (`CANON_MAX_MARK_DEV_BPS`) of the source price from the price the pinned
    oracle reads now (`oracleReadNow`; relay class: its Pyth source), for every `maxMoveBps` (THEOREM 29; THEOREM 30: `Activate` never grants
    a label this rule could clear). The feed is read exactly as Activate / Crank read it (`adapterSpot` / `relaySpot`: pinned key, owner,
    feed id, freshness, confidence), so a stranger cannot strip a label with a forged feed. v10 r9 (council lean-launcher-r9 #4, owner
    decision): the decision is `unverifyDecideU` on the reading class (`oracleReadNow`): a GENUINELY unreadable price strips (older than
    `graceAgeU maxAge` = 120 s (r11: 180 s), confidence wider than the bound, a ratio outside `(0, MAX_PRICE]`, a halted relay; THEOREM 31), a plain gap
    (60-120 s) keeps (THEOREM 32), a readable price strips exactly outside the band (THEOREM 33); a forged or wrong leg still fails the
    transaction. A relay mark held while its source moves is cleared once 2% behind, long before Op 9's relay age limit (holdDt + 316).
    v10 r12 (council lean-launcher-r12 #1, veto): FIRST the label's identity (`marketBound`, `identityU`): the account at `record.market`
    exists as a Core market (owner, size, magic), on `cfg.dex`, with `record.marketId`, and its `oracleAuth` is the PDA `Activate` recorded
    (`record.oracleBump`). Any mismatch strips at once, in either form, without reading the oracle (event `(marketId, 252, 0, 0)`;
    THEOREM 40a); a closed account no longer reverts (r11: `illegalOwner`). With the identity intact the decision is r11's (THEOREM 40b).
    Accounts: 3 = `0. cfg`, `1. mrec (W)`, `2. mkt` (state rule only); 5 or 6 = `+ 3. oracleCfg` (record.adapterCfg), `4. leg0` (adapter
    base feed or relay source), `5. leg1` (adapter quote feed, only when the adapter has a quote leg). Ix data: `[9]`.
    Event `EVT_UNVERIFY (marketId, 255, status, mark)` (state rule), `(marketId, 254, spot, mark)` (band), `(marketId, 253, spot, mark)`
    (unreadable price, r9) or `(marketId, 252, 0, 0)` (identity, r12). -/
def handleUnverifyMark (input : Ptr) : SolanaM Unit := do
  let (n, cfg, _, progId) ← parseIxOnly input
  SolanaM.require (n == 3 || n >= 5) Err.notEnoughAccountKeys
  let mrec ← AccountView.nextCursor cfg
  let mkt  ← AccountView.nextCursor mrec
  let oc   ← if n >= 5 then AccountView.nextCursor mkt else pure mkt
  let f0   ← if n >= 5 then AccountView.nextCursor oc else pure mkt
  let f1   ← if n >= 6 then AccountView.nextCursor f0 else pure f0
  requireNonDup cfg; requireNonDup mrec; requireNonDup mkt
  if n >= 5 then do requireNonDup oc; requireNonDup f0; requireNonDup f1
  SolanaM.require (← AccountView.isWritable mrec) Err.invalidAccountData
  checkCfg cfg progId
  checkRec mrec cfg progId
  let cData := AccountView.dataPtr cfg
  let rData := AccountView.dataPtr mrec
  SolanaM.require ((← loadU8 rData RecOff.verified) != 0) LErr.stillValid
  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch
  -- v10 r12 (council r12 #1, veto): the label is bound to the market's identity, not its address: a closed / re-assigned / foreign account,
  -- another dex or marketId, or another oracle authority strips at once, in either form, with no oracle read (`op9DecideU`)
  if !(← marketBound cData rData mkt) then
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) 252 0 0
    return
  let mData := AccountView.dataPtr mkt
  let p  ← loadU64 mData MktOff.markPrice
  let mv ← loadU64 mData MktOff.maxMoveBps
  let st ← loadU8 mData MktOff.status
  let cls ← loadU8 rData RecOff.oracleClass
  let age := markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot)
  -- v10 r10 / r11 (PROD-009, PROD-011): the state rule at Op 9's age limit (the class's hold horizon + 316 slots: a run of bad prints strips
  -- only once no readable price existed for 120 s; adapter 316, relay holdDt + 316)
  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness)
  let live := markLiveU st p mv age lim
  if live && n >= 5 then
    -- v10 r8: the distance rule: the mark against the price the pinned oracle reads now, a fixed 2% band of that price (`markBandU`);
    -- v10 r9: a genuinely unreadable price strips too, a plain gap keeps (`unverifyDecideU`, THEOREMS 31-33);
    -- v10 r10 (PROD-009): unreadable = no print for longer than the grace, or a halted relay; a bad print inside the grace keeps (THEOREM 38)
    let (k, spot) ← oracleReadNow cData rData oc f0 f1 (n >= 6)
    let d := if k == READ_UNREADABLE then UM_STRIP_UNREADABLE else if k == READ_OK && !(p ≤ MAX_PRICE && spot ≤ MAX_PRICE && (if spot ≥ p then spot - p else 0) * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * spot) then UM_STRIP_BAND else UM_KEEP -- (mutant: only a mark BELOW the source counts)
    SolanaM.require (d != UM_KEEP) LErr.stillValid
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) (if d == UM_STRIP_UNREADABLE then 253 else 254) spot p
  else
    SolanaM.require (!live) LErr.stillValid
    storeU8 rData RecOff.verified 0
    log64 EVT_UNVERIFY (← loadU64 rData RecOff.marketId) 255 st.toUInt64 p

/-- Op 8 (`RefreshFeed`, v8, council r4 #4: re-attest): `protocolOwner` re-validates registry entry `idx` against the live feed
    account and makes it live again (status 1, new `regSlot`), reviving a retired entry in place. The account must be the entry's
    account, owned by an allowlisted program (the entry's owner is re-snapshotted), and pass the `RegisterFeed` Pyth rule again: a
    Full `PriceUpdateV2` with the entry's feed id that is the push-oracle PDA `[entry shard, feed id]` under `cfg.pythPushProg`.
    Markets on it can then `Activate` again (every check, including the mark, re-runs). Accounts (4): `0. cfg`, `1. registry (W)`,
    `2. protocolOwner (S)`, `3. feed`. Ix data (3 B): `[8, idx:u8, pdaBump:u8]`. -/
def handleRefreshFeed (input : Ptr) : SolanaM Unit := do
  let (n, cfg, ix, progId) ← parseIxOnly input
  SolanaM.require (n >= 4 && ix.len >= 3) Err.invalidInstructionData
  let reg   ← AccountView.nextCursor cfg
  let owner ← AccountView.nextCursor reg
  let feed  ← AccountView.nextCursor owner
  requireNonDup cfg; requireNonDup reg; requireNonDup owner; requireNonDup feed
  SolanaM.require (← AccountView.isWritable reg) Err.invalidAccountData
  checkCfg cfg progId
  let cData := AccountView.dataPtr cfg
  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr feed) (e + EntOff.feedAccount) LErr.badRegistry
  SolanaM.require ((← loadU8 e EntOff.feedType) == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable
  requireAllowedOwner cData (AccountView.ownerPtr feed)
  let dLen ← AccountView.dataLen feed
  let fData := AccountView.dataPtr feed
  SolanaM.require (dLen >= OracleAdapter.PythOff.minSize) LErr.badRegistry
  SolanaM.require ((← loadU64 fData 0) == OracleAdapter.DISC_PYTH_V2) LErr.badRegistry
  SolanaM.require ((← loadU8 fData OracleAdapter.PythOff.verLevel) == 1) LErr.badRegistry
  let fid := fData + OracleAdapter.PythOff.feedId
  requireKeyEq fid (e + EntOff.feedId) LErr.badRegistry
  SolanaM.require (!(← keyIsZero (cData + CfgOff.pythPushProg))) LErr.notPushFeed
  verifyPushPda (← loadU16 e EntOff.shard) fid (← loadU8 ix.ptr 2) (cData + CfgOff.pythPushProg) (AccountView.keyPtr feed)
  pubkeyCopy (e + EntOff.feedOwner) (AccountView.ownerPtr feed)
  storeU8  e EntOff.status 1
  storeU64 e EntOff.regSlot (← getSlot)
  log64 EVT_REFRESH idx 0 0 0

def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInitLauncher input
  else if op == 1 then handleLaunchMarket input
  else if op == 2 then handleDistribute input
  else if op == 3 then handleActivate input
  else if op == 4 then handleBindVault input
  else if op == 5 then handleRegisterFeed input
  else if op == 6 then handleRetireFeed input
  else if op == 7 then handleUnverify input
  else if op == 8 then handleRefreshFeed input
  else if op == 9 then handleUnverifyMark input
  else SolanaM.fail PErr.invalidInstruction

def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Companions.Variants.BandOneSidedLo
