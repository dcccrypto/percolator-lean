updated: 2026-12-16 (lean-feedrelay-fix12: single source: §Theorems and §Named-row facts are the ONLY statements of a guarantee; FARB and every fitted bound deleted in fix11, PROD-021)
# Spec: FeedRelay (`Companions/FeedRelay.lean`): halt bit + long-tail spot source for Toly's OracleAdapter

Copy patterns from:
- OracleAdapter (OA): Custom feed format, `parseOracleFeed`, crank.
- EwmaOracle (EO): config-keyed PDA, sha256 verify (EO:174-196).
Smoothing is **Toly's**: the OracleAdapter's own EWMA (`AdpOff.ewmaAlphaBps@288`, `ewmaMaxDevBps@304`; theorems `ewmaBlendNat_bounds` OA:236, `ewma_ratio_crank_within_clamp` OA:280) plus Core's per-update clamp (SO:211-215). FeedRelay does **no** averaging math of its own.

## Purpose
1. **Pause / reduce-only / forced retire** for launcher markets (PRODUCT §3).
   - The guardian sets `halt = 1`, the relay stops publishing, the adapter crank fails stale (OA:421-424), and the Core mark ages.
   - With a stale oracle, opens, liquidations and hand-offs are refused, but mode-1 reduce still works (K:952-955 vs K:1018-1022): reduce-only.
   - After `maxStaleness` anyone may wind the market down (Op 14, SO:272-284).
2. **Long-tail price source**: publish a spot price from a source the adapter cannot read itself, or re-publish a Pyth push-feed price, into a Custom FEED that Toly's adapter consumes with EWMA on. Pyth push feeds are the only source type the relay accepts (fix round 4, like launcher v8; Chainlink and Switchboard are refused with `notPinnable` 981).

## Accounts / PDAs
- `RelayCfg` (client pre-created, signs init, magic "FRLY"):
  - `percProg` (info only);
  - `feed` (FEED account key);
  - `version` 3 (fix round 5; was 2 from fix round 3; Push / SetHalt / Crank refuse any other version, so cfgs made before the upgrade are dead: version 1 had no source identity, version 2 (the r3 build) could name Chainlink / Switchboard);
  - `sourceType` (1 Pyth V2 only since fix round 4: InitRelay refuses 2 Chainlink and 3 Switchboard with `notPinnable` 981; 16+ reserved for DEX sources, see UNRESOLVED);
  - `rootIdx` u8 @346 (the source's entry in the relay root, below);
  - `sourceAccount`, `sourceOwner`, `sourceFeedId`, `maxSourceAge`, `maxConfBps`;
  - `guardian` (Squads vault PDA);
  - `halt` u8; `lastPushSlot`.
- `Feed` (32 B, **Toly's Custom layout**, owned by FeedRelay; client pre-created, signs init): `magic "FEED" (0x44454546)@0`, `price u64@8`, `conf u64@16`, `publishSlot u64@24` (OA:38, OA:96-101). The adapter pins `feedAccount` and `feedOwner` at its init (AdpOff 72, 128).
- `RelayRoot` (fix round 3): THE canonical PDA `["frrt"]` of the relay program, 10,048 B, magic "FRRT", created by the program itself (one system CPI) in `InitRoot`. Header: `registrar`, `pythPushProg`, one allowed owner program per source type (`ownerPyth` is the only one in use since fix round 4; `ownerChainlink` / `ownerSwitchboard` stay in the layout, unused), `count`. Up to 56 entries of 176 B, the same layout as launcher v8 `FeedRegistry` entries: `feedAccount, feedOwner, feedId, ctl1, ctl2, feedType, status (1 live / 2 retired, final), shard, regSlot`.
- No other PDA authority is needed for mode 0: the relay writes its own account.

## Instructions
| op | name | accounts | data | effect |
|---|---|---|---|---|
| 0 | InitRelay | cfg(W,S), percProg, sourceAccount, guardian, feed(W,S) or market, root | source params (96 B, `rootIdx` u8 @88) | immutable cfg except `halt`; the source must be live root entry `rootIdx` (`checkSourceIdentity`); feed magic set, price 0 |
| 1 | Push | cfg(W), feed(W), sourceAccount, root | `[1]` | permissionless; `require halt == 0`; `(p, c) = OracleAdapter.parseOracleFeed(source, ...)` (OA:404-426, imported from `Percolator.OracleAdapter`, unmodified); `checkSourceIdentity`; write `price=p, conf=c, publishSlot=curSlot` |
| 2 | SetHalt | cfg(W), guardian(S) | `[2, halt u8]` | guardian only; flips the bit; writes no price |
| 3 | Crank | cfg(W), market(W), sourceAccount, relayPda, percProg, root | `[3]` | mode 1 (premium funding, below); `checkSourceIdentity` on every call |
| 4 | InitRoot | root(W) = PDA ["frrt"], upgrade authority(S,W; pays rent), systemProgram, relay program, its programData | `[4, pad×7, registrar, pythPushProg, ownerPyth, ownerChainlink, ownerSwitchboard]` | only the relay program's upgrade authority; creates the one root (pre-funded address: Allocate, then Assign, like RiskController InitRec); final |
| 5 | RegisterSource | root(W), registrar(S), source | `[5, type, shard u16, bump]` | registrar only; Pyth push feeds only (`notPinnable` 981 for Chainlink / Switchboard), launcher v9 identity rule (below, unchanged since v8); each account at most once |
| 6 | RetireSource | root(W), registrar(S) | `[6, idx u8]` | registrar only; final; every relay on the entry stops at its next Push / Crank |

## Source identity (fix round 3: council lean-feedrelay-r3, lean-ltv-r3 veto #2; fix round 4: lean-feedrelay-r4 #3) [V: FeedRelay.lean]
- **Problem.** Pinning a source by key + owner PROGRAM (+ Pyth feed id) does not pin who controls its price. Anyone can create a Switchboard pull feed under the Switchboard program and set its jobs/authority, write a Chainlink store feed, or post a keypair `PriceUpdateV2` with a real feed id that only they refresh. Toly's parser checks format and freshness only (OA:428-512). So a creator-made feed passed every consumer's owner allowlist (LTV 1120, launcher v6).
- **Rule (the same as launcher v9 `RegisterFeed`, unchanged since v8; entry layout identical).** Pyth push feeds only. The root's registrar registers exact accounts:
  - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard u16 LE, feed_id]` under `root.pythPushProg`. Only the push program can create or write that address, and it accepts newer verified updates for that feed id from anyone. The entry keeps the feed id and shard; the relay cfg pins the same feed id.
  - The account's owner must be the root's `ownerPyth` (the launcher uses an allowlist; the relay pins one owner per type in the root).
  - Chainlink and Switchboard are refused at `RegisterSource` and at `InitRelay` (`notPinnable` 981). Round 3 registered them with a snapshot of two controller fields; launcher v8 dropped them because the snapshot does not pin who controls the price (a Switchboard authority can change `permit_write_by_authority`, `min_responses`, `max_variance` and the queue without touching `authority` or `feed_hash`; a Chainlink store owner can swap the writer and restore it inside one transaction; a store-owned feed's authority can be transferred with no feed byte changing). The relay now applies the same policy, so the relay, the launcher and LTV (which reads a relay) cannot disagree about which types are pinned.
- **One rule, checked (fix round 5, council r5 #5).** `ci/check-identity-rule.sh` (CI step "FeedRelay root and launcher v9 registry use one source-identity rule") no longer greps the source for guard text (a commented-out guard, a guard behind `if false` and a removed `checkSourceIdentity` call all passed that). It runs: (1) `ci/check-identity-rule.lean`: kernel theorems for the entry layout, the controller offsets, `ctlState` (definitionally equal) and the accepted types, and a term check on the ELABORATED definitions: every guard is a LIVE call (outside any branch whose closed condition evaluates to a constant) in the function that must make it: `relayAcceptsType` + `notPinnable` in `handleRegisterSource`, `handleInitRelay`, `readSource`, `checkSourceIdentity`, `handlePush`, `handleCrank`; `checkSourceIdentity` in Push / Crank / InitRelay; `ctlState` in it; the launcher's Pyth-only guard and `legState` at its call sites (`handleRegisterFeed`, `checkOracleLeg`, `checkRelayOracle`, `handleUnverify`); and the accepted-type predicate names no other feed type; (2) `ci/check-identity-native.lean`: the relay's handlers EXECUTE on crafted inputs (the loader's serialized input in an `SvmState`) and refuse Chainlink / Switchboard with 981 at RegisterSource, InitRelay, Push and Crank, and a version-2 cfg with 968; (3) a text comparison only for the Pyth registration code and the push-PDA derivation, which the launcher and the relay copy on purpose. `ci/check-identity-mutants.sh` shows 16 of 16 mutants killed (guards commented out / dead / removed, `checkSourceIdentity` removed from Push or Crank, `ctlState` removed, accept-all, a stale `RELAY_VERSION`, launcher `legState` and Pyth guards removed).
- **Enforced on every use.** `InitRelay`, `Push` and `Crank` require the cfg's entry to list this exact account, owner, type and Pyth feed id (`notRegistered` 976), to be live (`sourceRetired` 977), and the account to keep the owner, the discriminator / size and the feed id it was registered with (`sourceDrift` 978; for a Pyth source Toly's parser pins the same owner, key and feed id and refuses first, so `ctlState` is defence in depth). A failure refuses the instruction before any write: the market's mark ages exactly as under the guardian's halt (reduce-only, then Op 14 wind-down after maxStaleness).
- **Root trust.** The root is the canonical `["frrt"]` PDA, created by the program, and `InitRoot` requires the upgrade authority's signature. `checkRoot` accepts an account only if it is owned by the program, is root-sized and has magic "FRRT", which only `InitRoot` writes into that PDA. Retirement is final (`root_retired_final`). An entry's identity never changes (`root_entry_stable`). Only registrar-signed operations change the root (`root_unsigned_noop`). The magic check has no behavioural row (a zeroed program-owned account has no entries, so it fails 976 instead of 975): it is defence in depth.
- **Consumers.** The launcher (v9 462da63d, v10 06b68f0f) pins the FeedRelay program id and refuses any non-Pyth relay source, so the launcher is already Pyth-only; launcher v10 (06b68f0f, the build in the shared tree) + this relay ran together in e2e (`launcher-relay-e2e.fr3.ts`: 46 ok / 0 failed, and the same with the r4 relay 847c3a8d; the v9 ELF 462da63d fails only the three rows written for v10, RB9, RB10 and RH1). Fix round 5: the relay re-checks the type on EVERY Push / Crank (`notPinnable` 981 before any parse) and `RELAY_VERSION` is 3, so a cfg an earlier build created (version 2: it may name Chainlink / Switchboard) is refused (`cfgMismatch` 968). The launcher and LTV do not read the cfg version byte: both must require version 3 (STEER notes to the LTV and launcher lanes), and LTV (1961ea2c) must drop Switchboard relays; until they do, an old-version cfg is served by neither relay op but would still pass their own `RelayCfg` shape checks. No deployment of the r3 build exists.
- **Not covered.** A protocol registrar that registers a hostile feed. The registrar is the protocol's Squads vault; this is the same trust as launcher v8's `protocolOwner`.
- **Not covered: who posts to a Pyth push feed.** `Push` and `Crank` use whichever newer Full-verified update anyone last posted for that feed id: the poster can choose among valid recent Pyth prices (monotonic in `publish_time`, within `maxSourceAge`). This is inherent to Pyth pull and to Toly's adapter. The EWMA and Core's clamp bound the effect.
- **Capacity.** One root holds 56 entries for the program's life: retired entries are not reused. Adding a second root page needs a program upgrade; cfg byte 347 is free for a page index. Several markets can share one registered source.

## CPIs
- None. The market's oracleAuth is Toly's OracleAdapter PDA. Its permissionless Crank (OA:752) reads our FEED and CPIs Core Op 4 (OA:728-746).

## Invariants
- PH1: while `halt == 1`, `Push` never writes FEED.
- PH2: the price `Push` writes equals the source price returned by Toly's parser (no transform).
- PH3: `SetHalt` cannot change `price/conf/publishSlot`.
- PH4: the guardian cannot publish a price at all.
- Core/OA guarantee the rest: the clamp per update, EWMA bounds, staleness → reduce-only → wind-down.

## Test plan (fail-first)
- e2e (port 19299): InitRelay with source = the mock Pyth feed account the M1 harness already writes (`_r9-liq9-mock.ts` + `surfnet_setAccount`).
- Toly `adapterInit` with feedType Custom (0), feed = our FEED, EWMA on. Create a market with `oracleAuth` = adapter PDA (via the launcher once v2 is in; direct `createMarket` until then). Crank works.
- `SetHalt(1)`, then: Push refused (RED row); after `maxFeedAge` the crank fails `OErr.feedStale 300`; an open trade is refused (Core 106 oracleStale); a mode-1 close succeeds; after `maxStaleness` Op 14 lands → WINDDOWN.
- `SetHalt(0)` before `maxStaleness`: trading resumes and the mark catches up within the clamp.
- RED rows:
  - a non-guardian SetHalt → refused;
  - Push with a wrong source account → refused;
  - a Push that tries to write while halted → refused.
- Theorems: a small pure model `pushResult halt src old = if halt then old else src` with PH1/PH2 as lemmas (cheap).

## Dependencies
- Toly's OracleAdapter (unmodified). Its parser offsets and discriminators are used by `ctlState`; the controller offsets are CL owner@10 / writer@74 and SB authority@2056 / feed_hash@2120.
- Launcher v9 `Activate` (relay class) and `FeedRegistry`: one identity rule, checked in CI (`companions/ci/check-identity-rule.sh`: layout, `ctlState`, accepted types, Pyth registration, push-PDA).
- LongTailVault: pins the FeedRelay program and reads `FeedRelay.CfgOff` (unchanged by fix rounds 3 and 4).
- A Pyth push-oracle program (`root.pythPushProg`), pinned at `InitRoot`.

## Known conflict [V]
- Toly's PercolatorVault and OracleAmmMatcher **reject Custom feeds** (PV:530, PV:584). FeedRelay markets get no Toly vault/AMM liquidity.
- Default: FeedRelay is used for long-tail launcher markets with our own maker. Blue-chip markets use Pyth directly (no halt lever; gated by capital caps). **dep K5.**

## Custom money logic not covered by Toly's proofs
- The halt gate, and the choice of source account. Since fix round 3, the source is an exact account registered by the protocol registrar, with its controller snapshotted.
- No price math: parsing is Toly's `parseOracleFeed`, smoothing is the adapter's EWMA, bounds are Core's clamp.
- Price-trust note: an upgrade of FeedRelay could write any price within the clamp, so it must be frozen or timelocked (K4).

## UNRESOLVED (implementer must verify, not assume)
- DEX spot sources (Raydium/Orca pools) for tokens without Pyth: account layouts must be read from the DEX's own source at a pinned SHA before any offset is coded.
- Manipulation resistance of a raw pool spot is weaker than Pyth's. The adapter's EWMA + `ewmaMaxDevBps` plus Core's clamp bound the per-slot move. Whether that is enough for long-tail is a measured question (8 Dec rule: keep smoothing). Ship Pyth/Switchboard re-publish first.

## Premium funding (STEER stc4, 14 Dec): FundingRelay mode [V = verified at d8dee78]

Khubair wants real (premium-based) funding instead of the OracleAdapter's flat `fundingBpsPerStep`. Core needs no change.

### What Core already gives [V]
- Op 4 `UpdateOracle` (SO:179-258): the market's birth-set `oracleAuth` signs `(newPrice u64@1, fundSign u8@9, fundE6 u64@10)`.
- Core accepts `fundE6 <= fundCap`, where (SO:217-229):
  - `fundCap = min(maxFundDelta, maxAllowed - diff)`;
  - `maxFundDelta = ⌊oldPrice · maxFund8hBps·100 · min(dt, 10·72000) / (1e6 · 72000)⌋`;
  - `maxAllowed = ⌊oldPrice · effMaxMove / 1e4⌋`, where `effMaxMove` is halved when `dt == 1`;
  - `diff = |newPrice - oldPrice|`.
- Core also requires (SO:209-220):
  - empty market (`oiL = oiS = rL = rS = 0`) or `fundingCfg == 0` ⇒ `fundSign = fundE6 = 0`;
  - `fundSign <= 1`.
- Sign convention [V] (SO:236-247): `fundSign = 0` ⇒ longs pay shorts (when price rises the long gain is cut by `fundE6`), and `fundSign = 1` ⇒ shorts pay longs. Toly's OA uses the same convention: `sign := if oldP > feedPrice then 0 else 1` (OA:681), so mark above spot ⇒ longs pay.
- `fundingCfg` (Ly:289) = `baseIntE6 u16 | deadbandE6 u16<<16 | maxFund8hBps u16<<32 | decaySlots u16<<48`, immutable.
  - Core validates only `1 <= maxFund8hBps <= 1000` (K:84-87; MAX_FUND_8H_BPS Ly:36 = 10%/8h).
  - Core uses only `maxFund8hBps` (the cap) and `decaySlots` (premium decay, SO:170-176).
  - **`baseIntE6` and `deadbandE6` are stored but never read by Core** [V: grep at d8dee78 finds no reader outside Ly:37/289]. So they are free birth parameters for the oracleAuth program, bounded by convention (`deadbandE6 <= MAX_FUND_DEADBAND_E6 = 50,000`, Ly:37).
- `premiumEwma` (Ly:290, biased by `PREM_ZERO = 2^62`, E6, 100 = 1 bps):
  - updated on every fill: sample `(exec - mark)/mark` clamped to `maxMoveBps·100`, weight `min(qty/oiRef, 25%)` (K:730-753);
  - decayed linearly to neutral over `decaySlots` on every oracle update (SO:254-256);
  - reset to neutral when the market is empty.
  - It is Core's own perp-vs-index premium, computed inside Toly's proofs. The relay only reads it.

### What our Rust did (reference, read-only) [V]
- `premium_funding_rate_e9(mark, index, max)` = `sign(mark-index) · min(|mark-index|·1e9/index, max)` per slot (ours-prog `v16_program.rs:14047-14065`).
- Plus skew `skew_funding_rate_e9(lp_net, oi, slope, max)`: vault-LP net position share × slope, capped (`vault_lp_v18.rs:301-326`).
- Combined and clamped to `max_abs_funding_e9_per_slot <= 10,000` (`vault_lp_v18.rs:330-341`, `v16.rs:7394`).
- Because the raw term is a per-slot fraction, any premium above `max/1e9` saturates at the cap. In practice the Rust rate was `sign(premium) · cap`.

### Lean design (thin; reuses Core's premium and Core's own cap formula)
FeedRelay gains a second market class, **relay-as-oracleAuth** (`RelayCfg.mode = 1`):
- `oracleAuth = PDA ["frly", relayCfg, bump]` of the FeedRelay program, set at market birth by the launcher.
- `Crank` (permissionless) does four things:
  1. **Price**: reads the source with Toly's `OracleAdapter.parseOracleFeed` (imported, unmodified). It computes the clamped step with Toly's `OracleAdapter.computeCrankStep oldP feed rawMaxMove 0 0 curSlot lastSlot isEmpty`; passing `fundBps = 0` returns `(np, 0, 0)` (OA:651-693, the fund branch at OA:669 needs `fundBps > 0`), so the price path is Toly's verified function. When the source is stale it does NOT CPI: Core ages, giving reduce-only (as the halt does).
  2. **Funding rate** (signed, E6 per 8h): with `prem = premiumEwma - PREM_ZERO`, read before the CPI (signed; 0 if the stored word is 0):
     - `p' = sign(prem) · max(0, |prem| - deadbandE6)`;
     - `rate = clamp(p' · multBps / 1e4 + baseIntE6, ±maxFund8hBps·100)`.
     - Default `multBps = 10,000`: the premium is paid once per 8h, the usual perp convention.
     - Rust's saturating behaviour = a large `multBps`. Product call (mine, reversible per market at birth): 1× per 8h, because it is predictable and cannot flip the whole cap on a 1-bps premium.
  3. **Funding amount**:
     - `raw = ⌊oldP · |rate| · min(dt, 720000) / (1e6 · 72000)⌋`;
     - `fundE6 = min(raw, fundCap)` with **Core's exact `fundCap`**, computed by the same expression as SO:221-229;
     - `fundSign = 0` if `rate > 0` (longs pay), else `1`;
     - `fundE6 = 0` when the market is empty, `fundingCfg == 0`, or `rate == 0`.
     - So Core can never reject a relay update for funding.
  4. CPI Core Op 4, PDA-signed (same builder as EO `cpiUpdateOracle` EO:213-230, but with fund bytes 9-17 filled).
- **Skew term: OFF at beta** (reserved `skewSlopeE6 = 0`). Reasons: Lean Core OI is bilateral, so there is no aggregate trader net. Our Rust skew read the *vault LP's* net position, and the Lean equivalent would have to parse a designated LP portfolio's legs (more custom money logic outside Toly's proofs). Revisit when a long-tail vault/matcher exists (RUST-ADDITIONS 5.2).
- `halt` (PH1) applies to both classes: while halted, Crank never CPIs.

### Price-move budget interaction [V from SO:221-229, OA:669-677]
- Funding shares the per-update budget `maxAllowed` with the price step: Core's `fundCap = min(maxFundDelta, remBudget)` with `remBudget = maxAllowed - |step|` and `maxFundDelta = 0` once the step used the whole budget (SimpleOps:226-228). Toly's adapter has the same property (`remBudget` OA:669-677).
- The relay reserves part of the budget for the funding: see "Reserve" in the crank section below (`plan_reserve_le`, `plan_full_reserve`, `reserve_room`, `reserve_pays`, `reserve_pays_exact`). The reserve moves the mark at most `min(reserve, maxAllowed)` atoms less than Core's own clamp (`reserve_lag_le`).
- Core's time term of the per-update funding cap is `pCap = ⌊oldP · maxFund · dt / (1e6·72000)⌋` (`maxFundDelta`, Lean `pCapNat`). Core's cap on an update is `min(pCap, remBudget)`, which is 0 once the price step used the whole move budget (see above). `pCap` is floored per update, so short gaps at a low `oldP · maxFund` give `pCap = 0`. Example: $0.50 at a 1%/8h cap gives 0.069 units/slot, so `pCap = 0` for `dt < 15`.

### Crank: funding carry, hold gate and price lag (current state, fix round 12; no runtime change since round 10) [V: FeedRelay.lean, FeedRelayVerify.lean]
Mechanism only. Every GUARANTEE has exactly one statement, in the two sections after this one: §Theorems (kernel-checked theorems, each with its Lean signature copied verbatim) and §Named-row facts (what the sim and e2e rows assert, and what is not claimed). Anywhere else in the component (FeedRelay.lean, README, client, e2e, sim, CLAIMS.tsv) a guarantee appears only as a name and a pointer to those sections (fix round 12, single-source rule). There is no fitted or empirical bound (PROD-021). The per-sentence list is CLAIMS.tsv in the fix-12 lane (`~/leanmig/lanes/lean-feedrelay-fix12/CLAIMS.tsv`); what each sim / e2e check checks is the oracle table in `feed-relay/README.md`. The round history is in git history of this file and of FeedRelay.lean and in each round's RESULT.md; nothing below relies on it.
- **Carry.** A crank owes `oldP · rate · dt` (numerator over `D = 1e6·72000`). It sends `fundE6 = min(owed whole units, Core's fundCap)` (`fundSplitU`, L2 `fundSplitU_eq`; F1 `relay_fund_le_cap`) and carries the rest in `cfg.fundCarry` with its sign in `cfg.carrySign`. An accrual of the opposite sign is netted against the carry (`netOwed_exact`). The carry keeps at most `carryMaxW = min(capHold, CARRY_MAX_UNITS)` whole units (`fundSplitU` keeps `min(rest, carryMaxW)`); the rest of the owed units is dropped. Only the sim and the model count dropped units; nothing on chain does (no config field, no event). A landing while the market is empty or `fundingCfg` is 0 sets the carry to 0.
- **Conservation and shortfall.** `fundRunB_conserve` (R-CONS) and `fundRunB_gap_le` (R-GAP): statements in §Theorems; e2e `*.conservation`, `*.gap-exact-bound`.
- **Core-inherent zero.** `pCap(dt) = ⌊oldP·maxFund·min(dt, 720000)/D⌋`, so an update at a gap `dt < G = ⌈D/(oldP·maxFund)⌉` can carry no funding (`pCap_zero_below_G`, `pCap_unfundable`). This is Core's cap, not a relay choice.
- **Hold or land.** A crank that passes the source checks either lands (Core Op 4 CPI) or holds (success, no CPI, `EVT_HOLD` 127; only the relay EWMA and its slot tag are written: e2e `*.holds-write-only-ewma`). It holds exactly when `crankHoldsU`: `dt = 0`, or `near` and `gateRefusesU` refuses (L6 `crankHoldsU_eq`, L1 `gateRefusesU_eq`, `crank_same_slot_held`). `near` is `nearU` (target less than `H = ⌈oldP·5/10⁴⌉` atoms from the mark, L8 `nearU_eq`) or the far tracking hold `farTrackU` (L10 `farTrackU_eq`). `H` is 5 bp rounded up to a whole atom: 10 bp at 1000 atoms, 67 bp at 150 atoms. A crank on a market that is not ACTIVE is a hold (e2e FR-NA1).
- **Reserve.** Before Toly's `computeCrankStep` the price plan (`pricePlanU`, L5 `pricePlanU_eq`) pulls the target back by a reserve of at most `maxAllowed/2` and at most `pCap` atoms (`plan_reserve_le`). When `dist + reserveOf ≤ maxAllowed + lc` the reserve is the whole `reserveOf` (`plan_full_reserve`), and with `pCap ≤ maxAllowed` Core's remaining budget then lets the landing send `min(owedWhole, pCap)` (`reserve_room`, `reserve_pays`, `reserve_pays_exact`). With the target beyond `maxAllowed + lc` the reserve is 0, the landing moves Core's full clamp, sends 0 and carries the owed units (e2e FR-RB1).
- **Tracking theorems** T1H `trk_hold_dist_bound`, T1H-C `relay_vs_core_alone`, T1R `trk_gate_run_bound`, T1S `trk_raw_bound`: statements, premises and scope in §Theorems.
- **Far tracking hold** (`farTrackU`): a dt = 1, tracking-limited crank whose target is beyond `holdCap + fF` (`fF` = Core's full clamp) is held when `2·maxAllowed < fF` and `maxAllowed < holdCap`. What a held slot costs, from a state with `s.2 = 0` (premise `h0`): `far_hold_cost` (§Theorems).
- **Lag outside the theorems' premises, named rows, FARB, G8X:** §Named-row facts.
- **Hold horizon.** The runtime uses `holdHznOf ms = ms − max(max(1, ms/8), min(ms/2, 300))` (L9 `holdHznOf_eq`); its theorem is G16 `hold_tolerance` (§Theorems); e2e `*.within-horizon`. The heartbeat window: `relay_heartbeat_window_hzn` (its own Lean statement; not one of the §Theorems guarantees).
- **Bounds.** `InitRelay` (mode 1) requires `1 ≤ minFundDt ≤ maxStaleness/2` (`minFundDtOk`, `minFundDtOk_eq_launcher`; e2e FR-I0 / FR-I2).
- **Premium over a held gap.** A landing's rate is computed once, from Core's stored `premiumEwma` at the landing, averaged over the gap with Core's own linear decay (`avgPremAbs`, `avgPrem_le`). Core decays the premium at the end of each update, so the total charged depends on cadence (Risk r2: decaySlots 100, a 200-slot span, every-slot cranks charge 1.72x one crank). This is Core semantics and stays within Core's cap.

### Theorems cited by FeedRelay (canonical statements, fix round 12)

This is the ONLY place in the component that states what a theorem says. Each block below copies the Lean signature and the model
definitions it mentions VERBATIM (generated by `claims/gen-theorems.py`; `file:line` is where the text sits at this round's source).
Everything else (FeedRelay.lean docstrings and header, README, client, e2e, sim, CLAIMS.tsv) cites a theorem by NAME and points here
(`spec §Theorems <id>`); it does not restate a premise or a conclusion. A theorem's guarantee is its Lean signature with every
hypothesis, nothing less. Where a block carries a "Reading" line, the line is an aid; the signature governs.

Scope of this section: the guarantees that README, client, e2e, sim and CLAIMS.tsv cite. Mechanism lemmas (the plan lemmas P1-P5, reserve lemmas, link lemmas L1-L10, K-lemmas) are stated by their own Lean docstring and signature in `FeedRelay.lean`; the bullets of the Crank section name them and add no premise to them.

Scope of the run-model theorems (T1H, T1H-C, T1R, T1R-C, T1S, T1S0, T1, T2, far_hold_cost): the RUN MODEL `gStep` (an every-slot keeper: one crank in every slot). A keeper that misses a slot is outside
every one of them. G10 `gate_halved_tracking_held` and G15 `crankHolds_near` are statements about ONE crank's decision (`gateRefuses`, `crankHolds`; no run model, no cadence); their signatures govern. No lemma states that `handleCrank`'s whole state step is `gStep`; the runtime pieces equal the model (L1
`gateRefusesU_eq`, L5 `pricePlanU_eq`, L6 `crankHoldsU_eq`, L8 `nearU_eq`, L9 `holdHznOf_eq`, L10 `farTrackU_eq`). "PROVEN" means
kernel-checked (`lake build --wfail`, axioms in `logs/axioms-feedrelay.log`) for this signature and nothing more.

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

Reading: the hypotheses are exactly those of the signature, including `H + sl.fH ≤ sl.hd + sl.fF` on every slot (a kernel-checked example where that one alone fails and the conclusion fails: `tests/FeedRelaySA11.lean`). In the runtime, `hd` is a slot's hold distance `⌈oldP·5/10⁴⌉`, `fH` is Core's dt = 1 half clamp at the mark and `fF` its full clamp at the mark; `H` is one constant for the run.

`Companions/FeedRelay.lean:1277`
```lean
theorem trk_hold_dist_bound (H v : Nat) : ∀ (l : List GSlot) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    gChain v xPrev l → (∀ sl ∈ l, v ≤ sl.fH ∧ v ≤ sl.fF ∧ sl.lr ≤ H ∧ sl.lrH ≤ H ∧ sl.hd ≤ H ∧ H + sl.fH ≤ sl.hd + sl.fF) → gOk H s l
```

#### T1H-C  (`relay_vs_core_alone`)

Reading: the hypotheses and the conclusion `jOk H s xPrev l` are exactly those of the signature and of `jOk` above: Core alone's mark starts at `xPrev` and moves `moveToward c p.1.x p.2` each slot, `p.2` being a per-slot room that the signature leaves free subject to `v ≤ p.2` (the oracles take it as Core alone's dt = 1 half clamp at its own mark).

`Companions/FeedRelay.lean:1300`
```lean
theorem relay_vs_core_alone (H v : Nat) : ∀ (l : List (GSlot × Nat)) (xPrev : Nat) (s : Nat × Nat), distNat s.1 xPrev ≤ H →
    jChain v xPrev l → (∀ p ∈ l, v ≤ p.2 ∧ v ≤ p.1.fH ∧ v ≤ p.1.fF ∧ p.1.lr ≤ H ∧ p.1.lrH ≤ H ∧ p.1.hd ≤ H ∧ H + p.1.fH ≤ p.1.hd + p.1.fF) →
    jOk H s xPrev l
```

#### T1R  (`trk_gate_run_bound`)

Reading: the hypotheses are exactly those of the signature, including `v ≤ sl.fH ∨ B < sl.hd` and `2 ≤ sl.holdDt` on every slot.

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

Reading: the hypotheses are exactly those of the signature (the first block is T1S, the second T1S0, which is T1R with `B = C` on the raw source). `e` is the EWMA and `r` the raw source.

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

Reading: the hypotheses are `hab : a ≤ b` and `hf : 2 * (b / FUND_DEN_NAT) ≤ maxAllowed`; the conclusion bounds `growOf c a K` by 1 for the cap term `K` written in the signature (it contains `reserveOf (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT) maxAllowed`). The signature says nothing about a landing outside that term; the sim and e2e count landings beyond the move budget apart as `cut` and do not apply the per-landing check to them (spec §Named-row facts, Cut landings).

`Companions/FeedRelay.lean:980`
```lean
theorem held_landing_grow (c a b maxAllowed oldP target : Nat) (hab : a ≤ b) (hf : 2 * (b / FUND_DEN_NAT) ≤ maxAllowed) :
    growOf c a (fundCapNat (b / FUND_DEN_NAT) maxAllowed
      (stepNat oldP target maxAllowed (reserveOf (b / FUND_DEN_NAT) ((c + a) / FUND_DEN_NAT) maxAllowed))) ≤ 1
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

These are runtime functions and constants; each is defined once in the source, at the line shown, and the signatures above use them as written there.

| name | defined at |
|---|---|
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

- **Counter-example rows** (assert that "relay lag ≤ Core-alone lag + H" is FALSE on the row). Sim: ATK (48 rows from the council r10 traces: the 40 at maxMove 3-11 are counter-examples; the 8 at maxMove 100 are not and are not named), CTRL (4, far hold off in the sim), ZZ (6), TINY (4, 150-1000 atoms), LIN (2), REV-L (4 rows, mm5, −2.3 bp/slot: three fall 500 / 1000 / 2000 slots and then go back 13% of the fall, with excess 145.9 / 291.9 / 572.4 bp; the fourth, REV-L1000 `back1000`, goes back 100% of a 1000-slot fall; on the 1000-slot row that goes back 13% the relay's largest lag, 2671393 atoms = 325.2 bp, is above Core alone's, 2421060 atoms, and its average is lower, 14.2 vs 94.9 bp). That is 60 rows. Sim `r10claim` (also run inside `both`, so in CI) has 61 rows: these 60 plus FAR-EDGE (1 row, LIN p137000 mm2 v14, 14 atoms), which breaks only the round-10 far bound, not "lag ≤ Core-alone lag + H". The e2e prints the same quantity as a NOTE (`*.vs-core-alone-h-counter` on REV5, REV3, ZZ11, TINY, REVL) and does not assert it: its keeper misses executed slots under load (52 markets at once), and with missed slots Core alone is slowed too and the excess can vanish.
- **FALL rows** (council r11 #1: the source falls `⌊fF(mark)/2⌋` every slot, funding at the cap). Row selection: ONLY odd maxMove. Sim: 3 Attacker rows (3000 slots at mm5 / mm7 $100, mm9 $123.456789) and 12 Risk rows ($100 mm5 / mm7 / mm9, falling 1000-8000 slots, then 200 flat) = 15 rows; e2e FALL5, FALL7, FALL9 (adaptive to the live mark, per attempt) = 3 rows. Asserted on these 18 rows only: the relay's largest lag ≤ Core alone's largest lag (sim mm9 8000 slots: relay 302.7 bp, Core alone 4.39M atoms, average 80.9 vs 2457.1 bp). Not asserted: relay lag ≤ Core-alone lag at every slot (it fails on 3-5 early slots of every FALL row, first at slot 1, where the relay holds and Core alone moves). NOT claimed at even maxMove: council r12b reported the largest-lag comparison reversing there (Risk: 16 of 40 even-maxMove rows, e.g. $100 mm2 18,614 vs 1,630 atoms; Attacker: 10 of 10), from its own runs of the same source; no even-maxMove row is in the sim or the e2e.
- **FARB deleted** (fix round 11, PROD-021). The round-10 far-regime bound (`H + fF` + a rounding term `(H + fF)/100 + 2`) was fitted to the sim and is false on the FALL source (council r11 #1: +54234 atoms at mm9). No far-regime bound replaces it. What is known in the far regime is `far_hold_cost` (one held slot) and the named rows' printed lags.
- **Funding at Core's speed limit (G8X, sim).** 128 rows ($100 / $1.37 × maxMove 2/4/20/100 × cap 1% / 5 bp per 8h × fall / rise at the dt = 1 half clamp × 4 run lengths). Core alone pays 0 units on all 128 rows (each line prints `Core alone 0`). Why, by row: on the 96 rows at $1.37 or at 5 bp per 8h, Core's time term `pCap` is already 0 at a gap of 1 slot (`oldP · maxFund < 1e6·72000`), whatever the move budget; on the 32 rows at $100 and cap 1%, `pCap(1)` is above 0 and Core alone pays 0 because its step at the speed limit leaves no move budget (sim `cFundCap`). The relay pays more than 0 units on 65 of the 128 rows and 0 on 63; these counts come from running `FeedRelayFundingSim.lean both` (r14 CI log lines 3718-3846; reproduced at 2a365bea, `evidence-fr-claims/g8x-rows.txt`), they are not asserted by the sim; the share of the formula the relay collects ranges from 0% to 99.9959% by row (table: sim `G8X SWEEP`). The sim asserts `relay paid ≥ Core alone paid` on each row, which cannot fail while Core alone is 0. No per-maxMove lag figure is claimed.
- **Cut landings.** The sim and the e2e classify a landing whose price step took Core's move budget below the reserve (units beyond the budget go to the carry up to `carryMaxW = min(capHold, CARRY_MAX_UNITS)`; `fundSplitU` drops the rest, at a cut landing as at any landing) as `cut`, count its unpaid units apart (carried or dropped; sim `cut=`, e2e `*.loss-per-landing` line) and leave it out of the per-landing check. `held_landing_grow` (§Theorems R2) is stated for the landing on the full reserve; no per-landing bound is claimed for a cut landing (a sim row prints `cut=106339/8642L`, council r12b sim-both.log:232).

### Funding-claim allow-list (PROC-040 v2, 19 Dec 2026; checked by `ci/check-funding-claims.py`)

Rule: each comment line, each TS string literal and each Lean string literal of 3+ words in the scoped FeedRelay sources (the checker header lists them), and each line of this section, is registered by its exact text and occurrence count in `ci/feedrelay-prose.tsv` with a class: POINTER, PLAIN, OUTPUT (Lean strings) or FC-n.
A comment line of class FC-n is `[FC-n]` and the sentence of row FC-n of the table, word for word; a Lean string of class FC-n holds the row id and the quoted assertion. Each row names exactly one theorem (`thm:<name>`) or sim row (`row:<id>`).
For a theorem the premises cell quotes every Lean hypothesis binder verbatim (and no other) and cites `spec §Theorems <id>` when the theorem has one, the conclusion cell is the Lean text after the binder colon, and the sentence is exactly `<name>`: if `P1` and `P2`, then `C`. For a row the conclusion cell is the assertion text found on one sim / e2e line with the row id, and the sentence is exactly `<id>: <assertion>`.
A row is true as stated or it is deleted. `e2e/feedrelay-*.ts` are not in this scope (hash-bound to committed evidence).

| id | sentence (exact) | theorem / row | premises | conclusion |
|---|---|---|---|---|
| FC-1 | `pCap_zero_below_G`: if `dt * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G | `(h : dt * (oldP * mf) < FUND_DEN_NAT)`; `oldP mf dt` are any naturals; Core-inherent (no relay choice); no §Theorems id, stated by its own Lean signature | `pCapNat oldP mf dt = 0` |
| FC-2 | `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0`. | thm:pCap_unfundable | `(h : maxStal * (oldP * mf) < FUND_DEN_NAT)`; `oldP mf maxStal` are any naturals; no §Theorems id, stated by its own Lean signature | `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0` |
| FC-3 | G8X: relay paid >= Core alone paid on every row | row:G8X | the 128 named rows of "Funding at Core's speed limit (G8X, sim)" only; Core alone pays 0 on all of them, so this cannot fail there; no statement about any other market | `relay paid >= Core alone paid on every row` |

### Conflict with Toly's AMM liquidity [V]
- `OracleAmmMatcher` pins `mkt.oracleAuth` to the OracleAdapter PDA by sha256 (OAM:540-566, :719-724). `PercolatorVault` builds on OAM slots and rejects Custom feeds (PV:530, 583, 820).
- So a **relay-as-oracleAuth market can never use Toly's AMM/Earn vault**. On launcher markets, premium funding and Toly's AMM liquidity are mutually exclusive per market.
- **Reversible default (keeps current product behaviour where it exists):**
  - majors with Toly AMM/Earn use the OracleAdapter class (flat `fundingBpsPerStep`; funding sign follows the mark-vs-spot gap, so it already acts as a crude premium);
  - long-tail / own-maker launcher markets use the relay class with premium funding.
- **dep K5 (new sub-item K5b)**: whether majors should give up Toly AMM for premium funding.
- An upstream OracleAdapter premium mode would allow both. That is Toly's repo: draft only, Needs Khubair.

### Invariants (funding)
- F1 `fundE6 <= fundCap(core)`, so Core never rejects a relay update for funding.
- F2 `sign`: `rate > 0 ⇒ fundSign = 0` (longs pay) and `rate < 0 ⇒ fundSign = 1`.
- F3 empty market, `fundingCfg == 0`, or `rate == 0` ⇒ `(fundSign, fundE6) = (0, 0)`.
- F4 `|rate| <= maxFund8hBps·100`.
- F5 monotone: `|p'|` is non-decreasing in `|prem|`, and with base 0, `fundE6` is non-decreasing in `|prem|` for fixed `(oldP, dt, cap)`.
- Lean theorems (pure Nat model, cheap, in the program file as in Launcher.lean):
  - `relay_fund_le_cap` (F1);
  - `relay_fund_zero_when_empty` (F3);
  - `relay_rate_bounded` (F4);
  - `relay_fund_mono` (F5).

### Tests (fail-first; e2e port 19299, plus LiteSVM later; round-6 rows below LONG)
| row | setup | expect |
|---|---|---|
| FR-S1 sign | trades at exec > mark until `premiumEwma > PREM_ZERO + deadband` | Crank gives `fundSign = 0`; long capital falls, short capital rises by the same amount ± ADL dust; conservation holds |
| FR-S2 sign | exec < mark | `fundSign = 1`, shorts pay |
| FR-Z1 empty | no OI | `(0, 0)`; RED variant that sends `fundE6 = 1` on an empty market → Core `oracleClamp` |
| FR-C1 cap | premium ≫ cap, large dt | `fundE6 == fundCap`; RED variant without the `min(raw, fundCap)` → Core `oracleClamp` |
| FR-C2 budget (round 5; round 8: source +5 bps, one clamp step, inside clamp + lc) | source one clamp step away at rate with funding due | the mark moves `maxAllowed − reserve`, `reserve = min(pCap, owed)`, and `fundE6 == reserve > 0` on the same crank (reviewed 847c3a8d: full clamp, 0 sent); nothing dropped; the next crank pays the rest (cumulative == formula) |
| FR-RB1 / FR-RB2 (r8 #2) | source +100 bps (beyond clamp + lc) / clamp + lc − 3 atoms, funding owed | RB1: the mark moves Core's full clamp, 0 sent, the owed units go to the carry (the row asserts carry == the model's formula, which includes the carry limit; r8: clamp − reserve, reserve paid); RB2: reserve cut to 3, the mark ends exactly lc behind. FR-RB3 (fix8, mutant reserveowed): the next landing after RB1 (173 units carried, more than Core's cap) one clamp step away reserves min(Core's cap, lc) = 55, not the owed 173: mark moves clamp − 55, sends 55. FR-RB4 (fix8, mutant nolagcap): FR-RB2 at maxMove 20 bps, where lc = 5 bps < clamp/2 = 10 bps: reserve cut to 3, mark ends exactly 5 bps behind |
| FR-SS1 / FR-SS2 (r8 #1, G6) | [crank, crank] / [crank, crank, open] in one transaction on a +3% source | succeeds, one landing, the second crank logs EVT_HOLD with dt 0; the open lands (r8 a46d0c9f: Core 126 failed the tx) |
| FR-NO1 / FR-NO2 / FR-NR1 (r8 #3) | flat crank owing nothing; flat crank paying; dt = 1 crank one atom inside the half clamp, past the reserved room | NO1 / NO2 land (literal: mutants noopnoowes / noopnofe0 hold them); NR1 held at dt 1 (mutant noroom lands it) |
| FR-D1 deadband | `|prem| <= deadbandE6` | `fundE6 = 0` |
| FR-B1 base | `prem = 0`, `baseIntE6 > 0` | longs pay base |
| FR-M1 size | known `prem`, `dt`, `oldP` | `fundE6` equals the off-chain formula exactly |
| FR-H1 halt | `halt = 1` | Crank refused, no CPI |
| FR-U1 min dt | price-unchanged crank before `minFundDt` | HELD (round 7: tx succeeds, EVT_HOLD, market and cfg unchanged; r7: refused `tooSoon` 971) |
| FR-HOLD1 (r7) | [held Crank, open] in one transaction | succeeds; the open lands; Core not updated (r7: the trade failed with 971) |
| FR-HT1 / FR-EW1 / FR-HT0 (r7 #4, veto) | dt = 1 crank with the target ≥ the half-clamp room away; alpha 0 / 5000; an empty market | held at dt 1 (EWMA advanced to smoothSource(prev, source), tag = slot + 1), lands at dt 2 with the full clamp; empty market snaps at dt 1 (r7: landed at dt 1 on the half clamp) |
| FR-EW2 (r7 #1) | [Crank, Crank] in one transaction, alpha 5000 | the first lands, the second is held: one blend per slot (r7: the second blends again, Core 126 fails the tx) |
| FR-B2 (r7 #5) | $0.13, cap 1%/8h, maxStaleness 60 (capHold 0), flat, funding owed (fraction) | lands at dt ∈ [minFundDt, holdDt) (r7: held until holdDt) |
| LONG E1-E7, V1, V2, R1, M1, M2, S1, X1-X3 (r7) | alpha 100 / 1000 / 5000 (maxDev 10) / 10000 on steps and trends; fast sources at odd maxMove; r7 Risk $1.37 mm4; premium mult 5000 / 20000; a premium sign flip; launcher extremes mm100 / mm2 ms1500 with alpha and mult / minFundDt 600 | per attempt: the EWMA == smoothSource(previous, source), once per slot (`ewma-advances`); holds write only the EWMA; (round-7 raw-tracking and vs-Core-alone checks with slack: withdrawn in fix round 11; replaced by the T1S instance (§Theorems) and an INFO line); no zero-pay landing in the band; signed conservation; every HOLD re-derived at its own gap (tx slot) with the step it would take is one the formula holds, and its EVT_HOLD target / dt / need / fundE6 match (`every-hold-exact`, all LONG rows; kills noroom, noopnopu, dtnext0, which stay inside every lag check) |
| FR-CAD1 / FR-CAD2 / FR-K3 cadence | $0.50 0.5%/8h cap 1% every 11 slots (minFundDt 10); $5 at cap every 2 slots; $0.20 attacker every slot (minFundDt 1) | collected == ⌊formula over the span⌋ exactly, carry == remainder; every landed crank == TS formula |
| FR-K2 netting | premium flips sign | opposite accrual netted against the carry; signed paid·D + carry == signed formula |
| FR-I0 / FR-I2 | minFundDt 0 / > maxStaleness/2 | InitRelay refused `badParams` |
| FR-B0 band (r3 ATK-B0) | $0.20, 0.5%/8h, cap 1%/8h, maxStaleness 60 (Core cap over 30 slots = 0, over holdDt 53 = 1); payer cranks every slot with a moving price | cranks held; collected == ⌊formula⌋ (reviewed e7b17f4c: 0) |
| FR-HC1 half clamp (r4 #2) | $5, rate == cap, maxStaleness 20, payer cranks every slot with a source 3 bps off (half clamp 2 bps: remBudget 0 at dt 1) | halved cranks held; collected == ⌊formula⌋ (reviewed 567306a9: exempt, funding dropped) |
| FR-HC2 half clamp sibling | $100, rate == cap, source 1.9995 bps off (remBudget 5 < pCap 13 at dt 1) | same |
| FR-CAP rate = cap (r4 #7) | $5, rate == cap, every-slot cranker with a FLAT price, maxStaleness 60 | landed and held both occur; collected == ⌊formula⌋; longest landed gap < maxStaleness. NOT evidence for a moving source (r5: the claim "funding equals the formula" rested on this flat-price row); the long-run rows above are |
| FR-B1 residual | $0.13, same terms (Core cap over 53 slots = 0) | 0 collected, as stated (`capHold_zero_no_pay`) |
| RSV1 / RSV2 reserve (r5 #1) | $100, rate == cap, maxStaleness 300, source +100 bps; landing at dt ≥ 30 / at the dt = 1 half clamp (round 7: RSV2's source is +1.5 bps, inside the half clamp, because G10 holds a dt = 1 crank one half-room away) | mark = `oldP + (maxAllowed − min(pCap, owed))`, `fundE6 == min(owed, pCap) > 0` (reviewed 847c3a8d: step = maxAllowed, 0 sent) |
| RSV3 (r5 liveness; fix8 target +½ clamp + 1 atom, mutant nohalfcap) | cap per update above the whole clamp (maxMove 2, cap 1e5), rate 65535, owed > ½ clamp | reserve capped at maxAllowed/2: the mark moves exactly maxAllowed − reserve ≥ ½ clamp and sends the reserve > 0 |
| LONG L1-L9, Z1 (r5 #1, #3, #4) | 2500 every-slot attempts per scenario, ten markets at once: $100 rate = cap with a −9%/h, +9%/h and ±1 bp walk source, 0.95 cap, $5, $1, $0.13 flat at 0.999 cap, $1 5 bps cap (zero regime) | conservation; gap ≤ Σ per-landing unpaid units; relay-caused unpaid ≤ ⌊span/holdDt⌋ (printed, not a check since round 6); every landing == TS formula and reserved step (reviewed 847c3a8d: 56-67% of the formula, the bound and the reserve rows fail) |
| LONG T1, T2, K1, FT1, FT2 + round-6 checks on every LONG row (r6 veto, #2, #4) | Toly's terms ($100, maxMove 5, cap 5 bps/8h, maxStaleness 300) at rate = cap on a −9%/h trend (T1) and a ±1 bp walk (T2); $60k on Toly's terms (K1); the launcher corner maxMove 2 / maxStaleness 1500 / cap 1%/8h on −9%/h at $100 (FT1) and on −5 bp/h at $1.37 (FT2: a clamp step of 274 atoms < 2 × 256 units, so `fits` ends the hold near dt 720, before `HOLD_UNITS` or holdDt 1313) | the per-landing unpaid-units check (`held_landing_grow`, §Theorems; cut landings counted apart) and a gated landing 0; the gap check (`fundRunB_gap_le`); no landing before holdDt that moves nothing and pays nothing while funding is owed; no refused attempt with the source a full clamp step away, the next slot not fitting, or Core's cap ≥ 256 units; (the round-6 tracking check with slack ×2: withdrawn in fix round 11; replaced by the T1R instance, §Theorems) Reviewed 1c690195 (final harness): 24 checks fail (tracking and holds on L1, L3-L5, L9, T1, T2, K1, FT1; FT1 15 units on one landing; no-op landings on L6, L7) and FT2 5 (2 units on one landing, holds past `fits`, no-op landings). Mutants: notracklim (T1, T2, L4, L5, L9), nofits (FT2 only: loss 2, holds past dt 720), nok (L1, L3, L5, K1), nonoop (L6, L7) |
| SIM (r6, r7) | `tests/FeedRelayFundingSim.lean both` (CI): Toly rows, launcher corners, moving premium, EWMA alpha 100-10000 (EW1-EW9: steps and trends, maxDev 10), fast sources V1-V4, r7 Risk R1/R2, premium sign flips S1-S3 (signed conservation), crash, zero regimes, a Core-alone model (same EWMA, every slot) per row. The relay EWMA advances only on landings in `r7` mode (the r7 runtime) and on every crank, once per slot, in `new` | `new`: all assertions hold incl. ZEROPAY, CAP0WAIT and, since fix round 11, the T1R / T1S / T1H / T1H-C instances (§Theorems; RAWTRACK / VS-CORE / TRACKING / VS-K2 with slack were deleted then); `r7` (a verbatim copy of the r7 gate with the r7 EWMA) failed RAWTRACK / VS-CORE / ZEROPAY / CAP0WAIT / TRACKING in its round |
| ID-T0 (r6 LOW) | RegisterSource / InitRelay / Push / Crank with source type 0 (FEED_CUSTOM); `relayAcceptsType` evaluated on all 256 type bytes | 963 at creation, 981 at use; true only for type 1 (mutant `AcceptCustom` killed) |
| LTV-R1..R7 (r6 #5, G3) | LTV v4 `checkRelayOracle` executed natively (`ci/check-ltv-relay-native.lean`) on relay cfgs v2 / v4 / Switchboard / Chainlink / Custom, plus two controls | 1124 / 1124 / 1120 / 1120 / 1120; controls stop later (1058). Mutants `LtvNoRelayVer`, `LtvRelaySwitchboard` killed |
| VER1 (r5 #6) | a copy of a live cfg with version byte 2 | Push refused `cfgMismatch` 968; a new relay carries version 3 |
| PY1 / PY2 (r5 #6) | a copy of a live cfg (mode 0 / mode 1) whose type byte is Chainlink or Switchboard | Push / Crank refused `notPinnable` 981 before any parse (reviewed 847c3a8d: another error) |
| MM1 (r5 #2) | InitRelay mode 1 on a market with `maxMoveBps` 1 | `badParams` 963; `maxMoveBps` 2 accepted |
| ID0-ID7 identity | root init by non-authority / twice; register by stranger; keypair Pyth; Switchboard and Chainlink (valid, creator-made) registration and InitRelay (round 4: refused); wrong-owner Pyth; re-owned Pyth; retire (mode 0 Push, mode 1 Crank); fake root | 980 / refused; 974; 979 + 976; 981; 975; refused; 977; 975 |

### Custom money logic not covered by Toly's proofs (funding)
- The rate formula (deadband, multiplier, base, clamp) and the `fundE6` sizing.
- Core's cap check still bounds the worst case: a buggy relay can at most charge `maxFund8hBps` per 8h (≤ 10%), within `maxMoveBps`, in either direction. It cannot create or destroy money: Core's `applySidePay` does the transfer inside Toly's proofs.
- The relay picks the direction. A wrong sign pays the wrong side up to the cap, which is why F2 is a theorem plus an e2e row.
- Upgrade trust: same as the halt (K4: freeze or timelock).

### Launcher interaction
- Round 6 (council r6 #5, G3): LongTailVault v4 `checkRelayOracle` requires the relay cfg version `RELAY_VERSION` (1124) and the relay's own accepted type set, Pyth only (1120), before the PDA chain. The launcher does not check the version yet; patch for the launcher lane: `lanes/lean-feedrelay-fix6/launcher-relay-version.patch` (liveness only: the relay refuses an older cfg on every Push and Crank).
- Launcher v9 / v10 (462da63d / 06b68f0f; the Pyth-only rule is unchanged since v8): Pyth push sources only (`notPinnable` 1131 otherwise); the relay class needs the relay cfg owned by `cfg.feedRelayProg`, mode 1, bound to the market, guardian = `protocolOwner`, canonical age/conf/EWMA/mult terms, `minFundDt ∈ [1, 600]`, `2·minFundDt ≤ maxStaleness`, and the relay's source a live entry of the launcher's own FeedRegistry (same identity rule as the relay root). Earlier history:
- Launcher v2 `Activate` verifies the OA class. The relay class is verified by `RelayCfg` owner == `cfg.feedRelayProg` (a cfg field reserved in v2, zero until FeedRelay ships), `RelayCfg.market == mkt` and `mkt.oracleAuth == PDA["frly", relayCfg]`.
- The launcher sets `fundingCfg` at birth from a preset: `maxFund8hBps` (e.g. 100 = 1%/8h), `deadbandE6`, `baseIntE6`, `decaySlots`.
