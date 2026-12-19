updated: 2026-12-19 (r16 spec audit: every statement is a theorem signature, a named row's own assertion, or a description of what the code does; claims about external programs and deployments are deleted)
# Spec: FeedRelay (`Companions/FeedRelay.lean`): halt bit + long-tail spot source for Toly's OracleAdapter

Copy patterns from:
- OracleAdapter (OA): Custom feed format, `parseOracleFeed`, crank.
- EwmaOracle (EO): config-keyed PDA, sha256 verify (EO:174-196).
Mode 0 smoothing is **Toly's**: the OracleAdapter's own EWMA (`AdpOff.ewmaAlphaBps@288`, `ewmaMaxDevBps@304`; theorems `ewmaBlendNat_bounds` OA:236, `ewma_ratio_crank_within_clamp` OA:280) plus Core's per-update clamp (SO:211-215). Mode 1 (premium funding, below) has math of its own: `smoothSource` (an outlier clamp around the previous EWMA, then Toly's `ewmaBlendU64`), `avgPremU64` (the premium averaged over the gap) and `pricePlanU` (the reserve plan that moves the target).

## Purpose
1. **Pause / reduce-only / forced retire** for launcher markets (PRODUCT §3).
   - The guardian sets `halt = 1`, the relay stops publishing, the adapter crank fails stale (OA:421-424), and the Core mark ages.
   - With a stale oracle, opens, liquidations and hand-offs are refused, but mode-1 reduce still works (K:952-955 vs K:1018-1022): reduce-only.
   - After `maxStaleness` anyone may wind the market down (Op 14, SO:272-284).
2. **Long-tail price source**: publish a spot price from a source the adapter cannot read itself, or re-publish a Pyth push-feed price, into a Custom FEED that Toly's adapter consumes with EWMA on. Pyth push feeds are the only source type the relay accepts (fix round 4, like launcher v8; Chainlink and Switchboard are refused with `notPinnable` 981).

## Accounts / PDAs
- `RelayCfg` (client pre-created, signs init, magic "FRLY"):
  - `percProg` (mode 1: `Crank` requires the passed Core program to equal it, `progMismatch` 960, and to own the market; otherwise info);
  - `feed` (FEED account key);
  - `version` 3 (fix round 5; was 2 from fix round 3; Push / SetHalt / Crank refuse any other version, so cfgs made before the upgrade are dead: version 1 had no source identity, version 2 (the r3 build) could name Chainlink / Switchboard);
  - `sourceType` (1 Pyth V2 only since fix round 4: InitRelay refuses 2 Chainlink and 3 Switchboard with `notPinnable` 981);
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
| 0 | InitRelay | cfg(W,S), percProg, sourceAccount, guardian, feed(W,S) or market, root | source params (96 B, `rootIdx` u8 @88) | parameters fixed at init; the fields the handlers write later are `halt` (SetHalt), `lastPushSlot` and `pushCount` (Push), `ewmaPrice`, `ewmaTag`, `crankCount`, `fundCarry`, `carrySign` and `cumFundE6` (Crank); the source must be live root entry `rootIdx` (`checkSourceIdentity`); feed magic set, price 0 |
| 1 | Push | cfg(W), feed(W), sourceAccount, root | `[1]` | permissionless; `require halt == 0`; `(p, c) = OracleAdapter.parseOracleFeed(source, ...)` (imported from `Percolator.OracleAdapter`, unmodified; OA:404-426 is its Custom branch, the Pyth branch starts at OA:428); `checkSourceIdentity`; write `price=p, conf=c, publishSlot=curSlot` |
| 2 | SetHalt | cfg(W), guardian(S) | `[2, halt u8]` | guardian only; flips the bit; writes no price |
| 3 | Crank | cfg(W), market(W), sourceAccount, relayPda, percProg, root | `[3]` | mode 1 (premium funding, below); `checkSourceIdentity` on every call on an ACTIVE market (order: source type, mode, halted 961, program, market and PDA checks first and they fail the crank; then a market that is not ACTIVE is a hold before the source read, FR:2509-2525) |
| 4 | InitRoot | root(W) = PDA ["frrt"], upgrade authority(S,W; pays rent), systemProgram, relay program, its programData | `[4, pad×7, registrar, pythPushProg, ownerPyth, ownerChainlink, ownerSwitchboard]` | only the relay program's upgrade authority; creates the one root (pre-funded address: Allocate, then Assign, like RiskController InitRec); final |
| 5 | RegisterSource | root(W), registrar(S), source | `[5, type, shard u16, bump]` | registrar only; Pyth push feeds only (`notPinnable` 981 for Chainlink / Switchboard), the launcher's `RegisterFeed` identity rule (below); each account at most once |
| 6 | RetireSource | root(W), registrar(S) | `[6, idx u8]` | registrar only; final; a relay on the entry refuses (`sourceRetired` 977) at its next Push, or Crank on an ACTIVE market |

## Source identity (fix round 3: council lean-feedrelay-r3, lean-ltv-r3 veto #2; fix round 4: lean-feedrelay-r4 #3) [V: FeedRelay.lean]
- **What is pinned.** The cfg pins its source by root entry `rootIdx`: the exact account key, owner program, source type and Pyth feed id (`checkSourceIdentity`). Toly's `parseOracleFeed` (OA:410-411, 428-512) checks key, owner, format and freshness (for Pyth also the feed id); it does not check who controls the price. Who can write a registered account is not examined in this repository.
- **Rule (the launcher's `RegisterFeed` rule; entry layout identical, Launcher.lean:179-190).** Pyth push feeds only. The root's registrar registers exact accounts:
  - Pyth V2: a Full-verification `PriceUpdateV2` that is the push-oracle PDA `[shard u16 LE, feed_id]` under `root.pythPushProg` (`verifyPushPda`). The entry keeps the feed id and shard; the relay cfg pins the same feed id.
  - The account's owner must be the root's `ownerPyth` (the launcher uses an allowlist; the relay pins one owner per type in the root).
  - Chainlink and Switchboard are refused at `RegisterSource` and at `InitRelay` (`notPinnable` 981), and at every Push / Crank (`relayAcceptsType`).
- **One rule, checked.** The CI job `feedrelay` runs `ci/check-identity-rule.sh` (step "Identity rule (kernel + live-call term check + native execution)") and `ci/check-identity-mutants.sh` (step "Identity-rule mutants are killed"). What they check is in `ci/check-identity-rule.lean` and `ci/check-identity-native.lean`; this spec states no count and no result of theirs.
- **Enforced on every use.** `InitRelay`, `Push` and `Crank` require the cfg's entry to list this exact account, owner, type and Pyth feed id (`notRegistered` 976), to be live (`sourceRetired` 977), and the account to keep the owner, the discriminator / size and the feed id it was registered with (`sourceDrift` 978; for a Pyth source Toly's parser pins the same owner, key and feed id and refuses first, so `ctlState` is defence in depth). A `Crank` reaches this check only on an ACTIVE market (after the halted 961, mode, market and PDA checks, FR:2509-2522, a market that is not ACTIVE is a hold before the source read, FR:2525). A failure refuses the instruction before any write.
- **Root trust.** The root is the canonical `["frrt"]` PDA, created by the program, and `InitRoot` requires the upgrade authority's signature. `checkRoot` accepts an account only if it is owned by the program, is root-sized and has magic "FRRT". `handleRegisterSource` and `handleRetireSource` require the registrar's signature; `handleRegisterSource` writes an entry only at index `count`; `handleRetireSource` changes an entry's status only from 1 (live) to 2 (retired). `root_retired_final`, `root_entry_stable` and `root_unsigned_noop` are theorems about the model `RootM`; no lemma links `RootM` to the handlers. The magic check has no behavioural row (a zeroed program-owned account has no entries, so it fails 976 instead of 975).
- **Consumers.** `Launcher.checkRelayOracle` requires the relay cfg version `RELAY_VERSION` (Launcher.lean:2396, `badRelay`) and `LongTailVault` requires it (LongTailVault.lean:911, `badRelayVer` 1124). The relay re-checks the type on every Push / Crank (`notPinnable` 981 before any parse) and refuses a cfg whose version is not `RELAY_VERSION` (3) with `cfgMismatch` 968.
- **Not covered.** A registrar that registers a hostile feed (the registrar is whatever `InitRoot` wrote into the root).
- **Not covered: who posts to a Pyth push feed.** `Push` and `Crank` read the price held by the registered account at the call (`readSource`, `maxSourceAge`); the relay does not choose among updates.
- **Capacity.** One root holds 56 entries for the program's life: retired entries are not reused. Adding a second root page needs a program upgrade; cfg byte 347 is free for a page index. Several markets can share one registered source.

## CPIs
- Mode 0: none. The market's oracleAuth is Toly's OracleAdapter PDA; its permissionless Crank (OA:752) reads our FEED and CPIs Core Op 4 (OA:728-746).
- Mode 1: `Crank` CPIs Core Op 4 (`cpiUpdateOracle`, signed by the relay PDA). `InitRoot` makes one system-program CPI per call.

## Invariants (halt gate)
- Model theorems, about the pure model `RelayModel` (no lemma links the model to the handlers): `push_halted_noop` (PH1), `push_writes_source` (PH2), `setHalt_preserves_feed` (PH3, PH4), `pushes_halted_noop`, `price_provenance` (PROV). Their signatures are in `Companions/FeedRelay.lean`.
- Code: `handlePush` requires `halt == 0` before it reads the source or writes anything; it writes `price`, `conf` and `publishSlot` from `readSource` (the output of `parseOracleFeed`) with no other transform; `handleSetHalt` writes only `cfg.halt` (and a log line).

## Test plan (fail-first)
- e2e (port 19299): InitRelay with source = the mock Pyth feed account the M1 harness already writes (`_r9-liq9-mock.ts` + `surfnet_setAccount`).
- Toly `adapterInit` with feedType Custom (0), feed = our FEED, EWMA on. Create a market with `oracleAuth` = adapter PDA (via the launcher once v2 is in; direct `createMarket` until then). Crank works.
- `SetHalt(1)`, then: Push refused (RED row); after `maxFeedAge` the crank fails `OErr.feedStale 300`; an open trade is refused (Core 106 oracleStale); a mode-1 close succeeds; after `maxStaleness` Op 14 lands → WINDDOWN.
- `SetHalt(0)` before `maxStaleness`: trading resumes and the mark catches up within the clamp.
- RED rows:
  - a non-guardian SetHalt → refused;
  - Push with a wrong source account → refused;
  - a Push that tries to write while halted → refused.
- Theorems: the pure model `RelayModel` with PH1-PH4 as lemmas (cheap); see Invariants.

## Dependencies
- Toly's OracleAdapter (unmodified). Its parser offsets and discriminators are used by `ctlState`; the controller offsets are CL owner@10 / writer@74 and SB authority@2056 / feed_hash@2120.
- Launcher `Activate` (relay class) and `FeedRegistry`: one identity rule, compared by `companions/ci/check-identity-rule.sh`.
- LongTailVault: pins the FeedRelay program and reads `FeedRelay.CfgOff`.
- A Pyth push-oracle program (`root.pythPushProg`), pinned at `InitRoot`.

## Known conflict [V]
- Toly's PercolatorVault rejects Custom feeds (PV:530, 583, 820), and Toly's OracleAmmMatcher pins `mkt.oracleAuth` to the OracleAdapter PDA (OAM:540-566). FeedRelay markets therefore get no Toly vault/AMM liquidity.
- Default: FeedRelay is used for long-tail launcher markets with our own maker. Blue-chip markets use Pyth directly (no halt lever; gated by capital caps). **dep K5.**

## Custom money logic not covered by Toly's proofs
- Mode 0: the halt gate and the choice of source account. Since fix round 3 the source is an exact account registered by the protocol registrar.
- Mode 0 has no price math of its own: parsing is Toly's `parseOracleFeed`, smoothing the adapter's EWMA, bounds Core's clamp. Mode 1 has its own price math (see Premium funding).
- Price-trust note: an upgrade of FeedRelay can change what it writes, so it must be frozen or timelocked (K4).

## UNRESOLVED (implementer must verify, not assume)
- DEX spot sources (Raydium/Orca pools) for tokens without Pyth: account layouts must be read from the DEX's own source at a pinned SHA before any offset is coded.
- Manipulation resistance of a raw pool spot is weaker than Pyth's. The adapter's EWMA + `ewmaMaxDevBps` plus Core's clamp bound the per-slot move. Whether that is enough for long-tail is a measured question (8 Dec rule: keep smoothing).

## Premium funding (STEER stc4, 14 Dec): FundingRelay mode [V = verified at d8dee78]

Khubair wants real (premium-based) funding instead of the OracleAdapter's flat `fundingBpsPerStep`. Core needs no change.

### What Core already gives [V]
- Op 4 `UpdateOracle` (SO:179-258): the market's birth-set `oracleAuth` signs `(newPrice u64@1, fundSign u8@9, fundE6 u64@10)`.
- Core accepts `fundE6 <= fundCap`, where (SO:217-229):
  - `fundCap = min(maxFundDelta, maxAllowed - diff)`;
  - `maxFundDelta = ⌊oldPrice · maxFund8hBps·100 · min(dt, 10·72000) / (1e6 · 72000)⌋`;
  - `maxAllowed = ⌊oldPrice · effMaxMove / 1e4⌋`, where `effMaxMove` is halved when `dt == 1` and `maxMoveBps > 1` (SO:212-213);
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
  - updated by `updatePremiumEwma` (K:735-753): sample `(exec - mark)/mark` clamped to `maxMoveBps·100`, weight `min(qty/oiRef, 25%)`;
  - decayed linearly to neutral over `decaySlots` on every oracle update (SO:254-256);
  - reset to neutral when the market is empty.
  - It is Core's own perp-vs-index premium, computed inside Toly's proofs. The relay only reads it.

### Lean design (thin; reuses Core's premium and Core's own cap formula)
FeedRelay gains a second market class, **relay-as-oracleAuth** (`RelayCfg.mode = 1`):
- `oracleAuth = PDA ["frly", relayCfg, bump]` of the FeedRelay program, set at market birth by the launcher.
- `Crank` (permissionless) does four things:
  1. **Price**: reads the source with Toly's `OracleAdapter.parseOracleFeed` (imported, unmodified). It computes the clamped step with Toly's `OracleAdapter.computeCrankStep oldP feed rawMaxMove 0 0 curSlot lastSlot isEmpty`; passing `fundBps = 0` returns `(np, 0, 0)` (OA:651-693, the fund branch at OA:669 needs `fundBps > 0`), so the price path is Toly's verified function. When the source is stale it does NOT CPI: Core ages, giving reduce-only (as the halt does).
  2. **Funding rate** (signed, E6 per 8h; `relayRateU64`): with `prem = premiumEwma - PREM_ZERO`, read before the CPI (a stored word 0 reads as neutral):
     - `premAvg = avgPremU64(|prem|, dt, decaySlots)`: the premium averaged over the gap with Core's linear decay (`dt` is capped at 2^40; `decaySlots = 0` or `dt = 0` returns `|prem|`);
     - `mag = ⌊max(0, premAvg - deadbandE6) · multBps / 1e4⌋`;
     - `prem ≥ 0`: sign 0 and `rate = min(mag + baseIntE6, maxFund8hBps·100)`; `prem < 0`: sign 0 and `min(base - mag, cap)` when `base ≥ mag`, else sign 1 and `min(mag - base, cap)` (`cap = maxFund8hBps·100`);
     - `multBps` is the `InitRelay` data word u64 @72. The client sends 0 unless the caller passes one (`p.multBps ?? 0n` in `client/feedrelay.ts`); with 0 the premium term is 0 and the rate is the base alone. `Launcher.checkRelayOracle` requires `CANON_MIN_MULT_BPS` ≤ `multBps` ≤ `CANON_MAX_MULT_BPS` (5,000 to 20,000).
  3. **Funding amount** (`handleCrank`):
     - `dtCap = min(dt, 720000)`. The accrual `oldP · rate · dtCap` over `D = 1e6 · 72000` is whole units `aW` plus a fraction; it accrues only on an active market (not empty, `fundingCfg ≠ 0`) with `rate ≠ 0` and `dtCap ≠ 0`;
     - `netCarry` nets it against the stored carry `cfg.fundCarry` / `cfg.carrySign` (read as 0 on an inactive market): the same direction adds, the opposite direction subtracts and keeps the direction of the larger; the result is `oW` whole units in direction `oDir`;
     - `fundCap = min(maxFundDelta, remBudget)`, the expression of SO:221-229 (`remBudget = maxAllowed - |step|`; `maxFundDelta` is 0 when `remBudget = 0`, else `pCap`);
     - `fundSplitU`: `fundE6 = min(oW, fundCap)` (L2 `fundSplitU_eq`; `fundStep_le_cap` is the model's statement), `fundSign = 0` if `fundE6 = 0`, else `oDir`; the rest is carried (see Carry);
     - a stored carry is paid even when `rate = 0`; an empty market or `fundingCfg = 0` accrues nothing, reads the carry as 0 and sends `(0, 0)`, and a landing then stores carry 0 (the stores follow the CPI, FR:2600-2602). A held or absent crank (not ACTIVE, gate hold, `dt = 0`) writes no carry: `cfg.fundCarry` / `cfg.carrySign` keep their value, and later holders pay it once OI returns, up to `carryMaxW` and `fundCap` per landing.
  4. CPI Core Op 4, PDA-signed (same builder as EO `cpiUpdateOracle` EO:213-230, but with fund bytes 9-17 filled).
- **Skew term: none.** The relay has no skew input (no cfg field, no code). Core's OI is bilateral, so there is no aggregate trader net to read; a skew term would have to parse a designated LP portfolio's legs, which is not implemented.
- `halt` (PH1) applies to both classes: while halted, Crank never CPIs.

### Price-move budget interaction [V from SO:221-229, OA:669-677]
- Funding shares the per-update budget `maxAllowed` with the price step: Core's `fundCap = min(maxFundDelta, remBudget)` with `remBudget = maxAllowed - |step|` and `maxFundDelta = 0` once the step used the whole budget (SimpleOps:226-228). Toly's adapter has the same property (`remBudget` OA:669-677).
- The relay reserves part of the budget for the funding: see "Reserve" in the crank section below (`plan_reserve_le`, `plan_full_reserve`, `reserve_room`, `reserve_pays`, `reserve_pays_exact`). The reserve moves the mark at most `min(reserve, maxAllowed)` atoms less than Core's own clamp (`reserve_lag_le`).
- Core's time term of the per-update funding cap is `pCap = ⌊oldP · maxFund · min(dt, 720000) / (1e6·72000)⌋` (`maxFund = maxFund8hBps·100`; `maxFundDelta`, Lean `pCapNat`). Core's cap on an update is `min(pCap, remBudget)`, which is 0 once the price step used the whole move budget (see above). `pCap` is floored per update, so short gaps at a low `oldP · maxFund` give `pCap = 0`. Example: $0.50 at a 1%/8h cap gives 0.069 units/slot, so `pCap = 0` for `dt < 15`.

### Crank: funding carry, hold gate and price lag [V: FeedRelay.lean, FeedRelayVerify.lean]
Mechanism: what `handleCrank` does. Theorem statements are in §Theorems; what the sim and e2e rows assert is in §Named-row facts and §Tests. A claim backed by none of those and by no cited function is not made here. There is no fitted or empirical bound (PROD-021).
- **Carry.** `handleCrank` accrues `oldP · rate · dtCap` (numerator over `D = 1e6·72000`, `dtCap = min(dt, 720000)`) and nets it against the stored carry (`netCarry`; `netOwed_exact` is the statement about the model of that step, and no lemma links the two). It sends `fundE6 = min(oW, fundCap)` (`fundSplitU`, L2 `fundSplitU_eq`) and carries the rest in `cfg.fundCarry` with its direction in `cfg.carrySign`. The carry keeps at most `carryMaxW = min(capHold, CARRY_MAX_UNITS)` whole units, where `capHold` is Core's time term at the hold horizon (`pCap(holdDt)`, `holdDt = holdHznOf(maxStaleness)`) (`fundSplitU` keeps `min(rest, carryMaxW)`); the rest of the owed units is dropped. Only the sim and the model count dropped units; nothing on chain does (no config field, no event). A landing while the market is empty or `fundingCfg` is 0 stores carry 0.
- **Conservation and shortfall.** `fundRunB_conserve` (R-CONS) and `fundRunB_gap_le` (R-GAP): statements in §Theorems, about the unsigned run model `fundStep` (no netting, no averaging); e2e `*.conservation`, `*.gap-exact-bound`.
- **Core-inherent zero.** `pCap(dt) = ⌊oldP·maxFund·min(dt, 720000)/D⌋` is Core's cap. When `dt * (oldP * mf) < D` it is 0 (`pCap_zero_below_G`), and `fundCap` is then 0, so `fundE6` is 0; the same for every `dt ≤ maxStal` when `maxStal * (oldP * mf) < D` (`pCap_unfundable`). This is Core's cap, not a relay choice.
- **Hold or land.** A crank that passes the source checks either lands (Core Op 4 CPI) or holds (success, no CPI, `EVT_HOLD` 127; only the relay EWMA and its slot tag are written: e2e `*.holds-write-only-ewma`). It holds exactly when `crankHoldsU`: `dt = 0`, or `near` and `gateRefusesU` refuses (L6 `crankHoldsU_eq`, L1 `gateRefusesU_eq`, `crank_same_slot_held`). `near` is `nearU` (target less than `H = ⌈oldP·5/10⁴⌉` atoms from the mark, L8 `nearU_eq`) or the far tracking hold `farTrackU` (L10 `farTrackU_eq`). `H` is 5 bp rounded up to a whole atom: 10 bp at 1000 atoms, 67 bp at 150 atoms. A crank on a market that is not ACTIVE is a hold only after the earlier checks pass: the source type, mode, halted (961), program, market and PDA checks run first and fail the crank (FR:2509-2522), and the status hold is FR:2525. So after `SetHalt(1)` and then WINDDOWN, a bundled [crank, close] fails 961 as a whole transaction, and a close alone works; with the relay un-halted the crank holds and the bundle closes (e2e FR-NA1).
- **Reserve.** Before Toly's `computeCrankStep` the price plan (`pricePlanU`, L5 `pricePlanU_eq`) pulls the target back by the reserve `reserveOf = min(pCap, oW, maxAllowed/2)` (`plan_reserve_le`; `reserveOf_eq`: it is `min pCap oW` when `2 * pCap ≤ maxAllowed`), cut so that the mark ends at most `lc = min(H, maxAllowed/2)` behind the target (`H` as in Hold or land). When `dist + reserveOf ≤ maxAllowed + lc` the reserve is the whole `reserveOf` (`plan_full_reserve`). With `2 * pCap ≤ maxAllowed` and a full reserve, Core's remaining budget lets the landing send `min(oW, pCap)` (`reserve_room`, `reserve_pays`, `reserve_pays_exact`; those three are stated for the reserve `min pCap oW` and the premise `pCap ≤ maxAllowed`). With `dist > maxAllowed + lc` the reserve is 0: a landing then moves Core's full clamp, `remBudget` is 0, `fundE6` is 0, and the owed units go to the carry up to `carryMaxW` (e2e FR-RB1).
- **Tracking theorems** T1H `trk_hold_dist_bound`, T1H-C `relay_vs_core_alone`, T1R `trk_gate_run_bound`, T1S `trk_raw_bound`: statements, premises and scope in §Theorems.
- **Far tracking hold** (`farTrackU`, L10 `farTrackU_eq`): applies to a halved crank (dt = 1 and Core `maxMoveBps > 1`) on a non-empty market whose plan has `trackLim`; its remaining conditions are the inequalities of `farTrackU` (read the function). It is one of the two ways `near` is true (see Hold or land), so the crank is held only if `gateRefusesU` also refuses it. What a held slot costs, from a state with `s.2 = 0` (premise `h0`): `far_hold_cost` (§Theorems).
- **Named rows and lag outside the theorems' premises:** §Named-row facts.
- **Hold horizon.** The runtime uses `holdHznOf ms = ms − max(max(1, ms/8), min(ms/2, 300))` (L9 `holdHznOf_eq`); its theorem is G16 `hold_tolerance` (§Theorems); e2e `*.within-horizon`. The heartbeat window: `relay_heartbeat_window_hzn` (its own Lean statement; not one of the §Theorems guarantees).
- **Bounds.** `InitRelay` (mode 1) requires `1 ≤ minFundDt ≤ maxStaleness/2` (`minFundDtOk`, `minFundDtOk_eq_launcher`; e2e FR-I0 / FR-I2).
- **Premium over a held gap.** A landing's rate is computed once, from Core's stored `premiumEwma` at the landing, averaged over the gap with Core's own linear decay (`avgPremU64`; its model is `avgPremAbs` with `avgPrem_le`, and no lemma links the two). Core decays the premium at the end of each update, so the total charged depends on cadence, and the direction of the effect depends on the config. Figures from a model of the rate (`relayRateU64`, FR:2457-2480) and Core's decay: no trades, decaySlots 100, a 200-slot span, one crank at the end against a crank every slot, multiplier 10000, oldP $100, no carry limit; the model is not a theorem and is not run in CI. With deadband 0, base 0 and no binding cap the every-slot total is 1.61x one crank at premium 1000 and tends to 1.72x as the premium grows (1.72x from premium 100000). Counter-cases (premium 1000 unless stated): deadband 300 gives one crank 0 units against 43.7 units every slot; base 500 gives 1.205x; a binding cap (premium 10000, cap 5000) gives 1.408x; a negative premium with base 1500 gives 0.877x (every-slot cranks charge less). So no general ratio is claimed. This is Core semantics; `fundE6` stays within `fundCap`.

### Theorems cited by FeedRelay (canonical statements, fix round 12)

Each block below copies the Lean signature and the model
definitions it mentions VERBATIM (`file:line` is where the text sits at this round's source; no CI check compares the copy with the source).
A theorem's guarantee is its Lean signature with every
hypothesis, nothing less. Where a block carries a "Reading" line, the line is an aid; the signature governs.


Scope of this section: the theorems that the other FeedRelay files cite. Mechanism lemmas (the plan lemmas P1-P5, reserve lemmas, link lemmas L1-L10, K-lemmas) are stated by their own Lean docstring and signature in `FeedRelay.lean`; the bullets of the Crank section name them and add no premise to them.

Scope of the run-model theorems (T1H, T1H-C, T1R, T1R-C, T1S, T1S0, T1, T2, far_hold_cost): the RUN MODEL `gStep` (an every-slot keeper: one crank in every slot). A keeper that misses a slot is outside
every one of them. G10 `gate_halved_tracking_held` and G15 `crankHolds_near` are statements about ONE crank's decision (`gateRefuses`, `crankHolds`; no run model, no cadence); their signatures govern. No lemma states that `handleCrank`'s whole state step is `gStep`; the runtime pieces equal the model (L1
`gateRefusesU_eq`, L5 `pricePlanU_eq`, L6 `crankHoldsU_eq`, L8 `nearU_eq`, L9 `holdHznOf_eq`, L10 `farTrackU_eq`). "PROVEN" means
kernel-checked (`lake build --wfail`; `ci/axioms.sh` prints the axioms of every theorem and CI runs it on every `Companions/*.lean`; the committed `logs/axioms-feedrelay-r16.log`, made by `AXIOMS_FILES="Companions/FeedRelay.lean Companions/FeedRelayVerify.lean" ci/axioms.sh`, lists every theorem of those two files, standard axioms only) for this signature and nothing more.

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

- **Counter-example rows** (assert that "relay lag ≤ Core-alone lag + H" is FALSE on the row). Sim: ATK (48 rows from the council r10 traces: the 40 at maxMove 3-11 are counter-examples; the 8 at maxMove 100 are not and are not named), CTRL (4, far hold off in the sim), ZZ (6), TINY (4, 150-1000 atoms), LIN (2), REV-L (4 rows, mm5, −2.3 bp/slot: three fall 500 / 1000 / 2000 slots and then go back 13% of the fall, with excess 145.9 / 291.9 / 572.4 bp; the fourth, REV-L1000 `back1000`, goes back 100% of a 1000-slot fall; on the 1000-slot row that goes back 13% the relay's largest lag, 2671393 atoms = 325.2 bp, is above Core alone's, 2421060 atoms, and its average is lower, 14.2 vs 94.9 bp). That is 60 rows. Sim `r10claim` (also run inside `both`, so in CI) has 61 rows: these 60 plus FAR-EDGE (1 row, LIN p137000 mm2 v14, 14 atoms), which breaks only the round-10 far bound, not "lag ≤ Core-alone lag + H". The e2e prints the same quantity as a NOTE (`*.vs-core-alone-h-counter` on REV5, REV3, ZZ11, TINY, REVL) and does not assert it.
- **FALL rows** (council r11 #1: the source falls `⌊fF(mark)/2⌋` every slot, funding at the cap). Row selection: ONLY odd maxMove. Sim: 3 Attacker rows (3000 slots at mm5 / mm7 $100, mm9 $123.456789) and 12 Risk rows ($100 mm5 / mm7 / mm9, falling 1000-8000 slots, then 200 flat) = 15 rows; e2e FALL5, FALL7, FALL9 (adaptive to the live mark, per attempt) = 3 rows. Asserted on these 18 rows only: the relay's largest lag ≤ Core alone's largest lag (sim mm9 8000 slots: relay 302.7 bp, Core alone 4.39M atoms, average 80.9 vs 2457.1 bp). Not asserted: relay lag ≤ Core-alone lag at every slot (it fails on 3-5 early slots of every FALL row, first at slot 1, where the relay holds and Core alone moves). NOT claimed at even maxMove: no even-maxMove FALL row is in the sim or the e2e.
- **FARB deleted** (fix round 11, PROD-021). The round-10 far-regime bound was fitted to the sim and is not claimed. No far-regime bound replaces it. What is stated in the far regime is `far_hold_cost` (one held slot) and the named rows' printed lags.
- **Funding at Core's speed limit (G8X, sim).** 128 rows ($100 / $1.37 × maxMove 2/4/20/100 × cap 1% / 5 bp per 8h × fall / rise at the dt = 1 half clamp × 4 run lengths). Core alone pays 0 units on all 128 rows (each line prints `Core alone 0`). At the row's START price (the price moves along each row, so this says nothing about later slots): Core's time term `pCap(1)` is 0 on the 96 rows at $1.37 or at 5 bp per 8h (`oldP · maxFund < 1e6·72000`) and above 0 on the 32 rows at $100 and cap 1%. The relay pays more than 0 units on 65 of the 128 rows and 0 on 63; these counts come from running `FeedRelayFundingSim.lean both`, they are not asserted by the sim; the share of the formula the relay collects ranges from 0% to 99.9959% by row (table: sim `G8X SWEEP`). The sim asserts `relay paid ≥ Core alone paid` on each row, which cannot fail while Core alone is 0. No per-maxMove lag figure is claimed.
- **Cut landings.** The sim and the e2e classify a landing whose price step took Core's move budget below the reserve (units beyond the budget go to the carry up to `carryMaxW = min(capHold, CARRY_MAX_UNITS)`; `fundSplitU` drops the rest, at a cut landing as at any landing) as `cut`, count its unpaid units apart (carried or dropped; sim `cut=`, e2e `*.loss-per-landing` line) and leave it out of the per-landing check. `held_landing_grow` (§Theorems R2) is stated for the landing on the full reserve; no per-landing bound is claimed for a cut landing (a sim row prints `cut=106339/8642L`).
- **G8 sweep (G8-T, sim).** 4 rows (G8-T2500 / T4500 / T9000 / T18000: $100, maxMove 2, cap 1% per 8h, maxStaleness 1500, source falling 1.0 bp per slot, rate = cap). The sim line `G8 SWEEP` prints `ok` only when the relay's total paid is the same on all 4 rows (one lump: it does not grow with the run length) and is at least Core alone paid and the cadence-2 paid on each row; otherwise it prints `NOT-A-LUMP` or `BELOW-CORE`. That is all the sim asserts here; the printed amounts are not a bound.
- **Prose lock: stated limits** (what `ci/check-funding-claims.py` does not see). Lean and TS strings of 1-2 words; the Lean string concatenation `++` (a sentence built from short pieces); U+200B and U+2800 joins between words; in TS, a division after a member access such as `a.of / 2` and `1./2`, which the lexer can read as a regex start, and U+2028 inside a `//` comment (it ends the line for TS, not for the lexer). Code changes are caught by the strip check against the audit pin 8e5c4965, unless the hash pin is regenerated. The sim label of Z1 ("tracking-priority zero") is code and stays as printed; its result is paid 3 of 199 units. Spec text outside the allow-list section is not registered; it is reviewed by hand.

### Funding-claim allow-list (PROC-040 v2, 19 Dec 2026; checked by `ci/check-funding-claims.py`)

Rule: each comment line, each TS string literal and each Lean string literal of 3+ words in the scoped FeedRelay sources (the checker header lists them), and each line of this section (its heading and sub-headings included), is registered by its exact text and occurrence count in `ci/feedrelay-prose.tsv` with a class: POINTER, PLAIN, OUTPUT (Lean strings) or FC-n. The lock lists the lines of a file in the order of their first occurrence: a registered line moved to another place fails until the lock is regenerated.
A comment line of class FC-n is `[FC-n]` and the sentence of row FC-n of the table, word for word; a Lean string of class FC-n holds the row id and the quoted assertion, and no other text that the screen reads as a claim. Each row names exactly one theorem (`thm:<name>`) or sim row (`row:<id>`).
For a theorem the premises cell quotes, verbatim, every premise binder of the Lean signature (any binder that does not bind data: hypotheses, capitalised Prop binders, instance binders) and no other, plus `spec §Theorems <id>` when the theorem has one or the phrase `no §Theorems id, stated by its own Lean signature`; the conclusion cell is the Lean text after the binder colon, and the sentence is exactly `<name>`: if `P1` and `P2`, then `C`. For a row the premises cell is exactly `the <N> named rows of "<label>" only`, with `<label>` a bold item label of this spec; the conclusion cell is the assertion text found on one sim / e2e line with the row id, and the sentence is exactly `<id>: <assertion>`.
A row is true as stated or it is deleted. `e2e/feedrelay-*.ts` are not in this scope (hash-bound to committed evidence).

| id | sentence (exact) | theorem / row | premises | conclusion |
|---|---|---|---|---|
| FC-1 | `pCap_zero_below_G`: if `dt * (oldP * mf) < FUND_DEN_NAT`, then `pCapNat oldP mf dt = 0`. | thm:pCap_zero_below_G | `(h : dt * (oldP * mf) < FUND_DEN_NAT)`; no §Theorems id, stated by its own Lean signature | `pCapNat oldP mf dt = 0` |
| FC-2 | `pCap_unfundable`: if `maxStal * (oldP * mf) < FUND_DEN_NAT`, then `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0`. | thm:pCap_unfundable | `(h : maxStal * (oldP * mf) < FUND_DEN_NAT)`; no §Theorems id, stated by its own Lean signature | `∀ dt, dt ≤ maxStal → pCapNat oldP mf dt = 0` |
| FC-3 | G8X: relay paid >= Core alone paid on every row | row:G8X | the 128 named rows of "Funding at Core's speed limit (G8X, sim)" only | `relay paid >= Core alone paid on every row` |
| FC-5 | G8 SWEEP: lump then 0 at Core's speed limit | row:G8 SWEEP | the 4 named rows of "G8 sweep (G8-T, sim)" only | `lump then 0 at Core's speed limit` |

### Conflict with Toly's AMM liquidity [V]
- `OracleAmmMatcher` pins `mkt.oracleAuth` to the OracleAdapter PDA by sha256 (OAM:540-566, :719-724). `PercolatorVault` builds on OAM slots and rejects Custom feeds (PV:530, 583, 820).
- So a **relay-as-oracleAuth market can never use Toly's AMM/Earn vault**. On launcher markets, premium funding and Toly's AMM liquidity are mutually exclusive per market.
- **Reversible default (keeps current product behaviour where it exists):**
  - majors with Toly AMM/Earn use the OracleAdapter class (flat `fundingBpsPerStep`; funding sign follows the mark-vs-spot gap, so it already acts as a crude premium);
  - long-tail / own-maker launcher markets use the relay class with premium funding.
- **dep K5 (new sub-item K5b)**: whether majors should give up Toly AMM for premium funding.
- An upstream OracleAdapter premium mode would allow both. That is Toly's repo: draft only, Needs Khubair.

### Funding model theorems F1-F5 (carry-free model; no lemma links it to the code)
The theorems below are about the pure `Nat` model `coreFundCap`, `relayRate`, `relayFund` (definitions verbatim below). The model has NO stored carry, NO netting of an accrual against a carry, NO premium averaging and NO reserve. No lemma links it to `handleCrank`. They state nothing about what the relay sends on chain; that is the Funding amount and Carry text above. The runtime pieces that ARE linked to a model are the L-lemmas (`fundSplitU_eq`, `gateRefusesU_eq`, `pricePlanU_eq`, ...).

`Companions/FeedRelay.lean:238`
```lean
def coreMaxFundDelta (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  if min dt (SLOTS_8H_NAT * 10) = 0 ∨ remBudget = 0 then 0
  else oldP * (maxFundE6 * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT)
```

`Companions/FeedRelay.lean:242`
```lean
def coreFundCap (oldP maxFundE6 dt remBudget : Nat) : Nat :=
  min (coreMaxFundDelta oldP maxFundE6 dt remBudget) remBudget
```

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
  else min (oldP * (rate * min dt (SLOTS_8H_NAT * 10)) / (POS_SCALE_NAT * SLOTS_8H_NAT)) capCore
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

### Tests (fail-first; e2e port 19299, plus LiteSVM later; round-6 rows below LONG)
| row | setup | expect |
|---|---|---|
| FR-S1 sign | trades at exec > mark until `premiumEwma > PREM_ZERO + deadband` | Crank gives `fundSign = 0`; long capital falls, short capital rises by the same amount ± ADL dust; conservation holds |
| FR-S2 sign | exec < mark | `fundSign = 1`, shorts pay |
| FR-Z1 empty | no OI | `(0, 0)` |
| FR-C1 cap | premium ≫ cap, large dt | `fundE6 == fundCap` |
| FR-C2 budget (round 5; round 8: source +5 bps, one clamp step, inside clamp + lc) | source one clamp step away at rate with funding due | the mark moves `maxAllowed − reserve`, `reserve = min(pCap, owed)`, and `fundE6 == reserve > 0` on the same crank; nothing dropped; the next crank pays the rest (cumulative == formula) |
| FR-RB1 / FR-RB2 (r8 #2) | source +100 bps (beyond clamp + lc) / clamp + lc − 3 atoms, funding owed | RB1: the mark moves Core's full clamp, 0 sent, the owed units go to the carry (the row asserts carry == the model's formula, which includes the carry limit; r8: clamp − reserve, reserve paid); RB2: reserve cut to 3, the mark ends exactly lc behind. FR-RB3: the next landing after RB1 (173 units carried, more than Core's cap) one clamp step away reserves min(Core's cap, lc) = 55, not the owed 173: mark moves clamp − 55, sends 55. FR-RB4: FR-RB2 at maxMove 20 bps, where lc = 5 bps < clamp/2 = 10 bps: reserve cut to 3, mark ends exactly 5 bps behind |
| FR-SS1 / FR-SS2 (r8 #1, G6) | [crank, crank] / [crank, crank, open] in one transaction on a +3% source | succeeds, one landing, the second crank logs EVT_HOLD with dt 0; the open lands |
| FR-NO1 / FR-NO2 / FR-NR1 (r8 #3) | flat crank owing nothing; flat crank paying; dt = 1 crank one atom inside the half clamp, past the reserved room | NO1 / NO2 land; NR1 held at dt 1 |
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
| FR-B0 band | $0.40, 0.5%/8h, cap 1%/8h, maxStaleness 60 (`holdSlots(60)` = 30; Core's cap over 18 slots is 1 unit, over 17 it is 0); payer cranks every slot with a moving price | `FR-B0.band-held`: regime `held`, some cranks held; `FR-B0.collects-formula`: collected == ⌊formula⌋, carry == remainder |
| FR-B0R residual | $0.20 (the r3 ATK-B0 market), same terms (G = 36, above `holdSlots(60)`) | `FR-B0R.residual-as-stated`: collected 0 of a formula above 0 (the stated residual; Lean `capHold_zero_no_pay`) |
| FR-HC1 half clamp (r4 #2) | $5, rate == cap, maxStaleness 36, payer cranks every slot with a source 3 bps off (half clamp 2 bps: remBudget 0 at dt 1); carry allowed | `FR-HC1.halved-cranks-held`: some halved cranks held and collected + carried whole units == ⌊formula⌋ (`paid + carryUnits == ideal`) |
| FR-HC2 half clamp sibling | $100, rate == cap, maxStaleness 36, source 1.9995 bps off (remBudget 5 < pCap 13 at dt 1); carry allowed | `FR-HC2.halved-cranks-held`: same check |
| FR-CAP rate = cap (r4 #7) | $5, rate == cap, every-slot cranker with a MOVING price (`move: true`), maxStaleness 106 (`holdSlots(106)` = 53) | `FR-CAP.collects-formula`: collected == ⌊formula⌋; `FR-CAP.steady-state`: landed and held both occur, longest landed gap ≤ `holdSlots(106)` |
| FR-CAP60 | the same at maxStaleness 60 (`holdSlots(60)` = 30), carry allowed | `FR-CAP60.no-unit-dropped`: collected + carried whole units == ⌊formula⌋; `FR-CAP60.steady-state`: landed and held both occur, longest landed gap ≤ `holdSlots(60)` |
| FR-B1 residual | $0.13, maxStaleness 60 (Core's cap over `holdSlots(60)` = 30 slots is 0) | `FR-B1.residual-as-stated`: collected 0 of a formula above 0, as stated (`capHold_zero_no_pay`) |
| RSV1 / RSV2 reserve (r5 #1) | $100, maxStaleness 300. RSV1: rate 0.95 cap, source one full clamp step (+5 bps) away, landing at dt ≥ 30. RSV2: rate 0.5 cap, the second crank at the dt = 1 half clamp, source 1.5 bps away | `RSV*.price-leaves-room`: the mark moves `maxAllowed − reserve` (`reserve = min(pCap, owed, maxAllowed/2)`, less than `maxAllowed`), and `fundE6` sent == `min(owed, Core's cap)` > 0 |
| RSV3 (r5 liveness; fix8 target +½ clamp + 1 atom) | cap per update above the whole clamp (maxMove 2, cap 1e5), rate 65535, owed > ½ clamp | reserve capped at maxAllowed/2: the mark moves exactly maxAllowed − reserve ≥ ½ clamp and sends the reserve > 0 |
| LONG L1-L9, Z1 (r5 #1, #3, #4) | 2500 every-slot attempts per scenario, ten markets at once: $100 rate = cap with a −9%/h, +9%/h and ±1 bp walk source, 0.95 cap, $5, $1, $0.13 flat at 0.999 cap, $1 5 bps cap (Z1; the sim label reads "tracking-priority zero", but its printed result is paid 3 of 199 units, 1.5%: the label is not a result) | conservation; gap ≤ Σ per-landing unpaid units; relay-caused unpaid ≤ ⌊span/holdDt⌋ (printed, not a check since round 6); every landing == TS formula and reserved step |
| LONG T1, T2, K1, FT1, FT2 + round-6 checks on every LONG row (r6 veto, #2, #4) | Toly's terms ($100, maxMove 5, cap 5 bps/8h, maxStaleness 300) at rate = cap on a −9%/h trend (T1) and a ±1 bp walk (T2); $60k on Toly's terms (K1); the launcher corner maxMove 2 / maxStaleness 1500 / cap 1%/8h on −9%/h at $100 (FT1) and on −5 bp/h at $1.37 (FT2: a clamp step of 274 atoms < 2 × 256 units, so `fits` ends the hold near dt 720, before `HOLD_UNITS` or holdDt 1200 = `holdHznOf(1500)`) | the per-landing unpaid-units check (`held_landing_grow`, §Theorems; cut landings counted apart) and a gated landing 0; the gap check (`fundRunB_gap_le`); no landing before holdDt that moves nothing and pays nothing while funding is owed; no refused attempt with the source a full clamp step away, the next slot not fitting, or Core's cap ≥ 256 units; (the round-6 tracking check with slack ×2: withdrawn in fix round 11; replaced by the T1R instance, §Theorems) |
| SIM (r6, r7) | `tests/FeedRelayFundingSim.lean both` (CI): Toly rows, launcher corners, moving premium, EWMA alpha 100-10000 (EW1-EW9: steps and trends, maxDev 10), fast sources V1-V4, r7 Risk R1/R2, premium sign flips S1-S3 (signed conservation), crash, zero regimes, a Core-alone model (same EWMA, every slot) per row. The relay EWMA advances only on landings in `r7` mode (the r7 runtime) and on every crank, once per slot, in `new` | `new`: all assertions hold incl. ZEROPAY, CAP0WAIT and, since fix round 11, the T1R / T1S / T1H / T1H-C instances (§Theorems; RAWTRACK / VS-CORE / TRACKING / VS-K2 with slack were deleted then) |
| ID-T0 (r6 LOW) | RegisterSource / InitRelay / Push / Crank with source type 0 (FEED_CUSTOM); `relayAcceptsType` evaluated on all 256 type bytes | 963 at creation, 981 at use; true only for type 1 |
| LTV-R1..R7 (r6 #5, G3) | `LongTailVault.checkRelayOracle` executed natively (`ci/check-ltv-relay-native.lean`) on relay cfgs v2 / v4 / Switchboard / Chainlink / Custom, plus two controls | 1124 / 1124 / 1120 / 1120 / 1120; controls stop later (1058) |
| VER1 (r5 #6) | a copy of a live cfg with version byte 2 | Push refused `cfgMismatch` 968; a new relay carries version 3 |
| PY1 / PY2 (r5 #6) | a copy of a live cfg (mode 0 / mode 1) whose type byte is Chainlink or Switchboard | Push / Crank refused `notPinnable` 981 before any parse |
| MM1 (r5 #2) | InitRelay mode 1 on a market with `maxMoveBps` 1 | `badParams` 963; `maxMoveBps` 2 accepted |
| ID0-ID7 identity | root init by non-authority / twice; register by stranger; keypair Pyth; Switchboard and Chainlink (valid, creator-made) registration and InitRelay (round 4: refused); wrong-owner Pyth; re-owned Pyth; retire (mode 0 Push, mode 1 Crank); fake root | 980 / refused; 974; 979 + 976; 981; 975; refused; 977; 975 |

### Custom money logic not covered by Toly's proofs (funding)
- The rate formula (deadband, multiplier, base, clamp) and the `fundE6` sizing.
- Core's own check refuses a `fundE6` above its `fundCap` (SO:217-229); the relay's `fundE6` is `min(oW, fundCap)` by `fundSplitU` (L2 `fundSplitU_eq`). What Core does with an accepted `fundE6` is Core's code, not examined here.
- The relay picks the direction: `fundSign` is the direction of the netted owe (`oDir`), or 0 when `fundE6` is 0 (e2e FR-S1, FR-S2, FR-K2).
- Upgrade trust: same as the halt (K4: freeze or timelock).

### Launcher interaction
- `LongTailVault.checkRelayOracle` requires the relay cfg version `RELAY_VERSION` (`badRelayVer` 1124, LongTailVault.lean:911) and the relay's own accepted type set, Pyth only (1120), before the PDA chain (CI: `ci/check-ltv-relay-native.lean`, row LTV-R1..R7).
- `Launcher.checkRelayOracle` (Launcher.lean:2390-2421) requires the cfg version `RELAY_VERSION` (`badRelay`) and, for the relay class: Pyth push sources only (`notPinnable` 1131 otherwise); the relay cfg owned by `cfg.feedRelayProg`, mode 1, bound to the market, guardian = `protocolOwner`, canonical age / conf / EWMA terms, `multBps` within `CANON_MIN_MULT_BPS`..`CANON_MAX_MULT_BPS`, `minFundDt` within `CANON_MIN_FUND_DT`..`CANON_MAX_FUND_DT` and `2·minFundDt ≤ maxStaleness`, and the relay's source a live entry of the launcher's own FeedRegistry (same identity rule as the relay root).
