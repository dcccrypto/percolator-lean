# feed-relay (companion index)

The FeedRelay companion follows the reference layout (one Lean file per program under `Companions/`), so its files live in the shared package, not in this directory:

| what | path (under ~/leanmig/companions) |
|---|---|
| program (Lean, theorems, runtime) | `Companions/FeedRelay.lean` (module `Companions.FeedRelay`) |
| TS client (builders + parsers) | `client/feedrelay.ts` |
| build + certify ELF (lean-svm 4adb202, `--certify`) | `build-feedrelay.sh` -> `build/percolator_feed_relay.so` |
| RED mutants | `make-variants-feedrelay.sh` -> `build/feedrelay_*.so` |
| e2e harness (own port 19299) | `e2e/e2e-feedrelay.sh`, scenario `e2e/feedrelay-e2e.ts` |
| logs / evidence | `logs/elf-feedrelay-*.log`, `logs/axioms-feedrelay.log`, `e2e/out/feedrelay-*/` |
| spec (contract) | ~/orch-lab/kb/lean/specs/feed-relay.md |
| result | ~/leanmig/lanes/lean-co-feed-relay/RESULT.md |

## Fix round for council lean-feedrelay-r1 (14 Dec 2026)

Lane `lean-feedrelay-fix`: ELF `build/percolator_feed_relay.so` (new sha in the lane RESULT), reviewed ELF kept as `build/reviewed-feedrelay-2ecefa40.so` for RED runs.
New cfg fields (mode 1): `fundCarry` u64 @336, `carrySign` u8 @344 (offsets of every older field unchanged). New mutants: `nocarry nocapgate noinitbound nomingate nodeadband nodecay nocarrydir` (`make-variants-feedrelay.sh`, `e2e/red-feedrelay.sh`).
Result: ~/leanmig/lanes/lean-feedrelay-fix/RESULT.md.

## Fix round 2 for council lean-feedrelay-r2 (14 Dec 2026)

Lane `lean-feedrelay-fix2`: ELF `build/percolator_feed_relay.so` sha256 `e7b17f4c…` (`ci/feedrelay-elf-hashes.txt`, rebuild check `ci/check-feedrelay-elf.sh`); reviewed ELF `build/feedrelay-fix1-8eb83fd0.so` for RED runs.
Same cfg layout (352 B). `fundCarry` @336 now holds the FULL unpaid numerator (whole units + fraction, at most `capHold` whole units), netted by sign with `carrySign` @344.
Crank gate: cap hold until `maxStaleness / 2` (superseded in round 3 by `holdDtOf maxStaleness = maxStaleness - max(1, maxStaleness/8)`; not `minFundDt`); `minFundDtOk` = `1 <= minFundDt <= maxStaleness / 2` (InitRelay; launcher patch handed to lean-launcher-fix2).
New mutants: `holdatmin nofullcarry nonet nonetdir noinitmin` (`nocarrydir` retired: netting replaced direction drop). Relay ELF sha256 is in every e2e log (`hash-gate.txt`, `relay-elf.sha256`, row `C0.relay-elf-hash`).
Result: ~/leanmig/lanes/lean-feedrelay-fix2/RESULT.md.

## Fix round 3 for councils lean-feedrelay-r3 + lean-ltv-r3 veto #2 (15 Dec 2026)

Lane `lean-feedrelay-fix3`: ELF `build/percolator_feed_relay.so` sha256 `567306a9…` (`ci/feedrelay-elf-hashes.txt`); reviewed ELF `build/feedrelay-fix2-e7b17f4c.so` for RED runs.
- Source identity: one relay root PDA `["frrt"]` (`InitRoot` op 4, upgrade authority only), `RegisterSource` op 5 / `RetireSource` op 6 by the root's registrar.
  - Round 3: the rule of launcher v7 `FeedRegistry` (Pyth = push-oracle PDA; Chainlink owner + writer snapshot; Switchboard authority + feed_hash snapshot). Superseded in round 4: Pyth only (below).
  - `ci/check-identity-rule.lean` kernel-checked the layout, the offsets and `ctlState` (round 4 adds the accepted types and a text check, below).
- InitRelay / Push / Crank take the root as their last account and require a live, unchanged entry `cfg.rootIdx` (u8 @346; cfg `version` 2).
- Hold window: `holdDt = maxStaleness - max(1, maxStaleness/8)` (was `/2`).
- New mutants: `noidinit noiduse noctl noretire nopushpda noupgauth noregistrar noownertype nodup norootmagic holdhalf`. `e2e/red-feedrelay.sh` runs them in `JOBS` parallel lanes.
- Launcher v7 + this relay: `e2e/launcher-relay-e2e.fr3.ts`.
Result: ~/leanmig/lanes/lean-feedrelay-fix3/RESULT.md.

## Fix round 4 for council lean-feedrelay-r4 (15 Dec 2026, FAIL 5.83, 0 vetoes)

Lane `lean-feedrelay-fix4`; reviewed ELF for RED runs: `567306a9…` (the round-3 head). Cfg layout and version unchanged (352 B, version 2).
- A halved crank (dt = 1 under Core's half clamp) is refused before `holdDt` unless Core's `fundCap` pays its new whole units (`halfClamp_gated`). Before, an every-slot payer was exempt when `remBudget = 0` or `remBudget < pCap` and dropped funding.
- Pyth push feeds only, like launcher v8: `RegisterSource` and `InitRelay` refuse Chainlink / Switchboard (`notPinnable` 981). `ci/check-identity-rule.sh` (CI) fails when the relay and `Launcher.lean` differ on accepted types, the Pyth registration checks, `verifyPushPda`, the entry layout or `ctlState`.
- The crank gate and the funding split are the pure `gateRefusesU` / `fundSplitU`, proved equal to the Nat model (`gateRefusesU_eq`, `fundSplitU_eq`); `drop_needs_exempt_or_shrunk` states when a gated crank can still drop (the price fell under the carry).
- Stated, not closed: the `capHold = 0` band (round-4 wording "accepted, Core-inherent" is WRONG and superseded: the band is the relay's choice of freshness over funding, see round 6 "Core-inherent, exactly"; since round 7 a flat crank there is not held by the no-op rule; `fundingRegime` returns `residual`) and the rate = cap steady state (the hold is the normal state; spec "Price lag at rate = cap").
- New e2e rows FR-HC1, FR-HC2, FR-CAP; ID3 / ID4 are now refusal rows. New mutants: `nohalfhold halfzeroonly nopythonlyreg nopythonlyinit acceptall`; `noctl` is retired (equivalent: the parser's own pins refuse first).
- CI still runs no e2e (needs surfpool and Toly's deploy runbook): the committed GREEN runs are builder-run evidence and the council's repro is the independent check.
- Open for other lanes (STEER notes): LTV should drop Switchboard relays and require relay cfg version 2.
Result: ~/leanmig/lanes/lean-feedrelay-fix4/RESULT.md.

## Fix round 5 for council lean-feedrelay-r5 (15 Dec 2026, FAIL 5.5, 0 vetoes)

Lane `lean-feedrelay-fix5`; reviewed ELF for RED runs: `847c3a8d…` (the round-4 head, `lanes/lean-feedrelay-fix5/base/relay_847c3a8d.so`). Cfg layout and size unchanged (352 B); `RELAY_VERSION` is 3 (cfgs of earlier builds are refused).
- **Funding reserve in the price step (HIGH 1).** Core pays funding only out of the move budget the price step leaves. Until round 4 the landing crank after a hold took the whole budget when the source had moved a clamp step, paid little, and at `rate = cap` the carry filled and was dropped ($100, maxMove 5, maxStaleness 300, cap 1%/8h, -9%/h: 192002 of 342149). `handleCrank` now pulls the target back by `reserve = min(pCap, owedWhole, maxAllowed/2)` atoms before Toly's `computeCrankStep` (`reserveOfU`, `reserveTargetU`), so Core's remaining budget covers what it can pay: the same case pays 99.9%, nothing dropped. The mark lags Core's clamped target by at most `reserve` (`reserve_lag_le`); the half-budget cap keeps the mark moving whatever the funding terms (`reserve_progress`).
- **The residual, exactly (MED 3, 4).** `fundRunB_gap_le`: over any run of landed cranks the shortfall is at most `floor(c0/D) + sum max(0, need_i - fundCap_i)`, at most 1 unit per landing at a rate within the market's cap (`reserved_landing_grow`), and only landings at `dt >= holdDt` can be left unpaid (`holdover_count_le`): stated bound `floor(T/holdDt)` units. Flat price near the cap loses up to that (e.g. $0.13: 80 of 519 units over 8 h); the zero regime is restated in units (HIGH 2: Core pays a unit only for a gap of `G = ceil(D/(oldP*maxFund))` slots with budget left; client `fundingGapSlots` / `fundingRegime`; the launcher must bound it, STEER note). `InitRelay` mode 1 refuses `maxMoveBps < 2`.
- **Long-run test.** `tests/FeedRelayFundingSim.lean` (pure Lean, in CI, real `gateRefusesU` / `fundSplitU` / `holdDtOf` / `reserveOfU` / `reserveTargetU`; `old` reproduces the council's numbers, `new` is the fix) and `e2e/feedrelay-longrun-e2e.ts` (the ELF: ten markets at once, 2500 every-slot attempts each, prices $0.13-$100, rates cap / 0.999 cap / 0.95 cap, flat / trending / walking sources, plus the stated zero regime); both assert conservation, the exact per-landing bound, the stated bound and the reserved step.
- **Identity check is behavioural (MED 5, 6).** `ci/check-identity-rule.sh` runs `ci/check-identity-rule.lean` (every guard is a LIVE call in the compiled definition: a comment, a guard behind `if false` or a removed call fails it; kernel theorems for layout, `ctlState`, accepted types) and `ci/check-identity-native.lean` (the relay's handlers EXECUTE on crafted inputs: Chainlink / Switchboard refused with 981 at RegisterSource, InitRelay, Push and Crank; a version-2 cfg refused with 968). `ci/check-identity-mutants.sh`: 16 of 16 mutants killed. Push / Crank / `readSource` / `checkSourceIdentity` re-check Pyth-only on every call.
- Launcher v10 (06b68f0f, the build in the shared tree) + this relay: `e2e/launcher-relay-e2e.fr3.ts` 46 ok / 0 failed (and 46/0 with the r4 relay 847c3a8d); launcher v9 (462da63d) fails only the three rows written for v10 (RB9, RB10, RH1).
- CI still runs no e2e (needs surfpool and Toly's deploy runbook): the committed GREEN runs are builder-run evidence and the council's repro is the independent check.
- Open for other lanes (STEER notes in lanes/lean-ltv-fix2 and lanes/lean-launcher-fix6): LTV drops Switchboard relays and requires relay cfg version 3; the launcher requires version 3 and bounds / labels the zero regime.
Result: ~/leanmig/lanes/lean-feedrelay-fix5/RESULT.md.

## Fix round 6 for council lean-feedrelay-r6 (15 Dec 2026, FAIL 4.5, 1 veto)

Lane `lean-feedrelay-fix6`; reviewed ELF for RED runs: `1c690195…` (the r6 head d77aa7f1). Cfg layout and `RELAY_VERSION` (3) unchanged. Head ELF `ce0bddf5…` (`ci/feedrelay-elf-hashes.txt`).
- **The price is never held for funding (veto).** Round 5's reserve kept Core's budget ≥ `pCap`, so the hold refused every crank, price included, until `holdDt`: at Toly's terms with the rate at the cap the mark fell 1146 bp behind a −9%/h source. The hold now needs the source within one reserved clamp step of the mark (`trackLim`, G7 `gate_tracking_lands`), the next slot to fit (`fits`: `2·pCap(dt+1) ≤ maxAllowed`, G8) and Core's cap below 256 units (`HOLD_UNITS`). PROVEN: `trk_run_bound` (T1) — with an every-slot keeper the mark stays within one clamp step plus one slot of source movement of the source.
- **The stated bound holds at every term set the launcher accepts (#2).** `fits` ends the hold before the reserve is capped, so every landing after a hold pays `min(owedWhole, pCap)` and leaves at most one unit (`fits_next_reserve`, `held_landing_grow`); no launcher cross-term check is needed (maxMove 2 / maxStaleness 1500 / cap 1%: r6 lost 15 units on one landing, now ≤ 1).
- **Core-inherent, exactly (#3).** `pCap_zero_below_G` (no update at a gap `< G` pays, whoever sends it) and `pCap_unfundable` are the only Core-inherent zeros. The tracking-priority zero and the `G > holdDt` band are labelled as the relay's choice (spec "Exact residual" 3-4; client `fundingTrackingPriority`, `fundingRegime`). The round-4 line above ("accepted, Core-inherent") is superseded.
- **No-op landings (#4).** A crank before `holdDt` that would neither move the price nor pay a unit while funding is owed is refused (G9); a market that owes nothing keeps the `minFundDt` rule (G9b). $0.13 flat at the cap: 84.5% → 97.2%.
- **Consumers (#5, G3).** LongTailVault v4 (`d59f029b…`) refuses a relay cfg whose version is not `RELAY_VERSION` (1124) or whose type is not Pyth (1120), executed natively by `ci/check-ltv-relay-native.lean`. Launcher: patch `lanes/lean-feedrelay-fix6/launcher-relay-version.patch` for the launcher lane (Launcher.lean was in another lane's hands).
- **CI (LOW).** The identity term check evaluates `relayAcceptsType` on all 256 types (a `FEED_CUSTOM` mutant passed before); native type-0 cases; `ci/check-identity-mutants.sh` is a CI step (relay, LTV and launcher mutants); the sim runs `both` (new must hold, the r6 gate must fail).
- **Tests.** `tests/FeedRelayFundingSim.lean`: 73 scenarios (Toly rows, seven launcher corners, moving premium, EWMA alpha, crash, zero regimes, Core-alone baseline), `both` in CI. Long-run e2e adds T1, T2 (Toly terms), K1 ($60k), FT1 ($100) and FT2 ($1.37, where `fits` binds) at the launcher corner, and five checks on every scenario. New relay mutants, each RED: `notracklim` (T1, T2, L4, L5, L9), `nofits` (FT2), `nok` (L1, L3, L5, K1), `nonoop` (L6, L7), `acceptcustom` (identity CI). Evidence: main GREEN 178/0 x2, long-run GREEN 137/0 x2 (`ci/feedrelay-evidence.txt`); RED on 1c690195 main 177/1 (FR-CAD1 no-op landing), long-run 104/24 + FT2 6/5; LTV v4 e2e 77/0, 29/0, 30/0 x2, findings2 RED on LTV v3 exactly V1/V2.
- **Bundling a Crank into a user transaction (rounds 6-8).** Round 6 said never bundle: a refused crank (971) failed the whole transaction. Since round 7 a hold succeeds (EVT_HOLD, no Core call), and since round 8 a crank in a slot Core already updated (dt = 0) is a hold too, so a bundled crank fails the user's transaction only on a real error (stale or wide source, halt, identity). r8 a46d0c9f still failed [crank, crank, open] with Core 126 (council Attacker ATK-SS2); e2e FR-SS1 / FR-SS2. The launcher relay suite patch `lanes/lean-feedrelay-fix6/launcher-relay-fr3-noop.patch` is no longer needed for bundling.
Result: ~/leanmig/lanes/lean-feedrelay-fix6/RESULT.md.

## Fix round 7 for council lean-feedrelay-r7 (15 Dec 2026, FAIL 5.5, 1 veto)

Lane `lean-feedrelay-fix7`; reviewed ELF for RED runs: `ce0bddf5…` (the r7 head cb855fbb). Cfg size 352 and `RELAY_VERSION` 3 unchanged (the EWMA slot tag uses padding bytes 348..351). Head ELF `a46d0c9f…` (`ci/feedrelay-elf-hashes.txt`).
- **A hold no longer freezes the EWMA (veto).** At r7 a refused crank failed its transaction, so the EWMA `smoothSource` had just stored was reverted: the relay EWMA advanced only on landings, and `trackLim` measured the mark against that frozen blend (alpha 100, −3% step: > 10 bp off the source for 2.1 h vs 2.3 min for Core alone). Now a refusal is a HOLD: the crank succeeds, logs `EVT_HOLD` (127), does not call Core, and writes only the EWMA and its slot tag. The EWMA advances at most once per slot (tag `(slot + 1) mod 2^32`), like Toly's adapter under Core's one-update-per-slot rule. Holds do not fail a transaction any more; with the round-8 dt = 0 hold a crank may be bundled into a user's trade (see above).
- **G1 against the RAW source, over the runtime gate (#2).** `trk_gate_run_bound` (T1R) decides every slot with `gateRefuses` itself (= `gateRefusesU`, L1), funding inputs arbitrary: the mark stays within one clamp step `C` of the target. `ewma_step` (Toly's exact ceil-step `ewmaBlendU64`) bounds the EWMA's lag `L = ⌈(10⁴ − α)v/α⌉` and per-slot move; `trk_raw_bound` (T1S): the mark is within `C + L` of the raw source at every α in 1..10⁴ (`trk_raw_bound_alpha0`: `C` at α 0). `L` is the EWMA's own lag (Core alone has it too). LTV v4's accepted alpha 1..5000 stays (inside what is proved; long-tail smoothing is a product rule). Not covered: a `maxDevBps` clamp that binds (source steps); there the tests compare with Core alone.
- **Lossy landings bounded (#3).** `trk_count_bound` (T2): tracking landings × smallest room ≤ start distance + the target's total variation. New hold H2: inside the band a crank that would pay 0 while whole units are owed is held (`gate_zero_pay_held`); r7 Risk $1.37 mm4 cap 25 bps: 61.3% → 94.2% paid (sim R1).
- **Half clamp (#4).** Core's dt = 1 clamp is `maxMove >>> 1` (T1's old text said 2.5 bp / 22%/h). G10: a dt = 1 crank one half-clamp room away is held and lands at dt 2 with the full clamp (`gate_halved_tracking_held`): −2.3 bp/slot at maxMove 5, 460 bp → 2.3 bp. Empty markets are never treated as halved (Core snaps them).
- **Flat window (#5).** The no-op hold needs `capHold > 0` (`gate_noop_unpayable_lands`: otherwise the crank lands from `minFundDt`); `relay_window_before_launcher_limit`: `holdDt + ms/16 ≤ ms − ms/16` (≥ 18 slots at ms ≥ 300) below the launcher's relay mark-age limit. Comment patch for the launcher lane: `lanes/lean-launcher-fix9/FROM-lean-feedrelay-fix7-markage-comment.patch`.
- **LOWs.** README round-4 "Core-inherent" line corrected; spec / client "unfundable" = no update at a gap ≤ maxStaleness pays; premium sign flips in the sim (S1-S3) and the ELF long-run (S1, signed conservation). CI still runs no e2e (surfpool + Toly's deploy runbook are not cheap in Actions); the sim `both` is the CI regression for the gate and the EWMA.
- Tests: sim rows EW1-EW9, V1-V4, R1/R2, S1-S3, U3, B2 with an r7 mode (verbatim r7 gate + the r7 landed-only EWMA); main e2e rows FR-HOLD1, FR-HT0/HT1, FR-EW1/EW2, FR-B2 (held = success); long-run rows E1-E7, V1, V2, R1, M1, M2, S1, X1-X3 with per-attempt EWMA, raw-source and Core-alone checks, and `every-hold-exact` on every long row (each hold re-derived at its own gap and checked against its EVT_HOLD log; it kills noroom, noopnopu and dtnext0, whose extra holds stay inside every bound). Mutants: refusefails, nohalvedtrk, noslottag, halvedempty, noopnocap, noopnoowes, noopnofe0, noopnopu, noh2, noroom, dtnext0 (+ five repointed); `reservenothalved` retired (equivalent under G10).
Result: ~/leanmig/lanes/lean-feedrelay-fix7/RESULT.md.

## Fix round 8 (council lean-feedrelay-r8)
- **dt = 0 hold (#1).** `crankHoldsU = (dt == 0) || gateRefusesU`: a second crank in a slot never calls Core (126). Rows FR-SS1 / FR-SS2, council repro `e2e/feedrelay-atk-r8-e2e.ts`, mutant `dt0`.
- **Price plan (#2, #4).** `pricePlanU`: reserve 0 beyond clamp + lc, cut to clamp + lc − dist inside it (lc = min(5 bp, clamp/2)); full-clamp hold threshold min(room, 5 bp). Tracking bound T1R: within max(min(clamp, 5 bp), lc + v) of the target (every-slot keeper, 2v ≤ clamp). Rows FR-RB1 / FR-RB2, LONG G4L / A10 / X4 / E8, sim RK-G4L / G4a / G4b / X100*; mutants rsvbeyond / nocut / nodistcap / nolagcap.
- **Mutant rows independent of the formula mirror (#3).** FR-NO1 / FR-NO2 (run before FR-S1, so they fail by name before a stall) / FR-NR1, FR-RB3 (reserveowed), FR-RB4 at maxMove 20 (nolagcap), RSV3 at half a clamp + 1 atom (nohalfcap) and the long-run exact-gap hold band; notracklim / nofits / nok and the rest rebuilt on the round-8 code (`e2e/red-feedrelay.sh`, summary `e2e/out/feedrelay-red-summary-fix8.txt`).

