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
- Stated, not closed: the `capHold = 0` band (accepted, Core-inherent; `fundingRegime` returns `residual`) and the rate = cap steady state (the hold is the normal state; spec "Price lag at rate = cap").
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
