# LongTailVault (LTV) spec: v6, creator-only beta

Canonical statement for `Companions/LongTailVault.lean` (ELF ad3be625 in `ci/ltv-elf-hashes.txt`) and `client/ltv.ts`. Code comments and
the client point here and do not restate it (`ci/check-ltv-claims.sh`). Extracted from the lane spec (section 5.2 / 5.2.1 and the LTV residual
table R26-R30) on 19 Dec 2026, with the PROD-019 / PROD-025 changes applied. Owner decisions: PROD-017 (creator-only beta), PROD-015
(R30d accepted), PROD-019 (RC v8 lock fixes the capacity break), PROD-025 (R30i is a deployment rule). The RC side is `docs/risk-spec-2.11.md`
(the RC's "risk window"); the oracle side is `docs/feed-relay-spec.md`. Function and theorem names are used instead of line numbers.

Tags: PROVEN = Lean theorem, TESTED = an e2e row or run output named here, ASSUMED / UNRESOLVED as stated.

## 1. What the LTV is (v6)
- A creator-junior / senior waterfall over a RiskController-owned long-tail LP portfolio in unmodified Core. `ltvPda = PDA["pltv", cfg, bump]` is the RC's
  `lpAuth` (InitVault checks it), so the only way capital leaves the LP is through the LTV's waterfall.
- **v6 (PROD-017, council lean-ltv-r4 veto A6): CREATOR-ONLY.** InitRoot refuses `exitLane = 1` and InitVault refuses a root carrying it (both 1127 laneOff;
  rows L1, L1s, L2, L2b in `e2e/ltv-findings4-e2e.ts`). Every use of the byte is conjoined with the build constant `EXIT_LANE_ON = false`, so a cfg an older ELF
  wrote with `exitLane = 1` is also treated as 0 (rows SA0r-SA3b, `e2e/ltv-selfattack4-e2e.ts`). Every LTV withdrawal (senior ExecRedeem and junior
  WithdrawJunior) sends **gate 0**, the RC's records gate. Outside money is refused (InitVault `allowOutside = 1`: 1125; DepositSenior by anyone but the junior
  owner: 1046 / 1125). The v5 exit-lane code is kept in the source but is unreachable and must not be re-enabled as written (section 3).
- Program-id pin: `LtvRoot` (op 7 InitRoot, signed only by the LTV program's upgrade authority) holds the canonical Core, RC and FeedRelay ids; InitVault requires
  `percProg`, `rcProg` and the relay program to equal it (1040). The root also carries the oracle policy (`oracleGuardian`, `dialAuth`, up to three source-owner
  programs: 1120-1122) and the RC's `riskAuth` must equal `dialAuth` (1123). Client: `assertVaultBound`, `assertMarketOnRelay`, `assertRelayPinned`, `assertDialAuthority`.
- Oracle: the market's `oracleAuth` must be the pinned FeedRelay's PDA, relay mode 1, relay cfg version 3 (1124), Pyth V2 source (1120), Toly EWMA with
  `1 <= ewmaAlphaBps <= 5000` (1058).
- V = `lp.capital + lp.totalLockedMm`, priced only on Core's post-oracle state (Core's `checkAllLegsFreshLoop` with the market as context). Deposits and junior withdrawals
  with an open LP also need an ACTIVE market and oracle age <= `maxStaleness` (Core 106). A flat LP's V does not depend on the mark.
- Senior deposit: Core Op 6 into `lpPfl`, measured by the delta of `lp.capital`; shares `floor(x*S/senior)`, `senior = min(V_before, C)`, `C += x`; junior cover
  `V - C >= ceil(liveC' * floor)`. Refused while impaired (`V < C`; rescue not built, R20).
- Junior (creator): first deposit must reach `minJuniorAtoms`. WithdrawJunior: `a <= junior`, `junior - a >= ceil(liveC * floorBps / 1e4) + lp.totalIm`, residual `>= minJunior` or 0,
  where `liveC = C - floor(1000*C/S)`; then the RC gate. `jr_guards_toNat` ties the runtime decision to the model.
- Redeem: request, then execute after `cooldownSlots` (>= 150) by the holder's owner: payout `floor(sh * min(V, C) / S)` (worse of request time and now), `C -= floor(sh*C/S)`,
  paid by RC `LpWithdraw` at gate 0. Stale mark or non-ACTIVE market with an open LP: lands only if `V - min(V, IM) >= min(V, C)`, otherwise 1126 staleHold and the request
  waits (R27 v5 row).
- Not built: rescue deposits at NAV (R20) and capacity bonds.
- Theorems (38 `theorem` declarations in `LongTailVault.lean`, std axioms: `ci/axioms.sh`, `logs/axioms-ltv.log`): `split_conserves`, `junior_first`, `deposit_no_dilution`,
  `redeem_claim_no_dilution`, `redeem_nav_nondecreasing`, `withdraw_keeps_floor`, `ltvRun_inv` (S = C and S = live shares + 1,000 dead shares after any op sequence),
  `junior_full_exit(_run)`, `floor_binds_with_live_seniors`, `jr_keeps_im`, `junior_leaves_senior_capacity`, `junior_frozen_while_senior_blocked`, `stale_gate_exact`,
  `stale_payout_le_after_loss`, `flat_lp_exit_lane`, `stale_val_flat`, `dep_guards_toNat`, `redeem_books_toNat`, `jr_guards_toNat`. The `mulDiv64` result is an explicit hypothesis
  (no spec of the 128-bit divide in lean-svm at the pin; not an axiom); its values are TESTED, not proven.
- e2e (`e2e/`): `ltv-findings4-e2e.ts` and `ltv-selfattack4-e2e.ts` (v6, bound in `ci/ltv-evidence.txt`); `ltv-findings{,2,3}-e2e.ts`, `ltv-e2e.ts` (v3/v5, outside-money default, now stale: they stop
  at InitVault 1125); `ltv-selfattack{,2,5,6}-e2e.ts`; `e2e/v8/ltv-rcv8-e2e.ts` and `ltv-rcv8-edge-e2e.ts` (LTV on RC v8c, section 4); mutants `make-variants-ltv.sh`.

## 2. RC-LTV-1: the narrowest RC interface the LTV uses
The LTV does not read RC internals. Any RC that implements this binds.
- **Header** (rcfg owned by the pinned `rcProg`, `dataLen >= 200`): magic `PLRC` @0, bump @4, percProg @8, dex @40, market @72, LP portfolio @104, riskAuth @136, lpAuth @168.
  Nothing past byte 200 is read (RC v3, v7b and v8 cfgs all bind; rows K9, K9b in `ltv-findings3-e2e.ts`). On RC v8c the cfg is 552 B, version 6; every offset above matches
  (`e2e/out/ltv-rcv8/rcv8c-A.out` rows C0.* and every InitVault).
- **LpWithdraw (RC op 5)**: 11 fixed accounts `[rcfg, percProg, dex, lpPfl, rcPda, lpAuth (signer: LTV PDA), destTok, mint, vaultPda, tokenProgram, market]` plus at most 2
  RC-specific extras forwarded verbatim, never as signers (RC v8: `rxL`, `rxS`; with fewer than 2 the RC answers invalidInstructionData, so the client must pass both).
  Data `[5, src = 0, gate, 0x5, amount u64 @8]`.
- **gate 0** = the RC's records gate, whatever the RC version enforces: v3 `W <= N(C_after)`; v8 `w <= nc` and the stressed-mark lock `lpCovers` (both 1029), see
  `docs/risk-spec-2.11.md`. The gate byte is not read by RC v8c (byte 1 is its `src`).
- **gate 1 = EXIT LANE** (dormant, unreachable in v6): the RC applies no records / W / covers gate to its `lpAuth`; only Core Op 7's withdraw rule holds. No shipping RC
  implements it (RC v3 ignores data[2]). The test fixture `make-rc-exitlane-fixture.sh` is RC v3 plus the gate (stock rebuild reproduces 8feb7658).

## 3. Why gate 1 is off, and what gate 0 does and does not promise
- **Gate 1 is off (council lean-ltv-r4 A6 + finding 2; restated after PROD-019 and the v8c tests).** An exit-lane payout can take the LP below what its RC holders' covered exits
  need, and Core then refuses those exits (107 below the leg's IM, 108 below the fee) until someone deposits into the LP, which a lane withdrawal can take again. Holds for the
  junior (A6: LP stripped, both closes 108) and for a senior lane payout, including the creator's own senior share (finding 2: 107). With gate 0 the strip is refused 1029 and both
  closes land (rows L5, L5s, `ltv-findings4-e2e.ts`). The v5 statement that RC holders' covered exits stay ungated was wrong at Core.
- **Gate 0 is not "ungated" either.** It keeps holders' covered closes landing only as far as the RC's own gate does.
  - RC v3: the gate is `W <= N(C_after)` at ONE mark and does not survive a mark move: the creator withdraws to the exact bound, the mark rises 12%, both full closes get Core 107, the
    control without a withdrawal lands (self-attack 6; TESTED, `e2e/out/ltv-rcv8/red-newltv.out` LTV ad3be625 and `red-oldltv.out` LTV c3709199: G3 fails in both).
  - RC v8 (v8c 54f02ed6): the gate adds `lpCovers`. After an admitted withdrawal the LP can still take every covered hand-off while the mark stays inside the RC's risk window
    around the mark of the last passing lock (definition: "The risk window" in `docs/risk-spec-2.11.md`; the anchor is not stored on chain). TESTED on RC v8c with LTV ad3be625
    (section 4): full covered closes land after +12, +20, +25 and +30% (hedged pair) and in the tie-tight and max-leverage markets.
  - Outside the window Core can still refuse a close (107 / 108): R30h.
- The guarantee is per RC version: the LTV root must name an RC whose gate 0 includes `lpCovers` (v8 and later): R30i and section 5.

## 4. Tests of the joint configuration (LTV ad3be625 + RC v8c 54f02ed6 + FeedRelay a9397645, Core a653dcf; lane ltv-rcv8)
Outputs are committed under `e2e/out/ltv-rcv8/` (named below); test files `e2e/v8/ltv-rcv8-e2e.ts`, `ltv-rcv8-edge-e2e.ts`, runner `e2e/v8/e2e-ltv-rcv8.sh`. Dials: LP capital 2,000 USDC (V 2,006.00
after RC fees), 20-unit positions, standard market lambda 3x, im 3000 bps (S). aMax = largest withdrawal the RC admits, found by simulation and then checked with real sends (aMax+1 refused 1029, aMax lands).
| claim | result | file |
|---|---|---|
| fail-before: RC v3 fixture 8f5ef255, creator withdraws to the bound, mark +12%, both full closes | 107 / 107; the control lands; 32 ok / 8 failed, the 8 are G3 plus 7 old-dial artefacts, same as round 3 | `red-newltv.out`, `red-oldltv.out` |
| RC v8c, S market: aMax of V 2,006.00 | 483.59 USDC admitted, V after = 1,522.40 = the RC's stressed requirement; old RC admitted 1,339.33 | `rcv8c-A.out` |
| RC v8c, hedged pair, both full closes after the withdrawal | land at 0, +12, +20, +25, +30%; first refusals (107 / 107) at +160% and +200% | `rcv8c-A.out` (0 to +30%), `rcv8c-L.out` (+160%, +200%) |
| tie-tight (2.5x, im 3990) and max-leverage (9.9x, im 1000) markets | land up to +25% (not pushed further: UNRESOLVED where they first fail) | `rcv8c-B.out` (tie-tight), `rcv8c-C2.out` (max-leverage) |
| one-sided (LP carries the other side), V 2,002 | closes land up to +55% (long) / -55% (short); first refusal +58% / -60%, where the LP's loss passes its capital; control lands at the refusing move | `edge-*.out` |
| old devnet RC dddc00ba | same numbers (aMax 483,599,990 atoms, V after 1,522.40) | `rcv8c-E.out` |
| ratchet: withdraw to the bound, mark +19%, withdraw again | RC admits 0; then +41.6% cumulative or back to 100: both closes land | `rcv8c-D2.out` |
| 1-atom RC position open, creator withdraws 1,500 of 2,000 | 500.00 (= minJunior) stays locked; full exit lands once the atom closes | `rcv8c-D.out` |
| outsider DepositSenior (1,500 USDC and 1 atom) | refused 1046; LP capital unchanged | `rcv8c-D.out` |
| conservation | held in every run | all |
ASSUMED: size invariance (all runs use 20 units against about 2,000 USDC); funding accrual over long holds; 4-7 holders, mixed entry prices, ADL'd sides; the RC-alone baseline.

## 5. Deployment rule (PROD-025, R30i)
The root's `rcProg` MUST be RC v8 or later (a program whose gate 0 includes `lpCovers`). The LTV pins an RC program id, not a version, and reads only header bytes below 200, so it cannot tell RC v3
from RC v8. No LTV ELF change. Devnet RC ids (`~/leanmig/lanes/lean-pin-1217/PIN.md`, lane rc-v8c-deploy): RC v8c 54f02ed6 at `46pAXGyo8y5YwvREtgrdoE4bMBNfXxgu8t7cRUH8DFWn` (deployed 18 Dec 2026); retired v8
dddc00ba at `9KMkLuwtreTzCWC7ZDD4VE6Xnwop1f9TcYou66nb1kWZ` (also gives the section 4 numbers, but still accepts a stranger's InitRisk). Also: v6 ships as a NEW program id, never as an in-place upgrade of
an id that holds v3 / v5 outside-money cfgs (R26 v6, R30e). InitRoot is authority-only and one-shot, so the rule is a check by whoever creates the root.

## 6. Residuals (R26-R30i)
Cost = who pays; the last column is why it is accepted or the escape. Rows marked (v5) or (dormant) describe code that v6 does not reach.
| # | residual | cost / who pays | why accepted / escape |
|---|---|---|---|
| R26 | (r2 #2) an outsider can hold senior and junior exits above a headroom by routing a hedged pair THROUGH the RC: buy N and sell N via RC Trade with the LP flat gives W = N, and the RC lock `W <= N(C_after)` (1029) refuses any exit that takes V below `W*P/lambda`; SyncRec cannot clear it (both legs are live) | she pays RC spread + utilisation fee on the whole notional into the vault: 12.2% of V at lambda 3 (row X5, V 3,000.00 -> 3,366.30: `e2e/out/run-ltv-red1961-f2-20261216-104402.log`), one-off; the hold has no time limit while she keeps both positions; her margin comes back on unwind | the lock tracks real worst-case exposure; a third party can lock LP capital only by OPENING through the RC (a P2P pair cannot). Escape: top-up frees $1 per $1 (X4), a falling mark frees capital, exits up to the headroom still land (X3); client `lpExitHeadroom`. No W change |
| R26 (v6) | CLOSED by scope (PROD-017) for every vault v6 creates: no outside seniors (1125 / 1127), so the hedged-pair hold reaches only the creator's own senior and junior shares (R30d). Outside seniors could exist only in a cfg an older ELF wrote at the same program id (v3 `allowOutside = 1`, or a v5 lane cfg) | none under the deployment rule | section 5 / R30e: v6 is a new program id. v5 was never deployed; devnet runs LTV v3 at its own id, which v6 does not replace (ledger check 16 Dec) |
| R26 (v5, dormant) | CLOSED for outside money by the exit lane (rows K1 / X2 in `ltv-findings3-e2e.ts`); not reachable in v6 | none for outsiders | the junior keeps the records gate while a live senior remains (K2) |
| R27 | (r2 #4) ExecRedeem does not require a fresh oracle: during a relay halt a senior exits at `min(request-time value, value now)` on the frozen mark; if the true move exceeds junior + IM the loss lands on the seniors who stay | the staying seniors; the exiter pays the cooldown and the worse-of rule | exit liveness over first-mover protection (the guardian halts, `docs/feed-relay-spec.md`); deposits and junior exits DO require a fresh oracle. Row E1. In v6 every senior is the creator |
| R27 (v5) | FIXED as a gate, not a haircut: on a stale mark or non-ACTIVE market with an open LP an exit lands only when the junior covers the LP's whole IM and then pays exactly the payout after any unbooked loss <= IM (`stale_gate_exact`); otherwise 1126 and the request waits (rows K6, K6b) | cost: two Core transactions' fees: anyone sends StartWindDown (stale market) and ClearDeadLeg on the LP's leg, then the exit pays in full (K6c); the market winds down | Core-alone baseline: an LP depositor bears the whole unbooked loss (Core `op7_withdraw_open_leg_stale_oracle`) |
| R28 | (r2 #4) the RC `riskAuth` can move lambda | none once pinned: InitVault refuses `riskAuth != root.dialAuth` (1123; dialAuth = protocol key or zero = frozen) | row S5, mutant LtvNoDialAuth; the protocol key is trusted. 1123 pins the dial SETTER, not lambda at birth (RC-LTV-1 does not read past byte 200); the client shows lambda before a deposit |
| R29 | (r2 #1) the root's source-owner allowlist and `oracleGuardian` are trusted; so is the oracle network behind an allowlisted owner | a corrupt root or oracle network | the upgrade authority already controls the ELF; the root is one-shot and every vault pins the root it was created with |
| R30 | (r2 #5, v5) a one-sided RC open by an outsider raises `lp.totalIm` and so the junior's IM cushion (R19); the junior keeps the records gate and the `floor + IM` cushion; `junior_frozen_while_senior_blocked` | the outsider takes real exposure against the LP and pays its fees; the creator's own liquidity | a lock, not a loss; escape: top-up or waiting for the open interest to close (K5b 1047) |
| R30b | (v5) Core's own margin on the LP's LIVE leg cannot leave while the leg is open: a senior payout above `min(cap + lockedMm - IM, cap)` is refused by Core 107 (row K5) until takers close or the junior tops up | the waiting senior (K5c lands within headroom, K5d lands once the taker closes) | Core-alone baseline: Core refuses the same withdrawal of any LP with an open leg (Op 7); the junior is frozen meanwhile (K5b) |
| R30c | (v5) 1,000 dead shares keep `floor(1000*C/S)` atoms in every vault forever (S = C by `ltvRun_inv`, so 1,000 atoms) | the vault, once | the dead-share design of Toly's insurance module; prevents the first-depositor share-price attack |
| R30d | (v5, self-attack A1; restated v6; PROD-015 accepted) an RC-routed hedged pair (W = N, LP flat) holds the creator's withdrawals behind the RC records gate (1029) with no time limit, both her junior and her own senior shares | a lock on the creator's own liquidity, not a loss. The attacker pays RC spread + utilisation fee INTO the vault (12.2% of V at lambda 3, X5, R26) | no LTV-only design removes it without weakening the RC records bound; escapes: top-up, a falling mark, either leg closing |
| R30e | (v5; v6: also v5 lane cfgs, read as exitLane 0 via `EXIT_LANE_ON = false`) a pre-v5 cfg with `allowOutside = 1` reads exitLane = 0, so its seniors keep the records gate; new outside money is refused (K4d, 1125) | seniors of legacy outside-money vaults, if any exist on a program upgraded in place | deployment rule, section 5: a NEW program id |
| R30f | (v5, code reading; r4 finding 3) the junior IM cushion and `stale_gate_exact` assume an unbooked loss <= IM; a mark Core calls fresh can lag the real price by more (EWMA smoothing, per-update clamp, `maxStaleness`), and WithdrawJunior has no cooldown, so the junior owner can withdraw to floor + IM ahead of a larger move | the seniors who stay. v6: LATENT, since every senior share is the creator's own. MUST be closed (junior cooldown priced worse-of) before outside money is re-enabled | smoothing is an owner decision (8 Dec); follow-up not built |
| R30g | (v6, row L7b) on gate 0 an RC taker's record still counts after the market is wound down and the LP's dead leg is cleared, so the creator's withdrawal waits on the RC records gate (1029) | the creator's own liquidity; a lock, not a loss | permissionless: StartWindDown, ClearDeadLeg on the LP and on each taker's portfolio, RC SyncRec (op 6) per record (client `syncStaleRecords`); row L7c: records go to 0 and the exit pays in full. One transaction fee per step |
| R30h | (PROD-019; lane ltv-rcv8) after an admitted LTV withdrawal, RC holders' full covered closes are guaranteed only inside the RC risk window (anchored at the mark of the last passing `lpCovers`, not stored on chain). Past it Core can refuse a hand-off with 107 / 108. First refusals on the section 4 dials: hedged pair +160% (V 1,522.40 after a withdrawal of 483.59), one-sided +58% / -60% (LP capital exhausted) | RC holders only: the close is refused, not lost (money stays in their Core positions; conservation held in every run). The creator's money is unchanged | the lock sizes the LP for the window and its loss term goes well past it on these dials. Escapes: client split-close fallback `client/risk-exit-fallback.ts` (TESTED: lands both holders' closes at +160% hedged, `rcv8c-L.out`; does not help when the LP itself is out of capital), the opposite holder's close, a mark move back, a top-up, P2P, wind-down. A second withdrawal cannot re-anchor: it admits 0 (`rcv8c-D2.out`) |
| R30i | (PROD-025, deployment rule) the LTV root pins the RC program id, not an RC version. A root naming an RC without `lpCovers` (RC v3, the exit-lane fixture) brings the capacity break back (`red-newltv.out`: 107 / 107 at +12%) | RC holders of that vault | InitRoot is authority-only and one-shot. Rule: the root's `rcProg` is RC v8 or later (section 5). No LTV code change |
| note | worse-of forfeit: a request made while impaired (V < C) fixes `reqVal < sh`; if V >= C at execution the difference accrues to the junior (R12 by design). The creator can only reach this by first losing her whole junior | | |
