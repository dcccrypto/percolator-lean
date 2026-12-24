# LongTailVault (LTV) spec

## 0. v8: the rewritten Core and RiskController v9 (read this first)

The sections below describe v7 on Core a653dcf. The waterfall, the floor, the cooldown, the dead shares and the creator lock are unchanged; what
they say about the exit lane, receivers, RC version 6 and old Core line numbers is replaced here.

- Accounts: `cfg = PDA["pltk", rcfg, juniorOwner]`, one vault per RC and junior owner; the junior owner signs InitVault. Op 8 prepares the
  account in steps that a stranger cannot spoil. Withdrawals take exactly 14 (junior) and 15 (senior) accounts; no receivers.
- The vault accepts RC cfg version 7 only (1129), and writes version 4 in its own cfg.
- V = capital + locked margin of a SETTLED LP. An LP with a position needs a Core Refresh in the same transaction; otherwise 122. An unpaid gain
  counts nothing until Core pays it.
- Deposits of senior money and junior withdrawals with an open LP need an ACTIVE market and a young price (106).
- ExecRedeem with an open LP: on an old price in an ACTIVE market Core itself refuses. While the market winds down it lands only if the junior
  covers the LP's whole initial margin (else 1126); anybody can clear the LP's position there (Core ClearPosition), and then it is flat.
- The lock (1128): no withdrawal, senior or junior, while the RC has open records, unless the market is RESOLVED or closed. A closed market is
  recognised as before (owner, size, magic, dex, market number).
- There is no exit lane and no outside money: InitRoot byte 168 = 1 gives 1127, allowOutside = 1 gives 1125, a foreign depositor 1046.
- The relay's layout is copied as constants (`Relay`); `e2e/rw/ltv-layout-unit.ts` compares them with the relay's source.

Tests: `e2e/rw/ltv-main.ts` in LiteSVM on the real Core and RC ELFs.

## History: v7, creator-only beta

Canonical statement for `Companions/LongTailVault.lean` (ELF 202cdb29 in `ci/ltv-elf-hashes.txt`, v7 with the LOW-1 closed-market rule; v7 r7 was 417a8ef0, v6 ad3be625) and `client/ltv.ts`. Code comments and
the client point here; the two client helpers that must state a rule (`rcLockOpen`, `lpExitHeadroom`) cite it. `ci/check-ltv-claims.sh` flags absolute exit phrases and off-repo cites only. Extracted from the lane spec (section 5.2 / 5.2.1 and the LTV residual
table R26-R30) on 19 Dec 2026, with the PROD-019 / PROD-025 changes applied. Owner decisions: PROD-017 (creator-only beta), PROD-015
(R30d accepted), PROD-019 (RC v8 lock fixes the capacity break), PROD-025 (R30i was a deployment rule), PROD-027 (v7: creator lock while RC records are open; R30i on chain), PROD-029 (v7 keeps the FULL creator lock while any RC holder record is open: no dust floor, no partial lock in this release). The RC side is `docs/risk-spec-2.11.md`
(the RC's "risk window"); the oracle side is `docs/feed-relay-spec.md`. Function and theorem names are used instead of line numbers.

Tags: PROVEN = Lean theorem, TESTED = an e2e row or run output named here, ASSUMED / UNRESOLVED as stated.

## 1. What the LTV is (v7)
- A creator-junior / senior waterfall over a RiskController-owned long-tail LP portfolio in unmodified Core. `ltvPda = PDA["pltv", cfg, bump]` is the RC's
  `lpAuth` (InitVault checks it), so the only way capital leaves the LP is through the LTV's waterfall.
- **v6 (PROD-017, council lean-ltv-r4 veto A6): CREATOR-ONLY.** InitRoot refuses `exitLane = 1` and InitVault refuses a root carrying it (both 1127 laneOff;
  rows L1, L1s, L2, L2b in `e2e/ltv-findings4-e2e.ts`). Every use of the byte is conjoined with the build constant `EXIT_LANE_ON = false`, so a cfg an older ELF
  wrote with `exitLane = 1` is also treated as 0 (rows SA0r-SA3b, `e2e/ltv-selfattack4-e2e.ts`). Every LTV withdrawal (senior ExecRedeem and junior
  WithdrawJunior) sends **gate 0**, the RC's records gate. Outside money is refused (InitVault `allowOutside = 1`: 1125; DepositSenior by anyone but the junior
  owner: 1046 / 1125). The v5 exit-lane code is kept in the source but is unreachable and must not be re-enabled as written (section 3).
- **v7 (PROD-027, council lean-ltv-r6 veto A2): CREATOR LOCK.** WithdrawJunior (op 6) and ExecRedeem (op 5), the only two ops that send RC `LpWithdraw` (in a creator-only vault the
  senior shares are the creator's money too), are refused with **1128 `rcRecordsOpen`** while the bound rcfg has open holder records, `rcLong @440 + rcShort @448 > 0`
  (read as two u64: either one nonzero), unless the bound market is **RESOLVED or TOMBSTONED** (status byte 2 or 3; ACTIVE and WINDDOWN are not final) or **CLOSED** (LOW-1, below: read as RESOLVED). Core a653dcf never writes status 3, so TOMBSTONED stays in code as a defensive branch and is not a reachable release state;
  RESOLVED is the only one (ResolveMarket needs OI, raw basis and active legs 0). Then withdrawals follow the rules below as before. The lock runs after `checkOut` (cfg, Core, rcProg, rcfg and market keys, PDA, quote mint,
  destination token) and the signer and junior-owner / share-owner checks, and before the request, cooldown, pricing and waterfall checks (row RL5). `requireRcRecordsClosed`; PROVEN: `rcLockOk_refuses`,
  `rcLockOk_refuses_winddown`, `rcLockOk_allows_flat`, `rcLockOk_allows_final_resolved`, `rcLockOk_allows_final_tombstoned` (the guard is a pure Bool of `(rcLong, rcShort, status)`);
  that the two ops call it is TESTED (rows RL5-RL7, RW, mutants LtvLockJrOnly / LtvLockSrOnly). Why: RC v8 moves its stressed-mark lock to the mark of every admitted `LpWithdraw`,
  so a creator withdrawing step by step as the mark fell took 1,369.33 of 2,006 and both holders' later full closes were refused (Core 107; RW, section 4). Deposits are not locked.
  **The lock is a product choice (PROD-029), not a limit of what an LTV can do.** It is the full lock: any open holder record, whatever its size, holds all of V. Alternatives not built: a dust floor, or a partial lock at a non-moving anchor (needs RC v8d).
- **v7: RC v8 only, on chain (R30i).** InitVault and every withdrawal require the rcfg to be owned by `rcProg`, `dataLen >= 456` (`RC_HDR_MIN`: enough to read `rcShort`) and the version
  byte @7 == 6 (RC v8: stress lock + receivers). Any other version byte (RC v2, v3, v7b, the exit-lane fixture) is refused with **1129 `rcVersion`**; a shorter account with invalid account data.
- **Closed market (LOW-1, R30k; joint with RC v8d).** Core a653dcf CloseAccount on a RESOLVED market is accepted from any signer once insurance, insFronted, buffer,
  realizedPool, rewardAccrued and totalPosPnl are all 0 (SimpleOps.lean:314-350): the account is zeroed, gets the closed magic and 0 lamports, and is deleted at the end of the
  transaction. On LTV 417a8ef0 + RC 54f02ed6 both withdrawal paths were then refused (IllegalOwner) and the creator's capital stayed in the LP portfolio (row RX5b RED).
  Now `requireRcRecordsClosed` reads the status through `boundMktStatus`: the account at the bound market key (`checkOut` binds the key) is LIVE when it is owned by Core
  (`percProg`), has Market.size bytes, MAGIC_MARKET, market.dex == the RC cfg's dex (@40) and market.marketId == the RC cfg's marketId (@232); then its status byte is used.
  Otherwise it is CLOSED and read as RESOLVED, so the lock is released (PROVEN of the status model: `lock_closed_released`, `lock_live_unchanged`, `lock_live_refuses`).
  Pricing reads no market for a flat LP, and every leg is flat after ResolveMarket; the RC (v8d) then sends a Core withdrawal with no market (Core refuses any open leg).
  Why a live bound market is never read as CLOSED, and the RC side: docs/risk-spec-2.11.md "Closed market (v8d)" (the same predicate).
  TESTED (`e2e/v8/ltv-rcv8-close-e2e.ts`; real ops unless marked): RX5b (a stranger closes, then the creator withdraws all), RS2 (close and WithdrawJunior in one transaction),
  RR2 (a new market re-created at the closed key, new marketId), RF0 (live market with rcLong forced to 1: still 1128) and RF.owner / .size / .magic / .dex / .marketid
  (CHEAT, `surfnet_setAccount`: the bound market account rewritten with one fact changed: withdrawal lands). The test markets had traded nothing, so insurance and rewards
  were already 0; for a market that has traded the authorities must empty them first (code reading, not run). RC version byte stays 6, so a vault whose RC program is still
  v8c is not fixed by this LTV alone (R30k).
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
- Theorems (43 `theorem` declarations in `LongTailVault.lean`, std axioms: `ci/axioms.sh`, `logs/axioms-ltv.log`): `split_conserves`, `junior_first`, `deposit_no_dilution`,
  `redeem_claim_no_dilution`, `redeem_nav_nondecreasing`, `withdraw_keeps_floor`, `ltvRun_inv` (S = C and S = live shares + 1,000 dead shares after any op sequence),
  `junior_full_exit(_run)`, `floor_binds_with_live_seniors`, `jr_keeps_im`, `junior_leaves_senior_capacity`, `junior_frozen_while_senior_blocked`, `stale_gate_exact`,
  `stale_payout_le_after_loss`, `flat_lp_exit_lane`, `stale_val_flat`, `dep_guards_toNat`, `redeem_books_toNat`, `jr_guards_toNat`, and (v7) `rcLockOk_refuses`, `rcLockOk_refuses_winddown`, `rcLockOk_allows_flat`, `rcLockOk_allows_final_resolved`, `rcLockOk_allows_final_tombstoned`. The `mulDiv64` result is an explicit hypothesis
  (no spec of the 128-bit divide in lean-svm at the pin; not an axiom); its values are TESTED, not proven.
- e2e (`e2e/`): `ltv-findings4-e2e.ts` and `ltv-selfattack4-e2e.ts` (v6, bound in `ci/ltv-evidence.txt`); `ltv-findings{,2,3}-e2e.ts`, `ltv-e2e.ts` (v3/v5, outside-money default, now stale: they stop
  at InitVault 1125); `ltv-selfattack{,2,5,6}-e2e.ts` (all of these run on an RC v3 cfg: from v7 InitVault refuses it with 1129, so they are evidence for v6 and earlier only); `e2e/v8/ltv-rcv8-e2e.ts` and `ltv-rcv8-edge-e2e.ts` (LTV on RC v8c, section 4); mutants `make-variants-ltv.sh`.

## 2. RC-LTV-1: the narrowest RC interface the LTV uses
The LTV reads the RC cfg header and, since v7, three more fields: the version byte @7 and the record sums `rcLong` @440 and `rcShort` @448. Only an RC v8 cfg (version byte 6) binds (section 1, R30i).
- **Header** (rcfg owned by the pinned `rcProg`, `dataLen >= 456`): magic `PLRC` @0, bump @4, version byte @7 (must be 6, v7), percProg @8, dex @40, market @72, LP portfolio @104, riskAuth @136, lpAuth @168.
  v7 also reads `rcLong` @440 and `rcShort` @448 (the sums of the open holder records, section 1); nothing else past byte 200. Through v6 only the first 200 bytes were read, so RC v3, v7b and v8 cfgs all bound
  (rows K9, K9b in `ltv-findings3-e2e.ts`); from v7 only an RC v8 cfg binds (rows RL0-RL3, `ltv-rcv8-e2e.ts`). On RC v8c the cfg is 552 B, version 6; every offset above matches.
- **LpWithdraw (RC op 5)**: 11 fixed accounts `[rcfg, percProg, dex, lpPfl, rcPda, lpAuth (signer: LTV PDA), destTok, mint, vaultPda, tokenProgram, market]` plus at most 2
  RC-specific extras forwarded verbatim, never as signers (RC v8: `rxL`, `rxS`; with fewer than 2 the RC answers invalidInstructionData, so the client must pass both).
  Data `[5, src = 0, gate, 0x5, amount u64 @8]`.
- **gate 0** = the RC's records gate, whatever the RC version enforces: v3 `W <= N(C_after)`; v8 `w <= nc` and the stressed-mark lock `lpCovers` (both 1029), see
  `docs/risk-spec-2.11.md`. The gate byte is not read by RC v8c (byte 1 is its `src`).
- **gate 1 = EXIT LANE** (dormant, unreachable in v6): the RC applies no records / W / covers gate to its `lpAuth`; only Core Op 7's withdraw rule holds. No shipping RC
  implements it (RC v3 ignores data[2]). The test fixture `make-rc-exitlane-fixture.sh` is RC v3 plus the gate (the fixture 8f5ef255 and stock RC v3 8feb7658 are recorded in the v5 block of `ci/ltv-evidence.txt`; not rebuilt for v7).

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
  - Outside the window Core can still refuse a close (107 / 108). v7 removes the creator-withdrawal way of moving the lock; a close can still be refused outside the window (R30h).
- The guarantee is per RC version: v7 enforces on chain that the bound RC cfg is an RC v8 cfg (version byte 6, R30i and section 5).

## 4. Tests of the joint configuration (LTV + RC v8c 54f02ed6 + FeedRelay a9397645, Core a653dcf; lane ltv-rcv8)
v7 (LTV 417a8ef0) results first; the v6 results (LTV ad3be625) after them are the fail-before and the numbers the lock was designed from. Run logs for v7: `e2e/out/run-ltvrc-*` named in `ci/ltv-evidence.txt`.
LOW-1 (LTV 202cdb29 + RC v8d 02e3b533): the main, edge and close suites were re-run on the new pair; counts, logs, RED runs and mutants: `ci/ltv-evidence.txt` (v8d block).

**v7 (417a8ef0), `e2e/v8/ltv-rcv8-e2e.ts`:**
| claim | result (TESTED) | rows |
|---|---|---|
| ratchet-walk-down (the r6 attacker): withdraw at mark 100, then at 84 / 70.56 / 59.27 / 49.79 / 41.82, then mark 119, both holders full close | every creator withdrawal refused 1128, the creator takes 0 (v6: 1,369.33 of 2,006 and alice / bob both 107 at 119); both closes land and leave both holders flat; the creator then withdraws in full | RW1, RW2.0-RW2.4, RW2t, RW3, RW4 |
| RT / RD: withdraw, mark +19%, withdraw again, then +19% / back | refused both times; both closes land; creator exits in full afterwards | RT1-4, RD1-4 |
| hedged pair, mark 0 to +200% (S market; T and M to +25%) | creator refused (1128, took 0, vault untouched); holders' closes land as in the controls | S*1-S*5, T*, M* |
| both paths and the version rule | ExecRedeem refused with and without a request and after the cooldown; WithdrawJunior refused; RC cfg version byte 2 / 3 / 5 / 7 refused 1129 at InitVault (and 4, RC v7b's real byte, at InitVault and at withdrawal: RV1, RV2); version byte changed after InitVault refused 1129 on both paths; 300 B and 450 B cfgs refused | RL1-RL3, RL5-RL8, RV1-RV2 |
| market status | WINDDOWN with records open: refused 1128; RESOLVED: the LTV lock is released (what Core / the RC then decide is theirs; outcomes in `RL10s`). RL10 writes the status byte (2, and 3 for TOMBSTONED) with `surfnet_setAccount`; Core a653dcf never writes 3, so the TOMBSTONED row exercises a defensive branch only. The real path (StartWindDown, ResolveMarket) and a closed market (read as RESOLVED, section 1): rows RX, RS, RR, RF | RL9, RL10, RX, RS2, RR2, RF |
| lock released | after both holders close (records 0) WithdrawJunior and ExecRedeem land; one-sided long-only and short-only records each lock | RL11-RL13, RSL1-3, RSS1-3, DUST2-3 |
| per-party conservation | alice, bob, LP, both receivers + the dex's non-capital buckets are conserved in every scenario that ends flat | `<scen>3p`, RW3p |

The tables below are LTV v6 (ad3be625) on RC v8c; outputs are committed under `e2e/out/ltv-rcv8/` (named below); test files `e2e/v8/ltv-rcv8-e2e.ts`, `ltv-rcv8-edge-e2e.ts`, runner `e2e/v8/e2e-ltv-rcv8.sh`. Dials: LP capital 2,000 USDC (V 2,006.00
after RC fees), 20-unit positions, standard market lambda 3x, im 3000 bps (S). aMax = largest withdrawal the RC admits, found by simulation and then checked with real sends (aMax+1 refused 1029, aMax lands).
| claim | result | file |
|---|---|---|
| fail-before: RC v3 fixture 8f5ef255, creator withdraws to the bound, mark +12%, both full closes | 107 / 107; the control lands; 32 ok / 8 failed, the 8 are G3 plus 7 old-dial artefacts, same as round 3 | `red-newltv.out`, `red-oldltv.out` |
| RC v8c, S market: aMax of V 2,006.00 | 483.59 USDC admitted, V after = 1,522.40 = the RC's stressed requirement; old RC admitted 1,339.33 | `rcv8c-A.out` |
| RC v8c, hedged pair, both full closes after the withdrawal | land at 0, +12, +20, +25, +30%; first refusals (107 / 107) at +160% and +200% | `rcv8c-A.out` (0 to +30%), `rcv8c-L.out` (+160%, +200%) |
| tie-tight (2.5x, im 3990) and max-leverage (9.9x, im 1000) markets | land up to +25% (not pushed further: UNRESOLVED where they first fail) | `rcv8c-B.out` (tie-tight), `rcv8c-C2.out` (max-leverage) |
| one-sided (LP carries the other side), V 2,002 | closes land up to +55% (long) / -55% (short); first refusal +58% / -60%, where the LP's loss passes its capital; control lands at the refusing move | `edge-*.out` |
| old devnet RC dddc00ba | same numbers (aMax 483,599,990 atoms, V after 1,522.40) | `rcv8c-E.out` |
| ratchet (v6): withdraw to the bound, mark +19%, withdraw again | at +19% the RC admits 0 more, then +41.6% cumulative or back to 100: both closes land. A walk DOWN is different: the RC admits a new bound after every fall (RW, 1,369.33 taken, closes at 119 refused 107; run log named in `ci/ltv-evidence.txt`); v7 refuses it | `rcv8c-D2.out` (+19% only) |
| 1-atom RC position open, creator withdraws 1,500 of 2,000 (v6) | 500.00 (= minJunior) stays locked; full exit lands once the atom closes. v7: the whole 2,000 stays locked (1128) until the atom closes, or the market winds down and the leg is cleared (R30g), or the market is RESOLVED (DUST2, DUST3) | `rcv8c-D.out` |
| outsider DepositSenior (1,500 USDC and 1 atom) | refused 1046; LP capital unchanged | `rcv8c-D.out` |
| conservation | held in every run | all |
ASSUMED: size invariance (all runs use 20 units against about 2,000 USDC); funding accrual over long holds; 4-7 holders, mixed entry prices, ADL'd sides; the RC-alone baseline.

## 5. Deployment rule (PROD-025, R30i; on chain from v7)
v7 enforces on chain what PROD-025 made a deployment rule: the bound RC cfg must be an RC v8 cfg (version byte @7 == 6, `dataLen >= 456`), checked in InitVault and on every withdrawal (1129). The root still
pins an RC program id, not a version, so a root can name any program, but no vault can be created on, or withdraw through, an RC cfg of another version. Devnet RC ids: RC v8c 54f02ed6 at
`46pAXGyo8y5YwvREtgrdoE4bMBNfXxgu8t7cRUH8DFWn` (TESTED 19 Dec 2026 by a read-only devnet RPC read: its ELF sha256 starts 54f02ed6, upload time 18 Dec 2026 22:57 UTC); retired v8 dddc00ba at `9KMkLuwtreTzCWC7ZDD4VE6Xnwop1f9TcYou66nb1kWZ`
(the program id exists on devnet, uploaded 17 Dec 2026 02:35 UTC; its ELF hash was not checked here; cfg version 6 too, so the version byte does not tell it from v8c; ASSUMED from the RC lane's init-auth evidence, not re-tested on chain: it accepts a stranger's InitRisk, so the root should name v8c). v7 ships as a NEW program id, never as an in-place upgrade of an id that holds v3 / v5 outside-money cfgs
(R26 v6, R30e) or v6 vaults bound to an older RC cfg (version byte 3 = RC v3, 4 = RC v7b; `git show f66b6746 / bbc62df8`): an in-place v6 to v7 upgrade freezes each such vault, because both withdrawal paths return 1129 and nothing can migrate the cfg. InitRoot is authority-only and one-shot.

## 6. Residuals (R26-R30k)
Cost = who pays; the last column is why it is accepted or the escape. Rows marked (v5) or (dormant) describe code that v6 does not reach.
| # | residual | cost / who pays | why accepted / escape |
|---|---|---|---|
| R26 | (r2 #2) an outsider can hold senior and junior exits above a headroom by routing a hedged pair THROUGH the RC: buy N and sell N via RC Trade with the LP flat gives W = N, and the RC lock `W <= N(C_after)` (1029) refuses any exit that takes V below `W*P/lambda`; SyncRec cannot clear it (both legs are live) | (v6) she pays RC spread + utilisation fee on the whole notional into the vault: 12.2% of V at lambda 3 (row X5, V 3,000.00 -> 3,366.30: `e2e/out/run-ltv-red1961-f2-20261216-104402.log`), one-off; the hold has no time limit while she keeps both positions; her margin comes back on unwind | the lock tracks real worst-case exposure; a third party can lock LP capital only by OPENING through the RC (a P2P pair cannot). Escape (v6 only: the RC gate 1029 of that era; under v7 the same hedged pair is an open record, the creator is refused 1128 and neither a top-up nor a falling mark releases it, R30d): top-up frees $1 per $1 (X4), a falling mark frees capital, exits up to the headroom still land (X3); client `lpExitHeadroom` (v7: 0 while a record is open). No W change |
| R26 (v6) | CLOSED by scope (PROD-017) for every vault v6 creates: no outside seniors (1125 / 1127), so the hedged-pair hold reaches only the creator's own senior and junior shares (R30d). Outside seniors could exist only in a cfg an older ELF wrote at the same program id (v3 `allowOutside = 1`, or a v5 lane cfg) | none under the deployment rule | section 5 / R30e: v6 is a new program id. v5 was never deployed; devnet runs LTV v3 at its own id, which v6 does not replace (ledger check 16 Dec) |
| R26 (v5, dormant) | CLOSED for outside money by the exit lane (rows K1 / X2 in `ltv-findings3-e2e.ts`); not reachable in v6 | none for outsiders | the junior keeps the records gate while a live senior remains (K2) |
| R27 | (r2 #4) ExecRedeem does not require a fresh oracle: during a relay halt a senior exits at `min(request-time value, value now)` on the frozen mark; if the true move exceeds junior + IM the loss lands on the seniors who stay | the staying seniors; the exiter pays the cooldown and the worse-of rule | exit liveness over first-mover protection (the guardian halts, `docs/feed-relay-spec.md`); deposits and junior exits DO require a fresh oracle. Row E1. In v6 every senior is the creator |
| R27 (v5) | FIXED as a gate, not a haircut: on a stale mark or non-ACTIVE market with an open LP an exit lands only when the junior covers the LP's whole IM and then pays exactly the payout after any unbooked loss <= IM (`stale_gate_exact`); otherwise 1126 and the request waits (rows K6, K6b) | cost: two Core transactions' fees: anyone sends StartWindDown (stale market) and ClearDeadLeg on the LP's leg, then the exit pays in full (K6c); the market winds down | Core-alone baseline: an LP depositor bears the whole unbooked loss (Core `op7_withdraw_open_leg_stale_oracle`) |
| R28 | (r2 #4) the RC `riskAuth` can move lambda | none once pinned: InitVault refuses `riskAuth != root.dialAuth` (1123; dialAuth = protocol key or zero = frozen) | row S5, mutant LtvNoDialAuth; the protocol key is trusted. 1123 pins the dial SETTER, not lambda at birth (the LTV reads no dial: its rcfg reads are the header to byte 200 plus version @7, rcLong @440, rcShort @448); the client shows lambda before a deposit |
| R29 | (r2 #1) the root's source-owner allowlist and `oracleGuardian` are trusted; so is the oracle network behind an allowlisted owner | a corrupt root or oracle network | the upgrade authority already controls the ELF; the root is one-shot and every vault pins the root it was created with |
| R30 | (r2 #5, v5) a one-sided RC open by an outsider raises `lp.totalIm` and so the junior's IM cushion (R19); the junior keeps the records gate and the `floor + IM` cushion; `junior_frozen_while_senior_blocked` | the outsider takes real exposure against the LP and pays its fees; the creator's own liquidity | a lock, not a loss; escape (v5 / v6 only; under v7 the 1128 lock applies first, R30d): top-up or waiting for the open interest to close (K5b 1047) |
| R30b | (v5) Core's own margin on the LP's LIVE leg cannot leave while the leg is open: a senior payout above `min(cap + lockedMm - IM, cap)` is refused by Core 107 (row K5) until takers close or the junior tops up | the waiting senior (K5c lands within headroom, K5d lands once the taker closes) | Core-alone baseline: Core refuses the same withdrawal of any LP with an open leg (Op 7); the junior is frozen meanwhile (K5b) |
| R30c | (v5) 1,000 dead shares keep `floor(1000*C/S)` atoms in every vault forever (S = C by `ltvRun_inv`, so 1,000 atoms) | the vault, once | the dead-share design of Toly's insurance module; prevents the first-depositor share-price attack |
| R30d | (v5, self-attack A1; restated v6, v7; PROD-015 accepted v6; PROD-029 v7) any open RC holder record locks ALL of V for the creator with no time limit: her junior and her own senior shares (v7: the LTV's own 1128, whatever the size of the record; v6: the RC records gate 1029 behind a hedged pair, W = N) | a lock on the creator's own liquidity, not a loss. **True v7 cost to the holder who triggers it: one atom held through the RC, under 1 USD** (the RC fee and spread on 1 atom, plus the non-reclaimable 80 B record rent, 1,447,680 lamports; rows DUST1-DUST3), with no time limit. (v6, hedged pair: RC spread + utilisation fee paid INTO the vault, 12.2% of V at lambda 3, X5, R26.) | The full lock is a product choice (PROD-029), not a limit of what an LTV can do; alternatives: a dust floor, or a partial lock at a non-moving anchor (needs RC v8d). The only v7 escapes: (1) the holder closes; (2) guardian relay halt, then WINDDOWN, then ClearDeadLeg on every taker leg plus SyncRec per record (R30g); (3) RESOLVED. A junior top-up and a falling mark do NOT release 1128 (they were v6 escapes of the RC gate 1029) |
| R30e | (v5; v6: also v5 lane cfgs, read as exitLane 0 via `EXIT_LANE_ON = false`) a pre-v5 cfg with `allowOutside = 1` reads exitLane = 0, so its seniors keep the records gate; new outside money is refused (K4d, 1125) | seniors of legacy outside-money vaults, if any exist on a program upgraded in place | deployment rule, section 5: a NEW program id |
| R30f | (v5, code reading; r4 finding 3) the junior IM cushion and `stale_gate_exact` assume an unbooked loss <= IM; a mark Core calls fresh can lag the real price by more (EWMA smoothing, per-update clamp, `maxStaleness`), and WithdrawJunior has no cooldown, so the junior owner can withdraw to floor + IM ahead of a larger move | the seniors who stay. v6: LATENT, since every senior share is the creator's own. MUST be closed (junior cooldown priced worse-of) before outside money is re-enabled | smoothing is an owner decision (8 Dec); follow-up not built |
| R30g | (v6, row L7b; v7 restated) an RC taker's record still counts after the market is wound down and the LP's dead leg is cleared, so the creator's withdrawal waits (v7: 1128; WINDDOWN is not final; v6: RC gate 1029) | the creator's own liquidity; a lock, not a loss | permissionless: StartWindDown, ClearDeadLeg on the LP and on each taker's portfolio, RC SyncRec (op 6) per record (client `syncStaleRecords`), or the market reaching RESOLVED (the v7 lock is released; the RC gate still applies; status 3 is not written by Core a653dcf, section 1); row L7c (v6, RC v3 fixture): records go to 0 and the exit pays in full. One transaction fee per step |
| R30h | (PROD-019, rewritten v7 / PROD-027; council lean-ltv-r6 veto A2) RC holders' full covered closes versus the LTV's creator withdrawals. v7: the creator cannot withdraw while any holder record is open (1128), so no creator withdrawal can move the RC's lock under open holders. RW (the r6 attacker's walk down) takes 0 (v6: 1,369.33 of 2,006 over six withdrawals, closes at 119 refused 107). With the LP untouched, every tested close landed: hedged pair 0 to +200% (S market; T and M markets to +25%), one-sided up to +70% / -70% (including the +58% / -60% points where v6 refused after a withdrawal; edge suite). A close can still be refused by Core (107 / 108) if the LP's own loss exhausts its capital or the mark leaves the RC's risk window (definition: "The risk window" in `docs/risk-spec-2.11.md`) by more than those tests reached: ASSUMED beyond the tested grid | RC holders only: a refused close is not a loss (money stays in their Core positions; conservation held in every run); past LP capital exhaustion the profit above LP equity is not shown to be paid (r6 LOW #3). The creator's money is unchanged | Escapes: client split-close fallback `client/risk-exit-fallback.ts` (a landed close that leaves a rest continues, unit U10), the opposite holder's close, a mark move back, a top-up, P2P, wind-down. RC-LEVEL (v8h, option B): an RC LP that is not behind this LTV (a Squads-held `lpAuth`) is now locked by the RC itself while any holder record is open (RC `lpWdUnlocked`, code 1036; `docs/risk-spec-2.11.md` "The LP lock while records are open"), so the down-walk has no step on any RC LP. For this LTV the 1128 above fires first (the creator withdrawal is refused before the RC is called), and 1128 keeps WINDDOWN locked where the RC guard releases it |
| R30i | (PROD-025; on chain from v7, PROD-027) the LTV requires an RC v8 cfg: version byte @7 == 6 and `dataLen >= 456`, refused with 1129 in InitVault and on every withdrawal (rows RL1, RL2, RL8; mutants LtvNoRcVerInit, LtvNoRcVerWd, LtvOldHdrMin). An RC v3 cfg (the capacity break, `red-newltv.out`: 107 / 107 at +12%) can no longer back a vault. Remaining: version byte 6 is shared by RC v8 and v8c (54f02ed6), so a root naming the retired dddc00ba is not refused by the LTV (it still accepts a stranger's InitRisk) | RC holders of a vault on dddc00ba | the root is authority-only and one-shot; name v8c (section 5) |
| R30j | (v7, r6 LOW #2, code reading) `needOracle` is applied only when the LP is open (`requirePriced`), and RC `LpWithdraw` has no freshness check, so a withdrawal with a flat LP can be priced on a stale or lagging mark. With v7 this needs records = 0 (nothing for RC holders to lose: a holder who opens afterwards is gated by the RC at the then-current mark) or RESOLVED. At RESOLVED the LP and every holder are flat (ResolveMarket needs OI, raw basis and active legs 0) and a flat LP's V does not depend on the mark, so no one bears a stale mark; there is no resolution price (Core fixes `min(realizedPool, totalPosPnl) / totalPosPnl`, and legs close at the WINDDOWN marks). Not reachable while records are open in a live market | the creator's own funds | no LTV change |
| R30k | (v7, pre-review LOW-1) after RESOLVED a third party can CloseAccount the market once insurance, insFronted, buffer, realizedPool, rewardAccrued and totalPosPnl are 0. FIXED with RC v8d: the LTV lock reads a closed bound market as RESOLVED and the RC withdraws a flat portfolio with no market (section 1; RX5b, RS2, RR2 RED on 417a8ef0 + 54f02ed6, GREEN on the new ELFs). Remaining: the RC version byte is still 6, so a vault whose rcfg belongs to an RC program not yet upgraded to v8d (devnet `46pAXG...` runs v8c) keeps the v8c refusal after a close | the creator, and any LP of an RC v8c program | upgrade the RC program to v8d before a market can be resolved; until then withdraw after RESOLVED and before the buckets are emptied |
| note | worse-of forfeit: a request made while impaired (V < C) fixes `reqVal < sh`; if V >= C at execution the difference accrues to the junior (R12 by design). The creator can only reach this by first losing her whole junior | | |
