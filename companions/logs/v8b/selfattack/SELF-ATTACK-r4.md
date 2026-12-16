# Self-attack round 4: RiskController v8b (ELF 9caf1d01, worktree ~/leanmig/companions-v8, HEAD c12589ff + v8b diff)

Outcome: one BROKE (A3-FUND, the 20% window is not a 20% price window on a funding market). Everything else HELD, with notes.

Evidence:
- e2e run (the only one): `cd ~/leanmig/companions-v8 && MIX_TAG=-sa4 RPC_PORT=19997 TEST=v8/sa4-attack-e2e.ts e2e/v8/e2e-risk-v8.sh sa4`
  - log: ~/leanmig/selfattack-rcv8/r4/work/sa4.log (sha256 4cc9c176...), exit 1: 11 ok / 1 FAIL.
  - test file: ~/leanmig/companions-v8/e2e/v8/sa4-attack-e2e.ts (sha256 c33a407d...).
  - The on-chain RC hash equals 9caf1d01... (row C0.risk-hash) and Core equals a79323f1 (row C0.core-hash).
  - The one FAIL is `FUND.fatal`, a harness fault: "Blockhash not found" after a surfnet_timeTravel warp, at update 41 of 120. It is not an RC result. Rows FUND.0-FUND.4 completed first.
- Pure Lean (kernel, `lake env lean`):
  - ~/leanmig/selfattack-rcv8/r4/work/SA4Eval.lean, output in .out
  - ~/leanmig/selfattack-rcv8/r4/work/SA4Fund.lean, output in .out
- The capital modules build clean (work/build.log). window_path, path_drain and stressImFee_sound use only the standard axioms (propext, Classical.choice, Quot.sound).

## A1 Outsider shaping: HELD

What I tried:
- **R9S shape on the ELF.** Rows FUND.1-3: alice and bo each sell 2 through the RC. Outsider lg buys 300 through the RC, moves it P2P to his accomplice zed, then calls SyncRec, which leaves the LP with a naked short 296. lpAuth then withdraws down to the lock.
  - Row FUND.2d: W 300, L* 304.
  - Row FUND.3: the lock is 7,916.000150 USDC. The Lean `stressReqN 300e6 304e6 1e8 2000 500 1e6 10` gives 7,916,000,150 atoms (SA4Eval.out). The runtime lock matches the model to the atom.
- **Code path: can the LP leg move between gated actions by more than the records?**
  - Covered part = min(reduction, record): pfgRec, RiskController.lean:1608-1612. Anything uncovered or opening is gated (pfgLpGate :1704-1726).
  - SyncRec only lowers a record: :2357, `nM = min(rM, pM)`.
  - Split moves record units into the same-side receiver, so aL/aS are kept. Drain re-runs the lock (1035).
  - Core can move the LP leg only by ADL, which moves it toward zero. A move toward zero leaves |s| + U + D unchanged, so the L* bound survives even though `hDa` (D <= aS) can fail.
  - Inside the window the LP is not liquidatable, and a mode-1 takeover needs rcPda's signature.
- Conclusion: an outsider cannot shrink the window by shaping. He can push the LP to its lock (R9S shape, cost: open fee plus spread plus P2P fee, about 0.3% of notional). Only a real move past 20% then strands holders. That is the stated G2 residual, not a break.

## A2 OI / capacity at maxOi: HELD

Code path:
- Exits never raise OI. Mode 1 lowers it. Modes 2, 3 and 4 transfer it (TradeAndLiqOps around 1085-1125). So Core 114 applies only to opens.
- LIFT (r6#1) is gone in v8.

Not examined: UpdateOracle's MAX_MKT_NOTIONAL refusal (SO:229-233). With OI near the cap, a price rise is refused, so the oracle goes stale and exits get 106. That is Core behaviour, and I did not size its cost.

## A3 Stale oracle / wind-down / timing: BROKE (A3-FUND, funding)

What I tried: row FUND on the ELF, plus the Lean walk SA4Fund.lean.

Facts:
- Core UpdateOracle moves the K index by the price step plus fundE6 together (SO:235-249). The LP pays both at its next settle.
- The v8b lock (`stressReq`, :1478-1490; `lpCovers` :1500-1516) has no funding term.
- `window_path` says "Funding ... not in the model".
- But the PAD_MIN docstring (RiskController.lean:136-141) and the stressReq docstring (:1483) claim the 20% window covers "price total variation + funding + per-exit rounding". That claim is false.
- InitRisk and InitReceiver accepted a market with fundingCfg = 1000<<32 (row FUND.0 info).

Repro:
- Rows FUND.1-3, then 40 UpdateOracle calls. Each one comes 1,500 simulated slots after the previous one (surfnet_timeTravel only moves the clock; it writes no state). Each moves the price +0.1% and passes funding 0.1% to shorts.
- Row FUND.4.probe: mark 104.078981 (+4.07%), LP settled equity 7,916.126490 -> 5,501.369738. That is a drop of 2,414.76 = 296 x (4.0790 price + 4.0790 funding): twice the mark-only loss.
- `walkN 40` in SA4Fund.lean reproduces both numbers to the atom. So the Lean walk is calibrated against the ELF.
- Continuing the walk on Core's integer rules (SA4Fund.out, `walk`): at update 101 the mark is 110.622034 (+10.62%). The LP's settled equity is 1,627.88, but alice's hand-off needs `handReqN 298 at 110.62` = 1,648.49. Core's buyer IM check then refuses (107, K:420-423).
- The same path without funding (`walk0`) is first refused at +20.67% (update 188). That agrees with R9S.

User story:
- Alice is short 2 through the RC. The LP is short 296 at its stress lock (the R9S shape).
- The market rises slowly by 10.6% over about 17 hours. Funding at the market's cap goes to longs.
- Alice's one-tx exit is refused 107. She cannot exit without fresh LP capital, although the mark never left the promised 20% band.
- With funding alone (no price move), the refusal comes once accrued funding reaches about 21.7%. That is about 17 h at a 10%/8h cap, or about 7 days at 1%/8h, with no landed gated action in between.

Attacker cost:
- No attacker is needed beyond the R9S shaping (about 0.3% of notional in fees). Funding is set by the market's oracle authority or adapter, not by an outsider. The adapter charges it in the direction of each feed move (cli pyth.ts adapterCrankStep).

Severity: MED, conditional. It applies only to markets with fundingCfg != 0. All our test markets use fundingCfg = 0, so the shipped rows do not see it.

Suggested fix (simplest exact option first):
- (a) InitRisk refuses a market with fundingCfg != 0 (one load of Market.fundingCfg plus a new code), with a row and a mutant; or
- (b) restate the window as 20% of K-variation (price plus funding), extend Path.Ev with a funding event, and correct the two docstrings; or
- (c) add a funding term that a keeper re-lock enforces.

Either way, fix the docstrings at :136-141 and :1483.

Not attacked further: stale oracle and wind-down. Exits on a stale oracle need a fresh UpdateOracle (106); this is the stated residual.

## A4 Identity / re-creation: HELD

Code path:
- Split's receivers come from `checkRx` against the cfg (:2490).
- The top-up goes to `rxP` (one of the two cfg receivers).
- The depositor is `holderOwner`, which must sign (:2491).
- Core DepositCollateral validates the mint, the vault PDA and the token program. SPL makes the holderTok authority = holderOwner.
- cpiTrade in the same instruction needs holderOwner = the Core owner of holderPfl. Otherwise the whole tx reverts, so "depositor != holder" cannot land.
- cfg v6: `rc_layout_sizes_valid` covers rxHeldL @536, rxHeldS @544 and size 552. A v5 cfg is refused by its version byte (no in-place migration; SA3 note).
- InitReceiver can run once per side only (1033).

Not examined: Token-2022 or transfer-fee mints, which are Core's job.

## A5 Boundary arithmetic: HELD, with one PROP note

Code path:
- `stressReq` overflow: mulDiv64Ceil or checkedAdd64 failure reverts, which can only refuse a gated action (open, LpWithdraw, Drain). Exits are never touched.
- W = 0 forces L* = 0 (wL >= aL, wS >= aS), so `if w == 0 then 0` loses no loss term.
- `shortfallTo` covers the settle debt before the equity (`settleNet` :1541-1553, :1558-1561). This is checked against the debt case in TOPD (existing rows).

Note A5-FEE (Lean, SA4Eval.lean): Core's buyer fee on a 1-atom hand-off at $100 is 1 atom; the exact fee is 0.1 atom (`mReqN 1 1e8 10 = 1`). Ten 1-atom hand-offs cost 10 atoms, against the lock's fee term on w = 10 of 2 atoms. The `example ... := by decide` shows that the `hfees` hypothesis of window_path can be false at runtime.
- Impact: at most about 1 atom per hand-off. That is not economic, since every hand-off is a transaction.
- Per-settle rounding (ceil on loss, floor on gain, at most 1 atom per settle) is likewise outside the lock. Settles can be forced with the permissionless RefreshLeg once per oracle update.
- Both are atom-level inexactness, not breaks.

## A6 Exit lock / dust / receivers: HELD, with one note

Code path:
- `rxWdOk` (:1525-1530) keeps IM(e + 4) + fee + rxHeld in the receiver, so lpAuth cannot take top-ups, including after a Drain (Drain moves only the leg).
- The Split top-up is computed for IM(e + j + 1 + 4) + fee + fee(j) + debt (`split_topup_ok` holds in the model).
- The receiver leg e grows by at most 4-5 atoms per case-5 exit. Each needs a holder cap within 1 atom of the LP's opposite cap, so an outsider cannot cheaply inflate e or the receiver's debt. The top-up stays at minMm scale, at or below the holder's own IM (which is at least minMm by Core's floor).

Note A6-STRAND: a holder's top-up is never refundable. It stays in the receiver, counted in rxHeld, which never decreases, and no one can withdraw it. Each case-5 holder loses up to about minMm (1 USDC on the test market), and these stranded funds pile up. PROD-016 is still met (the deposit is at most her IM), but it is a cost, not a margin deposit. State it in the user story.

## R Regression of prior findings: HELD (spot checks, code)

- r2#1: pure covered exits are never gated (pfgLpGate runs only on non-pure fills).
- r5-r7: LIFT and the reserves are gone.
- r8#1 / r9: Net (op 13) is gone; op 13 is now Split. The r9 naked-LP shape is covered by W, which includes the LP leg (FUND.2d: W 300).
- SA1-A6: the rxCovers post-check after the Split is present.
- SA3-OSC: L* = max(wL + aL, wS + aS) is in lpCovers (:1513-1516); L* = 304 on the ELF (FUND.2d).
- r10c-3: the debt is in shortfallTo. r10c-4: rxWdOk. r10c-6: R9S rows. r10c-7: RXF.3 / DRF.3 are now `check` rows.

Not re-run: the OSC, R9S and TOPD rows themselves, and the mutants.

## PROP: PARTIAL

1. **window_handoff is close to a restatement.** Its conclusion follows by omega from hlock, hbook, hdrain and hfees, and the content sits in the hypotheses. window_path is real mathematics (path_drain by summation by parts, plus tv_le_lstar), but its runtime hypotheses are not proved of the runtime: `hUa`, `hDa`, `hbook`, `hfees`.
2. **`hbook` is literally false at runtime.** It fails when the LP's gains are pending:
   - Core counts posPnl outside IM equity (requirePortfolioIm, K:420-423).
   - realizeWinnerPnl is all-or-nothing on rPool >= totPnl (K:655-669).
   - So after loss-then-gain, the LP's equity is E0 − (the earlier loss), not E0 − (the final net loss).
   - The conclusion still holds: a loss burns posPnl first (K:763), and path_drain applies to every prefix. But the theorem as stated does not prove it.
   - `hfees` is false at the atom level (A5-FEE). Funding breaks `hbook` materially (A3-FUND).
3. **The lock matches the theorem.** Runtime `stressReq` uses ceil(mark·σ/1e4), ceil(l·up/1e6), and IM + fee with the worst-case dust and the minMm floor. That matches `stressReqN` term by term.
   - The wrapper is not refined, but the ELF value equals the Lean value to the atom (FUND.3 vs SA4Eval).
   - `stressImFee_sound` runs runtime >= model, the sound direction for a lock.
   - The lock the runtime computes is the one the theorem talks about.
4. **The edge rows check the edge.** R9S asserts land at +20 / +20.5% and refuse at +21%. My `walk0` puts the first refusal of that shape at +20.67%, inside the bracket. OSC asserts landing only (with no deposit).

## Lists

- **PROVEN:** see the list below.
  - window_path, path_drain, tv_le_lstar and stressImFee_sound build with standard axioms.
  - Lean evaluations: lock 7,916,000,150 atoms; `hfees` is falsifiable (decide); the funding walk refuses at +10.62% versus +20.67% without funding; at σ 20% the lock caps LP notional at 3.83x equity.
- **TESTED** on ELF 9caf1d01 / Core a653dcf:
  - FUND.0: a funding market is accepted.
  - FUND.2d: W/L* = 300/304.
  - FUND.3: lock = Lean model to the atom.
  - FUND.4: funding drains the LP at exactly qty x fundE6 on top of the mark move.
- **ASSUMED:** surfpool = SVM semantics (time travel only moves the Clock); Core is unmodified a653dcf; the lean-svm certifier; the cli adapter model (pyth.ts) for how funding is set in production.
- **UNRESOLVED:**
  - The FUND refusal row itself (aborted by the harness at update 41; the refusal at +10.62% is from the calibrated Lean walk, not a landed simnet row).
  - Whether production markets enable funding (owner or product call).
  - The MAX_MKT_NOTIONAL oracle freeze.
  - G3/G6 docs (solo_exit_v8 statement, per-case landing conditions, refinement direction). They were not in my inputs.
- **COVERAGE:**
  - Examined: the RC diff (stress lock, rxWdOk, rxSplitNeed, settleNet, shortfallTo, Split top-up, cpiDeposit); the capital proofs; the CI diff (its sorry grep still tees /tmp/build.log in the real file); Core settle, realize, firewall, IM, fee, UpdateOracle funding, Liquidate/ADL.
  - Not examined: client/risk*.ts in depth, the mutant sources, risk-adl-e2e.ts, ExitV8 / V8Link proofs (unchanged in the diff), and the DESIGN docs.
