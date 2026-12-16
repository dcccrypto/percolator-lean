# SELF-ATTACK r3: RiskController v8b (risk-v8 c12589ff + uncommitted v8b diff, ELF sha256 3674f773...)

Attacker: fresh, independent; inputs = goal.md, the diff, prior-findings.txt, the worktree source, Toly Core a653dcf (read-only).
One e2e run: `cd ~/leanmig/companions-v8 && MIX_TAG=-sa3 RPC_PORT=19997 TEST=v8/sa3-attack-e2e.ts e2e/v8/e2e-risk-v8.sh sa3`
-> exit 1 (24 ok / 1 FAIL; the FAIL is my own test-setup error, see A4). Log: ~/leanmig/selfattack-rcv8/r3/work/sa3.log.
Rows: ~/leanmig/companions-v8/e2e/v8/sa3-attack-e2e.ts (new file, nothing else edited). The on-chain RC hash matched the pin
(C0.risk-hash 3674f773...), and so did Core a653dcf (a79323f1...).
Kernel eval: ~/leanmig/selfattack-rcv8/r3/work/OscEval.lean (`lake env lean`, exit 0, `osc_counterexample` proved by `decide`).
Model search: ~/leanmig/selfattack-rcv8/r3/work/osc.py.

## Headline: BROKE (MED-HIGH against G1 as written). The "20% adverse move" window is really a 20% total-variation budget. A move of 8% each way strands a holder.

The lock covers a loss of σ·W·p0. The LP's leg can still swing across the whole range [−wS, +wL] through ungated covered exits.
So the drain on a path that reverses is about wL·x + wS·2x, not W·x. The PAD_MIN docstring
(RiskController.lean:137-141) correctly says "price total variation". But G1, the CapitalV8 header ("At σ = 2000 that is a 20%
adverse move", RiskControllerCapitalV8.lean:12) and `pSig_covers_20pct` ("the window in the owner's terms") all say "adverse move".

User story (row OSC, shipped ELF, test market $100, im 5%, fee 0.1%, σ 2000, λ 10x):
- Alice sells 5 through the RC.
- Outsider lg buys 100 through the RC, sells it P2P to his accomplice zed, then calls SyncRec. The LP now holds a naked short of 95.
- Mallory sells 200 through the RC. The LP is long 105, wL 105, wS 100, W 105.
- The LP withdraws to its stress lock: $2,742.61, against a lock of $2,742.60 (OSC.3).
- The mark falls 8% to $92. Mallory takes profit with an ordinary covered exit (case 4, landed, OSC.5). The LP flips to short 95.
- The mark rises to $108, which is +8% over the lock mark and inside the 20% window. The LP's settled equity is $373.87.
  Alice's covered close (case 0, hand-off into the short LP) needs IM(100 @ $108) + fee = $540.54.
  Her one-transaction client exit is **refused by Core with 107** (OSC.7). Her tokens are unchanged.
- To exit, Alice needs another party: a P2P counterparty, an lpAuth deposit of about $166.67, or a mean reversion.
  The shortfall is 6.2 times her own IM ($27), so even a deposit would breach PROD-016.
- The kernel agrees (OscEval.lean `osc_counterexample`). Every premise of the owner-terms reading holds:
  10·p1 ≤ 12·p0, p1 ≤ pSigN, post ≤ w. Yet lock − drain (2,742.60 − 2,368.74) < handReqN (540.54).
  The hypothesis that fails is `window_handoff`'s `hdrain`: drain 2,360 > lossN 2,100.
- Attacker cost: about $60 of fees. The group (lg/zed/mallory) carries ordinary directional risk and gains what the LP loses.
  Nothing is engineered: profit-taking on one side during a choppy ±8% market reproduces it.
- osc.py, a continuous model, finds strands from about ±7.5% displacement.
- Suggested fix (pick one):
  - (a) An owner decision to restate PROD-016 and G1 as "σ·W·p0 of LP drain (price total variation × leg + funding)". Then size σ for the TV the owner wants.
  - (b) Make the loss term cover the leg's swing: loss on (wL + wS + max(wL, wS)) instead of max(wL, wS). That is about 3x the loss capital at σ 20%, and needs a drain lemma over exit sequences, which does not exist yet.
  - (c) Prove a drain bound, drain ≤ f(price path, wL, wS), and state the window by that bound.

## A1 outsider shaping: BROKE (the headline)
- Tried: naked LP leg via RC open, P2P and SyncRec (OSC.1-1c), then opposite-side records, then exit timing (OSC.5) and a reversal.
  The outsider does not shrink W. W was 105, then 100, and W never increases (wL/wS fall under covered exits, by code reading,
  RiskController.lean:1500-1510). What the outsider does is time the LP's leg swing so that the drain exceeds the budget computed from W.
- Simple monotone shaping (the R9/R9S/R9L pattern) HELD on its own terms, per the shipped rows. I did not re-run them.

## A2 OI/capacity at maxOi: HELD (code path)
- A Split is a Core mode 2/3 hand-off, which leaves OI and raw bit-for-bit unchanged (Kernels.lean:1064-1066). So does a case-0 hand-off.
  Mode 1 only reduces OI (Kernels.lean:1019-1060). None of these can return 114.
- The v8b `stressReq` is reached only from `lpCovers`, at three sites: the gated stage 4 (RiskController.lean:1716), LpWithdraw
  (:2315) and Drain cases 0/4 (:2609). The v8b diff does not touch the RC capacity codes 1024/1025/1031 (:1651/:1694/:1714),
  which sit on open-only stages. OSC.7's refusal is Core 107, not an RC code.

## A3 stale oracle / wind-down / timing: BROKE (timing, the same finding as A1). Funding is UNRESOLVED.
- Exit order plus a price reversal: the headline.
- Funding drifts kSide (the RC docstring at :1031-1035 says so) and draws on the same loss budget with no re-lock. I did not measure it.
- A stale oracle is unchanged by v8b: a Split (mode 2/3) needs a fresh oracle on ACTIVE (Kernels.lean:1069), and mode 1 does not.

## A4 identity / re-creation: HELD (holderTok tested only indirectly)
- The cfg is v6: 552 B, version 6, checked in `checkCfg` (:741-746). InitRisk zeroes every word (:1296), so rxHeld starts at 0.
  Layout theorem: `rc_layout_sizes_valid`.
- Split top-up substitution, on the shipped ELF:
  - vault set to a user token account: refused 113 (TSUB.2)
  - random mint: refused 112
  - token program set to System: refused 120
  - mallory's token balance unchanged (TSUB.2b)
  Core's `checkDexVaultAndMint` binds vault, mint and tokProg (VaultOps.lean:47). The depositor is `holderOwner`, which must sign
  (:2487). No PDA seeds are passed (:1176), so only the holder can pay.
- holderTok set to another user's account: refused 1, but that is SPL InsufficientFunds, because my takers' token accounts were empty.
  That makes the row inconclusive. By code path, SPL transfer_checked requires authority == holderOwner. HELD by argument only.
- TSUB.3 (the honest top-up) FAILED in my run for the same reason: alice's token account was 0. This is a test-setup error, not RC behaviour.
  The shipped rows TOPD.3/RXG.4 cover the honest path. I did not re-run them.
- NOTE (deploy): the v8b ELF refuses every v5 (536 B) cfg (:743/:746), and there is no migration op. An in-place upgrade of a live
  v8 deployment would refuse every RC exit on existing books. Holders would be left with Core-only paths (P2P / wind-down).
  Deploy as a new program, or add a migration.

## A5 boundary arithmetic: HELD
- `stressReq`/`stressImFee` (:1470-1488):
  - the w = 0 wrap of `(w − 1)/2e6` is discarded by the `w == 0` guard
  - mulDiv64Ceil/checkedAdd64 overflow only reverts gated actions
  - satAdd saturates upward, so a saturated requirement only refuses
- `shortfallTo` adds settleNet before subtracting `lpEquity`, so a debt is not truncated.
- Runtime and client lock match exactly: OSC.3 gave 2,742.600053; LOCK2b was 26,120,000·30 + 15.
- Dust-holder edge: a top-up of minMm + 2 atoms would exceed the IM of a holder whose own IM is minMm. That needs a receiver at
  equity ≈ 0, and the gates (open/Split rxCovers, the rxWdOk floor; TSUB.1 floor = minMm + 1) keep it out of reach.
  A Drain has no post rxCovers, but it can only spend the buyer fee. Not reached.

## A6 exit lock / dust / receivers: HELD, with one LOW note
- G5: `rxWdOk` (:1522-1526) requires eq ≥ gate + rxHeld for both sides (:2294/:2298). TSUB.5 refused 1037 after a Drain (held was 0
  in my run). The shipped TOPD.5 covers held > 0.
- G4: `rxSplitNeed` + `shortfallTo` include the settle debt (:1531-1555). `split_topup_ok` is proved (the Nat model; Core's
  free-capital fee check `cBuy ≥ fee`, Kernels.lean:1107, is not modelled separately. It holds while lockedMm ≤ IM, i.e. mm < im).
- LOW (LP-side): rxHeld is never decremented. Split fees and receiver losses consume the top-ups, so held can exceed what is really
  there. lpAuth's own later deposits into that receiver then stay locked up to held. The cost to inflate held is 1:1 for whoever
  pays the top-ups, so there is no amplification. Holders are not affected.

## R: regression of prior findings
- r9#3 / r8#3 ("window not worst case"): still open. OSC is a new, stronger variant: 8% displacement, no funding, the shipped ELF.
- r10c-2: still true past the window, which is by design (`pool_dominates`). Per OSC, "past the window" can begin at an 8% move.
- r10c-3 (debt in the top-up): fixed in code (settleNet). Not re-run by me.
- r10c-4 (held withdrawable): fixed (rxWdOk). TSUB.5 is consistent.
- r10c-5 (one-directional refinement), i.e. G6: I find no new exact statement and no reverse direction in the diff. ExitV8Refine is unchanged.
  `stressImFee_sound` is soundness-only (the correct direction for a lock). UNRESOLVED.
- r10c-6: R9S (+20% lands, +20.5% refused) and R9L (−22% lands, −23% refused) were added.
- r10c-7: RXF.3/DRF.3 are now `check` rows (sa2-attack-e2e.ts:222/274).
- SA1-A6: the RXG rows plus the Split post-check (:2540) are present.
- r9#1 (the ATKZ veto): the R9 rows remain. Not re-run.
- Earlier r1-r8 items: the v8b diff does not touch their sites (records, wGate, ADL dust, Net removal). Not re-examined.

## PROP
- `window_handoff` (CapitalV8:96-115) is not a literal restatement of its conclusion. Its decisive bound, `hdrain`, is assumed,
  and so is `hfees` (the sum of per-hand-off ceil fees ≤ the fee term at pS; `cdivN_add_ge` is proved but not linked). The proof
  is then monotonicity plus omega.
- The owner-terms bridge `pSig_covers_20pct` gives only p1 ≤ pS. Nothing links a 20% price move to `hdrain`, and OscEval shows
  the link is false.
- The lock the runtime computes is the theorem's `stressReqN`. `stressImFee` is refined (≥ model, the correct direction). `up`,
  `pS` and `loss` (:1484-1488) are read-equal to upN/pSigN/lossN but not refined.
- `lpCovers` passes W = max(wL, wS) (:1509), the theorem's w.
- Rows: R9S/R9L/LOCK2b assert the edges (land/refuse plus exact numbers). They are not "nothing reverted" rows. But every edge row
  uses a monotone path. None uses a reversal path (OSC).
- G2: in the diff, beyond `pool_dominates` (no RC-internal reallocation helps), I find no user-story path past the window and no
  owner decision. UNRESOLVED (builder docs were out of scope for me).
- G3: the "without capital" statement is in the CapitalV8 header. Per case: 0, the second fill of 4, and Drain (window_handoff);
  5 (split_topup_ok). Cases 1 and 3 have no stated capital condition (mode 1 at mark charges neither fee nor IM). Partial.

## PROVEN / TESTED / ASSUMED / UNRESOLVED
- PROVEN (kernel): `osc_counterexample` (OscEval.lean). The OSC numbers satisfy every owner-terms premise while the hand-off need
  exceeds the remaining equity, and `hdrain` fails.
- TESTED (shipped ELF 3674f773..., simnet):
  - OSC.0-7: alice refused 107 at +8%, with conservation OK
  - TSUB.2 vault/mint/tokProg substitutions refused 113/112/120
  - TSUB.5 rxWdOk floor 1037 after a Drain
  - conservation in every section
- ASSUMED: surfpool = SVM semantics. The lean-svm certifier is correct. SPL Token checks the authority (for the holderTok row).
- UNRESOLVED:
  - funding-only erosion of the window
  - G2 path or owner decision
  - G6 exact refinement statement
  - holderTok substitution and honest top-up (test-setup error in my run)

## COVERAGE
- Examined:
  - the full v8b RC runtime diff, plus handleSplit/handleDrain/LpWithdraw at HEAD
  - CapitalV8 and CapitalV8Refine in full
  - the client risk.ts/risk-exit.ts diff
  - the v8b e2e rows (LOCK, R9S, R9L, TOPD)
  - Core DepositCollateral and the mode 1/2/3 trade kernels
- Not examined:
  - ExitV8 / V8Link / ExitV8Refine bodies (unchanged)
  - mutants and CI scripts
  - risk-adl-e2e.ts
  - handleTrade stages beyond the gate call sites
  - funding mechanics
  - the r1-r8 sites in depth
- I did not re-run the shipped e2e suite.
