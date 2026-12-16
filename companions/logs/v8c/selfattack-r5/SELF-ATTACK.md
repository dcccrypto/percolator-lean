# Self-attack r5, class A3 (stale oracle / wind-down / timing / funding): RC v8b, PROD-018 restated exit promise

Target: ELF build/risk_controller.so sha256 9caf1d01bafb3796... (checked on-chain, row C0.risk-hash), Core a653dcf (a79323f1..., row
C0.core-hash). Lean: Companions/RiskControllerCapitalV8.lean as of now, including the late `Ev.upd` + `upd_net_instance` edit.

## Verdict A3: PARTIAL

- The kernel statement holds against Core's timing, oracle and funding rules. `window_path` with K checked after every event (now
  with `upd` = one netted UpdateOracle) matches Core's K arithmetic. I found no Core path inside the K band that refuses an exit
  the theorem covers.
- BROKE (wording, not the theorem): the promise text anchors the window at "the last open through the pool, LP withdrawal or
  drain" (client/risk-exit.ts:45-51 EXIT_WINDOW_TEXT; goal.md "an LP withdrawal, a Drain"). Three of those actions land with no
  LP-lock check: a case-3 Drain, a no-op Drain (both permissionless) and an LP withdrawal from a receiver (src 1/2). So the
  window the text promises from that point has no lock behind it. Tested on the ELF: a holder inside the window as the text
  words it was refused 107.

## Attacks

### A3-1 RANCH: an anchor action that does not re-arm the lock. BROKE (text). TESTED + PROVEN (model numbers)
- Code: RiskController.lean:2599-2620 handleDrain: `if ec != 3 then ... require lpCovers`. Case 3 (mode 1 against an opposite
  LP) and the qty = 0 path (`return` at :2606-2608, event 167 landed 0) never call lpCovers. RiskController.lean:2302-2309
  handleLpWithdraw src 1/2 checks only `rxWdOk`. src 0 (:2310-2326), gated fills (pfgLpGate :1726) and Drain cases 0/4 do
  call lpCovers. No lock mark, K or slot is stored or emitted, so neither a user nor the client can find the real anchor.
- User story: the pool LP is short about 301 units at a lock mark of 100, and Alice is short 2 through the pool. Over the next
  hours the price rises 9.4% and shorts pay maximum funding, so K is +18.8%. Then anyone sends a free Drain (or the operator pulls
  1 atom from a receiver), and it lands. As the app words it, Alice's 20% window restarts at 109.41. The price then rises only
  another 1.4% (K +2.8% since the Drain), and Alice's one-transaction exit is refused 107 with no deposit route. Measured from
  the real lock, K is at +21.9%, outside the band. The theorem is right and the text is wrong.
- Evidence (one e2e run, port 19996): `cd ~/leanmig/companions-v8 && RISK_SO=$PWD/build/risk_controller.so EXPECT_RISK_SHA=$(cut -c1-64
  e2e/risk-elf.sha256) MIX_TAG=-sa5 RPC_PORT=19996 TEST=v8/sa5-attack-e2e.ts e2e/v8/e2e-risk-v8.sh sa5`, exit 0, 23 ok / 0
  failed. Log: ~/leanmig/selfattack-rcv8/r5/work/sa5.log. Test: ~/leanmig/companions-v8/e2e/v8/sa5-attack-e2e.ts (new file).
  The key rows:
  - RANCH.2: the LP withdraws to its lock at p0 = 100.
  - RANCH.3: after 90 max-funding updates the mark is +9.41% and K is +18.82%. The LP has 2,380.44 settled against the 8,803.98 a
    lock at that mark would need.
  - RANCH.4 (control): a gated src-0 withdrawal of 1 atom is refused 1029.
  - RANCH.5: a no-op Drain lands (event landed=0).
  - RANCH.6: a src-2 withdrawal lands.
  - RANCH.7: a case-3 Drain lands (landed=1, ec 3, qty 3).
  - RANCH.8: since the anchor the mark is +1.4% and K is +2.81%. Since p0 the mark is +10.95% and K is +21.9%.
  - RANCH.9: Alice's client exit (case 0) is refused 107, and her token balance is unchanged.
- PROVEN on the R9S numbers (kernel `decide`): ~/leanmig/selfattack-rcv8/r5/work/Ranch.lean (`lake env lean`, exit 0).
  `anchor_not_locked`: at the anchor (mark 109, K +18%) the LP has 2,588.000150, and a lock at that mark needs 8,628.440150.
  `handoff_refused_in_text_window`: at mark 110.5 and K +21.5%, the hand-off needs 1,646.671000 against the LP's 1,552.000150.
  So the `hlock` hypothesis of `window_path` is false at the re-anchor.
- Severity MEDIUM (liveness promise; no funds lost). Impact: once K is near the band edge from the real lock, any later
  permissionless no-op Drain makes the text promise up to a fresh ±20% that the lock does not back. In the example the
  shortfall at the refused hand-off is about 94.7 USDC (model), and Alice can only wait or exit P2P. Anyone can send a no-op
  Drain at any time for the tx fee, so the "last drain" anchor can be moved at will.
- Fix (choose one):
  - (a) Text only: anchor the window at "the last time the pool's lock was checked: an open or uncovered fill through the pool,
    a withdrawal from the pool's own account, or a drain that hands a receiver's position into the pool", and say the app shows
    that moment.
  - (b) ELF: at every passing lpCovers, store or emit the lock mark, the K values and the slot, so the client can display the
    real window. Do this with the next ELF change.
  - goal.md needs the same correction.

### A3-2 Funding sign and direction vs "adverse to the LP side". HELD. Code-read (ASSUMED consistent)
- SimpleOps.lean:235-249: `fundSign != 0` means longs receive. Path.step `.fund f` / `.upd p f` with f > 0 = shorts pay longs:
  k += f, loss -= s·f, so a short LP loses |s|·f. Signs agree. Kernels.lean:803-812: the settle charges rawB·(entryK − kSide),
  and kShort falls when longs win. The prior FUND20/21 rows show an LP drop of 296 × K. I did not re-run them; RANCH.3 shows
  the same direction.
- LOW (wording): "the price move plus the funding the pool's side has paid" is exact only if "price move" means the move
  against the pool. A long pool, read with the raw signed move, gives the wrong sign. Example: price −20% and longs paid 40%
  reads "+20, inside", but K is −60% (Ranch.lean `example`). Fix: say "the price move against the pool plus the net funding
  the pool's side has paid".

### A3-3 Price and funding in opposite directions in one update (Core nets: netDelta = |diff ± fundE6|). HELD. PROVEN (model)
- The new `Ev.upd p f` (CapitalV8.lean:310, 327) moves K by (p' − p) + f in one step, and inBand checks only the K after the
  update. That is Core's one `applySidePay` (SO:235-252). `upd_net_instance` is kernel-checked in the builder's file. I did not
  re-run the full file build. My scratch file imports the built olean and finds the defs.
- Without `upd`, for the record: Core bounds |diff| + fundE6 ≤ maxAllowed ≤ 15% of the mark (SO:206-229; InitMarket maxMoveBps
  ≤ 1500, SO:100). That is under the band width of 40%, so some px/fund order always stays in band (pencil argument, not
  kernel-checked).

### A3-4 K leaves the band and comes back between hand-offs. HELD (the promise excludes it). Code-read
- The promise needs K inside "since the lock", after every event. An excursion with covered exits in between can cost more
  than up·L*. That is why the band is two-sided (summation by parts, inv_run). Without leg moves Core settles net
  (Kernels.lean:803), so an excursion alone is harmless. The wording is conservative and not false.

### A3-5 Consecutive-slot halving of maxMove, and the dtCap 80h funding catch-up. HELD. Code-read
- SO:202-204 halving and SO:218-226 dtCap ≤ 10·SLOTS_PER_8H only restrict or batch K steps. Each landed update is one `upd`
  event. Catch-up funding for an oracle gap that started before the lock lands after it, and it counts in K. The promise
  measures K, so it stays consistent.

### A3-6 Stale oracle / wind-down interplay. HELD (outside the promise's preconditions). Code-read
- Kernels.lean:114-117: a trade needs age ≤ maxStale. SO:276-284: StartWindDown is permissionless at age > maxStale. Settle
  can flip the market to WINDDOWN on a shortfall (Kernels.lean:813-814), but that needs a settle loss beyond equity, which a
  solvent holder plus a covering LP does not produce. Same-slot oracle staleness (Kernels.lean:309-310) is satisfied because
  the exit tx settles the legs itself. Not re-tested (the r1 STALE rows).

### A3-7 "Mark within ±20%" in the text vs `window_path`. HELD (conservative). PROVEN (builder)
- The theorem needs only the final mark p1 ≤ p0 + ⌈p0·σ/1e4⌉ (`hp`; `pSig_covers_20pct`) and K in band. `band_20pct` ties
  |x| ≤ 20% to the K band. The −20% leg of the mark condition is not needed, so it only narrows the promise.

### A3-8 Funding-cap example in the text. LOW (wording). Code-read
- EXIT_WINDOW_TEXT says "at a 1%/8h funding cap, a full day of maximum funding uses about 3 of the 20 points". That is correct
  for 1%/8h (SO:221-224: price·maxFundE6·dt/(1e6·72000)). But the RC never checks fundingCfg (no hit in RiskController.lean),
  and Core allows up to 10%/8h (Layout MAX_FUND_8H_BPS 1000). The e2e market here is 10%/8h. On such a market, about 16 h of
  maximum funding at a flat price uses up the whole window. Fix: show the bound market's own cap and its hours-to-20%.

### A3-9 Per-update loser ceil dust on ADL-reduced sides. UNRESOLVED magnitude; not tested
- SO:163: `mulDiv64Ceil oiL deltaK rL` adds at most 1 k-unit per raw per update when oi < raw. This dust is inside Core's K, so
  it is in the band if K is read from Core, and outside "price + funding" as worded. Size: rawB/(1e6·K_SCALE 1e4) atoms per
  update, about 0.03 atom for 301 units. Negligible, same family as the prior r4 A5 rounding.

## Evidence classes
- PROVEN:
  - Ranch.lean `anchor_not_locked` and `handoff_refused_in_text_window` (decide), plus the long-LP sign `example`.
  - Builder theorems relied on, not re-proved by me: window_path, upd_net_instance, band_20pct, pSig_covers_20pct.
- TESTED (sa5.log, exit 0): RANCH.0-9, with on-chain ELF hashes and conservation.
- ASSUMED: A3-2 sign consistency, from code reading plus the prior FUND rows. The pencil argument in A3-3.
- UNRESOLVED: A3-9 magnitude on a real ADL'd side. That `hbook`/`hfees`/`hUa`/`hDa` hold of the runtime (prior r4 PROP).

## Coverage
- Examined:
  - Core: SimpleOps UpdateOracle / StartWindDown / applySidePay / winnerGainK; Kernels settleAndRefreshLeg / effQtyCeil /
    verifyLegFreshAgainstMkt; Layout constants.
  - RC: lpEquity / freshEquity / settledEq; postFillGate / pfgLpGate; handleLpWithdraw; handleDrain / drainEc / exitCase; padOk.
  - CapitalV8.lean: the Path section, window_path, the instances.
  - client/risk-exit.ts EXIT_WINDOW_TEXT; the v8c diff.
- Not examined: RiskControllerCapitalV8Refine.lean, TradeAndLiqOps beyond the status grep, multi-market LP portfolios, the
  winner-side ADL floor for an LP gain, SetDials σ changes (padOk only), and anything outside A3.
- Not read, per the brief: lanes/, r3, r4/SELF-ATTACK.md, audit2/council.
