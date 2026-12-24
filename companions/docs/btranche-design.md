# BufferTranche design record (v4 14 Dec 2026, v5 15 Dec 2026)

Paths: Core and IM files are under `~/leanmig/src/percolator-lean-d8dee78/Percolator/` (pin d8dee78, UP-011). `BT` is
`~/leanmig/companions/Companions/BufferTranche.lean` at v3 (948375f, ELF e7d25e30, the ELF council r3 reviewed).

Sections 1-5 are the v4 record (lane lean-buffertranche-design), kept as written; section 6 is v5 (lane lean-buffertranche-fix5,
after council lean-buffertranche-r4 FAIL 5.8 with one veto). Where v5 changed a v4 statement, section 6 says so.

SINGLE SOURCE (fix10, after council lean-buffertranche-r9). Two statements are written in one place each, and other files point here instead of restating them: JUNIOR-RELEASE (section 7.1)
and EXIT-LIVENESS with FRESH-DEX RE-CREATE (section 8.1). A third control is mechanical: ci/check-btranche-claims.sh (section 9) locks
the prose of the BufferTranche Lean files and client (every line registered by exact text; section 9) and refuses an unbacked absolute claim about exit,
withdraw, payout, release, freeze or loss. Sections 1-7 are the per-version
decision record: what changed at that version and why. Where a sentence there differs from the canonical statements, the canonical statement
wins. A new state found later is added to the canonical block, not to a copy.

## 1. What keeps failing, stated as a fact about Core

Rounds r1 to r3 each tried to price, at exit time, a loss Core has not charged yet. Every fix failed on one of these Core facts:

| fact | where |
|---|---|
| Bad debt reaches `Market.buffer` when a leg is settled with `allowBankrupt = true`: `Liquidate` mode 0 (needs ACTIVE) or `ClearDeadLeg` (ACTIVE or WINDDOWN). A settle with `allowBankrupt = false` refuses a shortfall. | `Core/TradeAndLiqOps.lean:203,220` (Liquidate), `:391-392,403` (ClearDeadLeg), `Core/Kernels.lean:697-707` (`writeOffShortfall`), callers with `false` at `Kernels.lean:966,1033,1084`, `TradeAndLiqOps.lean:118,325` |
| A bankrupt Liquidate pays no fee, so charging is not rewarded. | `TradeAndLiqOps.lean:252-263` |
| The Market account has no aggregate of per-leg loss, entryK or bankrupt marks; it keeps `oiLong/oiShort`, `rawBasisLong/Short`, `kLong/kShort`, `activeLegs`. | `Layout.lean:130-175` |
| A leg's shortfall depends on its own `entryK`, `posPnl`, `lockedMm` AND the portfolio's shared `capital`, which Core debits to whichever leg of any market settles first. | `Kernels.lean:760-781`, `TradeAndLiqOps.lean:97-111` |
| `RefreshLeg` (permissionless) settles one leg; Liquidate needs every other leg of the victim fresh in the same slot. | `TradeAndLiqOps.lean:75-120`, `:228-250` |
| A transaction reads at most 64 accounts, and nothing in Core bounds the number of portfolios with a leg in one market. | Solana limit; `Kernels.lean:862-872` (`activeLegs` +1 per new leg, no cap) |

**Consequence (impossibility, informal but tight).** For an ACTIVE market whose open legs do not fit in one transaction,
no instruction can decide from on-chain data whether an uncharged shortfall exists or how large it is: the market account has
no aggregate that bounds it, and the per-leg figure depends on cross-market capital ordering (r3 veto). The only upper bound
Core gives is the whole buffer (`c = min(sf, buffer)`, `Kernels.lean:701`). So a design that (i) lets stakers exit while
positions are open and (ii) fits in one transaction can, in some reachable state, pay an exit ahead of an uncharged loss. Of three
properties (live exits, a bounded transaction, no exit ahead of an uncharged loss) two can hold together for an ACTIVE market with unbounded legs. v1-v3 tried for the three and lost one each time (r1/r2: timing, r3: capital ordering
and liveness).

What Core DOES give, with O(1) reads:
- **Final.** `RESOLVED` is reached from WINDDOWN with `oiLong = oiShort = rawBasisLong = rawBasisShort = activeLegs = 0`
  (`Core/SimpleOps.lean:294-297`). No handler can charge in `RESOLVED` (Liquidate and ClearDeadLeg refuse it, see above),
  trades refuse it (open needs ACTIVE, reduce/close needs ACTIVE or WINDDOWN: `Kernels.lean:954,1022,1066`), DepositBuffer refuses it (`VaultOps.lean:191-192`), and `RESOLVED` is absorbing over the 21 Core ops (Toly's
  `MktBufStepLaw` first conjunct, `Verify/TypedBufferNavAndBounty.lean:110-115`). `WithdrawBuffer` still works there
  (`VaultOps.lean:202-205`). So once the market is RESOLVED, or its account is gone or reincarnated (IM then treats the pool's
  cash as 0, `InsuranceModule.lean:703-711`), the buffer can never be charged again.
- **Flat.** The same five counters at zero mean there is no open leg, so nothing can be charged until a new leg opens.
  A new leg opens at `entryK = kSide` (`Kernels.lean:866-871`) behind initial margin, so it carries no loss at birth. Core
  relies on exactly this predicate to resolve and to close a market (`SimpleOps.lean:295-297`, `:336-341`).
- **Lifecycle.** ACTIVE -> WINDDOWN happens on a stale oracle (permissionless, `SimpleOps.lean:272-284`), when a
  charge empties the buffer (`Kernels.lean:810-813`), and in a Liquidate whose wipeout would leave the remaining OI below `ADL_MIN`
  (the ADL floor, `TradeAndLiqOps.lean:351-362`); these are the start paths this record found. There is no admin wind-down. In WINDDOWN a third party can close the legs
  (`ClearDeadLeg`, `TradeAndLiqOps.lean:382-425`, `closeSingleLegSide` wind-down branch `Kernels.lean:503-512`) and then
  a third party can `ResolveMarket` (`SimpleOps.lean:287-305`, no signer).

Toly's own buffer-pool semantics (IM kind 1, his #148/#163 and our #167): an LP who queues a withdrawal stays exposed during
the delay and is paid `min(cap, live pro-rata of B)`. "Loss" there means a CHARGE: the end-to-end exit theorem is "cap minus at
most my share of the bad debt charged meanwhile" (`InsuranceModule.lean:647-760`, `exitCapLimit` `:615-631`, `requestNav`
`:777-779`). A loss charged after an LP has left is not that LP's.

## 2. Requirements (PROD-005) and what each design can meet

R1 creator first loss; R2 the ledger takes a loss that Core charges to the buffer from the junior before the seniors (what takes or blocks staker value outside that rule: section 8.1, STAKER-RISK); R3 no exit ahead of a loss that exists on chain; R4 staker exits not
blocked by market state (what can still refuse one: section 8.1); R5 conservation. By §1, R3-for-stakers and R4 conflict in an ACTIVE market with open positions. They do NOT
conflict for the creator: the creator's capital is a bond, and it is reasonable for it to wait for finality.

## 3. Designs compared

### (a) Locked junior bond ("v4", chosen)
- The creator's junior stays in the ledger over the tranche's one IM receipt (unchanged architecture, BT:1-30). In the ledger, a loss
  that Core charges to the buffer settles junior first (proven `settle_junior_first`, `settle_loss_within_junior`; not a promise about issuer powers, section 8.1).
- **The junior waits for a market state with no possible charge** (the v4 rule; v6 replaced its details, and the rule as shipped is
  JUNIOR-RELEASE, section 7.1). One
  instruction (`JuniorWithdraw`, op 7), no ticket, no sweep, no pending-loss estimate. Junior tickets (v1-v3 ops 7/8/9 with
  `jPending`, BT:1730-1836) are removed.
- **Stakers** keep the v2 tickets that the councils accepted: request, `exitDelay`, complete within `exitWindow` or expire
  (r1 #2 fix) [CL-ticket-window], pay `min(live share, claim share at request)` (r2 #6 fix) [CL-exit-capped], which is Toly's IM exit rule one level up. No sweep,
  no 1084/1085/1086/1087 paths (they are what r3 vetoed or flagged for liveness). Fixed account lists.
- **`exitMode`** (cfg, chosen by the creator at Init, visible to stakers): `0` live is the default. `1` strict was removed in section 6.1 (v5 Init refuses it).
  The refusals that remain on a staker exit in live mode: EXIT-LIVENESS, section 8.1.
- Soundness:
  - R1 + creator part of R3, with a real staker in: Core can charge a leg only while the market is not final and not flat (§1, Core code read); the junior gate answers OPEN exactly when the market is live, not RESOLVED, and an open-position counter is non-zero [CL-open], and `gate_nonzero_no_open_position` [CL-gate] states the other direction of that classification. With a real staker in and the gate OPEN, JuniorWithdraw is refused (1088) [CL-locked], so the creator cannot take the junior out ahead of a loss that Core then charges.
    When the gate answers OPEN and there is NO real staker, it does not block (`BufferTrancheVerify.juniorGateChk_spec`: OPEN implies `NoRealStaker`). The sequence as it runs: the creator posts a notice; after `2*exitDelay + 2*exitWindow` slots it is usable; JuniorWithdraw takes the announced amount on an OPEN market even when Core has not yet charged a visible loss; using the whole notice clears `jPending`, so 1086 no longer blocks; a later depositor then meets the smaller junior, which its quote shows and its `minJunior` binds (1085). So a loss that exists before such a release is not covered by the junior that was there before it; the story of 7.1 runs as a sequence, not as a race. This uses no pricing at all; it rests on Core's status guards and its resolve predicate. The r1 #1, r2 #1 (creator part) and r3 #1 (creator took 7.0) routes are closed for states with a real staker only.
  - R2: in the ledger, a loss that Core charges to the buffer is taken from the junior first, and the seniors lose only once the junior is 0 [CL-junior-first]. That is Core's settle accounting and nothing wider: it is not a promise that no staker loses anything. Value that leaves outside it (the issuer's move or burn on an `allowFreeze == 1` dex, X4) is a loss that does not pass the ledger; the shortfall lands on whoever withdraws last from the dex vault (section 8.1), and the freezes and refusals of section 8.1 block exits; STAKER-RISK is the list. A staker exit can move a loss onto other stakers when that loss is larger than the junior's total [CL-exit-bound]; then the excess is shared pro rata among the stakers present when Core charges it (Toly's IM semantics, #167), and the leaver's exposure ends when their exit lands [CL-exit-bound]. With `exitMode = 1` (a v4 mode, removed in v5) stakers also waited for final or flat, so R3 held for them as for the creator.
  - R4: staker exit liveness in live mode (what can still refuse a completion: section 8.1, EXIT-LIVENESS). The junior waits for final or
    flat; a stale oracle makes the market final permissionlessly (StartWindDown -> ClearDeadLeg -> ResolveMarket).
  - R5: unchanged (`settle_conserves`; payouts measured from IM's token transfer, BT `exitIm`).
- Product impact: creator capital is a market-life bond (released as JUNIOR-RELEASE, section 7.1, says). Stakers: same UX as Toly's buffer pool, plus a junior that the ledger charges first (scope: R2 above and section 8.1) and that the creator releases under the rules of section 7.1. Strict mode trades staker liquidity for R3.
- Residual: in live mode, a staker who exits after a loss larger than the junior's total becomes visible and before Core charges it escapes their share of the excess (documented, measured by a row). Direct IM stakers on the same pool keep Toly's
  rules (r1 #5 / r3 #4, bounded by `foreign_stakers_never_hurt`). The flat predicate trusts Core's five counters, which Core
  itself trusts for ResolveMarket/CloseAccount (TECH-025).
- Effort: small. Net code shrinks (sweep, net view, oracle gate and junior tickets go, about 300 lines); one gate function,
  one handler, one mode flag, handler-level theorems.

### (a') Junior escrow outside the buffer; stakers are plain IM pool LPs (Toly's exits literally unchanged)
- Junior cash sits in our escrow; a permissionless `Cover` pays each new Core charge (delta of the monotonic
  `Market.cumBadDebtPaid`, `Kernels.lean:705`, `Layout.lean:297`) back into the buffer with `DepositBuffer` (`VaultOps.lean:175`).
- Unsound: `DepositBuffer` raises each pool share pro rata (`depositNav` = `B`, IM:479-488), so a third party can bundle
  `[Liquidate (the charge), IM Deposit D, Cover]` in one tx and take `c*D/(B+D)` of the cover meant for the earlier stakers
  (the r1 #3 pattern, HIGH). It also takes the creator's money out of buffer depth (a charge larger than `B` winds the market
  down at `Kernels.lean:810-813` even with escrow left). Rejected.

### (b) Settlement windows opened by a permissionless "charge everything" sweep
- Exits are paid inside a window that a sweep opens after charging (or proving zero) each bankrupt leg of the market.
- Unsound or not live: the sweep must cover each open leg in one tx (r3 HIGH, 64-account limit), a multi-tx sweep is broken
  by churn (a swept leg closes and a new one opens; v3 REASSESSMENT option E), and pricing a leg needs worst-case capital
  after the portfolio's other markets (r3 veto), i.e. reading the other legs' markets, or counting free capital as 0, which
  over-prices hedged books (r3 LOW #6). Liquidate also needs the other legs fresh in the same slot (`TradeAndLiqOps.lean:228-250`).
  Rejected.

### (c) Tranche PDA as the market's `bufferAuth` (no IM pool)
- `B_m` would belong 100% to the tranche, so direct IM stakers disappear (fixes r1 #5 / r3 #4) and NAV is exactly `B_m`.
- It does not touch the timing problem: Core still charges late, and the ledger already attributes each charge junior first
  at the next touch (each op settles first). "Burn at post-charge NAV" holds after the charge has happened. It needs a
  launcher change (bufferAuth is birth-frozen at CreateMarket, `SimpleOps.lean:143`; the launcher pins it to the IM pool,
  spec §5.4) and gives up Toly's verified pool exits. Rejected for now; a possible later O6 fix.

### (d) v3 plus worst-case capital and a bound for unswept legs (the r3 convener's suggestion)
- Needs, per leg, the other legs' losses (other markets' K) and a finite bound for legs not in the tx. §1 shows the largest bound Core gives is the buffer, which prices each exit at 0. Rejected.

## 4. Choice

(a), with `exitMode = 0` (live) as the default. Among the designs compared, (a) meets R1, the creator half of R3, R4 for stakers and R5 with O(1) on-chain checks and no pricing of uncharged losses. Its residual is Toly's own buffer-pool rule, applied to a loss larger than the creator junior's total.

Reversible defaults recorded for Khubair (not blockers):
1. Creator junior is a market-life bond (released as JUNIOR-RELEASE, section 7.1, says).
2. Stakers default to live exits (Toly semantics beyond the junior); a creator may choose strict mode per market.
3. Ship status: keep BufferTranche off for the 16 Dec RC (unchanged recommendation); v4 goes to a lite council with the goal
   text in RESULT.md.

## 5. What changes in BT (v3 -> v4)
- Remove: `pendingDebt`/`sweep*`/`netSplit`/`syncNet`/`liveNavNet` charge arg/`requireOracleFresh` (BT:844-990), the
  `jPending/jUnlock/jReqSlot` junior ticket (BT:1730-1836), error paths 1084-1087 (codes retired).
- Add: `marketGate` (pure reads of the pinned market: live, status, five counters) and `juniorAllowance` (pure UInt64 function,
  used verbatim by the handler), op 7 `JuniorWithdraw(amount)`, `exitMode` in the old `juniorDelay` slot, errors 1088
  `juniorLocked`, 1089 `seniorLocked`. Cfg version 4.
- Keep: settle, cushion on senior deposits (gross `jv` now that no junior ticket is queued), deficit-open refusal (r1 #3), canonical
  pins (r1 #4 / r2 #5), junior deposit fills the deficit (r2 #2), claim-share cap (r2 #6), expiry window (r1 #2).
- Theorems: gate facts over the runtime `juniorAllowance` (UInt64), a handler-level theorem that a successful
  JuniorWithdraw (and strict CompleteExit) read a final-or-flat pinned market before the first write, and a UInt64 = Nat refinement
  for the loss branch of `applySettle` (the junior-first step).

## 6. v5 (council lean-buffertranche-r4: FAIL 5.8, one veto)

r4 agreed the v4 approach closes the r1-r3 class (no seat found a path to FLAT/FINAL with a chargeable loss). Its findings were
about liveness and disclosure. Decisions:

### 6.1 Strict mode removed (r4 #1, VETO)
v4 `exitMode = 1` made `CompleteExit` wait for a final or flat market. One open position, owned by someone else (two dust legs in two wallets are cheap), keeps the market OPEN, and with a fresh oracle the stale-oracle wind-down is not available, so a staker exit could keep failing 1089
for as long as that position stayed open. Options:
- bound it (fall back to live after `N` slots): the leaver then waits `exitDelay + N` while their shares stay exposed. That is
  a live cfg with `exitDelay' = exitDelay + N`; the extra is early completion at a flat moment. No protection gained
  over a longer delay, one more mode to explain.
- a sticky "flat was seen after unlock" stamp: the same griefer keeps one leg open forever, so it never fires.
- remove it (chosen). `checkInitParams` refuses `exitMode != 0` (1068; handler theorem `init_exit_mode_live`), `CompleteExit`
  reads no gate, `strictGateChk` and 1089 are gone. A creator who wants stakers exposed longer raises `exitDelay`
  (up to `MAX_DELAY` = 1,512,000 slots).

### 6.2 The junior lock, stated truthfully, and the excess above the cushion (r4 #2, #5)
The lock is intended: while real stakers are in, the creator's capital stays as long as Core could still charge them. r4 #2 is
right that "free when flat" hides the fact that a single open position plus a fresh oracle can hold it for the market's
life [CL-open]. v5 states that in the header and in client output (`trancheDisclosure`). What becomes releasable:
- no real staker (`seniorShares <= DEAD_SHARES`): all of `jv`, at once, on any market (v5 only: r5 VETO, replaced in §7). With no staker in, the junior covers no deposit yet; a later staker deposits against the junior it can see (cushion check, and v5 `minJunior` so a release does not front-run the
  deposit, 1085). Handler theorem `junior_withdraw_gated` now concludes `NoChargePossible ∨ NoRealStaker`.
- final market: the junior is released as JUNIOR-RELEASE (section 7.1) says.
- flat market with real stakers: down to the cushion, and an amount announced with op 8 `JuniorNotice` at least
  `exitDelay + exitWindow` slots earlier (1084). A staker who requests when the notice appears is out before the cut
  (theorem `notice_reaction_window`). While announced, the amount still takes losses first, and new deposits are checked
  against the junior that stays (`juniorKept = jv - min(jPending, jv)`). This answers r4 #5 (instant 10x cut with no notice).
- Rejected: releasing the excess above the cushion while the market is OPEN and stakers are in, even with notice. A loss bigger
  than the cushion that is visible but uncharged through the notice would then move from the creator to the stakers. That is
  the r1/r2 veto pattern (O1) again; no notice length fixes it because Core charges late.

### 6.3 The live-mode residual (r4 #3)
A staker's shares are exposed exactly from request to completion (`exitDelay` .. `exitDelay + exitWindow` slots): losses charged in
that window are shared pro rata after the junior is gone, a charge after completion is not theirs. That is Toly's IM kind-1 delayed
exit (IM:615-645, 777-779, 786-833) one level up. A bounded window that makes the excess exact for stayers and leavers is the exit
delay itself; holding payouts in escrow for longer is the same as a longer delay. So v5 keeps the rule and discloses it with numbers
(header, client `trancheDisclosure`, this file): the leaver escapes at most `x * (c - jv) / SS + 1` (`exit_before_charge_bound`), in the ledger
debit, with `c` the part of the charge the tranche would have borne had the leaver stayed;
r4 Risk R2: stakers A 50 + B 50, junior 20, loss 60; A's exit lands before the charge: A gets 50 (fair 30), B keeps 10 (fair 30).
Within the junior the cost to stayers is 0 (`exit_before_charge_within_junior`).
Measured on v5 (findings3, launcher v7), alice 100 + bob 60 senior, junior 40: bob requests after a visible loss and his exit lands
before Core's charge. Charge 79 (r2-1A): bob gets 60.00 against a charge-first fair 45.37, escaping 14.63 (bound 14.63), and alice
loses 39.00 against a pro-rata 24.38. Cross-market charge 130 with no price move (r3-1): bob gets 60.00 against a fair 26.25,
escaping 33.75 (bound 33.75), and alice is left with 10.00 against a fair 43.75. The creator takes 0 in both. In these runs
(no direct InsuranceModule depositors) what the leaver escapes lands on the stayers; direct depositors on the pool bear a part of it.
The payout (`handleCompleteExit`, `senior_exit_capped`): the ledger debit is the smaller of `floor(x * sv / seniorShares)` after the settle of the
completion and `capVal`, the `floor(x * claim / seniorShares)` that `handleRequestExit` stored after its own settle. `claim` is a recorded field, not a sum a
reader can rebuild from losses and gains. What writes it: a deposit adds its credit (with just the dead shares left, a `claim` above `sv` is first set to `sv`); with a
real staker in, a gain adds the senior part of the split; a completion sets it to `max(claim - floor(x * claim / seniorShares), sv)` with the `sv` left; the creator's
withdrawal on a final market with no real staker sets it to 0. A loss does not write it. So after an exit at `claim > sv` it can be below "senior
value plus the losses that gains have not made good" (rows u33, u40; council lean-checklist-buffertranche-r3 finding 1). In this record "senior
deficit" means `claim - sv` on the recorded fields and nothing else.

### 6.4 Other r4 findings
- #4 e2e on the head launcher: the btranche e2e now sets up markets with launcher v7 (25030cc4, the head pin) through
  `e2e/btranche-world.ts`; RED/GREEN reruns use the head files only.
- #6 O7 (direct IM stakers on the delay-0 pool) unchanged and disclosed with its size: they can raise the tranche's share of a
  charge by up to their own share. Fix path stays §3(c) (tranche PDA as bufferAuth, a launcher change).
  O8: the gain branch is now refined too (`BufferTrancheRefine.gainSplitU_refines`, applySettle stores `gainSplitU` verbatim);
  theorem docs state their scope (Nat ledger model, `c` in tranche NAV atoms); RESOLVED-absorbing cites Toly's per-op proofs
  (`compiled_core_liveOps_discharge_ins_buf_laws`, TypedCoreLiveOpsDischarge.lean:2842), not the `MktBufStepLaw` definition.
- #7 LOW: jclaim cut rounded up (`mulDiv64Ceil`); dead-share value to the junior at FINAL; a flat WINDDOWN market stays FLAT
  (documented: run Core's permissionless ResolveMarket first).

### 6.5 What v5 changes in code (v4 -> v5)
Init: `checkInitParams` (exitMode 0 only), cfg version 5. CompleteExit: no gate. Gate: `juniorGateChk` lets OPEN through only with
no real staker. JuniorWithdraw: notice rule, dead-share sweep at FINAL, ceil cut. Op 8 JuniorNotice (cfg fields jPending@432,
jUnlock@440, jReqSlot@472, unused since v4). DepositSenior: cushion on `juniorKept`, optional `minJunior` (25 B data). applySettle:
gain branch through `gainRemU` / `gainSplitU`. Errors: 1084 noticeRequired, 1085 juniorBelowMin (retired v3 codes reused), 1089
retired. Layout unchanged (480 B cfg).

## 7. v6 (council lean-buffertranche-r5: FAIL 6.67, one veto)
Record: `~/percolator-ops/ledger/council/2026-12-15-lean-buffertranche-r5/`. Judged plean#2 1cd6e86, ELF f1238019.

### 7.1 A junior release must not race a staker's deposit (r5 #1, VETO)
User story: no staker is in yet. Dave's short is bankrupt at the current mark and Core has not charged it (29 of loss, junior
39.999). Bob's client reads the tranche and sends a 60 deposit. The creator sees it and takes 27.499 of the junior first. v5 let
that land (no real staker, OPEN or not), Bob's deposit landed against 12.5 of junior, Core charged 29 and Bob lost 16.499.
v5's `minJunior` would have refused it, but it was optional and the client omitted it.
v6 closes it on both sides:
- Withdraw side: on a market that is not FINAL, a release, real stakers or not, takes at most `amount <= jPending` from a notice
  that has matured and not expired (`requireNotice`, 1084; handler theorem `junior_withdraw_noticed`). A depositor is checked
  against `juniorKept = jv - jPending`, and a release of announced junior leaves it unchanged (`release_keeps_kept`). So no release
  can lower what a depositor counted on. A new notice can lower it, but it needs `2*exitDelay + 2*exitWindow` slots to mature, and
  the depositor, once in, is a real staker (the OPEN lock applies, and on FLAT the staker can leave first, §7.2).
- Release window (added after an independent attacker read of v6, F1): with no staker and a matured notice, the creator could still
  pull the ANNOUNCED part just before a first deposit, ahead of a visible uncharged loss. The deposit then landed against exactly
  the `juniorKept` it was shown, but the race still decided whether the creator escaped the loss. So while an announced release
  is usable (`jPending > 0`, `jUnlock <= now <= jUnlock + exitDelay + exitWindow`) no senior deposit lands (1086,
  `requireNoLiveRelease`, model `no_deposit_while_usable`). The release rule outside that window is JUNIOR-RELEASE below. The creator can
  close the window early with notice 0 or by using it.
- Deposit side: `minJunior` is mandatory (DepositSenior refuses data shorter than 25 B; theorem `deposit_min_junior_mandatory`).
  The client staker path (`quoteStakerDeposit` -> `stakerDeposit`) sets it to the junior the quote showed, so a new notice between
  quote and landing refuses the deposit (1085).
Cost: with no staker, the creator now waits `2*exitDelay + 2*exitWindow` slots to leave a market that is not final, and deposits
pause for at most `exitDelay + exitWindow` slots per notice. FINAL needs no notice (JUNIOR-RELEASE).
<!-- canon:begin JUNIOR-RELEASE -->
- **JUNIOR-RELEASE (canonical statement; the ONLY place the release rule is written. The header, handler docstrings and client text point here).**
  JuniorWithdraw (op 7) reads the market gate first (`juniorGateChk`) and then:
  - FINAL (RESOLVED, or no longer the pool's live Core market; `GATE_FINAL`): any `amount <= jv`, in one instruction. No notice is checked
    (`if gate != GATE_FINAL then requireNotice` in `handleJuniorWithdraw`) and no cushion applies (the cushion check runs only when
    `gate == GATE_FLAT && real`); with no real staker left the dead shares' value moves to the junior first (`handleJuniorWithdraw`).
  - every other market: only `amount <= jPending` from a notice that has matured and not expired (`requireNotice`, 1084); with real stakers
    never while OPEN (1088), and on FLAT only down to the cushion `jv' * 10000 >= juniorMinBps * sv` (1069, `requireRatio`).
    - The payout of every release goes through the same exit path as a staker exit (`exitIm` and the token transfer), so the refusals and
    issuer powers of EXIT-LIVENESS (section 8.1, X1-X12) apply to it as to a staker exit, FINAL included. 7.1 does not restate them.
  - A depositor's protection is `juniorKept = jv - jPending` and its mandatory `minJunior` (1085); no senior deposit lands while a notice
    is usable (1086). On a FINAL market nothing can be charged any more, so the amount a deposit counted on no longer protects anyone (ASSUMED from Core's status guards, read there; not proven here).
<!-- canon:end JUNIOR-RELEASE -->
### 7.2 The notice gives every staker exitDelay + exitWindow slots to react (r5 #2)
v5 matured a notice at `r + D + W`, so a staker requesting later than W slots after it finished after the cut (W can be 1 slot), and
a matured notice did not expire. v6: `jUnlock = r + 2D + 2W` (`noticeUnlock`); a request at any `k < D + W` slots after the notice
has its whole ticket window `[r + k + D, r + k + D + W]` before `jUnlock` (`notice_reaction_window`; `2D + W` would have left the
last reactor one slot, attacker read F3). The notice is usable only until `jUnlock + D + W`, then expires
(`noticeUsable`, `notice_use_bounded`), so the cut cannot wait for a flat moment stakers cannot foresee. An expired notice still
counts against deposits (`juniorKept` is conservative) until the creator withdraws it (notice 0) or posts a new one.

### 7.3 The disclosure is on the staker path (r5 #3)
`quoteStakerDeposit(conn, prog, cfg, expect)` runs `verifyTranche` and `readTranche` and renders `trancheDisclosure` with the live
numbers (junior, junior kept, exit delay/window, notice windows or the announced release with its slots, the residual with the +1
atom and "the last stakers to stay can lose everything" [CL-exit-bound], direct IM depositors, the dead-share gain at FINAL). `stakerDeposit(env, quote, ..)` takes a quote and refuses one with problems, for another cfg or without disclosure, and
returns the instruction with the lines it was bound to. The raw `depositSenior` throws without an explicit `minJunior` and without an explicit `minShares` (r16; before r16 a missing `minShares` sent the word 0); it sends the `minShares` it is given, so an explicit `0n` sends the word 0 (test setups). Only `stakerDeposit` supplies a non-zero `minShares` from the live quote (and it passes through a `minShares` the caller gives, `0n` included). In both cases the bound on what a later landed deposit can lose is the program's price guard (1090, D1 in section 8.1), not the client; a re-seed (D1: the first deposit, or one when the senior value is 0 and no real staker holds shares) is not guarded in either case.
`verifyTranche` accepts only version 7 (v4 ignores `minJunior`, v5 has the veto). The quote reports `depositsBlocked` inside a
release window and `stakerDeposit` refuses it. Tests: `e2e/btranche-client-unit.ts` (offline) and findings5 r5-3 (on chain: an old quote is
refused after a notice, a new quote shows it and lands); the main e2e's stakers deposit through this path.

### 7.4 Other r5 findings
- #4 (the junior locked while a leg is open with stakers in): kept. Product call, unchanged from §6.2: releasing the excess
  while OPEN moves a visible uncharged loss from the creator to the stakers (O1). Disclosed in the header and client output.
- LOW: the dead-share gain during the last staker's exit goes to the creator at FINAL: disclosed (header, client). The residual line
  now has the +1 atom and the last-stayer case. `gainSplitU_refines` bounds and "CI does not run the e2e" unchanged (CI checks that
  the committed GREEN summaries name the pinned ELF).

### 7.5 What v6 changes in code (v5 -> v6)
cfg version 6 (layout unchanged). JuniorWithdraw: `requireNotice` on each non-FINAL gate, before the first write; the FLAT+stakers branch
keeps the cushion check (no other check there). JuniorNotice: `jUnlock = now + 2*exitDelay + 2*exitWindow`. DepositSenior: `requireNoLiveRelease`
(1086, retired v3 code reused). `requireNotice`: `amount <= jPending`,
`jUnlock > 0`, `jUnlock <= now <= jUnlock + exitDelay + exitWindow`. DepositSenior: `ix.len >= 25`, `minJunior` always checked.

## 8. v6 r12 (council lean-buffertranche-r6: FAIL 6.5, one veto; owner patch by lane lean-launcher-fix12)

### 8.1 InitTranche binds the market INSTANCE, not its address (r6 #1, VETO)
- Attack (r6 repro A1-A8): the creator lets his empty verified market go stale; one permissionless tx winds it down, resolves and closes it.
  He re-creates the same address with his wallet as oracleAuth (new marketId) and a buffer pool at a lower PDA bump (IM's InitPool takes
  the bump from instruction data), then runs InitTranche with the old launcher record. v6 r11 accepted it: its own check
  `pool.marketId == mkt.marketId` compares the market with the NEW pool, not with the record.
- Fix: InitTranche calls the launcher r12 `verifiedNow`, which requires `Launcher.instanceBound`: the market is on the launcher's dex,
  carries the record's marketId, and its oracleAuth is the record's oracle PDA (one definition, shared with Op 9 and Activate). Then
  `requireCanonicalBufPool`: the pool is the market address's canonical `buf_pool` PDA (cooldown 0, delay 0). Rows: btranche-findings8
  BT18 (the council's sequence, refused badRecord), BT19 (an honest launch at a non-canonical pool bump: refused badPool), and (r13) one row per instance conjunct, each re-created with a single conjunct differing:
  - BT18b (council r7 ATK-R7-1): M1 launched on a NON-canonical pool, closed, M2 re-created on the free CANONICAL pool with the record's
    own oracle PDA: only the marketId differs. Refused badRecord; mutant Bt12VnIdNoMarketId LANDS it (r12's BT18b also used a
    non-canonical pool, so that mutant died there by refusal 1065 instead of 1066);
  - BT18c (r13): as BT18b, but M2 on a fresh dex numbered up to the recorded marketId: only the dex differs. Refused badRecord; mutant
    Bt12VnIdNoDex LANDS it;
  - BT17: only the oracleAuth differs (mutant Bt12VnIdNoAuth).
  Mutants: Bt12VnNoIdentity, Bt12VnIdNoMarketId, Bt12VnIdNoDex, Bt12VnIdNoAuth, Bt12NoCanonPool.
<!-- canon:begin FRESH-DEX-RECREATE -->
- **FRESH-DEX RE-CREATE (canonical; BufferTranche.lean header and the client point here).** After InitTranche (r13, council r7 note 2; the r12 text "a re-created market reads as not live" was not exact): `liveNav` /
  `marketGate` compare the market's owner, size, magic and marketId with the pool, not the dex. A same-dex re-create has another
  marketId and fails that comparison; a re-create on any other dex numbered up to the same marketId passes it and reads live to the
  tranche. There is no value path for it: BufferTranche passes its pinned dex to Core, which requires it to be the market's dex on
  both sides (DepositBuffer Core VaultOps.lean:187, WithdrawBuffer :220), and Core closes a market only with buffer 0 (SimpleOps.lean:338).
  Row btranche-findings8 ATK8 (the council r8 Attacker seat row, committed in lane fix9) runs it after InitTranche: the client's mirror of
  liveNav/marketGate (`readTranche`) reads M2 live (gate not FINAL), DepositJunior is refused with the pinned dex (Core dexMismatch 127)
  and with M2's dex (pinMismatch 1061; both codes asserted), the creator's tokens do not move, and `verifyTranche`
  reports "the market is on another dex" (`trancheIdentityProblems`, client/launcher.ts). BT20 is the same-dex re-create (marketId flagged).
  The deposit side is that row; the withdraw side (WithdrawBuffer's dex check, VaultOps.lean:220) is a code read with no row (see EXIT-LIVENESS X3).
<!-- canon:end FRESH-DEX-RECREATE -->
<!-- canon:begin EXIT-LIVENESS -->
- **EXIT-LIVENESS and STAKER-RISK (canonical; the ONLY place the list of what can refuse a staker exit, take staker value outside the ledger's junior-first rule, or cost a depositor value at the deposit is written (D1). This list is the STAKER-RISK list: every protection statement elsewhere is scoped by it or points here, and restates nothing).**
    Scope: a staker's CompleteExit on the market the tranche is bound to (the creator's JuniorWithdraw pays through the same `exitIm`, so X1-X12 apply to it). Code read (council r8 note 1 and r9 findings 1-2; seat
  evidence risk-evidence/code-read-trace.txt R1, exit-state-enumeration.txt S2, attacker-evidence/code-read-trace.txt T1-T2).
  What cannot refuse it: no market gate, oracle state, open position or sweep (CompleteExit never reads `marketGate`; it reads only
  `liveNav`; v5 Init refuses `exitMode != 0`; row btranche-findings4 r4-1.exit-with-griefer-leg).
  What can still refuse it (the refusals of the exit path `exitIm` and the token transfer that this record found; X1, X3, X5, X6, X7, X10 and X12 are refusals or reverts that move no value, X2, X4 and X8 are issuer powers that exist only when the dex was created with `allowFreeze == 1`; X9 is a trust dependency on the program upgrade authorities; X11 is a rounding in the payout, not a refusal):
  - X1 whole-share floor: a payout of at least 1 atom that is worth less than one IM pool share is refused `dustExit` 1077 (`exitIm`). A payout of 0 is not refused (Payout 0 below).
    The floor is `buffer / totalShares` and anyone can raise it with a donation (Core DepositBuffer has no bufferAuth check,
    `Core/VaultOps.lean:175-200`; row btranche-e2e Y0 is a stranger's donation). The refused payout is below one pool share. Row btranche-findings11 Y4.dust-exit covers 1077 (books with `Market.buffer` = 2 x IM shares: the creator's 1-atom JuniorWithdraw burns 0 shares).
  - X2 issuer freeze: a dex may allow freezable quote mints (`allowFreeze == 1`, `Core/SimpleOps.lean:32-41`). InitTranche does not require
    `allowFreeze == 0` (`handleInit` reads the dex magic and the quote mint only). If the issuer freezes the
    dex vault, the staker's destination token account or the tranche's staging account (X8), the payout transfer reverts and so does every completion that pays more than 0.
    This is token-program behaviour (ASSUMED); the allowFreeze facts above are a code read. Not run on chain.
  - X3 a market closed and re-created on another dex: Core closes a market only with buffer 0 (`Core/SimpleOps.lean:338`), so the
    close leaves the stakers' value at 0. If the market keypair holder then re-creates the address on another dex numbered up to the
    same marketId (it reads live to the tranche, see FRESH-DEX RE-CREATE above) and its buffer becomes nonzero (anyone can donate,
    as in X1), every CompleteExit with a payout > 0 reverts on WithdrawBuffer's dex check (BufferTranche.lean `exitIm` -> IM withdraw ->
    `Core/VaultOps.lean:220`), the shares stay, so CloseReceipt refuses and the receipt rent stays locked. The books show a paper value that
    cannot be redeemed (the donation itself is stuck: WithdrawBuffer needs the market's bufferAuth, the tranche's pool, to sign,
    `VaultOps.lean:221-222`, and IM pins the old dex, IM withdraw `dex == pool.dex`). With buffer 0 the payout is 0 and the completion lands.
    The state is a code read: it needs a full Core charge before the close, so no row drives a staker through it.
  - X4 issuer powers on an `allowFreeze == 1` dex: Core's own comment (`Core/SimpleOps.lean:36-40`) says the opt-in admits Token-2022 quote mints
    with `DefaultAccountState` and `PermanentDelegate`. For such a mint the issuer (or its permanent delegate) acts at the token program, outside
    this program and outside the tranche's books: it can freeze (X2), start new token accounts frozen, and move or burn tokens in the dex vault or
    in a staker's token account. A move or burn out of the dex vault is a loss of value, not a refusal. InitTranche does not check `allowFreeze`
    (`handleInit`); a staker or creator who needs these powers absent must check the dex's `allowFreeze` byte and the quote mint
    themselves. Disclosed here. Product decision for the beta: no ELF change. Core accepts `allowFreeze == 0` only for a mint with no freeze authority
    (`Core/SimpleOps.lean:36-41`), so requiring it at InitTranche would bar every mint that has a freeze authority (USDC is one); such a dex is created with `allowFreeze == 1` and X2, X4 and X8 are in scope for it.
    Token-program behaviour is ASSUMED; the allowFreeze facts are a code read. Not run on chain.
  - X5 ticket window and class limits: a staker's CompleteExit refuses before `unlock` (`timerActive` 1071) and after `unlock + exitWindow` (`ticketExpired` 1080,
    `requireTicketLive`; a missed window is a new request and a full `exitDelay` again, section 8.3 R6-4), refuses pending shares above the receipt's
    (`insufficient`) or above the senior class's (`birthMismatch`). These four apply to CompleteExit only, not to JuniorWithdraw (the creator has no ticket; its limits are in 7.1). `exitIm`, on both paths, refuses `insufficient` when the IM shares to burn exceed the tranche's
    IM receipt and `birthMismatch` when the staging balance falls (`exitIm`). Rows: btranche-e2e X4.complete-before-delay (1071) and X4.held-ticket-expired (1080); the class-limit refusals are rows btranche-findings11 Y3.complete-over-shares (`insufficient` 1076, a ticket above the receipt's shares) and Y3.complete-over-ss (`birthMismatch` 1078, a ticket above the senior shares), both on receipts the test wrote (marked [forged] there: no instruction produces them).
  - X6 IM and Core withdraw refusals under `exitIm`: IM's Withdraw (`InsuranceModule.lean:683-720`) refuses zero shares, more shares than the receipt holds
    (`insufficientFunds`) and a pool whose totals are inconsistent (`nonzeroState`); it has a cooldown check (InitTranche requires cooldown 0) and
    a `minPayout` check (BufferTranche sends none). Core's WithdrawBuffer (`Core/VaultOps.lean:206-233`) refuses zero amount, an amount above the buffer,
    a wrong dex, bufferAuth, vault or mint, and an aliased destination. Each reverts and moves no value. Code read, no row.
  - X7 the token program on the payout: a transfer from the dex vault or to the staker's token account can be refused by the token program for reasons
    other than a freeze (a closed or wrong-mint destination account, the mint's own transfer rules). Token-program behaviour is ASSUMED; no row.
  - X8 the tranche's staging account freeze: every payout of this tranche passes its pinned staging token account (`exitIm`: IM pays into the staging account, then the program transfers from it to the destination), the staker's CompleteExit and the creator's JuniorWithdraw alike, and every deposit passes it too. If the issuer freezes that one account (possible only on a dex created with `allowFreeze == 1`, X2), every CompleteExit and JuniorWithdraw that pays more than 0 reverts, for this tranche alone and whatever the state of the stakers' own accounts. Nothing is moved by the revert, but nothing exits while the account stays frozen, and the issuer decides how long that is. Token-program behaviour is ASSUMED; that every payout passes the pinned staging account is a code read. No row.
  - X9 program upgrade authorities: BufferTranche is deployed upgradeable (InitTranche pins the BPF upgradeable-loader ProgramData and its upgrade authority) and the tranche PDA owns the tranche's single InsuranceModule receipt, so whoever holds BufferTranche's upgrade authority can deploy code that signs as that PDA and withdraws the receipt's shares: stakers' value and the junior go together, and the ledger's junior-first rule does not apply to it. InsuranceModule and Core are a trust dependency in the same way, if upgradeable: their upgrade authorities can change what the receipt and the buffer pay, and this record does not claim their on-chain status (ASSUMED, not checked on chain). `verifyTranche` checks the pins; it does not check the upgrade authority of BufferTranche, InsuranceModule or Core. A staker who needs this absent must read the three programs' upgrade authorities on the cluster. Code read; not run on chain.
  - X10 settle wrap: `applySettle` refuses a gain that would take `claim` or `jclaim` past 2^64 - 1 (`arithmeticOverflow`). Every op that settles the ledger (Sync, deposits, RequestExit, CompleteExit, JuniorWithdraw) reads the same gain from the buffer and reverts with it, so while that gain is in the buffer those ops stay refused. It needs the books to hold of the order of 2^64 atoms (with 6 decimals, 1.8e13 tokens), so it is out of reach for a quote mint with a smaller supply; the revert moves no value. Row btranche-findings11 Y4.settle-wrap covers a `claim` wrap in Sync (forged `seniorGainBps`); the `jclaim` wrap and the other ops are a code read.
  - X11 payout rounding: `exitIm` burns the IM shares worth the ledger's `outVal` rounded down, and IM pays that burn rounded down again, so a payout (a staker's CompleteExit or the creator's JuniorWithdraw) can be less than the ledger debits by less than the value of one IM pool share plus 1 atom (strictly below `buffer / totalShares + 1`, where `buffer / totalShares` is the floor of X1). Proof sketch: the burn is `ims = floor(outVal * totalShares / buffer)` and the pay is `floor(ims * buffer / totalShares)`, and each floor loses less than its unit. Example: buffer 5, pool shares 3, debit 3 burns 1 share and pays 1, short 2 against 5/3 = 1.667 (council lean-checklist-buffertranche-r1 Risk, seats/risk-evidence/risk_math.log: over buffer and pool shares 1 to 59 and every debit up to the buffer, 97919 cases with a nonzero burn, 39488 exceed `buffer / totalShares` and 0 reach `buffer / totalShares + 1`); a hand argument plus that run, not a theorem. The difference stays in the buffer and goes to the remaining IM shareholders: the tranche's other holders through NAV, and direct IM depositors. A donation raises that share value (X1), and with it the possible shortfall per payout. The same rounding applies on the deposit side: the credit the tranche measures after the IM leg can be below the amount by up to one IM share's value (and, from the `liveNav` floor, can differ from that by one atom; it never exceeds the amount: 0 of 339337 cases of the r13 Risk emulation of the IM leg, seats/risk-evidence/imleg.log; a code read plus that run, not a theorem), and the D1 guard is measured after that rounding. Rows: btranche-findings13 W9.exit-model and W9.exit-pays-0 (a debit of 1 atom burns 1 share and pays 0); the bound itself is the hand argument and the enumeration of row u31 (e2e/btranche-client-unit.ts), no theorem.
  - X12 the IM receipt is not the tranche's (`liveNav`, #392 round 3, finding G2): every handler that reads the tranche's NAV runs `syncNow`, which calls `liveNav`: Sync, DepositSenior, DepositJunior, RequestExit, CompleteExit and JuniorWithdraw, so this refusal applies to a staker's CompleteExit and to the creator's JuniorWithdraw before `exitIm` runs. If the account pinned at `cfg.imReceipt` carries the IM receipt magic, `liveNav` checks it before it reads any shares, so a receipt with 0 shares is checked too: its owner program must be the pool's owner program (else `badImReceipt` 1064), its pool field must be the pinned pool and its owner field the tranche PDA (else `pinMismatch` 1061). Only an account with another magic reads NAV 0 and is not refused (a blank account, for example); after the checks, a receipt or a pool with 0 shares also reads NAV 0. An account closed to 0 bytes is not read as NAV 0: the call aborts (AccountDataTooSmall), which is the behaviour of the earlier program too. Without the check, a record written there before the first deposit (the creator holds the receipt key until then) could book a junior claim that no receipt backs. Reach: the receipt is created and owned by the tranche's own first deposit, after which its pool and owner fields are IM's and the tranche's; a third party cannot bring about 1061 or 1064 on such a tranche, and a change of those fields would need an IM upgrade (X9). A tranche whose receipt key was prepared by its creator before the first deposit refuses these calls until the record is gone. The revert moves no value. Limit: the check stops a false junior claim from being created, it does not repair one that is already stored. On a tranche whose `jclaim` was inflated by such a receipt under an earlier program (tested in the round 3 council rerun: false claim 100 under the release ELF b12eb1bc, program replaced by 5c8374a4, then DepositJunior 20 gives jv 20, jclaim 100), the upgrade leaves `jclaim` as it is. A gain refills an open senior deficit first and the junior gap (`jclaim - jv`) after it, so later gains fill that gap before the seniors get anything above their claim. The stored fields alone do not show such a claim: a false claim of 100 and an honest charged loss of 80 leave the same books (sv 50, claim 50, jv 20, jclaim 100), and a false claim that later gains have refilled shows nothing. Operator rule before upgrading a live tranche: do not decide from `jclaim` and `jv` alone; compare the junior deposits of the tranche's own history (its DepositJunior and JuniorWithdraw events and the receipt's shares) with `jclaim`. Code read of `liveNav` (BufferTranche.lean) and rows addon_392_buffertranche_sync_imrec (tools/scenario-harness/tests): a record of another program is refused 1064, a receipt of another pool 1061, the blank and genuine-receipt controls land; the other five handlers share the same `liveNav` call and have no row of their own for 1061 and 1064 here.
  - Payout 0 (not a refusal): `exitIm` returns before the 1077 check when the ledger debit `min(live, cap)` is 0, so CompleteExit lands, burns the ticket's shares and pays 0. The debit is 0 when the senior value is 0 after the settle (NAV 0: an empty buffer, a closed market), and when the pro-rata part or the cap rounds down to 0. A debit of 1 atom can also land and pay 0: at a pool share price below 1 atom IM pays `floor(ims * buffer / totalShares) = 0` (row btranche-findings13 W9.exit-pays-0). The burned shares take no part in a later gain or donation; CancelExit, or a ticket left to expire, keeps them. Client check: `completeExit` and `juniorWithdraw` of client/btranche.ts read the cfg, the receipt, the pool, the market and the IM receipt in one call, work out the paid amount as `exitIm` and IM do, and throw when it is 0 (rows u41-u43 of e2e/btranche-client-unit.ts, btranche-findings13 W9.client-refuses, btranche-e2e X5b.client-refuses-payout-0). JuniorWithdraw has the same property at an amount of 1 atom. The check is not a rule of the program: a change that lands after the read, an earlier instruction of the same transaction, another client, or the `completeExitUnsafe` / `juniorWithdrawUnsafe` builders (used by the program tests) can still land a payout of 0. Rows: tools/live-svm/tests/btranche_reaped.rs `closed_market_complete_exit_then_close_receipt` (closed market); an emptied buffer with a ticket open is a code read and the model rows u31-u33 of e2e/btranche-client-unit.ts, no on-chain row.
  - Not a refusal case any more: a closed market, not re-created (SIMD-0460 fix, lane int-simd460): Core CloseAccount deletes the market account (data_len 0).
    `liveNav` and `marketGate` test owner and size first and read the market only when it is full size, so a deleted market reads
    NAV 0 / FINAL: Sync, CompleteExit (payout 0, no CPI), CloseReceipt and JuniorWithdraw (clean 1076 with nothing left) run. Before
    the fix the magic and marketId loads ran first (Lean hoists every `(← …)` of a condition) and faulted on mainnet and devnet
    (AccountDataTooSmall), so receipts on a closed market could not be emptied or closed. Rows: tools/live-svm/tests/btranche_reaped.rs.
  What is not lost in X1, X3, X5, X6, X7, X10 and X12 (the refusal cases): no staker value moves; the refusal leaves the books and the receipt as they were. X2, X4, X8, X9 and X11 carry no such statement. This is a code read for
  X1-X12 and is not a tested row except where named (no row covers a frozen account; btranche-findings11 covers 1077, the class limits and the claim wrap, X1 and X5 in part and X10 in part; btranche-findings13 W9 covers X11 in part; ATK8 covers the identity side of X3; addon_392_buffertranche_sync_imrec covers X12 in a Sync).
  Deposit pricing (stated here once): a staker deposit is priced at the value Core has CHARGED, as the ledger has it after `syncNow`. A loss that is visible on chain but not yet charged is not priced (Core charges late, section 1), so a new depositor shares it with the stakers already in: it is charged to the junior first, and any excess over the junior is spread over all senior shares, the depositor's included. The depositor's `minJunior` and the cushion bound only the junior, not that excess. The rule is a code read of `handleDepositSenior` (`mulDiv64 credit ss sv`); no row.
  D1 Deposit price guard (v7, decision PROD-028, council r12 veto A5; a deposit item, not an exit item): a senior deposit that is not a re-seed (Re-seed below) mints `m = floor(credit * ss / sv)` shares, with `ss` and `sv` the senior shares and value after the settle that opens the deposit and `credit` the value the tranche measures after the IM leg. The program refuses it with `priceGuard` 1090 unless `m * sv * 10000 >= credit * ss * 9999`, that is, unless the shares are worth at least `credit * 9999 / 10000` at the price they were minted at, and it refuses `m == 0` (`belowMin` 1074). Before v7 the only limit was the caller's `minShares`, which the client defaulted to 0: a permissionless Core DepositBuffer donation raises the senior value, so with one real share in, a 1990 USDC deposit minted 1 share worth 999.99 USDC and the rest stayed with the earlier share holders (council r12 repro: loss 990.01 USDC; the creator recovers the dead shares' value at FINAL once no real staker is left). The guard bounds the rounding loss of a later deposit to 1 bp of the credit plus one atom (theorem `mint_guard_value_loss`, Nat model [CL-price-guard]). Proof status of the program: PROVEN is the `Nat` model only (`mint_guard_residue`, `mint_guard_split_iff`, `mint_guard_loss_bound`, `mint_guard_value_loss`; the split of `mint_guard_split_iff` is the shape `requirePriceGuard` evaluates, and no theorem relates the `UInt64` code to it). TESTED is that `requirePriceGuard` computes the model: ci/check-btranche-guard-model.py runs a Python model of its `UInt64` steps (wrapping `*` and `-`, exact `mulDiv64Ceil`) against `mintGuardOk` on 100000 seeded random books plus the neighbourhood of each threshold and prices near 1 (532473 cases, no mismatch; run in the lint job), and the on-chain rows btranche-findings9 D1.boundary-* with the mutants named below. `mulDiv64Ceil` takes the 128-bit slow path when `r % ss` is above 2^32 - 1, so the code is not free of 128-bit arithmetic. The first `require` (`r / ss <= credit / 10000`) is the one that refuses in D1.boundary-over-refused (a loss of 809 atoms against 800); mutant Bt13NoStage1 removes only that require and lands that deposit and the inflated one (without it, `credit - qa * 10000` wraps in `UInt64` when `qa > credit / 10000`, so the second require passes), while D1.boundary-stage2-refused stays refused (r16). D1.boundary-over-refused alone does not tell NoStage1 from Tol10; the set of failing rows does: NoStage1 also fails D1.inflation-refused and D1.victim-funds-intact (Tol10 keeps them green) and keeps D1.boundary-stage2-refused green (Tol10 and NoGuard fail it). The second (`t <= credit - qa * 10000`) is isolated by D1.boundary-stage2-refused: at a price of 1.1 atoms per share and a credit of 2008 atoms only the second require refuses, and mutant Bt13NoStage2, which removes it, lands that deposit (it fails exactly that row). The exact refusal condition is `(credit * ss mod sv) * 10000 > credit * ss` (`mint_guard_residue`). A deposit with `credit * ss >= 10000 * sv`, that is a credit of at least 10000 times the share price `sv / ss`, always passes, because `credit * ss mod sv < sv`; below that the outcome depends on the remainder, and in the f9 rows about half of the deposits below 10000 times the price land (a deposit of a few shares' value lands with a loss under one atom). Liveness: a Core DepositBuffer donation, from anyone, the creator included, can raise the share price (not when the junior takes all of it, for example with no real staker, or at `claim == sv` with `seniorGainBps` 0) (who keeps a donation: it is shared over ALL InsuranceModule pool shares, `liveNav` = receipt shares * buffer / pool shares, so the pool's own 1000 dead shares and any direct InsuranceModule depositors keep their part for good; only the tranche's part is split by `gainSplitU`, `seniorGainBps` to the senior shares and the rest to the junior (the creator), and the senior part goes pro rata over the dead shares AND the real senior shares. Example: `seniorGainBps` 2000, the tranche holds 50% of the pool, one real senior share: of a donation D, about 0.5 D goes to the other pool shares, about 0.4 D to the junior, about 0.1 D to the dead shares (the creator recovers that at FINAL once no real staker is left) and almost nothing to the one real share. So the donation is a real cost, not only locked capital: a donor who holds no pool or tranche position loses all of it, to the other pool shares (the IM dead shares and direct InsuranceModule depositors, for good), the junior, the dead shares (the creator at FINAL) and the real senior shares; for the creator it is the part that goes to other pool shares and to real stakers, plus locked capital for the dead-share part. The more real senior shares and the higher `seniorGainBps`, the less stays on the dead shares), and then small deposits can be refused until the price falls; on a quote mint with few decimals, 10000 atoms can be a large amount of tokens (at 0 decimals, 10000 whole tokens at a price of 1), so such a tranche can refuse most small deposits. A refusal moves no value, and a refused depositor loses nothing but the transaction fee. A re-seed is not guarded: the ledger is re-seeded at price 1 (`credit - 1000` shares for `credit`), a donation cannot change that price, and the loss is the fixed 1000 atoms of Dead shares below. What the guard does not cover: the IM-leg rounding of X11 (up to one InsuranceModule share's value, give or take one atom of the `liveNav` floor; the credit never exceeds the amount), a deposit made just before a known donation or gain, which takes its pro rata part of it as any holder does, a loss that Core has charged to nobody yet and that is spread over the senior shares (Deposit pricing above), and what the senior value does after the deposit. Who receives the residue: the up to 1 bp of the credit (plus one atom) that a landed deposit does not get back stays in the senior value, which all senior shares after the deposit share pro rata: the new shares get back the fraction `m / (ss + m)` of it and the rest goes to the holders before the deposit (the dead shares and the earlier stakers). A creator who holds most of the senior shares therefore collects most of that residue, and can collect it on purpose by raising the share price with a donation and then having deposits land; that stays within the 1 bp + 1 atom bound per deposit, and the donation itself is a cost (Liveness above). The 1000 dead shares bound the first-deposit inflation only; later deposits are covered by this guard. The staker path of the client sets `minShares` from a live quote (default slippage 0.5%, overridable), prints the share price and the minted value, and sends `minShares` 0 only when the caller passes it: a quote that mints no shares (price guard, 0 shares, wiped-out, below the dead shares) or that the cushion refuses (`junior-cushion`, 1069, r16c) makes `stakerDeposit` throw, and so does a quote against an open senior deficit, which has no price, unless the caller passes `minShares`. The quote does not model the program's u64 overflow refusals: the share count of `mulDiv64 credit ss sv` when it does not fit in u64, and `checkedAdd64` of the senior shares and value. Such a deposit is refused on chain and moves no value. The quote computes the share count exactly, so for such books it can show a share count above 2^64 - 1 and still build the deposit when its `minShares` fits in u64 (it then fails on chain); an amount or a `minShares` above 2^64 - 1 makes the builder throw (a RangeError from the u64 encoding) (r16c, council r15 NOTE 6). Rows: btranche-findings9 D1.*; mutants: the guard removed, a 10 bp tolerance, a zero tolerance, the second require removed and the first require removed (e2e/check-bt-mutants-r13.py; all five are killed on their named rows, e2e/out/btranche-r16b-mutants-summary.txt).
  Who bears a burn: an issuer move or burn out of the dex vault (X4) does not change `Market.buffer`, so no ledger charge follows. Core's WithdrawBuffer checks only `amount <= buffer` and pays from the vault the whole dex shares, so the shortfall lands on whoever withdraws last from that vault (traders, direct InsuranceModule depositors, stakers or the creator), in the order of the withdrawals.
  Re-seed: `ss <= 1000 && sv == 0`, the senior value is 0 and no real staker holds shares (at most the 1000 dead shares exist): the first deposit, or a deposit after the last real staker of a wiped-out class has left. The order of the deposit rules in `handleDepositSenior` (BufferTranche.lean): `wipedOut` 1075 when `sv == 0` and it is not a re-seed, `deficitOpen` 1081 when `ss > 1000` and `claim > sv`, `belowMin` 1074, `priceGuard` 1090, `minSharesNotMet` 1079, then on every branch, a re-seed included, the cushion `requireRatio` (`ratioBreached` 1069: refused when the senior value after the deposit exceeds `floor(jkeep * 10000 / juniorMinBps)`, `jkeep` the junior that stays after an announced release; `juniorMinBps >= 1000` at InitTranche), then `juniorBelowMin` 1085 and the live-release check.
  Re-opening (r16c, council r15 Risk): `lossSplitU` takes a loss from the junior first, so a loss that reaches the senior value leaves `jv == 0`, and after it `sv` equals the tranche's live NAV. While `claim > sv` (and `ss > 1000`) a deposit is refused 1081. A later gain to the buffer (a Core gain or a Core DepositBuffer donation, from a third party or the creator) restores the senior deficit first (`gainSplitU` with `hs` true) and the junior deficit (`jclaim - jv`) after it; a JuniorDeposit from the creator also raises `jv`. The 1081 refusal tests the recorded fields at each deposit, so it also ends without a gain when an exit brings `claim` to `sv` or when no real staker is left. With `sv` at `claim` a deposit is still refused 1069 until the junior that stays covers `juniorMinBps` of `sv + credit`. On chain: btranche-findings3 rows r16r.* (1081, then 1069 with `sv == claim` and `jv` below the cushion, then the deposit lands; the client quote names the same refusal at each step). Client mirror: rows u26 and u27 of e2e/btranche-client-unit.ts (the quote models the cushion, refusal `junior-cushion`).
  Wiped class (`sv == 0`, `ss > 1000`): a deposit is refused 1075. `sv` is 0 after a loss that leaves the tranche's InsuranceModule receipt with a live value of 0 (`liveNav = floor(receipt shares * buffer / pool shares)`); that value is 0 while `receipt shares * buffer < pool shares`: for an empty buffer, for a buffer of 1 atom (the pool's shares include IM's 1000 dead shares, so they exceed the receipt's), and for a larger buffer when the receipt is a small part of the pool (no direct depositor, receipt of 1000 shares: the live value is 0 at a buffer of 1 atom and 1 at a buffer of 2; receipt of 1 share: 0 up to a buffer of 1000; row u34). Only a buffer of 0 is the empty buffer: when a charge empties the buffer of an ACTIVE market, Core sets it to WINDDOWN (`Kernels.lean:809-812` at d8dee78), which is final (WINDDOWN only moves to RESOLVED), and the InsuranceModule refuses deposits on a market that is not ACTIVE (`InsuranceModule.lean:546`, `PErr.invalidStatus` 101), before the tranche's own rules run. A donation to the wound-down market (Core DepositBuffer takes WINDDOWN) gives the senior value back in part but deposits stay refused. On chain: btranche-findings3 rows r16w.* (the wipe empties the buffer, status WINDDOWN, deposits refused 101, also after a donation). The 1075 refusal itself needs a deposit that reaches the tranche's rules, so an ACTIVE market where the tranche's NAV is 0 with a nonzero buffer (a buffer of 1 atom, or a larger one when the receipt is a small part of the pool; a charge that leaves a nonzero buffer does not by itself wind the market down). On chain, the 1075 refusal itself is row btranche-findings11 Y4.wiped-out (books the test wrote: senior shares 2000, sv 0); a real wipe of an ACTIVE market with a nonzero buffer is covered by the client mirror (u26), not by an on-chain row.
  Last exit: when the last real staker exits, only the 1000 dead shares are left (`ss == 1000`). If `sv == 0` the next deposit is a re-seed (the cushion still applies, so with `jv == 0` it is refused 1069 until the junior is refilled); if `sv > 0` it is not a re-seed: a recorded `claim` above `sv` is set to `sv` and the deposit is priced at `sv / 1000` per share with the 1 bp guard (row u27). On chain: btranche-findings13 W10.dead-share-deficit and W10.newcomer-after-deficit-exits (`sv > 0`, real path) and W7.reseed-dead-shares-at-0 (`sv == 0`, patched books). A staker whose payout is at least 1 atom and below one InsuranceModule share's value is refused (X1, 1077), so a dust holder can keep the class from reaching the last exit while the share price stays above that payout. A refusal moves no value.
  Dead shares: the depositor of a re-seed receives `credit - 1000` shares: 1000 atoms stay on the 1000 dead shares. While a real staker holds shares the dead shares take part in senior gains like any shares; a gain that lands while only the dead shares exist goes to the junior (`settle` with `hs` false); and their value goes to the creator at FINAL once no real staker is left (the decimals of the quote mint are not restricted, so 1000 atoms can be a large amount of tokens).
  Gains: stakers get `seniorGainBps / 10000` of a gain after the deficits are restored (no floor at InitTranche, so it can be 0 and the rest of every such gain goes to the creator).
  Where this is pointed to from: BufferTranche.lean header and the CompleteExit docstring, client/btranche.ts (`completeExit` docstring and
  the staker text in `trancheDisclosure`), the requirement R4 in section 3, e2e/out/btranche-fix10-CLAIMS.tsv.
<!-- canon:end EXIT-LIVENESS -->
<!-- canon:begin EXIT-TESTED -->
**Exit refusals that a test drives (table; `ci/btranche_claims.py` checks every row: the code is defined in BufferTranche.lean, the function exists, the test row is in the file with its `ok` line, and every refusal code that limit 7 of docs/btranche-known-limits.md names is a row here).** Each row ran on the head ELF 5c8374a4: the e2e stdout files print it (`btranche = ... 5c8374a4`, line 16) and sit next to their `.result` files with the full hash; the harness file runs against the buffer_tranche ELF pinned in tools/scenario-harness/certified.tsv (5c8374a4), in CI on every push, and its run log in the review pack prints the hash. The items of the list above that have no row here (X2, X3, X4, X6, X7, X8, X9, X11) are code reads and disclosures, not tested refusals: the refusal moves no value only where X1, X5, X10 and X12 say so.

| Item | Condition | Code | Function | Test row | File |
|---|---|---|---|---|---|
| X1 | the smaller exit amount is at least 1 atom and worth less than one IM pool share | dustExit 1077 | exitIm | Y4.dust-exit | e2e/out/btranche-r16g-runs/head-f11-f11.stdout |
| X5 | the ticket has not matured | timerActive 1071 | requireTicketLive | X4.complete-before-delay | e2e/out/btranche-r16g-runs/d25-main.stdout |
| X5 | the ticket is held past unlock + exitWindow | ticketExpired 1080 | requireTicketLive | X4.held-ticket-expired | e2e/out/btranche-r16g-runs/d25-main.stdout |
| X5 | the ticket is above the receipt's shares | insufficient 1076 | handleCompleteExit | Y3.complete-over-shares | e2e/out/btranche-r16g-runs/head-f11-f11.stdout |
| X5 | the ticket is above the senior shares | birthMismatch 1078 | handleCompleteExit | Y3.complete-over-ss | e2e/out/btranche-r16g-runs/head-f11-f11.stdout |
| X10 | a settle gain would wrap the claim | arithmeticOverflow | applySettle | Y4.settle-wrap | e2e/out/btranche-r16g-runs/head-f11-f11.stdout |
| X12 | the pinned receipt belongs to another program | badImReceipt 1064 | liveNav | addon_392_buffertranche_sync_foreign_owned_funded_receipt | tools/scenario-harness/tests/addon_392_buffertranche_sync_imrec.rs |
| X12 | the pinned receipt names another pool | pinMismatch 1061 | liveNav | addon_392_buffertranche_sync_other_pool_receipt | tools/scenario-harness/tests/addon_392_buffertranche_sync_imrec.rs |
| X12 | the pinned receipt is IM-owned but its owner is not the tranche PDA | pinMismatch 1061 | liveNav | addon_392_buffertranche_sync_creator_owned_genuine_receipt | tools/scenario-harness/tests/addon_392_buffertranche_sync_imrec.rs |
<!-- canon:end EXIT-TESTED -->
- Cost: a market launched with a non-canonical buffer bump can never get a tranche (our SDK always derives the canonical bump).

### 8.2 Other r6 findings
- r6 #2: every BufferTranche mutant is rebuilt from the synced head and the ELFs are kept with their sha256 (lane evidence/bt-mutants).
  r13 (council r7 note 3): the rebuild compare names the companions commit it built and shows that the mutant sources (Launcher.lean,
  BufferTranche.lean, the make-variants scripts) are byte-identical between that commit and the synced head
  (e2e/out/launcher-r13-mutant-rebuild-compare.txt).
  The two v6r7 mutants are retired: their site (InitTranche's own markLiveU) was replaced by verifiedNow in r8 (Bt8NoVerifiedNow, Bt9VnNoLive).
- r6 #3: ci/check-btranche-elf.sh requires every suite GREEN in each committed summary (seven at r6; eight since v7: main, f3-f9).
- r6 #4-#6: unchanged (exit-window band, wording, upstream note), not in this patch's scope.

### 8.3 Carried items, stated exactly (r13; not fixed, none is a fund path)
- R6-4 (liveness): `exitWindow` may be as small as 1 (InitTranche: `1 <= window <= exitDelay / 4`, `checkInitParams`), so a
  matured ticket is completable for a 2-slot band. A miss does not lose the shares: the staker requests again and waits a full
  `exitDelay` again. The notice timing (JuniorNotice: 2*exitDelay + 2*exitWindow) does not cover a re-request after a miss.
- R6-3 / R5-5e (CI scope): ci/check-btranche-elf.sh requires all 8 suites (main, f3-f9) with "N ok / 0 failed" lines naming the pinned
  ELF in the committed summaries listed in ci/btranche-evidence.txt. CI does not run any BufferTranche e2e itself; those runs are
  builder runs plus the council's own repro. Which commit each suite ran at, each test file's sha256, the helper btranche-world.ts sha256
  and last-change commit, and the client/btranche.ts sha256 are printed in the summary files themselves (their `#` header line); this
  document does not copy them.
- R5-5d (proof bound): `gainSplitU_refines` (`BufferTrancheRefine.lean`) assumes `claim + v < 2^64` and `jclaim + v < 2^64`; the runtime
  accepts any gain whose restore targets do not wrap (`claim' >= claim && jclaim' >= jclaim`, `gainSplitU` guard). So the theorem
  does not cover gains in that gap. Council r7 Risk kernel-checked that the runtime guard is exactly "no wrap" for one u64 add
  (`add_ge_no_wrap`, seat evidence risk-x.lean); the refinement is not restated with it.
- R5-5c (wording): the staker-residual text says the residual is "inherited from Toly's IM delayed exits" (the BufferTranche.lean header,
  `trancheDisclosure`); unchanged.
- Guards not shown load-bearing (council r8 note 4; stated, no new row or mutant in fix9):
  - InitTranche's pool-field checks (`handleInit`, the pool-field checks) have no isolating row or mutant. By code read they are implied by
    requireCanonicalBufPool, IM InitPool, Activate and verifiedNow's instance binding, and no row that isolates them was found (ASSUMED, not shown).
  - The requireNonDup mutants are still refused on their rows, with another code (council r8 evidence/mutant-kills.log:15-18):
    Bt10NoNdF0 on BT10c (302), Bt10NoNdF1 on BT10/BT10d (302 / 109), Bt10NoNdOc on BT10/BT10b (109 / 913), and Bt10NoNdLcfg on BT10a
    with an unparsed "Simulation failed" (no code). So these four checks are defence in depth: removing one does not let InitTranche
    land on those rows. (Bt9F1NoCursor is not a requireNonDup mutant; it dies on BT7, a want-LANDED row, and on BT10/BT10d.)
- Carried suites (council r8 note 5): none since fix9. In fix10 the client and the test comments changed, so the client unit test and all 7
  suites were rerun fresh x2 on ELF 741c7310. The commits they ran at, the shas and the helper's last-change commit: see the summaries
  named in ci/btranche-evidence.txt (the `#` line).

### 8.4 v7 (council lean-buffertranche-r12: FAIL 6.4, one veto A5; lane beta/bt-text r13)
- A5 (fund path, pre-existing code): a Core DepositBuffer donation raised the senior value per share, so a later deposit minted too few shares. v7 refuses such a deposit (`priceGuard` 1090, `requirePriceGuard`, decision PROD-028); the rule, its limits and the rows are item D1 of the STAKER-RISK block in section 8.1. The cfg version byte is 7. The program does not read it (`checkCfg` checks owner, size and magic) and applies the guard to every cfg it runs on; `verifyTranche` refuses another version, so the client's staker path runs only on a cfg written by a v7 program. A program upgrade can replace the ELF under any cfg (X9), and the version byte cannot show that. The client sets `minShares` from a live quote and prints the share price (`stakerDeposit`, `mintQuote`).
- Code change: `requirePriceGuard` and one call in `handleDepositSenior` (not on the re-seed path), the error code, the version byte. Nothing else in the ELF changed; the proofs of section 9 are unchanged and the new theorems are `mint_guard_split_iff`, `mint_guard_loss_bound`, `mint_guard_value_loss`.
- r12 #2 (prose lock): the lexer of ci/btranche_claims.py now nests template literals and joins backslash-continued literals; the attacker probes T1 and T2 are negative tests. `regen` no longer gives a changed line a neighbour's class.
- r13 pre-review v7 MED-1 (the third lexer bypass, a regex literal such as `[/'/]` hid the next string): the lexer now keeps the previous token and reads a `/` as a regex start unless that token ends an operand, regex literals are lock items (kind rx), and `check` compares every string, template, regex and comment line with the real TypeScript scanner (ci/btranche_tsscan.mjs, `typescript` 5.9.3 pinned in package.json and package-lock.json, installed by `npm ci` in the lint job); any difference fails. Negative tests: ci/test-btranche-claims.py (regex after `[`, `return`, `;`, `{`, `}`, `=>`, `else`, at a line start; a lexer put back to the r13 rule; no typescript installed).
- r13 pre-review v7 LOW-1..4, MED-2: `stakerDeposit` throws against an open deficit unless the caller passes `minShares` (unit row u22), the 10000-times sentence is the exact condition (u23), the version-byte texts say the program does not read it (u21), guard liveness is disclosed (D1), and the 64-bit guard is TESTED, not PROVEN (D1, `requirePriceGuard` docstring).
- r12 #3: the client unit test (e2e/btranche-client-unit.ts) runs in CI on every PR (ci/check-btranche-client-unit.sh, workflow job btranche-client-unit), so u13 and u15 check that the REQUIRED disclosures are shown, and the right way round.
- r15 (council r13 MED-1, LOW-2): the prose lock reads source, not output, so a REQUIRED disclosure could be dropped, or an unregistered headline pushed, by code that has no letter-bearing literal (String.fromCharCode). e2e/btranche-render-unit.ts (also run by ci/check-btranche-client-unit.sh) runs the client's text-building exports over 16 disclosure scenarios, 8 `mintLines` cases and the thrown texts of `stakerDeposit`, and asserts, for those scenarios' inputs only, that every client entry of ci/btranche-required.txt is shown where it must be and that every rendered line is a registered literal filled with values. The r13 attacker repro P1 and three variants are applied to a temp copy of the client in the same script and must fail it. Nine entries of the list are text of this record and are reached from no client function (section 8.1 STAKER-RISK, D1, X8, X10, X11 and the no-real-staker sequence); rule 5 of the lock checks them here.
- r16 (lane addon-buffertranche-pass, pre-review of 6d01bec8 F1-F12, council r13 #5 and its stated limit): (1) the r13 MED-1 class came back gated on an input the
  r15 scenarios never used: four one-line client edits with no new literal (P2: the Direct InsuranceModule line dropped and the r11 headline pushed on slots above
  10^8; P3: the allowFreeze line dropped when the gate is OPEN; P5 / P6: the staker path sends minShares / minJunior 0 on slots above 10^8) passed the lock and
  the client-unit script at 6d01bec8 (e2e/out/btranche-r16-probes-on-6d01bec8.txt). Now the prose lock has CODE rows (every top-level statement of the client,
  its token sha256), so each probe is refused by the lock (ci/test-btranche-claims.py); and the render test runs every scenario over a grid (gate flat / open
  / final, slot + 0 / 380000000 / 2^62, direct IM shares 0 / 7 / 10^12, seniorGainBps 0 / 8000 / 10000, senior shares as given / 1000 / 1001: 3888
  scenarios) and its row r7 compares the staker path's minShares and minJunior words with an independent model, so each probe also fails the render test
  (ci/check-btranche-client-unit.sh). Inputs outside the grid remain unchecked by the render test. (2) The raw `depositSenior` throws without `minShares`
  (row u25; RED on the 6d01bec8 client). (3) Mutant Bt13NoStage1 removes the first require of `requirePriceGuard` alone (D1). (4) Text: "re-seed" defined
  (D1, Re-seed) and used for "the first after a wipe-out"; the client deposit rule names the re-seed and who receives the residue; the D1 donation
  sentence; layout sizes 480 B / 104 B; the Core pin note; the refinement theorem's premises.
- r16c (council lean-buffertranche-r15 FAIL 7.2 on LOW claim precision only; orchestrator PROC-049): (1) the re-opening text left out the cushion: after a
  loss beyond the junior `jv` is 0, so with `sv` back at `claim` a deposit is still refused 1069 until the junior is restored or refilled; and a wiped class
  normally sits on a wound-down market where the InsuranceModule refuses deposits. Re-seed / Re-opening / Wiped class / Last exit above; the client quote
  now models the cushion (`junior-cushion`); rows u26, u27 (client), r7 branch "cushion" (render), r16r.* and r16w.* (on chain, btranche-findings3).
  (2) The CODE rows hash each token with the line breaks before it, so a line break that changes automatic semicolon insertion changes the row
  (ci/test-btranche-claims.py has the council's `return` / `out;` edit; the 778-row lock at c14bfcd5 passed it, exit 0). What the code rows are: a change
  detector over parser tokens and line breaks for client/btranche.ts; a regenerated lock passes any code. (3) ci/check-btranche-evidence.sh: one line per
  suite of a fixed table (label, test file, run `<prefix>-<suite>`), each raw `.result` exactly one line with exit 0, the summary, the test file and client
  sha256, the ELF sha256 and no failed row, the stdout with that summary line and no FAIL row, and the client-unit counts from a raw log of the current client.
  It is a consistency check of builder-written files, not an attestation. ci/test-btranche-evidence.py refuses 25 broken copies, the council's r15
  attacks among them.
- r16b (council lean-buffertranche-r14 PASS WITH NOTES 8.0, findings 1-5, notes 6-8): the re-seed paragraph said deposits stay refused until the last
  zero-value staker exits; a later gain that restores the senior deficit re-opens them (Re-seed, row u26). The residue sentence counts the depositor's own
  pro-rata part. ci/check-btranche-elf.sh binds every summary line to the FULL sha256 of the ELF, the client and each test file, and each suite line to its
  raw `.result` file (exit 0, the same count, the full ELF sha); ci/test-btranche-evidence.py checks that it refuses 16-hex prefixes, a changed count, a
  missing raw result or one that failed or names another ELF, and the r16 summary. Row r7 also covers the re-seed, wiped-out, deficit (and forgiven deficit) branches.
  Scope of the code rows, stated: they cover client/btranche.ts only. The staker path also runs `marketIdentity` / `parseMarketRecord` of client/launcher.ts
  (verifyTranche's market-identity problems; covered by the Launcher add-on's own checks: launcher claims, single-source and client mutants, not by this
  lock) and four decoders of the local percolator-cli checkout (parseInsPool, parseModuleInsReceipt, deriveInsPool, parseMarket), which are outside
  this repo: CI stubs them for the offline tests and the e2e runs use the real ones.
- r15 (old checkers, from the council r13 record, e2e/out/btranche-r15-old-checker-matrix.txt): the 888b40be checker refuses the r12 probes T1, T1b, T2 and T2b; the 4136cfa5 checker lets T1, T2 and T2b through (T1b is refused); the nine regex positions of r13 pass the 888b40be checker. All 13 are refused from 23d59ea3 on.
- r12 #4 and #5: the dead-share and uncharged-loss sentences of the client and of this record say what the code does (dead shares take part in senior gains only while a real staker holds shares; the junior covers an uncharged loss first); the STAKER-RISK list gained X10 (settle wrap) and X11 (payout rounding) and the deposit item D1; "anti-inflation" is gone from BufferTranche.lean.
- Not guarded: the IM-leg rounding of a deposit (X11 says how large it can be).

## 9. Prose lock and claims table (checked by ci/check-btranche-claims.sh)

PROSE LOCK (r12, after council lean-buffertranche-r11). Every comment and docstring line of Companions/BufferTranche.lean, BufferTrancheVerify.lean
and BufferTrancheRefine.lean, every comment line of client/btranche.ts and every string literal of it that contains a letter is a row of
ci/btranche-prose.tsv (file, kind, class, exact text). A line that is not registered, was edited, or whose row is stale fails; there is no
exemption (no canonical block, no fence, no theorem docstring). Classes: PLAIN (describes code or layout; may not carry a claim), POINTER (points
at section 7.1 JUNIOR-RELEASE or section 8.1 EXIT-LIVENESS / STAKER-RISK), CL-id (a claim line backed by a row of the table below). A theorem
docstring is exactly "`NAME`: the statement is the signature below." so no premise can be dropped by a paraphrase. A sentence about exit, withdraw,
payout, release, freeze or loss that carries an absolute or quantifier (TOPIC and ABSOLUTE in ci/btranche_claims.py) needs a CL id; a sentence that
promises protection ("takes every loss first", "no staker loses") carries a pointer to section 8.1 or a CL id. The client's staker disclosures are
REQUIRED substrings (ci/btranche-required.txt): deleting one fails. The check does not judge meaning: whether a registered line is true is review's
job. This design record is not locked (it is the canonical spec); the check requires the table below, the three canonical blocks and each of X1-X11
and D1 of section 8.1 to exist exactly once.

The table: a CL row names a theorem of Companions/BufferTranche*.lean or a named row of a committed test file. For a theorem the table quotes its
signature (binders and conclusion, comments stripped, whitespace collapsed) and the check compares it with the source; for a test row it quotes the
assertion text and the check finds it in the file. A claim with no theorem or row is deleted or narrowed to what the canonical blocks state; it
is not given an id. Line cites into BufferTranche*.lean and client/btranche.ts are refused (name the function or theorem). A new id needs a reviewer.

<!-- claims:begin -->
| id | target | statement (exact, compared with the source by ci/btranche_claims.py) | what it backs |
|---|---|---|---|
| CL-conserves | theorem `settle_conserves` | `(hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000) : (settle hs g L V).sv + (settle hs g L V).jv = V` | one settle: the two classes add up to the live NAV V (Nat model; the ops that settle are listed in the BufferTranche.lean header) |
| CL-junior-first | theorem `settle_junior_first` | `(hs : Bool) (g : Nat) (L : Led) (V : Nat) (hlt : (settle hs g L V).sv < L.sv) : (settle hs g L V).jv = 0` | one settle: if the senior value after it is below the senior value before it, the junior value after it is 0. This is Core's accounting of a loss Core charged to the buffer, in the ledger; it says nothing about issuer move/burn or freezes (section 8.1) |
| CL-ticket-window | theorem `ticket_no_standing_option` | `(r D W s : Nat) (h : ticketLive (r + D) W s) : r + D ≤ s ∧ s - r ≤ D + W` | Nat model: a live ticket requested at slot r is completed at a slot s with r + D <= s <= r + D + W |
| CL-exit-capped | theorem `senior_exit_capped` | `(x SS sv claim cap : Nat) (hx : x ≤ SS) (hSS : 0 < SS) : (seniorExit x SS sv claim cap).1 ≤ cap ∧ (seniorExit x SS sv claim cap).1 ≤ seniorRedeem x SS sv ∧ (seniorExit x SS sv claim cap).1 + (seniorExit x SS sv claim cap).2.1 = sv ∧ (seniorExit x SS sv claim cap).2.1 ≤ (seniorExit x SS sv claim cap).2.2` | Nat model: a staker exit pays at most the cap (the claim share at request, `x*claim/ss`) and at most the live share; the books keep sv' <= claim' |
| CL-claim-cap | theorem `claim_cap_keeps_restoration` | `(x SS sv claim : Nat) (h : sv ≤ claim) : seniorRedeem x SS sv ≤ claimCap x SS claim ∧ (sv = claim → claimCap x SS claim = seniorRedeem x SS sv)` | Nat model: the claim cap leaves the restoration of a loss the leaver's shares carried to the leaver (premise sv <= claim) |
| CL-within-junior | theorem `exit_before_charge_within_junior` | `(hs : Bool) (g : Nat) (L : Led) (c out : Nat) (hc : c ≤ L.jv) (_hout : out ≤ L.sv) : (settle hs g L (L.sv + L.jv - c)).sv = L.sv ∧ (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - c)).sv = (settle hs g L (L.sv + L.jv - c)).sv - out ∧ (settle hs g ⟨L.sv - out, L.claim, L.jv, L.jclaim⟩ (L.sv - out + L.jv - c)).jv = (settle hs g L (L.sv + L.jv - c)).jv` | Nat settle model: for a charge c <= jv, an earlier exit leaves the stayers' value per the no-exit run, minus the exit |
| CL-exit-bound | theorem `exit_before_charge_bound` | `(hs : Bool) (g : Nat) (L : Led) (c x SS : Nat) (hSS : 0 < SS) (hx : x ≤ SS) (hj : L.jv < c) (hc : c ≤ L.sv + L.jv) : (settle hs g L (L.sv + L.jv - c)).sv = L.sv - (c - L.jv) ∧ (settle hs g ⟨L.sv - x * L.sv / SS, L.claim, L.jv, L.jclaim⟩ (L.sv - x * L.sv / SS + L.jv - c)).sv = L.sv - x * L.sv / SS - (c - L.jv) ∧ x * (L.sv - (c - L.jv)) / SS ≤ x * L.sv / SS ∧ x * L.sv / SS - x * (L.sv - (c - L.jv)) / SS ≤ x * (c - L.jv) / SS + 1` | Nat settle model: for a charge c above jv, the leaver escapes at most x * (c - jv) / SS + 1 of the excess |
| CL-foreign | theorem `foreign_stakers_never_hurt` | `(t n f B Bf c : Nat) (hn : 0 < n) (hp : Bf * n = f * B) (hc : c ≤ B) : t * (B - c) / n ≤ t * (B + Bf - c) / (n + f)` | Nat model: while foreign stakers stay (priced at the same per-share value, Bf * n = f * B, c <= B), the tranche's payout after a charge c is at least its payout in a tranche-only pool. That they can leave first and raise the tranche's share of a charge is IM's instant exit (code read), not this theorem |
| CL-open | theorem `gate_open_iff` | `(st : UInt8) (oiL oiS rbL rbS act : UInt64) : gateCode true st oiL oiS rbL rbS act = GATE_OPEN ↔ st ≠ STATUS_RESOLVED ∧ ¬(oiL = 0 ∧ oiS = 0 ∧ rbL = 0 ∧ rbS = 0 ∧ act = 0)` | gateCode answers OPEN on a live market exactly when the market is not RESOLVED and some open-position counter is non-zero |
| CL-minjunior | theorem `deposit_min_junior_mandatory` | `: ∀ (input : Ptr) (s t : SvmState), handleDepositSenior input s = .ok () t → ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ 25 ≤ r.2.2.1.len` | a successful DepositSenior read at least 25 bytes of instruction data (the minJunior word is present; that it is compared to juniorKept is the handler code, row f5 r5-3) |
| CL-gate | theorem `gate_nonzero_no_open_position` | `(live : Bool) (st : UInt8) (oiL oiS rbL rbS act : UInt64) (h : gateCode live st oiL oiS rbL rbS act ≠ GATE_OPEN) : live = false ∨ st = STATUS_RESOLVED ∨ (oiL = 0 ∧ oiS = 0 ∧ rbL = 0 ∧ rbS = 0 ∧ act = 0)` | gateCode not OPEN means: not live, or RESOLVED, or all five counters are 0. A classification of the reads; that Core then cannot charge the buffer is Core's code (code read), not this theorem |
| CL-locked | theorem `junior_withdraw_gated` | `: ∀ (input : Ptr) (s t : SvmState), handleJuniorWithdraw input s = .ok () t → ∃ r : UInt64 × AccountView × LeanSVM.ByteSlice × Ptr, parseIxOnly input s = .ok r s ∧ ∃ owner destTok staging tranchePda imRec pool dex mkt : AccountView, AccountView.nextCursor r.2.1 s = .ok owner s ∧ AccountView.nextCursor owner s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok staging s ∧ AccountView.nextCursor staging s = .ok tranchePda s ∧ AccountView.nextCursor tranchePda s = .ok imRec s ∧ AccountView.nextCursor imRec s = .ok pool s ∧ AccountView.nextCursor pool s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧ checkCfg r.2.1 r.2.2.2 s = .ok () s ∧ readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.pool) ∧ readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr r.2.1 + CfgOff.mkt) ∧ (NoChargePossible s pool mkt ∨ NoRealStaker s r.2.1)` | a successful JuniorWithdraw ran with a gate answer that is not OPEN-with-charge-possible (NoChargePossible) or with no real staker (NoRealStaker). It does not prove what Core does, and with no real staker the gate OPEN does not block (design section 3 (a), Soundness) |
| CL-notice-use | theorem `notice_use_bounded` | `(r D W s : Nat) (h : noticeUsable (noticeUnlock r D W) D W s) : r + 2 * D + 2 * W ≤ s ∧ s ≤ r + 3 * D + 3 * W` | Nat model: a notice posted at r is usable only at slots s with r + 2D + 2W <= s <= r + 3D + 3W |
| CL-u5 | row `e2e/btranche-client-unit.ts` `u5.no-notice-terms` | q.disclosure.some((l) => l.includes(`from ${2n * D + 2n * W} slots after the notice`) && l.includes(`any of the ${D + W} slots after it`)) | with no notice, the client text states the reaction window and the use window with the live numbers (offline unit row, run in CI by the btranche-client-unit job) |
| CL-price-guard | theorem `mint_guard_value_loss` | `(credit SS sv : Nat) (hSS : 0 < SS) (h : mintGuardOk credit SS sv (seniorMint SS sv credit)) : credit ≤ seniorRedeem (seniorMint SS sv credit) SS sv + (credit + 9999) / 10000` | Nat model: a deposit that passes the v7 guard mints shares whose value (rounded down) is at most (credit + 9999) / 10000 below the credit, so the rounding loss is at most 1 bp of the credit plus the one atom of the rounding down; the program refuses the others (1090) |
<!-- claims:end -->
