# ROOTCAUSE lean-risk-v8e (O-LEAN-MIGRATE), 16 Dec 2026 (STOP RULE: 2nd PROP veto, r11 + r12)

Input: council lean-risk-r12 (lite) on percolator-lean#3 1e24299e: FAIL 6.0, veto PROP upheld as a text defect
(~/audit2/council/lean-risk-r12/RESULT.md; verdict ~/percolator-ops/ledger/council/2026-12-16-lean-risk-r12/verdict.md).

## What failed, twice
- r11: the text bounded a one-sided net move; `window_path` needs K in a two-sided band (`hb`). Fixed in v8d by restating `hb`.
- r12: the text restated `hb` + `hp` and called the other five hypotheses "assumed of the runtime". One of them, `hfees`
  (`feesPrev + mReqN q p1 fee ≤ mReqN w (pSigN p0 σ) fee`, CapitalV8.lean:525), is false on a reachable path that satisfies
  every condition the text states:
  - earlier holders hand off into the LP at a mark ABOVE p0 + 20%, while funding paid by longs keeps K inside the band;
  - Core charges each hand-off fee at the current mark from LP capital (Kernels K:1102-1108), and a covered hand-off runs no
    lock check (RC.lean:1747/:1760);
  - so the fees paid since the lock exceed the lock's single fee term at p0 + 20% (by 20 USDC per 1000 units at +40%);
  - K returns to the top edge, and the last holder's close at mark +19.7..20% is refused 107.
  Pure-Lean on the RC/Core runtime functions (seats/risk-evidence/risk-r12-hfees.out: 1-unit holder short 40.0 USDC vs her own
  IM 6.0). Refusal only: nothing is lost or locked.
- Separately, `hfees` can fail by rounding INSIDE the stated band: Core rounds each hand-off fee up twice (`cdivN_add_ge`). v8d
  wrote "≤ 2 atoms per hand-off" as if that were a bound on the damage; nothing proves that two atoms per hand-off never cause
  a refusal, and nothing proves the lock has that slack.

Root cause (one sentence): each round restated SOME of `window_path`'s hypotheses in plain words and labelled the rest
"assumed", but a promise is only as narrow as ALL its hypotheses, so any restatement that drops one is wider than the theorem.
The pattern repeats because the runtime hypotheses (`hUa`, `hDa`, `hbook`, `hfees`, `hpost`, no ADL) are not facts the RC
checks; they are facts about the path, and they have no short plain-language equivalent.

## Core-alone baseline
Same scenario (HF1: K at the band bottom, the mark at +40%, others hand off, K back to +20%, the mark at +19.7..20%), with no RC:
- Core gives a holder on a live, fresh-oracle ACTIVE market no exit without a counterparty. A close is a trade, and the other
  side must sign and post its own margin (P2P). There is no pool obligation, so there is no "close with no deposit from anyone".
- Core proves a stale-oracle exit: `can_always_exit_stale_market_bounded` (Percolator/Verify/Liveness.lean:5804), built from
  `op14_startWindDown_succeeds` (:2620) and `op13_clearDeadLeg_winddown_succeeds` (:5232). StartWindDown and ClearDeadLeg are
  permissionless and need no capital.
- Core dust legs: ClearDeadLeg of one's own leg, permissionless (F1).
- So in HF1 Core alone promises alice exactly: P2P with any willing counterparty, or wind-down once the oracle is stale. Under the
  RC she has all of that, plus a 107-refused hand-off attempt that costs her nothing. The RC refusal is the Core baseline, never
  below it. The RC promise is strictly additive.

## Can any design work?
Question: can ANY plain-language window promise equal `window_path` without restating its hypotheses?

No, not on ELF 9caf1d01:
- `hfees` depends on the marks and sizes of OTHER holders' hand-offs since the lock, and on per-hand-off rounding. A user cannot
  observe it, and no short phrase implies it.
- The tightest plain wording would add "every hand-off since that check happened at a price at most 20% above it". Even that is
  wider than the theorem: rounding (two ceils per hand-off) can still break `hfees` inside it, and nothing proves the lock's
  slack absorbs it.
- `hbook`, `hUa`/`hDa`, `hpost` and "no ADL since the lock" have the same problem. They are path facts that the runtime does not
  check, and the text would have to restate them one by one. That is the theorem, not a summary of it.

Options:
- **(i) A lock check on hand-offs above the band.** Refuse, or re-check `lpCovers` on, a covered hand-off at a mark above
  p0 + up (or charge its fee against a padded fee term). Then `hfees` holds at runtime for the price part, and the text could
  name the price condition. Cost:
  - it is a money-path change (a new refusal on an exit path, which breaks "exits are never gated", PROD-016);
  - it needs an ELF change, mutants, a council, and the anchor stored on chain (queued);
  - it still leaves the rounding atoms and `hbook`/`hUa`/`hDa`/`hpost`/no-ADL as runtime assumptions, so even (i) needs the
    spec to quote the theorem.
  Not allowed in this lane (no ELF change; owner chose PROD-022).
- **(ii) Minimal promise (owner decision PROD-022).** The user text makes a weak, true promise, "inside its risk window", and
  says plainly that in extreme moves you may have to wait, trade P2P or use wind-down. "Risk window" is DEFINED in the spec as
  the conjunction of all of `window_path`'s hypotheses, quoted with their meanings at runtime. The stated window then equals the
  proved window by definition, and no plain-language paraphrase carries a hypothesis the theorem lacks. The cost is honesty about
  observability: a user cannot check in advance that the window holds. The text says so by not giving numbers.

Conclusion: (ii) is possible on 9caf1d01 with no money-path change. It is the only design that closes the PROP class rather
than moving it to the next unstated hypothesis. (i) is worth queuing for the next ELF change: as a lock-check
event plus the stored anchor, it would let a later round make the window observable. Implementing PROD-022.
