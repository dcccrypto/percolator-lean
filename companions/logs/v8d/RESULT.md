# RESULT lean-risk-v8d (O-LEAN-MIGRATE), 16 Dec 2026

**Outcome: DONE. Every statement of the exit window now says what `CapitalV8.window_path` proves: a two-sided window on K
(owner decision PROD-020). The r11 veto path is now a named row (FUND22) where the promise is not claimed, with a control
just inside it (FUND23). ELF unchanged: 9caf1d01. No money-path change.**

Promise (user terms, `EXIT_WINDOW_TEXT`): while your position is solvent, you can close in one transaction with no deposit by
anyone else, as long as, since the pool's lock was last checked:
- (1) after every oracle update (funding-only ones included), the price-plus-funding index has moved by no more than 20% of
  the price at that check, up or down; and
- (2) when you close, the price is at most 20% above the price at that check.

A move beyond 20% in either direction ends the guarantee. That includes a move in the pool's favour, and it holds even if the
index comes back. The guarantee also assumes no ADL on the market. Beyond the window: wait (the next lock check that passes
restarts it), P2P, or wind-down.

VETO-CLASS: none open. r11 PROP veto (one-sided text vs two-sided theorem) closed by restatement. Self-attack r6 (PROP) was
PARTIAL: one number was wider than proved ("17 h" should be 16 h) and there were 4 LOW wording items. All are fixed in the text,
and no ELF or theorem change was needed.

- Code: local companions risk-v8 **72963f97** (on 695ecb5f). Synced into plean feat/rc-v8 companions/ at d4bb4ffd. The final
  head adds companions/logs/v8d (evidence only). PR #3 stays held (auto-merge.deny: hold:khubair).
- **ELF unchanged: 9caf1d01bafb37960a890ccd332718dbad89c31f422338f25be3294b2e199f37, 95,312 B.** It was rebuilt twice after the
  docstring edits; both times all 4 stages were CERTIFIED and the hash was the same (logs/elf-v8d.log, logs/elf-v8d-2.log).
- Lean: **217 RC theorems, standard axioms only** (logs/axioms-v8d-2.log). The RC.lean / CapitalV8 changes are docstrings only.
  The variants were regenerated from RC.lean (GEN_ONLY).
- CI rc-v8 success on the code head d4bb4ffd: runs 49817593606 (push) and 49817616922 (pull_request). Final head with logs/v8d: see the line below.

## What changed (statements; every site says the same thing)
- `client/risk-exit.ts`: the header and `EXIT_WINDOW_TEXT`. `client/risk.ts`: the PAD / stressReq comments.
- `Companions/RiskController.lean`:
  - the header (:59) and the PAD_MIN docstring: the window two-sided, each runtime assumption named, the residual;
  - :79 cfg size 552 B (was 536).
- `Companions/RiskControllerCapitalV8.lean`:
  - the header and the Path section, including why both edges matter;
  - the `band_20pct` docstring (two-sided);
  - the `window_path` docstring, which lists every binder with its status:
    - hlock / hwL / hwS / hl: checked by the runtime;
    - hb + hp: the window;
    - hUa / hDa / hbook / hfees / hpost, plus no ADL: ASSUMED of the runtime.
- spec §2.11 (lane spec-2.11.md → plean companions/logs/v8d/):
  - a hypothesis table;
  - the two-sided window paragraph and the FUND22/23 bullet;
  - the user-doc paragraph, which is the same text as `EXIT_WINDOW_TEXT`;
  - beyond the window (a reversal is not promised to restore it);
  - TOPD.6.
- Residual, now stated everywhere:
  - 1 atom per settle;
  - Core's double hand-off fee ceil, ≤ 2 atoms per hand-off, absorbed only through hfees (`cdivN_add_ge`);
  - the per-update loser-K ceil on an ADL'd side.
- CLAIMS.tsv: 23 claims. Changed: C1, C5, C13. New: C17-C20, D4, D7, D8.

## New rows (e2e/v8/risk-fund-e2e.ts, ELF 9caf1d01)
Book: LP short 296; short records alice 2 + mallory 100 (W 398, L* 500). The LP is withdrawn to its lock of $12,436.41 (stress
lock $12,435.76), mark 100. Funding market, cap 10%/8h.

| row | trough (longs pay max funding, mark flat) | then | alice at mark +19.9% (K +19.9%) |
|---|---|---|---|
| FUND22 | K −23% (115 updates): **outside** the window | mallory hands 100 into the LP (case 0, no lock check); the funding is paid back (Σ 0); 91 price updates to +19.9% | **refused 107**: the promise is NOT claimed (LP settled $2,246.01 vs her need ≈ $2,386) |
| FUND23 | K −19.8% (99 updates): **inside** | same | **lands, no deposit** (LP settled $2,566.01) |

- The LP's settled-equity drop equals the K model to the atom in both rows: 100 × trough + 396 × 19.9 + 10 fee = 10,190.40 /
  9,870.40 (FUND2x.6b).
- The LP's funding gain stays pending at the trough (posPnl 6,808 / 5,860.8). Core burns it against the later loss (K:757-782),
  and the control still lands.
- Only the trough depth differs between the two rows (self-attack r6 A10).

## User stories
- Alice is short 2 and Mallory is short 100 through the pool. The pool is short 296 at its lock, at $100.
  - For about 19 hours, longs pay shorts the maximum funding and the price stays flat. The pool's price-plus-funding index falls
    23%, past the 20% window. Mallory takes her profit by handing her 100 into the pool. No lock check runs.
  - The funding then flows back, and the price climbs to $119.90.
  - Alice's close is refused 107. The text does not promise it: the index left the window on the way down (FUND22).
- Same, but the index only falls 19.8% before Mallory's hand-off. Alice's close at $119.90 lands, and nobody deposits anything
  (FUND23).

## PRE-COUNCIL CHECKLIST
1. **Findings (r11).**
   - #1 veto: closed by restatement (PROD-020), with rows FUND22/23.
   - #2: hfees and the other runtime hypotheses are now in the docstring and spec as ASSUMED, and the double fee ceil is in the
     residual.
   - #3: exits/main/ADL/FUND/sa2 re-run, bound to the final risk-exit.ts dd47b17e (item 10).
   - #4: sa2 oracle fixed (posPnl on flat legs counted; PX.2 want case 0). RXF.3/DRF.3 are now info rows: they land on
     450063d1 too, so they are not fix evidence. The fix evidence stays TOPD.3 (RED on 450063d1) plus Rc8NoTopUp / Rc8NoDebt.
   - #5: TOPD.6 always runs: 6a deposit, 6pre, 6b refused 1037, 6 lands, 6c held stays (claim D4).
   - #6: RC.lean:79 now says 552 B.
   - No finding dropped.
2. **Fail-first.** No runtime fix, so there is no RED/GREEN pair by design.
   - FUND22 vs FUND23 is the discrimination pair for the statement: the same book and the same steps, differing only in the
     trough depth.
   - The sa2 oracle fix: PX.1b/PX.2/PX.2b FAIL under the old oracle on both ELFs (v8b green1/red2 logs, 27/3) and pass under
     the fixed one (28/0). Holder capital is unchanged in both.
3. **Regressions (ELF 9caf1d01), final pass bound to the final client:** FUND 55/0 (FUND20-23), exits 199/0 (incl. TOPD.6/6b/6c), main 74/0, ADL 24/0, sa2 28/0 (was 27/3) (logs/v8d2-*-9caf1d01.log; each EXIT 0; the binding block at start == end; C0 on-chain RC 9caf1d01 / Core a79323f1).
   - Pass 1 (pre-r6 text, same code paths): fund 55/0, exits 199/0, main 74/0, ADL 24/0, sa2 28/0 (logs/pass1-pre-r6/).
4. **Self-attack.** SELF-ATTACK.md: v8b/v8c copied, plus r6 (fresh Opus, PROP only, on the new wording): PARTIAL.
   - A1 LOW-MED: "17 h" should be 16 h, and "7 days" should be about 6.5 days.
   - A2-A5 and A9 LOW.
   - All FIXED in the text before pass 2. A6-A8 and A10 HELD.
5. **Siblings.** No guard changed. The window text sites are enumerated in r6's goal.md and all were updated (grep for the old
   phrasings is clean).
6. **Grid.** Unchanged (v8b).
7. **Core-alone baseline.** Unchanged: Core alone gives no window.
8. **Mutants.** No ELF change, so the ELF mutants are unchanged (v8b). Proof mutants run in CI.
9. **Claims.** CLAIMS.tsv, with PROVEN / TESTED / ASSUMED / DOC per claim. The ASSUMED set is hUa, hDa, hbook, hfees, hpost
   and no ADL.
10. **Evidence binding.** Every pass-2 log prints the sha256 of Core a79323f1, the deps, RC 9caf1d01, the test and the 4 client
    files at start AND end (risk-exit.ts dd47b17e…, risk.ts 691b41ae…; logs/frozen-hashes-final.txt).
11. **Identity.** plean companions/ == companions-v8 72963f97 for all 28 changed files (cmp).
12. **Exits.** No new check on any exit path.
13. **User stories.** Above.
14. **Upstream (Toly a653dcf).** UpdateOracle funding SO:211-249; settleFirewallLoss burns posPnl first (K:757-782); kSide
    scaling under ADL (SO:145-167). Nothing changed in Core.
15. **Stop rule.** Not triggered: every statement was made true on 9caf1d01 without an ELF change.

## Proposed goal wording for r12 (for the convener)
"While, since the LP's last landed lock check, the K move per effective unit (mark move + funding paid to longs) stays within
±20% of the lock mark after every oracle update, in either direction, and the mark at the exit is ≤ +20%, every same-side RC
holder exits in one transaction with no deposit by anyone else. An excursion beyond 20% either way ends the promise. Assumed of
the runtime: hUa, hDa, hbook, hfees, hpost, and no ADL on the market since the lock."

## Residuals (stated, not fixed)
- The runtime hypotheses above are not proved of the runtime. hbook while LP gains are pending is argued from
  settleFirewallLoss and exercised by FUND22/23, not proved.
- An ADL inside the window is assumed away, not modelled.
- There is no long-LP mirror of FUND22.
- The lock anchor (mark, K, slot) is not stored or emitted on chain. It is queued for the next ELF change.
- Park is not built; rxHeld only grows; a v5 cfg has no migration.
- The case-5 top-up ≤ own IM on low-minMm markets is not proved (r11 note). The user text says "far below in every test",
  not "always".
