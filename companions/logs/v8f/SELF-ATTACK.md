# SELF-ATTACK lean-risk-v8f: the SetDials σ guard (A1 + PROP), 16 Dec 2026

Target: `handleSetDials` (RC.lean, v8f block after `padOk`), its spec rows (σ row, "The anchor") and its client builder
(`client/risk.ts` `setDials` `lock`). ELF dddc00ba. Each item below is marked HELD (attack fails, with evidence), FIXED, or OPEN.

## A1: authorisation and account substitution
- A1.1 Raise σ without the LP / receivers (n = 3, the old ABI). HELD: `n >= 6` is required for a raise, else 1035. Rows SD.6 and SDC.6.
  SDC.6 is refused even when the LP covers the new σ. Mutant Rc8DialsNoLock is killed by SD.6.
- A1.2 Pass other portfolios in the LP / receiver slots: a fat LP-like book of one's own, or the receivers swapped. HELD:
  `checkLp` / `checkRx` bind owner == percProg, size, magic and key == the cfg's `lpPfl` / `rxLong` / `rxShort` (1020 / 1021).
  Row SDC.5 swaps RX_L into the LP slot and is refused 1021.
- A1.3 Pass the same account twice (lp == rxL). HELD: `requireNonDup` on all three, and `checkRx` needs the cfg's two distinct
  keys.
- A1.4 Inflate the LP's equity for one tx: deposit, raise, withdraw in the same tx. HELD: LpWithdraw src 0 runs `lpCovers` at
  the stored σ, which is now the new σ, so the withdrawal is refused 1029 unless the LP still covers it. A deposit into the LP by
  anyone is a gift to the pool and stays in it.
- A1.5 Bypass via the cfg. HELD: `padBps` is written only by InitRisk (RC.lean:1358) and SetDials (:2277); grep of `storeU64 … padBps`.
  SetDials still needs the riskAuth signature (row D2.dials-need-risk-authority, main suite).
- A1.6 Out-of-range σ to wrap the lock. HELD: `padOk` (2000..5000, 1023) runs before the guard. At σ ≤ 5000 the terms are
  saturating `mulDiv64Ceil`, so a wrapped term can only refuse.
- A1.7 Stale mark at the raise. Same semantics as LpWithdraw src 0: `lpCovers` reads the stored mark, K and the LP's settled
  equity (`freshEquity`). The anchor is that stored state, and later oracle updates are events of `es`. HELD (no new class).
- A1.8 Raise before the receivers exist. Refused 1021 (`checkRx`: zero key). This is product-visible but safe. No RC position can exist
  then, since opens need both receivers, so the operator sets σ at InitRisk. Stated as a residual (operator note), not a gap.

## PROP: the claims about σ
- P1 (council r13 #1). "σ = padBps and `hlock` holds at it" after a raise. FIXED in code. A raise lands only if `lpCovers`
  holds at the new σ, and is then itself the anchor. Rows: SD.5 refused 1035, SD.6b σ still 2000, SD.8 (the attacker's +25%
  refusal is outside the stored σ's band). All are RED on 9caf1d01 (6 FAIL: logs/v8f-sd-red.log) and GREEN on dddc00ba. Mutant
  Rc8DialsOldPad (the raise checked at the OLD σ) is killed by SD.5.
- P2 "A lowering keeps the lock" (no check, no anchor move). PROVEN in the model: `CapitalV8.stressReqN_mono_sigma`,
  `lock_lowered` (standard axioms; logs/axioms-v8f.log, 223 theorems). TESTED on the ELF: SDC.8 lands with no accounts, and SDC.8b
  shows lock(2000) ≤ lock(3000) ≤ settled. The runtime `lpCovers` wrapper is TESTED, not proved, as for every other anchor (C1).
- P3 "A lowering narrows the window, so the RC claims less, never more." HELD. A lowering changes no LP capital, so the ELF
  outcome of any hand-off is unchanged, while the spec's band `hb` / `hp` at the new σ is narrower. A holder can drop out of
  the risk window because of a lowering. The text then promises nothing for her, and Core decides exactly as before.
- P4 "The same σ needs no accounts." HELD: `oldPad < pad` is strict. Mutant Rc8DialsLe (`<=`) is killed by SD.4.
- P5 Do SD rows overclaim? SD.8 claims only that a refusal lies outside the stored σ's band (`hp` false: 125 > 120). It does
  not claim that a landing would be inside the window. SDC.7 "an anchor" holds by construction: the handler's `lpCovers` is
  the same call as in the other gated actions.
- P6 Does any text still say SetDials cannot move the anchor, or that σ is fixed after a lock? Grep of companions/ (client,
  e2e, Companions, ci, make-variants) and the spec for "SetDials" / "padBps" / "anchor": every site now names the raise
  check. The RC header ABI line, the PAD_MIN docstring, the `lpCovers` docstring, the spec Lock paragraph, the gated-actions
  list, the σ row, "The anchor" and "wait for a lock check" were all updated (logs/grep-window.txt).
- P7 Error code. A raise without accounts returns 1035 (`lpLock`), not a generic invalid-data error, so a client can tell
  "pass the LP and receivers" apart from a malformed instruction. The RErr doc names the case.

## OPEN / residual
- R1 The `lpCovers` wrapper (getters, `up`, the loss term, L*) is still TESTED, not proved. This is unchanged and applies to every anchor.
- R2 Operators who raise σ while the LP is thin are refused until the LP deposits. To tighten opens at once they can use λ /
  utilMax (product call, REASSESSMENT).
- R3 e2e/risk-exits-e2e.ts PF6 (a v7-era suite, not in the v8 run set or CI) raises σ with no accounts. On the v8f ELF it would
  now be refused 1035. It is left unchanged as a v7 artefact.
