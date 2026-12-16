# REASSESSMENT lean-risk-v8f (O-LEAN-MIGRATE), 16 Dec 2026, written before any edit

Input: council r13 at 5dedbb05, FAIL 7.0, no veto, no fund path (refusal only). ~/audit2/council/lean-risk-r13/RESULT.md,
verdict ~/percolator-ops/ledger/council/2026-12-16-lean-risk-r13/verdict.md.

## Why the previous rounds failed
- r11 / r12 (PROP vetoes): user and spec text promised more than `CapitalV8.window_path` proves. v8e fixed this by
  claim minimisation: the text now promises only "inside its risk window", and the risk window is the theorem's binders.
- r13 (FAIL 7.0, no veto): two different faults.
  1. **A real code gap, not text.** The spec ties σ to `padBps` (spec-2.11:8) and says `lpCovers` ensures `hlock`.
     But SetDials rewrites `padBps` with no lock check (RC.lean:2269-2273). After a raise, every row the spec lists reads
     true at the NEW σ while `hlock` holds only at the OLD σ. The Attacker's repro is pure Lean: R9S locked at σ 2000, raised to
     3000, mark +25%. The hand-off needs 1,862.75 USDC against 516, so it is refused 107. Refusal only, but the binder table is
     false. Earlier rounds never listed σ as its own binder, so no one asked who sets it after the lock.
  2. **Text drift outside the grep scope.** v8e grepped client/, the spec and RC docstrings. The e2e header
     (risk-fund-e2e.ts:5-9, :264) and the FUND23 labels (:298, :311, and the log lines they print) still carried the old hb+hp
     promise and called FUND23 "inside the window", though `hbook` is false there. The stressReq / lpCovers docstrings
     restated the window. The hbook row said "Core's settle loss", though the binder uses the model's exact loss, while Core ceils. Two CLAIMS
     labels were loose (C1, C10).

## Implementation vs infrastructure failure
- Implementation: (1) is a missing guard in one handler. (2) is the same failure class as r11 / r12: text restates a theorem
  and drifts. This time the cause is the scope of the search, not the wording.
- Infrastructure: none. CI, the ELF pins, certification and the e2e harness all worked (r13: CI SUCCESS x2, ELF == pin).
  The grep scope was a process gap: v8e chose its own scope, and the scope was too narrow.

## Unresolved requirements
- R1. Nothing may change σ (`padBps`) in a way that leaves `hlock` false at the σ the window is read at.
- R2. σ gets its own binder row in the spec, saying who sets it and why `hlock` survives each change.
- R3. SetDials goes into "The anchor": which SetDials calls are lock checks, and which do not move the anchor.
- R4. The Attacker's sigma-raise scenario as a named e2e row on the ELF: RED on 9caf1d01, GREEN on the new ELF. Plus a mutant
  of the new guard, killed by a named row.
- R5. All window wording in companions/ (client/, e2e/, the spec, the scripts that generate logs) says exactly what the spec says. FUND23 is
  NOT inside the window, because `hbook` is false there.
- R6. The stressReq / lpCovers docstrings stop restating the window and point to the spec.
- R7. The hbook row states exactly what it compares: the model's exact loss vs Core's ceiled settle loss, about 1 atom per settle.
- R8. CLAIMS C1 / C10 labels exact.
- Gates: RED/GREEN, lake build --wfail, standard axioms, the RC ELF rebuilt, certified and pinned, and CI rc-v8 green.

## Why this attempt materially addresses them
- R1 is fixed in code, the first ELF change since 9caf1d01. Design (product call, lane):
  - **A raise** (new pad > stored `padBps`) becomes a lock check. SetDials then needs the LP, RX_L and RX_S accounts, stores
    the new σ, and requires `lpCovers` at the new σ (1035), exactly as the other gated actions do. A landed raise is an anchor.
  - **A lowering or no change** needs no accounts and moves no anchor. This is safe because `stressReqN` is monotone in σ: a new
    Lean theorem, kernel-checked. The lock at the old σ implies the lock at the new σ at the same (W, L*, p0, E0).
  - Why not "defer the raise until the next landed check"? That needs a new cfg field: an ABI change and a version bump of the 552 B
    cfg. It would also let `padBps` and the window σ disagree in between. Refusing an uncovered raise keeps σ = `padBps` true at
    all times. A risk authority that wants to tighten while the LP is thin can still use λ / utilMax, or deposit first.
- R4: a new section SD in e2e/v8/risk-fund-e2e.ts, on the R9S book locked at σ 2000:
  - SD raise to 3000 refused 1035, `padBps` unchanged. This is RED on 9caf1d01, where the raise lands.
  - the raise with no LP / receiver accounts is refused;
  - a lowering lands;
  - a covered raise lands, so it is an anchor.
  The mutant drops the guard, or checks at the stored pad, and is killed by the named SD row.
- R2 / R3 / R5-R8 are text, edited with a full grep of companions/ (client, e2e, ci, scripts, Companions docstrings) and
  the lane spec. The hit list is recorded in logs/grep-window.txt.
