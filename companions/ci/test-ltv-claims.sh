#!/bin/bash
# Negative tests for ci/check-ltv-claims.sh: each old sentence must FAIL, each scoped one must PASS. The old strings are the exact v5 / v6 texts
# (git log -S "covered exits stay ungated"; LongTailVault.lean at 8e5c4965 lines 48 and 70-72 and the spec cites).
set -uo pipefail; cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; bad=0
t() { # t <expect: fail|pass> <name> <text>
  printf '%s\n' "$3" > "$T/x.lean"
  LTV_CLAIMS_FILES="$T/x.lean" ./ci/check-ltv-claims.sh >"$T/out" 2>&1; rc=$?
  if { [ "$1" = fail ] && [ $rc -ne 0 ]; } || { [ "$1" = pass ] && [ $rc -eq 0 ]; }; then echo "ok   $2"; else echo "FAIL $2 (expected $1, rc=$rc)"; cat "$T/out"; bad=1; fi
}
t fail v5-ungated        "-- RC holders' covered exits stay ungated (the RC refuses opens, not exits)."
t fail v5-ungated-bare   "-- the exit lane keeps the holders' exits ungated"
t fail head-refuses-opens "    \`capital - amount + lockedMm >= totalIm\`) holds; the RC still refuses W-growing opens while W > N (the RC refuses opens, not exits)."
t fail head-protects     "    holders' covered exits; that protects the holders and holds only the creator's own money (spec R30d)."
t fail wrapped           $'-- the RC records gate means holders\' covered exits\n-- always land'
t fail always-close      "-- an RC position can always be closed"
t fail never-refused     "-- Core never refused a covered close"
t fail not-gated         "-- the holder exit is not gated by Core"
t fail cite-offrepo      "-- Spec: ~/orch-lab/kb/lean/specs/risk-v22.md section 5.2."
t fail cite-spec-sec     "-- see (spec §5.2.1)"
t fail cite-spec-R       "-- residual stated (spec R30d)"
t pass scoped            "-- gate 0 keeps covered closes landing only inside the RC risk window (docs/ltv-spec.md R30h)"
t pass cite-in-repo      "-- docs/ltv-spec.md section 2 and R30d"
t pass plain-always      "-- the program always sits on the genuine Core + RC"
ts() { # ts <expect: fail|pass> <name> <spec text>: the spec-side deny list
  printf '%s\n' "$3" > "$T/spec.md"
  LTV_SPEC_FILE="$T/spec.md" LTV_CLAIMS_FILES="$T/x.lean" ./ci/check-ltv-claims.sh >"$T/out" 2>&1; rc=$?
  if { [ "$1" = fail ] && [ $rc -ne 0 ]; } || { [ "$1" = pass ] && [ $rc -eq 0 ]; }; then echo "ok   $2"; else echo "FAIL $2 (expected $1, rc=$rc)"; cat "$T/out"; bad=1; fi
}
printf '%s\n' "-- ok" > "$T/x.lean"
ts fail spec-v6-ratchet   "A second withdrawal cannot re-anchor: it admits 0 (rcv8c-D2.out)"
ts fail spec-v6-admits0   "the RC says a second withdrawal after the move admits 0 more"
ts pass spec-v7-rewritten "v7: the creator cannot withdraw while any holder record is open (1128), so no creator withdrawal can move the RC's lock under open holders"
tc() { # tc <expect: fail|pass> <name> <code text>: the code / client deny list (v7 pre-review)
  printf '%s\n' "$3" > "$T/x.lean"; printf '%s\n' "ok" > "$T/spec.md"
  LTV_SPEC_FILE="$T/spec.md" LTV_CLAIMS_FILES="$T/x.lean" ./ci/check-ltv-claims.sh >"$T/out" 2>&1; rc=$?
  if { [ "$1" = fail ] && [ $rc -ne 0 ]; } || { [ "$1" = pass ] && [ $rc -eq 0 ]; }; then echo "ok   $2"; else echo "FAIL $2 (expected $1, rc=$rc)"; cat "$T/out"; bad=1; fi
}
ts fail spec-no-ltv-only    "no LTV-only design removes it without weakening the RC records bound; escapes: top-up, a falling mark, either leg closing"
ts fail spec-before-every   "The lock runs after the caller checks and before every other check."
ts fail spec-rc-own-lps     "so this applies to the RC's own LPs only: R30h."
ts fail spec-resolution-px  "final-market holders settle at the resolution price; no LTV change"
ts fail spec-holders-bear   "so RC holders of a resolved market bear this"
ts fail spec-no-rc-internals "The LTV does not read RC internals. Any RC that implements this binds."
ts fail spec-byte-200       "(RC-LTV-1 does not read past byte 200)"
ts fail spec-r30d-cost-v6   "a lock on the creator's own liquidity, not a loss. The attacker pays RC spread + utilisation fee INTO the vault (12.2% of V at lambda 3, X5, R26)"
ts fail spec-tombstoned-release "RESOLVED and TOMBSTONED: the LTV lock is released (what Core / the RC then decide is theirs)"
ts pass spec-v7-product-choice "The full lock is a product choice (PROD-029); the only v7 escapes: the holder closes, WINDDOWN plus ClearDeadLeg and SyncRec, RESOLVED."
ts fail spec-r7-close-advice "- **After RESOLVED the creator should withdraw before the market is closed (pre-existing Core / RC behaviour; also affects RC LPs).**"
ts fail spec-r7-r30k        "totalPosPnl are 0; afterwards the RC and the LTV cannot withdraw and the creator's capital in the LP portfolio is stranded."
ts fail spec-r7-r30k-fix    "withdraw after RESOLVED and before the insurance and reward authorities empty their buckets; RC / Core level item, not an LTV change"
ts fail spec-r7-rc-lp       "the RC's checkBoundMkt refuses a closed market too (code reading), so an RC LP not behind this LTV is affected the same way."
ts pass spec-v8d-closed     "Otherwise it is CLOSED and read as RESOLVED, so the lock is released"
ts fail spec-v8c-anchor-moves "for an RC LP that is not behind this LTV the RC still moves its lock at every admitted LpWithdraw and the down-walk applies to it"
ts fail spec-v8c-needs-v8d   "Alternatives not built: a dust floor, or a partial lock at a non-moving anchor (needs RC v8d)."
ts fail spec-v8d-anchor       "RC v8d bounds every LP's withdrawals under open records by a budget stored at the anchor"
ts pass spec-v8e-anchor       "RC v8e bounds every LP's withdrawals under open records by the lock at the stored anchor mark p0"
# r8 LOW-5 (Clerk, /tmp/clerk8/reword.md): reworded false sentences that the exact phrase list missed
ts fail spec-reword-v6-cost   "| R30d | any open record locks V for the creator | The attacker pays the RC spread and utilisation fee into the vault, 12.2% of V |"
ts fail spec-reword-escapes   "| R30d | the creator lock 1128 | a lock, not a loss | Escapes are top-up or a falling mark |"
ts fail spec-reword-frees     "A junior top-up releases 1128 for the creator."
ts pass spec-v6-cost-labelled "| R30d | 1128 | (v6, hedged pair: RC spread + utilisation fee paid INTO the vault, 12.2% of V at lambda 3, X5, R26.) |"
ts pass spec-negated-escape   "| R30d | 1128 | A junior top-up and a falling mark do NOT release 1128 (they were v6 escapes of the RC gate 1029) |"
ts pass spec-holder-escapes   "| R30h | The creator's money is unchanged | Escapes: client split-close fallback, the opposite holder's close, a mark move back, a top-up, P2P, wind-down. |"
tc fail client-frees-1      " * senior exit and offer a smaller redemption or a junior top-up (each \$1 added frees \$1) instead of a bare 1029."
tc fail client-byte-200     "/** v5 (RC-LTV-1 header): the rcfg fields the LTV reads end at byte 200. */"
tc fail client-lane-live    " * LTV forwards them verbatim (never as signers). Seniors exit on the RC's exit lane when the vault's cfg says so (\`cfg.exitLane\`)."
tc fail lean-only-rrc       "    the client supplied as rcPda and the RC checks it against rcfg. Only \`requireRcRecordsClosed\` (v7) has run before this call. -/"
tc pass client-v7-text      " * 0 while any RC holder record is open (docs/ltv-spec.md section 1 and R30d); a junior top-up does not release 1128."
exit $bad
