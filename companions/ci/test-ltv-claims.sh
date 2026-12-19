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
exit $bad
