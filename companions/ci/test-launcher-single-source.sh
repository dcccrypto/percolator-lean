#!/bin/bash
# Negative tests for ci/check-launcher-single-source.sh (lane lean-launcher-fix16): a copy of the scoped files passes; each injected restatement is refused.
set -uo pipefail
cd "$(dirname "$0")/.."
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fails=0
copy() { rm -rf "$T/w"; mkdir -p "$T/w"; git ls-files -z -- Companions/Launcher.lean Companions/BufferTranche.lean Companions/BetaGate.lean client e2e/launcher-\* e2e/btranche-\* e2e/betagate-\* e2e/check-\* docs/btranche-design.md beta-gate/README.md ci \
  | xargs -0 -I{} sh -c 'mkdir -p "$1/$(dirname "{}")" && cp "{}" "$1/{}"' _ "$T/w"; }
run() { # $1 name, $2 file, $3 text appended to the file (a comment line)
  copy; printf '%s\n' "$3" >> "$T/w/$2"
  if out=$(SINGLE_SOURCE_ROOT="$T/w" ./ci/check-launcher-single-source.sh 2>&1); then echo "NOT REFUSED $1"; fails=$((fails+1)); else echo "refused     $1 [$(echo "$out" | grep -m1 'NOT ALLOWED' | cut -c1-110)]"; fi; }
copy; SINGLE_SOURCE_ROOT="$T/w" ./ci/check-launcher-single-source.sh > /dev/null 2>&1 && echo "passes      unmodified copy" || { echo "ERROR unmodified copy fails"; fails=$((fails+1)); }
run bt-client-identity  client/btranche.ts "// the tranche's market is still the market INSTANCE its record was granted to"
run e2e-age-limit       e2e/launcher-findings10-e2e.ts "// Op 9 age limit 2 x 150 slots"
run e2e-advice          e2e/launcher-findings11-e2e.ts "// the client says: unverified in effect (send unverifyMark)"
run e2e-markage      e2e/btranche-findings6-e2e.ts "// the mark is older than 150 slots"
run e2e-holdhorizon   e2e/launcher-relay-e2e.fr6.ts "// Op 9 keeps through mark age holdDt + 316"
run readme-label        beta-gate/README.md "the label never outlives the market"
run client-bump0        client/btranche.ts "// a legacy record (oracleBump byte 0) is read as 0"
run e2e-coverage        e2e/launcher-e2e.ts "// cl_noident runs in e2e"
[ $fails = 0 ] && echo "single-source negative tests OK" || { echo "FAILED: $fails"; exit 1; }
