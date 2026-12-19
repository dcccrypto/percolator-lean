#!/bin/bash
# CI (council lean-custody-r17 #2, lane beta-accept custody-text, r18): the spec's list of unit6 rows that fail on the 44c061c8 client is a
# MEASURED artefact. Three things must agree: (1) the rows unit6 fails when run now on e2e/legacy/custody-44c061c8.ts (the 44c061c8 client,
# verbatim), (2) the FAIL rows of the committed red log ci/custody-red-44c061c8-unit6.log (whose header names the sha256 of that client and
# of unit6, both must be the head files), (3) the list in docs/nft-custody-spec.md (from the "Rows that fail on the 44c061c8 client" line up
# to the first line that ends with a full stop). Any difference fails. Needs node + ci/node-deps.sh.
set -uo pipefail; cd "$(dirname "$0")/.."
TSX=node_modules/.bin/tsx; LOGF=ci/custody-red-44c061c8-unit6.log; SPEC=docs/nft-custody-spec.md
if [ "${1:-}" = "regen" ]; then   # writes the red log from a fresh run (the committed log is evidence: never edit it by hand)
  { echo "# red run: client $(shasum -a 256 e2e/legacy/custody-44c061c8.ts | cut -c1-64) e2e/legacy/custody-44c061c8.ts; unit6 $(shasum -a 256 e2e/custody-client6-unit.ts | cut -c1-64) e2e/custody-client6-unit.ts; $(date -u +%FT%TZ)"
    (cd e2e && CUSTODY_CLIENT=./legacy/custody-44c061c8.js ../$TSX custody-client6-unit.ts 2>&1); } > $LOGF; echo "wrote $LOGF"; exit 0
fi
hdr=$(head -1 $LOGF); c=$(shasum -a 256 e2e/legacy/custody-44c061c8.ts | cut -c1-64); u=$(shasum -a 256 e2e/custody-client6-unit.ts | cut -c1-64)
case "$hdr" in *"client $c e2e/legacy/custody-44c061c8.ts; unit6 $u e2e/custody-client6-unit.ts"*) ;; *) echo "FAIL: $LOGF was not produced with the head unit6 / the committed 44c061c8 client (regen: $0 regen)"; exit 1;; esac
ids() { grep -E "^FAIL " | sed 's/^FAIL \([A-Za-z0-9]*\)[.:].*/\1/' | sort -u | tr '\n' ' '; }
now=$(cd e2e && CUSTODY_CLIENT=./legacy/custody-44c061c8.js ../$TSX custody-client6-unit.ts 2>&1 | ids)
logl=$(ids < $LOGF)
spec=$(awk '/^ *Rows that fail on the 44c061c8 client/{f=1} f{print} f&&/\.$/{exit}' $SPEC | grep -oE "unit6:[A-Za-z0-9]+" | sed 's/unit6://' | sort -u | tr '\n' ' ')
echo "run now : $now"; echo "red log : $logl"; echo "spec    : $spec"
[ -n "$now" ] || { echo "FAIL: unit6 fails no row on the 44c061c8 client"; exit 1; }
[ "$now" = "$logl" ] || { echo "FAIL: the committed red log differs from a fresh run"; exit 1; }
[ "$now" = "$spec" ] || { echo "FAIL: the spec list differs from the measured rows"; exit 1; }
echo "spec list == red log == fresh run ($(echo $now | wc -w) rows fail on the 44c061c8 client)"
