#!/bin/bash
# CI (lane beta/bt-text r13, council lean-buffertranche-r12 #3): run the offline BufferTranche client unit test (e2e/btranche-client-unit.ts) on every PR.
# It needs node + the packages of companions/package.json (`npm ci`), and NOT the local percolator-cli: client/btranche.ts imports four chain decoders
# (parseInsPool, parseModuleInsReceipt, deriveInsPool, parseMarket) from ../../work/percolator-cli-local, a checkout that only exists on the lead's machine.
# The unit test decodes no account, so when that directory is absent this script creates STUBS of those modules (each export throws if it is called)
# for the run and removes them afterwards. A real checkout is never touched. The rows u13 (issuer powers by allowFreeze), u15 (scope items), u16-u21 (v7
# deposit guard and minShares) cover what the lexical prose lock cannot: that a REQUIRED disclosure is actually shown, and the right way round.
# r15 (council r13 MED-1, LOW-2): e2e/btranche-render-unit.ts RUNS the text-building exports over scenarios and checks what they render: every client entry of
# ci/btranche-required.txt is shown where it must be, and every rendered line is a registered literal (a str row of ci/btranche-prose.tsv) filled with values.
# Below, the P1 mutants of the r13 attacker (text dropped or added without a letter-bearing literal, which the prose lock cannot see) are applied to a TEMP COPY of
# the client and the render test must fail on each one. The real client is never edited.
set -euo pipefail
cd "$(dirname "$0")/.."
L=../work/percolator-cli-local/src/lean
made=0
if [ ! -e "$L/insurance-module.ts" ] && [ ! -e ../work ]; then
  made=1; mkdir -p "$L"
  cat > "$L/insurance-module.ts" <<'EOS'
const no = (n: string) => (..._a: unknown[]): never => { throw new Error(`stub ${n}: the client unit test decodes no account`); };
export const parseInsPool = no("parseInsPool"), parseModuleInsReceipt = no("parseModuleInsReceipt"), deriveInsPool = no("deriveInsPool");
EOS
  cat > "$L/parsers.ts" <<'EOS'
export const parseMarket = (..._a: unknown[]): never => { throw new Error("stub parseMarket: the client unit test decodes no account"); };
EOS
  trap 'rm -rf ../work' EXIT
fi
[ -d node_modules/@solana/web3.js ] || npm ci --ignore-scripts --no-audit --no-fund
out=$(node_modules/.bin/tsx e2e/btranche-client-unit.ts 2>&1) || { echo "$out"; echo "FAIL: btranche client unit test"; exit 1; }
echo "$out" | tail -4
echo "$out" | grep -qE "^BTRANCHE CLIENT UNIT: [0-9]+ ok / 0 failed" || { echo "FAIL: no GREEN summary line"; exit 1; }
for r in u13 u15 u16 u19 u21 u22 u23 u24; do echo "$out" | grep -q "^ok   $r\." || { echo "FAIL: row $r did not run green"; exit 1; }; done
rout=$(node_modules/.bin/tsx e2e/btranche-render-unit.ts 2>&1) || { echo "$rout"; echo "FAIL: btranche render unit test"; exit 1; }
echo "$rout" | tail -9 | cut -c1-260
echo "$rout" | grep -qE "^BTRANCHE RENDER UNIT: 7 ok / 0 failed" || { echo "FAIL: no GREEN render summary line (want 7 rows)"; exit 1; }
for r in r0 r3 r4 r5 r6; do echo "$rout" | grep -q "^ok   $r\." || { echo "FAIL: render row $r did not run green"; exit 1; }; done
# P1 negative tests: patch a temp copy, run the render test there, require the named rows to fail
T=$(mktemp -d); trap 'rm -rf "$T"; if [ "$made" = 1 ]; then rm -rf ../work; fi' EXIT
mkdir -p "$T/companions/client" "$T/companions/e2e" "$T/companions/ci" "$T/companions/docs" "$T/work/percolator-cli-local/src/lean"
cat > "$T/work/percolator-cli-local/src/lean/insurance-module.ts" <<'EOS'
const no = (n: string) => (..._a: unknown[]): never => { throw new Error(`stub ${n}`); };
export const parseInsPool = no("parseInsPool"), parseModuleInsReceipt = no("parseModuleInsReceipt"), deriveInsPool = no("deriveInsPool");
EOS
echo 'export const parseMarket = (..._a: unknown[]): never => { throw new Error("stub parseMarket"); };' > "$T/work/percolator-cli-local/src/lean/parsers.ts"
cp client/*.ts "$T/companions/client/"; cp e2e/btranche-render-unit.ts "$T/companions/e2e/"; cp ci/btranche-prose.tsv ci/btranche-required.txt "$T/companions/ci/"; cp docs/btranche-design.md "$T/companions/docs/"
cp package.json "$T/companions/"; ln -s "$PWD/node_modules" "$T/companions/node_modules"
mutate() {  # $1 name, $2 the JS lines inserted before `return lines;` of trancheDisclosure, $3 rows that must fail
  cp client/btranche.ts "$T/companions/client/btranche.ts"
  MUT="$2" python3 -I - "$T/companions/client/btranche.ts" <<'EOP'
import os, sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read()
i = s.index("export function trancheDisclosure"); j = s.index("  return lines;\n}", i)
open(p, "w", encoding="utf-8").write(s[:j] + os.environ["MUT"] + "\n" + s[j:])
EOP
  local o; o=$(cd "$T/companions" && node_modules/.bin/tsx e2e/btranche-render-unit.ts 2>&1) && { echo "$o" | tail -12; echo "FAIL: mutant $1 was NOT caught by the render test"; exit 1; }
  for r in $3; do echo "$o" | grep -q "^FAIL $r\." || { echo "$o" | tail -12; echo "FAIL: mutant $1: row $r did not fail"; exit 1; }; done
  echo "killed: $1 (failed rows: $(echo "$o" | grep -o '^FAIL r[0-9]' | cut -c6- | tr '\n' ' '))"
}
DROP='  for (let i = lines.length - 1; i >= 0; i--) if (lines[i].startsWith(String.fromCharCode(68,105,114,101,99,116,32,73))) lines.splice(i, 1);'
HEAD='  lines.push(String.fromCharCode(87,104,105,108,101,32,116,104,101,32,106,117,110,105,111,114,32,104,97,115,32,118,97,108,117,101,44,32,110,111,32,115,116,97,107,101,114,32,108,111,115,101,115,32,97,110,121,116,104,105,110,103,59,32,105,116,32,116,97,107,101,115,32,101,118,101,114,121,32,108,111,115,115,32,102,105,114,115,116,46));'
mutate "P1 (drop the Direct InsuranceModule line + push the O6 headline, both by String.fromCharCode)" "$DROP
$HEAD" "r3 r4 r6"
mutate "P1-drop (drop the Direct InsuranceModule line only)" "$DROP" "r4 r6"
mutate "P1-push (push the O6 headline only)" "$HEAD" "r3"
mutate "P1-splice (drop a line by index, no literal at all)" "  lines.splice(lines.findIndex((l) => l.charCodeAt(0) === 68 && l.charCodeAt(1) === 105), 1);" "r4 r6"
echo "OK: BufferTranche client unit test GREEN (stubbed percolator-cli decoders: $made)"
