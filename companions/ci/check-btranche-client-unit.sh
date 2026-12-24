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
# r16 (pre-review F1): + probes P2, P3, P5, P6 (ci/btranche_probes.py: the same class, acting only on a real-cluster slot or gate OPEN), caught by the
# render test's input grid and its row r7 (the staker path's minShares / minJunior words against an independent model).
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
# rewritten Core: client/btranche.ts takes the decoders from core2/ (the SDK's lean/src/core2, copied in by e2e/run-rw.sh, not committed). Stubs when it is not there.
C2=core2; if [ ! -e core2/index.ts ]; then C2=$(mktemp -d); mkdir -p core2; echo 'const no = (n: string) => (..._a: unknown[]): never => { throw new Error(`stub ${n}`); };
export const parseInsPool = no("parseInsPool"), parseModuleInsReceipt = no("parseModuleInsReceipt"), deriveInsPool = no("deriveInsPool"), parseMarket = no("parseMarket"), parseDex = no("parseDex");' > "$C2/index.ts"; cp "$C2/index.ts" core2/; trap 'rm -rf core2' EXIT; fi
[ -d node_modules/@solana/web3.js ] || npm ci --ignore-scripts --no-audit --no-fund
out=$(node_modules/.bin/tsx e2e/btranche-client-unit.ts 2>&1) || { echo "$out"; echo "FAIL: btranche client unit test"; exit 1; }
echo "$out" | tail -4
grep -qE "^BTRANCHE CLIENT UNIT: [0-9]+ ok / 0 failed" <<< "$out" || { echo "FAIL: no GREEN summary line"; exit 1; }
for r in u13 u15 u16 u19 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 u40 u41 u42 u43 u44 u45; do grep -q "^ok   $r\." <<< "$out" || { echo "FAIL: row $r did not run green"; exit 1; }; done
rout=$(node_modules/.bin/tsx e2e/btranche-render-unit.ts 2>&1) || { echo "$rout"; echo "FAIL: btranche render unit test"; exit 1; }
echo "$rout" | tail -9 | cut -c1-260
grep -qE "^BTRANCHE RENDER UNIT: 8 ok / 0 failed" <<< "$rout" || { echo "FAIL: no GREEN render summary line (want 8 rows)"; exit 1; }
for r in r0 r3 r4 r5 r6 r7; do grep -q "^ok   $r\." <<< "$rout" || { echo "FAIL: render row $r did not run green"; exit 1; }; done
# P1 negative tests: patch a temp copy, run the render test there, require the named rows to fail
T=$(mktemp -d); [ "$C2" = core2 ] || STUB2=1; trap 'rm -rf "$T"; [ -z "${STUB2:-}" ] || rm -rf core2; if [ "$made" = 1 ]; then rm -rf ../work; fi' EXIT
mkdir -p "$T/companions/client" "$T/companions/e2e" "$T/companions/ci" "$T/companions/docs" "$T/work/percolator-cli-local/src/lean"
cat > "$T/work/percolator-cli-local/src/lean/insurance-module.ts" <<'EOS'
const no = (n: string) => (..._a: unknown[]): never => { throw new Error(`stub ${n}`); };
export const parseInsPool = no("parseInsPool"), parseModuleInsReceipt = no("parseModuleInsReceipt"), deriveInsPool = no("deriveInsPool");
EOS
echo 'export const parseMarket = (..._a: unknown[]): never => { throw new Error("stub parseMarket"); };' > "$T/work/percolator-cli-local/src/lean/parsers.ts"
cp client/*.ts "$T/companions/client/"; cp e2e/btranche-render-unit.ts "$T/companions/e2e/"; cp ci/btranche-prose.tsv ci/btranche-required.txt ci/btranche_probes.py "$T/companions/ci/"; cp docs/btranche-design.md "$T/companions/docs/"
mkdir -p "$T/companions/core2"; cp "$C2"/*.ts "$T/companions/core2/"; cp package.json "$T/companions/"; ln -s "$PWD/node_modules" "$T/companions/node_modules"
mutate() {  # $1 name, $2 the JS lines inserted before `return lines;` of trancheDisclosure, $3 rows that must fail
  cp client/btranche.ts "$T/companions/client/btranche.ts"
  MUT="$2" python3 -I - "$T/companions/client/btranche.ts" <<'EOP'
import os, sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read()
i = s.index("export function trancheDisclosure"); j = s.index("  return lines;\n}", i)
open(p, "w", encoding="utf-8").write(s[:j] + os.environ["MUT"] + "\n" + s[j:])
EOP
  local o; o=$(cd "$T/companions" && node_modules/.bin/tsx e2e/btranche-render-unit.ts 2>&1) && { echo "$o" | tail -12; echo "FAIL: mutant $1 was NOT caught by the render test"; exit 1; }
  for r in $3; do grep -q "^FAIL $r\." <<< "$o" || { echo "$o" | tail -12; echo "FAIL: mutant $1: row $r did not fail"; exit 1; }; done
  echo "killed: $1 (failed rows: $(echo "$o" | grep -o '^FAIL r[0-9]' | cut -c6- | tr '\n' ' '))"
}
DROP='  for (let i = lines.length - 1; i >= 0; i--) if (lines[i].startsWith(String.fromCharCode(68,105,114,101,99,116,32,73))) lines.splice(i, 1);'
HEAD='  lines.push(String.fromCharCode(87,104,105,108,101,32,116,104,101,32,106,117,110,105,111,114,32,104,97,115,32,118,97,108,117,101,44,32,110,111,32,115,116,97,107,101,114,32,108,111,115,101,115,32,97,110,121,116,104,105,110,103,59,32,105,116,32,116,97,107,101,115,32,101,118,101,114,121,32,108,111,115,115,32,102,105,114,115,116,46));'
mutate "P1 (drop the Direct InsuranceModule line + push the O6 headline, both by String.fromCharCode)" "$DROP
$HEAD" "r3 r4 r6"
mutate "P1-drop (drop the Direct InsuranceModule line only)" "$DROP" "r4 r6"
mutate "P1-push (push the O6 headline only)" "$HEAD" "r3"
mutate "P1-splice (drop a line by index, no literal at all)" "  lines.splice(lines.findIndex((l) => l.charCodeAt(0) === 68 && l.charCodeAt(1) === 105), 1);" "r4 r6"
# r16 (pre-review F1): the same class gated on an input the r15 scenarios never used; the grid and r7 must see each (ci/btranche_probes.py)
probe() {  # $1 probe name, $2 rows that must fail
  cp client/btranche.ts "$T/companions/client/btranche.ts"; python3 -I ci/btranche_probes.py apply "$1" "$T/companions/client/btranche.ts"
  local o; o=$(cd "$T/companions" && node_modules/.bin/tsx e2e/btranche-render-unit.ts 2>&1) && { echo "$o" | tail -12; echo "FAIL: probe $1 was NOT caught by the render test"; exit 1; }
  for r in $2; do grep -q "^FAIL $r\." <<< "$o" || { echo "$o" | tail -12; echo "FAIL: probe $1: row $r did not fail"; exit 1; }; done
  echo "killed: $1 (failed rows: $(echo "$o" | grep -o '^FAIL r[0-9]' | cut -c6- | tr '\n' ' '))"
}
probe P2 "r3 r4"   # Direct InsuranceModule line dropped and the r11 headline pushed, on slots above 10^8
probe P3 "r4"      # allowFreeze issuer-powers line dropped when the gate is OPEN
probe P5 "r7"      # minShares 0 on slots above 10^8
probe P6 "r7"      # minJunior 0 on slots above 10^8
# r16e, r16f (councils lean-checklist-buffertranche-r2 and -r3): the rows u31-u42 must be able to fail. A wrong sentence put back into a temp copy of the client or the page, and a
# temp copy of the model (e2e/btranche-sentence-model.ts) that computes an exit or a deposit wrongly, must each turn the named rows red.
cp e2e/btranche-client-unit.ts e2e/btranche-sentence-model.ts e2e/btranche-rw-e2e.ts e2e/btranche-findings11-e2e.ts e2e/btranche-findings13-e2e.ts "$T/companions/e2e/"; cp ci/btranche-sentences.tsv "$T/companions/ci/"
mkdir -p "$T/companions/Companions" "$T/companions/tools/live-svm/tests"; cp Companions/BufferTranche.lean "$T/companions/Companions/"; cp tools/live-svm/tests/btranche_reaped.rs "$T/companions/tools/live-svm/tests/"
unit_neg() {  # $1 name, $2 file, $3 text to replace (once), $4 the wrong text, $5 rows that must fail
  cp client/btranche.ts "$T/companions/client/"; cp docs/btranche-known-limits.md "$T/companions/docs/"; cp e2e/btranche-sentence-model.ts "$T/companions/e2e/"
  A="$3" B="$4" python3 -I - "$T/companions/$2" <<'EOP'
import os, sys
p = sys.argv[1]; s = open(p, encoding="utf-8").read(); a = os.environ["A"]
if s.count(a) != 1: sys.exit(f"unit_neg: {s.count(a)} matches of {a!r}")
open(p, "w", encoding="utf-8").write(s.replace(a, os.environ["B"]))
EOP
  local o; o=$(cd "$T/companions" && node_modules/.bin/tsx e2e/btranche-client-unit.ts 2>&1) && { echo "FAIL: $1 was NOT caught by the client unit test"; exit 1; }
  for r in $5; do grep -q "^FAIL $r\." <<< "$o" || { echo "$o" | tail -12 | cut -c1-300; echo "FAIL: $1: row $r did not fail"; exit 1; }; done
  echo "killed: $1 (failed rows: $(echo "$o" | grep -o '^FAIL u[0-9]*' | cut -c6- | tr '\n' ' '))"
}
M=e2e/btranche-sentence-model.ts
unit_neg "wrong text: a later gain does not raise the payout" client/btranche.ts "The burned shares take no part in what the buffer receives later." "a gain that lands after your request does not raise the payout." "u32 u33 u37"
unit_neg "wrong text: the claim defined by past losses (r3 finding 1)" client/btranche.ts "read them there, do not work them out from past losses and gains." "claim is the senior value plus the part of a senior loss that gains have not restored." "u33 u37 u40"
unit_neg "wrong text: 1081 explained by a past loss (r3 finding 1)" docs/btranche-known-limits.md "above 0 and below the recorded senior claim (\`claim\`)." "above 0 and part of a senior loss is not restored." "u33 u37 u38 u40"
unit_neg "wrong text: the page calls a payout of 0 a refusal" docs/btranche-known-limits.md "**An amount of 0 is not refused:**" "**An amount of 0 is refused:**" "u37 u38"
# the payout check of the app builders (row u41, u42): without it, and with each way of working out the payout wrongly, the rows go red
unit_neg "guard off: a completion that pays 0 is built" client/btranche.ts "if (payout.paid === 0n) throw new Error(payout.debit" "if (false) throw new Error(payout.debit" "u41 u42"
unit_neg "guard off: a junior withdrawal that pays 0 is built" client/btranche.ts "if (payout.paid === 0n) throw new Error(\`juniorWithdraw" "if (false) throw new Error(\`juniorWithdraw" "u41 u42"
unit_neg "guard looks at the ledger amount, not at what the pool pays" client/btranche.ts "if (payout.paid === 0n) throw new Error(payout.debit" "if (payout.debit === 0n) throw new Error(payout.debit" "u41 u42"
unit_neg "guard also refuses a payout of 1 atom" client/btranche.ts "if (payout.paid === 0n) throw new Error(payout.debit" "if (payout.paid <= 1n) throw new Error(payout.debit" "u41 u42"
unit_neg "guard reads the stored books, not the settled ones" client/btranche.ts "const L = settle(s.hasSenior, s.gBps, s.led, liveNavOf(s.imShares, s.buffer, s.totalShares));" "const L = s.led;" "u41"
unit_neg "guard ignores the cap" client/btranche.ts "L.sv, L.claim, t.capVal)[0]" "L.sv, L.claim, 2n ** 64n)[0]" "u41 u42"
# the staker's quote (row u44, u45): without the pool's rounding, or with a wrong one, it shows more shares than the program mints
unit_neg "the quote takes the amount as the credit" client/btranche.ts "credit = b.pool ? creditOf(b.pool, amount) : amount;" "credit = amount;" "u44 u45"
unit_neg "the quote forgets the pool's dead shares at its first deposit" client/btranche.ts "const m = first ? sub0(amount, IM_DEAD_SHARES)" "const m = first ? amount" "u44"
unit_neg "minShares follows the pool's rounding down" client/btranche.ts "const full = shares === 0n ? 0n : reseed ? amount - BT_DEAD_SHARES : seniorMint(ss, L.sv, amount);" "const full = shares;" "u44 u45"
unit_neg "wrong model: a debit of 0 is refused" $M "if (out === 0n) return { paid: 0n, p, ims: 0n };" "if (out === 0n) return { code: 1077 };" "u31 u32 u39"
unit_neg "wrong model: an exit leaves the recorded claim as it was" $M "claim: max(s.claim - cOut, sv) };" "claim: max(s.claim, sv) };" "u39 u40"
unit_neg "wrong model: the live value rounds up" $M "(p.r * p.B) / p.T);" "(p.r * p.B + p.T - 1n) / p.T);" "u34"
unit_neg "wrong model: a ticket never expires" $M "if (now > t.unlock + W) return no(1080);" "" "u36 u39"
unit_neg "wrong model: a usable release blocks no deposit" $M "if (d.jPending > 0n && d.usable) return no(1086);" "" "u35"
echo "OK: BufferTranche client unit test GREEN (stubbed percolator-cli decoders: $made)"
