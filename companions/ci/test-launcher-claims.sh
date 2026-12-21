#!/bin/bash
# Negative tests for ci/launcher_claims.py (lane lean-launcher-fix14): each case injects one defect into a copy of the tree and the
# check must FAIL with the expected message; the unmodified copy must pass. Run by ci/check-launcher-claims.sh.
set -uo pipefail
cd "$(dirname "$0")/.."
export PIN_DIR="${PIN_DIR:-$(python3 -I -c 'import json,os
for p in json.load(open("lake-manifest.json"))["packages"]:
    if "percolator-lean" in p["name"]: print(os.path.realpath(p.get("dir") or ".lake/packages/percolator-lean"))')}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
copy() { rm -rf "$T/w"; mkdir -p "$T/w"; git ls-files -z -- 'Companions/*.lean' ':!Companions/Variants' client 'e2e/out/launcher-*.txt' 'e2e/*.ts' 'e2e/*.sh' ci docs \
  | xargs -0 -I{} sh -c 'mkdir -p "$1/$(dirname "{}")" && cp "{}" "$1/{}"' _ "$T/w"; cp ci/launcher_claims.py "$T/w/ci/"; cp ci/launcher-claims.tsv "$T/w/ci/"; }
fails=0
run() { # $1 name, $2 expected regex, $3 python edit (in the copy; variables: L = Launcher.lean text, C = client text)
  copy; ( cd "$T/w" && python3 -I -c "
L=open('Companions/Launcher.lean').read(); C=open('client/launcher.ts').read()
$3
open('Companions/Launcher.lean','w').write(L); open('client/launcher.ts','w').write(C)" ) || { echo "ERROR edit $1"; fails=$((fails+1)); return; }
  out=$(cd "$T/w" && python3 -I ci/launcher_claims.py check 2>&1); rc=$?
  if [ $rc != 0 ] && echo "$out" | grep -qE "$2"; then echo "refused     $1 [$(echo "$out" | grep -m1 -E "$2" | cut -c1-120)]"
  else echo "NOT REFUSED $1 (rc $rc)"; echo "$out" | grep FAIL | head -3; fails=$((fails+1)); fi; }
copy; (cd "$T/w" && python3 -I ci/launcher_claims.py check > /dev/null 2>&1) && echo "passes      unmodified copy" || { echo "ERROR unmodified copy fails"; fails=$((fails+1)); }
run header-word     "header uses always" "L=L.replace('Market launcher and trade-fee splitter: a companion program', 'Market launcher and trade-fee splitter (always atomic): a companion program',1)"
run free-comment    "free prose outside the header" "L=L.replace('/-- Op 9 (\`UnverifyMark\`). -/', '-- Op 9 strips a stale mark.\n/-- Op 9 (\`UnverifyMark\`). -/',1)"
run trailing-prose  "free prose outside the header" "L=L.replace('def protocolBps       : UInt64 := 200  -- u64', 'def protocolBps       : UInt64 := 200  -- u64, the protocol share',1)"
run op-docstring    "docstring of handleUnverifyMark is not" "L=L.replace('/-- Op 9 (\`UnverifyMark\`). -/', '/-- Op 9 (\`UnverifyMark\`): strips a stale mark. -/',1)"
run client-word     "client/launcher.ts:[0-9]+: property word" "C=C.replace(' * Claims: see the header', ' * ours is never true for a foreign market. Claims: see the header',1)"
run reason-word     "client string \(always" "C=C.replace('\"record.verified is not 1 or 2\"', '\"record.verified is always 0\"',1)"
run reason-advice   "client string \(.*send" "C=C.replace('return no(why, true, true);', 'return no(\`\${why}: send unverifyMark\`, true, true);',1)"
run reason-outcome  "client string \(.*in effect" "C=C.replace('is not a live Pyth entry of the registry\`', 'is not a live Pyth entry of the registry: unverified in effect\`',1)"
run reason-2words   "client string \(never" "C=C.replace('\"bad exponent\"', '\"never exponent\"',1)"
run throw-word      "client string \(at most" "C=C.replace('\"initLauncher: feedOwners length above 3\"', '\"initLauncher: at most 3 feed owners\"',1)"
run client-theorem  "THEOREM label in client prose" "C=C.replace(' * Claims: see the header', ' * See THEOREM 41b. Claims: see the header',1)"
run model-tag-gone  "docstring of op9_identity_strips is not its label" "import re; L=re.sub(r'(THEOREM 40a \(\`op9_identity_strips\`\)), MODEL-LEVEL[^.]*\.', r'\1.', L, count=1)"
run model-tag-false "docstring of activate_checks_live is not its label" "L=L.replace('/-- THEOREM 23 (\`activate_checks_live\`). -/', '/-- THEOREM 23 (\`activate_checks_live\`), MODEL-LEVEL. -/',1)"
run client-model    "names MODEL-LEVEL theorem op9_identity_strips without MODEL-LEVEL" "C=C.replace(' * Claims: see the header', ' * See op9_identity_strips. Claims: see the header',1)"
run repo-line-cite  "line cite .* into this repo" "L=L.replace('Market launcher and trade-fee splitter: a companion program', 'Market launcher and trade-fee splitter (FeedRelay.lean:2689): a companion program',1)"
run pin-range       "outside SimpleOps.lean" "L=L.replace('Core/SimpleOps.lean:137', 'Core/SimpleOps.lean:99999',1)"
run missing-path    "cited path logs/build-r99.log is not in the tree" "L=L.replace('Market launcher and trade-fee splitter: a companion program', 'Market launcher and trade-fee splitter (logs/build-r99.log): a companion program',1)"
run bad-row         "f12:Z9: no row Z9" "C=C.replace('f12:X5.', 'f12:X5 f12:Z9.',1)"
run section-word    "section title uses always" "L=L.replace('/-! ## Instructions -/', '/-! ## Instructions always -/',1)"
run section-prose   "free prose outside the header" "L=L.replace('/-! ## Instructions -/', '/-! ## Instructions: each handler refuses -/',1)"
run launcher-name   "Launcher name .relayRead. is not declared" "C=C.replace('// v10 r9: Launcher.lean \`relayReadInto\`', '// v10 r9: Launcher \`relayRead\`',1)"
run launcher-name-poss "Launcher name .legRead. is not declared" "C=C.replace('the client copy of Launcher.lean \`legReadInto\`', 'the client copy of Launcher\'s \`legRead\`',1)"
run launcher-name-call "Launcher name .legRead. is not declared" "C=C.replace('the client copy of Launcher.lean \`legReadInto\`', 'the client copy of Launcher.lean \`legRead()\`',1)"
run launcher-name-curly "Launcher name .legRead. is not declared" "C=C.replace('the client copy of Launcher.lean \`legReadInto\`', 'the client copy of Launcher\u2019s \`legRead\`',1)"
run stale-tsv       "launcher-claims.tsv differs" "L=L.replace('Market launcher and trade-fee splitter: a companion program', 'Market launcher and trade-fee splitter program: a companion program',1)"
echo "launcher claim check negative tests: $fails failures"; [ $fails = 0 ]
