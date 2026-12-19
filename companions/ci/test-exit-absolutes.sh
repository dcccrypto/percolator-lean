#!/bin/bash
# Negative tests for ci/check-exit-absolutes.sh and the widened ci/check-single-source.sh (r15 #2/#3): each case builds a throwaway
# git repo holding the real scripts plus one planted file, and asserts the verdict. Usage: ci/test-exit-absolutes.sh
set -uo pipefail; cd "$(dirname "$0")/.."; SRC=$PWD; fails=0; n=0
mk() { T=$(mktemp -d); mkdir -p $T/ci; cp $SRC/ci/rc-text-files.sh $SRC/ci/check-exit-absolutes.sh $SRC/ci/check-single-source.sh $T/ci/; : > $T/ci/exit-absolutes-allow.txt
  mkdir -p "$T/$(dirname "$1")"; printf '%b' "$2" > "$T/$1"; (cd $T && git init -q . && git add -A >/dev/null 2>&1); }
expect() { # name want(0|1) check file content
  n=$((n+1)); mk "$4" "$5"; (cd $T && ./ci/$3 > out.txt 2>&1); rc=$?
  if [ $rc = $2 ]; then echo "ok   $1 ($3 -> $rc)"; else echo "FAIL $1 ($3 -> $rc, want $2)"; sed 's/^/     /' $T/out.txt | head -5; fails=$((fails+1)); fi; rm -rf $T; }
A=check-exit-absolutes.sh; S=check-single-source.sh
expect "lean comment: can always be closed"            1 $A Companions/RiskController.lean '-- an RC-opened position can always be closed\n'
expect "lean comment: exits are never refused"          1 $A Companions/RiskController.lean '-- and exits are never refused.\n'
expect "heading: exits never refused"                   1 $A Companions/RiskController.lean '/-! ### LP-side bound with exits never refused\n'
expect "wrapped over two lines: under ALL its\\nhypotheses" 1 $A Companions/RiskControllerCapitalV8.lean '/-- holds buys is X under ALL its\n    hypotheses. -/\n'
expect "theorem docstring: proves lands"                1 $A Companions/RiskControllerV8Link.lean 'the route `ExitV8.solo_exit_v8` proves lands. -/\n'
expect "client string: guaranteed exit"                 1 $A client/risk-exit.ts 'const t = "Your guaranteed exit, always.";\n'
expect "client string: you can always close"            1 $A client/risk-exit.ts 'const t = "you can always close your position";\n'
expect "e2e header: exits are never refused"            1 $A e2e/risk-exits-e2e.ts ' * exits are never refused\n'
expect "doc: cannot be blocked"                         1 $A docs/risk-notes.md 'An exit cannot be blocked.\n'
expect "RC claims table under logs/"                    1 $A logs/risk-CLAIMS.tsv 'C1\tevery exit always lands\n'
expect "narrow, true wording passes"                    0 $A Companions/RiskController.lean '-- a pure covered exit is never gated by the RC (v2.2 Kani t3); window: docs/risk-spec-2.11.md\n'
expect "PROD-022 wording passes"                        0 $A client/risk-exit.ts 'const t = "While the pool is inside its risk window you can close your whole position. In extreme moves you may have to wait";\n'
expect "mutant copies under Variants/ are not scanned"  0 $A Companions/Variants/Rc8X.lean '-- can always be closed\n'
expect "other product (custody) is not scanned"         0 $A ci/test-custody-claims.py 'Close always lands\n'
n=$((n+1)); mk Companions/RiskController.lean '-- exits are never refused (spec line)\n'; printf 'Companions/RiskController.lean\texits are never refused (spec line)\n' > $T/ci/exit-absolutes-allow.txt
(cd $T && ./ci/$A > out.txt 2>&1); rc=$?; [ $rc = 0 ] && echo "ok   allow-listed line passes ($A -> 0)" || { echo "FAIL allow-list ($rc)"; fails=$((fails+1)); }; rm -rf $T
# single-source: the claims table under logs/ is in scope (r15 #2), plain lines elsewhere stay out of the way
expect "single-source: RC CLAIMS under logs/ restates it" 1 $S logs/risk-CLAIMS.tsv 'C16\tthe window anchors the window at the last lock\n'
expect "single-source: claims-risk.tsv at top level"     1 $S claims-risk.tsv 'C1\truntime does not ensure hlock\n'
expect "single-source: clean claims table passes"        0 $S logs/risk-CLAIMS.tsv 'C1\tsee docs/risk-spec-2.11.md\n'
expect "single-source: restatement in client/risk.ts"    1 $S client/risk.ts '// the text holds when ...\n'
# v8d (PROD-030): v8c anchor sentences are refused in RC text
expect "v8d: anchor not stored on chain"                 1 $A docs/risk-spec-2.11.md 'The anchor is not stored on chain; emitting it is queued.\n'
expect "v8d: every LpWithdraw is an anchor"              1 $A docs/risk-spec-2.11.md 'Every LpWithdraw src 0 that lands is an\nanchor.\n'
expect "v8e: v8d budget wording refused"               1 $A docs/risk-spec-2.11.md 'An LpWithdraw src 0 under open records spends the stored budget.\n'
expect "v8e: v8d code sentence refused"                1 $A docs/risk-spec-2.11.md 'The stored code is the only anchor state on chain.\n'
expect "v8e: p0 wording passes"                        0 $A docs/risk-spec-2.11.md 'An LpWithdraw src 0 under open records keeps the lock at the stored mark p0.\n'
echo "$n cases, $fails failed"; [ $fails = 0 ]
