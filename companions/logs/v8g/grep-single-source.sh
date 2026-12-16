#!/bin/bash
# Single-source grep (v8g): every RC-scope text surface under companions/ x the window / anchor / promise key words.
# Usage: grep-single-source.sh [companions dir]   (prints "FILE:LINE: text"; classification is in RESULT.md)
cd "${1:-$HOME/leanmig/companions-v8}" || exit 2
FILES=$(git ls-files | grep -v -E '^(e2e/out/|logs/|\.orch)' | grep -E '^(Companions/(RiskController|Variants/Rc)|client/risk|e2e/(v8/|risk-|e2e-risk)|ci/(rc-v8|check-risk|axioms-risk|risk-)|build-risk|make-variants-risk|tests/risk|beta-gate/README|docs/|README)')
KEYS='window|anchor|promise\b|no deposit|re-?anchor|last (open|drain|LANDED)|20%|hlock|hbook|hfees|lowered|lpCovers|EXIT_WINDOW|inside the (text|band|risk)|text holds|PAD_MIN'
for f in $FILES; do grep -n -i -E "$KEYS" "$f" | grep -v -E 'new Promise|Promise<|setTimeout' | sed "s|^|$f:|"; done
