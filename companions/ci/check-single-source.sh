#!/bin/bash
# v8g single-source check (council lean-risk-r14): the risk-window / anchor guarantee has ONE statement, docs/risk-spec-2.11.md.
# Every other RC text (code comments, client strings, e2e headers / labels / printed strings, scripts) must not restate it.
# Fails on a hit of a restatement phrase outside docs/risk-spec-2.11.md. The only allowed restatement is EXIT_WINDOW_TEXT (user text).
# Usage: ci/check-single-source.sh        (prints the offending lines; exit 1 if any)
set -uo pipefail; cd "$(dirname "$0")/.."
FILES=$(git ls-files | grep -v -E '^(e2e/out/|logs/|\.orch|docs/risk-spec-2\.11\.md$|ci/check-single-source\.sh$)' | grep -E '^(Companions/(RiskController|Variants/Rc)|client/risk|e2e/(v8/|risk-|e2e-risk)|ci/|build-risk|make-variants-risk|tests/risk|beta-gate/README|docs/|README)')
# restatement phrases: a promise ("no deposit" claim, "text holds", 20%/20%), an anchor definition ("anchors the window", "re-anchored", "window at the last"),
# "EVERY hypothesis", "all of the above", and a binder status ("NOT checked by the runtime", "not checked here").
PAT='anchors the window|re-?anchored|text holds|text.s 20%|text promises|promises only|EVERY hypothes|ALL (of )?(the )?hypothes|conjunction of ALL|NOT checked by the runtime|runtime does not ensure|DEFINED in (the )?spec|window at the last|lands with no deposit when|no-gift window|guaranteed .*window|inside the window'
n=0; for f in $FILES; do while IFS= read -r l; do echo "$f:$l"; n=$((n+1)); done < <(grep -n -i -E "$PAT" "$f" | grep -v "EXIT_WINDOW_TEXT ="); done
[ $n = 0 ] && echo "OK single-source: 0 restatements outside docs/risk-spec-2.11.md" || { echo "FAIL: $n restatement(s)"; exit 1; }
