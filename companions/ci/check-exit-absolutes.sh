#!/bin/bash
# r15 #3 (deny-by-default): no absolute exit promise in RC text. The user-facing promise is fixed by PROD-022 and is conditional
# ("while the pool is inside its risk window ... In extreme moves you may have to wait, trade peer-to-peer, or use wind-down"), the
# window is two-sided (PROD-020). Text saying an RC position "can always be closed", exits are "never refused", or a theorem
# "proves ... lands" without its capital hypotheses is wrong or wider than what is proved. This fails on such a phrase (also when it
# wraps over two lines) in any RC text file (ci/rc-text-files.sh: code comments, client strings, e2e, docs incl. docs/risk-spec-2.11.md,
# RC logs and claims tables) unless the line is allow-listed in ci/exit-absolutes-allow.txt (`file<TAB>exact substring of the line`).
# Not scanned: Companions/Variants/ (test-only mutant copies, regenerated from Companions/RiskController.lean by make-variants-*.sh in
# CI; the source IS scanned), other products' ci files, and this script / its allow-list / its test.
# Narrow statements stay legal, e.g. "never gated by the RC's own gates" (a fact about the RC's gate, not about Core or the window).
# Usage: ci/check-exit-absolutes.sh   (prints offending lines; exit 1 if any)
set -uo pipefail; cd "$(dirname "$0")/.."
FILES=$(./ci/rc-text-files.sh | grep -v -E '^ci/[^/]*(custody|launcher|ltv|feedrelay|btranche|betagate|tranche)' | grep -v -E '^(Companions/Variants/|ci/(check-exit-absolutes\.sh|exit-absolutes-allow\.txt|test-exit-absolutes\.sh|test-single-source\.sh|check-single-source\.sh))')
printf '%s\n' $FILES | python3 -I -c '
import re, sys
PAT = re.compile(r"always (be )?(closed|exited|closable|exitable)|(can|could|will|must|may|is|are) always (clos|exit|withdraw|land|succe)|always (lands?|succeeds?|honou?red|refund)|never (be )?(refused|blocked|rejected|denied|stuck|trapped|frozen)|exits? (is|are) (always|guaranteed|unconditional)|exits? (is|are) never (?!gated by)|(guaranteed|unconditional)(ly)? (exit|close|closing|withdraw)|exit (is )?(guaranteed|unconditional)|cannot be (refused|blocked|stopped|prevented|frozen|trapped)|no matter what|under ALL (its|the) hypotheses|proves? (that )?[^.]{0,40}lands", re.I)
allow = []
try:
    for l in open("ci/exit-absolutes-allow.txt", encoding="utf-8"):
        l = l.rstrip("\n")
        if l and not l.startswith("#") and "\t" in l: allow.append(tuple(l.split("\t", 1)))
except FileNotFoundError: pass
strip = re.compile(r"^\s*(--|//|\*|/\*+!?-?|\|)?\s*")
n = 0
for f in sys.stdin.read().split():
    try: lines = open(f, encoding="utf-8", errors="replace").read().split("\n")
    except OSError: continue
    seen = set()
    for i, l in enumerate(lines):
        for j, cand in ((i, l), (i, l.rstrip() + " " + strip.sub("", lines[i + 1]) if i + 1 < len(lines) else l)):
            m = PAT.search(cand)
            while m and m.start() >= len(l.rstrip()): m = PAT.search(cand, m.start() + 1)   # the phrase must START on this line
            if not m or i in seen: continue
            if any(af == f and sub in cand for af, sub in allow): continue
            seen.add(i); n += 1; print(f"{f}:{i+1}:{l.strip()[:200]}")
if n:
    print(f"FAIL: {n} absolute exit phrase(s) (PROD-022: scope to the risk window or point to docs/risk-spec-2.11.md)"); sys.exit(1)
print("OK exit-absolutes: 0 absolute exit phrases in RC text")
'
rc=$?
# v8d (PROD-030): the v8c anchor sentences are false once LpWithdraw under open records spends a stored budget (docs/risk-spec-2.11.md "The anchor")
for f in $FILES; do
  if grep -n -i -E "anchor is not stored on chain|every LpWithdraw src 0 that lands is an|planned RC change, not in this ELF|(moves|move) (its|the) lock at every admitted LpWithdraw|an LpWithdraw src 0, a Drain of case 0 / 4, a SetDials σ raise\), which re-arms" "$f" | sed "s#^#$f:#"; then
    echo "FAIL: $f carries a v8c anchor sentence that RC v8d made false (PROD-030)"; rc=1
  fi
done
# v8e (anchor p0): the v8d budget sentences are false once LpWithdraw under open records checks the lock at the stored mark p0
for f in $FILES; do
  if grep -n -i -E "spends (a|the) (stored )?budget|budget stored in the cfg|stores (a|the) (anchor )?code|the stored code is the only anchor state" "$f" | sed "s#^#$f:#"; then
    echo "FAIL: $f carries a v8d anchor-budget sentence that RC v8e made false (docs/risk-spec-2.11.md \"The anchor\")"; rc=1
  fi
done
exit $rc
