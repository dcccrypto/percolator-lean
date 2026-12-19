#!/bin/bash
# Deny-by-default claims check for the LongTailVault text (PROD-019 / PROD-025, lane ltv-rcv8). Holders' covered exits are NOT ungated and
# not guaranteed: gate 0 (the RC's records gate) protects them only as far as the RC's own gate reaches (RC v8: inside its risk window,
# R30h; RC v3: one mark only; the LTV root must name RC v8+, R30i). The canonical statement is docs/ltv-spec.md. This fails on an absolute
# exit / withdraw / close phrase in the LTV Lean comments and client/ltv.ts (also across a line wrap) unless the line is allow-listed in
# ci/ltv-claims-allow.txt (`file<TAB>exact substring`). It also fails on a spec cite that points outside the repo.
# Scanned: Companions/LongTailVault.lean, client/ltv.ts (LTV_CLAIMS_FILES overrides the list, for ci/test-ltv-claims.sh).
# Not scanned: docs/ltv-spec.md (it quotes the old sentences to refute them), e2e/, logs/.
# Usage: ci/check-ltv-claims.sh   (prints offending lines; exit 1 if any)
set -uo pipefail; cd "$(dirname "$0")/.."
FILES=${LTV_CLAIMS_FILES:-"Companions/LongTailVault.lean client/ltv.ts"}
printf '%s\n' $FILES | python3 -I -c '
import re, sys
PAT = re.compile(r"always (be )?(closed|exited|closable|exitable)|(can|could|will|must|may|is|are) always (clos|exit|withdraw|land|succe)|always (lands?|succeeds?|honou?red|refund)|never (be )?(refused|blocked|rejected|denied|stuck|trapped|frozen)|exits? (is|are) (always|guaranteed|unconditional)|exits? (is|are) never|(guaranteed|unconditional)(ly)? (exit|close|closing|withdraw)|exit (is )?(guaranteed|unconditional)|cannot be (refused|blocked|stopped|prevented|frozen|trapped)|no matter what|ungated|not gated|(covered|full) (exit|close)s? (always|never|stay|lands?\b)|refuses opens, not exits|protects? (the )?(RC )?holders|proves? (that )?[^.]{0,40}lands", re.I)
CITE = re.compile(r"risk-v22\.md|orch-lab|kb/lean|\bspec §|\(spec R\d|\bspec R\d")
allow = []
try:
    for l in open("ci/ltv-claims-allow.txt", encoding="utf-8"):
        l = l.rstrip("\n")
        if l and not l.startswith("#") and "\t" in l: allow.append(tuple(l.split("\t", 1)))
except FileNotFoundError: pass
strip = re.compile(r"^\s*(--|//|\*|/\*+!?-?|\|)?\s*")
n = 0
for f in sys.stdin.read().split():
    try: lines = open(f, encoding="utf-8", errors="replace").read().split("\n")
    except OSError: print(f"FAIL: cannot read {f}"); n += 1; continue
    seen = set()
    for i, l in enumerate(lines):
        nxt = l.rstrip() + " " + strip.sub("", lines[i + 1]) if i + 1 < len(lines) else l
        hit = None
        for cand in (l, nxt):
            m = PAT.search(cand)
            while m and m.start() >= len(l.rstrip()): m = PAT.search(cand, m.start() + 1)   # the phrase must START on this line
            if m: hit = cand; break
        if not hit and CITE.search(l): hit = l
        if not hit or i in seen: continue
        if any(af == f and sub in hit for af, sub in allow): continue
        seen.add(i); n += 1; print(f"{f}:{i+1}:{l.strip()[:200]}")
if n:
    print(f"FAIL: {n} absolute exit phrase(s) or off-repo spec cite(s) (scope to docs/ltv-spec.md section 3, cite docs/ltv-spec.md)"); sys.exit(1)
print("OK ltv-claims: 0 absolute exit phrases, 0 off-repo spec cites")
'
rc=$?
# v7 (council lean-ltv-r6 veto A2): the spec must not carry the refuted v6 sentence "a second withdrawal cannot re-anchor: it admits 0" (false on RC v8c: the down-walk, row RW)
SPEC=${LTV_SPEC_FILE:-docs/ltv-spec.md}
if grep -n -i -E "second withdrawal (cannot|can not|can't) re-?anchor|second withdrawal[^.|]{0,30}admits 0" "$SPEC"; then
  echo "FAIL: $SPEC carries the refuted ratchet sentence (v7: creator withdrawals are refused while records are open, R30h)"; rc=1
fi
# v7 pre-review (PREREVIEW-ltv, PROD-029): sentences that were false for v7 must not come back in the spec (a lock "no LTV-only design removes", escapes "top-up, a falling mark" for 1128, the lock "before every
# other check", holders' outside-window refusals "applies to the RC's own LPs only", a "resolution price" / holders bearing a stale mark at RESOLVED, "does not read RC internals", "past byte 200").
if grep -n -i -E "no LTV-only design removes|escapes: top-up, a falling mark|before every other check|applies to the RC's own LPs only|settle at the resolution price|holders of a resolved market bear|does not read RC internals|does not read past byte 200|stock rebuild reproduces|attacker pays RC spread [+] utilisation fee INTO the vault|RESOLVED and TOMBSTONED: the LTV lock is released" "$SPEC"; then
  echo "FAIL: $SPEC carries a sentence the v7 pre-review found false"; rc=1
fi
# v7 LOW-1 (joint with RC v8d): the closed-market sentences of r7 are false once a closed bound market is read as RESOLVED (section 1, R30k)
if grep -n -i -E "creator should withdraw before the market is closed|afterwards the RC and the LTV cannot withdraw|RC / Core level item, not an LTV change|an RC LP not behind this LTV is affected the same way" "$SPEC"; then
  echo "FAIL: $SPEC carries a closed-market sentence that v8d made false (LOW-1, R30k)"; rc=1
fi
# RC v8d (PROD-030): the RC no longer moves its lock at every admitted LpWithdraw under open records; the v8c sentences must not come back (R30h, section 1)
if grep -n -i -E "RC still moves its lock at every admitted LpWithdraw|the down-walk applies to it|non-moving anchor \(needs RC v8d\)|the anchor is not stored on chain" "$SPEC"; then
  echo "FAIL: $SPEC carries an RC v8c anchor sentence that RC v8d made false (PROD-030)"; rc=1
fi
# the same for the code comments and the client: no "$1 frees $1" advice (a top-up does not release 1128), no 200-byte read claim, no live exit-lane claim (the lane is off since v6).
CODE=${LTV_CLAIMS_FILES:-"Companions/LongTailVault.lean client/ltv.ts"}
if grep -n -i -E 'each [$]1 added frees|frees [$]1 per|fields the LTV reads end at byte 200|Seniors exit on the RC.s exit lane when the vault.s cfg says|What a senior exit on the RC.s EXIT LANE can take right now|RC v2/v3: none|only .requireRcRecordsClosed. \(v7\) has run' $CODE; then
  echo "FAIL: code / client text carries a sentence the v7 pre-review found false"; rc=1
fi
exit $rc
