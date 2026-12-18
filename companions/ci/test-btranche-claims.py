#!/usr/bin/env python3
"""Negative tests of ci/btranche_claims.py (lane beta/bt-text). Each defect must be REFUSED, each good text must pass.
1. SENTENCES: the r10 / r16 sentences, exact strings of `git show 45b968ac:companions/...` (the council-judged head), and rewordings of
   them with synonyms, must be flagged; pointer and hedged texts must not be.
2. FILES: a defect injected into a copy of the real files must make `check` fail: an absolute sentence in the Lean header, in a client
   comment, in a client string and in the design doc; an unknown id; an id whose theorem or row does not exist; an unused id; a missing or
   duplicated canonical block; a line cite."""
import os, re, shutil, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK = os.path.join(ROOT, "ci", "btranche_claims.py")
fails = []
def selftest(text, root=ROOT):
    return subprocess.run([sys.executable, "-I", os.path.join(root, "ci", "btranche_claims.py"), "selftest", "x", text],
                          capture_output=True, text=True, cwd=root).returncode   # 1 = flagged
def want(flagged, name, text):
    got = selftest(text)
    if (got == 1) != flagged: fails.append(f"{name}: expected {'FLAGGED' if flagged else 'pass'}, got {'FLAGGED' if got == 1 else 'pass'}: {text[:90]}")

# ---- 1. sentences that must be flagged (exact strings from 45b968ac) ----
BAD = {
 "r10#1 complete list":  "What can still refuse it (a complete list from the exit path `exitIm` and the token transfer; each is a refusal or revert, none moves value):",
 "r10#1 not lost":       "What is not lost in any of X1-X3: no staker value moves; the refusal leaves the books and the receipt as they were.",
 "r10#3 design 74":      "`0` live (default): staker exits complete after the delay whatever the market does.",
 "r10#3 design 75":      "`1` strict: staker exits also complete only when the market is final or flat (1089).",
 "r10#3 design 232":     "Outside that window a release cannot land at all.",
 "r10#3 header 51":      "Core reaches `final` only through WINDDOWN, and WINDDOWN starts only when the oracle goes stale (permissionless `StartWindDown`) or a charge empties the buffer",
 "r10#3 design 170":     "With no staker the junior protects nobody; a later staker deposits against the junior it can see",
 "r10#3 design 223":     "on any market that is not FINAL, every release, real stakers or not, takes only `amount <= jPending` from a notice that has matured and not expired",
 "r10#4 7.1 FINAL":      "FINAL (RESOLVED, or no longer the pool's live Core market; `GATE_FINAL`): any `amount <= jv`, at once.",
 "r10#5 client 311-312": "A notice, once posted, can be used only from ${2n * D + 2n * W} slots after the notice (so you can request your exit at any of the ${D + W} slots after it and still have your whole exit window first)",
 "r10#5 client 13":      "(JUNIOR-RELEASE) and section 8.1 (EXIT-LIVENESS); this file restates none of them.",
}
# ---- synonym rewordings (no word of the r10 sentences) ----
SYN = {
 "syn r9 absolute":   "Every staker exit completes after the delay, whatever the market does.",
 "syn regardless":    "Stakers can leave after the delay regardless of the market state.",
 "syn no matter":     "No matter what the oracle does, a staker exit goes through.",
 "syn guaranteed":    "Exit payouts are guaranteed once the delay has passed.",
 "syn always":        "A staker can always withdraw after the delay.",
 "syn impossible":    "A release outside the window is impossible.",
 "syn nothing":       "Nothing can stop a payout after the ticket matures.",
 "syn every":         "Every withdrawal pays the full value.",
 "syn cannot freeze": "The issuer cannot freeze the payout.",
 "syn complete list": "These refusals are the complete list of what can block an exit.",
 "syn instant":       "The creator's release is instant on a final market.",
 "syn unconditional": "Exits are unconditional.",
 "syn winddown":      "WINDDOWN starts only on a stale oracle.",
 "syn irrespective":  "Irrespective of open positions, the staker's exit pays out.",
}
for k, t in {**BAD, **SYN}.items(): want(True, "FLAGGED:" + k, t)
# ---- texts that must pass ----
GOOD = {
 "pointer":        "What can still refuse a completion is written in ONE place: docs/btranche-design.md section 8.1 (EXIT-LIVENESS).",
 "refusal list":   "A completion can be refused or reverted; the refusals and the issuer powers are listed in section 8.1.",
 "no promise":     "This text makes no promise about exits.",
 "id backed":      "A ticket may complete only in [r + D, r + D + W] [CL-ticket-window].",
 "plain":          "The creator can release the junior as JUNIOR-RELEASE in section 7.1 says.",
}
for k, t in GOOD.items(): want(False, "PASS:" + k, t)
# an id that is not in the table does not rescue a sentence
want(True, "unknown id", "A staker can always withdraw after the delay [CL-no-such-id].")

# ---- 2. defects injected into a copy of the real files ----
FILES = ["Companions/BufferTranche.lean", "Companions/BufferTrancheVerify.lean", "Companions/BufferTrancheRefine.lean", "client/btranche.ts",
         "docs/btranche-design.md", "ci/btranche_claims.py", "e2e/btranche-client-unit.ts"]
def tree():
    d = tempfile.mkdtemp(prefix="btclaims-")
    for f in FILES:
        os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True); shutil.copy(os.path.join(ROOT, f), os.path.join(d, f))
    return d
def run(d): return subprocess.run([sys.executable, "-I", os.path.join(d, "ci", "btranche_claims.py"), "check"], capture_output=True, text=True, cwd=d)
NMUT = [0]
def mutate(name, f, fn, expect=None):
    NMUT[0] += 1
    d = tree()
    try:
        p = os.path.join(d, f); s = open(p).read(); s2 = fn(s)
        if s2 == s: fails.append(f"{name}: the mutation changed nothing"); return
        open(p, "w").write(s2); r = run(d)
        if r.returncode == 0: fails.append(f"{name}: check PASSED on the defect")
        elif expect and expect not in r.stdout: fails.append(f"{name}: failed, but not for {expect!r}: {r.stdout[-200:]}")
    finally: shutil.rmtree(d)
d = tree()
try:
    r = run(d)
    if r.returncode != 0: fails.append("baseline: the real files do not pass: " + r.stdout[-300:])
finally: shutil.rmtree(d)
BAD_LINE = "Exits always complete after the delay whatever the market does."
mutate("lean header absolute", "Companions/BufferTranche.lean", lambda s: s.replace("  Waterfall (the creator's first loss):", "  " + BAD_LINE + "\n\n  Waterfall (the creator's first loss):", 1), "no allow-list id")
mutate("lean docstring absolute", "Companions/BufferTrancheVerify.lean", lambda s: s.replace("/--", "/-- " + BAD_LINE + "\n", 1), "no allow-list id")
mutate("client comment absolute", "client/btranche.ts", lambda s: s.replace("/** v5: CompleteExit reads no market gate", "/** " + BAD_LINE + " v5: CompleteExit reads no market gate", 1), "no allow-list id")
mutate("client string absolute", "client/btranche.ts", lambda s: s.replace("`Residual (inherited", "`A staker can always withdraw after the delay. Residual (inherited", 1), "no allow-list id")
mutate("design doc absolute", "docs/btranche-design.md", lambda s: s.replace("## 1. What keeps failing", BAD_LINE + "\n\n## 1. What keeps failing", 1), "no allow-list id")
mutate("allow id not in table", "docs/btranche-design.md", lambda s: s.replace("## 1. What keeps failing", BAD_LINE.replace(".", " [CL-nope].") + "\n\n## 1. What keeps failing", 1), "not in the allow-list table")
mutate("allow row: theorem missing", "docs/btranche-design.md", lambda s: s.replace("theorem `settle_conserves`", "theorem `settle_conserves_gone`"), "not found")
mutate("allow row: test row missing", "docs/btranche-design.md", lambda s: s.replace("`u5.no-notice-terms`", "`u5.gone`"), "not in")
mutate("allow row unused", "docs/btranche-design.md", lambda s: s.replace("<!-- claims:end -->", "| CL-unused | theorem `settle_conserves` | x |\n<!-- claims:end -->"), "used by no sentence")
mutate("canonical block missing", "docs/btranche-design.md", lambda s: s.replace("<!-- canon:begin EXIT-LIVENESS -->", "").replace("<!-- canon:end EXIT-LIVENESS -->", ""), "appears 0 times")
mutate("canonical block duplicated", "docs/btranche-design.md", lambda s: s + "\n<!-- canon:begin EXIT-LIVENESS -->\nx\n<!-- canon:end EXIT-LIVENESS -->\n", "appears 2 times")
mutate("line cite", "docs/btranche-design.md", lambda s: s.replace("## 1. What keeps failing", "See BufferTranche.lean:1409.\n\n## 1. What keeps failing", 1), "line cite")
mutate("id removed from the client line", "client/btranche.ts", lambda s: s.replace(" // {{CL-locked}} {{CL-junior-first}}", ""), "no allow-list id")
# an id on a client line must not rescue a sentence it is not true for: the id must be in the table
mutate("client line id not in table", "client/btranche.ts", lambda s: s.replace("{{CL-locked}}", "{{CL-made-up}}"), "not in the allow-list table")
print("\n".join(fails) if fails else f"OK: {len(BAD) + len(SYN)} flagged sentences, {len(GOOD) + 1} passing sentences, {NMUT[0]} file defects refused")
sys.exit(1 if fails else 0)
