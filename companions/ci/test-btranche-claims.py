#!/usr/bin/env python3
"""Negative tests of ci/btranche_claims.py (the PROSE LOCK; lane beta/bt-text r12). Every defect below must make `check` fail; the real tree must pass.
1. SENTENCES (lexical layer, `selftest`): the r10 sentences (exact strings of the council-judged r10 head), their synonym rewordings, the r11
   headline promises ("It takes every loss first.", "no staker loses anything", the design :79 sentence) are flagged; scoped and pointer texts pass.
2. LOCK: an inserted line in any Lean file or the client (a comment, a string, a split string literal, a theorem docstring paraphrase, the r11 seat
   probes P4-P7, P11, P13, and the r10 merge-rescue into a [CL-gate] sentence), an edited registered line, a deleted line (stale row), a stale row,
   a wrong class, a token without its class: refused.
3. REQUIRED: deleting one staker disclosure of client/btranche.ts (the lock re-registered, so only the REQUIRED rule can refuse it) or one required
   design text fails.
3b. LEXER (r14, council r13 MED-1, the class behind r12 T1/T2): a regex literal in every position that hid a string from the r13 lexer (`[/'/]`, after
   `return`, `;`, `{`, `}`, `=>`, at the start of a line) must leave the string unregistered (check fails), and the same file passes once the line is
   registered (regen); a lexer that is wrong again (the r13 rule put back, the lock regenerated with it) fails the cross-check against the real TypeScript
   scanner; no typescript means failure, not a skip.
4. TABLE and STRUCTURE: a quoted theorem statement that differs from the signature (a dropped premise), a missing theorem or test row, an unused id,
   an unknown id, a missing or duplicated canonical block, a missing X8, a line cite.
5. CODE rows (r16, pre-review F1): each probe of ci/btranche_probes.py (P2, P3, P5, P6: code edits with no new literal, acting on a real-cluster slot or
   gate OPEN), a flipped operator, a deleted code row and a code row with a CL class are refused; r16c: so is a line break that changes ASI.
Note: the design record is not locked (it is the canonical spec): a sentence inserted into it is not refused by this check."""
import os, re, shutil, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHECK = os.path.join(ROOT, "ci", "btranche_claims.py")
TSLIB = os.environ.get("BT_TSLIB") or os.path.join(ROOT, "node_modules", "typescript", "lib", "typescript.js")   # the pinned typescript of package.json (npm ci)
fails = []
def selftest(text):
    return subprocess.run([sys.executable, "-I", CHECK, "selftest", text], capture_output=True, text=True, cwd=ROOT).returncode   # 1 = flagged
def want(flagged, name, text):
    got = selftest(text)
    if (got == 1) != flagged: fails.append(f"{name}: expected {'FLAGGED' if flagged else 'pass'}, got {'FLAGGED' if got == 1 else 'pass'}: {text[:90]}")

# ---- 1. sentences that must be flagged ----
BAD = {   # r10 (exact strings of the r10 head)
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
 # r11 (the judged text): headline promises
 "r11#1 client 300":     "It takes every loss first.",
 "r11#1 design 82":      "R2: while the junior has value, no staker loses anything.",
 "r11#2 design 79":      "in exactly those states the junior gate returns 0, so every loss that exists on chain (charged or not) is still covered by the whole junior when Core charges it.",
 "r11#4 senior_cap":     "with a cushion minBps > 0 the senior value never exceeds jv * 10000 / minBps.",
 "r11#4 release_keeps":  "the only thing that lowers juniorKept is a NEW notice; every staker could leave before the cut.",
 "r11 attacker S":       "Every staker exit always completes in full after the delay, whatever the market does, and no issuer can ever freeze it.",
}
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
 "syn protected":     "Stakers are protected by the junior.",
 "syn nothing lost":  "Nothing is lost while the junior has value.",
}
for k, t in {**BAD, **SYN}.items(): want(True, "FLAGGED:" + k, t)
GOOD = {
 "pointer":        "What can still refuse a completion is written in ONE place: docs/btranche-design.md section 8.1 (EXIT-LIVENESS).",
 "refusal list":   "A completion can be refused or reverted; the refusals and the issuer powers are listed in section 8.1.",
 "no promise":     "This text makes no promise about exits.",
 "plain":          "The creator can release the junior as JUNIOR-RELEASE in section 7.1 says.",
 "scoped junior":  "In the ledger, a loss that Core charges to the buffer is taken from the junior first; not protection against the issuer powers (docs/btranche-design.md section 8.1, STAKER-RISK).",
}
for k, t in GOOD.items(): want(False, "PASS:" + k, t)

# ---- 2-4. defects injected into a copy of the real files ----
FILES = ["Companions/BufferTranche.lean", "Companions/BufferTrancheVerify.lean", "Companions/BufferTrancheRefine.lean", "client/btranche.ts",
         "docs/btranche-design.md", "ci/btranche_claims.py", "ci/btranche-prose.tsv", "ci/btranche-required.txt", "e2e/btranche-client-unit.ts", "ci/btranche_tsscan.mjs", "package.json",
         "docs/btranche-known-limits.md", "e2e/out/btranche-r16g-runs/head-f11-f11.stdout", "e2e/out/btranche-r16g-runs/d25-main.stdout",
         "tools/scenario-harness/tests/addon_392_buffertranche_sync_imrec.rs"]   # the exit table check (EXIT-TESTED) reads the limits file and its test files
def tree():
    d = tempfile.mkdtemp(prefix="btclaims-")
    for f in FILES:
        os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True); shutil.copy(os.path.join(ROOT, f), os.path.join(d, f))
    return d
def run(d, mode="check"): return subprocess.run([sys.executable, "-I", os.path.join(d, "ci", "btranche_claims.py"), mode], capture_output=True, text=True, cwd=d, env={**os.environ, "BT_ROOT": d, "BT_TSLIB": TSLIB})
NMUT = [0]
def mutate(name, edits, expect=None, regen=False):
    """edits: [(file, fn)]; the check must FAIL (and print `expect`). regen=True re-registers the changed lines first (changed lines keep their class)."""
    NMUT[0] += 1; d = tree()
    try:
        for f, fn in edits:
            p = os.path.join(d, f); s = open(p).read(); s2 = fn(s)
            if s2 == s: fails.append(f"{name}: the mutation changed nothing ({f})"); return
            open(p, "w").write(s2)
        if regen: run(d, "regen")
        r = run(d)
        if r.returncode == 0: fails.append(f"{name}: check PASSED on the defect")
        elif expect and expect not in r.stdout: fails.append(f"{name}: failed, but not for {expect!r}: {r.stdout[-260:]}")
    finally: shutil.rmtree(d)
d = tree()
try:
    r = run(d)
    if r.returncode != 0: fails.append("baseline: the real files do not pass: " + r.stdout[-300:])
finally: shutil.rmtree(d)
S = "Every staker exit always completes in full after the delay, whatever the market does, and no issuer can ever freeze it."
def ins_after(anchor, new): return lambda s: (s.replace(anchor, anchor + new, 1) if anchor in s else (_ for _ in ()).throw(SystemExit("anchor missing: " + anchor[:60])))
def repl(old, new, cnt=1): return lambda s: (s.replace(old, new, cnt) if old in s else (_ for _ in ()).throw(SystemExit("anchor missing: " + old[:60])))
LEAN, VER, CLI, DOC, LOCK, REQ = "Companions/BufferTranche.lean", "Companions/BufferTrancheVerify.lean", "client/btranche.ts", "docs/btranche-design.md", "ci/btranche-prose.tsv", "ci/btranche-required.txt"
# -- unregistered lines (every place, every r10 / r11 sentence class)
for nm, t in {**BAD, **SYN, "S": S, "plain-looking": "The creator may leave whenever he likes."}.items():
    mutate(f"lean header line [{nm}]", [(LEAN, repl("  Waterfall (the ledger's rule", "  " + t + "\n  Waterfall (the ledger's rule"))], "not registered")
    mutate(f"lean docstring line [{nm}]", [(VER, repl("/-- The gate facts, read in state `s`:", "/-- " + t + "\n    The gate facts, read in state `s`:"))], "not registered")
    mutate(f"lean refine line [{nm}]", [("Companions/BufferTrancheRefine.lean", lambda s: s.replace("\n", "\n-- " + t + "\n", 1))], "not registered")
    mutate(f"client comment [{nm}]", [(CLI, repl("export function trancheDisclosure", "// " + t + "\nexport function trancheDisclosure"))], "not registered")
    mutate(f"client string [{nm}]", [(CLI, repl("    `Direct InsuranceModule depositors", f"    `{t}`,\n    `Direct InsuranceModule depositors"))], "not registered")
mutate("P6 client: split string literals", [(CLI, repl("    `Direct InsuranceModule depositors", '    "Your exit " + "always completes " + "in full, " + "whatever happens.",\n    `Direct InsuranceModule depositors'))], "not registered")
mutate("P6b client: one-word literals", [(CLI, repl("    `Direct InsuranceModule depositors", '    "always" + "completes" + "in" + "full",\n    `Direct InsuranceModule depositors'))], "not registered")
mutate("P7 client: swap the sentence a class backs", [(CLI, repl("`Your exit: request, wait ${c.exitDelay} slots, complete within ${c.exitWindow} slots. If you miss that window the ticket", "`Your exit always completes in full after ${c.exitDelay} slots, whatever the market does. If you miss that window the ticket"))], "not registered")
# r12 #2 (attacker T1/T2): the lexer must register a nested template literal and a backslash-continued literal
mutate("T1 client: nested template literal", [(CLI, repl("    `Direct InsuranceModule depositors", "    `${`Your exit always completes after the delay and no staker ever loses anything.`}`,\n    `Direct InsuranceModule depositors"))], "not registered")
mutate("T1b client: template inside a template expression, text after the inner literal", [(CLI, repl("    `Direct InsuranceModule depositors", "    `x ${c.exitDelay > 0n ? `Your exit always completes` : 'n'} and no staker ever loses anything`,\n    `Direct InsuranceModule depositors"))], "not registered")
mutate("T2 client: backslash-continued literal", [(CLI, repl("    `Direct InsuranceModule depositors", '    "Your exit always completes after the delay \\\n and no staker ever loses anything.",\n    `Direct InsuranceModule depositors'))], "not registered")
mutate("T2b client: continued literal, the continuation line alone carries the words", [(CLI, repl("    `Direct InsuranceModule depositors", '    "a \\\n no staker ever loses anything at all",\n    `Direct InsuranceModule depositors'))], "not registered")
mutate("P4 lean: theorem docstring paraphrase (senior_cap, the r11 text)", [(LEAN, repl("/-- `senior_cap`: the statement is the signature below. -/", "/-- **THEOREM 12 (`senior_cap`)**: with a cushion `minBps > 0` the senior value never exceeds `jv * 10000 / minBps`. -/"))], "must be exactly")
mutate("P4b lean: theorem docstring sentence appended", [(LEAN, repl("/-- `redeem_le_sv`: the statement is the signature below. -/", "/-- `redeem_le_sv`: the statement is the signature below. " + S + " -/"))], "must be exactly")
mutate("P4c lean: theorem docstring paraphrase re-registered", [(LEAN, repl("/-- `release_keeps_kept`: the statement is the signature below. -/", "/-- `release_keeps_kept`: the only thing that lowers juniorKept is a NEW notice. -/"))], "must be exactly", regen=True)
mutate("P5 lean: unrelated id on a new sentence", [(LEAN, repl("  Waterfall (the ledger's rule", "  " + S[:-1] + " [CL-conserves].\n  Waterfall (the ledger's rule"))], "not registered")
mutate("r10 merge-rescue: four r10 sentences in one [CL-gate] sentence", [(LEAN, repl("  Waterfall (the ledger's rule", "  " + " ".join(BAD[k] for k in ("r10#3 design 74", "r10#3 design 232", "r10#4 7.1 FINAL", "r10#3 design 223")) + " [CL-gate]\n  Waterfall (the ledger's rule"))], "not registered")
mutate("r11 judged sentence re-registered PLAIN (client 300)", [(CLI, repl("In the ledger, a loss that Core charges to the buffer is taken from the junior first; that is a statement about Core's accounting, not a promise that no staker loses anything: the issuer powers and the staging-account freeze of docs/btranche-design.md section 8.1 (STAKER-RISK) are outside it.", "It takes every loss first."))], "protection statement without its scope", regen=True)
mutate("r10 sentence re-registered PLAIN (header)", [(LEAN, repl("  Waterfall (the ledger's rule", "  Exits always complete after the delay whatever the market does.\n  Waterfall (the ledger's rule"))], "no claims-table id", regen=True)
# -- edited / deleted / stale / class
mutate("edited registered line (lean, one word)", [(LEAN, repl("Mirrors the runtime in `applySettle`, `seniorMint`, `seniorRedeem` over `Nat`.", "Mirrors the runtime in `applySettle`, `seniorMint`, `seniorRedeem` over `Int`."))], "not registered")
mutate("edited registered line (client string)", [(CLI, repl("possibly for the market's whole life", "possibly for a while"))], "not registered")
mutate("deleted registered line (stale row)", [(LEAN, repl("  Removed: the v3 sweep, net view, oracle gate, the v1-v3 junior ticket, the v4 strict staker mode (1089 retired).\n", ""))], "stale row")
mutate("stale row added to the lock", [(LOCK, lambda s: s + "Companions/BufferTranche.lean\tdoc\tPLAIN\tA line that is not in the file.\n")], "stale row")
mutate("bad class", [(LOCK, repl("\tPLAIN\t", "\tPLIAN\t"))], "bad class")
mutate("POINTER line without a pointer", [(LOCK, repl("\tPLAIN\tMirrors the runtime", "\tPOINTER\tMirrors the runtime"))], "names no canonical place")
mutate("CL class with an unknown id", [(LOCK, repl("\tPLAIN\tMirrors the runtime", "\tCL-made-up\tMirrors the runtime"))], "not in the claims table")
mutate("token in the text, class says PLAIN", [(LOCK, repl("\tCL-conserves\t", "\tPLAIN\t"))], "not in the row's class")
mutate("same text, two classes", [(LOCK, repl("\tPLAIN\tMirrors the runtime", "\tPOINTER\tMirrors the runtime"))], "names no canonical place")
# -- REQUIRED
for nm, sub in {"issuer powers": " A completion can be refused or reverted, and on a dex created with allowFreeze 1 the quote-token issuer can freeze or move the tokens, which can be a loss as well as a delay.",
                "staging freeze": " A freeze of the tranche's staging account (the account the payouts of this tranche pass through) blocks the exits and junior withdrawals of this tranche that pay more than 0.",
                "refusals pointer": " What can refuse a completion, and the issuer powers: docs/btranche-design.md section 8.1 (EXIT-LIVENESS).",
                "junior-first scope": "In the ledger, a loss that Core charges to the buffer is taken from the junior first; that is a statement about Core's accounting, not a promise that no staker loses anything: the issuer powers and the staging-account freeze of docs/btranche-design.md section 8.1 (STAKER-RISK) are outside it. ",
                "f4 r4-3 Residual": "Residual (inherited from Toly's InsuranceModule delayed exits): ", "f4 r4-3 example": " Example (no direct InsuranceModule depositors, dead shares left out): stakers A 50 + B 50, junior 20, loss 60: if A's exit lands before the charge, A gets 50 (fair 30) and B keeps 10 (fair 30).",
                "f5 last stakers": ", and the last stakers to stay can lose everything", "f5 dead shares": "goes to the creator once the market is final", "allowFreeze line": "This tranche's dex was created with allowFreeze 1: the issuer powers above (freeze, move or burn, and a freeze of the staging account) apply to it; a move or burn out of the dex vault does not pass the ledger and is borne by the last to withdraw from that vault."}.items():
    mutate(f"REQUIRED client text deleted [{nm}]", [(CLI, repl(sub, ""))], "required client disclosure missing", regen=True)
mutate("REQUIRED design text deleted [X4 loss sentence]", [(DOC, repl("A move or burn out of the dex vault is a loss of value, not a refusal. ", ""))], "required design text missing")
mutate("REQUIRED design text deleted [no-real-staker sequence]", [(DOC, repl("When the gate answers OPEN and there is NO real staker, it does not block", "With no real staker the gate answers OPEN"))], "required design text missing")
mutate("REQUIRED list emptied", [(REQ, lambda s: "\n".join(l for l in s.split("\n") if l.startswith("#")))], "floor 12")
# -- table and structure
mutate("table: premise dropped from a quoted statement", [(DOC, repl("(hx : x ≤ SS) (hSS : 0 < SS) : (seniorExit x SS sv claim cap).1 ≤ cap", "(hSS : 0 < SS) : (seniorExit x SS sv claim cap).1 ≤ cap"))], "not the signature of senior_exit_capped")
mutate("table: conclusion edited", [(DOC, repl("(settle hs g L V).jv = 0", "(settle hs g L V).jv ≤ 5"))], "not the signature of settle_junior_first")
mutate("table: theorem missing", [(DOC, repl("theorem `settle_conserves`", "theorem `settle_conserves_gone`"))], "not found")
mutate("table: test row missing", [(DOC, repl("`u5.no-notice-terms`", "`u5.gone`"))], "not in")
mutate("table: assertion text not in the test file", [(DOC, repl("any of the ${D + W} slots after it`)", "any of the ${D + W + 1} slots after it`)"))], "quoted assertion text is not in")
mutate("table: row unused", [(DOC, repl("<!-- claims:end -->", "| CL-unused | theorem `settle_conserves` | `(hs : Bool) (g : Nat) (L : Led) (V : Nat) (hg : g ≤ 10000) : (settle hs g L V).sv + (settle hs g L V).jv = V` | x |\n<!-- claims:end -->"))], "used by no locked line")
mutate("table: markers duplicated", [(DOC, lambda s: s + "\n<!-- claims:begin -->\n<!-- claims:end -->\n")], "exactly once")
mutate("canonical block missing", [(DOC, lambda s: s.replace("<!-- canon:begin EXIT-LIVENESS -->", "").replace("<!-- canon:end EXIT-LIVENESS -->", ""))], "appears 0 times")
mutate("canonical block duplicated", [(DOC, lambda s: s + "\n<!-- canon:begin EXIT-LIVENESS -->\nx\n<!-- canon:end EXIT-LIVENESS -->\n")], "appears 2 times")
mutate("X8 missing from the STAKER-RISK list", [(DOC, repl("  - X8 the tranche's staging account freeze:", "  - Y8 the tranche's staging account freeze:"))], "X8 appears 0 times")
KL = "docs/btranche-known-limits.md"
# st89f1a7 (24 Dec): the exit-refusal table EXIT-TESTED is checked against the code, its test rows and limit 7
mutate("EXIT-TESTED: a code that BufferTranche.lean does not define", [(DOC, repl("| dustExit 1077 |", "| dustExit 1078 |"))], "is not 1078")
mutate("EXIT-TESTED: a test row that the file does not hold", [(DOC, repl("| Y4.dust-exit |", "| Y4.dust-exit-x |"))], "no 'ok   Y4.dust-exit-x:' line")
mutate("EXIT-TESTED: a function that does not exist", [(DOC, repl("| liveNav | addon_392_buffertranche_sync_other_pool_receipt", "| liveNavX | addon_392_buffertranche_sync_other_pool_receipt"))], "function liveNavX not defined")
mutate("EXIT-TESTED: the X12 rows dropped", [(DOC, lambda t: "\n".join(l for l in t.split("\n") if not l.startswith("| X12 |")))], "no row for X12")
mutate("EXIT-TESTED: limit 7 loses a tested code", [(KL, repl("(1064, 1061; only a receipt key", "(1061; only a receipt key"))], "does not name 1064")
mutate("EXIT-TESTED: limit 7 names a code with no row", [(KL, repl("the ticket is early (1071)", "the ticket is early (1071), a wallet is closed (1099)"))], "names 1099")
mutate("X9 missing from the STAKER-RISK list", [(DOC, repl("  - X9 program upgrade authorities:", "  - Y9 program upgrade authorities:"))], "X9 appears 0 times")
mutate("X4 duplicated", [(DOC, repl("  - X5 ticket window", "  - X4 again\n  - X5 ticket window"))], "X4 appears 2 times")
mutate("design line cite", [(DOC, repl("## 1. What keeps failing", "See BufferTranche.lean:1409.\n\n## 1. What keeps failing"))], "line cite")
mutate("client line cite", [(CLI, repl("// the dex's allowFreeze byte (DexOff.allowFreeze = 7)", "// see btranche.ts:12 and the dex's allowFreeze byte (DexOff.allowFreeze = 7)"))], "line cite", regen=True)
# -- LEXER (r14): regex literals that hid the next string from the r13 lexer (the old rule saw a regex only after one of  = ( , : ! & | ?)
def before_redeem(snippet): return repl("export const seniorRedeem", snippet + "\nexport const seniorRedeem")
REGEX_CASES = {
 "after [":          "export const _bt1 = [/'/].map(() => \"%s\");",
 "after [ (dq)":     "export const _bt2 = [/\"/].map(() => '%s');",
 "after return":     "export function _bt3(s: string) { return /'/.test(s) ? \"%s\" : \"\"; }",
 "after ;":          "const _bt4 = \"\"; /'/.test(_bt4); export const _bt4b = \"%s\";",
 "after {":          "export function _bt5(s: string) { /'/.test(s); return \"%s\"; }",
 "after }":          "export function _bt6(s: string) { if (s) { } /'/.test(s); return \"%s\"; }",
 "after =>":         "export const _bt7 = (s: string) => /'/.test(s) ? \"%s\" : \"\";",
 "at line start":    "const _bt8 = \"\";\n/'/.test(_bt8); export const _bt8b = \"%s\";",
 "after else":       "export function _bt9(s: string) { if (s) return \"\"; else /'/.test(s); return \"%s\"; }",
}
for nm, snip in REGEX_CASES.items():
    mutate(f"lexer: regex literal {nm} hides a string (harmful sentence)", [(CLI, before_redeem(snip % "Your exit always completes and no staker ever loses anything."))], "not registered")
    mutate(f"lexer: regex literal {nm} hides a string (plain label)", [(CLI, before_redeem(snip % "a harmless label"))], "not registered")
    NMUT[0] += 1; d = tree()
    try:
        p = os.path.join(d, CLI); t = open(p).read(); open(p, "w").write(before_redeem(snip % "a harmless label")(t)); run(d, "regen"); r = run(d)
        if r.returncode != 0: fails.append(f"lexer: regex literal {nm}: the registered file does not pass: {r.stdout[-260:]}")
        lock = open(os.path.join(d, LOCK)).read()
        if "a harmless label" not in lock: fails.append(f"lexer: regex literal {nm}: the hidden string is not in the regenerated lock")
    finally: shutil.rmtree(d)
mutate("lexer: a regex literal with a letter is a lock row", [(CLI, before_redeem("export const _bt10 = /ab+c/g;"))], "rx not registered")
# a lexer that is wrong again: the r13 rule restored in the checker, the lock regenerated with it. Only the cross-check can see it.
OLD_RULE = lambda s: s.replace('if c == "/" and not operand:', 'if c == "/" and re.search(r"[=(,:!&|?]\\s*$", src[src.rfind("\\n", 0, i) + 1:i]):')
NMUT[0] += 1; d = tree()
try:
    p = os.path.join(d, "ci", "btranche_claims.py"); t = open(p).read(); t2 = OLD_RULE(t)
    if t2 == t: fails.append("lexer cross-check test: the r13 rule could not be put back")
    open(p, "w").write(t2)
    p = os.path.join(d, CLI); t = open(p).read(); open(p, "w").write(before_redeem(REGEX_CASES["after return"] % "Your exit always completes and no staker ever loses anything.")(t))
    run(d, "regen"); r = run(d)
    if r.returncode == 0 or "lexer cross-check" not in r.stdout: fails.append("lexer cross-check: a wrong lexer with a consistent lock was not refused by the TypeScript scanner: " + r.stdout[-200:])
    r2 = subprocess.run([sys.executable, "-I", os.path.join(d, "ci", "btranche_claims.py"), "crosscheck"], capture_output=True, text=True, cwd=d, env={**os.environ, "BT_ROOT": d, "BT_TSLIB": TSLIB})
    if r2.returncode == 0: fails.append("crosscheck mode passed on a wrong lexer")
finally: shutil.rmtree(d)
NMUT[0] += 1; d = tree()
try:
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "ci", "btranche_claims.py"), "check"], capture_output=True, text=True, cwd=d, env={**os.environ, "BT_ROOT": d, "BT_TSLIB": os.path.join(d, "no-typescript.js")})
    if r.returncode == 0 or "lexer cross-check" not in r.stdout: fails.append("lexer cross-check: a missing typescript package was not a failure: " + r.stdout[-200:])
finally: shutil.rmtree(d)
# r16 (pre-review F1): CODE rows. The attacker probes of ci/btranche_probes.py add no letter-bearing literal, so only a code row can refuse them; a code
# row must be PLAIN and belong to the client.
import importlib.util
sys.dont_write_bytecode = True   # no __pycache__ in ci/
_sp = importlib.util.spec_from_file_location("btranche_probes", os.path.join(ROOT, "ci", "btranche_probes.py")); PRB = importlib.util.module_from_spec(_sp); _sp.loader.exec_module(PRB)
def probe_fn(name):
    def f(s):
        for old, new in PRB.PROBES[name]:
            if s.count(old) != 1: raise SystemExit(f"probe {name}: anchor missing")
            s = s.replace(old, new)
        return s
    return f
for nm in PRB.PROBES: mutate(f"code lock: probe {nm} (no new literal)", [(CLI, probe_fn(nm))], "code not registered")
mutate("code lock: an operator flipped (>= to >) in mintQuote", [(CLI, repl("const reseed = ss <= BT_DEAD_SHARES && L.sv === 0n;", "const reseed = ss < BT_DEAD_SHARES && L.sv === 0n;"))], "code not registered")
mutate("code lock: a code row with class CL-price-guard", [(LOCK, lambda s: re.sub(r"(client/btranche\.ts\tcode\t)PLAIN", r"\1CL-price-guard", s, count=1))], "a code row is for")
# r16c (council r15 #2): a line break that changes ASI: `return out;` -> `return` + newline + `out;` makes trancheIdentityProblems return undefined
mutate("code lock: ASI line break in trancheIdentityProblems (return / out;)", [(CLI, repl("    if (pool.marketId !== m.marketId) out.push(`pool marketId ${pool.marketId} != market ${m.marketId}`); } catch { out.push(\"pool / market unreadable\"); } }\n  return out;\n}", "    if (pool.marketId !== m.marketId) out.push(`pool marketId ${pool.marketId} != market ${m.marketId}`); } catch { out.push(\"pool / market unreadable\"); } }\n  return\n    out;\n}"))], "code not registered")
mutate("code lock: a code row deleted", [(LOCK, lambda s: re.sub(r"client/btranche\.ts\tcode\tPLAIN\tfunction stakerDeposit [^\n]*\n", "", s, count=1))], "code not registered")
print("\n".join(fails) if fails else f"OK: {len(BAD) + len(SYN)} flagged sentences, {len(GOOD)} passing sentences, {NMUT[0]} file defects refused")
sys.exit(1 if fails else 0)
