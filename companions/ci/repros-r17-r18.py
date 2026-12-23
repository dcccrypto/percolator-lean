#!/usr/bin/env python3
"""Every council r17 / r18 checker repro, run through `check()` only (works on the old and the new checker): the checker must FAIL (non-empty error list) on each.
Fail-before evidence: python3 -I -B ci/repros-r17-r18.py <old check-funding-claims.py>  lists the repros the old checker lets through.
Spec repros edit the spec and regenerate the lock (a person-free `regen`: new lines are classed PLAIN), as the council did: only the reader can refuse them.
Usage: python3 -I -B ci/repros-r17-r18.py [CHECKER.py]"""
import os, sys, shutil, tempfile, glob, importlib.util
sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "ci", "check-funding-claims.py")
spec = importlib.util.spec_from_file_location("chk", path); chk = importlib.util.module_from_spec(spec); spec.loader.exec_module(chk)
SPEC = chk.SPEC; SIM = "tests/FeedRelayFundingSim.lean"
S = open(os.path.join(ROOT, SPEC), encoding="utf-8").read(); sim = open(os.path.join(ROOT, SIM), encoding="utf-8").read()
FC5 = next(l for l in S.split("\n") if l.startswith("| FC-5 |")); FAKE = "| FC-6 | the relay never overpays funding | row:ZZ | none | never overpays |"
i = S.index("`Companions/FeedRelay.lean:293`"); F2B = S[S.rfind("\n", 0, i) + 1:]; F2B = F2B[:F2B.index("```\n", F2B.index("```lean") + 7) + 4]
ED = F2B.replace("    (h : base < (premAbs - dead) * mult / 10_000) :\n", "", 1)
def indent(b, p, lab="`Companions/FeedRelay.lean:293`"): return p[0] + lab + "\n" + "\n".join(p[1] + l for l in b[b.index("```lean"):].rstrip("\n").split("\n")) + "\n"
def tree_edit(rel, fn):
    """CR repro as the council ran it: a copy of the tree with the BYTES of one file edited (the checker reads it from disk); check() and strip_check() both must fail"""
    t = tempfile.mkdtemp(prefix="frrep-")
    try:
        for d in ("Companions", "tests", "client", "docs", "ci", "e2e"): os.makedirs(os.path.join(t, d), exist_ok=True)
        for pat in ("Companions/*.lean", "tests/FeedRelay*.lean", "client/*.ts", "docs/feed-relay-spec.md", "ci/*", "e2e/feedrelay-*.ts", "package.json"):
            for f in glob.glob(os.path.join(ROOT, pat)):
                if os.path.isfile(f): os.makedirs(os.path.dirname(os.path.join(t, os.path.relpath(f, ROOT))), exist_ok=True); shutil.copy(f, os.path.join(t, os.path.relpath(f, ROOT)))
        os.symlink(os.path.join(ROOT, "node_modules"), os.path.join(t, "node_modules"))
        b = open(os.path.join(t, rel), "rb").read(); open(os.path.join(t, rel), "wb").write(fn(b))
        return chk.check(t)[0] + chk.strip_check(t) + chk.spec_blocks(t)[0]
    finally: shutil.rmtree(t)
def spec_regen(newspec):
    t = tempfile.mkdtemp(prefix="frrep-")
    try:
        for d in ("Companions", "tests", "client", "docs", "ci", "e2e"): os.makedirs(os.path.join(t, d), exist_ok=True)
        for pat in ("Companions/*.lean", "tests/FeedRelay*.lean", "client/*.ts", "docs/feed-relay-spec.md", "ci/feedrelay-prose.tsv", "e2e/feedrelay-*.ts", "ci/feedrelay-code-hashes.txt", "package.json"):
            for f in glob.glob(os.path.join(ROOT, pat)): shutil.copy(f, os.path.join(t, os.path.relpath(f, ROOT)))
        os.symlink(os.path.join(ROOT, "node_modules"), os.path.join(t, "node_modules"))
        shutil.copytree(os.path.join(ROOT, "ci"), os.path.join(t, "ci"), dirs_exist_ok=True)
        open(os.path.join(t, SPEC), "w", encoding="utf-8", newline="").write(newspec)
        errs, ncls, present, reg, ctx, count = chk.check(t)
        rows, nd = chk.regen_rows(present, count, reg)
        lk = []
        for k, r in enumerate(rows[1:]):
            c = r.split("\t"); lk.append((k + 2, c[0], "PLAIN" if c[1] == "UNCLASSIFIED" else c[1], c[3], int(c[2])))
        return chk.check(t, lock_override=(lk, []))[0]
    finally: shutil.rmtree(t)
R = [
 ("r18#1 `--`+lone CR hides the sim guard (strip/lock/check)", lambda: tree_edit(SIM, lambda b: b.replace(b"if !r.ok then bad := bad + 1", b"--\rif !r.ok then bad := bad + 1", 1))),
 ("r18#1b ZERO checker-visible change: LF -> lone CR after `-- premium sign flips` and rows S1, S2 (rows S1-S3 vanish from Lean, not from Python)", lambda: tree_edit(SIM, lambda b: (lambda i: (lambda e: b[:i] + b[i:e].replace(b"\n", b"\r", 3) + b[e:])(b.index(b'(mk "J1 ', i)))(b.index(b"    -- premium sign flips\n")))),
 ("r18#2 fence in a list item hides `## x`: fake FC-6 after the allow-list", lambda: spec_regen(S.replace(FC5, FC5 + "\n\n- ```lean\n  ## Notes\n\n" + FAKE, 1))),   # the council's convener probe: no closing fence
 ("r18#3 labelled lean block in a list item, F2b hypothesis deleted", lambda: spec_regen(S.replace(F2B, indent(ED, ("- ", "  ")), 1))),
 ("r18#3 lean block in a block quote, F2b hypothesis deleted", lambda: spec_regen(S.replace(F2B, indent(ED, ("> ", "> ")), 1))),
 ("r18#6 `- - -` thematic break then fake row", lambda: spec_regen(S.replace(FC5, FC5 + "\n\n- - -\n\n" + FAKE, 1))),
 ("r18#6 indented code block after a heading", lambda: spec_regen(S.replace("## Purpose", "## Purpose\n\n    theorem zz (h : False) : 1 = 2 := h.elim\n", 1))),
 ("r17#1 HTML comment hides `## x`: fake FC-6", lambda: spec_regen(S.replace(FC5, FC5 + "\n\n<!--\n## x\n-->\n\n" + FAKE, 1))),
 ("r17#1 plain ``` fence holds `## x`", lambda: spec_regen(S.replace(FC5, FC5 + "\n\n```\n## x\n```\n\n" + FAKE, 1))),
 ("r17#2 ~~~lean block with F2b hypothesis deleted", lambda: spec_regen(S.replace(F2B, F2B.replace("```lean", "~~~lean", 1).replace("```\n", "~~~\n").replace("    (h : base < (premAbs - dead) * mult / 10_000) :\n", "", 1), 1))),
 ("r17#2 ```lean4 block with F2b hypothesis deleted", lambda: spec_regen(S.replace(F2B, ED.replace("```lean", "```lean4", 1), 1))),
 ("r17#2 ``` lean block with F2b hypothesis deleted", lambda: spec_regen(S.replace(F2B, ED.replace("```lean", "``` lean", 1), 1))),
]
miss = []
for nm, f in R:
    try: e = f()
    except chk.InputRefused as ex: e = [f"input refused: {ex}"] if hasattr(chk, "InputRefused") else []
    except Exception as ex: e = []; nm += f" [EXC {type(ex).__name__}]"
    ok = bool(e); print(("REFUSED  " if ok else "ACCEPTED (bypass) ") + nm + (f"  <- {e[0][:110]}" if ok else ""))
    if not ok: miss.append(nm)
print(f"r17/r18 repros: {len(R) - len(miss)} / {len(R)} refused" + ("" if not miss else f"; {len(miss)} pass the checker"))
sys.exit(1 if miss else 0)
