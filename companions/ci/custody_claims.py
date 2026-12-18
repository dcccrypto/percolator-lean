#!/usr/bin/env python3
"""ADVISORY LINT (lane lean-custody-fix10, v3) for the custody claim text. Run by ci/check-custody-claims.sh.

What this is: a helper that keeps the claim text and its evidence ids in step. It is lexical. It does NOT judge whether a sentence
is true or whether a cited row asserts what the sentence says, and it is not complete: an overstated line can pass it (council
lean-custody-r10 showed forms that do). The claim rule itself (v7.4) is a review rule: a sentence about a limit or a bound names
a theorem with its statement, or GREEN rows as suite:ID; every other sentence describes code. Reviewers check the text.

Surfaces: Companions/PositionCustody.lean, PositionCustodyVerify.lean, client/custody.ts, docs/nft-custody-spec.md.
What it checks:
1. PROSE LOCK. Each prose line (Lean comment text, TS comment text and string literals of 3+ words, each non-blank spec line) is
   registered with its exact text, in ci/custody-claims.tsv or in ci/custody-prose.tsv (plain). A plain line may not contain a
   word of WORDS. An edited prose line fails until it is registered again.
2. ROW CATALOGUE. The rows of each suite are the string literals "ID.slug" in its source file (SUITES); ids are unique per suite.
   In each GREEN run listed in ci/custody-evidence.txt (and the unit runs next to the main runs) each catalogue row is "ok" once,
   no row FAILs, and no row outside the catalogue appears.
3. REGISTERED LINES (ci/custody-claims.tsv: file, line, status, evidence, text). Status:
     kept         evidence = thm:Name (a top-level theorem, comments stripped, listed with standard axioms only in AXLOG) and/or
                  suite:ID / suite:A-B (catalogue rows; a range expands from the catalogue, both ends share one prefix)
     disclosure   evidence "-": the line states what is NOT covered; each listed word has a negation within the 3 words before it
     code         evidence "-": a TS string literal of the client's code (an error or problem message on a throw / bad.push line)
   TOPIC: when a kept line names an operation (TOPICS), one cited row or theorem is about one of those operations.
4. IN-TEXT CITES. Each suite:ID or suite:A-B written in a prose line resolves to catalogue rows. A bare catalogue id (W1 without
   its suite) is refused, except the names in NONROW (invariant and K-dependency names, not rows).
Modes: check (default) | draft (list word lines that are not registered) | regen-lock (rewrite ci/custody-prose.tsv).
"""
import re, os, sys, glob

ROOT = os.environ.get("CUSTODY_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
SURF = ["Companions/PositionCustody.lean", "Companions/PositionCustodyVerify.lean", "client/custody.ts", "docs/nft-custody-spec.md"]
SUITES = {"main": "e2e/custody-e2e.ts", "find": "e2e/custody-findings-e2e.ts", "unit5": "e2e/custody-client5-unit.ts",
          "unit6": "e2e/custody-client6-unit.ts", **{f"find{k}": f"e2e/custody-findings{k}-e2e.ts" for k in range(2, 11)}}
AXLOG = "logs/axioms-custody-v7-fix9.log"
NONROW = {"N1", "N2", "N3", "N4", "K4"}   # invariant names (spec Invariants) and a K-dependency, not row ids
WORDS = re.compile(r"\b(always|never|only|cannot|can't|can ?not|every|everything|everyone|all|any|anyone|anything|none|nothing|"
                   r"nobody|no one|no other|loses?|lost|made whole|for sure|surely|certain(?:ly)?|guarantee[ds]?|ensures?|impossible|"
                   r"unblockable|exactly|bounded|bounds (?=(?:the|what|it|its|a|an|each|all)\b)|(?:is|are|be|stays?|not) bound\b|at most|"
                   r"at least|up to|more than|less than|fewer than|unless|must|whenever|whoever|whatever|any ?time|entirely|fully|"
                   r"completely|safe(?:ly)?|prevents?|forever|permanent(?:ly)?|proves?|proven|proved|kernel-checked|exhaustive)\b|<=|>=|≤|≥", re.I)
NEG = re.compile(r"^(not|no|never|without|nor|neither)$", re.I)
TOPICS = {"open": r"\bopen\b|\bop 0\b", "withdraw": r"withdraw", "trade": r"\btrade\b|\bop 11\b",
          "twm": r"tradewithmatcher|\btwm\b|\bop 23\b", "matcher": r"setmatcher|matcher binding|\bop 22\b",
          "close": r"\bclose\b(?! authority)|\bop 19\b|closeaccount", "sale": r"\bop 7\b|\btransfer\b|\bsale\b|\bsell|\bbuyer|\bseller|\bgift|"
          r"snapshot|commitment|maxvaluedrop|maxmarkmove|k-drop", "config": r"initconfig|\bcfg\b|\bpinned\b"}
THM_TOPICS = [(r"withdraw", "withdraw"), (r"^trade", "trade"), (r"twm", "twm"), (r"matcher", "matcher"), (r"close", "close"),
              (r"transfer|sale|leg|mark|gift|value|snapshot", "sale"), (r"open|init", "open"), (r"holder|n1_", "withdraw trade twm matcher close sale"), (r"single_holder|gate_blocks", "open"), (r"binding", "matcher")]
errs = []
def err(m): errs.append(m)

# ---------------------------------------------------------------- prose extraction
def lean_split(lines):
    """per line: (prose, code) of a Lean file (nested /- -/ blocks, `--` comments, string literals)."""
    out = []; depth = 0
    for t in lines:
        prose, code = [], []; i = 0; n = len(t); instr = False
        while i < n:
            if depth > 0:
                if t.startswith("/-", i): depth += 1; i += 2; continue
                if t.startswith("-/", i): depth -= 1; i += 2; continue
                prose.append(t[i]); i += 1; continue
            if instr:
                if t[i] == "\\": code.append(t[i:i + 2]); i += 2; continue
                if t[i] == '"': instr = False
                code.append(t[i]); i += 1; continue
            if t[i] == '"': instr = True; code.append(t[i]); i += 1; continue
            if t.startswith("/-", i):
                depth += 1; i += 2
                if i < n and t[i] in "-!": i += 1
                continue
            if t.startswith("--", i): prose.append(t[i + 2:]); break
            code.append(t[i]); i += 1
        out.append(("".join(prose), "".join(code)))
    return out
def ts_prose(lines):
    out = []; blk = False
    for t in lines:
        prose = []; i = 0; n = len(t); q = None; cur = []
        while i < n:
            c = t[i]
            if blk:
                if t.startswith("*/", i): blk = False; i += 2; continue
                prose.append(c); i += 1; continue
            if q:
                if c == "\\": cur.append(t[i:i + 2]); i += 2; continue
                if c == q:
                    s = "".join(cur)
                    if len(s.split()) >= 3: prose.append(" " + s + " ")
                    q = None; cur = []; i += 1; continue
                cur.append(c); i += 1; continue
            if t.startswith("/*", i): blk = True; i += 2; continue
            if t.startswith("//", i): prose.append(t[i + 2:]); break
            if c in "\"'`": q = c; cur = []; i += 1; continue
            if c == "/" and re.search(r"[=(,:!&|?]\s*$", t[:i]):   # a regex literal: skip to its closing slash
                j = i + 1
                while j < n and t[j] != "/": j += 2 if t[j] == "\\" else 1
                i = j + 1; continue
            i += 1
        if q and len("".join(cur).split()) >= 3: prose.append("".join(cur))   # a template literal that spans lines
        out.append("".join(prose))
    return out
def prose_of(path, lines):
    if path.endswith(".lean"): return [p for p, _ in lean_split(lines)]
    if path.endswith(".ts"): return ts_prose(lines)
    return list(lines)
def scrub(p):  # identifiers in prose that are code, not claims
    p = re.sub(r"\bsimp only\b|\bNone\b", "", p)   # a Lean tactic; Option.None (case-sensitive)
    p = p.replace("browser-safe", "browser-compatible")   # M6int: the adjective in client/custody.ts:10 (w1 fix, a description of the code), not a safety claim
    return p.replace(".every(", ".x(")

# ---------------------------------------------------------------- registries
def read_tsv(path, ncol):
    rows = []
    for k, line in enumerate(open(path, encoding="utf-8"), 1):
        if k == 1 or not line.strip(): continue
        p = line.rstrip("\n").split("\t")
        if len(p) != ncol: err(f"{path}:{k}: want {ncol} columns, got {len(p)}"); continue
        rows.append((k, p))
    return rows
src = {f: open(f, encoding="utf-8").read().split("\n") for f in SURF}
prose = {f: prose_of(f, src[f]) for f in SURF}
claims = {}; nst = {"kept": 0, "disclosure": 0, "code": 0}
for k, (f, ln, st, ev, txt) in read_tsv("ci/custody-claims.tsv", 5):
    if st not in nst: err(f"custody-claims.tsv:{k}: bad status {st} (v3: kept / disclosure / code)"); continue
    nst[st] += 1
    if (f, int(ln)) in claims: err(f"custody-claims.tsv:{k}: {f}:{ln} registered twice")
    claims[(f, int(ln))] = (txt, ev.split(), k, st)
plain = {}
if os.path.exists("ci/custody-prose.tsv"):
    for k, (f, ln, txt) in read_tsv("ci/custody-prose.tsv", 3):
        if (f, int(ln)) in plain: err(f"custody-prose.tsv:{k}: {f}:{ln} twice")
        plain[(f, int(ln))] = (txt, k)

# ---------------------------------------------------------------- row catalogue + GREEN runs
RID = re.compile(r"""["'`]([A-Z][A-Za-z]*(?:-?\d+[a-z]?)?)\.([A-Za-z0-9][A-Za-z0-9.+-]*?)(?=["'`$ ])""")
cat = {}
for s, f in SUITES.items():
    names = []
    for m in RID.finditer(open(f, encoding="utf-8").read()):
        nm = m.group(1) + "." + m.group(2)
        if nm not in names: names.append(nm)
    ids = [x.split(".")[0] for x in names]
    for i in sorted({i for i in ids if ids.count(i) > 1}): err(f"{f}: row id {s}:{i} is used by {ids.count(i)} rows (ids must be unique per suite)")
    cat[s] = names
runs = {}; labels = set()
for d in open(os.environ.get("CUSTODY_EVIDENCE", "ci/custody-evidence.txt")).read().split():
    b = os.path.basename(d); m = re.match(r"custody-v7-(?:(find\d*)-)?([gd]\d+)$", b)
    if not m: err(f"evidence dir name not understood: {d}"); continue
    fs = glob.glob(os.path.join(d, "03-*.txt"))
    if len(fs) != 1: err(f"{d}: want one 03-*.txt"); continue
    runs.setdefault(m.group(1) or "main", []).append(fs[0])
    if not m.group(1): labels.add(m.group(2))
for l in sorted(labels):
    for u in ("unit5", "unit6"): runs.setdefault(u, []).append(f"e2e/out/custody-v7-unit-{l}/{u}.txt")
detail = {}   # (suite, full name) -> row text in the first run (for reports)
for s in SUITES:
    if s not in runs: err(f"suite {s}: no GREEN runs listed"); continue
    for f in runs[s]:
        if not os.path.exists(f): err(f"{f}: missing"); continue
        seen = {}
        for line in open(f, errors="replace"):
            m = re.match(r"^(ok|FAIL) +([A-Za-z][A-Za-z0-9-]*\.[^: ]*):? ?(.*)$", line.rstrip("\n"))
            if not m: continue
            ok, fl = seen.get(m.group(2), (0, 0)); seen[m.group(2)] = (ok + (m.group(1) == "ok"), fl + (m.group(1) == "FAIL"))
            detail.setdefault((s, m.group(2)), m.group(3))
        for nm in cat[s]:
            ok, fl = seen.get(nm, (0, 0))
            if ok != 1 or fl: err(f"{f}: catalogue row {s}:{nm} is ok {ok}x / FAIL {fl}x (want ok exactly once)")
        for nm in seen:
            if nm not in cat[s]: err(f"{f}: row {nm} is not in the {SUITES[s]} catalogue")
topics = []
for k, (s, rx, tp) in read_tsv("ci/custody-row-topics.tsv", 3): topics.append((s, re.compile(rx + r"$"), set(tp.split(",")) - {"-"}, k))
def row_topics(s, nm):
    for ts, rx, tp, _ in topics:
        if ts == s and rx.match(nm.split(".")[0]): return tp
    return None
for s, names in cat.items():
    for nm in names:
        if row_topics(s, nm) is None: err(f"ci/custody-row-topics.tsv: no topic for {s}:{nm}")
def idkey(i):
    m = re.match(r"^([A-Za-z]+-?)(\d+)([a-z]?)$", i); return (m.group(1), int(m.group(2)), m.group(3)) if m else None
def resolve(tok):
    """-> (list of (suite, full name), error)"""
    m = re.match(r"^(main|find\d*|unit[56]):([A-Za-z0-9-]+?)(\.[A-Za-z0-9.+-]+)?$", tok)
    if not m: return [], f"bad evidence token {tok}"
    s, ids, slug = m.group(1), m.group(2), m.group(3)
    if s not in cat: return [], f"{tok}: unknown suite"
    byid = {nm.split(".")[0]: nm for nm in cat[s]}
    if slug:
        nm = ids + slug
        return ([(s, nm)], None) if nm in cat[s] else ([], f"{tok}: no row {nm} in {SUITES[s]}")
    if ids in byid: return [(s, byid[ids])], None
    rm = re.match(r"^([A-Za-z]+-?\d+[a-z]?)-([A-Za-z]+-?\d+[a-z]?)$", ids)
    if not rm: return [], f"{tok}: no row {ids} in {SUITES[s]}"
    a, b = rm.group(1), rm.group(2); ka, kb = idkey(a), idkey(b)
    if not ka or not kb or ka[0] != kb[0] or a not in byid or b not in byid: return [], f"{tok}: range ends must be rows with one prefix"
    return [(s, byid[i]) for i in byid if idkey(i) and idkey(i)[0] == ka[0] and ka[1:] <= idkey(i)[1:] <= kb[1:]], None

# ---------------------------------------------------------------- theorems (comments stripped) + axioms log
thms = set()
for f in SURF[:2]:
    for _, code in lean_split(src[f]):
        m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?theorem\s+([A-Za-z0-9_']+)", code)
        if m: thms.add(m.group(1))
axok = set()
if os.path.exists(AXLOG):
    t = re.sub(r"\n\s+", " ", open(AXLOG).read())
    for m in re.finditer(r"'(?:[A-Za-z0-9_]+\.)*([A-Za-z0-9_']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", t):
        ax = set(a.strip() for a in (m.group(3) or "").split(",") if a.strip())
        if ax <= {"propext", "Classical.choice", "Quot.sound"}: axok.add(m.group(1))
else: err(f"{AXLOG}: missing")

# ---------------------------------------------------------------- tags
def ungoverned(text):
    """listed words in `text` with no negation in the 3 words before them"""
    bad = []
    for m in WORDS.finditer(text):
        before = re.findall(r"[A-Za-z']+", text[:m.start()])[-3:]
        if not any(NEG.match(w) for w in before) and not re.match(r"(?i)not\b", m.group(0)): bad.append(m.group(0))
    return bad
def claim_topics(t): return {k for k, rx in TOPICS.items() if re.search(rx, t, re.I)}
def thm_topics(n):
    out = set()
    for rx, tp in THM_TOPICS:
        if re.search(rx, n, re.I): out |= set(tp.split())
    return out

# ---------------------------------------------------------------- 1. every prose line registered; words only on claim lines
nprose = 0
for f in SURF:
    for i, (t, p) in enumerate(zip(src[f], prose[f]), 1):
        if not p.strip(): continue
        nprose += 1; key = (f, i); hit = WORDS.search(scrub(p))
        if key in claims:
            if claims[key][0] != t.strip(): err(f"{f}:{i}: text differs from custody-claims.tsv:{claims[key][2]}")
            if key in plain: err(f"{f}:{i}: registered as a claim and in custody-prose.tsv:{plain[key][1]}")
        elif key in plain:
            if plain[key][0] != t.strip(): err(f"{f}:{i}: prose changed since custody-prose.tsv:{plain[key][1]} (register it again): {t.strip()[:100]}")
            elif hit: err(f"{f}:{i}: plain line uses '{hit.group(0)}': register it as a claim with evidence, or reword: {t.strip()[:100]}")
        else:
            err(f"{f}:{i}: {'absolute claim' if hit else 'prose line'} not registered: {t.strip()[:110]}")
for (f, i), (txt, k) in plain.items():
    if f not in src or i > len(src[f]) or src[f][i - 1].strip() != txt: err(f"custody-prose.tsv:{k}: {f}:{i} not found as registered")

# ---------------------------------------------------------------- 2-3. claims: evidence resolves, tags hold, topic matches
for (f, i), (txt, ev, k, st) in claims.items():
    if f not in src or i > len(src[f]) or src[f][i - 1].strip() != txt: err(f"custody-claims.tsv:{k}: {f}:{i} not found as registered"); continue
    p = prose[f][i - 1] if prose[f][i - 1].strip() else txt
    if st == "disclosure":
        ws = [m.group(0) for m in WORDS.finditer(scrub(p))]; bad = ungoverned(scrub(p))
        if ev != ["-"]: err(f"custody-claims.tsv:{k}: a disclosure line has evidence '-'")
        if bad: err(f"custody-claims.tsv:{k}: disclosure, but {bad} in the line are not negated")
        continue
    if st == "code":
        if ev != ["-"] or not f.endswith(".ts") or not re.search(r"throw new Error\(|bad\.push\(", txt): err(f"custody-claims.tsv:{k}: 'code' is for a client throw / bad.push message line, evidence '-'")
        continue
    if not ev or ev == ["-"]: err(f"custody-claims.tsv:{k}: kept line without evidence"); continue
    ctop = claim_topics(p); etop = set(); cited = False; only_tags = True
    for tok in ev:
        tok = tok.rstrip(",")
        if tok.startswith("thm:"):
            n = tok[4:]; cited = True; only_tags = False; etop |= thm_topics(n)
            if n not in thms: err(f"custody-claims.tsv:{k}: thm:{n} is not a top-level theorem of the custody sources (comments ignored)")
            elif n not in axok: err(f"custody-claims.tsv:{k}: thm:{n} is not listed with standard axioms only in {AXLOG}")
        elif tok.split(":")[0] in ("log", "sim", "code-read", "disclosure", "def") or tok in ("code-read", "disclosure", "def"):
            err(f"custody-claims.tsv:{k}: evidence {tok} is not accepted in v3 (cite thm: or suite:ID)")
        else:
            rs, e = resolve(tok); cited = True; only_tags = False
            if e: err(f"custody-claims.tsv:{k}: {e}"); continue
            for s, nm in rs: etop |= row_topics(s, nm) or set()
    if ctop and cited and not (ctop & etop):
        err(f"custody-claims.tsv:{k}: the claim is about {sorted(ctop)}, the cited rows/theorems about {sorted(etop) or 'nothing named'}")

# ---------------------------------------------------------------- 4. in-text cites resolve; bare catalogue ids refused
allids = {nm.split(".")[0] for names in cat.values() for nm in names}
CITE = re.compile(r"\b((?:main|find\d*|unit[56]):[A-Za-z][A-Za-z0-9-]*?(?:-?\d+[a-z]?)(?:-[A-Za-z]+-?\d+[a-z]?)?)(?![A-Za-z0-9])")
BARE = re.compile(r"(?<![A-Za-z0-9_:.\-])([A-Z][A-Za-z]*-?\d+[a-z]?)(?![A-Za-z0-9_])")
ncite = 0
for f in SURF:
    for i, p in enumerate(prose[f], 1):
        if not p.strip(): continue
        for m in CITE.finditer(p):
            ncite += 1; rs, e = resolve(m.group(1))
            if e: err(f"{f}:{i}: in-text cite {m.group(1)}: {e}")
        rest = CITE.sub(" ", p)
        for t in BARE.findall(rest):
            if t in allids and t not in NONROW: err(f"{f}:{i}: bare row id {t} (write it with its suite, e.g. find9:{t})")
mode = sys.argv[1] if len(sys.argv) > 1 else "check"
if mode in ("draft", "regen-lock"):
    out = ["file\tline\ttext"]
    for f in SURF:
        for i, (t, p) in enumerate(zip(src[f], prose[f]), 1):
            if not p.strip() or (f, i) in claims: continue
            if WORDS.search(scrub(p)): print(f"WORD {f}:{i}: [{WORDS.search(scrub(p)).group(0)}] {t.strip()}")
            else: out.append(f"{f}\t{i}\t{t.strip()}")
    if mode == "regen-lock": open("ci/custody-prose.tsv", "w", encoding="utf-8").write("\n".join(out) + "\n"); print(f"wrote {len(out) - 1} plain lines")
    sys.exit(0)
for e in errs: print("FAIL:", e)
if errs: print(f"custody claims: {len(errs)} failures"); sys.exit(1)
print(f"custody claims lint ok (advisory): {nst['kept']} kept, {nst['disclosure']} disclosure, {nst['code']} code; {ncite} in-text cites resolve; {len(claims)} registered lines + "
      f"{len(plain)} plain lines = {nprose} prose lines registered; catalogue " + ", ".join(f"{s} {len(cat[s])}" for s in SUITES) +
      "; runs per suite: " + ", ".join(f"{s} {len(v)}" for s, v in sorted(runs.items())))
