#!/usr/bin/env python3
"""DENY-BY-DEFAULT funding-claim check for FeedRelay prose (PROC-040, Khubair 17 Dec 2026; lane beta/fr-claims).

Rule: a FUNDING CLAIM in a comment or docstring fails CI unless it is
  (a) ALLOW-LISTED: it carries a tag `[FC-n]` and, with the tag removed and whitespace collapsed, it equals the exact sentence of row
      FC-n in the allow-list of docs/feed-relay-spec.md (section "Funding-claim allow-list"); or
  (b) a PURE POINTER: after removing existing theorem names, `spec §Theorems <ids>` cites and label tokens, only pointer vocabulary is
      left (POINTER_VOCAB below). A pointer paraphrases no statement. Every theorem name in it that has a §Theorems id must be paired
      with that id (`spec §Theorems <id>`).
Nothing else passes. There is no "reviewer judged it fine" path: a sentence that is neither is deleted, turned into a pointer, or
added to the spec allow-list with a theorem or row that has the same premises (or an exactly tested number).

A sentence is a FUNDING CLAIM when it matches a funding word (FUND_WORDS) AND a bound / quantifier / number word (BOUND_WORDS). Both
lexicons err on flagging. A sentence is what is left after splitting comment text on `.`/`!`/`?` + whitespace, blank lines, and bullet or
table-row starts; the text of consecutive comment lines is joined first.

Other checks:
  * every backticked identifier with `_` or camelCase in a funding claim must be a declaration that exists (Lean theorem/def/..., TS export);
  * every allow-list row names `thm:<name>` (a `theorem`/`lemma` in Companions/*.lean) and/or `row:<id>` (a string id in the sim or e2e
    files below), has a non-empty premises cell, and, when it names a theorem that has a §Theorems id, cites that id in premises;
  * every allow-list row is used at least once (no stale rows) and ids FC-n are unique;
  * every `spec §Theorems <id>` cite resolves to a `#### <id>  (`name`)` block of the spec.

SCOPE (comments and docstrings only; code and string literals are not scanned):
  Companions/FeedRelay.lean, Companions/FeedRelayVerify.lean, tests/FeedRelayFundingSim.lean, tests/FeedRelaySA11.lean,
  client/feedrelay.ts.
NOT SCANNED, on purpose: e2e/feedrelay-*.ts (hash-bound to committed evidence in ci/feedrelay-evidence.txt; an edit needs a re-run of the
  simnet suite; `--advisory` reports what the check would flag there), generated mutants (Companions/Variants/FR*.lean, copies of
  FeedRelay.lean), shell and markdown files (the spec itself is the canonical text; README is a pointer file).

Usage: check-funding-claims.py [--root DIR] [--advisory] [--list]   (exit 1 on any failure)
"""
import os, re, sys, glob

SCOPE = ["Companions/FeedRelay.lean", "Companions/FeedRelayVerify.lean", "tests/FeedRelayFundingSim.lean",
         "tests/FeedRelaySA11.lean", "client/feedrelay.ts"]
ADVISORY_SCOPE = ["e2e/feedrelay-e2e.ts", "e2e/feedrelay-longrun-e2e.ts", "e2e/feedrelay-atk-r8-e2e.ts", "e2e/feedrelay-selfattack-10-farb.ts"]
SPEC = "docs/feed-relay-spec.md"
ROW_FILES = ["tests/FeedRelayFundingSim.lean", "e2e/feedrelay-e2e.ts", "e2e/feedrelay-longrun-e2e.ts", "e2e/feedrelay-atk-r8-e2e.ts"]

FUND_WORDS = re.compile(
    r"fund|\bpays?\b|\bpaid\b|\bpayments?\b|\bunpaid|\bgaps?\b|carr(?:y|ie|ied|ying)|\bland|shortfall|\brates?\b|funding cap|per-update cap|update cap|cap hold|core's cap|\bcaps? (?:binds?|covers?|pays?)|capped|pcap|caphold|"
    r"\bowe|owing|premium|accru|loss|lossy|\blost\b|\bdrop|\bwhole units?\b|collect|\bgrow|residual|unfundable|repaid|repay|\blags?\b", re.I)
NOT_FUNDING = re.compile(r"\b(?:rent|lamports?|system ?program|CreateAccount|programData)\b|\bpays? rent\b", re.I)
BOUND_WORDS = re.compile(
    r"[≤≥<>≠∀∃Σ]|<=|>=|\bat most\b|\bat least\b|\bbound|\bnever\b|\balways\b|\beach\b|\bevery\b|\bexact|\bwhatever\b|\bwhichever\b|"
    r"\bonly\b|\bany\b|\banyone\b|\banything\b|\ball\b|\bnone\b|\bno\b|\bnothing\b|\bcannot\b|\bcan't\b|\bmust\b|\bup to\b|\bno more\b|"
    r"\bexceed|\bwithin\b|\bbeyond\b|\bbelow\b|\babove\b|\bless than\b|\bmore than\b|\bfewer\b|\bmaxim|\bminim|\bmax\b|\bmin\b|\bleast\b|"
    r"\bmost\b|\bzero\b|\bneither\b|\bguarantee|\bensure|\bprove|\bproven\b|\bequals?\b|\bexactly\b|\bsafe|\bunless\b|\bwhenever\b|"
    r"\d|\bfloor\b|\bceil|\bregardless\b|\bindependent|\bunbounded\b|"
    r"\b(?:are|is) (?:the|exactly|only)\b|\bones\b|\bkinds?\b|\bcovered by\b|\bbehind\b|\bleaves?\b|\bleft\b|\boutstanding\b|\bforfeit", re.I)
# Pointer vocabulary: the only words (lowercase) left after names / cites / labels are removed. No quantifier or bound word is here.
POINTER_VOCAB = set("""a an and are as at below by cf e.g. for from in is it its of on or see spec stated statement statements premise premises
scope signature signatures the their theorem theorems this to with verbatim above here follows fix round council proof proofs lemma lemmas
kernel-checked docstring docstrings model named name names row rows e2e sim related canonical §theorems §named facts section
docs/feed-relay-spec.md feed-relay-spec.md council fix r what own lean they state states stating say says""".split())
TOK = re.compile(r"[^\s,;:()\[\]{}/|·\-–—+*=]+|\S")

def ntext(s):
    s = re.sub(r"\s+", " ", s.replace(" ", " ")).strip()
    return s

# ---------------------------------------------------------------------------------------------------------- comment extraction
def lean_comments(src):
    """-> list of (start_line, [(lineno, text)...], whole_line)  (text without comment markers)."""
    out = []; i = 0; n = len(src); line = 1; code_on_line = False
    pend = None  # a run of consecutive whole-line `--` comments
    def flush():
        nonlocal pend
        if pend: out.append((pend[0][0], pend[:])); pend = None
    while i < n:
        c = src[i]
        if c == "\n": line += 1; code_on_line = False; i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            t = src[i + 2:j]; t = t[1:] if t.startswith("-") else t
            if code_on_line: flush(); out.append((line, [(line, t)]))
            else:
                if pend and pend[-1][0] != line - 1: flush()
                pend = (pend or []) + [(line, t)]
            i = j; continue
        if src.startswith("/-", i):
            flush(); depth = 1; j = i + 2; start = line; buf = []; cur = []; ln = line
            while j < n and depth:
                if src.startswith("/-", j): depth += 1; j += 2; continue
                if src.startswith("-/", j):
                    depth -= 1; j += 2
                    if depth == 0: break
                    continue
                if src[j] == "\n": buf.append((ln, "".join(cur))); cur = []; ln += 1
                else: cur.append(src[j])
                j += 1
            buf.append((ln, "".join(cur)))
            if buf and buf[0][1][:1] in "-!": buf[0] = (buf[0][0], buf[0][1][1:])
            out.append((start, buf)); line = ln; i = j; code_on_line = True; continue
        if c == '"':
            flush(); code_on_line = True; j = i + 1
            while j < n and src[j] != '"':
                if src[j] == "\\": j += 1
                if j < n and src[j] == "\n": line += 1
                j += 1
            i = j + 1; continue
        if not c.isspace(): flush(); code_on_line = True
        i += 1
    flush(); return out

def ts_comments(src):
    out = []; i = 0; n = len(src); line = 1; code_on_line = False; pend = None
    def flush():
        nonlocal pend
        if pend: out.append((pend[0][0], pend[:])); pend = None
    prev_sig = ""  # last significant char, to tell a regex literal from a division
    while i < n:
        c = src[i]
        if c == "\n": line += 1; code_on_line = False; i += 1; continue
        if src.startswith("//", i):
            j = src.find("\n", i); j = n if j < 0 else j; t = src[i + 2:j]
            if code_on_line: flush(); out.append((line, [(line, t)]))
            else:
                if pend and pend[-1][0] != line - 1: flush()
                pend = (pend or []) + [(line, t)]
            i = j; continue
        if src.startswith("/*", i):
            flush(); j = src.find("*/", i + 2); j = n if j < 0 else j
            body = src[i + 2:j]; lines = body.split("\n"); buf = []
            for k, l in enumerate(lines):
                l = re.sub(r"^\s*\*(?!/)\s?", "", l) if k else (l[1:] if l.startswith("*") else l)
                buf.append((line + k, l))
            out.append((line, buf)); line += body.count("\n"); i = j + 2; code_on_line = True; continue
        if c in "\"'`":
            flush(); code_on_line = True; q = c; j = i + 1
            while j < n and src[j] != q:
                if src[j] == "\\": j += 1
                if j < n and src[j] == "\n": line += 1
                if q == "`" and src.startswith("${", j):  # template substitution: skip to matching }
                    d = 1; j += 2
                    while j < n and d:
                        d += (src[j] == "{") - (src[j] == "}"); j += 1
                    continue
                j += 1
            i = j + 1; prev_sig = q; continue
        if c == "/" and prev_sig in "(,=:[!&|?{};\n" or (c == "/" and prev_sig == ""):  # regex literal
            j = i + 1; incls = False
            while j < n and src[j] != "\n":
                if src[j] == "\\": j += 2; continue
                if src[j] == "[": incls = True
                elif src[j] == "]": incls = False
                elif src[j] == "/" and not incls: break
                j += 1
            flush(); code_on_line = True; i = j + 1; prev_sig = "/"; continue
        if not c.isspace(): flush(); code_on_line = True; prev_sig = c
        i += 1
    flush(); return out

# ---------------------------------------------------------------------------------------------------------- sentences
ABBR = re.compile(r"(?:e\.g|i\.e|vs|cf|etc|resp|approx|incl|no|fig|eq)\.$", re.I)
def sentences(buf):
    """buf: [(lineno, text)] of ONE comment. -> [(lineno, sentence)] (fenced code blocks skipped)."""
    paras = []; cur = []; fence = False
    def endp():
        nonlocal cur
        if cur: paras.append(cur); cur = []
    for ln, t in buf:
        s = t.strip()
        if s.startswith("```"): fence = not fence; endp(); continue
        if fence: continue
        if not s: endp(); continue
        if re.match(r"([-*•]|\d+[.)]|\|)\s", s) or s.startswith("|"): endp()
        cur.append((ln, s))
    endp()
    out = []
    for p in paras:
        text = ""; offs = []
        for ln, s in p:
            if text: text += " "
            offs.append((len(text), ln)); text += s
        def lineof(pos):
            r = offs[0][1]
            for o, l in offs:
                if o <= pos: r = l
            return r
        start = 0
        for m in re.finditer(r"[.!?](?=\s)", text):
            if ABBR.search(text[start:m.end()]): continue
            seg = text[start:m.end()]
            if seg.strip(): out.append((lineof(start + len(seg) - len(seg.lstrip())), seg.strip()))
            start = m.end()
        seg = text[start:]
        if seg.strip(): out.append((lineof(start + len(seg) - len(seg.lstrip())), seg.strip()))
    return out

# ---------------------------------------------------------------------------------------------------------- declarations / spec
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|axiom|class)\s+([A-Za-z_][\w.'!?]*)", re.M)
def lean_sigs(root):
    """theorem name -> normalized text from `theorem name` up to `:=` (signature incl. hypotheses)"""
    out = {}
    for f in glob.glob(os.path.join(root, "Companions", "*.lean")):
        src = open(f, encoding="utf-8").read()
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w.']+)(.*?):=", src, re.M | re.S):
            out[m.group(1).split(".")[-1]] = ntext(m.group(1) + m.group(2))
    return out
def lean_decls(root):
    th, al = set(), set()
    for f in glob.glob(os.path.join(root, "Companions", "*.lean")) + glob.glob(os.path.join(root, "tests", "FeedRelay*.lean")):
        src = open(f, encoding="utf-8").read()
        for m in DECL.finditer(src):
            al.add(m.group(2).split(".")[-1])
            if m.group(1) in ("theorem", "lemma"): th.add(m.group(2).split(".")[-1])
    return th, al
def ts_decls(root):
    al = set()
    for f in glob.glob(os.path.join(root, "client", "*.ts")):
        src = open(f, encoding="utf-8").read()
        al |= set(re.findall(r"\b(?:const|function|let|class|type|interface)\s+([A-Za-z_]\w*)", src))
    return al

def load_spec(root):
    sp = open(os.path.join(root, SPEC), encoding="utf-8").read()
    ids = {}   # §Theorems id -> theorem name(s)
    name2id = {}
    for m in re.finditer(r"^#### (.+?)\s+\((`.*)$", sp, re.M):
        hid = [x.strip() for x in m.group(1).split("/") if x.strip()]
        hnm = re.findall(r"`([^`]+)`", re.sub(r"\(superseded[^)]*\)", "", m.group(2)).split(") ")[0] if False else m.group(2))
        hnm = [x for x in hnm if re.fullmatch(r"[\w']+", x)]
        for k, i in enumerate(hid):
            names = [hnm[k]] if len(hid) == len(hnm) else hnm[:1]
            ids[i] = names[0] if names else ""
            for nm in names: name2id.setdefault(nm, set()).add(i)
    allow = {}; errs = []
    in_sec = False
    for l in sp.splitlines():
        if l.startswith("#"): in_sec = bool(re.match(r"#+\s+Funding-claim allow-list", l))
        if in_sec and l.startswith("|"):
            cells = [c.strip() for c in l.strip().strip("|").split("|")]
            if len(cells) >= 4 and re.fullmatch(r"FC-\d+", cells[0]):
                if cells[0] in allow: errs.append(f"{SPEC}: duplicate allow-list id {cells[0]}")
                allow[cells[0]] = dict(text=ntext(cells[1].replace("\\|", "|")), ref=cells[2], prem=cells[3])
    return ids, name2id, allow, errs

# ---------------------------------------------------------------------------------------------------------- classification
CITE = re.compile(r"spec\s+§Theorems\b", re.I)
LABELISH = re.compile(r"^(?:[A-Z]{1,2}\d+[A-Z0-9]*|[A-Z]+(?:-[A-Z0-9]+)+|[A-Z]\d+[a-z]?)$")
def parse_cites(known, s):
    """-> (ids cited, unknown label-like ids, s with the cites removed). An id list follows `spec §Theorems`: known ids (or label-like
    tokens) separated by `,` `/` `and`; the first other word ends it."""
    ids, bad, out, pos = [], [], [], 0
    for m in CITE.finditer(s):
        if m.start() < pos: continue
        out.append(s[pos:m.start()]); j = m.end()
        while True:
            mm = re.match(r"\s*(?:,|/|and)?\s*([A-Za-z0-9][\w-]*)", s[j:])
            if not mm: break
            tok = mm.group(1)
            if tok in known: ids.append(tok)
            elif LABELISH.match(tok): ids.append(tok); bad.append(tok)
            else: break
            j += mm.end()
        pos = j
    out.append(s[pos:])
    return ids, bad, " ".join(out) if len(out) > 1 else s
TAG = re.compile(r"\[(FC-\d+)\]")
BT = re.compile(r"`([^`]+)`")
LABEL = re.compile(r"^(?:[A-Z]{1,4}\d+[A-Za-z0-9']*(?:-[A-Z0-9]+)?|[A-Z]-[A-Z]+|R-[A-Z]+|T\d[A-Z0-9-]*|r\d+|#\d+|\d+[a-z]?)$")

class Ctx:
    def __init__(self, root):
        self.root = root
        self.thms, self.lean_all = lean_decls(root)
        self.sigs = lean_sigs(root)
        self.ts_all = ts_decls(root)
        self.ids, self.name2id, self.allow, self.errs = load_spec(root)
        self.used = set()

def is_claim(s):
    if not FUND_WORDS.search(s) or NOT_FUNDING.search(s): return False
    t = re.sub(r"\b(?:fix round|round|council|lane|mode|op)s?\s+\d+[a-z]?\b|#\d+|\br\d+\b|\b[A-Z]{1,4}\d+[a-z']*\b|\b[uU](?:Int)?\d+\b|\bE6\b", " ", s, flags=re.I)
    # code spans count only when they carry a comparison or a standalone number literal
    t = re.sub(r"`([^`]*)`", lambda m: m.group(0) if re.search(r"[≤≥<>=∀∃Σ]|(?<![\w.])\d+(?![\w])", m.group(1)) else " ", t)
    return bool(BOUND_WORDS.search(t))

def identish(tok):
    return bool(re.fullmatch(r"[A-Za-z][A-Za-z0-9']*(?:_[A-Za-z0-9']+)+", tok)) and not tok.isupper() and re.search(r"[a-z]", tok) is not None

def classify(ctx, s):
    """-> (ok, reason). Assumes s is a funding claim."""
    why = []
    # names that must exist
    for name in BT.findall(s):
        if identish(name) and name not in ctx.lean_all and name not in ctx.ts_all:
            why.append(f"names `{name}`, which is no declaration in the Lean/TS source")
    if why: return False, "; ".join(why)
    # (a) allow-list tag
    tags = TAG.findall(s)
    if tags:
        if len(tags) > 1: return False, "more than one [FC-n] tag"
        t = tags[0]
        if t not in ctx.allow: return False, f"{t} is not in the spec allow-list"
        body = ntext(TAG.sub("", s))
        body = re.sub(r"\s+([.;!?])$", r"\1", body)
        if body != ctx.allow[t]["text"]: return False, f"text differs from allow-list row {t}"
        ctx.used.add(t); return True, f"allow-listed {t}"
    # (b) pure pointer
    ids_, bad_cite, r = parse_cites(ctx.ids, s); cited = set(ids_)
    if bad_cite: return False, "cites spec §Theorems id(s) not in the spec: " + ", ".join(sorted(bad_cite))
    names = [n for n in BT.findall(r) if n in ctx.thms or n in ctx.lean_all]
    for n in names:
        need = ctx.name2id.get(n)
        if need and not (need & cited): return False, f"theorem `{n}` has a spec id ({'/'.join(sorted(need))}) that this sentence does not cite"
    r = BT.sub(lambda m: " " if (m.group(1) in ctx.lean_all or m.group(1) in ctx.ts_all) else m.group(0), r)
    left = []
    for tok in TOK.findall(r):
        t = tok.strip(".!?;:").strip()
        if not t: continue
        if t.lower() in POINTER_VOCAB or LABEL.match(t) or t in ctx.ids or re.fullmatch(r"[\W_]+", t): continue
        left.append(tok)
    if left: return False, "not a pure pointer; words left: " + " ".join(left[:8])
    if not (names or cited): return False, "no theorem name or spec cite"
    return True, "pointer"

def cite_check(ctx, s):
    """Every sentence that cites `spec §Theorems <ids>`: ids exist, each backticked theorem that has a §Theorems id is paired with it,
    and every snake_case name in backticks is a declaration. Applies to claims and non-claims alike."""
    bad = []
    if not CITE.search(s): return None
    il, bl, _ = parse_cites(ctx.ids, s); ids = set(il)
    for i in bl: bad.append(f"cites spec §Theorems id {i}, which the spec does not have")
    for n_ in BT.findall(s):
        if identish(n_) and n_ not in ctx.lean_all and n_ not in ctx.ts_all: bad.append(f"names `{n_}`, which is no declaration in the Lean/TS source")
        need = ctx.name2id.get(n_)
        if ids and need and not (need & ids): bad.append(f"`{n_}` is §Theorems {'/'.join(sorted(need))}, not {', '.join(sorted(ids))}")
    return "; ".join(bad) or None

def scan_file(ctx, rel, text=None):
    p = os.path.join(ctx.root, rel)
    src = text if text is not None else open(p, encoding="utf-8").read()
    comments = ts_comments(src) if rel.endswith(".ts") else lean_comments(src)
    res = []
    for start, buf in comments:
        for ln, s in sentences(buf):
            ce = cite_check(ctx, s)
            if ce: res.append((rel, ln, False, ce, s)); continue
            if not is_claim(s): continue
            ok, why = classify(ctx, s)
            res.append((rel, ln, ok, why, s))
    return res

def validate_allow(ctx):
    errs = list(ctx.errs)
    rowsrc = ""
    for f in ROW_FILES:
        p = os.path.join(ctx.root, f)
        if os.path.exists(p): rowsrc += open(p, encoding="utf-8").read()
    for k, r in ctx.allow.items():
        refs = [x.strip() for x in re.split(r"[;,]", r["ref"]) if x.strip()]
        if not refs: errs.append(f"{k}: no theorem or row")
        if not r["prem"] or r["prem"] in ("-", "n/a"): errs.append(f"{k}: premises cell empty")
        if not r["text"]: errs.append(f"{k}: empty sentence")
        if is_claim(r["text"]) is False and False: pass
        for x in refs:
            m = re.fullmatch(r"(thm|row):(.+)", x)
            if not m: errs.append(f"{k}: reference '{x}' is neither thm:<name> nor row:<id>"); continue
            if m.group(1) == "thm":
                if m.group(2) not in ctx.thms: errs.append(f"{k}: theorem {m.group(2)} does not exist")
                for i in ctx.name2id.get(m.group(2), ()):
                    if i not in r["prem"]: errs.append(f"{k}: premises must cite spec §Theorems {i} for {m.group(2)}")
                sig = ctx.sigs.get(m.group(2), "")
                frags = [ntext(x) for x in BT.findall(r["prem"])]
                if not frags: errs.append(f"{k}: premises must quote (in backticks) the theorem's hypotheses verbatim")
                for fr in frags:
                    if fr not in sig: errs.append(f"{k}: premises fragment `{fr}` is not verbatim in the signature of {m.group(2)}")
            else:
                if m.group(2) not in rowsrc: errs.append(f"{k}: row id {m.group(2)} is not in the sim/e2e sources")
    return errs

def main(argv):
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    adv = "--advisory" in argv; lst = "--list" in argv
    if "--root" in argv: root = argv[argv.index("--root") + 1]
    ctx = Ctx(root)
    fails = []; passed = 0; allres = []
    for rel in SCOPE + (ADVISORY_SCOPE if adv else []):
        if not os.path.exists(os.path.join(root, rel)):
            if rel in SCOPE: fails.append((rel, 0, "scoped file missing", "")); continue
            continue
        for r in scan_file(ctx, rel): allres.append(r)
    errs = validate_allow(ctx)
    for t in sorted(set(ctx.allow) - ctx.used):
        if not adv: errs.append(f"{t}: allow-list row is not used by any scanned sentence (stale)")
    nfail = 0
    for rel, ln, ok, why, s in allres:
        if ok:
            passed += 1
            if lst: print(f"ok   {rel}:{ln}: [{why}] {s[:140]}")
        else:
            nfail += 1; print(f"FAIL {rel}:{ln}: {why}\n     | {s[:300]}")
    for rel, ln, why, s in fails: print(f"FAIL {rel}:{ln}: {why}"); nfail += 1
    for e in errs: print(f"FAIL allow-list: {e}")
    print(f"funding claims: {len(allres)} found, {passed} pass, {nfail} FAIL (+{len(errs)} allow-list errors); "
          f"allow-list rows {len(ctx.allow)}, spec theorem ids {len(ctx.ids)}" + (" [advisory scope included]" if adv else ""))
    return 1 if (nfail or errs) else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
