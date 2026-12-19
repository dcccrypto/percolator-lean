#!/usr/bin/env python3
"""PROSE LOCK for FeedRelay text (PROC-040 v2, 19 Dec 2026; lane beta/fr-claims, r15). Replaces the lexical funding-claim check.

Rule (deny by default over PROSE, not over words): every comment / docstring line and every string literal of 3+ words in the scope
below is registered by its exact text in ci/feedrelay-prose.tsv (file TAB class TAB text), with one class:
  POINTER  only names that exist (Lean / TS declarations, repo paths), `spec §Theorems <id>` cites with the id that belongs to the name,
           `spec §<section>` cites of a section the spec has, labels (L1, G15, r9, #4 ...), and the words of POINTER_VOCAB. Checked.
  FC-n     the exact sentence of row FC-n of the allow-list in docs/feed-relay-spec.md (the line is `[FC-n] <sentence>`). Checked.
  PLAIN    the line describes code, layout, accounts, opcodes or errors and states NO bound, rate, amount, payment, comparison, ordering
           of payments or guarantee about funding. NOT checkable by a program: it is a human classification (reviewers read the PLAIN
           list, ci log `plain lines`). A screen (FUND_WORDS x BOUND_WORDS) refuses a PLAIN line that looks like a funding claim; the
           screen is not the guarantee, the lock is.
An unregistered line, an edited line, a lock row whose line is gone (stale lock) and a lock row of class DRAFT all FAIL.
Registration is by text; line numbers may move. `regen` only DRAFTS: it keeps rows whose text is still present, adds new lines as
DRAFT (or POINTER when the line is mechanically a pure pointer), and NEVER assigns FC-n or PLAIN. A person then classes each DRAFT.

SCOPE: Companions/FeedRelay.lean, Companions/FeedRelayVerify.lean, tests/FeedRelayFundingSim.lean, tests/FeedRelaySA11.lean,
client/feedrelay.ts (comments + string literals of 3+ words; a TS regex literal is registered as `REGEX <text>`), and the lines of the
section "Funding-claim allow-list" of docs/feed-relay-spec.md (the table rows are the FC-n lines; the other lines PLAIN / POINTER).
Lean string literals are code (sim output) and are not prose here; code is not edited by this lane (comment-stripped sources compare
equal to the audit pin: `check-funding-claims.py strip FILE`).

Allow-list (spec): row = | FC-n | sentence | thm:<name> and/or row:<id> | premises | conclusion |. For thm: the premises cell quotes in
backticks fragments verbatim from the Lean signature, cites `spec §Theorems <id>` when the theorem has one, and the conclusion cell
(one backticked text) equals the signature text after the binder colon, whitespace-normalised. A row is used by >= 1 source line.

Usage: check-funding-claims.py [check] | regen | plain | strip FILE | counts   (exit 1 on any failure)
"""
import os, re, sys, glob, bisect

SCOPE = ["Companions/FeedRelay.lean", "Companions/FeedRelayVerify.lean", "tests/FeedRelayFundingSim.lean",
         "tests/FeedRelaySA11.lean", "client/feedrelay.ts"]
SPEC = "docs/feed-relay-spec.md"
LOCK = "ci/feedrelay-prose.tsv"
SEC = "Funding-claim allow-list"
ROW_FILES = ["tests/FeedRelayFundingSim.lean", "e2e/feedrelay-e2e.ts", "e2e/feedrelay-longrun-e2e.ts", "e2e/feedrelay-atk-r8-e2e.ts"]

# ---------------------------------------------------------------------------------------------------------- lexers
def lean_tokens(src):
    """-> [(kind, start, end)] kind 'bc' (block comment incl. delimiters) | 'lc' (line comment, to eol). Strings / char literals skipped."""
    n = len(src); i = 0; out = []; instr = False
    CH = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
    while i < n:
        c = src[i]
        if instr:
            if c == "\\": i += 2; continue
            if c == '"': instr = False
            i += 1; continue
        if c == '"': instr = True; i += 1; continue
        if c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'.")):
            m = CH.match(src, i)
            if m: i = m.end(); continue
        if src.startswith("/-", i):
            s = i; d = 1; i += 2
            while i < n and d:
                if src.startswith("/-", i): d += 1; i += 2; continue
                if src.startswith("-/", i): d -= 1; i += 2; continue
                i += 1
            out.append(("bc", s, i)); continue
        if src.startswith("--", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(("lc", i, j)); i = j; continue
        i += 1
    return out

def ts_tokens(src):
    """-> [(kind, start, end)] kind 'bc' | 'lc' | 'str' (string / template literal incl. quotes) | 're' (regex literal)."""
    n = len(src); i = 0; out = []; prev = ""; lastword = ""
    KW = {"return", "typeof", "case", "in", "of", "delete", "void", "throw", "new", "else", "do", "instanceof"}
    def skip_str(q, i):
        while i < n and src[i] != q:
            if src[i] == "\\": i += 2; continue
            if q == "`" and src.startswith("${", i):
                d = 1; i += 2
                while i < n and d:
                    cc = src[i]
                    if cc in "\"'`": i = skip_str(cc, i + 1); continue
                    d += (cc == "{") - (cc == "}"); i += 1
                continue
            i += 1
        return i + 1
    while i < n:
        c = src[i]
        if src.startswith("//", i):
            j = src.find("\n", i); j = n if j < 0 else j
            out.append(("lc", i, j)); i = j; continue
        if src.startswith("/*", i):
            j = src.find("*/", i + 2); j = n if j < 0 else j + 2
            out.append(("bc", i, j)); i = j; prev = ")"; continue
        if c in "\"'`":
            j = skip_str(c, i + 1); out.append(("str", i, j)); i = j; prev = c; lastword = ""; continue
        if c == "/" and (prev == "" or prev in "(,=:[!&|?{};+-*%<>~^" or lastword in KW):
            j = i + 1; incls = False
            while j < n and src[j] != "\n":
                if src[j] == "\\": j += 2; continue
                if src[j] == "[": incls = True
                elif src[j] == "]": incls = False
                elif src[j] == "/" and not incls: break
                j += 1
            j += 1
            while j < n and src[j].isalpha(): j += 1
            out.append(("re", i, j)); i = j; prev = ")"; lastword = ""; continue
        if not c.isspace():
            if c.isalnum() or c in "_$":
                j = i
                while j < n and (src[j].isalnum() or src[j] in "_$"): j += 1
                lastword = src[i:j]; i = j; prev = "a"; continue
            prev = c; lastword = ""
        i += 1
    return out

def line_index(src):
    offs = [0] + [m.end() for m in re.finditer("\n", src)]
    return lambda o: bisect.bisect_right(offs, o)

def norm(s): return " ".join(s.replace(" ", " ").split())

def entries(rel, src):
    """-> list of (lineno, text): the prose entries of one scoped source file (comment lines, 3+ word strings, regex literals)."""
    ln = line_index(src); out = []
    if rel.endswith(".lean"):
        for kind, s, e in lean_tokens(src):
            if kind == "lc":
                out.append((ln(s), norm(src[s + 2:e])))
            else:
                body = src[s + 2:e - 2] if src[e - 2:e] == "-/" else src[s + 2:e]
                if body[:1] in "-!": body = body[1:]
                for k, t in enumerate(body.split("\n")): out.append((ln(s) + k, norm(t)))
    else:
        for kind, s, e in ts_tokens(src):
            if kind == "lc": out.append((ln(s), norm(src[s + 2:e])))
            elif kind == "bc":
                body = src[s + 2:e - 2] if src[e - 2:e] == "*/" else src[s + 2:e]
                for k, t in enumerate(body.split("\n")): out.append((ln(s) + k, norm(re.sub(r"^\s*\*+", "", t) if k else re.sub(r"^\*+", "", t))))
            elif kind == "re": out.append((ln(s), "REGEX " + src[s:e]))
            else:
                body = src[s + 1:e - 1]
                if len(body.split()) >= 3:
                    for k, t in enumerate(body.split("\n")): out.append((ln(s) + k, norm(t)))
    return [(l, t) for l, t in out if t]

def strip_comments(rel, src):
    """source with comments removed, lines right-stripped, blank lines dropped (to compare code across commits)."""
    toks = lean_tokens(src) if rel.endswith(".lean") else ts_tokens(src)
    out = []; pos = 0
    for kind, s, e in toks:
        if kind in ("lc", "bc"): out.append(src[pos:s]); pos = e
    out.append(src[pos:])
    return "\n".join(l.rstrip() for l in "".join(out).split("\n") if l.strip())

# ---------------------------------------------------------------------------------------------------------- declarations / spec
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|inductive|instance|opaque|axiom|class)\s+([A-Za-z_][\w.'!?]*)", re.M)
def code_of(rel, src):
    toks = lean_tokens(src) if rel.endswith(".lean") else ts_tokens(src)
    out = []; pos = 0
    for kind, s, e in toks:
        if kind in ("lc", "bc"): out.append(src[pos:s]); out.append(" " * 0); pos = e
    out.append(src[pos:]); return "".join(out)
def lean_files(root):
    return glob.glob(os.path.join(root, "Companions", "*.lean")) + glob.glob(os.path.join(root, "tests", "FeedRelay*.lean"))
def ntext(s): return norm(s)
def lean_sigs(root):
    """theorem name -> (binder+hypothesis text, conclusion text after the binder colon): signature text up to `:=`, comments removed"""
    out = {}
    for f in glob.glob(os.path.join(root, "Companions", "*.lean")):
        src = code_of(f, open(f, encoding="utf-8").read())
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w.']+)(.*?):=", src, re.M | re.S):
            body = m.group(2); d = 0; cut = None
            for k, ch in enumerate(body):
                if ch in "([{⟨": d += 1
                elif ch in ")]}⟩": d -= 1
                elif ch == ":" and d == 0 and body[k:k + 2] != ":=": cut = k; break
            out[m.group(1).split(".")[-1]] = (ntext(m.group(1) + body), ntext(body[cut + 1:]) if cut is not None else "")
    return out
def lean_decls(root):
    th, al = set(), set()
    for f in lean_files(root):
        src = code_of(f, open(f, encoding="utf-8").read())
        for m in DECL.finditer(src):
            al.add(m.group(2).split(".")[-1])
            if m.group(1) in ("theorem", "lemma"): th.add(m.group(2).split(".")[-1])
    return th, al
def ts_decls(root):
    al = set()
    for f in glob.glob(os.path.join(root, "client", "*.ts")):
        src = code_of(f, open(f, encoding="utf-8").read())
        al |= set(re.findall(r"\b(?:const|function|let|class|type|interface)\s+([A-Za-z_]\w*)", src))
        al |= set(re.findall(r"^\s+([A-Za-z_]\w*)\s*[?]?:", src, re.M))
    return al

def load_spec(root):
    sp = open(os.path.join(root, SPEC), encoding="utf-8").read()
    ids = {}; name2id = {}; heads = []
    for m in re.finditer(r"^#### (.+?)\s+\((`.*)$", sp, re.M):
        hid = [x.strip() for x in m.group(1).split("/") if x.strip()]
        hnm = [x for x in re.findall(r"`([^`]+)`", m.group(2)) if re.fullmatch(r"[\w']+", x)]
        for k, i in enumerate(hid):
            names = [hnm[k]] if len(hid) == len(hnm) else hnm[:1]
            ids[i] = names[0] if names else ""
            for nm in names: name2id.setdefault(nm, set()).add(i)
    for l in sp.split("\n"):
        if re.match(r"#+\s", l): heads.append(norm(re.sub(r"^#+\s*", "", l)))
    allow = {}; errs = []; seclines = []; in_sec = False
    for l in sp.split("\n"):
        if l.startswith("#"):
            in_sec = bool(re.match(r"#+\s+" + re.escape(SEC), l)); continue
        if in_sec and l.strip():
            seclines.append(norm(l))
            if l.startswith("|"):
                cells = [c.strip() for c in re.split(r"(?<!\\)\|", l.strip().strip("|"))]
                if len(cells) >= 5 and re.fullmatch(r"FC-\d+", cells[0]):
                    if cells[0] in allow: errs.append(f"{SPEC}: duplicate allow-list id {cells[0]}")
                    allow[cells[0]] = dict(text=ntext(cells[1].replace("\\|", "|")), ref=cells[2], prem=cells[3], concl=cells[4], line=norm(l))
                elif len(cells) >= 2 and re.match(r"FC-", cells[0]): errs.append(f"{SPEC}: allow-list row {cells[0]} must have 5 cells (id, sentence, ref, premises, conclusion)")
    return ids, name2id, allow, errs, seclines, heads

# ---------------------------------------------------------------------------------------------------------- classification
POINTER_VOCAB = set("""a and or of for to see cf the theorem theorems spec statement statements premise premises scope signature
named name names row rows e2e sim facts section internal helper step form one level two instance instances copy mirror mirrors reading nat
run model op ops oracle runtime numbers docstring docstrings fix round rounds council proof proofs lemma lemmas related canonical verbatim
allow-listed""".split())
# phrases that are pointers by themselves (removed before the word check); no comparison or relation word is in the vocabulary
PHRASES = re.compile(r"\bthe statement is the signature below\b|\bstatement and premises\b|\bstatement, premises and scope\b|\bpremises and scope\b"
                     r"|\b(?:fix )?rounds?\s+\d+[a-z]*(?:\s*[-–]\s*\d+)?", re.I)
CITE = re.compile(r"spec\s+§Theorems\b", re.I)
SECCITE = re.compile(r"spec\s+§([A-Z][A-Za-z -]*?)(?=[\s,;:.)\]]|$)")
LABELISH = re.compile(r"^(?:[A-Z]{1,2}\d+[A-Z0-9]*|[A-Z]+(?:-[A-Z0-9]+)+|[A-Z]\d+[a-z]?)$")
LABEL = re.compile(r"^(?:[A-Z]{1,4}\d+[A-Za-z0-9']*(?:-[A-Z0-9]+)?|[A-Z]-[A-Z]+|R-[A-Z]+|PH\d+|T\d[A-Z0-9-]*|r\d+[a-z]*|#\d+|[A-Z][A-Za-z0-9]*-[A-Z0-9]+)$")
TOK = re.compile(r"[^\s,;:()\[\]{}/|·–—+*=]+|\S")
TAG = re.compile(r"\[(FC-\d+)\]")
BT = re.compile(r"`([^`]+)`")

class Ctx:
    def __init__(self, root):
        self.root = root
        self.thms, self.lean_all = lean_decls(root)
        self.sigs = lean_sigs(root)
        self.ts_all = ts_decls(root)
        self.ids, self.name2id, self.allow, self.errs, self.seclines, self.heads = load_spec(root)
        self.used = set()

def parse_cites(known, s):
    """-> (ids cited, unknown label-like ids, s with the cites removed). An id list follows `spec §Theorems`."""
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

def identish(tok):
    return bool(re.fullmatch(r"[A-Za-z][A-Za-z0-9']*(?:_[A-Za-z0-9']+)+", tok)) and not tok.isupper() and re.search(r"[a-z]", tok) is not None

def cite_check(ctx, s):
    """a line that cites `spec §Theorems <ids>`: ids exist, each backticked name with a §Theorems id is paired with it."""
    if not CITE.search(s): return None
    bad = []
    il, bl, _ = parse_cites(ctx.ids, s); ids = set(il)
    for i in bl: bad.append(f"cites spec §Theorems id {i}, which the spec does not have")
    for n_ in BT.findall(s):
        need = ctx.name2id.get(n_)
        if ids and need and not (need & ids): bad.append(f"`{n_}` is §Theorems {'/'.join(sorted(need))}, not {', '.join(sorted(ids))}")
    return "; ".join(bad) or None

def clean_md(s):
    s = re.sub(r"^\s*#+\s*", "", s); s = s.replace("**", ""); return s

def classify_pointer(ctx, s):
    """-> (ok, reason): s is a pure pointer."""
    s = clean_md(s)
    for name in BT.findall(s):
        if identish(name) and name not in ctx.lean_all and name not in ctx.ts_all:
            return False, f"names `{name}`, which is no declaration in the Lean/TS source"
    ids_, bad_cite, r = parse_cites(ctx.ids, s); cited = set(ids_)
    if bad_cite: return False, "cites spec §Theorems id(s) not in the spec: " + ", ".join(sorted(bad_cite))
    def seccite(m):
        t = norm(m.group(1))
        return " " if any(h.startswith(t) for h in ctx.heads) else m.group(0)
    r = SECCITE.sub(seccite, r)
    names = [n for n in BT.findall(r) if n in ctx.lean_all]
    for n in names:
        need = ctx.name2id.get(n)
        if need and not (need & cited): return False, f"`{n}` has a spec id ({'/'.join(sorted(need))}) that this line does not cite"
    def bt(m):
        x = m.group(1)
        if x in ctx.lean_all or x in ctx.ts_all or os.path.exists(os.path.join(ctx.root, x)) or os.path.exists(os.path.join(ctx.root, SPEC.rsplit("/", 1)[0], x)): return " "
        return m.group(0)
    r = BT.sub(bt, r)
    r = PHRASES.sub(" ", r)
    left = []
    for tok in TOK.findall(r):
        t = tok.strip(".!?;:").strip()
        if not t: continue
        if t.lower() in POINTER_VOCAB or LABEL.match(t) or t in ctx.ids or re.fullmatch(r"[\W_]+", t) or t == "docs/feed-relay-spec.md": continue
        left.append(tok)
    if left: return False, "not a pure pointer; words left: " + " ".join(left[:8])
    if not (names or cited or "spec §" in s): return False, "no name or spec cite"
    return True, "pointer"

# PLAIN screen (not the guarantee): a funding word AND a bound / quantifier / number word
FUND_WORDS = re.compile(
    r"fund|\bpays?\b|\bpaid\b|\bpayments?\b|\bunpaid|\bgaps?\b|carr(?:y|ie|ied|ying)|\bland|shortfall|\brates?\b|per-update cap|update cap|cap hold|core's cap|capped|pcap|caphold|"
    r"\bowe|owing|premium|accru|loss|lossy|\blost\b|\bdrop|\bwhole units?\b|collect|\bgrow|residual|unfundable|repaid|repay|\blags?\b", re.I)
NOT_FUNDING = re.compile(r"\b(?:rent|lamports?|system ?program|CreateAccount|programData)\b|\bpays? rent\b", re.I)
BOUND_WORDS = re.compile(
    r"[≤≥<>≠∀∃Σ=]|\bat most\b|\bat least\b|\bbound|\bnever\b|\balways\b|\beach\b|\bevery\b|\bexact|\bwhatever\b|\bwhichever\b|"
    r"\bonly\b|\bany\b|\banyone\b|\banything\b|\ball\b|\bnone\b|\bno\b|\bnothing\b|\bcannot\b|\bcan't\b|\bmust\b|\bup to\b|\bno more\b|"
    r"\bexceed|\bwithin\b|\bbeyond\b|\bbelow\b|\babove\b|\bless than\b|\bmore than\b|\bfewer\b|\bmaxim|\bminim|\bmax\b|\bmin\b|\bleast\b|"
    r"\bmost\b|\bzero\b|\bneither\b|\bguarantee|\bensure|\bprove|\bproven\b|\bequals?\b|\bsafe|\bunless\b|\bwhenever\b|"
    r"\bfloor\b|\bceil|\bregardless\b|\bindependent|\bunbounded\b|\bones\b|\bleft\b|\boutstanding\b|\bforfeit|\bthan\b|\bsame\b|\bcompare|\bbetter\b|\bworse\b|\bhigher\b|\blower\b|\blarger\b|\bsmaller\b|\bgreater\b",
    re.I)
def looks_like_claim(s):
    if NOT_FUNDING.search(s) or not FUND_WORDS.search(s): return False
    t = re.sub(r"\b(?:fix round|round|council|lane|mode|op)s?\s+\d+[a-z]?\b|#\d+|\br\d+[a-z]*\b|\b[A-Z]{1,4}\d+[a-z']*\b|\b[uU](?:Int)?\d+\b|\bE6\b|`[^`]*`", " ", s, flags=re.I)
    return bool(BOUND_WORDS.search(t))

# ---------------------------------------------------------------------------------------------------------- lock
def read_lock(root):
    rows = []; errs = []
    p = os.path.join(root, LOCK)
    if not os.path.exists(p): return rows, [f"{LOCK}: missing"]
    for k, line in enumerate(open(p, encoding="utf-8"), 1):
        line = line.rstrip("\n")
        if k == 1 or not line.strip(): continue
        c = line.split("\t")
        if len(c) != 3: errs.append(f"{LOCK}:{k}: want 3 columns (file, class, text), got {len(c)}"); continue
        rows.append((k, c[0], c[1], c[2]))
    return rows, errs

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
        for x in refs:
            m = re.fullmatch(r"(thm|row):(.+)", x)
            if not m: errs.append(f"{k}: reference '{x}' is neither thm:<name> nor row:<id>"); continue
            if m.group(1) == "thm":
                nm = m.group(2)
                if nm not in ctx.thms: errs.append(f"{k}: theorem {nm} does not exist"); continue
                for i in ctx.name2id.get(nm, ()):
                    if i not in r["prem"]: errs.append(f"{k}: premises must cite spec §Theorems {i} for {nm}")
                sig, concl = ctx.sigs.get(nm, ("", ""))
                frags = [ntext(x) for x in BT.findall(r["prem"])]
                if not frags: errs.append(f"{k}: premises must quote (in backticks) the theorem's hypotheses verbatim")
                for fr in frags:
                    if fr not in sig: errs.append(f"{k}: premises fragment `{fr}` is not verbatim in the signature of {nm}")
                    hm = re.fullmatch(r"\(h\w* : (.+)\)", fr)
                    if hm and hm.group(1) not in r["text"].replace("`", ""): errs.append(f"{k}: the sentence does not contain the premise `{hm.group(1)}` of {nm}")
                cc = BT.findall(r["concl"])
                if len(cc) != 1: errs.append(f"{k}: the conclusion cell must be one backticked text (the signature text after the binder colon)")
                elif ntext(cc[0]) != concl: errs.append(f"{k}: conclusion `{ntext(cc[0])}` differs from the signature's `{concl}` of {nm}")
                elif ntext(cc[0]) not in r["text"].replace("`", "") and ntext(cc[0]) not in r["text"]:
                    errs.append(f"{k}: the sentence does not contain the theorem's conclusion `{ntext(cc[0])}`")
            else:
                if m.group(2) not in rowsrc: errs.append(f"{k}: row id {m.group(2)} is not in the sim/e2e sources")
    return errs

def scan_all(root, texts=None):
    """-> {rel: [(line, text)]} for the scope files and the spec section"""
    out = {}
    for rel in SCOPE:
        p = os.path.join(root, rel)
        src = (texts or {}).get(rel)
        if src is None:
            if not os.path.exists(p): out[rel] = None; continue
            src = open(p, encoding="utf-8").read()
        out[rel] = entries(rel, src)
    return out

def check(root, texts=None, spec_override=None, lock_override=None):
    ctx = Ctx(root)
    errs = []
    scanned = scan_all(root, texts)
    seclines = ctx.seclines
    lock, lerr = read_lock(root) if lock_override is None else lock_override
    errs += lerr
    reg = {}
    for k, f, c, t in lock:
        if (f, t) in reg: errs.append(f"{LOCK}:{k}: {f}: text registered twice: {t[:80]}")
        reg[(f, t)] = (c, k)
    present = {}
    for rel in SCOPE:
        if scanned[rel] is None: errs.append(f"{rel}: scoped file missing"); continue
        for ln, t in scanned[rel]: present.setdefault((rel, t), ln)
    for t in seclines: present.setdefault((SPEC, t), 0)
    ncls = {}
    for (f, t), ln in sorted(present.items(), key=lambda x: (x[0][0], x[1])):
        r = reg.get((f, t))
        if r is None:
            errs.append(f"{f}:{ln}: prose line not registered in {LOCK} (new or edited): {t[:150]}"); continue
        c, k = r; ncls[c] = ncls.get(c, 0) + 1
        ce = cite_check(ctx, t)
        if ce: errs.append(f"{f}:{ln}: {ce}")
        if c == "DRAFT": errs.append(f"{LOCK}:{k}: class DRAFT is not accepted (class it POINTER / FC-n / PLAIN): {t[:100]}")
        elif c == "POINTER":
            ok, why = classify_pointer(ctx, t)
            if not ok: errs.append(f"{f}:{ln}: class POINTER but {why}: {t[:120]}")
        elif c == "PLAIN":
            if TAG.search(t): errs.append(f"{f}:{ln}: PLAIN line carries an [FC-n] tag: {t[:100]}")
            if looks_like_claim(t): errs.append(f"{f}:{ln}: PLAIN line reads as a funding claim (reword, or point to the spec): {t[:140]}")
            for name in BT.findall(t):
                if identish(name) and name not in ctx.lean_all and name not in ctx.ts_all and CITE.search(t):
                    errs.append(f"{f}:{ln}: names `{name}`, which is no declaration in the Lean/TS source")
        elif re.fullmatch(r"FC-\d+", c):
            row = ctx.allow.get(c)
            if row is None: errs.append(f"{f}:{ln}: {c} is not in the spec allow-list"); continue
            if f == SPEC:
                if t != row["line"] or not t.startswith(f"| {c} |"): errs.append(f"{f}: lock row {c} text is not the allow-list row {c}")
            else:
                tags = TAG.findall(t)
                body = re.sub(r"\s+([.;!?])$", r"\1", ntext(TAG.sub("", t)))
                if tags != [c]: errs.append(f"{f}:{ln}: {c} line must carry exactly the tag [{c}]: {t[:100]}")
                elif body != row["text"]: errs.append(f"{f}:{ln}: text differs from allow-list row {c}: {t[:100]}")
                else: ctx.used.add(c)
        else: errs.append(f"{LOCK}:{k}: unknown class {c}")
    for (f, t), (c, k) in reg.items():
        if (f, t) not in present: errs.append(f"{LOCK}:{k}: stale lock row (the line is no longer in {f}): {t[:100]}")
    errs += validate_allow(ctx)
    for t in sorted(set(ctx.allow) - ctx.used): errs.append(f"{t}: allow-list row is not used by any source line (stale)")
    return errs, ncls, present, reg, ctx

def main(argv):
    root = os.environ.get("FR_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    mode = argv[0] if argv else "check"
    if mode == "strip":
        rel = argv[1]; sys.stdout.write(strip_comments(rel, open(os.path.join(root, rel), encoding="utf-8").read()) + "\n"); return 0
    errs, ncls, present, reg, ctx = check(root)
    if mode == "counts":
        for f in SCOPE + [SPEC]:
            n = [(t, reg.get((f, t), ("?", 0))[0]) for (ff, t) in present if ff == f]
            print(f"{f}: {len(n)} distinct lines, {sum(len(t.split()) for t, _ in n)} words; PLAIN {sum(1 for _, c in n if c == 'PLAIN')} lines, "
                  f"{sum(len(t.split()) for t, c in n if c == 'PLAIN')} words")
        return 0
    if mode == "plain":
        for (f, t), ln in sorted(present.items(), key=lambda x: (x[0][0], x[1])):
            if reg.get((f, t), ("",))[0] == "PLAIN": print(f"{f}\t{t}")
        return 0
    if mode == "regen":
        old = {(f, t): c for (f, t), (c, _) in reg.items()}
        rows = ["file\tclass\ttext"]; nd = 0
        for f in SCOPE + [SPEC]:
            for (ff, t), ln in sorted(((k, v) for k, v in present.items() if k[0] == f), key=lambda x: x[1]):
                c = old.get((f, t))
                if c is None:
                    ok, _ = classify_pointer(ctx, t) if not TAG.search(t) else (False, "")
                    c = "POINTER" if ok else "DRAFT"; nd += 1
                rows.append(f"{f}\t{c}\t{t}")
        open(os.path.join(root, LOCK), "w", encoding="utf-8").write("\n".join(rows) + "\n")
        print(f"wrote {len(rows) - 1} rows ({nd} new: POINTER if mechanically a pure pointer, else DRAFT; FC-n and PLAIN are never assigned here)")
        return 0
    for e in errs: print("FAIL:", e)
    tot = sum(ncls.values())
    print(f"feedrelay prose lock: {tot} distinct lines registered " + ", ".join(f"{k} {v}" for k, v in sorted(ncls.items())) +
          f"; allow-list rows {len(ctx.allow)}; {len(errs)} failures")
    return 1 if errs else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
