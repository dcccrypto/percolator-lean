#!/usr/bin/env python3
"""Launcher claim check v2 (lane lean-launcher-fix14, council lean-launcher-r14 G4/G7 + r14 self-attack). Run by ci/check-launcher-claims.sh.

Rule: the claims of Companions/Launcher.lean are its theorem statements. Prose is kept to a minimum so that a missed claim has no
place to live. The check is lexical and runs at HEAD. It does not judge meaning; what it does check:
 1. PROSE LOCK (Companions/Launcher.lean). Outside the module header, a comment is one of: a theorem docstring that equals its
    computed label ("THEOREM <id> (`name`)" or "Lemma `name`", plus the MODEL-LEVEL tag of 2, then "."); a handler docstring
    "Op N (`Name`)." with N from `dispatch`; a section title (`/-! ## Title -/`, a Lean command; no WORDS); a trailing layout tag (-- u8 / u16 / u32 / u64 / i64 / Pubkey / [u8;32]); a trailing
    magic-string decode (-- "PLCF"). Every theorem has its label docstring, and each THEOREM id labels one theorem. The two
    regions ci/check-identity-rule.sh compares with FeedRelay hold magic-string decodes only.
 2. MODEL-LEVEL. Handlers: `entrypoint` and the launcher functions other companion programs call (`Launcher.<name>`, or any
    launcher name in a file that opens the Launcher namespace). Reached: launcher functions in their call graph, and the
    qualified outside functions (`FeedRelay.x`, `OracleAdapter.y`) that reached code calls. A theorem is MODEL-LEVEL when its
    statement names a launcher function that no handler reaches and that is not a Nat / Int / Prop statement or a Prop
    structure (a MODEL function: listed in the tag), or names no reached function at all.
 3. WORDS. Header lines and client/launcher.ts prose (comments, and string literals of 3+ words, or 2+ words on a return /
    throw / Error( / no( line; there is no exemption for those lines) may not use a word of WORDS. A client string may not use a word of ADVICE
    either: it says what the client observed (the clause that failed, the input missing), not an action and not a chain outcome.
    Backticked spans are code and are skipped unless they hold two plain words in a row.
    LIMIT: the check is lexical. A sentence with no listed word passes, and so does a synonym of a listed word (gen and check both
    pass it). The other controls are ci/check-launcher-single-source.sh (the same guarantees must not be restated outside the spec) and
    council review of the strings. The TSV lists the client/launcher.ts strings of 2+ words on a throw / Error( / no( / return line. client/btranche.ts
    is not scanned here.
 4. CITES. A line cite into this repo is refused (lines move). `<File>.lean:N[-M]` and a following `:N` resolve to lines of that
    file in the Toly pin (PIN_DIR) when the pin is present; a bare alias cite (OA:12) is refused. A repo path written in prose
    exists in the tree. A row cite suite:ID names a catalogue row of a suite with two GREEN runs on the pinned ELF and the
    current test file (SUMMARY); the check does not judge whether the row is about the line. "THEOREM" appears in client prose
    nowhere, and a client line naming a MODEL-LEVEL theorem says MODEL-LEVEL. A backticked name cited as Launcher's
    ("Launcher `x`", "Launcher's `x`", "Launcher.lean: `x`", "Launcher.lean `x` / `y`") is declared in Companions/Launcher.lean
    (def, theorem, structure; a dotted name by its last component). Other phrasings ("Launcher fn `x`") are not matched.
 5. TSV. ci/launcher-claims.tsv = the header lines, the section titles, the theorems (status, label, exact statement) and the client lines with row
    cites or reason strings, as generated here. `gen` writes it; `check` refuses any difference.
Modes: check (default) | gen | list (the lines that fail 1 or 3).
"""
import re, os, sys, glob, hashlib, json

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
LEAN = "Companions/Launcher.lean"
CLIENT = "client/launcher.ts"
TSV = "ci/launcher-claims.tsv"
SUMMARY = "e2e/out/launcher-r18-summary.txt"
SUITES = {"f12": "e2e/launcher-findings12-e2e.ts"}
OTHER = ["Companions/BufferTranche.lean", "Companions/BetaGate.lean", "Companions/FeedRelay.lean", "Companions/PositionCustody.lean",
         "Companions/LongTailVault.lean"]
def _pin_dir():   # the Toly pin is the «percolator-lean» package of lake-manifest.json (the tree CI builds against)
    for pk in json.load(open("lake-manifest.json"))["packages"]:
        if "percolator-lean" in pk["name"]: return os.path.normpath(pk.get("dir") or ".lake/packages/percolator-lean")
    return ""
PIN = os.environ.get("PIN_DIR") or _pin_dir()
WORDS = re.compile(r"(?<![.\-/])\b(always|never|only|can|cannot|can't|can’t|can ?not|could|before|after|guarantee[ds]?|every|everything|everyone|"
                   r"anyone|anything|any|all|none|nothing|nobody|no one|no other|impossible|ensures?|prevents?|bounded|bounds?|forever|"
                   r"safe(?:ly)?|whenever|whoever|whatever|unless|at most|at least|exact(?:ly)?|at once|for good|up to|fail(?:s|ed)?[- ]closed|"
                   r"locked|proves?|proven|proved|kernel-checked|exhaustive|must|requires?|required|refuses?|refused|immutable|atomic|"
                   r"one-shot|permissionless|final|permanent(?:ly)?|unique|keeps?|stays?|blocks?|no longer|otherwise|once|while|until|"
                   r"may|still|invariant|honest|so|so that|more than|less than|fewer than|entirely|fully|completely|whole|stops?|"
                   r"closes|protects?|loses?|lost|drain(?:s|ed)?|steal|attack(?:er)?|trust(?:ed|s)?)\b", re.I)
# r15: a client string (reason / return / throw included) states what the client observed. It does not advise an action and does not say
# what the chain will do or has done: that statement has one home, the spec (Launcher.lean theorem statements).
ADVICE = re.compile(r"\b(send|sends|should|will|would|do not|don't|in effect|unverif\w*|strips?|stripped|clears?|cleared)\b", re.I)
errs = []
def err(m): errs.append(m)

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

REASON = re.compile(r"\bthrow\b|Error\(|\bno\(|\breturn [^;]*[\"'`]")   # a string the client returns or throws as a reason
def ts_split(lines):
    """per line: (comment prose, string prose of 3+ words; 2+ words on a reason line) of a TS file; a template literal may span lines."""
    out = []; blk = False; q = None; cur = []
    for t in lines:
        com, strs = [], []; i = 0; n = len(t); mw = 2 if REASON.search(t) else 3
        while i < n:
            c = t[i]
            if blk:
                if t.startswith("*/", i): blk = False; i += 2; continue
                com.append(c); i += 1; continue
            if q:
                if c == "\\": cur.append(t[i:i + 2]); i += 2; continue
                if c == q:
                    s = "".join(cur)
                    if len(s.split()) >= mw: strs.append(s)
                    q = None; cur = []; i += 1; continue
                cur.append(c); i += 1; continue
            if t.startswith("/*", i): blk = True; i += 2; continue
            if t.startswith("//", i): com.append(t[i + 2:]); break
            if c in "\"'`": q = c; cur = []; i += 1; continue
            if c == "/" and re.search(r"[=(,:!&|?]\s*$", t[:i]):
                j = i + 1
                while j < n and t[j] != "/": j += 2 if t[j] == "\\" else 1
                i = j + 1; continue
            i += 1
        if q == "`":
            if len("".join(cur).split()) >= mw: strs.append("".join(cur))
            cur.append(" ")
        elif q:
            if len("".join(cur).split()) >= mw: strs.append("".join(cur))
            q = None; cur = []
        out.append(("".join(com), " | ".join(strs)))
    return out

def scrub(p):
    """backticked spans are code names / formulas unless they hold two plain words in a row."""
    return re.sub(r"`([^`]*)`", lambda m: m.group(0) if re.search(r"\b[A-Za-z]{2,}\s+[A-Za-z]{2,}\b", m.group(1)) else " ", p)

# ------------------------------------------------------------- Lean declarations, theorems, call graph
src = {f: open(f, encoding="utf-8").read().split("\n") for f in (LEAN, CLIENT)}
LL = src[LEAN]
lsplit = lean_split(LL)
HEADER_END = next(k for k, l in enumerate(LL) if l.startswith("-/")) + 1
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*(def|abbrev|theorem|lemma|instance|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)")
TOP = re.compile(r"^(?:@\[|/--|/-!|/-|--|def |abbrev |theorem |lemma |private |protected |noncomputable |partial |instance |structure |inductive |namespace |end |section |open |set_option |#|macro |syntax |variable )")
decls = []
LDECL = {m.group(2).split(".")[-1] for l in LL for m in [DECL.match(l.strip())] if m}
for k in range(len(LL)):
    m = DECL.match(LL[k])
    if m: decls.append([m.group(1), m.group(2), k + 1, None])
for d in decls:
    end = len(LL) + 1
    for k in range(d[2], len(LL)):
        if LL[k] and not LL[k][0].isspace() and TOP.match(LL[k]): end = k + 1; break
    d[3] = end
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
def idents_of(code):
    s = set()
    for t in IDENT.findall(re.sub(r'"[^"]*"', " ", code)):
        s.add(t); s.add(t.split(".")[-1])
    return s
def code_idents(a, b): return set().union(*[idents_of(lsplit[k][1]) for k in range(a - 1, b - 1)]) if b > a else set()
defs = {d[1]: d for d in decls if d[0] in ("def", "abbrev", "instance", "structure", "inductive")}
thms = {d[1]: d for d in decls if d[0] in ("theorem", "lemma")}
uses = {n: code_idents(d[2] + 1, d[3]) | (code_idents(d[2], d[2] + 1) - {n}) for n, d in defs.items()}
roots = {"entrypoint"}
for f in OTHER:
    if not os.path.exists(f): continue
    code = "\n".join(c for p, c in lean_split(open(f, encoding="utf-8").read().split("\n")))
    roots |= {m for m in re.findall(r"\bLauncher\.([A-Za-z_][A-Za-z0-9_']*)", code) if m in defs}
    if re.search(r"^\s*open\b[^\n]*\bCompanions\.Launcher\b", code, re.M): roots |= idents_of(code) & set(defs)
reach = set(); todo = [r for r in roots if r in defs]
while todo:
    n = todo.pop()
    if n in reach: continue
    reach.add(n); todo += [u for u in uses[n] if u in defs and u not in reach]
ext_reached = set()
for n in reach:
    d = defs[n]
    for k in range(d[2] - 1, d[3] - 1):
        ext_reached |= {t for t in IDENT.findall(re.sub(r'"[^"]*"', " ", lsplit[k][1])) if "." in t and t.split(".")[0] not in defs}
def stmt_code(d):
    txt = []
    for k in range(d[2] - 1, d[3] - 1):
        c = lsplit[k][1]
        if ":=" in c: txt.append(c.split(":=")[0]); break
        txt.append(c)
    return " ".join(txt)
def ret_type(d):
    hdr = " ".join(lsplit[k][1] for k in range(d[2] - 1, min(d[3] - 1, d[2] + 3)))
    m = re.search(r"\)\s*:\s*([^:=]+?)\s*:=", hdr) or re.search(r"^\S*\s*" + re.escape(d[1]) + r"\s*:\s*([^:=]+?)\s*:=", hdr.strip())
    return m.group(1).strip() if m else "?"
spec = {n for n, d in defs.items() if n not in reach and (d[0] in ("structure", "inductive") or ret_type(d) in ("Nat", "Int", "Prop"))}
modeldefs = {n for n in defs if n not in reach and n not in spec}
model = {}
for n, d in thms.items():
    full = set(IDENT.findall(re.sub(r'"[^"]*"', " ", stmt_code(d))))
    ids = idents_of(stmt_code(d)) - {n}
    md = sorted((ids & set(defs)) & modeldefs)
    reached_any = bool((ids & set(defs) & reach) or (full & ext_reached))
    if md or not reached_any: model[n] = md
def label(n, tid):
    lab = f"THEOREM {tid} (`{n}`)" if tid else f"Lemma `{n}`"
    if n in model:
        lab += (", MODEL-LEVEL: no handler reaches " + " / ".join(f"`{x}`" for x in model[n])) if model[n] else ", MODEL-LEVEL: it names no function a handler reaches"
    return lab + "."
def docstring_of(d):
    k = d[2] - 2
    while k >= 0 and LL[k].startswith("@["): k -= 1
    if k < 0 or "-/" not in LL[k]: return None
    j = k
    while j >= 0 and "/--" not in LL[j]: j -= 1
    return (j + 1, k + 1) if j >= 0 else None
ops = {m.group(2): m.group(1) for m in re.finditer(r"op == (\d+) then (handle\w+)", "\n".join(c for p, c in lsplit))}
PROT = []
for a, b in [("def verifyPushPda", "LErr.notPushFeed"), ("SolanaM.require (dLen >= OracleAdapter.PythOff.minSize)", "storeU16 e EntOff.shard shard")]:
    i = next((k for k, l in enumerate(LL) if a in l), None)
    if i is None: err(f"{LEAN}: identity-rule region '{a}' not found"); continue
    PROT.append((i + 1, next(k for k in range(i, len(LL)) if b in LL[k]) + 1))

# ------------------------------------------------------------- rows (GREEN on the pinned ELF and the current test file)
pin = open("ci/elf-hashes.txt").read().split()[0]
def sha(f): return hashlib.sha256(open(f, "rb").read()).hexdigest()
cat = {}; green = {}
for s, f in SUITES.items():
    cat[s] = {m.group(1): m.group(1) + "." + m.group(2) for m in re.finditer(r"""["'`]([A-Z][A-Za-z]*\d+[a-z]?)\.([a-z0-9][a-z0-9.+-]*)["'`]""", open(f).read())}
    runs = 0; cur = None
    for line in open(SUMMARY, errors="replace"):
        m = re.match(r"^(\S+): exit 0 \| .*: (\d+) ok / 0 failed \| elf ([0-9a-f]+) ", line)
        if m: cur = m; continue
        b = re.match(r"^\s+(\S+) bind: .*\| test (\S+) ([0-9a-f]+)", line)
        if b and cur and b.group(1) == cur.group(1):
            if pin.startswith(cur.group(3)) and b.group(2) == os.path.basename(f) and sha(f).startswith(b.group(3)): runs += 1
        cur = None if b else cur
    green[s] = runs
ROWTOK = re.compile(r"\b(" + "|".join(SUITES) + r"):([A-Z][A-Za-z]*\d+[a-z]?)\b")
def row_ok(s, i):
    if i not in cat[s]: return f"{s}:{i}: no row {i} in {SUITES[s]}"
    if green[s] < 2: return f"{s}:{i}: suite {s} has {green[s]} GREEN runs on ELF {pin[:16]} with the current {SUITES[s]} (want 2)"
    return None

# ------------------------------------------------------------- cites and paths
ours_files = set(os.path.basename(f) for f in glob.glob("Companions/*.lean") + glob.glob("client/*.ts") + glob.glob("e2e/*.ts") + glob.glob("ci/*") + glob.glob("tests/*"))
pin_index = {}
if not os.path.isdir(PIN): err(f"Toly pin {PIN!r} not found (lake-manifest.json «percolator-lean» dir, or PIN_DIR)")
else:
    for f in glob.glob(PIN + "/Percolator/**/*.lean", recursive=True): pin_index.setdefault(os.path.basename(f), []).append(f)
def pin_len(b): return max(len(open(x, errors="replace").read().split("\n")) for x in pin_index[b])
CITE = re.compile(r"(?:(?<![\w/.-])([A-Za-z][\w/.-]*\.(?:lean|ts|md|sh|py|json)))?:(\d+)(?:-(\d+))?\b")
PATHTOK = re.compile(r"(?<![\w/.-])((?:logs|e2e|ci|client|docs|Companions|tests)/[\w./*<>-]*[\w*>])")
LNAME = re.compile(r"\bLauncher(?:\.lean)?(?:['\u2019]s)?:?\s+((?:`[^`]+`(?:\s*(?:/|,|and|or)\s*)?)+)")
def check_cites(f, ln, p):
    q = re.sub(r"`[^`]*`", " ", p); cur = None
    for m in re.finditer(r"\b([A-Z]{2,3}):\d+", q): err(f"{f}:{ln}: alias cite {m.group(0)} (write the file name)")
    for m in CITE.finditer(q):
        if m.group(1): cur = m.group(1)
        elif cur is None: continue   # ":N" with no file before it on the line is not a cite form we read (e.g. a ratio)
        b = os.path.basename(cur)
        if cur.startswith(("Companions/", "client/", "e2e/", "ci/", "docs/", "tests/")) or b in ours_files:
            err(f"{f}:{ln}: line cite {cur}:{m.group(2)} into this repo (lines move; cite a name)"); continue
        if not cur.endswith(".lean"): err(f"{f}:{ln}: line cite {cur}:{m.group(2)}: not a Toly pin file"); continue
        if pin_index:
            if b not in pin_index: err(f"{f}:{ln}: {cur}:{m.group(2)}: no {b} in the Toly pin {PIN}"); continue
            hi = int(m.group(3) or m.group(2))
            if hi > pin_len(b) or int(m.group(2)) > hi: err(f"{f}:{ln}: {cur}:{m.group(2)}{'-' + m.group(3) if m.group(3) else ''}: outside {b} ({pin_len(b)} lines)")
    for m in PATHTOK.finditer(p):
        pth = m.group(1).rstrip(".")
        if "<" not in pth and not glob.glob(pth): err(f"{f}:{ln}: cited path {pth} is not in the tree")
    for m in LNAME.finditer(p):   # a name cited as Launcher's ("Launcher `x`", "Launcher.lean `x` / `y`", "Launcher's `x()`", curly ’s too) is declared in Launcher.lean
        for n in re.findall(r"`([^`]*)`", m.group(1)):
            n = re.sub(r"\(.*\)$", "", n)   # a call form `x()` / `x(a, b)` names x
            if re.fullmatch(r"[A-Za-z_][\w'.]*", n) and n.split(".")[-1] not in LDECL: err(f"{f}:{ln}: Launcher name `{n}` is not declared in {LEAN}")

# ------------------------------------------------------------- 1. prose lock + theorem labels
rows = []; listing = []
thm_label = {}; docline = {}
for n, d in sorted(thms.items(), key=lambda x: x[1][2]):
    ds = docstring_of(d)
    if not ds: err(f"{LEAN}:{d[2]}: theorem {n} has no label docstring"); listing.append((LEAN, d[2], f"(no docstring for {n})")); continue
    txt = re.sub(r"\s+", " ", " ".join(lsplit[k - 1][0] for k in range(ds[0], ds[1] + 1))).strip()
    m = re.match(r"THEOREM (\d+[a-z]?) \(", txt); tid = m.group(1) if m else None
    if tid:
        if tid in thm_label: err(f"{LEAN}:{ds[0]}: THEOREM {tid} labels {thm_label[tid]} and {n}")
        thm_label[tid] = n
    if txt != label(n, tid):
        err(f"{LEAN}:{ds[0]}: docstring of {n} is not its label: want '{label(n, tid)}'"); listing.append((LEAN, ds[0], txt))
    for k in range(ds[0], ds[1] + 1): docline[k] = n
opdoc = set()
for h, nr in ops.items():
    if h in defs:
        ds = docstring_of(defs[h])
        if ds:
            txt = re.sub(r"\s+", " ", " ".join(lsplit[k - 1][0] for k in range(ds[0], ds[1] + 1))).strip()
            if txt != f"Op {nr} (`{h[6:]}`).": err(f"{LEAN}:{ds[0]}: docstring of {h} is not 'Op {nr} (`{h[6:]}`).'"); listing.append((LEAN, ds[0], txt))
            opdoc |= set(range(ds[0], ds[1] + 1))
SECTION = re.compile(r'^/-! ## [A-Z][A-Za-z ]{0,40} -/$')
TAG = re.compile(r'^\s*(?:"[^"]*"|u8|u16|u32|u64|i64|Pubkey|\[u8;\s*32\])\s*$')
for k, (p, c) in enumerate(lsplit, 1):
    if not p.strip() or k <= HEADER_END or k in docline or k in opdoc: continue
    if c.strip() and TAG.match(p): continue
    if any(a <= k <= b for a, b in PROT) and re.match(r'^\s*"[^"]*"\s*$', p): continue
    if SECTION.match(LL[k - 1]):   # a section title (a `/-!` command; the commands' count and places reach the compiled ELF)
        w = sorted({x.lower() for x in WORDS.findall(LL[k - 1])})
        if w: err(f"{LEAN}:{k}: section title uses {', '.join(w)}: {LL[k - 1]}")
        rows.append((LEAN, str(k), "section", "-", "-", LL[k - 1].strip())); continue
    err(f"{LEAN}:{k}: free prose outside the header (prose lock): {p.strip()[:100]}"); listing.append((LEAN, k, p.strip()))

# ------------------------------------------------------------- 3/4. header + client
def prose_lines():
    for k in range(1, HEADER_END + 1):
        if lsplit[k - 1][0].strip(): yield LEAN, k, lsplit[k - 1][0], "header"
    for k, (p, s) in enumerate(ts_split(src[CLIENT]), 1):
        if p.strip(): yield CLIENT, k, p, "comment"
        if s: yield CLIENT, k, s, "string"
for f, ln, p, kind in prose_lines():
    check_cites(f, ln, p)
    toks = ROWTOK.findall(p)
    for s, i in toks:
        e = row_ok(s, i)
        if e: err(f"{f}:{ln}: {e}")
    if f == CLIENT and "THEOREM" in p: err(f"{f}:{ln}: THEOREM label in client prose (name the theorem)")
    for w in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", p):
        if w in model and "MODEL-LEVEL" not in p: err(f"{f}:{ln}: names MODEL-LEVEL theorem {w} without MODEL-LEVEL")
    words = sorted({w.lower() for w in WORDS.findall(scrub(p))})
    text = re.sub(r"\s+", " ", p.strip())
    if kind == "header":
        if words: err(f"{f}:{ln}: header uses {', '.join(words)}: {text[:100]}"); listing.append((f, ln, text))
        rows.append((f, str(ln), "header", " ".join(sorted(set(m.group(1).rstrip('.') for m in PATHTOK.finditer(p)))) or "-", "-", text))
        continue
    adv = sorted({w.lower() for w in ADVICE.findall(scrub(p))}) if kind == "string" else []
    if words or adv:
        err(f"{f}:{ln}: {'client string' if kind == 'string' else 'property word'} ({', '.join(words + adv)}): {text[:100]}"); listing.append((f, ln, text))
    elif kind == "string" and REASON.search(src[f][ln - 1]): rows.append((f, str(ln), "reason", " ".join(f"{s}:{i}" for s, i in toks) or "-", "-", text))
    elif toks: rows.append((f, str(ln), "rows", " ".join(f"{s}:{i}" for s, i in toks), "-", text))
for n, d in sorted(thms.items(), key=lambda x: x[1][2]):
    tid = next((k for k, v in thm_label.items() if v == n), None)
    st = ("theorem-MODEL-LEVEL" + (":" + ",".join(model[n]) if model[n] else ":names-no-reached-function")) if n in model else "theorem"
    rows.append((LEAN, str(d[2]), st, f"thm:{n}", f"THEOREM {tid}" if tid else "lemma", re.sub(r"\s+", " ", stmt_code(d)).strip()))

# ------------------------------------------------------------- 5. TSV
hdr = "file\tline\tstatus\tevidence\twords\ttext\n"
body = "".join("\t".join(r) + "\n" for r in rows)
mode = sys.argv[1] if len(sys.argv) > 1 else "check"
if mode == "list":
    for f, ln, p in listing: print(f"{f}:{ln}: {p}")
    print(f"{len(listing)} lines to fix"); sys.exit(0)
if mode == "gen": open(TSV, "w").write(hdr + body)
elif not os.path.exists(TSV) or open(TSV).read() != hdr + body: err(f"{TSV} differs from the text at HEAD (run: python3 ci/launcher_claims.py gen)")
ml = sorted(model)
print(f"launcher claims: {sum(r[2] == 'header' for r in rows)} header lines, {sum(r[2] == 'rows' for r in rows)} client row-cite lines, "
      f"{sum(r[2] == 'reason' for r in rows)} client reason strings, {len(thms)} theorems ({len(ml)} MODEL-LEVEL: {' '.join(ml)}); "
      f"{len(reach)} of {len(defs)} launcher functions reached from the handlers; GREEN runs: " + " ".join(f"{s}={green[s]}" for s in SUITES))
if errs:
    for e in errs: print("FAIL", e)
    print(f"launcher claims: {len(errs)} errors"); sys.exit(1)
print("launcher claims OK")
