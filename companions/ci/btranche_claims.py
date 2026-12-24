#!/usr/bin/env python3
"""BufferTranche PROSE LOCK (lane beta/bt-text, r12; modelled on ci/custody_claims.py PROSE LOCK). Run by ci/check-btranche-claims.sh.

Why: councils r8-r11 kept failing BufferTranche on staker-facing sentences that promised more than the code (exit liveness, "takes every
loss first", "no staker loses anything") plus a lexical check whose completeness reviewers broke (exempt theorem comments, canon blocks and
fences; ids bound by existence only). This check does not try to be complete about meaning. It makes every comment line and every string /
template / regex LITERAL of the sources REGISTERED, so no such literal can appear, change or stay after a deletion without a diff in
ci/btranche-prose.tsv that a reviewer reads. It reads SOURCE, not output: text that the client builds without a letter-bearing literal
(String.fromCharCode, a decoded blob), and a registered literal that the client never shows (dropped or overwritten before it is returned), are outside
this literal lock. Two things narrow that gap; neither closes it. (1) The CODE rows below make every code edit of the client a lock diff. (2)
e2e/btranche-render-unit.ts, run by ci/check-btranche-client-unit.sh, runs the client's text-building exports over the scenario inputs it lists and
checks that each client entry of ci/btranche-required.txt is rendered where it must be, that every rendered line is a registered literal filled
with values, and that the staker path's deposit words (minJunior, minShares) equal an independent model; text or words that depend on an input
outside those scenarios are not checked there. The script applies the attacker probes P1 (r13) and P2, P3, P5, P6 (r16 pre-review) to a temp copy of
the client and requires the render test to fail on each; ci/test-btranche-claims.py requires this lock to refuse each of them.

What is locked (no exemption of any kind, no canon block, no fence, no theorem docstring):
  - every comment line and docstring line of Companions/BufferTranche.lean, BufferTrancheVerify.lean, BufferTrancheRefine.lean;
  - every comment line of client/btranche.ts and every string literal of it that contains a letter (so a split literal cannot hide).
  - (r16) every top-level statement of client/btranche.ts as a CODE row (below).
Each is a row of ci/btranche-prose.tsv: file, kind (doc | cmt | str | rx | code), class, exact text (whitespace collapsed). Classes:
  PLAIN    describes code or layout. May not carry a claim: the TOPIC+ABSOLUTE rule (below) must not flag its sentence.
  POINTER  points at the canonical text (docs/btranche-design.md section 7.1 JUNIOR-RELEASE, section 8.1 EXIT-LIVENESS / STAKER-RISK).
           Must contain one of those names.
  CL-a,CL-b  a claim line backed by rows of the claims table in docs/btranche-design.md (section 9).
An unregistered line, an edited line, a lock row with no line (stale) and a class that does not fit all fail.
Rules on top of the lock:
  1. TOPIC+ABSOLUTE: a sentence that is about exit/withdraw/payout/release/freeze/loss/value and carries an absolute or quantifier needs a
     CL id of the table (a `[CL-x]` token in Lean text, the row's class in the client). A `[CL-x]` token needs the id in the row's class.
  2. PROTECTION HEADLINES (r11 #1): a sentence that promises protection (takes every loss, no staker loses, protected, ...) must carry the scope
     (a pointer to section 8.1 / STAKER-RISK / EXIT-LIVENESS in the same sentence).
  3. THEOREM DOCSTRINGS: the comment directly above `theorem|lemma NAME` is exactly "`NAME`: the statement is the signature below." (no paraphrase,
     so no dropped premise).
  4. CLAIMS TABLE: each CL row names a theorem or a test row. For a theorem the table quotes the theorem's SIGNATURE (binders and conclusion,
     comments stripped, whitespace collapsed) and the check compares it with the Lean source; for a row, the table quotes the assertion text and
     the check finds it in the test file. Every row is used by a locked line; every id used exists.
  5. REQUIRED: the staker disclosure substrings of ci/btranche-required.txt must occur in a client string literal (delete one and it fails).
  6. The design doc is the canonical spec and is NOT locked; the check requires the claims table, the three canonical blocks and each of
     X1-X11 and D1 in the EXIT-LIVENESS block to exist exactly once. Line cites into BufferTranche*.lean / client/btranche.ts are refused.
CODE rows (r16, pre-review F1): every top-level statement of client/btranche.ts is also a row of kind `code`, "NAME sha256:HEX", the sha256 of its tokens as
the TypeScript parser reads them (comments and whitespace dropped). So no code edit of the client, with or without a literal (a line dropped by a
condition on the slot or the gate, a minShares or minJunior word changed), passes without a diff in ci/btranche-prose.tsv that names the statement.
SCOPE of the code rows: client/btranche.ts only. Its imports are outside this lock: `marketIdentity` / `parseMarketRecord` of client/launcher.ts
(verifyTranche's market-identity problems; the Launcher add-on's own checks cover that file) and the four percolator-cli-local decoders
(parseInsPool, parseModuleInsReceipt, deriveInsPool, parseMarket; not in this repo, stubbed by ci/check-btranche-client-unit.sh).
LIMIT: the lock proves that literal text and client code did not change unseen. It does not prove that a line is shown, that changed code is right, or
that a line is true (rule 5 is presence in a literal only): a regenerated lock passes whatever the code does. What is shown, and the deposit words, are
checked by e2e/btranche-render-unit.ts for the scenario inputs it lists (a grid of versions, slots, gates, ...), not for every input; review does the rest.
Modes: check (default; includes `crosscheck`) | crosscheck (the lexer against the real TypeScript scanner, below) | draft (print rows for lines not in the lock) | regen (rewrite the lock keeping classes of unchanged lines; new and changed lines
come out as PLAIN, then flagged lines still fail until classified by hand) | list (flagged sentences) | selftest <text> (exit 1 when flagged).
"""
import re, os, sys, collections

ROOT = os.environ.get("BT_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
LEAN = ["Companions/BufferTranche.lean", "Companions/BufferTrancheVerify.lean", "Companions/BufferTrancheRefine.lean"]
CLIENT = "client/btranche.ts"
DOC = "docs/btranche-design.md"
LOCK = "ci/btranche-prose.tsv"
REQUIRED = "ci/btranche-required.txt"
CANON = ["JUNIOR-RELEASE", "EXIT-LIVENESS", "FRESH-DEX-RECREATE"]
TABLE_BEGIN, TABLE_END = "<!-- claims:begin -->", "<!-- claims:end -->"
THM_DOC = "`%s`: the statement is the signature below."

TOPIC = re.compile(r"\b(exits?|exiting|exited|withdraw\w*|payouts?|pay|pays|paid|payment|release[sd]?|releasing|freez\w*|frozen|loss(?:es)?|lose|loses|lost|"
                   r"liveness|redeem\w*|redemption|value|values|funds|stuck|burn\w*|refus\w*|complet\w*|leave|leaves|leaving|locked|amount|amounts|"
                   r"wind-?down|winddown|protect\w*|junior|takes?|taking|took|capital|cushion|bond|final)\b", re.I)
ABSOLUTE = re.compile(r"(?<![.\-/])\b(always|never|ever|forever|whatever|whoever|whenever|wherever|regardless|irrespective|no matter|"
                      r"at all|at once|only|complete[sd]?|completely|any|anyone|anything|anybody|anywhere|anytime|every|everyone|everything|"
                      r"all|whole|entire|entirely|fully|guarantee[sd]?|assured?|cannot|can't|can’t|can ?not|unable|impossible|"
                      r"none|nobody|nothing|no one|no longer|unconditional\w*|invariabl\w*|without exception|in every case|in any case|"
                      r"under any|at any time|instant\w*|permanent\w*|unfailing|safe|safely|will land|will go through|goes? through)\b", re.I)
PROT = re.compile(r"(takes? every loss|every loss|loses? anything|no staker lose|never lose|protect\w*|\bcovered\b|covers? every|"
                  r"junior first|loss(?:es)? first|nothing is lost|no loss)", re.I)
SCOPE = re.compile(r"(section 8\.1|STAKER-RISK|EXIT-LIVENESS|section 7\.1|JUNIOR-RELEASE)")
POINTER = re.compile(r"(docs/btranche-design\.md|section 7\.1|section 8\.1|JUNIOR-RELEASE|EXIT-LIVENESS|STAKER-RISK|FRESH-DEX RE-CREATE|section 7\.2)")
ID = re.compile(r"\[(CL-[A-Za-z0-9_.-]+)\]")
CITE = re.compile(r"\b(BufferTranche(?:Verify|Refine)?\.lean|btranche\.ts|btranche-design\.md):(\d+)")

errs = []
DECLS = {}   # path -> [(line, "code", "NAME sha256:HEX")] from the TypeScript parser (r16 CODE rows), filled by ts_ground_truth
def err(m): errs.append(m)
def norm(s): return re.sub(r"\s+", " ", s).strip()

def scrub(p):
    p = re.sub(r"`([^`]*)`", lambda m: m.group(0)[1:-1] if re.search(r"\b[A-Za-z]{2,}\s+[A-Za-z]{2,}\b", m.group(1)) else " ", p)
    return re.sub(r"\b[\w./-]+\.(?:lean|ts|md|sh|py|txt|tsv)\b", " ", p)

def is_flagged(frag, ctx):
    return bool(TOPIC.search(scrub(ID.sub(" ", ctx))) and ABSOLUTE.search(scrub(ID.sub(" ", frag))))

def sentences(text):
    text = norm(text); d = 0; t2 = []
    for ch in text:
        d += (ch == "(") - (ch == ")" and d > 0)
        t2.append("," if (ch == ";" and d > 0) else ch)
    text = "".join(t2); out = []
    for whole in re.split(r"(?<=[.?!])\s+(?=[A-Z0-9(\"'`*-])", text):
        whole = whole.strip()
        for part in re.split(r"(?<=;)\s+", whole):
            if part.strip(): out.append((part.strip(), whole))
    return out

# ---------------------------------------------------------------- extraction
def lean_prose(lines):
    """per line: comment text of a Lean file (nested /- -/, `--`); None for code lines. Lean string literals are not prose."""
    out = []; depth = 0
    for t in lines:
        prose = []; i = 0; n = len(t); instr = False; was = depth > 0
        while i < n:
            if depth > 0:
                if t.startswith("/-", i): depth += 1; i += 2; continue
                if t.startswith("-/", i): depth -= 1; i += 2; continue
                prose.append(t[i]); i += 1; continue
            if instr:
                if t[i] == "\\": i += 2; continue
                if t[i] == '"': instr = False
                i += 1; continue
            if t[i] == '"': instr = True; i += 1; continue
            if t.startswith("/-", i):
                depth += 1; i += 2
                if i < n and t[i] in "-!": i += 1
                was = True; continue
            if t.startswith("--", i): prose.append(("\x01" if t[:i].strip() else "") + t[i + 2:]); break
            i += 1
        out.append("".join(prose) if (prose or was) else None)
    return out

def ts_scan(lines):
    """[(line no, kind, text)]: comment text per line (kind cmt), every string / template literal (kind str) and every regex literal (kind rx), WITHOUT the
    letter filter (ts_items applies it; the cross-check against the TypeScript scanner compares the unfiltered lists).
    A char-level lexer over the whole file (r13, council r12 #2): template literals span lines and nest (`${ ... `inner` ... }`; the item is the outer
    literal's raw text, inner literals included), and a backslash at the end of a line continues a '...' or "..." literal onto the next line (the
    continued literal is one item, without the line break).
    r14 (council r13 MED-1, third lexer bypass): a `/` starts a regex literal unless the previous token ends an operand (identifier, number, string,
    template, regex, `)` that does not close if/while/for/with, `]`, postfix `x!` / `x++` / `x--`); so `[/'/]`, and a regex after `return`, `;`, `{`, `}`, `=>`
    or at the start of a line, are read as regexes, and a regex literal is an item (kind rx). That is a heuristic: `ci/btranche_tsscan.mjs` +
    `crosscheck` compare the result with the real TypeScript scanner on every run, so a case the heuristic gets wrong fails there."""
    src = "\n".join(lines); n = len(src)
    items = []; cm = []; st = {"line": 1, "blk": False}
    def flush():   # end of a source line: its comment text becomes an item (as the per-line lexer did)
        raw = "".join(cm); cm.clear()
        txt = norm(re.sub(r"^\s*\*+\s?", "", raw) if st["blk"] or raw.lstrip().startswith("*") else raw)
        if txt: items.append((st["line"], "cmt", txt))
        st["line"] += 1
    def skip_str(i, qc):
        """i just after the opening quote of a ' or " literal; returns (index after the literal, raw content or None when unterminated)."""
        cur = []
        while i < n:
            c = src[i]
            if c == "\\":
                if i + 1 < n and src[i + 1] == "\n": st["line"] += 1; i += 2; continue
                cur.append(src[i:i + 2]); i += 2; continue
            if c == qc: return i + 1, "".join(cur)
            if c == "\n": return i, None
            cur.append(c); i += 1
        return i, None
    def scan_tmpl(i):
        """i just after an opening backtick; returns (index after the closing backtick, raw content with `${...}` kept verbatim)."""
        cur = []
        while i < n:
            c = src[i]
            if c == "\\":
                if i + 1 < n and src[i + 1] == "\n": st["line"] += 1; i += 2; continue
                cur.append(src[i:i + 2]); i += 2; continue
            if c == "`": return i + 1, "".join(cur)
            if c == "\n": cur.append(" "); st["line"] += 1; i += 1; continue
            if src.startswith("${", i):
                cur.append("${"); i += 2; d = 0
                while i < n:
                    c = src[i]
                    if c == "{": d += 1
                    elif c == "}":
                        if d == 0: cur.append("}"); i += 1; break
                        d -= 1
                    elif c in "\"'":
                        j, raw = skip_str(i + 1, c); cur.append(src[i:j]); i = j; continue
                    elif c == "`":
                        j, raw = scan_tmpl(i + 1); cur.append("`" + (raw or "") + "`"); i = j; continue
                    elif c == "\n": st["line"] += 1
                    cur.append(c); i += 1
                continue
            cur.append(c); i += 1
        return i, "".join(cur)
    i = 0
    operand = False; lastword = ""; parens = []   # regex-vs-division state: the previous token ends an operand; the last identifier; `(` stack (True: closes a control paren)
    KW = {"return", "typeof", "case", "in", "of", "delete", "void", "throw", "new", "else", "do", "instanceof", "yield", "await"}
    CTRL = {"if", "while", "for", "with"}
    while i < n:
        c = src[i]
        if st["blk"]:
            if src.startswith("*/", i): st["blk"] = False; i += 2; continue
            if c == "\n": flush(); i += 1; continue
            cm.append(c); i += 1; continue
        if c == "\n": flush(); i += 1; continue
        if src.startswith("/*", i): st["blk"] = True; i += 2; continue
        if src.startswith("//", i):
            j = src.find("\n", i); j = n if j < 0 else j
            cm.append(src[i + 2:j]); i = j; continue
        if c in "\"'":
            q0 = st["line"]; j, raw = skip_str(i + 1, c)
            if raw is not None: items.append((q0, "str", norm(raw)))
            i = j; operand = True; lastword = ""; continue
        if c == "`":
            q0 = st["line"]; j, raw = scan_tmpl(i + 1); items.append((q0, "str", norm(raw)))
            i = j; operand = True; lastword = ""; continue
        if c == "/" and not operand:
            j = i + 1; incls = False
            while j < n and src[j] != "\n":
                if src[j] == "\\": j += 2; continue
                if src[j] == "[": incls = True
                elif src[j] == "]": incls = False
                elif src[j] == "/" and not incls: break
                j += 1
            if j < n and src[j] == "/":
                j += 1
                while j < n and (src[j].isalnum() or src[j] in "_$"): j += 1
                items.append((st["line"], "rx", norm(src[i:j]))); i = j; operand = True; lastword = ""; continue
        if c.isspace(): i += 1; continue
        if c.isalnum() or c in "_$":
            j = i
            while j < n and (src[j].isalnum() or src[j] in "_$"): j += 1
            lastword = src[i:j]; i = j; operand = lastword not in KW; continue
        if c in "+-" and src.startswith(c * 2, i): i += 2; lastword = ""; continue   # `x++` leaves an operand, `++x` an operator: operand keeps its value
        if c == "!" and operand and not src.startswith("!=", i): i += 1; lastword = ""; continue   # `x!` (non-null assertion)
        if c == "(": parens.append(lastword in CTRL); operand = False; lastword = ""; i += 1; continue
        if c == ")":
            ctrl = parens.pop() if parens else False
            operand = not ctrl; lastword = ""; i += 1; continue
        operand = c == "]"; lastword = ""; i += 1
    flush()
    return items

def ts_items(lines):
    """the locked items of the client: every comment line, every string / template literal with a letter, every regex literal with a letter."""
    return [(no, k, t) for no, k, t in ts_scan(lines) if k == "cmt" or re.search(r"[A-Za-z]", t)]

# ---------------------------------------------------------------- ground truth: the real TypeScript scanner
TSSCAN = "ci/btranche_tsscan.mjs"
def ts_ground_truth(path):
    """the unfiltered item list the real TypeScript scanner / parser (the pinned `typescript` npm package) yields for `path`, in the form of ts_scan,
    or (None, message) when it cannot be obtained (no node, no typescript: that is a failure, never a skip)."""
    import json, subprocess, shutil
    lib = os.environ.get("BT_TSLIB") or os.path.join(ROOT, "node_modules", "typescript", "lib", "typescript.js")
    node = shutil.which("node")
    if not node: return None, "node is not installed (CI: actions/setup-node)"
    if not os.path.isfile(lib): return None, f"{lib} missing: run `npm ci --ignore-scripts` in companions (typescript is pinned in package.json)"
    scan = os.path.join(os.path.dirname(os.path.abspath(__file__)), "btranche_tsscan.mjs")
    r = subprocess.run([node, scan, lib, path], capture_output=True, text=True)
    if r.returncode != 0: return None, f"{TSSCAN} failed: {r.stderr[-300:]}"
    d = json.loads(r.stdout)
    if d["parseErrors"]: return None, f"typescript reports parse errors in {path}: {d['parseErrors'][:2]}"
    DECLS[path] = [(x["line"], "code", f"{x['name']} sha256:{x['sha']}") for x in d.get("decls", [])]
    out = []; cm = collections.OrderedDict()
    for it in d["items"]:
        if it["k"] == "str": out.append((it["line"], "str", norm(re.sub(r"\\\n", "", it["text"]))))
        elif it["k"] == "rx": out.append((it["line"], "rx", norm(it["text"])))
        else:
            ent = cm.setdefault(it["line"], ["", False]); ent[0] += it["text"]; ent[1] = ent[1] or bool(it.get("open"))
    for line, (raw, blk) in cm.items():
        txt = norm(re.sub(r"^\s*\*+\s?", "", raw) if blk or raw.lstrip().startswith("*") else raw)
        if txt: out.append((line, "cmt", txt))
    try: pin = json.load(open(os.path.join(ROOT, "package.json")))["devDependencies"]["typescript"]
    except Exception as e: return None, f"package.json does not pin typescript in devDependencies ({e})"
    if d["ts"] != pin: return None, f"typescript {d['ts']} is installed, package.json pins {pin} (npm ci)"
    return out, d["ts"]

def crosscheck(path):
    """council r13 MED-1: every string literal, template literal, regex literal and comment line the real TypeScript scanner yields must be exactly the
    set the Python lexer extracts (line, kind, text); any difference is an error."""
    truth, ver = ts_ground_truth(path)
    if truth is None: err(f"lexer cross-check: {ver}"); return 0
    mine = collections.Counter(ts_scan(open(path, encoding="utf-8").read().split("\n"))); want = collections.Counter(truth)
    for (no, k, t), c in sorted((want - mine).items()): err(f"lexer cross-check {path}:{no}: TypeScript {ver} sees a {k} that the Python lexer does not extract: {t[:110]}")
    for (no, k, t), c in sorted((mine - want).items()): err(f"lexer cross-check {path}:{no}: the Python lexer extracts a {k} that TypeScript {ver} does not see: {t[:110]}")
    return len(truth)

def lean_items(path):
    L = open(path, encoding="utf-8").read().split("\n"); P = lean_prose(L)
    return L, P, [(no, "doc", norm(p.replace("\x01", ""))) for no, p in enumerate(P, 1) if p is not None and norm(p.replace("\x01", ""))]

def code_of_lean(text):
    """the Lean source with comments removed (strings kept), blank lines dropped."""
    out = []; depth = 0; instr = False; i = 0; n = len(text)
    while i < n:
        c = text[i]
        if depth > 0:
            if text.startswith("/-", i): depth += 1; i += 2; continue
            if text.startswith("-/", i): depth -= 1; i += 2; continue
            if c == "\n": out.append("\n")
            i += 1; continue
        if instr:
            out.append(c)
            if c == "\\": out.append(text[i + 1]); i += 2; continue
            if c == '"': instr = False
            i += 1; continue
        if c == '"': instr = True; out.append(c); i += 1; continue
        if text.startswith("/-", i): depth += 1; i += 2; continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n": i += 1
            continue
        out.append(c); i += 1
    return "".join(out)

def signature(code, name):
    """text after `theorem NAME` up to the `:=` at bracket depth 0, whitespace collapsed (binders, premises, conclusion)."""
    m = re.search(r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+(?:[\w.]*\.)?" + re.escape(name) + r"(?![\w'])", code)
    if not m: return None
    i = m.end(); d = 0; s = code[i:]
    for k, ch in enumerate(s):
        if ch in "([{⟨": d += 1
        elif ch in ")]}⟩": d -= 1
        elif ch == ":" and d == 0 and s[k:k + 2] == ":=": return norm(s[:k])
    return None

# ---------------------------------------------------------------- the lock
def read_lock():
    rows = []
    if not os.path.exists(LOCK): err(f"{LOCK}: missing"); return rows
    for k, line in enumerate(open(LOCK, encoding="utf-8"), 1):
        if k == 1 or not line.strip(): continue
        p = line.rstrip("\n").split("\t")
        if len(p) != 4: err(f"{LOCK}:{k}: want 4 columns (file, kind, class, text), got {len(p)}"); continue
        rows.append((k, *p))
    return rows

def classes_ok(cls):
    return cls in ("PLAIN", "POINTER") or all(re.fullmatch(r"CL-[A-Za-z0-9_.-]+", x) for x in cls.split(",")) and cls.startswith("CL-")

def load_table():
    rows = {}
    L = open(DOC, encoding="utf-8").read().split("\n")
    if L.count(TABLE_BEGIN) != 1 or L.count(TABLE_END) != 1: err(f"{DOC}: claims table markers must each appear exactly once"); return rows
    a, b = L.index(TABLE_BEGIN), L.index(TABLE_END)
    code = "\n".join(code_of_lean(open(f, encoding="utf-8").read()) for f in LEAN if os.path.exists(f))
    for t in L[a + 1:b]:
        if not t.startswith("|") or re.match(r"\|\s*-", t) or re.match(r"\|\s*id\s*\|", t): continue
        c = [x.strip() for x in t.strip().strip("|").split("|")]
        if len(c) != 4 or not re.fullmatch(r"CL-[A-Za-z0-9_.-]+", c[0]): err(f"{DOC}: bad claims row (want | id | target | statement | what it backs |): {t[:90]}"); continue
        if c[0] in rows: err(f"{DOC}: duplicate claims id {c[0]}"); continue
        stmt = c[2]
        if stmt.startswith("`") and stmt.endswith("`") and stmt.count("`") == 2: stmt = stmt[1:-1]
        stmt = norm(stmt)
        m = re.fullmatch(r"theorem `([\w.']+)`", c[1])
        if m:
            nm = m.group(1).split(".")[-1]; sig = signature(code, nm)
            if sig is None: err(f"{DOC}: {c[0]}: theorem {nm} not found in Companions/BufferTranche*.lean")
            elif sig != stmt: err(f"{DOC}: {c[0]}: the quoted statement is not the signature of {nm}.\n    quoted:    {stmt}\n    signature: {sig}")
        else:
            m = re.fullmatch(r"row `([\w./-]+)` `([^`]+)`", c[1])
            if not m: err(f"{DOC}: {c[0]}: target must be: theorem `name` | row `file` `row id`"); continue
            if not os.path.isfile(m.group(1)): err(f"{DOC}: {c[0]}: file {m.group(1)} missing"); continue
            src = open(m.group(1), encoding="utf-8").read()
            if m.group(2) not in src: err(f"{DOC}: {c[0]}: row {m.group(2)} not in {m.group(1)}")
            elif not stmt or norm(stmt) not in norm(src): err(f"{DOC}: {c[0]}: the quoted assertion text is not in {m.group(1)}: {stmt[:100]}")
        rows[c[0]] = c
    return rows

def check_exit_table():
    """Orchestrator steer st89f1a7 (24 Dec): the exit-refusal table of section 8.1 (block EXIT-TESTED) is checked against the code, the test rows and the limits file."""
    L = open(DOC, encoding="utf-8").read()
    m = re.search(r"<!-- canon:begin EXIT-TESTED -->(.*?)<!-- canon:end EXIT-TESTED -->", L, re.S)
    if not m: err(f"{DOC}: block EXIT-TESTED missing"); return
    code = "\n".join(open(f, encoding="utf-8").read() for f in LEAN if os.path.isfile(f))
    rows = [[c.strip() for c in l.strip().strip("|").split("|")] for l in m.group(1).split("\n") if l.startswith("| ") and not l.startswith("| Item") ]
    if len(rows) < 9: err(f"{DOC}: EXIT-TESTED has {len(rows)} rows (need the 9 tested refusals)")
    codes = set(); items = set()
    for r in rows:
        if len(r) != 6: err(f"{DOC}: EXIT-TESTED row has {len(r)} cells (need 6): {r[:2]}"); continue
        item, cond, cd, fnm, test, fil = r; items.add(item)
        cm = re.fullmatch(r"(\w+)(?: (\d{4}))?", cd)
        if not cm: err(f"{DOC}: EXIT-TESTED {test}: code cell '{cd}' is not 'name NNNN' or a builtin name"); continue
        if cm.group(2):
            codes.add(cm.group(2))
            if not re.search(r"def %s\s*:\s*UInt64 := %s\b" % (cm.group(1), cm.group(2)), code): err(f"{DOC}: EXIT-TESTED {test}: BErr.{cm.group(1)} is not {cm.group(2)} in BufferTranche.lean")
        elif f"Err.{cm.group(1)}" not in code: err(f"{DOC}: EXIT-TESTED {test}: builtin Err.{cm.group(1)} not used in BufferTranche.lean")
        if not re.search(r"def %s\b" % re.escape(fnm), code): err(f"{DOC}: EXIT-TESTED {test}: function {fnm} not defined in BufferTranche.lean")
        if not os.path.isfile(fil): err(f"{DOC}: EXIT-TESTED {test}: file {fil} missing"); continue
        src = open(fil, encoding="utf-8", errors="replace").read()
        if fil.endswith(".rs"):
            if not re.search(r"fn %s\s*\(" % re.escape(test), src): err(f"{DOC}: EXIT-TESTED {test}: no test fn of that name in {fil}")
            if cd.split()[-1].isdigit() and ("ERR_BAD_IM_RECEIPT" if cd.endswith("1064") else "ERR_PIN_MISMATCH") not in src: err(f"{DOC}: EXIT-TESTED {test}: {fil} does not assert code {cd}")
        elif not re.search(r"(?m)^ok   %s:" % re.escape(test), src): err(f"{DOC}: EXIT-TESTED {test}: no 'ok   {test}:' line in {fil}")
        elif cd.split()[-1].isdigit() and f"{cd.split()[-1]}" not in "\n".join(l for l in src.split("\n") if l.startswith(f"ok   {test}:")): err(f"{DOC}: EXIT-TESTED {test}: the ok line does not show code {cd.split()[-1]}")
    for need in ("X1", "X5", "X10", "X12"):
        if need not in items: err(f"{DOC}: EXIT-TESTED has no row for {need}")
    lim = open("docs/btranche-known-limits.md", encoding="utf-8").read()
    lm = re.search(r"\*\*Exit refusals that move no value:\*\*(.*?)\*\*An amount of 0", lim, re.S)
    if not lm: err("docs/btranche-known-limits.md: limit 7 (Exit refusals that move no value) not found"); return
    for c in sorted(set(re.findall(r"\b(10\d\d)\b", lm.group(1)))):
        if c not in codes: err(f"docs/btranche-known-limits.md: limit 7 names {c}, which has no row in EXIT-TESTED of {DOC}")
    for c in sorted(codes):
        if c in ("1077", "1071", "1080", "1064", "1061") and c not in lm.group(1): err(f"docs/btranche-known-limits.md: limit 7 does not name {c}, a tested exit refusal of {DOC} EXIT-TESTED")

def doc_structure():
    L = open(DOC, encoding="utf-8").read().split("\n"); seen = {}; inblk = None; xs = collections.Counter(); fence = False
    for no, t in enumerate(L, 1):
        m = re.match(r"\s*<!-- canon:(begin|end) ([A-Z-]+) -->\s*$", t)
        if m:
            if m.group(1) == "begin": seen[m.group(2)] = seen.get(m.group(2), 0) + 1; inblk = m.group(2)
            else: inblk = None
            continue
        if inblk == "EXIT-LIVENESS":
            m = re.match(r"\s*(?:- )?(X\d+|D\d+) ", t)
            if m: xs[m.group(1)] += 1
    for nm in CANON:
        if seen.get(nm, 0) != 1: err(f"{DOC}: canonical block {nm} appears {seen.get(nm, 0)} times (need exactly 1)")
    for i in range(1, 13):
        if xs["X%d" % i] != 1: err(f"{DOC}: STAKER-RISK item X{i} appears {xs['X%d' % i]} times in the EXIT-LIVENESS block (need exactly 1, as '  - X{i} ')")
    if xs["D1"] != 1: err(f"{DOC}: deposit item D1 appears {xs['D1']} times in the EXIT-LIVENESS block (need exactly 1, as '  D1 ')")
    blk = re.search(r"<!-- canon:begin EXIT-LIVENESS -->(.*?)<!-- canon:end EXIT-LIVENESS -->", "\n".join(L), re.S)
    if not blk or "STAKER-RISK" not in blk.group(1): err(f"{DOC}: the EXIT-LIVENESS block must name the STAKER-RISK list")
    for no, t in enumerate(L, 1):
        for m in CITE.finditer(t): err(f"{DOC}:{no}: line cite {m.group(0)} (lines move; name the function or theorem instead)")

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "check"
    if mode == "selftest":
        t = sys.argv[-1]; sys.exit(1 if is_flagged(t, t) or (PROT.search(t) and not SCOPE.search(t)) else 0)
    if mode == "crosscheck":
        n = crosscheck(CLIENT)
        if errs: print("\n".join(errs[:60])); print(f"FAIL: lexer cross-check, {len(errs)} difference(s)"); sys.exit(1)
        print(f"OK: lexer cross-check, {n} string / template / regex / comment items of {CLIENT} equal the TypeScript scanner's"); return
    lock = read_lock(); table = load_table(); doc_structure(); check_exit_table(); crosscheck(CLIENT)
    # ---- source items
    src = collections.OrderedDict(); per = {}     # file -> [(line, kind, text)] ; per-line effective text for sentence scans
    for f in LEAN:
        if not os.path.exists(f): err(f"{f}: missing"); continue
        L, P, items = lean_items(f); src[f] = items; per[f] = (L, P)
    cl = open(CLIENT, encoding="utf-8").read().split("\n"); src[CLIENT] = ts_items(cl)
    # r16 (pre-review F1): CODE rows, one per top-level statement of the client (its token sha256). A code edit that adds no literal (String.fromCharCode,
    # a condition on the slot or the gate, a changed bound) changes one; no code row means no check (that is a failure, never a skip).
    if not DECLS.get(CLIENT): err(f"{CLIENT}: no CODE rows from the TypeScript parser (ci/btranche_tsscan.mjs decls)")
    src[CLIENT] = src[CLIENT] + DECLS.get(CLIENT, [])
    # ---- match against the lock (multiset)
    want = collections.defaultdict(list)   # (file, kind, text) -> [(lockline, class)]
    for k, f, kind, cls, txt in lock:
        if not classes_ok(cls): err(f"{LOCK}:{k}: bad class {cls!r} (PLAIN | POINTER | CL-id[,CL-id])"); continue
        if kind == "code" and (f != CLIENT or cls != "PLAIN"): err(f"{LOCK}:{k}: a code row is for {CLIENT} only and has class PLAIN"); continue
        want[(f, kind, txt)].append((k, cls))
    cls_of = {}   # (file, line) -> class of that item
    used_lock = set()
    for f, items in src.items():
        cnt = collections.Counter()
        for no, kind, txt in items:
            key = (f, kind, txt); cnt[key] += 1
            rows = want.get(key, [])
            if cnt[key] > len(rows): err(f"{f}:{no}: {kind} not registered in {LOCK}: {txt[:130]}"); continue
            k, cls = rows[cnt[key] - 1]; used_lock.add(k); cls_of[(f, no, kind, txt)] = cls
            if any(c != cls for _, c in rows): err(f"{LOCK}:{k}: the same text is registered with different classes: {txt[:80]}")
    for k, f, kind, cls, txt in lock:
        if k not in used_lock: err(f"{LOCK}:{k}: stale row, no such {kind} in {f}: {txt[:100]}")
    # ---- class rules
    ids_used = set(); nflag = 0
    for (f, no, kind, txt), cls in cls_of.items():
        ids = cls.split(",") if cls.startswith("CL-") else []
        for i in ids:
            ids_used.add(i)
            if i not in table: err(f"{f}:{no}: class id {i} is not in the claims table of {DOC}: {txt[:90]}")
        toks = ID.findall(txt)
        for t in toks:
            if t not in ids: err(f"{f}:{no}: token [{t}] in the text but not in the row's class ({cls}): {txt[:90]}")
        if cls == "POINTER" and not POINTER.search(txt): err(f"{f}:{no}: POINTER line names no canonical place (section 7.1 / 8.1, JUNIOR-RELEASE, EXIT-LIVENESS, STAKER-RISK): {txt[:100]}")
    for i in table:
        if i not in ids_used: err(f"{DOC}: claims id {i} is used by no locked line")
    # ---- sentence rules (rule 1 and 2), per file, over consecutive prose lines
    def scan_text(f, no, text, extra=()):
        nonlocal nflag
        for s, whole in sentences(text):
            ids = ID.findall(s) + list(extra); ok_ids = [i for i in ids if i in table]
            bad = [i for i in ids if i not in table]
            for i in bad: err(f"{f}:{no}: id {i} is not in the claims table: {s[:100]}")
            if is_flagged(s, whole):
                nflag += 1
                if not ok_ids and not bad:
                    err(f"{f}:{no}: absolute/quantified claim about exit/withdraw/payout/release/freeze/loss with no claims-table id "
                        f"('{ABSOLUTE.search(scrub(ID.sub(' ', s))).group(0)}'): {s[:200]}")
            if PROT.search(s) and not SCOPE.search(whole):
                err(f"{f}:{no}: protection statement without its scope in the same sentence (a pointer to section 8.1 STAKER-RISK / EXIT-LIVENESS or section 7.1; a claims-table id does not replace it): {s[:200]}")
    def scan(f, lines):
        """lines: [(line no, text, break)] in file order; consecutive prose lines form a paragraph (a trailing comment is its own)."""
        paras = []; cur = []
        for no, txt, brk in lines:
            if not txt:
                if cur: paras.append(cur); cur = []
                continue
            s = txt.strip()
            if brk or re.match(r"([-*]|\d+\.) ", s) or s.startswith(("#", "|")):
                if cur: paras.append(cur); cur = []
            cur.append((no, s))
            if brk or s.startswith("#"): paras.append(cur); cur = []
        if cur: paras.append(cur)
        for pa in paras: scan_text(f, pa[0][0], " ".join(s for _, s in pa))
    for f in LEAN:
        if f not in per: continue
        L, P = per[f]; lines = []
        for no, p in enumerate(P, 1):
            t = norm(p.replace("\x01", "")) if p is not None else ""
            if t: t += "".join(" [%s]" % i for i in cls_of.get((f, no, "doc", t), "").split(",") if i.startswith("CL-") and "[%s]" % i not in t)
            lines.append((no, t, p is not None and p.startswith("\x01")))
        scan(f, lines)
        # theorem docstrings: exactly the label sentence
        for i, t in enumerate(L):
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected)\s+)?(?:theorem|lemma)\s+([\w.']+)", t)
            if not m: continue
            nm = m.group(1).split(".")[-1]; j = i - 1
            while j >= 0 and L[j].lstrip().startswith("@["): j -= 1
            blk = []
            while j >= 0 and P[j] is not None:
                blk.insert(0, norm(P[j].replace("\x01", "")))
                if L[j].lstrip().startswith("/-"): break
                j -= 1
            doc = norm(" ".join(x for x in blk if x))
            if doc and doc != THM_DOC % nm: err(f"{f}:{i + 1}: the comment above theorem {nm} must be exactly: {THM_DOC % nm!r} (got {doc[:100]!r})")
    # client: each string literal is its own paragraph and its class ids back its sentences; comments are scanned as lines
    cm = []
    for no, kind, txt in src[CLIENT]:
        cls = cls_of.get((CLIENT, no, kind, txt), "PLAIN")
        if kind == "str": scan_text(CLIENT, no, txt, [i for i in cls.split(",") if i.startswith("CL-")])
        elif kind == "code": continue   # a code row is a hash, not prose
        else: cm.append((no, txt, not cl[no - 1].lstrip().startswith(("//", "/*", "*"))))
    cmap = {no: (txt, brk) for no, txt, brk in cm}
    scan(CLIENT, [(no, cmap.get(no, ("", False))[0], cmap.get(no, ("", False))[1]) for no in range(1, len(cl) + 1)])
    for f in LEAN + [CLIENT]:
        if os.path.exists(f):
            for no, t in enumerate(open(f, encoding="utf-8").read().split("\n"), 1):
                for m in CITE.finditer(t): err(f"{f}:{no}: line cite {m.group(0)} (lines move; name the function or theorem instead)")
    # ---- REQUIRED client disclosures
    strs = [t for _, k, t in src[CLIENT] if k == "str"]
    if not os.path.exists(REQUIRED): err(f"{REQUIRED}: missing")
    else:
        nreq = 0
        for k, line in enumerate(open(REQUIRED, encoding="utf-8"), 1):
            if not line.strip() or line.startswith("#"): continue
            nreq += 1; sub = line.rstrip("\n")
            if sub.startswith("design: "):
                if norm(open(DOC, encoding="utf-8").read()).count(norm(sub[8:])) < 1: err(f"{REQUIRED}:{k}: required design text missing from {DOC}: {sub[8:][:120]}")
            elif not any(sub in s for s in strs): err(f"{REQUIRED}:{k}: required client disclosure missing from client/btranche.ts string literals: {sub[:120]}")
        if nreq < 12: err(f"{REQUIRED}: only {nreq} required substrings (floor 12)")
    if mode in ("draft", "regen"):
        old = {(f, kind, txt): cls for _, f, kind, cls, txt in lock}; out = ["file\tkind\tclass\ttext"]
        for f, items in src.items():
            seen = collections.Counter()
            for no, kind, txt in items:
                assert "\t" not in txt
                i = seen[(f, kind)]; seen[(f, kind)] += 1
                cls = old.get((f, kind, txt)) or "PLAIN"   # r13 (council r12 M3): a new or changed line is PLAIN, it never takes a neighbour's class; classify it by hand
                out.append(f"{f}\t{kind}\t{cls}\t{txt}")
        if mode == "regen": open(LOCK, "w", encoding="utf-8").write("\n".join(out) + "\n"); print(f"wrote {len(out) - 1} rows")
        else: print("\n".join(out[1:]))
        return
    if mode == "list": print(f"{nflag} flagged sentences (each needs a table id)");
    if errs:
        print("\n".join(errs[:300])); print(f"FAIL: {len(errs)} problem(s)"); sys.exit(1)
    n = sum(len(v) for v in src.values())
    ncode = sum(1 for _, k, _t in src[CLIENT] if k == "code")
    print(f"OK: BufferTranche prose lock, {n} locked lines ({len(lock)} rows; {ncode} client code rows), {len(table)} claims-table ids, {nflag} claim sentences backed, REQUIRED disclosures present")

main()
