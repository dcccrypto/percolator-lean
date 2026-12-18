#!/usr/bin/env python3
"""BufferTranche claims check (lane beta/bt-text; the PROC-040 deny-by-default rule, as used for FeedRelay). Run by ci/check-btranche-claims.sh.

Why: council rounds r8-r10 kept failing BufferTranche on staker-facing sentences that promise exit liveness or leave out issuer
powers; each round fixed the named sentences and a keyword grep then missed their siblings. The rule here is the other way round:
a sentence that talks about exit / withdraw / payout / release / freeze / loss / value AND carries an absolute or a quantifier is
REFUSED unless it names an allow-list id, and an id exists only as a row of the one allow-list table in docs/btranche-design.md
(section 9), whose target (a theorem of Companions/BufferTranche*.lean, or a named test row in a committed e2e file) must exist.

Scope (all lexical; the check does not judge meaning):
  - Companions/BufferTranche.lean, BufferTrancheVerify.lean, BufferTrancheRefine.lean: every comment and docstring.
  - client/btranche.ts: every comment, and every string literal of 3+ words (2+ on a throw / Error( / return line).
  - docs/btranche-design.md: every line outside the three canonical blocks (<!-- canon:begin NAME --> ... <!-- canon:end NAME -->:
    JUNIOR-RELEASE, EXIT-LIVENESS, FRESH-DEX-RECREATE) and outside the allow-list table itself.
A sentence is a stretch of prose up to `. ` + capital, `;`, `?`, `!` or a bullet start. Backticked code spans and paths are dropped
before matching (a backticked span of two plain words is kept). A sentence is FLAGGED when it matches TOPIC and ABSOLUTE.
A flagged sentence passes only with a token [CL-<name>] that is a row of the allow-list table. Also refused: an id that is not in the
table, a table id whose target does not exist, a table id that no sentence uses, a missing or duplicated canonical block.
The canonical blocks are exempt because they ARE the statement; the check also requires them to exist. Variants/Bt*.lean (generated
mutant sources with historical headers) are not scanned: they are rebuilt from the base file by make-variants-btranche-*.sh.
LIMIT: lexical. A claim worded with none of the listed words passes. Controls besides this: ci/check-launcher-single-source.sh and review.
Modes: check (default) | list (every flagged sentence, with and without id) | selftest <kind> <text> (exit 1 when flagged).
"""
import re, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
LEAN = ["Companions/BufferTranche.lean", "Companions/BufferTrancheVerify.lean", "Companions/BufferTrancheRefine.lean"]
CLIENT = "client/btranche.ts"
DOC = os.environ.get("BT_DOC", "docs/btranche-design.md")
CANON = ["JUNIOR-RELEASE", "EXIT-LIVENESS", "FRESH-DEX-RECREATE"]
TABLE_BEGIN, TABLE_END = "<!-- claims:begin -->", "<!-- claims:end -->"

TOPIC = re.compile(r"\b(exits?|exiting|exited|withdraw\w*|payouts?|pay|pays|paid|payment|release[sd]?|releasing|freez\w*|frozen|loss(?:es)?|lose|loses|lost|"
                   r"liveness|redeem\w*|redemption|value|values|funds|stuck|burn\w*|refus\w*|complet\w*|leave|leaves|leaving|locked|amount|amounts|"
                   r"wind-?down|winddown|protect\w*|junior|takes?|taking|took|capital|cushion|bond|final)\b", re.I)
ABSOLUTE = re.compile(r"(?<![.\-/])\b(always|never|ever|forever|whatever|whoever|whenever|wherever|regardless|irrespective|no matter|"
                      r"at all|at once|only|complete[sd]?|completely|any|anyone|anything|anybody|anywhere|anytime|every|everyone|everything|"
                      r"all|whole|entire|entirely|fully|guarantee[sd]?|assured?|cannot|can't|can’t|can ?not|unable|impossible|"
                      r"none|nobody|nothing|no one|no longer|unconditional\w*|invariabl\w*|without exception|in every case|in any case|"
                      r"under any|at any time|instant\w*|permanent\w*|unfailing|safe|safely|will land|will go through|goes? through)\b", re.I)
ID = re.compile(r"\[(CL-[A-Za-z0-9_.-]+)\]")
LINEID = re.compile(r"\{\{(CL-[A-Za-z0-9_.-]+)\}\}")   # client/btranche.ts only: a trailing `// {{CL-x}}` on a source line backs the strings of that line (user text stays clean)
CITE = re.compile(r"\b(BufferTranche(?:Verify|Refine)?\.lean|btranche\.ts|btranche-design\.md):(\d+)")   # lines move: a cite names a function or a theorem instead

errs = []
def err(m): errs.append(m)

def scrub(p):
    """drop backticked code spans (unless two plain words in a row) and file paths."""
    p = re.sub(r"`([^`]*)`", lambda m: m.group(0)[1:-1] if re.search(r"\b[A-Za-z]{2,}\s+[A-Za-z]{2,}\b", m.group(1)) else " ", p)
    p = re.sub(r"\b[\w./-]+\.(?:lean|ts|md|sh|py|txt|tsv)\b", " ", p)
    return p

def is_flagged(frag, ctx):
    """ABSOLUTE in the fragment (a `;` clause), TOPIC anywhere in its sentence (a clause that restates a rule is still about the rule)."""
    return bool(TOPIC.search(scrub(ID.sub(" ", ctx))) and ABSOLUTE.search(scrub(ID.sub(" ", frag))))

def sentences(text):
    """[(fragment, whole sentence)]: sentence = up to `. ` + capital / `?` / `!`; fragment = a `;` clause outside parentheses."""
    text = re.sub(r"\s+", " ", text).strip()
    d = 0; t2 = []
    for ch in text:
        d += (ch == "(") - (ch == ")" and d > 0)
        t2.append("," if (ch == ";" and d > 0) else ch)
    text = "".join(t2)
    out = []
    for whole in re.split(r"(?<=[.?!])\s+(?=[A-Z0-9(\"'`*-])", text):
        whole = whole.strip()
        for part in re.split(r"(?<=;)\s+", whole):
            if part.strip(): out.append((part.strip(), whole))
    return out

def lean_prose(lines):
    """per line: comment prose of a Lean file (nested /- -/ blocks, `--` comments, string literals); None for code lines."""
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
                was = True
                continue
            if t.startswith("--", i):
                prose.append(("\x01" if t[:i].strip() else "") + t[i + 2:]); break
            i += 1
        out.append("".join(prose) if (prose or was) else None)
    return out

REASON = re.compile(r"\bthrow\b|Error\(|\breturn [^;]*[\"'`]|\.push\(|return \[")
def ts_prose(lines):
    """per line: comment prose + string literals of 3+ words (2+ on a reason line); a template literal may span lines."""
    out = []; blk = False; q = None; cur = []
    for lineno, t in enumerate(lines, 1):
        parts = []; i = 0; n = len(t); mw = 2 if REASON.search(t) else 3; was = blk
        while i < n:
            c = t[i]
            if blk:
                if t.startswith("*/", i): blk = False; i += 2; continue
                parts.append(c); i += 1; continue
            if q:
                if c == "\\": cur.append(t[i:i + 2]); i += 2; continue
                if c == q:
                    s = "".join(cur)
                    if len(s.split()) >= mw: parts.append(" " + s + " ")
                    q = None; cur = []; i += 1; continue
                cur.append(c); i += 1; continue
            if t.startswith("/*", i): blk = True; was = True; i += 2; continue
            if t.startswith("//", i): parts.append(("\x01" if t[:i].strip() else "") + t[i + 2:]); break
            if c in "\"'`": q = c; cur = []; i += 1; continue
            if c == "/" and re.search(r"[=(,:!&|?]\s*$", t[:i]):
                j = i + 1
                while j < n and t[j] != "/": j += 2 if t[j] == "\\" else 1
                i = j + 1; continue
            i += 1
        if q == "`":
            if len("".join(cur).split()) >= mw: parts.append(" " + "".join(cur) + " ")
            cur.append(" ")
        elif q:
            q = None; cur = []
        line_ids = LINEID.findall(t)
        txt = "".join(parts) if (parts or was) else None
        if txt is not None and line_ids and "\x01" in txt:
            # `// {{CL-a}} {{CL-b}}`: the k-th id backs the k-th FLAGGED sentence of the strings on this line; the counts must match
            head, _, tail = txt.partition("\x01"); pairs = sentences(head); frs = [x for x, _ in pairs]
            flagged = [i for i, (x, w) in enumerate(pairs) if is_flagged(x, w)]
            if len(flagged) != len(line_ids):
                err(f"{CLIENT}:{lineno}: {len(flagged)} flagged sentence(s) on this line but {len(line_ids)} line id(s): {{{{CL-..}}}} ids are one per flagged sentence, in order")
            else:
                for k, i in enumerate(flagged): frs[i] = frs[i].rstrip(";") + " [%s]" % line_ids[k]
            txt = "\x01" + "; ".join(x.rstrip(";") if not x.endswith("]") else x for x in frs)
        out.append(txt)
    return out

def paragraphs(per_line):
    """group consecutive prose lines into (first line no, text, last line no, [(line no, offset in text)]); a bullet start begins a new item."""
    res = []; cur = []; start = 0; last = 0; offs = []
    def flush():
        nonlocal cur, offs
        if cur: res.append((start, " ".join(cur), last, offs))
        cur = []; offs = []
    for no, p in enumerate(per_line, 1):
        if p is None or not p.strip(): flush(); continue
        s = p.strip(); trail = s.startswith("\x01"); s = s.lstrip("\x01").strip()
        if trail: flush()
        if re.match(r"([-*]|\d+\.) ", s) or s.startswith("|") or s.startswith("#"): flush()
        if not cur: start = no
        offs.append((no, len(" ".join(cur)) + (1 if cur else 0)))
        cur.append(s); last = no
        if s.startswith("#") or trail: flush()
    flush()
    return res

def bind_theorems(paras, code_lines):
    """a comment block directly above `theorem|lemma NAME` that names `NAME` in backticks is that theorem's statement, bound to it.
    The theorem is kernel-checked (ci/axioms.sh); the docstring's reading of it is review's job, not this check's (LIMIT)."""
    out = []
    for p in paras:
        start, text, last, offs = p; nm = None
        for j in range(last, min(last + 4, len(code_lines))):    # next code lines (0-based index = line no)
            m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+([\w.']+)", code_lines[j])
            if m: nm = m.group(1).split(".")[-1]; break
            if code_lines[j].strip() and not code_lines[j].lstrip().startswith(("@[", "--")): break
        out.append((start, text, last, offs, nm if nm and ("`" + nm + "`") in text else None))
    return out

def doc_paragraphs(lines):
    """docs/btranche-design.md outside canonical blocks and the allow-list table: (line no, text)."""
    per = []; inblk = None; seen = {}; intable = False; fence = False
    for no, t in enumerate(lines, 1):
        m = re.match(r"\s*<!-- canon:(begin|end) ([A-Z-]+) -->\s*$", t)
        if m:
            nm = m.group(2)
            if m.group(1) == "begin":
                if inblk: err(f"{DOC}:{no}: canon:begin {nm} inside {inblk}")
                inblk = nm; seen[nm] = seen.get(nm, 0) + 1
            else:
                if inblk != nm: err(f"{DOC}:{no}: canon:end {nm} does not close {inblk}")
                inblk = None
            per.append(None); continue
        if t.strip() == TABLE_BEGIN: intable = True; per.append(None); continue
        if t.strip() == TABLE_END: intable = False; per.append(None); continue
        if t.startswith("```"): fence = not fence; per.append(None); continue
        per.append(None if (inblk or intable or fence) else t)
    if inblk: err(f"{DOC}: canon:begin {inblk} not closed")
    for nm in CANON:
        if seen.get(nm, 0) != 1: err(f"{DOC}: canonical block {nm} appears {seen.get(nm, 0)} times (need exactly 1)")
    return paragraphs(per)

def load_table():
    """allow-list rows: | CL-id | theorem `name` / row `file` `row id` | what it backs |"""
    rows = {}
    L = open(DOC).read().split("\n")
    try: a = L.index(TABLE_BEGIN); b = L.index(TABLE_END)
    except ValueError: err(f"{DOC}: allow-list table markers missing"); return rows
    leansrc = "\n".join(open(f).read() for f in LEAN if os.path.exists(f))
    for t in L[a + 1:b]:
        if not t.startswith("|") or re.match(r"\|\s*-", t) or re.match(r"\|\s*id\s*\|", t): continue
        c = [x.strip() for x in t.strip().strip("|").split("|")]
        if len(c) < 3 or not re.fullmatch(r"CL-[A-Za-z0-9_.-]+", c[0]): err(f"{DOC}: bad allow-list row: {t[:80]}"); continue
        if c[0] in rows: err(f"{DOC}: duplicate allow-list id {c[0]}"); continue
        tgt = c[1]
        m = re.fullmatch(r"theorem `([\w.']+)`", tgt)
        if m:
            nm = m.group(1).split(".")[-1]
            if not re.search(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+(?:[\w.]*\.)?" + re.escape(nm) + r"(?![\w'])", leansrc, re.M):
                err(f"{DOC}: {c[0]}: theorem {nm} not found in Companions/BufferTranche*.lean")
        else:
            m = re.fullmatch(r"row `([\w./-]+)` `([^`]+)`", tgt)
            if not m: err(f"{DOC}: {c[0]}: target must be: theorem `name` | row `file` `row id`"); continue
            if not os.path.isfile(m.group(1)): err(f"{DOC}: {c[0]}: file {m.group(1)} missing")
            elif m.group(2) not in open(m.group(1)).read(): err(f"{DOC}: {c[0]}: row {m.group(2)} not in {m.group(1)}")
        rows[c[0]] = c
    return rows

def scan(name, paras, rows, used, report):
    for p in paras:
        no, text, offs = p[0], p[1], p[3]; bound = p[4] if len(p) > 4 else None
        pos = 0
        for s, whole in sentences(text):
            k = text.find(s, pos); pos = k + len(s) if k >= 0 else pos
            ln = no
            for (l, o) in offs:
                if o <= max(k, 0): ln = l
            ids = ID.findall(s)
            body = scrub(ID.sub(" ", s))
            used.update(ids)
            if not is_flagged(s, whole): continue
            if bound: report.append((name, ln, "THEOREM " + bound, s)); continue
            bad = [i for i in ids if i not in rows]
            for i in bad: err(f"{name}:{ln}: id {i} is not in the allow-list table: {s[:100]}")
            if ids and not bad: report.append((name, ln, "ALLOWED " + ",".join(ids), s)); continue
            report.append((name, ln, "FLAGGED", s))
            if not bad:
                err(f"{name}:{ln}: absolute/quantified claim about exit/withdraw/payout/release/freeze/loss with no allow-list id "
                    f"('{ABSOLUTE.search(body).group(0)}' + '{(TOPIC.search(scrub(ID.sub(' ', whole))) or TOPIC.search(body)).group(0)}'): {s[:220]}")

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "check"
    rows = load_table(); used = set(); report = []
    if mode == "selftest":
        scan("selftest", [(1, sys.argv[3], 1, [(1, 0)])], rows, used, report)
        sys.exit(1 if (errs or any(r[2] == "FLAGGED" for r in report)) else 0)
    for f in LEAN:
        if os.path.exists(f):
            L = open(f).read().split("\n"); scan(f, bind_theorems(paragraphs(lean_prose(L)), L), rows, used, report)
    scan(CLIENT, paragraphs(ts_prose(open(CLIENT).read().split("\n"))), rows, used, report)
    scan(DOC, doc_paragraphs(open(DOC).read().split("\n")), rows, used, report)
    for f in LEAN + [CLIENT, DOC]:
        if os.path.exists(f):
            for no, t in enumerate(open(f).read().split("\n"), 1):
                for m in CITE.finditer(t): err(f"{f}:{no}: line cite {m.group(0)} (lines move; name the function or theorem instead)")
    for i in rows:
        if i not in used: err(f"{DOC}: allow-list id {i} is used by no sentence")
    if mode == "list":
        for r in report: print(f"{r[2]:14} {r[0]}:{r[1]}: {r[3]}")
        print(f"{sum(1 for r in report if r[2] == 'FLAGGED')} flagged, {sum(1 for r in report if r[2] != 'FLAGGED')} allowed, {len(rows)} table ids")
        return
    if errs:
        print("\n".join(errs[:400])); print(f"FAIL: {len(errs)} problem(s)"); sys.exit(1)
    print(f"OK: BufferTranche claims check, {len(rows)} allow-list ids, {len(report)} allowed sentences, 0 flagged")

main()
