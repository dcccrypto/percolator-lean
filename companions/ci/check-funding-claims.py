#!/usr/bin/env python3
"""PROSE LOCK for FeedRelay text (PROC-040 v2, 19 Dec 2026; lane beta/fr-claims, r15b). Replaces the lexical funding-claim check.

Rule (deny by default over PROSE, not over words): every comment / docstring line, every TS string / template literal and every Lean string
literal with a visible character (r17; was 3+ words) (`STR <text>`, interpolation holes kept) in the scope below is registered by its exact text AND occurrence count in
ci/feedrelay-prose.tsv (file TAB class TAB count TAB text), with one class:
  POINTER  only names that exist (Lean / TS declarations, repo paths), `spec §Theorems <id>` cites with the id that belongs to the name,
           `spec §<section>` cites of a section the spec has, labels (L1, G15, r9, #4 ...), and the words of POINTER_VOCAB. A pointer has NO
           relation or operator between names: any of the symbols in RELATION (<, >, =, <=, >=, +, ...) or comparison words (exceeds, below,
           more than, ...) refuses the line. Never assigned by `regen`.
  FC-n     the exact sentence of row FC-n of the allow-list in docs/feed-relay-spec.md (the line is `[FC-n] <exact sentence>`); for a `row:` row
           the sim string that carries the row id and the quoted assertion.
  PLAIN    the line describes code, layout, accounts, opcodes or errors and states NO bound, rate, amount, payment, comparison, ordering
           of payments or guarantee about funding. NOT checkable by a program: a human classification (reviewers read `plain`). A screen
           (FUND_WORDS x BOUND_WORDS) refuses an obvious funding claim; the screen is not the guarantee, the lock is.
  OUTPUT   a Lean string literal (scenario label, result template printed by the sim): human class; refused when it sets the relay against Core
           with an ordering / quantifier word (output_claim).
An unregistered / edited line, a changed occurrence count (a registered line copied to a new place, or one copy deleted), a stale lock row and a lock
row of class DRAFT / UNCLASSIFIED all FAIL. Line numbers may move. `regen` keeps the class of rows still present (counts refreshed) and adds every
new line as UNCLASSIFIED; it NEVER assigns POINTER, FC-n, PLAIN or OUTPUT. A person classes each UNCLASSIFIED row.

SCOPE: Companions/FeedRelay.lean, Companions/FeedRelayVerify.lean, tests/FeedRelayFundingSim.lean, tests/FeedRelaySA11.lean,
client/feedrelay.ts (comments + string literals; a TS regex literal is registered as `REGEX <text>`), and the lines of the
section "Funding-claim allow-list" of docs/feed-relay-spec.md. r17: invisible / separator characters, and every non-ASCII character not on
NONASCII_OK, are refused in the scope and the whole spec, and \\u / \\x escapes in the scope (`invisible_chars`); `crosscheck` compares the TS lexer with the TypeScript scanner. r18: the spec's
Markdown is limited to forms the checker reads as a reader does (`spec_structure`), and `strip` blanks comments (line breaks and columns kept). NOT in scope (disclosed): text a program builds at
run time from several literals (`++`, `s!` holes, `String.intercalate`; each literal is registered, the joining code is pinned by `strip-check`),
spec text outside that section (Crank, Theorems readings, Named-row facts), e2e/*.ts and README. Code is not edited by this lane (comment-stripped sources compare equal to the audit pin: `check-funding-claims.py strip FILE`).

Allow-list (spec): row = | FC-n | sentence | thm:<name> or row:<id> | premises | conclusion |. The sentence is a TEMPLATE, nothing else passes:
  thm:<name>  `<name>`: if `P1` and `P2`, then `C`.   P = the type of EVERY hypothesis binder of the Lean signature (the premises cell quotes all of
              them, `(h : P)` verbatim, and no other binder), C = the whole signature text after the binder colon (the conclusion cell).
  row:<id>    <id>: <assertion>   the conclusion cell is the assertion text, which must stand on one line of the sim / e2e sources with the row id.
A row is used by >= 1 source line.

Usage: check-funding-claims.py [check] | regen | plain | strip FILE | strip-check | strip-hashes | counts | crosscheck | blocks   (exit 1 on any failure;
`check` includes `blocks`: every labelled ```lean block of the spec equals the source)
"""
import os, re, sys, glob, bisect, json, hashlib, functools, shutil, subprocess

class InputRefused(Exception):
    """a file the checker will not read: not UTF-8, or it holds a carriage return / NUL (r19)"""

def check_bytes_text(rel, src):
    """r19 (council r18 #1): every file the checker reads is refused if it holds a CR (U+000D, also a lone CR) or a NUL. Lean ends a `--` comment only
    at LF, Markdown and Python treat a lone CR as a line end: a file with a CR is read differently by the checker and by its reader. LF only."""
    for ch, nm in (("\r", "carriage return U+000D"), ("\x00", "NUL U+0000")):
        k = src.find(ch)
        if k >= 0: raise InputRefused(f"{rel}:{src.count(chr(10), 0, k) + 1}: {nm} refused: FeedRelay files use LF line ends only (a lone CR is a line end for Markdown and Python, not for Lean)")
    return src

def read_path(path, rel=None):
    with open(path, "rb") as fh: raw = fh.read()
    try: src = raw.decode("utf-8")
    except UnicodeDecodeError as e: raise InputRefused(f"{rel or path}: not valid UTF-8 ({e})")
    return check_bytes_text(rel or path, src)

def read_text(root, rel, texts=None):
    """the text of `rel` read as BYTES (strict UTF-8, no CR, no NUL); `texts` overrides a file with a given string (tests)"""
    if texts and texts.get(rel) is not None: return check_bytes_text(rel, texts[rel])
    return read_path(os.path.join(root, rel), rel)

SCOPE = ["Companions/FeedRelay.lean", "Companions/FeedRelayVerify.lean", "tests/FeedRelayFundingSim.lean",
         "tests/FeedRelaySA11.lean", "client/feedrelay.ts"]
SPEC = "docs/feed-relay-spec.md"
LOCK = "ci/feedrelay-prose.tsv"
SEC = "Funding-claim allow-list"
ROW_FILES = ["tests/FeedRelayFundingSim.lean", "e2e/feedrelay-e2e.ts", "e2e/feedrelay-longrun-e2e.ts", "e2e/feedrelay-atk-r8-e2e.ts"]

# ---------------------------------------------------------------------------------------------------------- lexers
def lean_tokens(src, holes=None):
    """-> [(kind, start, end)] kind 'bc' (block comment incl. delimiters) | 'lc' (line comment, to eol) | 'str' (string literal incl. quotes and
    prefix `s!` / `r#`; raw strings `r"..."` / `r#"..."#` are lexed, nested strings are tokens of their own).
    r19: the text of an interpolation hole `s!"..{e}.."` is CODE: it is lexed like code (comments and strings in it are tokens of their own) and its
    range is appended to `holes` (when given) as (start, end) of the text between `{` and `}`. The reader is differential-tested against Lean's own
    parser (`leancross`, ci/feedrelay_leanscan.lean) on the five scoped files in CI and on a generated corpus (ci/test-lean-corpus.py)."""
    n = len(src); out = []
    CH = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]+\}|.)|[^\\'\n])'")
    def string(i):
        """i at the opening quote; -> index after the closing quote. Appends the string token (and the nested ones)."""
        st = i; k = i
        if k > 0 and src[k - 1] == "#":
            h = k
            while h > 0 and src[h - 1] == "#": h -= 1
            if h > 0 and src[h - 1] == "r" and (h < 2 or not (src[h - 2].isalnum() or src[h - 2] in "_'.")):
                hashes = k - h; close = '"' + "#" * hashes; j = src.find(close, i + 1); j = n if j < 0 else j + len(close)
                out.append(("str", h - 1, j)); return j
        if k > 0 and src[k - 1] == "r" and (k < 2 or not (src[k - 2].isalnum() or src[k - 2] in "_'.")):
            j = src.find('"', i + 1); j = n if j < 0 else j + 1
            out.append(("str", k - 1, j)); return j
        interp = k > 0 and src[k - 1] == "!" and k > 1 and src[k - 2].isalpha()
        i += 1
        while i < n:
            c = src[i]
            if c == "\\": i += 2; continue
            if c == '"': i += 1; break
            if interp and c == "{":
                hs = i + 1; i = lex(hs, True)
                if holes is not None: holes.append((hs, i))
                i += 1; continue
            i += 1
        out.append(("str", st - (2 if interp else 0), i)); return i
    def lex(i, in_hole):
        """code from i; in a hole: stops at (returns the index of) the `}` that closes the hole"""
        depth = 0
        while i < n:
            c = src[i]
            if c == '"': i = string(i); continue
            if c == "\u00ab":      # `«name»`: an escaped identifier part, any character up to `»` (not a comment or string start)
                j = src.find("\u00bb", i + 1); i = n if j < 0 else j + 1; continue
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
            if in_hole:
                if c == "{": depth += 1
                elif c == "}":
                    if depth == 0: return i
                    depth -= 1
            i += 1
        return i
    lex(0, False)
    out.sort(key=lambda t: t[1])
    return out

def lean_classes(src):
    """r19: one class per character, the same alphabet as ci/feedrelay_leanscan.lean prints for Lean's own reading:
    `S` string literal (not the text of an interpolation hole, not a `s!` prefix), `C` comment, `T` other token, ` ` white space outside a string"""
    holes = []; toks = lean_tokens(src, holes)
    cl = ["T" if ch not in " \n" else " " for ch in src]
    for kind, s, e in toks:
        if kind == "str":
            if src[s] != "r" or src[s + 1:s + 2] not in ('"', "#"):      # `s!"` prefix (not a raw string): the quote starts the literal
                s = src.index('"', s)
            for k in range(s, min(e, len(src))): cl[k] = "S"
            for hs, he in holes:
                if s < hs <= e and he < e + 1 and hs <= he:
                    for k in range(hs, he): cl[k] = "T" if src[k] not in " \n" else " "
        else:
            for k in range(s, min(e, len(src))): cl[k] = "C" if src[k] not in " \n" else " "
    return "".join(cl)

def ts_tokens(src):
    """-> [(kind, start, end)] kind 'bc' | 'lc' | 'str' (string / template literal incl. quotes) | 're' (regex literal).
    A `/` is a division when the previous token ends an operand (identifier, number, string, `)` that closes a non-control paren, `]`, a postfix
    `x!` (non-null assertion), a postfix `x++` / `x--`), and the start of a regex literal otherwise (after an operator, `(`, `,`, `{`, `}`, `;`, a
    keyword such as `return`, or the `)` that closes `if (...)` / `while (...)` / `for (...)` / `with (...)`). Comments do not change that state."""
    n = len(src); i = 0; out = []; operand = False; lastword = ""; parens = []
    KW = {"return", "typeof", "case", "in", "of", "delete", "void", "throw", "new", "else", "do", "instanceof", "yield", "await"}
    CTRL = {"if", "while", "for", "with"}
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
            out.append(("bc", i, j)); i = j; continue
        if c in "\"'`":
            j = skip_str(c, i + 1); out.append(("str", i, j)); i = j; operand = True; lastword = ""; continue
        if c == "/" and not operand:
            j = i + 1; incls = False
            while j < n and src[j] != "\n":
                if src[j] == "\\": j += 2; continue
                if src[j] == "[": incls = True
                elif src[j] == "]": incls = False
                elif src[j] == "/" and not incls: break
                j += 1
            j += 1
            while j < n and src[j].isalpha(): j += 1
            out.append(("re", i, j)); i = j; operand = True; lastword = ""; continue
        if c.isspace(): i += 1; continue
        if c.isalnum() or c in "_$":
            j = i
            while j < n and (src[j].isalnum() or src[j] in "_$"): j += 1
            lastword = src[i:j]; i = j; operand = lastword not in KW; continue
        if c in "+-" and src.startswith(c * 2, i):      # `x++` / `x--` (postfix after an operand) or `++x` / `--x` (prefix)
            i += 2; lastword = ""; continue            # operand keeps its value: postfix leaves an operand, prefix leaves an operator
        if c == "!" and operand and not src.startswith("!=", i):   # `x!` non-null assertion
            i += 1; lastword = ""; continue
        if c == "(":
            parens.append(lastword in CTRL); operand = False; lastword = ""; i += 1; continue
        if c == ")":
            ctrl = parens.pop() if parens else False
            operand = not ctrl; lastword = ""; i += 1; continue
        operand = c == "]"; lastword = ""; i += 1
    return out

def line_index(src):
    offs = [0] + [m.end() for m in re.finditer("\n", src)]
    return lambda o: bisect.bisect_right(offs, o)

def norm(s): return " ".join(s.replace(" ", " ").split())

def entries(rel, src):
    """-> list of (lineno, text): the prose entries of one scoped source file (comment lines, string literals with a visible character, regex literals)."""
    ln = line_index(src); out = []
    if rel.endswith(".lean"):
        for kind, s, e in lean_tokens(src):
            if kind == "lc":
                out.append((ln(s), norm(src[s + 2:e])))
            elif kind == "str":
                body = src[src.index('"', s) + 1:src.rindex('"', s, e)] if '"' in src[s:e] else ""
                if body.strip():   # r17: every string literal with a visible character (was: 3+ words)
                    for k, t in enumerate(body.split("\n")): out.append((ln(s) + k, "STR " + norm(t)))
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
                if body.strip():   # r17: every string / template literal with a visible character (was: 3+ words)
                    for k, t in enumerate(body.split("\n")): out.append((ln(s) + k, norm(t)))
    return [(l, t) for l, t in out if t]

def strip_comments(rel, src):
    """source with every comment character blanked to a space (line breaks kept), lines right-stripped, blank lines dropped (to compare code
    across commits). r18 (council r17 #7): blanking, not deleting, keeps every line break and every column, so a comment cannot join two
    tokens (`return/*<LF>*/ x`: TS ASI) or move code to another column (Lean layout) without changing the stripped text."""
    toks = lean_tokens(src) if rel.endswith(".lean") else ts_tokens(src)
    out = []; pos = 0
    for kind, s, e in toks:
        if kind in ("lc", "bc"): out.append(src[pos:s]); out.append(re.sub(r"[^\n]", " ", src[s:e])); pos = e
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
DATA_HEADS = {"Nat", "Int", "Bool", "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Fin", "String", "List", "Array", "Option", "Prod", "Char",
              "Unit", "Type", "Sort", "Prop", "Ptr", "ByteArray", "Float", "Sum"}
def data_heads(root):
    """names whose binders are data, not premises: builtin types, Greek type variables, and the structures / inductives / `: Type` defs of the Lean sources.
    An `abbrev` / `def` of a Prop is NOT data (a capitalised Prop binder `(H : Valid x)` is a premise)."""
    out = set(DATA_HEADS)
    for f in lean_files(root):
        src = code_of(f, read_path(f))
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:structure|inductive|class)\s+([A-Za-z_][\w.']*)([^\n]*)", src, re.M):
            # r16 #3: `structure DripOk (..) : Prop where` (also inductive / class into Prop) is a premise, not data. r17: the header may span lines
            # (`structure X (a : Nat)\n    : Prop where`): read up to `where` / `:=` / `|` / a blank line; any `: Prop` in it makes the name a premise
            # (a `(p : Prop)` field binder then also counts: the error is on the safe side, the row must quote the binder).
            hdr = re.match(r"(?s)(.*?)(?:\bwhere\b|:=|\n\s*\||\n\s*\n|\Z)", src[m.start(2):m.start(2) + 600]).group(1)
            if re.search(r":\s*Prop\b", hdr) or re.search(r":\s*Prop\b", m.group(2)): continue
            out.add(m.group(1))
        out |= set(re.findall(r"^\s*(?:abbrev|def)\s+([A-Za-z_][\w.']*)\s*:\s*Type\b", src, re.M))
    return out
def top_binders(bt):
    """the top-level binder groups of a signature's binder text: ( ) { } [ ] ⦃ ⦄"""
    groups, d, st = [], 0, None
    for k, ch in enumerate(bt):
        if ch in "({[⦃":
            if d == 0: st = k
            d += 1
        elif ch in ")}]⦄":
            d -= 1
            if d == 0 and st is not None: groups.append(ntext(bt[st:k + 1])); st = None
    return groups
def is_premise(g, heads):
    """a binder is a premise (hypothesis) unless it binds data: instance binders `[..]` are always premises; `(x y : T)` is data when the head of T is a
    data type (builtin, Greek variable, declared structure / inductive) and T holds no relation or logic symbol."""
    if g[0] == "[": return True
    mm = re.fullmatch(r"[({⦃](.+?) : (.+)[)}⦄]", g)
    if not mm: return False
    typ = mm.group(2)
    if re.search(r"[≤≥<>=≠∀∃∧∨↔¬∣∈∉⊆]", typ): return True
    head = re.match(r"[^\s(]+", typ)
    head = head.group(0) if head else ""
    return not (head in heads or (re.fullmatch(r"[α-ωΑ-Ω]", head) is not None and head not in PROP_VARS.get("", set())))
PROP_VARS = {"": set()}   # r17: Greek variables bound as `{α : Prop}` / `(α : Prop)` in the signature being read: a binder `(h : α)` is then a premise
def lean_sigs(root):
    """theorem name -> (binder+hypothesis text, conclusion text after the binder colon, [premise binders (binder text, type text, names)]):
    signature text up to `:=`, comments removed. A premise is any binder that is not data (see is_premise): a ( ) / { } binder whose type is not a data
    type, or an instance binder [..]."""
    out = {}; heads = data_heads(root)
    for f in glob.glob(os.path.join(root, "Companions", "*.lean")):
        src = code_of(f, read_path(f))
        for m in re.finditer(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([\w.']+)(.*?):=", src, re.M | re.S):
            body = m.group(2); d = 0; cut = None
            for k, ch in enumerate(body):
                if ch in "([{⟨": d += 1
                elif ch in ")]}⟩": d -= 1
                elif ch == ":" and d == 0 and body[k:k + 2] != ":=": cut = k; break
            hyps = []
            if cut is not None:
                PROP_VARS[""] = set(v for g in top_binders(body[:cut]) for mm in [re.fullmatch(r"[({⦃](.+?) : Prop[)}⦄]", g)] if mm for v in mm.group(1).split())
                for g in top_binders(body[:cut]):
                    if is_premise(g, heads):
                        mm = re.fullmatch(r"[({⦃](.+?) : (.+)[)}⦄]", g)
                        hyps.append((g, ntext(mm.group(2)) if mm else g, mm.group(1).split() if mm else []))
            out[m.group(1).split(".")[-1]] = (ntext(m.group(1) + body), ntext(body[cut + 1:]) if cut is not None else "", hyps)
    return out
def thm_counts(root):
    """short theorem / lemma name -> number of declarations in the Lean sources (Companions/*.lean, tests/FeedRelay*.lean); r16 #3: > 1 is ambiguous"""
    cnt = {}
    for f in lean_files(root):
        src = code_of(f, read_path(f))
        for m in DECL.finditer(src):
            if m.group(1) in ("theorem", "lemma"):
                k = m.group(2).split(".")[-1]; cnt[k] = cnt.get(k, 0) + 1
    return cnt
def lean_decls(root):
    th, al = set(), set()
    for f in lean_files(root):
        src = code_of(f, read_path(f))
        for m in DECL.finditer(src):
            al.add(m.group(2).split(".")[-1])
            if m.group(1) in ("theorem", "lemma"): th.add(m.group(2).split(".")[-1])
    return th, al
def ts_decls(root):
    al = set()
    for f in glob.glob(os.path.join(root, "client", "*.ts")):
        src = code_of(f, read_path(f))
        al |= set(re.findall(r"\b(?:const|function|let|class|type|interface)\s+([A-Za-z_]\w*)", src))
        al |= set(re.findall(r"^\s+([A-Za-z_]\w*)\s*[?]?:", src, re.M))
    return al

# ---------------------------------------------------------------------------------------------------------- spec: read by markdown-it
# r19 (council r17 #1/#2, r18 #2/#3): the spec's Markdown is read by a real parser, not by regexes. ci/feedrelay_mdscan.mjs prints the token stream of
# markdown-it (pinned EXACTLY in package.json / package-lock.json; CommonMark 0.31.2 + GFM tables / strikethrough / links). This file then
#   1. refuses every node type that is not on a short allow-list (no HTML, block quote, thematic break, indented code, link, image, escape / entity,
#      hard break, strikethrough, task list, link reference definition; a heading or table only at the top level; a code fence only with info `lean`),
#   2. takes the headings, the allow-list section (top-level blocks between its heading and the next heading of its level or higher), the table rows
#      and every code fence (at any nesting: list item, block quote) from the token stream,
#   3. refuses a non-blank line that no top-level block covers.
# So a heading hidden in a comment / fence / list item cannot end the section early, and a code block in a list item or block quote is compared with the
# source like any other (a block quote is refused as well). The independent differential oracle is GitHub's own cmark-gfm (ci/test-md-oracle.py).
MD_BLOCK_OK = {"heading_open", "heading_close", "paragraph_open", "paragraph_close", "bullet_list_open", "bullet_list_close",
               "ordered_list_open", "ordered_list_close", "list_item_open", "list_item_close", "table_open", "table_close", "thead_open",
               "thead_close", "tbody_open", "tbody_close", "tr_open", "tr_close", "th_open", "th_close", "td_open", "td_close", "fence", "inline"}
MD_INLINE_OK = {"text", "code_inline", "softbreak", "strong_open", "strong_close", "em_open", "em_close"}
MD_TOP_ONLY = {"heading_open", "table_open"}
TASK = re.compile(r"^\[[ xX]\](?:\s|$)")
def md_dirs():
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    return here
@functools.lru_cache(maxsize=None)
def md_scan(root, src):
    """-> (token stream dict of markdown-it, None) or (None, error text)"""
    node = shutil.which("node")
    if not node: return None, "node is not installed (CI: actions/setup-node)"
    here = md_dirs()
    lib = os.environ.get("FR_MDLIB") or os.path.join(root, "node_modules", "markdown-it")
    if not os.path.isfile(os.path.join(lib, "index.mjs")): lib = os.path.join(here, "node_modules", "markdown-it")
    if not os.path.isfile(os.path.join(lib, "index.mjs")): return None, f"{lib} missing: run `npm ci --ignore-scripts` in companions (markdown-it is pinned in package.json)"
    r = subprocess.run([node, os.path.join(here, "ci", "feedrelay_mdscan.mjs"), lib, "-"], input=src.encode("utf-8"), capture_output=True)
    if r.returncode != 0: return None, "feedrelay_mdscan.mjs failed: " + r.stderr.decode("utf-8", "replace")[-300:]
    d = json.loads(r.stdout.decode("utf-8"))
    try: pin = json.load(open(os.path.join(here, "package.json")))["devDependencies"]["markdown-it"]
    except Exception as e: return None, f"package.json does not pin markdown-it in devDependencies ({e})"
    if d["version"] != pin or not re.fullmatch(r"\d+\.\d+\.\d+", pin): return None, f"markdown-it {d['version']} is installed, package.json pins {pin} (exact version; npm ci)"
    return d, None

class SpecModel:
    """everything the checker takes from the spec, from markdown-it's token stream"""
    pass

@functools.lru_cache(maxsize=None)
def spec_model(root, src):
    m = SpecModel(); m.errs = []; m.struct = []; m.heads = []; m.ids = {}; m.name2id = {}; m.allow = {}; m.seclines = []; m.bold = set(); m.fences = []
    d, err = md_scan(root, src)
    if d is None: m.struct.append(f"{SPEC}: Markdown reader: {err}"); return m
    toks = d["tokens"]; lines = src.split("\n"); m.ntokens = len(toks)
    if d["references"]: m.struct.append(f"{SPEC}: link reference definition(s) {d['references'][:3]} refused (a definition is not rendered and is read by no line check)")
    cur = [0]   # the line of the enclosing block (inline tokens have no map)
    for i, t in enumerate(toks):
        if t["map"]: cur[0] = t["map"][0] + 1
        ln = cur[0]; ty = t["type"]
        if ty not in MD_BLOCK_OK: m.struct.append(f"{SPEC}:{ln}: Markdown node `{ty}` is not on the spec allow-list (allowed: heading, paragraph, list, table, ```lean code block, text, inline code, strong, emphasis, soft line break)")
        if ty in MD_TOP_ONLY and t["level"] != 0: m.struct.append(f"{SPEC}:{ln}: a {ty.split('_')[0]} inside another block (list item / block quote) is refused: a heading or table is a top-level block")
        if ty == "fence":
            if (t["info"].split() or [""])[0] != "lean": m.struct.append(f"{SPEC}:{ln}: code fence with info {t['info']!r} refused: a code block is a `lean` block (the language is the first word of the info string, as on GitHub)")
        if ty == "inline":
            kids = t["children"] or []; skip = set()
            for j, c in enumerate(kids):
                if c["type"] == "link_open":
                    # a link is accepted only when what a reader SEES is its target (a GFM autolink, `<http://x>`, `[u](u)`): no title, no hidden target
                    k = j + 1
                    while k < len(kids) and kids[k]["type"] != "link_close": k += 1
                    inner = kids[j + 1:k]; at = dict(c["attrs"] or [])
                    vis = "".join(x["content"] for x in inner if x["type"] == "text")
                    href = at.get("href", "")
                    if k >= len(kids) or any(x["type"] != "text" for x in inner) or set(at) != {"href"} or href not in (vis, "mailto:" + vis, "http://" + vis):
                        m.struct.append(f"{SPEC}:{ln}: link {vis[:30]!r} -> {href[:40]!r} refused: only a link whose visible text is its target is accepted")
                    skip.update(range(j, min(k, len(kids) - 1) + 1))
            for j, c in enumerate(kids):
                if j in skip: continue
                if c["type"] not in MD_INLINE_OK: m.struct.append(f"{SPEC}:{ln}: Markdown inline node `{c['type']}` ({c['content'][:30]!r}{c['markup'][:10]!r}) is not on the spec allow-list")
            for j in range(len(kids) - 2):
                if kids[j]["type"] == "strong_open" and kids[j + 1]["type"] == "text" and kids[j + 2]["type"] == "strong_close": m.bold.add(kids[j + 1]["content"])
            if i > 0 and toks[i - 1]["type"] == "paragraph_open" and i > 1 and toks[i - 2]["type"] == "list_item_open" and TASK.match(t["content"]):
                m.struct.append(f"{SPEC}:{ln}: task list item refused (GitHub renders a checkbox)")
    # top-level blocks and the non-blank lines they cover
    top = [(i, t) for i, t in enumerate(toks) if t["level"] == 0 and t["map"] and t["type"] != "inline"]
    covered = set()
    for _, t in top: covered.update(range(t["map"][0], t["map"][1]))
    for k, l in enumerate(lines):
        if l.strip() and k not in covered: m.struct.append(f"{SPEC}:{k + 1}: line is part of no parsed Markdown block (refused)")
    # headings (top level only), #### ids
    for i, t in top:
        if t["type"] == "heading_open":
            txt = toks[i + 1]["content"]; m.heads.append(norm(txt))
            if t["tag"] == "h4":
                mm = re.match(r"^(.+?)\s+\((`.*)$", txt)
                if mm:
                    hid = [x.strip() for x in mm.group(1).split("/") if x.strip()]
                    hnm = [x for x in re.findall(r"`([^`]+)`", mm.group(2)) if re.fullmatch(r"[\w']+", x)]
                    for k, hi in enumerate(hid):
                        names = [hnm[k]] if len(hid) == len(hnm) else hnm[:1]
                        m.ids[hi] = names[0] if names else ""
                        for nm in names: m.name2id.setdefault(nm, set()).add(hi)
    # the allow-list section: top-level blocks from its heading to the next heading of its level or higher
    in_sec = False; sec_lvl = 0
    for i, t in top:
        if t["type"] == "heading_open":
            lvl = int(t["tag"][1]); txt = toks[i + 1]["content"]
            if re.match(re.escape(SEC), norm(txt)) and not in_sec:
                in_sec = True; sec_lvl = lvl
                m.seclines += [norm(x) for x in lines[t["map"][0]:t["map"][1]] if x.strip()]; continue
            if in_sec and lvl > sec_lvl:
                m.seclines += [norm(x) for x in lines[t["map"][0]:t["map"][1]] if x.strip()]; continue
            in_sec = False; continue
        if not in_sec: continue
        m.seclines += [norm(x) for x in lines[t["map"][0]:t["map"][1]] if x.strip()]
        if t["type"] == "table_open":
            j = i + 1; depth = 1; cells = []; row = None
            while j < len(toks) and not (toks[j]["type"] == "table_close" and toks[j]["level"] == 0):
                tj = toks[j]
                if tj["type"] == "tr_open": row = (tj["map"][0], [])
                elif tj["type"] in ("th_open", "td_open"): row[1].append(toks[j + 1]["content"])
                elif tj["type"] == "tr_close": cells.append(row)
                j += 1
            for ln0, cs in cells:
                raw = lines[ln0]
                rawcells = [c.strip() for c in re.split(r"(?<!\\)\|", raw.strip().strip("|"))]
                rawcells = [c.replace("\\|", "|") for c in rawcells]
                if rawcells != [c.strip() for c in cs]: m.struct.append(f"{SPEC}:{ln0 + 1}: table row cells differ between the line text and markdown-it (extra / missing cell?): {len(rawcells)} vs {len(cs)}"); continue
                if re.fullmatch(r"FC-\d+", cs[0].strip()):
                    if len(cs) < 5: m.errs.append(f"{SPEC}: allow-list row {cs[0].strip()} must have 5 cells (id, sentence, ref, premises, conclusion)"); continue
                    fid = cs[0].strip()
                    if fid in m.allow: m.errs.append(f"{SPEC}: duplicate allow-list id {fid}")
                    m.allow[fid] = dict(text=ntext(cs[1]), ref=cs[2].strip(), prem=cs[3].strip(), concl=cs[4].strip(), line=norm(raw))
                elif re.match(r"FC-", cs[0].strip()): m.errs.append(f"{SPEC}: allow-list row {cs[0].strip()} must have 5 cells (id, sentence, ref, premises, conclusion)")
    # every ```lean fence at any nesting: label = the inline code that ends the paragraph right before it
    for i, t in enumerate(toks):
        if t["type"] != "fence": continue
        body = t["content"].split("\n")
        if body and body[-1] == "": body = body[:-1]
        label = None
        if i >= 3 and toks[i - 1]["type"] == "paragraph_close" and toks[i - 3]["type"] == "paragraph_open" and toks[i - 2]["type"] == "inline" and toks[i - 3]["level"] == t["level"]:
            kids = toks[i - 2]["children"] or []
            if kids and kids[-1]["type"] == "code_inline":
                mm = re.fullmatch(r"((?:Companions|tests)/[\w/]+\.lean):(\d+)", kids[-1]["content"])
                if mm: label = (mm.group(1), int(mm.group(2)))
        m.fences.append(dict(line=t["map"][0] + 1, body=[x.rstrip() for x in body], label=label, level=t["level"]))
    return m

def spec_src(root, texts=None): return read_text(root, SPEC, texts)
def spec_structure(root, src=None, texts=None):
    """the spec's Markdown nodes that are not on the allow-list (markdown-it's reading; see the block comment above)"""
    return list(spec_model(root, src if src is not None else spec_src(root, texts)).struct)
def load_spec(root, texts=None):
    m = spec_model(root, spec_src(root, texts))
    return m.ids, m.name2id, m.allow, m.errs, m.seclines, m.heads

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
# a POINTER is names + cites + labels + fixed words; no relation, comparison or operator between names (symbols or words)
RELATION = re.compile(r"[≤≥<>=≠≈≡∀∃∧∨¬→←↔⇒⇔∈∉⊆⊂∣+*×÷%^~&]|\bexceed|\bbelow\b|\babove\b|\bbeyond\b|\bmore than\b|\bless than\b|\bat (?:least|most)\b|\bgreater|\bsmaller|\blarger|\bfewer|\bequals?\b|\bthan\b|\bsame\b|\bnever\b|\balways\b|\bevery\b|\bbetter\b|\bworse\b|\bhigher\b|\blower\b|\bbounds?\b|\bminus\b|\bplus\b|\bwithin\b", re.I)
PUNCT_OK = set(list(",;:.!?()[]{}/|·–—§…"))
TOK = re.compile(r"[^\s,;:()\[\]{}/|·–—+*=]+|\S")
TAG = re.compile(r"\[(FC-\d+)\]")
BT = re.compile(r"`([^`]+)`")

class Ctx:
    def __init__(self, root, texts=None):
        self.root = root
        self.thms, self.lean_all = lean_decls(root)
        self.sigs = lean_sigs(root)
        self.thm_n = thm_counts(root)
        self.ts_all = ts_decls(root)
        self.ids, self.name2id, self.allow, self.errs, self.seclines, self.heads = load_spec(root, texts)
        self.spec_bold = spec_model(root, spec_src(root, texts)).bold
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
    rel = RELATION.search(PHRASES.sub(" ", s))
    if rel: return False, f"a pointer holds names, cites and labels only, not the relation or operator `{rel.group(0)}`"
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
        if t.lower() in POINTER_VOCAB or LABEL.match(t) or t in ctx.ids or t in PUNCT_OK or t == "docs/feed-relay-spec.md": continue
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
    for k, line in enumerate(read_path(p, LOCK).split("\n"), 1):
        if k == 1 or not line.strip(): continue
        c = line.split("\t")
        if len(c) != 4 or not c[2].isdigit() or int(c[2]) < 1: errs.append(f"{LOCK}:{k}: want 4 columns (file, class, count >= 1, text), got {len(c)}"); continue
        rows.append((k, c[0], c[1], c[3], int(c[2])))
    return rows, errs

def row_lines(root):
    """the sim / e2e source lines (whitespace-normalised) an allow-list `row:` row may quote"""
    out = []
    for f in ROW_FILES:
        p = os.path.join(root, f)
        if os.path.exists(p): out += [ntext(l) for l in read_path(p, f).split("\n")]
    return out

NO_ID_PHRASE = "no §Theorems id, stated by its own Lean signature"
def premises_free_text(cell):
    """what is left of a thm: premises cell after the backticked binders, `spec §Theorems <ids>` cites, the fixed phrase and separators"""
    s = BT.sub(" ", cell).replace(NO_ID_PHRASE, " ")
    s = re.sub(r"spec\s+§Theorems(?:\s*[,/]?\s*(?:and\s+)?[A-Za-z0-9][\w-]*)*", " ", s)
    s = re.sub(r"\band\b|[;,.\s]", " ", s)
    return norm(s)
ROW_PREM = re.compile(r'the \d+ named rows of "([^"]+)" only')
def fc_template(ctx, r):
    """-> (template sentence or None, errors): the ONLY sentence an allow-list row may carry.
    thm:<name>: `<name>`: if `P1` and `P2`, then `C`.   (P = the type of EVERY hypothesis binder of the signature, C = the whole conclusion)
    row:<id>:   <id>: <assertion>                         (assertion = the quoted condition, found in one sim/e2e line with the row id)"""
    errs = []
    refs = [x.strip() for x in re.split(r"[;,]", r["ref"]) if x.strip()]
    if len(refs) != 1: return None, ["exactly one reference (thm:<name> or row:<id>) is allowed"]
    m = re.fullmatch(r"(thm|row):(.+)", refs[0])
    if not m: return None, [f"reference '{refs[0]}' is neither thm:<name> nor row:<id>"]
    cc = BT.findall(r["concl"])
    if m.group(1) == "thm":
        nm = m.group(2)
        if nm not in ctx.thms: return None, [f"theorem {nm} does not exist"]
        if ctx.thm_n.get(nm, 0) > 1: return None, [f"theorem name {nm} is ambiguous: {ctx.thm_n[nm]} declarations share the short name (a thm: reference must resolve to one signature)"]
        for i in ctx.name2id.get(nm, ()):
            if i not in r["prem"]: errs.append(f"premises must cite spec §Theorems {i} for {nm}")
        sig, concl, hyps = ctx.sigs.get(nm, ("", "", []))
        frags = [ntext(x) for x in BT.findall(r["prem"])]
        if not frags and hyps: errs.append("premises must quote (in backticks) the theorem's hypotheses verbatim")
        free = premises_free_text(r["prem"])
        if free: errs.append(f"premises cell holds prose outside the quoted binders and the fixed phrases (`{free[:80]}`): it may hold only backticked binders, `spec §Theorems <id>` and `{NO_ID_PHRASE}`")
        for fr in frags:
            if fr not in sig: errs.append(f"premises fragment `{fr}` is not verbatim in the signature of {nm}")
        quoted = {fr for fr in frags if re.fullmatch(r"[({\[⦃].+[)}\]⦄]", fr)}
        want = {g for g, _, _ in hyps}
        for g in sorted(want - quoted): errs.append(f"premises must quote every hypothesis of {nm}: `{g}` is missing")
        for g in sorted(quoted - want): errs.append(f"premises quote `{g}`, which is not a hypothesis binder of {nm}")
        if len(cc) != 1: errs.append("the conclusion cell must be one backticked text (the signature text after the binder colon)"); return None, errs
        if ntext(cc[0]) != concl: errs.append(f"conclusion `{ntext(cc[0])}` differs from the signature's `{concl}` of {nm}"); return None, errs
        body = f"`{concl}`." if not hyps else "if " + " and ".join(f"`{t}`" for _, t, _ in hyps) + f", then `{concl}`."
        return f"`{nm}`: {body}", errs
    rid = m.group(2)
    pm = ROW_PREM.fullmatch(r["prem"].strip())
    if not pm: errs.append('premises cell of a row: reference must be exactly `the <N> named rows of "<label>" only` (no other prose)')
    elif f"{pm.group(1)}." not in ctx.spec_bold: errs.append(f'premises cell names the row set "{pm.group(1)}", which is no bold item label of the spec')
    if len(cc) != 1: return None, ["the conclusion cell must be one backticked text (the quoted assertion of the row)"]
    a = ntext(cc[0])
    if not any(rid in l and a in l for l in row_lines(ctx.root)): errs.append(f"the assertion `{a}` is not on one sim/e2e source line with the row id {rid}")
    return f"{rid}: {a}", errs

def validate_allow(ctx):
    errs = list(ctx.errs)
    for k, r in ctx.allow.items():
        if not r["prem"] or r["prem"] in ("-", "n/a"): errs.append(f"{k}: premises cell empty")
        if not r["text"]: errs.append(f"{k}: empty sentence"); continue
        tpl, e = fc_template(ctx, r)
        errs += [f"{k}: {x}" for x in e]
        if tpl is not None and ntext(r["text"]) != ntext(tpl):
            errs.append(f"{k}: the sentence is not the template of its reference (the sentence does not contain the premises and the conclusion exactly, nothing more): want `{tpl}`")
    return errs

def scan_all(root, texts=None):
    """-> {rel: [(line, text)]} for the scope files and the spec section"""
    out = {}
    for rel in SCOPE:
        p = os.path.join(root, rel)
        src = (texts or {}).get(rel)
        if src is None:
            if not os.path.exists(p): out[rel] = None; continue
            src = read_path(p, rel)
        else: src = check_bytes_text(rel, src)
        out[rel] = entries(rel, src)
    return out

# OUTPUT (Lean string literals: scenario labels and result templates the sim prints): a human class like PLAIN; the screen refuses a
# string that sets the relay against Core with an ordering / quantifier word, unless it is the FC-n string of an allow-list row
OUTPUT_SCREEN = re.compile(r">=|≥|\bat least\b|\bnever\b|\balways\b|\bmore than\b|\bless than\b|\bbetter\b|\bworse\b|\bat most\b|\bguarantee|\bbelow\b|\babove\b|\bexceeds?\b", re.I)
def output_claim(t):
    """r16 #6: the string sets something against Core with an ordering word. Case-insensitive (`BELOW-CORE`), no `relay` word needed (the G8 SWEEP template
    names no relay), and the string literals nested in an interpolation hole (`{if ge then "" else " BELOW-CORE"}`) are text of the output; other hole code is not."""
    t = re.sub(r"\{[^{}]*\}", lambda m: " ".join(re.findall(r'"([^"]*)"', m.group(0))) + " ", t)
    return bool(re.search(r"\bcore\b", t, re.I) and OUTPUT_SCREEN.search(t))

def fc_string_extra(t, rid, assertion):
    """-> the text of an FC-n Lean string left after the row id, the quoted assertion and the interpolation holes, when that rest sets something against
    something with an ordering / quantifier word or reads as a funding claim (the screen of OUTPUT strings and of PLAIN lines); '' when it does not"""
    s = t[4:] if t.startswith("STR ") else t
    d = 0; keep = []
    for ch in s:
        if ch == "{": d += 1
        elif ch == "}": d = max(0, d - 1)
        elif d == 0: keep.append(ch)
    s = "".join(keep).replace(assertion, " ").replace(rid, " ")
    s = norm(s)
    return s if (OUTPUT_SCREEN.search(s) or looks_like_claim(s)) else ""

def check(root, texts=None, spec_override=None, lock_override=None):
    try: return _check(root, texts, spec_override, lock_override)
    except InputRefused as e: return [f"FAIL input refused: {e}"], {}, {}, {}, None, {}

def _check(root, texts=None, spec_override=None, lock_override=None):
    ctx = Ctx(root, texts)
    errs = []
    scanned = scan_all(root, texts)
    seclines = ctx.seclines
    lock, lerr = read_lock(root) if lock_override is None else lock_override
    errs += lerr
    reg = {}
    for k, f, c, t, cnt in lock:
        if (f, t) in reg: errs.append(f"{LOCK}:{k}: {f}: text registered twice: {t[:80]}")
        reg[(f, t)] = (c, k, cnt)
    present = {}; count = {}
    for rel in SCOPE:
        if scanned[rel] is None: errs.append(f"{rel}: scoped file missing"); continue
        for ln, t in scanned[rel]:
            present.setdefault((rel, t), ln); count[(rel, t)] = count.get((rel, t), 0) + 1
    for t in seclines: present.setdefault((SPEC, t), 0); count[(SPEC, t)] = count.get((SPEC, t), 0) + 1
    ncls = {}
    for (f, t), ln in sorted(present.items(), key=lambda x: (x[0][0], x[1])):
        r = reg.get((f, t))
        if r is None:
            errs.append(f"{f}:{ln}: prose line not registered in {LOCK} (new or edited): {t[:150]}"); continue
        c, k, cnt = r; ncls[c] = ncls.get(c, 0) + 1
        if count[(f, t)] != cnt:
            errs.append(f"{f}:{ln}: registered line occurs {count[(f, t)]} times but the lock says {cnt} (a copy of a registered line, or a deleted copy; update the lock row): {t[:100]}")
        ce = cite_check(ctx, t)
        if ce: errs.append(f"{f}:{ln}: {ce}")
        isstr = t.startswith("STR ")
        if c in ("DRAFT", "UNCLASSIFIED"): errs.append(f"{LOCK}:{k}: class {c} is not accepted (a person classes it POINTER / FC-n / PLAIN / OUTPUT): {t[:100]}")
        elif c == "POINTER":
            ok, why = classify_pointer(ctx, t)
            if isstr: ok, why = False, "a string literal is code output, not a pointer"
            if not ok: errs.append(f"{f}:{ln}: class POINTER but {why}: {t[:120]}")
        elif c == "PLAIN":
            if isstr: errs.append(f"{f}:{ln}: a Lean string literal is class OUTPUT, not PLAIN: {t[:100]}")
            if TAG.search(t): errs.append(f"{f}:{ln}: PLAIN line carries an [FC-n] tag: {t[:100]}")
            if looks_like_claim(t): errs.append(f"{f}:{ln}: PLAIN line reads as a funding claim (reword, or point to the spec): {t[:140]}")
            for name in BT.findall(t):
                if identish(name) and name not in ctx.lean_all and name not in ctx.ts_all and CITE.search(t):
                    errs.append(f"{f}:{ln}: names `{name}`, which is no declaration in the Lean/TS source")
        elif c == "OUTPUT":
            if not isstr: errs.append(f"{f}:{ln}: class OUTPUT is for Lean string literals (STR ...), not comments: {t[:100]}")
            elif output_claim(t): errs.append(f"{f}:{ln}: OUTPUT string sets the relay against Core with an ordering or quantifier word (class it FC-n through an allow-list row, or drop it): {t[:140]}")
        elif re.fullmatch(r"FC-\d+", c):
            row = ctx.allow.get(c)
            if row is None: errs.append(f"{f}:{ln}: {c} is not in the spec allow-list"); continue
            tpl, _ = fc_template(ctx, row)
            if f == SPEC:
                if t != row["line"] or not t.startswith(f"| {c} |"): errs.append(f"{f}: lock row {c} text is not the allow-list row {c}")
            elif isstr:
                m = re.fullmatch(r"row:(.+)", row["ref"].strip())
                cc = BT.findall(row["concl"])
                if not (m and len(cc) == 1 and ntext(cc[0]) in t and m.group(1) in t): errs.append(f"{f}:{ln}: {c} string must contain the row id and the quoted assertion of a row: allow-list row: {t[:100]}")
                else:
                    extra = fc_string_extra(t, m.group(1), ntext(cc[0]))
                    if extra: errs.append(f"{f}:{ln}: {c} string carries text beyond the row id, the quoted assertion and the label that reads as a claim (`{extra[:100]}`): {t[:100]}")
                    ctx.used.add(c)
            else:
                tags = TAG.findall(t)
                body = re.sub(r"\s+([.;!?])$", r"\1", ntext(TAG.sub("", t)))
                if tags != [c]: errs.append(f"{f}:{ln}: {c} line must carry exactly the tag [{c}]: {t[:100]}")
                elif body != row["text"]: errs.append(f"{f}:{ln}: text differs from allow-list row {c}: {t[:100]}")
                else: ctx.used.add(c)
        else: errs.append(f"{LOCK}:{k}: unknown class {c}")
    for (f, t), (c, k, cnt) in reg.items():
        if (f, t) not in present: errs.append(f"{LOCK}:{k}: stale lock row (the line is no longer in {f}): {t[:100]}")
    # position order: the lock lists the lines of a file in the order of their first occurrence in the file; a swap of two comments / docstrings
    # (same lines, other places) changes the order and fails until the lock rows are moved (`regen` writes the order of the file)
    lockseq = {}
    for k, f, c, t, cnt in lock: lockseq.setdefault(f, []).append(t)
    for f in SCOPE + [SPEC]:
        seen = []; sset = set()
        srcseq = ([t for _, t in scanned[f]] if f != SPEC and scanned.get(f) else list(seclines) if f == SPEC else [])
        for t in srcseq:
            if t not in sset: sset.add(t); seen.append(t)
        common = set(seen) & set(lockseq.get(f, []))
        a = [t for t in seen if t in common]; b = list(dict.fromkeys(t for t in lockseq.get(f, []) if t in common))
        if a != b:
            kk = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
            errs.append(f"{f}: the order of the prose lines differs from the order of the lock rows (a swapped or moved comment / docstring?); first difference: file has `{a[kk][:70]}` where the lock has `{b[kk][:70]}`")
    errs += validate_allow(ctx)
    errs += invisible_chars(root, texts)
    errs += spec_blocks(root, texts)[0]
    errs += spec_structure(root, texts=texts)
    for t in sorted(set(ctx.allow) - ctx.used): errs.append(f"{t}: allow-list row is not used by any source line (stale)")
    return errs, ncls, present, reg, ctx, count

# r17 (council r16 #2 / #7, r15-9b): characters a reader cannot see, or that some tools read as a line break or a word join, are refused in every scoped file
# and in the whole spec: any space separator other than U+0020 (NBSP, U+2003 ...), the line / paragraph separators U+2028 / U+2029, format characters
# (U+200B..U+200F, U+2060, U+FEFF, bidi controls ...), control characters other than TAB and LF, private-use / unassigned / surrogate code points,
# and the blank letters U+2800, U+3164, U+115F, U+1160, U+FFA0, U+180E. So a heading cannot hide behind `#`+NBSP, a TS `//` comment cannot end early at
# U+2028, and two words cannot be joined by an invisible character.
INVIS_EXTRA = set("\u2800\u3164\u115f\u1160\uffa0\u180e")
# r17 self-attack: deny by default. A non-ASCII character is accepted only if it is on this list (the math / punctuation the scope uses);
# anything else (combining marks such as U+034F / U+FE0F, Cyrillic or other look-alike letters) is refused, so a claim word cannot be
# disguised. Greek alpha (a look-alike of `a`) is accepted only as a standalone token (no ASCII letter, digit or `_` on either side).
NONASCII_OK = set("\u03b1\u2091\u2074\u27e9\u230b\u2309\u00a7\u00b7\u2016\u27e8\u230a\u2308\u2264\u2227\u2192\u2200\u2208\u2203\u22a2"
                  "\u2228\u00d7\u2265\u00ac\u2193\u2260\u2194\u2190\u2212\u00b1\u21d2")
def _word(c): return c.isascii() and (c.isalnum() or c == "_")
def invisible_chars(root, texts=None):
    import unicodedata
    errs = []
    for rel in SCOPE + [SPEC]:
        src = (texts or {}).get(rel)
        if src is None:
            p = os.path.join(root, rel)
            if not os.path.exists(p): continue
            src = read_path(p, rel)
        else: src = check_bytes_text(rel, src)
        for no, line in enumerate(src.split("\n"), 1):
            if rel != SPEC:
                for m in re.finditer(r"\\[ux]", line):   # r17 self-attack: a \u / \x escape could spell a claim word the checker never reads
                    errs.append(f"{rel}:{no}:{m.start() + 1}: escape `{m.group(0)}` is refused in the FeedRelay prose scope (write the character, or ASCII)")
            for col, ch in enumerate(line, 1):
                cat = unicodedata.category(ch)
                if ch in INVIS_EXTRA or (cat in ("Zs", "Zl", "Zp", "Cf", "Co", "Cn", "Cs") and ch != " ") or (cat == "Cc" and ch != "\t"):
                    errs.append(f"{rel}:{no}:{col}: invisible / separator character U+{ord(ch):04X} ({cat}) is refused in the FeedRelay prose scope")
                elif ord(ch) > 127 and (ch not in NONASCII_OK or (ch == "\u03b1" and (_word(line[col - 2] if col > 1 else " ") or _word(line[col] if col < len(line) else " ")))):
                    errs.append(f"{rel}:{no}:{col}: non-ASCII character U+{ord(ch):04X} ({cat}) is not on the FeedRelay allow-list (NONASCII_OK; Greek alpha only as a standalone token)")
    return errs

# r17 (council r16 #7, r15-9b TS residuals `a.of / 2`, `1./2`): the TS lexer above is a heuristic; `crosscheck` compares what it extracts from
# client/feedrelay.ts (every comment line, string / template literal and regex literal, by line, kind and exact text) with what the real TypeScript
# scanner and parser see (ci/feedrelay_tsscan.mjs; typescript pinned in package.json). Any difference fails, so the prose lock and the strip
# check read the client exactly as TypeScript does.
TSSCAN = "ci/feedrelay_tsscan.mjs"
TS_SCOPE = [r for r in SCOPE if r.endswith(".ts")]
def ts_items(src):
    import collections
    ln = line_index(src); out = []
    for kind, s, e in ts_tokens(src):
        if kind == "lc": out.append((ln(s), "lc", src[s + 2:e]))
        elif kind == "bc":
            body = src[s + 2:e - 2] if src[e - 2:e] == "*/" else src[s + 2:e]
            for k, piece in enumerate(body.split("\n")): out.append((ln(s) + k, "bc", piece))
        elif kind == "str": out.append((ln(s), "str", src[s + 1:e - 1]))
        else: out.append((ln(s), "rx", src[s:e]))
    return collections.Counter(out)
def ts_truth(root, rel, src=None):
    import json, subprocess, shutil, collections, tempfile
    lib = os.environ.get("FR_TSLIB") or os.path.join(root, "node_modules", "typescript", "lib", "typescript.js")
    if not os.path.isfile(lib): lib = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "node_modules", "typescript", "lib", "typescript.js")
    node = shutil.which("node")
    if not node: return None, "node is not installed (CI: actions/setup-node)"
    if not os.path.isfile(lib): return None, f"{lib} missing: run `npm ci --ignore-scripts` in companions (typescript is pinned in package.json)"
    path = os.path.join(root, rel); tmp = None
    if src is not None:
        tmp = tempfile.NamedTemporaryFile("w", suffix=".ts", delete=False, encoding="utf-8"); tmp.write(src); tmp.close(); path = tmp.name
    try:
        r = subprocess.run([node, os.path.join(os.path.dirname(os.path.abspath(__file__)), "feedrelay_tsscan.mjs"), lib, path], capture_output=True, text=True)
    finally:
        if tmp: os.unlink(tmp.name)
    if r.returncode != 0: return None, f"{TSSCAN} failed: {r.stderr[-300:]}"
    d = json.loads(r.stdout)
    if d["parseErrors"]: return None, f"typescript reports parse errors in {rel}: {d['parseErrors'][:2]}"
    try: pin = json.load(open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "package.json")))["devDependencies"]["typescript"]
    except Exception as e: return None, f"package.json does not pin typescript in devDependencies ({e})"
    if d["ts"] != pin: return None, f"typescript {d['ts']} is installed, package.json pins {pin} (npm ci)"
    k2 = {"str": "str", "rx": "rx", "lc": "lc", "bc": "bc"}
    return collections.Counter((it["line"], k2[it["k"]], it["text"]) for it in d["items"]), d["ts"]
def crosscheck(root, texts=None):
    errs = []
    for rel in TS_SCOPE:
        src = read_text(root, rel, texts)
        truth, ver = ts_truth(root, rel, src)
        if truth is None: errs.append(f"lexer cross-check {rel}: {ver}"); continue
        mine = ts_items(src)
        for (no, k, t), c in sorted((truth - mine).items()): errs.append(f"lexer cross-check {rel}:{no}: TypeScript {ver} sees a {k} the Python lexer does not extract: {t[:110]}")
        for (no, k, t), c in sorted((mine - truth).items()): errs.append(f"lexer cross-check {rel}:{no}: the Python lexer extracts a {k} TypeScript {ver} does not see: {t[:110]}")
    return errs

# r19 (council r18 #1): `leancross` compares the checker's reading of every scoped Lean file (comment / string / token class of each character,
# `lean_classes`) with Lean's OWN parser's (ci/feedrelay_leanscan.lean: header processed, every command parsed by `Lean.Parser.parseCommand`). Any
# difference, any parse error, any CR / NUL byte fails. Runs in the CI job `feedrelay` (Lean and the pins built); the lint job has no Lean.
LEANSCAN = "ci/feedrelay_leanscan.lean"
LEAN_SCOPE = [r for r in SCOPE if r.endswith(".lean")]
def lean_truth(root, rel, src=None):
    """-> (class string from Lean, None) or (None, error text)"""
    import tempfile
    here = md_dirs(); cmd = os.environ.get("FR_LEANSCAN")
    cmd = cmd.split() if cmd else ["lake", "env", "lean", "--run", os.path.join(here, LEANSCAN)]
    if not shutil.which(cmd[0]): return None, f"`{cmd[0]}` is not installed (CI job feedrelay has Lean)"
    path = os.path.join(root, rel); tmp = None
    if src is not None:
        os.makedirs(os.path.join(root, "tests"), exist_ok=True)
        tmp = tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8", newline="\n", dir=tempfile.gettempdir()); tmp.write(src); tmp.close(); path = tmp.name
    try:
        r = subprocess.run(cmd + [path], capture_output=True, text=True, cwd=here)
    finally:
        if tmp: os.unlink(tmp.name)
    if r.returncode != 0: return None, f"Lean's parser refuses the file (rc {r.returncode}): " + (r.stderr or r.stdout).strip()[-400:]
    out = r.stdout.split("\n")
    if len(out) < 2 or not out[0].startswith("LEANSCAN "): return None, "unexpected leanscan output: " + r.stdout[:200]
    return out[1], out[0]
def leancross(root, texts=None, rels=None):
    errs = []
    for rel in (rels or LEAN_SCOPE):
        src = read_text(root, rel, texts)
        truth, info = lean_truth(root, rel, src if texts and texts.get(rel) is not None else None)
        if truth is None: errs.append(f"Lean cross-check {rel}: {info}"); continue
        mine = lean_classes(src)
        if len(truth) != len(mine): errs.append(f"Lean cross-check {rel}: Lean reads {len(truth)} characters, the checker {len(mine)}"); continue
        if truth == mine: continue
        names = {"S": "string literal", "C": "comment", "T": "code", " ": "white space"}
        bad = [i for i in range(len(mine)) if truth[i] != mine[i]]
        starts = [i for k, i in enumerate(bad) if k == 0 or bad[k - 1] != i - 1][:6]
        for i in starts:
            ln = src.count("\n", 0, i) + 1; col = i - (src.rfind("\n", 0, i) + 1) + 1
            errs.append(f"Lean cross-check {rel}:{ln}:{col}: Lean {info.split()[1]} reads a {names[truth[i]]}, the checker reads {names[mine[i]]} ({len(bad)} characters differ): {src[i:i + 40]!r}")
    return errs

# r17: the ```lean blocks of the spec that carry a `Companions/...lean:N` / `tests/...lean:N` label must be VERBATIM: the block equals the source lines
# from line N on (right-trimmed), its last line up to the `:=` that follows it in the source. A stale label or an edited copy fails.
def spec_blocks(root, texts=None):
    """r19: every ```lean code block of the spec, at ANY nesting (top level, list item, block quote: markdown-it's own reading), must carry a
    `Companions/...lean:N` / `tests/...lean:N` label (the inline code that ends the paragraph right before it) and be VERBATIM: the block equals the source
    lines from line N on (right-trimmed), its last line up to the `:=` that follows it in the source. A stale label, an edited copy, an unlabelled block
    (or a block markdown-it reads as code where the old line scan saw none) fails."""
    errs = []; n = 0
    for fe in spec_model(root, spec_src(root, texts)).fences:
        i = fe["line"]; body = fe["body"]; lab = fe["label"]
        if lab is None: errs.append(f"{SPEC}:{i}: a ```lean block without a `file:line` label (every code block in the spec is a labelled verbatim copy)"); continue
        n += 1; path = os.path.join(root, lab[0]); L = lab[1]
        if not os.path.exists(path): errs.append(f"{SPEC}:{i}: block label names a missing file {lab[0]}"); continue
        src = [x.rstrip() for x in read_path(path, lab[0]).split("\n")]
        got = src[L - 1:L - 1 + len(body)]
        ok = bool(body) and len(got) == len(body) and got[:-1] == body[:-1] and (got[-1] == body[-1] or (got[-1].startswith(body[-1]) and re.fullmatch(r"\s*:=.*", got[-1][len(body[-1]):]) is not None))
        if not ok: errs.append(f"{SPEC}:{i}: the ```lean block labelled {lab[0]}:{L} is not the source text from that line (stale label or edited copy)")
    return errs, n

CODEHASH = "ci/feedrelay-code-hashes.txt"
def strip_hashes(root, texts=None):
    import hashlib
    out = {}
    for rel in SCOPE:
        src = read_text(root, rel, texts)
        out[rel] = hashlib.sha256((strip_comments(rel, src) + "\n").encode("utf-8")).hexdigest()
    return out
def strip_check(root, texts=None):
    """the comment-blanked sources of the scoped files == the base pin: ci/feedrelay-code-hashes.txt lists sha256 of `strip FILE` output at the base"""
    errs = []; p = os.path.join(root, CODEHASH)
    if not os.path.exists(p): return [f"{CODEHASH}: missing"]
    want = {}
    for line in read_path(p, CODEHASH).split("\n"):
        line = line.strip()
        if line and not line.startswith("#"):
            h, rel = line.split(None, 1); want[rel.strip()] = h
    got = strip_hashes(root, texts)
    for rel in SCOPE:
        if rel not in want: errs.append(f"{CODEHASH}: no hash for {rel}")
        elif want[rel] != got[rel]: errs.append(f"{rel}: the comment-stripped source differs from the base pin (code changed, not only comments): sha256 {got[rel][:12]} != {want[rel][:12]}")
    return errs

def regen_rows(present, count, reg):
    """lock rows after `regen`: rows whose text is still present keep their class (count refreshed); every NEW line is UNCLASSIFIED (never POINTER,
    FC-n, PLAIN or OUTPUT: a person sets the class, and until then the check fails)."""
    old = {k: v[0] for k, v in reg.items()}
    rows = ["file\tclass\tcount\ttext"]; nd = 0
    for f in SCOPE + [SPEC]:
        for (ff, t), ln in sorted(((k, v) for k, v in present.items() if k[0] == f), key=lambda x: x[1]):
            c = old.get((f, t))
            if c is None: c = "UNCLASSIFIED"; nd += 1
            rows.append(f"{f}\t{c}\t{count[(f, t)]}\t{t}")
    return rows, nd

def main(argv):
    try: return _main(argv)
    except InputRefused as e: print("FAIL: input refused:", e); return 1

def _main(argv):
    root = os.environ.get("FR_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    mode = argv[0] if argv else "check"
    if mode == "strip-check":
        errs = strip_check(root)
        for e in errs: print("FAIL:", e)
        print(f"feedrelay code identity: {len(SCOPE)} scoped files, comment-stripped == base pin; {len(errs)} failures"); return 1 if errs else 0
    if mode == "blocks":
        errs, nb = spec_blocks(root)
        for e in errs: print("FAIL:", e)
        print(f"feedrelay spec: {nb} labelled ```lean blocks compared with the source; {len(errs)} failures"); return 1 if errs else 0
    if mode == "leancross":
        errs = leancross(root)
        for e in errs: print("FAIL:", e)
        print(f"feedrelay Lean cross-check against Lean's own parser: {', '.join(LEAN_SCOPE)}; {len(errs)} failures"); return 1 if errs else 0
    if mode == "crosscheck":
        errs = crosscheck(root)
        for e in errs: print("FAIL:", e)
        print(f"feedrelay TS lexer cross-check against the TypeScript scanner: {', '.join(TS_SCOPE)}; {len(errs)} failures"); return 1 if errs else 0
    if mode == "strip-hashes":
        for rel, h in strip_hashes(root).items(): print(f"{h}  {rel}")
        return 0
    if mode == "strip":
        rel = argv[1]; sys.stdout.write(strip_comments(rel, read_text(root, rel)) + "\n"); return 0
    errs, ncls, present, reg, ctx, count = check(root)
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
        rows, nd = regen_rows(present, count, reg)
        open(os.path.join(root, LOCK), "w", encoding="utf-8").write("\n".join(rows) + "\n")
        print(f"wrote {len(rows) - 1} rows ({nd} new, all UNCLASSIFIED: a person sets the class; regen never assigns POINTER, FC-n, PLAIN or OUTPUT)")
        return 0
    for e in errs: print("FAIL:", e)
    tot = sum(ncls.values())
    print(f"feedrelay prose lock: {tot} distinct lines registered " + ", ".join(f"{k} {v}" for k, v in sorted(ncls.items())) +
          f"; allow-list rows {len(ctx.allow)}; {len(errs)} failures")
    return 1 if errs else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
