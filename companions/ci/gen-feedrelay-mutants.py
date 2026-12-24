#!/usr/bin/env python3 -I -B
"""Automatic mutant set for the FeedRelay money path (add-on checklist item 4).

The set is generated from Companions/FeedRelay.lean by fixed operators, with no human choice of sites, so the
reviewers cannot invent new mutants: every executable site below is in the list, the list is committed
(ci/feedrelay-mutants.tsv) and CI regenerates it and compares.

Scope: every executable (non-theorem, non-comment, non-docstring) line from `def requireNonDup` to the end of the file:
the handlers, the pure decision functions (gate, split, plan, hold, EWMA, rate), the root / identity code and the constants.

Operators, one mutant per site (a site = one occurrence on one line):
  REQ   delete a whole-line `SolanaM.require (..) ERR`        (the guard is not enforced)
  IFF   `if C then` -> `if false then`                         (the branch is never taken)
  IFT   `if C then` -> `if true then`                          (the branch is always taken)
  CMP   one comparison operator: < <-> <=, > <-> >=, == <-> !=
  LOG   one boolean connective: && <-> ||
  NEG   `!x` -> `x` (a leading `!` on an identifier / paren)
  ARI   one + <-> -   (surrounded by spaces; money and index arithmetic)
  CST   one numeric literal n -> n+1 in a `def NAME : UIntN := n` constant
Operators added after the first review of PR #27 showed lines without a row (appended after the older ones: the ids of the 821 first mutants do not change):
  GRD   a stand-alone call `checkCfg ..`, `checkSourceIdentity ..`, `checkSystemProg ..`, `Mod.checkX ..` (not a `let`) -> `pure ()`  (the whole check is skipped)
  MIN   `min` <-> `max`
  MDC   `mulDiv64` <-> `mulDiv64Ceil`                           (rounding direction)
  DRP   `checkedAdd64 a b` -> `pure a` (the increment is lost);  `checkedSub64 a b E` -> `checkedSub64 b a E` (operands swapped)
  MUL   ` * ` -> ` + `
  BIT   `&&&` <-> `|||`                                         (field masks)
  SHF   `>>> N` -> `>>> N+16` (or N-16): the packed config reads the neighbouring field
Operators added after council r1 of the checklist review found guard helpers without a "guard removed" mutant (the ids of all earlier mutants do not change):
  KEY   a `requireKeyEq ..` statement -> `pure ()`                               (the key is not compared)
  DUP   one `requireNonDup x` call -> `pure ()` (and the body of the helper itself)  (that account may alias an earlier one)
  PDA   a `verifyPda3 ..` / `verifyPushPda ..` / `requireUpgradeAuthority ..` statement, continuation lines included -> `pure ()`

Usage:
  gen-feedrelay-mutants.py list  [FILE]             print the manifest (id, line, op, before, after) as TSV
  gen-feedrelay-mutants.py write DIR [FILE]         write DIR/<id>.lean (namespace Companions.Variants.FM<id>) and DIR/manifest.tsv
  gen-feedrelay-mutants.py one ID [FILE]            print the source of one mutant
  gen-feedrelay-mutants.py check MANIFEST [FILE]    regenerate the manifest and compare with the committed one (exit 1 on any difference)
"""
import re, sys, hashlib

SRC = 'Companions/FeedRelay.lean'
START_MARK = 'def requireNonDup'


def read(path):
    with open(path, 'rb') as f:
        b = f.read()
    if b'\r' in b or b'\0' in b:
        sys.exit('FAIL: CR / NUL in ' + path)
    return b.decode('utf-8').split('\n')


def exec_lines(lines):
    """Yield (index, code) for every executable line in scope: theorem blocks, docstrings and comments are skipped."""
    start = next(i for i, l in enumerate(lines) if l.startswith(START_MARK))
    in_thm = False
    in_block = 0  # /- ... -/ nesting
    for i in range(start, len(lines)):
        l = lines[i]
        # block comments / docstrings (a docstring starts at column 0 with /-- or /-!)
        j = 0
        code = ''
        while j < len(l):
            if in_block:
                if l.startswith('-/', j):
                    in_block -= 1; j += 2
                elif l.startswith('/-', j):
                    in_block += 1; j += 2
                else:
                    j += 1
            else:
                if l.startswith('/-', j):
                    in_block += 1; j += 2
                elif l.startswith('--', j):
                    break
                else:
                    code += l[j]; j += 1
        if not l.startswith((' ', '\t')) and l.strip() and not in_block:
            # a new top-level command: decides theorem or not (a line fully inside a block comment never gets here)
            in_thm = bool(re.match(r'(theorem|lemma|private theorem|protected theorem)\b', code))
        if in_thm or not code.strip():
            continue
        yield i, code


STR = re.compile(r'"(?:[^"\\]|\\.)*"')
CMP_RE = re.compile(r'<=|>=|==|!=|(?<![<>=!:\-|&])<(?![<>=\-|])|(?<![<>=!:\-|&])>(?![<>=\-|])')
LOG_RE = re.compile(r'(?<!&)&&(?!&)|(?<!\|)\|\|(?!\|)')   # not the bitwise &&& and |||
IF_RE = re.compile(r'\bif\b(?!\s*let\b)(.*?)\bthen\b')
ARI_RE = re.compile(r'(?<=[\w\)\]]) ([+\-]) (?=[\w\(])')
NEG_RE = re.compile(r'(?<![\w!])!(?=[\w\(])')
CST_RE = re.compile(r'^(def\s+[A-Z_0-9]+\s*:\s*UInt(?:8|16|32|64)\s*:=\s*)(0x[0-9A-Fa-f_]+|[0-9_]+)\b')
SWAP = {'<': '<=', '<=': '<', '>': '>=', '>=': '>', '==': '!=', '!=': '==', '&&': '||', '||': '&&', '+': '-', '-': '+'}


def mask(code):
    """Blank string literals so their contents are never mutated."""
    return STR.sub(lambda m: '"' + ' ' * (len(m.group(0)) - 2) + '"', code)


def args_of(part, start):
    """whitespace-separated arguments after `start` up to an unmatched ')' or the end of the line: [(begin, end)]"""
    out, k, n = [], start, len(part)
    while k < n:
        while k < n and part[k] == ' ':
            k += 1
        if k >= n or part[k] == ')':
            break
        s0, depth = k, 0
        while k < n:
            c = part[k]
            if c == '(':
                depth += 1
            elif c == ')':
                if depth == 0:
                    break
                depth -= 1
            elif c == ' ' and depth == 0:
                break
            k += 1
        out.append((s0, k))
    return out


def sites(lines):
    out = []
    for i, code in exec_lines(lines):
        orig = lines[i]
        # `code` has the same prefix as the line up to any comment start; work on the line itself and cut at the comment
        cut = len(code)
        m = mask(code)
        s = code.strip()
        if re.match(r'SolanaM\.require\b', s) and not s.endswith(('(', 'do')):
            out.append((i, 'REQ', 0, len(code), code.strip(), ''))
        for mm in IF_RE.finditer(m):
            a, b = mm.start(1), mm.end(1)
            while len(re.findall(r'\bif\b', code[a:b])) > len(re.findall(r'\bthen\b', code[a:b])):  # an `if` inside the condition: cut at the outer `then`
                n = re.compile(r'\bthen\b').search(code, b + 4)
                if not n: break
                b = n.start()
            out.append((i, 'IFF', a, b, code[a:b], ' false '))
            out.append((i, 'IFT', a, b, code[a:b], ' true '))
        for mm in CMP_RE.finditer(m):
            out.append((i, 'CMP', mm.start(), mm.end(), mm.group(0), SWAP[mm.group(0)]))
        for mm in LOG_RE.finditer(m):
            out.append((i, 'LOG', mm.start(), mm.end(), mm.group(0), SWAP[mm.group(0)]))
        for mm in NEG_RE.finditer(m):
            out.append((i, 'NEG', mm.start(), mm.end(), '!', ''))
        for mm in ARI_RE.finditer(m):
            out.append((i, 'ARI', mm.start(1), mm.end(1), mm.group(1), SWAP[mm.group(1)]))
        st = s.strip()
        if re.match(r'^(?:[A-Za-z]\w*\.)*(?:check)\w*\s+\S', st) and not st.startswith(('def', '@[', 'let', 'return')) and not st.endswith(':= do'):
            out.append((i, 'GRD', 0, len(code), st, ''))
        for mm in re.finditer(r'\b(min|max)\b', m):
            out.append((i, 'MIN', mm.start(), mm.end(), mm.group(1), 'max' if mm.group(1) == 'min' else 'min'))
        for mm in re.finditer(r'\bmulDiv64(Ceil)?\b', m):
            out.append((i, 'MDC', mm.start(), mm.end(), mm.group(0), 'mulDiv64' if mm.group(1) else 'mulDiv64Ceil'))
        for mm in re.finditer(r'\bchecked(Add|Sub)64\b', m):
            av = args_of(m, mm.end())
            if mm.group(1) == 'Add' and len(av) >= 2:
                out.append((i, 'DRP', mm.start(), av[1][1], code[mm.start():av[1][1]], 'pure ' + code[av[0][0]:av[0][1]]))
            elif mm.group(1) == 'Sub' and len(av) >= 3:
                out.append((i, 'DRP', av[0][0], av[1][1], code[av[0][0]:av[1][1]], code[av[1][0]:av[1][1]] + ' ' + code[av[0][0]:av[0][1]]))
        for mm in re.finditer(r'(?<=[\w\)\]]) \* (?=[\w\(])', m):
            out.append((i, 'MUL', mm.start() + 1, mm.start() + 2, '*', '+'))
        for mm in re.finditer(r'&&&|\|\|\|', m):
            out.append((i, 'BIT', mm.start(), mm.end(), mm.group(0), '|||' if mm.group(0) == '&&&' else '&&&'))
        for mm in re.finditer(r'>>> (\d+)', m):
            n = int(mm.group(1))
            out.append((i, 'SHF', mm.start(1), mm.end(1), mm.group(1), str(n + 16 if n < 48 else n - 16)))
        ind = len(code) - len(code.lstrip())
        if st.startswith('requireKeyEq '):
            out.append((i, 'KEY', 0, len(code), st, ''))
        if st.startswith('AccountView.requireNonDup '):
            out.append((i, 'DUP', 0, len(code), st, ''))
        for mm in re.finditer(r'(?<![\w.])requireNonDup (\w+)', m):
            if not st.startswith('def '):
                out.append((i, 'DUP', mm.start(), mm.end(), mm.group(0), 'pure ()'))
        if re.match(r'(?:verifyPda3|verifyPushPda|requireUpgradeAuthority)\s', st):
            k = i + 1
            while k < len(lines) and lines[k].strip() and len(lines[k]) - len(lines[k].lstrip()) > ind:
                k += 1
            out.append((i, 'PDA', k - i - 1, len(code), st, ''))
        mm = CST_RE.match(code)
        if mm:
            lit = mm.group(2); n = int(lit.replace('_', ''), 0)
            new = (hex(n + 1) if lit.startswith('0x') else str(n + 1))
            out.append((i, 'CST', mm.start(2), mm.end(2), lit, new))
    return out


def apply(lines, site, ns):
    i, op, a, b, before, after = site
    t = list(lines)
    whole = op in ('REQ', 'GRD', 'KEY', 'PDA') or (op == 'DUP' and after == '')
    if whole:
        for k in range(i + 1, i + 1 + (a if op == 'PDA' else 0)):
            t[k] = ''
        indent = re.match(r'\s*', t[i]).group(0)
        t[i] = indent + 'pure ()  -- mutant REQ: guard removed'
    else:
        t[i] = t[i][:a] + after + t[i][b:]
    return t


def manifest(lines):
    rows = []
    cnt = {}
    for s in sites(lines):
        i, op = s[0], s[1]
        k = (i, op)
        cnt[k] = cnt.get(k, 0) + 1
        mid = 'L%d%s%d' % (i + 1, op, cnt[k])
        m = apply(lines, s, None)
        h = hashlib.sha256(('\n'.join(m)).encode()).hexdigest()[:16]
        rows.append((mid, i + 1, op, s[4].strip()[:60], (s[5].strip() or '(deleted)')[:60], h, s))
    return rows


def render(lines, s, mid):
    t = apply(lines, s, None)
    txt = '\n'.join(t)
    return (txt.replace('namespace Companions.FeedRelay', 'namespace Companions.Variants.FM' + mid)
               .replace('end Companions.FeedRelay', 'end Companions.Variants.FM' + mid))


def main():
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    cmd = a[0]
    if cmd == 'list':
        f = a[1] if len(a) > 1 else SRC
        for r in manifest(read(f)):
            print('\t'.join(str(x) for x in r[:6]))
    elif cmd == 'write':
        import os
        d = a[1]; f = a[2] if len(a) > 2 else SRC
        os.makedirs(d, exist_ok=True)
        lines = read(f)
        with open(os.path.join(d, 'manifest.tsv'), 'w') as mf:
            for r in manifest(lines):
                with open(os.path.join(d, 'FM%s.lean' % r[0]), 'w') as o:
                    o.write(render(lines, r[6], r[0]))
                mf.write('\t'.join(str(x) for x in r[:6]) + '\n')
    elif cmd == 'one':
        f = a[2] if len(a) > 2 else SRC
        lines = read(f)
        for r in manifest(lines):
            if r[0] == a[1]:
                sys.stdout.write(render(lines, r[6], r[0])); break
        else:
            sys.exit('no such mutant ' + a[1])
    elif cmd == 'check':
        f = a[2] if len(a) > 2 else SRC
        want = ['\t'.join(str(x) for x in r[:6]) for r in manifest(read(f))]
        have = [l for l in open(a[1], encoding='utf-8').read().split('\n') if l]
        if want != have:
            import difflib
            for l in list(difflib.unified_diff(have, want, 'committed', 'regenerated', lineterm=''))[:40]:
                print(l)
            sys.exit('FAIL: the committed mutant manifest differs from the regenerated one (%d vs %d rows)' % (len(have), len(want)))
        print('mutant manifest ok: %d generated mutants == %s' % (len(want), a[1]))
    else:
        sys.exit(__doc__)


main()
