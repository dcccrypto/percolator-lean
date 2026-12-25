#!/usr/bin/env python3
"""Automatic mutant generator for the BufferTranche program (add-on checklist item 4, PROD-046/PROD-052).

Reads Companions/BufferTranche.lean and writes one mutant module per mutation under Companions/Variants/ (namespace
Companions.Variants.<ID>), plus a manifest (id, class, lines, original, mutated). Nobody edits the set by hand: the set is a pure
function of the source, so a reviewer cannot add a mutant that the generator did not already produce, and a changed source line
changes the manifest (CI diffs it against ci/btranche-mutants.tsv).

Scope = every line of the executable program, from `requireNonDup` to just before `dispatch` (all handlers and the helpers they call)
plus the pure ledger functions `lossSplitU` / `gainRemU` / `gainSplitU`. One edit per mutant, except the two plumbing groups:
  G  guard removed       a stand-alone `SolanaM.require (...) E` or a `requireX ...` / `checkX ...` / `pin ...` call becomes `pure ()`
  GN all `requireNonDup` calls of one handler/helper removed (account-aliasing checks; one mutant per enclosing def)
  GL the same `requireNonDup` calls, one source line at a time (appended after the rest; GN does not elaborate on some handlers)
  GW all `isWritable` requires of one handler/helper removed (runtime-flag checks; one mutant per enclosing def)
  B  boundary flipped    in one `SolanaM.require (COND)` condition, one operator: <= <-> <, >= <-> >, < -> <=, > -> >=, == <-> !=, && -> ||
  S  state write dropped a `storeU64/storeU32/storeU16/storeU8` to the cfg or receipt data becomes `pure ()`
  I  branch negated      `if COND then` / `else if COND then` becomes `if !(COND) then`
  A  ledger arithmetic   inside the pure ledger functions only: one `+` <-> `-`, and one boundary (<= < >= >) per occurrence
  Q  guard removed (qualified)  `LeanSVM.Token2022.checkTokenOr2022ProgWithErr ...` and other dotted `check*` calls become `pure ()`  (CALL_RE does not see them)
  J  inline / multi-line `if` negated   `if C then X`, `let v := if C then a else b`, `return (if C then a else b)` and an `if` whose condition spans lines
  K  condition operator flipped          one operator (<= < >= > == != && ||) of a condition outside `SolanaM.require (..) E` lines (those are class B)
  R  arithmetic call mutated             `mulDiv64` <-> `mulDiv64Ceil` (rounding direction), `checkedAdd64 a b` -> `pure a` / `pure b`, `checkedSub64 a b E` -> `pure a` / swapped operands
  V  PDA check removed   a `verifyPda3 ...` call becomes `pure ()` (CALL_RE does not match it; appended last)
  Q J K R V are appended after the older classes, so the ids of the first 467 mutants do not change.
A mutant that does not compile is not "killed by a test": the sweep reports it separately (killed by the Lean kernel when the first
error is inside a `theorem`, else REJECTED), and it does not count as a kill by the on-chain suites.

Usage:
  btranche_mutants.py list   [--src F]                  print the manifest (TSV)
  btranche_mutants.py gen    [--src F] [--out DIR] [--only ID,ID]   write Companions/Variants/<ID>.lean (and the manifest with --write-manifest)
  btranche_mutants.py check  [--src F] [--manifest F]   exit 1 when the manifest differs from what the source generates
"""
import argparse, hashlib, os, re, sys

CALL_RE = re.compile(r'^(?:SolanaM\.require\s*\(.*\)\s+\S+|(?:require[A-Z]\w*|check[A-Z]\w*|pin)\s+.*)$')
STORE_RE = re.compile(r'^store(?:U64|U32|U16|U8)\s+(?:cData|rData|\(rData|\(cData)\b.*$')
REQ_RE = re.compile(r'^SolanaM\.require\s*\((.*)\)\s+(\S+)$')
WRIT_RE = re.compile(r'^SolanaM\.require\s*\(\s*\(?←\s*AccountView\.isWritable\b.*\)\s+\S+$')
OPS = [('<=', '<'), ('>=', '>'), ('==', '!='), ('&&', '||'), ('!=', '==')]
PURE_FNS = ('lossSplitU', 'gainRemU', 'gainSplitU')


def split_code(line):
    m = re.match(r'^(\s*)(.*?)(\s+--.*)?$', line.rstrip('\n'))
    return m.group(1), m.group(2), m.group(3) or ''


def occurrences(cond, op):
    return [m.start() for m in re.finditer(re.escape(op), cond)
            if not (op in ('<', '>') and cond[m.start():m.start() + 2] in ('<=', '>=', '<-'))
            and not (op in ('<', '>') and cond[max(0, m.start() - 1):m.start()] in ('<', '>', '-'))]


def defs_index(lines):
    d = []
    for i, l in enumerate(lines):
        m = re.match(r'^(?:@\[[^\]]*\]\s*)?def (\w+)\b', l)
        if m:
            d.append((i, m.group(1)))
    return d


def enclosing(defs, i):
    r = None
    for a, n in defs:
        if a <= i:
            r = n
    return r


def gen(src):
    lines = src.split('\n')
    defs = defs_index(lines)
    s = next(i for i, l in enumerate(lines) if l.startswith('def requireNonDup'))
    e = next(i for i, l in enumerate(lines) if l.startswith('def dispatch'))
    pure = []
    for i, n in defs:
        if n in PURE_FNS:
            j = i + 1
            while j < len(lines) and lines[j].strip() and not lines[j].startswith(('def ', 'theorem ', '/--', '@[', '--')):
                j += 1
            pure.append((i, j))
    in_pure = lambda i: any(a <= i < b for a, b in pure)
    scope = list(range(s, e)) + [k for a, b in pure for k in range(a, b) if not (s <= k < e)]

    cands = []   # (cls, group_key, [(lineno0, part_index, newpart)])
    parts_of = {}
    for i in scope:
        raw = lines[i]
        ind, code, cm = split_code(raw)
        if not code or code.startswith(('--', '/-', '-/', '@[', 'def ', 'theorem ')):
            continue
        parts = [p.strip() for p in code.split(';')] if ';' in code and not code.startswith(('let', 'if')) else [code]
        parts_of[i] = (ind, parts, cm)
        for pi, part in enumerate(parts):
            if part.startswith(('let', 'return')) and not in_pure(i):
                pass
            if not in_pure(i):
                if CALL_RE.match(part) and not part.startswith(('let', 'return')):
                    if part.startswith('requireNonDup'):
                        cands.append(('GN', enclosing(defs, i), [(i, pi, 'pure ()')]))
                    elif WRIT_RE.match(part):
                        cands.append(('GW', enclosing(defs, i), [(i, pi, 'pure ()')]))
                    else:
                        cands.append(('G', None, [(i, pi, 'pure ()')]))
                if STORE_RE.match(part):
                    cands.append(('S', None, [(i, pi, 'pure ()')]))
                m = REQ_RE.match(part)
                if m:
                    cond, err = m.group(1), m.group(2)
                    for a, b in OPS + [('<', '<='), ('>', '>=')]:
                        for pos in occurrences(cond, a):
                            c2 = cond[:pos] + b + cond[pos + len(a):]
                            cands.append(('B', None, [(i, pi, f'SolanaM.require ({c2}) {err}')]))
                m = re.match(r'^((?:else )?if )(.+?)( then(?: do)?)$', part)
                if m:
                    cands.append(('I', None, [(i, pi, f'{m.group(1)}!({m.group(2)}){m.group(3)}')]))
            else:
                for a, b in (('<=', '<'), ('>=', '>'), ('<', '<='), ('>', '>=')):
                    for pos in occurrences(part, a):
                        cands.append(('A', None, [(i, pi, part[:pos] + b + part[pos + len(a):])]))
                for mm in re.finditer(r' ([+-]) ', part):
                    pos = mm.start()
                    cands.append(('A', None, [(i, pi, part[:pos] + (' - ' if mm.group(1) == '+' else ' + ') + part[pos + 3:])]))

    # merge the plumbing groups (one mutant per enclosing def)
    merged, groups = [], {}
    for cls, key, edits in cands:
        if cls in ('GN', 'GW'):
            groups.setdefault((cls, key), []).extend(edits)
        else:
            merged.append((cls, edits))
    for (cls, key), edits in groups.items():
        merged.append((cls, edits))

    def render(edits):
        """new text of every touched line: {lineno0: text}"""
        byline = {}
        for i, pi, newpart in edits:
            ind, parts, cm = parts_of[i]
            ps = byline.setdefault(i, list(parts))
            ps[pi] = newpart
        return {i: parts_of[i][0] + '; '.join(ps) + parts_of[i][2] for i, ps in byline.items()}

    merged.sort(key=lambda m: (min(x[0] for x in m[1]), m[0], str(m[1])))
    # GL (appended, so earlier ids stay stable): the same requireNonDup calls removed ONE LINE at a time. The per-handler group GN makes
    # Lean's elaborator time out on some handlers (heartbeats), and one line is a finer mutant anyway.
    byline = {}
    for cls, key, edits in cands:
        if cls == 'GN':
            byline.setdefault(edits[0][0], []).append(edits[0])
    for i in sorted(byline):
        merged.append(('GL', byline[i]))

    # ---- appended classes (Q, J, K, R): added after council round 1 of PR #29 showed lines without a row; earlier ids stay stable ----
    thm = set()      # lines of theorem / lemma / example bodies: proofs are not executable code, never mutated by the appended classes
    k = 0
    while k < len(lines):
        if re.match(r'^(?:@\[[^\]]*\]\s*)?(?:private )?(?:theorem|lemma|example)\b', lines[k]):
            j = k + 1
            while j < len(lines) and not re.match(r'^(?:@\[|def |theorem |lemma |/--|namespace |end |-- |#)', lines[j]):
                j += 1
            thm.update(range(k, j)); k = j
        else:
            k += 1
    extra = []
    QUAL_RE = re.compile(r'^[A-Z]\w*(?:\.\w+)+\.check\w*\s+.*$')
    for i in scope:
        if i not in parts_of or in_pure(i) or i in thm:
            continue
        ind, parts, cm = parts_of[i]
        for pi, part in enumerate(parts):
            if QUAL_RE.match(part) and not part.startswith(('let', 'return')):
                extra.append(('Q', [(i, pi, 'pure ()')]))
    # J: inline ifs and multi-line conditions
    for i in scope:
        if i not in parts_of or i in thm:
            continue
        ind, parts, cm = parts_of[i]
        if len(parts) != 1:
            continue
        part = parts[0]
        if re.match(r'^((?:else )?if )(.+?)( then(?: do)?)$', part) and not in_pure(i):
            continue                       # class I
        m = re.search(r'\bif (.+?) then\b', part)
        if m and not part.startswith('--'):
            cond = m.group(1)
            extra.append(('J', [(i, 0, part[:m.start(1)] + '!(' + cond + ')' + part[m.end(1):])]))
        elif re.match(r'^(?:else )?if\b', part) and ' then' not in part:
            # condition continues on the following lines up to the one that ends with `then`
            j = i + 1
            while j < len(lines) and j in parts_of and ' then' not in parts_of[j][1][0] and j - i < 6:
                j += 1
            if j < len(lines) and j in parts_of and re.search(r' then(?: do)?$', parts_of[j][1][0]):
                last = parts_of[j][1][0]
                mm = re.search(r'( then(?: do)?)$', last)
                first = re.match(r'^((?:else )?if )(.*)$', part)
                extra.append(('J', [(i, 0, first.group(1) + '!(' + first.group(2)), (j, 0, last[:mm.start()] + ')' + mm.group(1))]))
    # K: operator flips outside `SolanaM.require` lines
    KOPS = [('<=', '<'), ('>=', '>'), ('==', '!='), ('!=', '=='), ('&&', '||'), ('||', '&&'), ('<', '<='), ('>', '>=')]
    def kocc(part, op):
        out = []
        for m in re.finditer(re.escape(op), part):
            a, b = m.start(), m.end()
            pre, post = part[max(0, a - 1):a], part[b:b + 1]
            if op in ('<', '>'):
                if part[a:a + 2] in ('<=', '>=', '<-', '>>', '<<', '<|', '->', '=>') or pre in ('<', '>', '-', '=', '|'):
                    continue
                if post in ('=', '>', '<', '-', '|'):
                    continue
            if op in ('<=', '>=', '==') and pre in ('<', '>', '=', '!', ':'):
                continue
            if op == '!=' and pre == '!':
                continue
            if op == '==' and post == '=':
                continue
            out.append(a)
        return out
    for i in scope:
        if i not in parts_of or i in thm:
            continue
        ind, parts, cm = parts_of[i]
        for pi, part in enumerate(parts):
            if REQ_RE.match(part) or STORE_RE.match(part) or part.startswith(('storeU', 'require', 'check', 'pin ')):
                continue
            if part.startswith('let') and ':=' not in part and '←' not in part:
                continue
            ops = KOPS if not in_pure(i) else [o for o in KOPS if o[0] in ('==', '!=', '&&', '||')]
            for a, b in ops:
                for pos in kocc(part, a):
                    extra.append(('K', [(i, pi, part[:pos] + b + part[pos + len(a):])]))
    # R: arithmetic calls
    def args_of(part, start):
        """parse whitespace-separated args after position start up to an unmatched ')' or end of line: [(s, e)]"""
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
    for i in scope:
        if i not in parts_of or in_pure(i) or i in thm:
            continue
        ind, parts, cm = parts_of[i]
        for pi, part in enumerate(parts):
            if part.startswith(('let jdef', '--')):
                continue
            for m in re.finditer(r'\b(mulDiv64Ceil|mulDiv64|checkedAdd64|checkedSub64)\b', part):
                name = m.group(1)
                if name in ('mulDiv64', 'mulDiv64Ceil'):
                    other = 'mulDiv64Ceil' if name == 'mulDiv64' else 'mulDiv64'
                    extra.append(('R', [(i, pi, part[:m.start()] + other + part[m.end():])]))
                    continue
                av = args_of(part, m.end())
                want = 2 if name == 'checkedAdd64' else 3
                if len(av) < want:
                    continue
                av = av[:want]
                endc = av[-1][1]
                a0, a1 = part[av[0][0]:av[0][1]], part[av[1][0]:av[1][1]]
                reps = [f'pure {a0}', f'pure {a1}'] if name == 'checkedAdd64' else [f'pure {a0}', f'{name} {a1} {a0} {part[av[2][0]:av[2][1]]}']
                for r in reps:
                    extra.append(('R', [(i, pi, part[:m.start()] + r + part[endc:])]))
    # V (appended last, earlier ids stay stable): a `verifyPda3 ...` PDA check call (CALL_RE does not match it) becomes `pure ()`
    for i in scope:
        if i not in parts_of or in_pure(i) or i in thm:
            continue
        ind, parts, cm = parts_of[i]
        for pi, part in enumerate(parts):
            if part.startswith('verifyPda3 ') and not (i + 1 < len(lines) and len(lines[i + 1]) - len(lines[i + 1].lstrip()) > len(ind)):
                # single-line calls only: a call that continues on the next (more indented) line cannot be replaced by `pure ()` line by line
                extra.append(('V', [(i, pi, 'pure ()')]))
    for cls, edits in extra:
        merged.append((cls, edits))
    res, seen = [], set()
    for cls, edits in merged:
        new = render(edits)
        key = tuple(sorted(new.items()))
        if key in seen or all(lines[i] == t for i, t in new.items()):
            continue
        seen.add(key)
        h = hashlib.sha256(repr(key).encode()).hexdigest()[:6]
        ln = ','.join(str(i + 1) for i in sorted(new))
        res.append({'id': f'M{len(res) + 1:03d}{cls}{h}', 'cls': cls, 'lines': ln, 'new': new,
                    'orig': ' ⏎ '.join(lines[i].strip() for i in sorted(new))[:400],
                    'mut': ' ⏎ '.join(new[i].strip() for i in sorted(new))[:400], 'def': enclosing(defs, min(new))})
    return lines, res


def manifest_text(res):
    return ''.join(f"{m['id']}\t{m['cls']}\t{m['def']}\t{m['lines']}\t{m['orig']}\t{m['mut']}\n" for m in res)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['list', 'gen', 'check'])
    ap.add_argument('--src', default='Companions/BufferTranche.lean')
    ap.add_argument('--out', default='Companions/Variants')
    ap.add_argument('--manifest', default='ci/btranche-mutants.tsv')
    ap.add_argument('--only', default='')
    ap.add_argument('--write-manifest', action='store_true')
    a = ap.parse_args()
    lines, res = gen(open(a.src).read())
    text = manifest_text(res)
    if a.cmd == 'list':
        sys.stdout.write(text); return
    if a.cmd == 'check':
        want = open(a.manifest).read() if os.path.exists(a.manifest) else ''
        if want != text:
            print(f'FAIL: {a.manifest} differs from the generator output ({len(res)} mutants)'); sys.exit(1)
        print(f'OK: {len(res)} mutants, manifest identical'); return
    os.makedirs(a.out, exist_ok=True)
    only = set(filter(None, a.only.split(',')))
    for m in res:
        if only and m['id'] not in only:
            continue
        body = list(lines)
        for i, t in m['new'].items():
            body[i] = t
        s = '\n'.join(body)
        assert s.count('namespace Companions.BufferTranche') == 1 and s.count('end Companions.BufferTranche') == 1
        s = s.replace('namespace Companions.BufferTranche', f"namespace Companions.Variants.{m['id']}").replace('end Companions.BufferTranche', f"end Companions.Variants.{m['id']}")
        open(os.path.join(a.out, f"{m['id']}.lean"), 'w').write(s)
    if a.write_manifest:
        open(a.manifest, 'w').write(text)
    print(f'{len(res)} mutants' + (f', wrote {len([m for m in res if not only or m["id"] in only])} modules' if True else ''))


if __name__ == '__main__':
    main()
