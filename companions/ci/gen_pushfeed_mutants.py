#!/usr/bin/env python3
"""gen_pushfeed_mutants.py: the automatic mutant set for Companions/PushFeed.lean (add-on checklist item 4).

Adapted from gen_launcher_mutants.py. Every mutation site is found by the rules below, with no hand-picked list.
One mutant per site and operator:
  GD   guard deleted: a statement `SolanaM.require ...`, `requireKeyEq ...`, `requireNonDup ...`, `requireUpgradeAuthority ...`,
       a call of a guard helper of this file (every def returning `SolanaM Unit` whose name starts with check*/require*, found
       from the source), `liveKeyDupLoop ...`, `requireCanon ...`, `requireApplicable ...`, or an early exit
       `if COND then return V`, becomes `pure ()` (the guard no longer rejects).
  IT   branch forced taken: the condition of any other `if COND then` / `else if COND then` inside a def becomes `true`.
  IF   branch forced not taken: same condition becomes `false`.
  CMP  boundary swap: inside the pure defs countsU, withinU, skipCode, paramsCanon, keysOk and the loops medLoop, cntLeLoop,
       bandLoop, minLoop, aggregateFeed, collectLoop, each relational operator occurrence is replaced by its boundary twin
       (<= <-> <, >= <-> >). One mutant per occurrence.
Not mutated: theorems, comments, docstrings, `if h : ...` (dependent ifs: the termination proof needs the exact test, so a
swapped test is not a program change but a Lean error), defs not reachable from `entrypoint`.
Usage: gen_pushfeed_mutants.py SRC.lean OUTDIR [--list]   writes OUTDIR/Gm<id>.lean (namespace Companions.Variants.Pf<id>) and
prints the TSV  id  op  fn  line  text  (text = original code of the site, one line).
"""
import re, sys, os
BASE_GUARDS = ('SolanaM.require', 'requireKeyEq', 'requireNonDup', 'requireUpgradeAuthority',
               'liveKeyDupLoop', 'requireCanon', 'requireApplicable')
CMP_FNS = ('countsU', 'withinU', 'skipCode', 'paramsCanon', 'keysOk', 'medLoop', 'cntLeLoop', 'bandLoop', 'minLoop',
           'aggregateFeed', 'collectLoop')
DEF = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?def (\w+)')
RESET = re.compile(r'^(theorem|lemma|example|instance|structure|inductive|namespace|end |/-|open |import )')
# a relational operator that is not part of a longer token (`->`, `=>`, `>>=`, `<|`, `|>`, `<$>`, `<-` ...)
CMPRE = re.compile(r'(?<![<>=\-|&!:$*+/^%.~])(<=|>=|<|>)(?![<>=\-|&$*+/^%.~])')
TWIN = {'<=': '<', '<': '<=', '>=': '>', '>': '>='}

def depth_scan(s, start=0):
    d = 0; i = start; n = len(s)
    while i < n:
        c = s[i]
        if c == '"':
            i += 1
            while i < n and s[i] != '"':
                i += 2 if s[i] == '\\' else 1
        elif c in '([{⟨': d += 1; yield i, c, d - 1
        elif c in ')]}⟩': d -= 1; yield i, c, d
        else: yield i, c, d
        i += 1

def guard_helpers(src):
    """defs named check*/require* whose result type is `SolanaM Unit` (signature may span lines up to `:=`)"""
    out = []; lines = src.split('\n')
    for i, l in enumerate(lines):
        m = DEF.match(l)
        if not m or not re.match(r'(check|require)', m.group(1)): continue
        sig = l; j = i
        while ':=' not in sig and j + 1 < len(lines): j += 1; sig += ' ' + lines[j]
        head = sig.split(':=')[0]
        if re.search(r':\s*SolanaM Unit\s*$', head.strip()): out.append(m.group(1))
    return tuple(sorted(set(out)))

def reachable(src):
    lines = src.split('\n'); body = {}; cur = None
    for l in lines:
        m = DEF.match(l)
        if m: cur = m.group(1); body.setdefault(cur, [])
        elif re.match(r'^(theorem|lemma|example|instance|structure|inductive|namespace|end |/-)', l): cur = None
        if cur: body[cur].append(l)
    toks = {k: set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", '\n'.join(v))) for k, v in body.items()}
    seen = {'entrypoint'}; todo = ['entrypoint']
    while todo:
        n = todo.pop()
        for t in toks.get(n, ()):
            if t in toks and t not in seen: seen.add(t); todo.append(t)
    return seen

def code_part(l):
    """the line without a trailing `-- comment` (string literals respected)"""
    in_s = False; i = 0
    while i < len(l):
        c = l[i]
        if in_s:
            if c == '\\': i += 1
            elif c == '"': in_s = False
        elif c == '"': in_s = True
        elif l.startswith('--', i): return l[:i]
        i += 1
    return l

def sites(src):
    live = reachable(src); GUARDS = tuple(sorted(set(BASE_GUARDS) | set(guard_helpers(src))))
    lines = src.split('\n'); out = []; fn = None; i = 0; in_doc = False
    while i < len(lines):
        l = lines[i]; st = l.strip()
        if in_doc:
            if '-/' in l: in_doc = False
            i += 1; continue
        if st.startswith('/-') and '-/' not in st: in_doc = True; i += 1; continue
        if RESET.match(l): fn = None
        m = DEF.match(l)
        if m: fn = m.group(1)
        if fn and fn not in live: i += 1; continue
        if not fn or st.startswith('--') or m and ':=' in l and not re.search(r'\bdo\b|\bif\b', l):
            i += 1; continue
        ind = len(l) - len(l.lstrip())
        j = i; text = l
        while j + 1 < len(lines) and lines[j+1].strip() and not lines[j+1].lstrip().startswith('--') and (len(lines[j+1]) - len(lines[j+1].lstrip())) > ind:
            j += 1; text += '\n' + lines[j]
        g = next((x for x in GUARDS if st.startswith(x + ' ') or st.startswith(x + '\t')), None)
        if g:
            if j == i and ';' in l:
                parts = []; cur = 0
                for idx, c, dd in depth_scan(l):
                    if c == ';' and dd == 0: parts.append((cur, idx)); cur = idx + 1
                parts.append((cur, len(l)))
                for a, b in parts:
                    seg = l[a:b]
                    if seg.strip().startswith(GUARDS):
                        lead = len(seg) - len(seg.lstrip()); trail = len(seg.rstrip())
                        out.append(dict(op='GD', fn=fn, line=i+1, endline=i+1, a=a + lead, b=a + trail, text=seg.strip()))
            else:
                out.append(dict(op='GD', fn=fn, line=i+1, endline=j+1, a=ind, b=None, text=' '.join(x.strip() for x in text.split('\n'))))
            i = j + 1; continue
        mm = re.match(r'^(\s*)if (.+?) then return\b.*$', l)
        if mm and not re.match(r'^\s*(let|return)\b', l) and not re.match(r'^\s*if h :', l):
            out.append(dict(op='GD', fn=fn, line=i+1, endline=i+1, a=len(mm.group(1)), b=None, text=st)); i += 1; continue
        for mi in re.finditer(r'\bif (?!h :)', l):
            s0 = mi.end(); e = None
            for idx, c, dd in depth_scan(l, s0):
                if dd == 0 and l.startswith(' then', idx) and c == ' ': e = idx; break
            if e is None: continue
            cond = l[s0:e]
            if re.search(r'\bthen\b', cond): continue
            if re.match(r'\s*then\s+return\b', l[e:]): continue
            for op in ('IT', 'IF'):
                out.append(dict(op=op, fn=fn, line=i+1, endline=i+1, a=s0, b=e, text=st, cond=cond))
        i += 1
    return out + cmp_sites(src, live)

def cmp_sites(src, live):
    lines = src.split('\n'); out = []; fn = None; in_doc = False; body = False
    for i, l in enumerate(lines):
        st = l.strip()
        if in_doc:
            if '-/' in l: in_doc = False
            continue
        if st.startswith('/-') and '-/' not in st: in_doc = True; continue
        if RESET.match(l): fn = None
        m = DEF.match(l)
        if m: fn = m.group(1); body = False
        if fn not in CMP_FNS or fn not in live or st.startswith('--'): continue
        if st.startswith(('termination_by', 'decreasing_by')): continue
        code = code_part(l); start = 0
        if not body:
            k = code.find(':=')
            if k < 0: continue
            body = True; start = k + 2
        spans = []   # `if h : COND then` conditions are dependent ifs: not mutated
        for mi in re.finditer(r'\bif h :', code):
            e = code.find(' then', mi.end()); spans.append((mi.end(), e if e >= 0 else len(code)))
        for mo in CMPRE.finditer(code, start):
            if any(a <= mo.start() < b for a, b in spans): continue
            out.append(dict(op='CMP', fn=fn, line=i+1, endline=i+1, a=mo.start(), b=mo.end(), text=st, rep=TWIN[mo.group(1)]))
    return out

def apply(src, s):
    lines = src.split('\n'); i = s['line'] - 1
    if s['op'] == 'GD':
        if s['b'] is None:
            ind = lines[i][:s['a']]
            lines[i:s['endline']] = [ind + 'pure () -- (mutant: guard deleted)']
        else:
            l = lines[i]; lines[i] = l[:s['a']] + 'pure ()' + l[s['b']:] + ' -- (mutant: guard deleted)'
    elif s['op'] == 'CMP':
        l = lines[i]; lines[i] = l[:s['a']] + s['rep'] + l[s['b']:] + f' -- (mutant: {l[s["a"]:s["b"]]} -> {s["rep"]})'
    else:
        l = lines[i]; rep = 'true' if s['op'] == 'IT' else 'false'
        lines[i] = l[:s['a']] + rep + l[s['b']:] + f' -- (mutant: branch forced {"taken" if s["op"]=="IT" else "not taken"})'
    return '\n'.join(lines)

def main():
    srcp, outd = sys.argv[1], sys.argv[2]; lst = '--list' in sys.argv
    src = open(srcp).read()
    ss = sorted(sites(src), key=lambda s: (s['line'], s['a']))
    if not lst: os.makedirs(outd, exist_ok=True)
    for n, s in enumerate(ss):
        s['id'] = f"{n:03d}{s['op']}"
        row = '\t'.join([s['id'], s['op'], s['fn'], str(s['line']), s['text'][:160]])
        if lst: print(row); continue
        ns = 'Pf' + s['id']
        m = apply(src, s)
        m = m.replace('namespace Companions.PushFeed', f'namespace Companions.Variants.{ns}').replace('end Companions.PushFeed', f'end Companions.Variants.{ns}')
        open(os.path.join(outd, 'Gm' + s['id'] + '.lean'), 'w').write(m)
        print(row)
main()
