#!/usr/bin/env python3
"""gen_launcher_mutants.py: the automatic mutant set for Companions/Launcher.lean (checklist item 4, PROD-052).

Every mutation site is found by the rules below, with no hand-picked list. One mutant per site and operator:
  GD  guard deleted: a statement `SolanaM.require ...`, `requireKeyEq ...`, `requireNonDup ...`, `requireUpgradeAuthority ...`,
      `verifyPda3 / verifyCanonicalPda2 / verifySplitPda / verifyBufPoolPda / verifyPushPda ...`, `requireEwmaTerms ...`,
      `requireAllowedOwner ...`, a call statement of any guard helper of this file (a def returning `SolanaM Unit` named check* /
      verify* / require*, or `regDupLoop`: council lean-checklist-launcher-r1 finding 3, so every call site has its own row), a library
      guard called by its qualified name (`LeanSVM.Token2022.checkTokenOr2022ProgWithErr`, `AccountView.requireNonDup`: r2 finding E), also
      when the call stands on the line of its branch (`if COND then do g1; g2`), or an early exit `if COND then return V` inside a def, becomes `pure ()` (the guard no longer rejects).
  IT  branch forced taken: the condition of any other `if COND then` / `else if COND then` inside a def becomes `true`.
  IF  branch forced not taken: same condition becomes `false`. An `if` inside the arguments of a guard call counts too (r2 finding D).
Sites inside theorems, comments and docstrings are not mutated. Dependent ifs `if h : COND then` are mutated like the others (r1
finding 5); a variant whose proof needs `h` is refused by Lean and classed by the build.
Usage: gen_launcher_mutants.py SRC.lean OUTDIR [--list]   writes OUTDIR/Gm<id>.lean (namespace Companions.Variants.Gm<id>) and prints
the TSV  id  op  fn  line  text  (text = original code of the site, one line).
"""
import re, sys, os, hashlib
GUARDS = ('SolanaM.require','requireKeyEq','requireNonDup','requireUpgradeAuthority','verifyPda3','verifySplitPda','verifyBufPoolPda',
          'verifyPushPda','requireEwmaTerms','requireAllowedOwner','verifyCanonicalPda2')
LIB_GUARD = re.compile(r'(?:[A-Z]\w*\.)+(?:check|verify|require)\w*(?=\s)')  # a library guard called by its qualified name (council r2 finding E)
HELPER_DEF = re.compile(r'^(?:@\[[^\]]*\]\s*)?def (\w+)(?:[^:=]|:(?!=))*?:\s*SolanaM Unit\s*:=', re.M | re.S)
def guard_helpers(src):
    """guard helpers of this file: defs returning `SolanaM Unit` named check* / verify* / require*, and `regDupLoop`"""
    return tuple(sorted(n for n in (m.group(1) for m in HELPER_DEF.finditer(src))
                        if n.startswith(('check', 'verify', 'require')) or n == 'regDupLoop'))
DEF = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?def (\w+)')
RESET = re.compile(r'^(theorem|lemma|example|instance|structure|inductive|namespace|end |/-|open |import )')

def depth_scan(s, start=0):
    """yield (index, char, depth) skipping string/char literals"""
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

TOP = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(def|theorem|lemma|example|instance|structure|inductive|abbrev|namespace|end|section|open|/-|/--)\b')
def reachable(src):
    """names of defs reachable from `entrypoint` by textual reference (an over-approximation of the program's call graph)"""
    lines = src.split('\n'); body = {}; cur = None
    for l in lines:
        m = DEF.match(l)
        if m: cur = m.group(1); body.setdefault(cur, []); 
        elif re.match(r'^(theorem|lemma|example|instance|structure|inductive|namespace|end |/-)', l): cur = None
        if cur: body[cur].append(l)
    toks = {k: set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", '\n'.join(v))) for k, v in body.items()}
    seen = {'entrypoint'}; todo = ['entrypoint']
    while todo:
        n = todo.pop()
        for t in toks.get(n, ()):
            if t in toks and t not in seen: seen.add(t); todo.append(t)
    return seen

def sites(src):
    live = reachable(src)
    guards = tuple(dict.fromkeys(GUARDS + guard_helpers(src)))
    lines = src.split('\n'); out = []; fn = None; i = 0; in_doc = False
    def scan_ifs(k):
        # other ifs: condition replaced (also inside the arguments of a guard call: council r2 finding D)
        l = lines[k]
        for mi in re.finditer(r'\bif (?:h : )?', l):
            s0 = mi.end()
            # find ' then' at depth 0
            e = None
            for idx, c, dd in depth_scan(l, s0):
                if dd == 0 and l.startswith(' then', idx) and c == ' ': e = idx; break
            if e is None: continue
            cond = l[s0:e]
            if re.search(r'\bthen\b', cond): continue
            # `return` ifs are guards (handled above); skip trailing `then return`
            if re.match(r'\s*then\s+return\b', l[e:]) : continue
            for op, rep in (('IT', 'true'), ('IF', 'false')):
                out.append(dict(op=op, fn=fn, line=k+1, endline=k+1, a=s0, b=e, text=l.strip(), cond=cond))
    while i < len(lines):
        l = lines[i]
        st = l.strip()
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
        # statement-level guards (several per line separated by top-level ';')
        ind = len(l) - len(l.lstrip())
        # join continuation lines: following lines indented deeper than this line and not starting a new statement
        j = i; text = l
        while j + 1 < len(lines) and lines[j+1].strip() and not lines[j+1].lstrip().startswith('--') and (len(lines[j+1]) - len(lines[j+1].lstrip())) > ind:
            j += 1; text += '\n' + lines[j]
        g = next((x for x in guards if st.startswith(x + ' ') or st.startswith(x + '\t')), None) or LIB_GUARD.match(st)
        if g:
            # split a one-line `a; b; c` sequence
            if j == i and ';' in l:
                parts = []; cur = 0
                for idx, c, dd in depth_scan(l):
                    if c == ';' and dd == 0: parts.append((cur, idx)); cur = idx + 1
                parts.append((cur, len(l)))
                for a, b in parts:
                    seg = l[a:b]
                    if seg.strip().split(' ')[0] in guards:
                        lead = len(seg) - len(seg.lstrip()); trail = len(seg.rstrip())
                        out.append(dict(op='GD', fn=fn, line=i+1, endline=i+1, a=a + lead, b=a + trail, text=seg.strip()))
            else:
                out.append(dict(op='GD', fn=fn, line=i+1, endline=j+1, a=ind, b=None, text=' '.join(x.strip() for x in text.split('\n'))))
            for k in range(i, j + 1): scan_ifs(k)
            i = j + 1; continue
        # early-exit guard `if COND then return V` (single line, statement level)
        mm = re.match(r'^(\s*)if (.+?) then return\b.*$', l)
        if mm and not re.match(r'^\s*(let|return)\b', l):
            out.append(dict(op='GD', fn=fn, line=i+1, endline=i+1, a=len(mm.group(1)), b=None, text=st)); i += 1; continue
        scan_ifs(i)
        # guard calls on the line of their branch: `if COND then do g1; g2` (round 3)
        md = re.search(r'\b(?:then|else) do (?=\S)', l)
        if md:
            cur = md.end(); parts = []
            for idx, c, dd in depth_scan(l, cur):
                if c == ';' and dd == 0: parts.append((cur, idx)); cur = idx + 1
            for a, b in parts + [(cur, len(l))]:
                seg = l[a:b]
                if seg.strip().split(' ')[0] in guards:
                    out.append(dict(op='GD', fn=fn, line=i+1, endline=i+1, a=a + len(seg) - len(seg.lstrip()), b=a + len(seg.rstrip()), text=seg.strip()))
        i += 1
    return out

def apply(src, s):
    lines = src.split('\n')
    if s['op'] == 'GD':
        if s['b'] is None:   # whole statement over lines line..endline
            ind = lines[s['line']-1][:s['a']]
            lines[s['line']-1:s['endline']] = [ind + 'pure () -- (mutant: guard deleted)']
        else:
            l = lines[s['line']-1]; lines[s['line']-1] = l[:s['a']] + 'pure ()' + l[s['b']:] + ' -- (mutant: guard deleted)'
    else:
        l = lines[s['line']-1]; rep = 'true' if s['op'] == 'IT' else 'false'
        lines[s['line']-1] = l[:s['a']] + rep + l[s['b']:] + f' -- (mutant: branch forced {"taken" if s["op"]=="IT" else "not taken"})'
    return '\n'.join(lines)

def main():
    srcp, outd = sys.argv[1], sys.argv[2]; lst = '--list' in sys.argv
    src = open(srcp).read(); ss = sites(src)
    if not lst: os.makedirs(outd, exist_ok=True)
    for n, s in enumerate(ss):
        s['id'] = f"{n:03d}{s['op']}"
        if lst: print('\t'.join([s['id'], s['op'], s['fn'], str(s['line']), s['text'][:160]])); continue
        name = 'Gm' + s['id']
        m = apply(src, s)
        m = m.replace('namespace Companions.Launcher', f'namespace Companions.Variants.{name}').replace('end Companions.Launcher', f'end Companions.Variants.{name}')
        open(os.path.join(outd, name + '.lean'), 'w').write(m)
        print('\t'.join([s['id'], s['op'], s['fn'], str(s['line']), s['text'][:160]]))
main()
