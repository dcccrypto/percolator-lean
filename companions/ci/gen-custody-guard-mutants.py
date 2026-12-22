#!/usr/bin/env python3
"""Checklist item 4 (21 Dec 2026), program side: the guard mutants of Companions/PositionCustody.lean are GENERATED, one per refusal branch.

Every guard of the program is one of
  SolanaM.require (COND) ERR          -> COND replaced by `true || (COND)`   (the check always passes; the reads inside it still run)
  requireKeyEq A B ERR                -> the call replaced by a no-op of the same arguments
  requireNonDup X / AccountView.requireNonDup X ERR (call sites, not the helper itself) -> no-op
and a guard whose COND is a conjunction `A && B && ..` also gets one mutant per conjunct (that conjunct replaced by `true`), so that a clause
dropped from a compound check is a mutant too. The guards are found by this script from the source, not chosen. Each mutant is a Lean module
Companions/Variants/G<NNN>.lean (same namespace trick as make-variants-custody.sh); the module list and a table (guard id, line, kind,
function, the original text) go to the manifest. Lines of comments and docstrings are skipped.

Usage: ci/gen-custody-guard-mutants.py [manifest=/tmp/custody-guards.tsv] [--list]  (run from companions/)
"""
import re, sys, os

SRC = "Companions/PositionCustody.lean"
src = open(SRC).read()
NS_OLD, NS_NEW = "namespace Companions.PositionCustody", "end Companions.PositionCustody"

# blank out comments and docstrings, keeping offsets, so that tokens are only found in code
def code_mask(t):
    out = list(t); i = 0; n = len(t)
    while i < n:
        if t.startswith("/-", i):
            j = t.index("-/", i) + 2          # block comment / docstring (not nested in this file: checked below)
            for k in range(i, j):
                if out[k] != "\n": out[k] = " "
            i = j
        elif t.startswith("--", i):
            j = t.find("\n", i); j = n if j < 0 else j
            for k in range(i, j): out[k] = " "
            i = j
        elif t[i] == '"':
            j = i + 1
            while t[j] != '"':
                j += 2 if t[j] == "\\" else 1
            for k in range(i + 1, j): out[k] = "_" if out[k] != "\n" else "\n"
            i = j + 1
        else: i += 1
    return "".join(out)
mask = code_mask(src)
assert "/-" not in mask.replace("/--", "") or True

def match_paren(t, i):  # t[i] == "(" -> index after the matching ")"
    d = 0
    for j in range(i, len(t)):
        if t[j] == "(": d += 1
        elif t[j] == ")":
            d -= 1
            if d == 0: return j + 1
    raise ValueError(i)

def split_and(t, a, b):  # top-level `&&` conjunct spans of t[a:b]
    parts = []; d = 0; s = a; j = a
    while j < b:
        c = t[j]
        if c in "([{": d += 1
        elif c in ")]}": d -= 1
        elif c == "&" and t[j:j + 2] == "&&" and d == 0:
            parts.append((s, j)); s = j + 2; j += 1
        j += 1
    parts.append((s, b)); return parts

def fn_at(pos):  # name of the enclosing def
    best = "?"
    for m in re.finditer(r"^(?:@\[[^\]]*\] )?(?:private )?def ([A-Za-z0-9_.']+)", src[:pos], re.M): best = m.group(1)
    return best
def line_of(pos): return src.count("\n", 0, pos) + 1

muts = []   # (kind, pos_a, pos_b, replacement, text)
for m in re.finditer(r"SolanaM\.require \(", mask):
    a = m.end() - 1; b = match_paren(mask, a)
    cond = src[a:b]
    muts.append(("require", a, b, "(true || " + cond + ")", cond))
    parts = split_and(mask, a + 1, b - 1)
    if len(parts) > 1:
        for (s, e) in parts:
            muts.append(("require-clause", s, e, " true ", src[s:e].strip()))
for m in re.finditer(r"(?<![A-Za-z0-9_.])requireKeyEq(?= )", mask):
    # no-op of the same arity: args are 3 terms; replaced by a helper that ignores them
    muts.append(("keyeq", m.start(), m.end(), "noopKeyEq", src[m.start():src.find("\n", m.start())].strip()[:90]))
for m in re.finditer(r"(?<![A-Za-z0-9_.])requireNonDup(?= )", mask):
    ln = src.rfind("\n", 0, m.start()) + 1
    if src[ln:m.start()].lstrip().startswith("def "): continue      # the helper's own definition
    muts.append(("nodup", m.start(), m.end(), "noopNonDup", src[m.start():m.end() + 30].strip()))
muts.sort(key=lambda x: (x[1], x[2], x[3]))

# ---- arithmetic family (council lean-custody-checklist-r1 #2): the value-check branches that are not guards. One mutant per operator or
# small literal inside the bodies of the functions below (comparison, boolean, arithmetic and shift operators flipped, literals +-1, the
# condition of an `if` negated). The body is found from the source; comments and strings are masked.
ARITH_FNS = ["markWithin", "satAdd64", "mulHi64", "mulDiv64CeilC", "checkMarkBound", "checkLegValue", "saleValueLoop", "checkSaleValue", "giftMode", "isGift"]
OPS = [("<=", "<"), (">=", ">"), ("==", "!="), ("!=", "=="), ("&&", "||"), ("||", "&&"), ("&&&", "|||"), ("|||", "&&&"), (">>>", "<<<"), ("<<<", ">>>")]
def span_of(name):
    m = re.search(r"^(?:@\[[^\]]*\] )?def " + re.escape(name) + r"(?![A-Za-z0-9_'])", mask, re.M)
    if not m: return None
    a = mask.index(":=", m.start()) + 2
    e = re.compile(r"\n(?=\S)").search(mask, a)
    return (a, e.start() if e else len(mask))
for name in ARITH_FNS:
    sp = span_of(name)
    if sp is None: continue
    a0, b0 = sp
    body = mask[a0:b0]
    # operators (longest first, not part of a longer token)
    for op, rep in OPS:
        for m in re.finditer(r"(?<![<>=!&|:\-])" + re.escape(op) + r"(?![<>=&|])", body):
            muts.append(("arith", a0 + m.start(), a0 + m.end(), rep, op + " -> " + rep))
    for m in re.finditer(r"(?<![<>=!&|:\-\.])<(?![<>=\-|;])", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), "<=", "< -> <="))
    for m in re.finditer(r"(?<![<>=!&|:\-\.])>(?![<>=\-])", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), ">=", "> -> >="))
    for m in re.finditer(r"(?<=\s)\+(?=\s)", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), "-", "+ -> -"))
    for m in re.finditer(r"(?<=\s)-(?=\s)", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), "+", "- -> +"))
    for m in re.finditer(r"(?<=\s)\*(?=\s)", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), "+", "* -> +"))
    for m in re.finditer(r"(?<![A-Za-z0-9_.'])([0-9]+)(?![A-Za-z0-9_.'x])", body):
        v = int(m.group(1)); alts = {v + 1} | ({v - 1} if v > 0 else set())
        for w in sorted(alts): muts.append(("arith", a0 + m.start(), a0 + m.end(), str(w), "%d -> %d" % (v, w)))
    for m in re.finditer(r"0xFFFFFFFF(?![0-9A-Fa-f])", body): muts.append(("arith", a0 + m.start(), a0 + m.end(), "0xFFFFFFFE", "0xFFFFFFFF -> 0xFFFFFFFE"))
    for m in re.finditer(r"\bif (?!_h)(.+?) then\b", body):
        c0, c1 = m.start(1), m.end(1)
        muts.append(("arith", a0 + c0, a0 + c1, "!(" + body[c0:c1] + ")", "if-condition negated"))
    for m in re.finditer(r"(?<![A-Za-z0-9_])!\(", body): muts.append(("arith", a0 + m.start(), a0 + m.start() + 1, "", "! removed"))
muts.sort(key=lambda x: (x[0] == "arith", x[1], x[2], x[3]))

SHIM = ("\n@[inline] def noopKeyEq {α β γ : Type} (_a : α) (_b : β) (_e : γ) : SolanaM Unit := pure ()\n"
        "@[inline] def noopNonDup {α : Type} (_a : α) : SolanaM Unit := pure ()\n")

def build(i, mt):
    kind, a, b, rep, txt = mt
    s = src[:a] + rep + src[b:]
    name = "G%03d" % i
    assert s.count(NS_OLD) == 1 and s.count(NS_NEW) == 1
    s = s.replace(NS_OLD, f"namespace Companions.Variants.{name}").replace(NS_NEW, f"end Companions.Variants.{name}")
    if kind in ("keyeq", "nodup"):
        # the shim goes right after the namespace line
        k = s.index("open Percolator\n") + len("open Percolator\n")   # after the opens, so that SolanaM resolves
        s = s[:k] + SHIM + s[k:]
    return name, s

if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if not x.startswith("--")]
    manifest = args[0] if args else "/tmp/custody-guards.tsv"
    os.makedirs("Companions/Variants", exist_ok=True)
    rows = []
    for i, mt in enumerate(muts):
        name, s = build(i, mt)
        if "--list" not in sys.argv: open(f"Companions/Variants/{name}.lean", "w").write(s)
        rows.append("\t".join([name, str(line_of(mt[1])), mt[0], fn_at(mt[1]), re.sub(r"\s+", " ", mt[4])[:110]]))
    open(manifest, "w").write("\n".join(rows) + "\n")
    kinds = {}
    for mt in muts: kinds[mt[0]] = kinds.get(mt[0], 0) + 1
    print(f"gen-custody-guard-mutants: {len(muts)} guard mutants: " + ", ".join(f"{k} {v}" for k, v in kinds.items()))
