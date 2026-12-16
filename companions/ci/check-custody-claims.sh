#!/bin/bash
# CI (lane lean-custody-fix8, council lean-custody-r8): the custody claim rule. Every line of the custody claim surfaces (Lean source,
# Verify, client, spec copy) that uses an absolute word (always / never / only / every / cannot / exactly / bounded / guarantee /
# nobody / loses nothing ...) must be registered in ci/custody-claims.tsv at its file:line with its exact text, a status and
# evidence; and every cited evidence id must resolve:
#   suite:ID.slug         ONE row (full name) that is "ok" exactly once, never FAIL, in EACH listed GREEN run of that suite
#   suite:ID / suite:A-B  the row GROUP with that id (some suites, e.g. main X0, use one id for several rows): every row of the
#                         group is ok and none FAILs, in each run (ci/custody-evidence.txt; suites main find find2..find8, and
#                         unit5 unit6 from e2e/out/custody-v7-unit-<label>). Ids repeat ACROSS suites, so the suite is required.
#   thm:Name              a `theorem Name` in Companions/PositionCustody*.lean (CI's axioms step checks it is kernel-checked)
#   log:path              a committed log that reports 0 disagreements;  sim:path  a committed sim run by check-custody-elf.sh
#   code-read             allowed only when the claim's sentence says "code read" (no row exists; stated as such)
#   def                   a format / definition sentence (what a field or op IS), not a behaviour claim
#   disclosure            a sentence that states an absence (NOT bounded / not guaranteed / not ruled out / has no ...)
# Rows with status "deleted" record removed claims (file@base) and are not checked against the source.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I - <<'PYEOF'
import re, os, sys, glob
WORDS = re.compile(r"\b(always|never|only|cannot|can't|every|loses? nothing|nothing is lost|bounded|guarantee[ds]?|impossible|unblockable|any time|exactly|no one|nobody)\b", re.I)
SURF = ["Companions/PositionCustody.lean", "Companions/PositionCustodyVerify.lean", "client/custody.ts", "docs/nft-custody-spec.md"]
def scrub(t):  # code, not prose: Lean tactics and the JS Array.every method
    t = re.sub(r"\bsimp only\b", "", t); return t.replace(".every(", ".x(")
errs = []
# ---- GREEN runs per suite
runs = {}
labels = set()
for d in open("ci/custody-evidence.txt").read().split():
    b = os.path.basename(d); m = re.match(r"custody-v7-(?:(find\d?)-)?(g\d+)$", b)
    if not m: errs.append(f"evidence dir name not understood: {d}"); continue
    runs.setdefault(m.group(1) or "main", []).append(glob.glob(os.path.join(d, "03-*.txt"))[0]); labels.add(m.group(2))
for l in sorted(labels):
    for u in ("unit5", "unit6"): runs.setdefault(u, []).append(f"e2e/out/custody-v7-unit-{l}/{u}.txt")
rows = {}   # suite -> run -> {id: (ok, fail)}
for s, fs in runs.items():
    for f in fs:
        c = {}
        for line in open(f, errors="replace"):
            m = re.match(r"^(ok|FAIL) +([A-Za-z][A-Za-z0-9-]*?)(\.[^: ]*)?[: ]", line)
            if m:
                for key in (m.group(2), m.group(2) + (m.group(3) or "")):   # group id and full row name
                    ok, fl, n = c.get(key, (0, 0, 0)); c[key] = (ok + (m.group(1) == "ok"), fl + (m.group(1) == "FAIL"), n + 1)
                    if not m.group(3): break
        rows.setdefault(s, {})[f] = c
def idkey(i):
    m = re.match(r"^([A-Za-z]+)(\d+)([a-z]?)$", i); return (m.group(1), int(m.group(2)), m.group(3)) if m else None
def resolve(tok):
    m = re.match(r"^(main|find\d?|unit[56]):([A-Za-z0-9-]+(?:\.[A-Za-z0-9.+-]+)?)$", tok)
    if not m: return f"bad evidence token {tok}"
    s, ids = m.group(1), m.group(2)
    if s not in rows: return f"{tok}: no GREEN runs of suite {s}"
    want = [ids]
    if re.match(r"^[A-Za-z]+\d+[a-z]?-[A-Za-z]+\d+[a-z]?$", ids):
        a, b = ids.split("-"); ka, kb = idkey(a), idkey(b)
        if not ka or not kb or ka[0] != kb[0]: return f"{tok}: bad range"
        allids = {i for c in rows[s].values() for i in c if "." not in i}
        want = sorted([i for i in allids if idkey(i) and idkey(i)[0] == ka[0] and ka[1:] <= idkey(i)[1:] <= kb[1:]])
        if a not in want or b not in want: return f"{tok}: range end missing"
    for f, c in rows[s].items():
        for i in want:
            ok, fl, n = c.get(i, (0, 0, 0))
            if "." in i and (ok != 1 or fl): return f"{tok}: row {i} is ok {ok}x / FAIL {fl}x in {f} (want exactly one ok)"
            if ok < 1 or fl or ok != n: return f"{tok}: group {i} is ok {ok} of {n} rows / FAIL {fl}x in {f}"
    return None
thms = set()
for f in SURF[:2]: thms |= set(re.findall(r"^theorem ([A-Za-z0-9_]+)", open(f).read(), re.M))
# ---- the registry
reg = {}; n = {"kept": 0, "weakened": 0, "deleted": 0}
for k, line in enumerate(open("ci/custody-claims.tsv"), 1):
    if k == 1 or not line.strip(): continue
    p = line.rstrip("\n").split("\t")
    if len(p) != 5: errs.append(f"custody-claims.tsv:{k}: want 5 columns"); continue
    f, ln, st, ev, txt = p
    if st not in n: errs.append(f"custody-claims.tsv:{k}: bad status {st}"); continue
    n[st] += 1
    if st == "deleted": continue
    reg[(f, int(ln))] = (txt, ev.split(), k)
src = {f: open(f).read().split("\n") for f in SURF}
for f in SURF:
    for i, t in enumerate(src[f], 1):
        if not WORDS.search(scrub(t)): continue
        r = reg.get((f, i))
        if not r: errs.append(f"{f}:{i}: absolute claim not in ci/custody-claims.tsv: {t.strip()[:120]}"); continue
        if r[0] != t.strip(): errs.append(f"{f}:{i}: text differs from custody-claims.tsv:{r[2]}")
for (f, i), (txt, ev, k) in reg.items():
    if f not in src or i > len(src[f]) or src[f][i - 1].strip() != txt: errs.append(f"custody-claims.tsv:{k}: {f}:{i} not found as registered"); continue
    if not ev or ev == ["-"]: errs.append(f"custody-claims.tsv:{k}: kept/weakened claim without evidence"); continue
    ctx = " ".join(src[f][max(0, i - 3): i + 3])
    for tok in ev:
        tok = tok.rstrip(",")
        if tok.startswith("thm:"):
            if tok[4:] not in thms: errs.append(f"custody-claims.tsv:{k}: no theorem {tok[4:]}")
        elif tok.startswith("log:"):
            if not os.path.exists(tok[4:]) or "0 disagreements" not in open(tok[4:]).read(): errs.append(f"custody-claims.tsv:{k}: {tok} missing or not 0 disagreements")
        elif tok.startswith("sim:"):
            if not os.path.exists(tok[4:]) or tok[4:] not in open("ci/check-custody-elf.sh").read(): errs.append(f"custody-claims.tsv:{k}: {tok} not run by CI")
        elif tok == "code-read":
            if "code read" not in ctx: errs.append(f"custody-claims.tsv:{k}: code-read cited but the sentence does not say 'code read'")
        elif tok == "disclosure":
            if not re.search(r"\b(not|no|without)\b", ctx, re.I): errs.append(f"custody-claims.tsv:{k}: disclosure without a negation")
        elif tok == "def": pass
        else:
            e = resolve(tok)
            if e: errs.append(f"custody-claims.tsv:{k}: {e}")
for e in errs: print("FAIL:", e)
if errs: sys.exit(1)
print(f"custody claims ok: {n['kept']} kept, {n['weakened']} weakened, {n['deleted']} deleted; {len(reg)} source lines registered; runs per suite: " +
      ", ".join(f"{s} {len(v)}" for s, v in sorted(runs.items())))
PYEOF
