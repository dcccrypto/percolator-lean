#!/usr/bin/env python3
"""Single-source check for the custody text (lane lean-custody-fix12, council lean-custody-r12). Mechanical; it does not judge meaning.
docs/nft-custody-spec.md is the one place that states a custody claim, limit or disclosed residual (sections of Claims, Invariants,
Disclosed residuals). This check fails when
  1. a key phrase of a section appears outside the spec (RULES: phrase regex, and the files where a row's own measured text may use it);
  2. a pointer `spec: <Section>` names a section the spec does not have;
  3. a phrase of the no-loss class (NOLOSS) appears anywhere, spec included.
Scanned: Companions/PositionCustody*.lean, client/custody.ts, e2e/custody-*.ts (not out/, legacy/, the generated findings5-cm-*), the
custody scripts, tests/CustodyArithSim.lean, ci/custody-claims.tsv. Not scanned: ci/custody-prose.tsv (a hash-lock copy of every
line) and the evidence logs under e2e/out. Run: python3 -I ci/custody_single_source.py [ROOT]   (prints every hit class and counts)."""
import re, os, sys, glob
ROOT = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
SPEC = "docs/nft-custody-spec.md"
FILES = (["Companions/PositionCustody.lean", "Companions/PositionCustodyVerify.lean", "client/custody.ts", "tests/CustodyArithSim.lean",
          "make-variants-custody.sh", "make-client-mutants-custody.sh", "ci/custody-claims.tsv"]
         + [f for f in sorted(glob.glob("e2e/custody-*.ts")) + sorted(glob.glob("e2e/*custody*.sh")) if "findings5-cm" not in f]
         + sorted(glob.glob("Companions/Variants/Cust*.lean")))
# (name, phrase regex, files where a row's measured text may use it)
RULES = [
  ("Claim payout", r"resolvedNum|resolvedDen|pro rata|pro-rata|below face|haircut|proRata_bridge|witnessPre|uncovered_settlement", {"e2e/custody-findings10-e2e.ts"}),
  ("Close", r"delay(?:s|ing)? Close|front-run retries|rent refund|cost the holder|griefer's cost|can repeat", set()),
  ("Exit limit", r"8-leg portfolio|8 legs whose matcher|needs one extra account", set()),
  ("Priced sale", r"restated residual|liveness cost|fails-safe|can be made to fail|paid the base fee|fee payer paid", set()),
  ("Reachability", r"reachable|hand-built", set()),
  ("Pending claims", r"left pending|stays pending|remains pending", {"e2e/custody-findings8-e2e.ts", "e2e/custody-findings10-e2e.ts"}),
]
NOLOSS = r"no loss|nobody loses|loses nothing|cannot be failed|made whole"
spec = open(SPEC, encoding="utf-8").read()
names = set(re.findall(r"^- \*\*(.+?)\.\*\*", spec, re.M)) | {re.sub(r" \(.*", "", h) for h in re.findall(r"^## (.+)$", spec, re.M)}
names |= set(re.findall(r"^- (N\d|R-?\d+|R\d-\w+)\b", spec, re.M)) | {"Purpose", "Accounts", "Claims", "Disclosed residuals", "Invariants", "Sale binding", "Evidence ids"}
names |= {re.sub(r" \(.*", "", n) for n in names}
errs = []; counts = {r[0]: 0 for r in RULES}; ptrs = 0
def known_prefix(t):
    best = ""
    for n in names:
        if t.startswith(n) and len(n) > len(best): best = n
    return best
for f in FILES:
    for i, line in enumerate(open(f, encoding="utf-8", errors="replace"), 1):
        for name, pat, allow in RULES:
            if re.search(pat, line) and f not in allow:
                counts[name] += 1; errs.append(f"{f}:{i}: phrase of spec section '{name}' outside the spec: {line.strip()[:120]}")
        if re.search(NOLOSS, line, re.I): errs.append(f"{f}:{i}: no-loss class phrase: {line.strip()[:120]}")
        for m in re.finditer(r"spec: ", line):
            t = line[m.end():]; ptrs += 1; k = known_prefix(t)
            if not k: errs.append(f"{f}:{i}: pointer to an unknown spec section: spec: {t.strip()[:60]}"); continue
            t = t[len(k):]
            while t.startswith(", ") and known_prefix(t[2:]): t = t[2:]; k = known_prefix(t); t = t[len(k):]
for i, line in enumerate(open(SPEC, encoding="utf-8"), 1):
    if re.search(NOLOSS, line, re.I): errs.append(f"{SPEC}:{i}: no-loss class phrase: {line.strip()[:120]}")
for e in errs: print("FAIL:", e)
print(f"single source: {len(FILES)} files scanned outside the spec; {ptrs} pointers resolve against {len(names)} spec section names; phrase hits outside the spec: " + ", ".join(f"{k} {v}" for k, v in counts.items()) + f"; {len(errs)} failures")
sys.exit(1 if errs else 0)
