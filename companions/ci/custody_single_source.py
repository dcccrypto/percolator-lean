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
  ("Residual list", r"margin health|ADL side scale|realised-pool|insurance backing|not in the commitment|Not bounded", set()),
]
# sentence rules (lane beta/custody-text, r13 #1 #5): (name, sentence regex, unless regex). A sentence is the text between '.' or ';'
# after comment markers and line breaks are collapsed. Applied to the spec and to every scanned file.
SENTENCES = [
  ("Authority check attributed to checkSaleTransaction", r"checkSaleTransaction.*(?:authorit|oracle)|(?:authorit|oracle).*checkSaleTransaction",
   r"does not check|checks no|no chain reads?|not flag|not check"),
  ("find7:AT1a described as reverted (the row sends with preflight: refused, not submitted)", r"reverted.*find7:AT1a|find7:AT1a.*reverted", r"^$"),
  ("find3:E4 cited as a failed sale", r"find3:E4", r"asserts|does not show|preflight"),
]
# stale Core cites (r13 #4): the wrong lines or the wrong search term, which the spec and the Lean header once carried
STALE = [("TypedAccounts.lean:52-61 is Op 2/4, not the Deposit/refresh/liquidation/claim lists", r"TypedAccounts\.lean:52-61"),
         ("a grep for set_owner has no hits; the writer is copy_owner (SimpleOps.lean:269)", r"grep for `set_owner` found|SimpleOps\.lean:261\b")]
# Core cites checked against the Core pin source when it is present (CORE_DIR, default ../src/percolator-lean-a653dcf); (file, line, text)
CORE_CITES = [("Percolator/Core/SimpleOps.lean", 269, "PortfolioHeader.copy_owner"), ("Percolator/TypedAccounts.lean", 70, "Op 6"),
              ("Percolator/TypedAccounts.lean", 120, "Op 10"), ("Percolator/TypedAccounts.lean", 143, "Op 12"),
              ("Percolator/TypedAccounts.lean", 157, "Op 13"), ("Percolator/TypedAccounts.lean", 178, "Op 17"),
              ("Percolator/Core/VaultOps.lean", 36, "handleDepositCollateral")]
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
def sentences(f):
    txt = " ".join(re.sub(r"^\s*(?:/\*\*?|\*/|\*|//|--|/-|-/|-)\s*", "", l.rstrip("\n")) for l in open(f, encoding="utf-8", errors="replace"))
    return re.split(r"[.;](?:\s|$)", re.sub(r"\s+", " ", txt))
for f in FILES + [SPEC]:
    if f.endswith(".tsv"): continue   # registry copies of lines already scanned
    for s in sentences(f):
        for name, pat, unless in SENTENCES:
            if re.search(pat, s) and not re.search(unless, s): errs.append(f"{f}: {name}: {s.strip()[:140]}")
    for name, pat in STALE:
        for i, line in enumerate(open(f, encoding="utf-8", errors="replace"), 1):
            if re.search(pat, line): errs.append(f"{f}:{i}: stale Core cite ({name})")
core = next((c for c in [os.environ.get("CORE_DIR"), os.path.join(ROOT, "..", "src", "percolator-lean-a653dcf"), os.path.expanduser("~/leanmig/src/percolator-lean-a653dcf")] if c and os.path.isdir(c)), os.path.join(ROOT, "..", "src", "percolator-lean-a653dcf"))
core_note = "Core cites not checked (no Core source at " + core + ")"
if os.environ.get("DEVNET_TRACK"):   # the docs cite the release Core by line; the devnet track pins another Core, where these lines are elsewhere
    core_note = f"{len(CORE_CITES)} Core cites name the release Core a653dcf and are not checked against the devnet track's Core"
elif os.path.isdir(core):
    core_note = f"{len(CORE_CITES)} Core cites checked against {os.path.basename(os.path.abspath(core))}"
    for cf, ln, want in CORE_CITES:
        try: got = open(os.path.join(core, cf), encoding="utf-8").read().split("\n")[ln - 1]
        except (OSError, IndexError): got = ""
        if want not in got: errs.append(f"Core cite {cf}:{ln} does not contain '{want}' (got: {got.strip()[:60]})")
for e in errs: print("FAIL:", e)
print(f"single source: {len(FILES)} files scanned outside the spec; {ptrs} pointers resolve against {len(names)} spec section names; phrase hits outside the spec: " + ", ".join(f"{k} {v}" for k, v in counts.items()) + f"; {core_note}; {len(errs)} failures")
sys.exit(1 if errs else 0)
