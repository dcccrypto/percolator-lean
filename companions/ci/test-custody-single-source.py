#!/usr/bin/env python3
"""Negative tests for ci/custody_single_source.py (lane lean-custody-fix12): each probe edits a scratch copy of the scanned files and
must make the check fail with the expected message; the unedited copy must pass."""
import os, shutil, subprocess, sys, tempfile, glob
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run(tree, env=None):
    p = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "ci/custody_single_source.py"), tree], capture_output=True, text=True, env=env)
    return p.returncode, p.stdout + p.stderr
def fresh():
    t = tempfile.mkdtemp(prefix="cust-ss-")
    for f in (["Companions/PositionCustody.lean", "Companions/PositionCustodyVerify.lean", "client/custody.ts", "tests/CustodyArithSim.lean",
               "make-variants-custody.sh", "make-client-mutants-custody.sh", "ci/custody-claims.tsv", "docs/nft-custody-spec.md"]
              + [os.path.relpath(f, ROOT) for f in glob.glob(os.path.join(ROOT, "e2e/custody-*.ts")) + glob.glob(os.path.join(ROOT, "e2e/*custody*.sh"))]):
        if not os.path.exists(os.path.join(ROOT, f)): continue
        os.makedirs(os.path.dirname(os.path.join(t, f)) or t, exist_ok=True); shutil.copy2(os.path.join(ROOT, f), os.path.join(t, f))
    return t
def append(t, f, text):
    with open(os.path.join(t, f), "a", encoding="utf-8") as h: h.write("\n" + text + "\n")
def replace(t, f, old, new):
    p = os.path.join(t, f); x = open(p, encoding="utf-8").read(); assert old in x, (f, old[:40])
    open(p, "w", encoding="utf-8").write(x.replace(old, new))
PROBES = [
  ("P1 'reachable' restated in the Lean header", "Companions/PositionCustody.lean", "-- applied to a reachable WINDDOWN state with R_m = 0", "Reachability"),
  ("P2 payout rule restated in the client", "client/custody.ts", "// ClaimResolved pays pro rata, below face", "Claim payout"),
  ("P3 pointer to a section the spec does not have", "client/custody.ts", "// see spec: Imaginary section", "unknown spec section"),
  ("P4 no-loss class phrase in an e2e file", "e2e/custody-findings7-e2e.ts", "// nobody loses funds on Close", "no-loss class"),
  ("P5 Close grief restated in an e2e file", "e2e/custody-findings9-e2e.ts", "// a griefer can delay Close for as long as they like", "Close"),
  ("P6 fee claim restated in an e2e file", "e2e/custody-findings3-e2e.ts", "// the fee payer paid the base fee", "Priced sale"),
  ("P7a r13 #3: the residual list restated in the Lean header", "Companions/PositionCustody.lean", "-- Not bounded (disclosed): margin health beyond the mark, the ADL side scale", "Residual list"),
  ("P7 exit limit restated in the Lean file", "Companions/PositionCustody.lean", "-- a portfolio with 8 legs whose matcher needs one extra account is refused", "Exit limit"),
]
# lane beta/custody-text (council lean-custody-r13): a probe that REPLACES a head sentence with the text the review found
R = "`verifyPosition` flags a leg market whose oracle authority is the seller (find4:M0) or, when `trustedOracleAuths` is given, not in that list (unit6:T1); `checkSaleTransaction` does not check oracle authorities."
OLD_R7 = "`verifyPosition` and `checkSaleTransaction` flag a seller or untrusted oracle authority (find4:M0)."   # spec:170 at eace2c91 (r13 #1)
REPLACES = [
  ("P8 r13 #1: the eace2c91 spec:170 sentence (checkSaleTransaction flags an oracle authority) in the spec", "docs/nft-custody-spec.md", " ".join(R.split()), OLD_R7, "Authority check attributed to checkSaleTransaction"),
  ("P9 r13 #1: the same claim in a client docstring", "client/custody.ts", "It makes no chain reads, so it checks no oracle or other authority:", "`checkSaleTransaction` flags a seller or untrusted oracle authority, as verifyPosition does:", "Authority check attributed to checkSaleTransaction"),
  ("P10 r13 #5: find3:E4 cited as a keeper refresh that failed a sale", "docs/nft-custody-spec.md", "find2:G5b, find3:V1,", "find2:G5b, find3:E4, find3:V1,", "find3:E4 cited as a failed sale"),
  ("P11 r13 #4: the wrong TypedAccounts cite in the Lean header", "Companions/PositionCustody.lean", "`TypedAccounts.lean:70-82`, `:120-127`", "`TypedAccounts.lean:52-61`, `:120-127`", "stale Core cite"),
  ("P12 r13 #4: 'a grep for set_owner found' in the spec", "docs/nft-custody-spec.md", "(a grep for `copy_owner`; `set_owner` has no hits)", "(a grep for `set_owner` found it)", "stale Core cite"),
]
REPLACES.append(("P14 r13 #7: AT1a transactions described as reverted", "docs/nft-custody-spec.md", "was refused at preflight and not submitted (find7:AT1a)", "reverted (find7:AT1a)", "find7:AT1a described as reverted"))
def spec_flat_replace(t, f, old, new):   # the head sentence is wrapped over lines in the spec; match it on the collapsed text of one bullet
    p = os.path.join(t, f); x = open(p, encoding="utf-8").read()
    import re
    pat = r"\s+".join(re.escape(w) for w in old.split())
    assert re.search(pat, x), (f, old[:40]); open(p, "w", encoding="utf-8").write(re.sub(pat, lambda m: new, x, count=1))
t = fresh(); rc, out = run(t); shutil.rmtree(t)
if rc != 0: print("BASELINE FAILED:\n" + out); sys.exit(1)
miss = 0
for name, f, text, want in PROBES:
    t = fresh(); append(t, f, text); rc, out = run(t); shutil.rmtree(t)
    ok = rc != 0 and want in out
    print(("refused  " if ok else "MISSED   ") + name); miss += 0 if ok else 1
for name, f, old, new, want in REPLACES:
    t = fresh(); spec_flat_replace(t, f, old, new); rc, out = run(t); shutil.rmtree(t)
    ok = rc != 0 and want in out
    print(("refused  " if ok else "MISSED   ") + name); miss += 0 if ok else 1
# P13: a Core cite that the Core source does not bear out (CORE_DIR = a fake Core tree whose SimpleOps.lean line 269 is not copy_owner)
core = tempfile.mkdtemp(prefix="cust-core-")
for f, n in (("Percolator/Core/SimpleOps.lean", 300), ("Percolator/TypedAccounts.lean", 200), ("Percolator/Core/VaultOps.lean", 60)):
    os.makedirs(os.path.dirname(os.path.join(core, f)), exist_ok=True); open(os.path.join(core, f), "w").write("-- x\n" * n)
t = fresh(); rc, out = run(t, {**{k: v for k, v in os.environ.items() if k != "DEVNET_TRACK"}, "CORE_DIR": core}); shutil.rmtree(t); shutil.rmtree(core)
ok = rc != 0 and "Core cite Percolator/Core/SimpleOps.lean:269" in out
print(("refused  " if ok else "MISSED   ") + "P13 r13 #4: Core cite not borne out by the Core source"); miss += 0 if ok else 1
NPROBES = len(PROBES) + len(REPLACES) + 1
print(f"single-source negative tests: {NPROBES - miss} refused, {miss} missed")
sys.exit(1 if miss else 0)
