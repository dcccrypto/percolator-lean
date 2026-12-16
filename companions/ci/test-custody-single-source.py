#!/usr/bin/env python3
"""Negative tests for ci/custody_single_source.py (lane lean-custody-fix12): each probe edits a scratch copy of the scanned files and
must make the check fail with the expected message; the unedited copy must pass."""
import os, shutil, subprocess, sys, tempfile, glob
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
def run(tree):
    p = subprocess.run([sys.executable, "-I", os.path.join(ROOT, "ci/custody_single_source.py"), tree], capture_output=True, text=True)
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
PROBES = [
  ("P1 'reachable' restated in the Lean header", "Companions/PositionCustody.lean", "-- applied to a reachable WINDDOWN state with R_m = 0", "Reachability"),
  ("P2 payout rule restated in the client", "client/custody.ts", "// ClaimResolved pays pro rata, below face", "Claim payout"),
  ("P3 pointer to a section the spec does not have", "client/custody.ts", "// see spec: Imaginary section", "unknown spec section"),
  ("P4 no-loss class phrase in an e2e file", "e2e/custody-findings7-e2e.ts", "// nobody loses funds on Close", "no-loss class"),
  ("P5 Close grief restated in an e2e file", "e2e/custody-findings9-e2e.ts", "// a griefer can delay Close for as long as they like", "Close"),
  ("P6 fee claim restated in an e2e file", "e2e/custody-findings3-e2e.ts", "// the fee payer paid the base fee", "Priced sale"),
  ("P7 exit limit restated in the Lean file", "Companions/PositionCustody.lean", "-- a portfolio with 8 legs whose matcher needs one extra account is refused", "Exit limit"),
]
t = fresh(); rc, out = run(t); shutil.rmtree(t)
if rc != 0: print("BASELINE FAILED:\n" + out); sys.exit(1)
miss = 0
for name, f, text, want in PROBES:
    t = fresh(); append(t, f, text); rc, out = run(t); shutil.rmtree(t)
    ok = rc != 0 and want in out
    print(("refused  " if ok else "MISSED   ") + name); miss += 0 if ok else 1
print(f"single-source negative tests: {len(PROBES) - miss} refused, {miss} missed")
sys.exit(1 if miss else 0)
