#!/usr/bin/env python3
"""CI (checklist item 4, program side): ci/custody-guard-results.tsv is the committed result of running EVERY generated guard mutant of
Companions/PositionCustody.lean (ci/gen-custody-guard-mutants.py) against the custody scenario suite. This check keeps it honest, offline:
  1. the header names the sha256 of PositionCustody.lean the run was made for, and it equals the head file (a changed program needs a new run);
  2. the generator, run now, yields exactly the guards of the table (same line, kind, function, text, same count);
  3. every row is KILLED (with the killing test named) or EQUIVALENT (with a reason) or, for a mutant that does not build, BUILDFAIL with a reason;
     nothing is SURVIVED or unexplained. The runs themselves are heavy (lake + lean-svm + LiteSVM/simnet) and are not repeated in CI.
Usage: python3 -I ci/check-custody-guard-results.py   (from companions/)"""
import hashlib, os, subprocess, sys, tempfile
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TAB = "ci/custody-guard-results.tsv"
src = open("Companions/PositionCustody.lean", "rb").read()
sha = hashlib.sha256(src).hexdigest()
rows = [l.rstrip("\n").split("\t") for l in open(TAB) if l.strip()]
hdr = rows[0][0]
if not hdr.startswith("# program sha256 " + sha): print("FAIL: the results were not produced for the head PositionCustody.lean (" + sha + "): " + hdr[:100]); sys.exit(1)
body = [r for r in rows if not r[0].startswith("#")]
with tempfile.TemporaryDirectory() as d:
    m = os.path.join(d, "m.tsv")
    subprocess.run([sys.executable, "-I", "ci/gen-custody-guard-mutants.py", m, "--list"], check=True, stdout=subprocess.DEVNULL)
    gen = [l.rstrip("\n").split("\t") for l in open(m) if l.strip()]
key = lambda r: tuple(r[1:5])      # line, kind, function, text
if [key(r) for r in gen] != [key(r) for r in body]:
    print("FAIL: the guard list of the generator differs from the table (%d generated, %d in the table)" % (len(gen), len(body)))
    a, b = {key(r) for r in gen}, {key(r) for r in body}
    for k in sorted(a - b)[:5]: print("  missing in table:", k)
    for k in sorted(b - a)[:5]: print("  stale in table:", k)
    sys.exit(1)
bad = 0; cnt = {}
for r in body:
    res = r[5] if len(r) > 5 else ""
    cnt[res] = cnt.get(res, 0) + 1
    if res == "KILLED" and len(r) > 6 and r[6].strip(): continue
    if res in ("EQUIVALENT", "BUILDFAIL") and len(r) > 7 and len(r[7].strip()) >= 20: continue
    bad += 1; print("FAIL: %s %s: %s without killer / reason" % (r[0], r[1], res or "no result"))
if bad: sys.exit(1)
print("custody guard mutants: %d guards, %s; table is for PositionCustody.lean %s" % (len(body), ", ".join("%s %d" % kv for kv in sorted(cnt.items())), sha[:12]))
