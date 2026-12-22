#!/usr/bin/env python3
"""CI (checklist item 4, program side): ci/custody-guard-results.tsv is the committed result of running EVERY generated guard mutant of
Companions/PositionCustody.lean (ci/gen-custody-guard-mutants.py) against the custody scenario suite. This check keeps it honest, offline:
  1. the header names the sha256 of PositionCustody.lean the run was made for, and it equals the head file (a changed program needs a new run);
  2. the generator, run now, yields exactly the guards of the table (same line, kind, function, text, same count);
  3. every row is KILLED (with the killing test named) or EQUIVALENT (with a reason) or, for a mutant that does not build, BUILDFAIL with a reason;
     nothing is SURVIVED or unexplained. The runs themselves are heavy (lake + lean-svm + LiteSVM/simnet) and are not repeated in CI.
  4. (council lean-custody-checklist-r1 #5) the table is cross-checked against the raw run results ci/custody-guard-raw.tsv (one row per mutant: the
     LiteSVM harness verdict, the perturbation-suite verdict with its first differing ids, the sha256 of the mutant ELF): a KILLED row must be
     killed in the raw results by the killer it names (scenario-harness, e2e/custody-guards-e2e.ts, e2e-suites = the older on-chain suites, arith-sim = tests/CustodyArithSim.lean), an id it names must exist in e2e/custody-guards-golden.json, an EQUIVALENT row must have
     survived both runs, a BUILDFAIL row must have failed to build, and a reason must be a sentence (8 words, 60 characters). The raw results are
     local runs (the mutant ELFs are rebuilt with build-custody-nocert.sh and rerun with e2e/custody-guards-e2e.ts); CI checks that the table and the raw
     file agree, with the source and with the golden ids, not that the runs happened.
Usage: python3 -I ci/check-custody-guard-results.py   (from companions/)"""
import hashlib, json, os, re, subprocess, sys, tempfile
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
# the named variants of make-variants-custody.sh are part of the same table (kind "named"); they must apply to THIS source (the script asserts
# every pattern) and the committed Companions/Variants/Cust*.lean must be what the script generates from it
vsrc = open("make-variants-custody.sh").read()
pyblk = vsrc.split("python3 - <<'PY'\n", 1)[1].split("\nPY\n", 1)[0]
named = re.findall(r"^variant\('([A-Za-z0-9]+)'", pyblk, re.M)
with tempfile.TemporaryDirectory() as vd:
    os.makedirs(os.path.join(vd, "Companions", "Variants")); open(os.path.join(vd, "Companions", "PositionCustody.lean"), "wb").write(src)
    rr = subprocess.run([sys.executable, "-I", "-c", pyblk], cwd=vd, capture_output=True, text=True)
    if rr.returncode != 0: print("FAIL: make-variants-custody.sh does not apply to the head PositionCustody.lean:", (rr.stderr.strip().splitlines() or ["?"])[-1][:200]); sys.exit(1)
    for n in named:
        if open(os.path.join(vd, "Companions", "Variants", n + ".lean"), "rb").read() != open("Companions/Variants/%s.lean" % n, "rb").read():
            print("FAIL: Companions/Variants/%s.lean is not what make-variants-custody.sh generates from the head source" % n); sys.exit(1)
gen += [[n, "0", "named", "-", "make-variants-custody.sh"] for n in named]
key = lambda r: tuple(r[0:5])      # name, line, kind, function, text
if [key(r) for r in gen] != [key(r) for r in body]:
    print("FAIL: the guard list of the generator differs from the table (%d generated, %d in the table)" % (len(gen), len(body)))
    a, b = {key(r) for r in gen}, {key(r) for r in body}
    for k in sorted(a - b)[:5]: print("  missing in table:", k)
    for k in sorted(b - a)[:5]: print("  stale in table:", k)
    sys.exit(1)
RAW = "ci/custody-guard-raw.tsv"
raw = {}
for l in open(RAW):
    if l.strip() and not l.startswith("#"):
        f = l.rstrip("\n").split("\t"); raw[f[0]] = f
if [r[0] for r in body] != list(raw):
    print("FAIL: %s does not list the same mutants, in the same order, as the table (%d vs %d)" % (RAW, len(raw), len(body))); sys.exit(1)
gj = json.load(open("e2e/custody-guards-golden.json")); ids = set(gj["outcomes"])
bad = 0; cnt = {}
for r in body:
    res = r[5] if len(r) > 5 else ""
    cnt[res] = cnt.get(res, 0) + 1
    w = raw[r[0]]
    if len(w) != 10: print("FAIL: %s: raw row has %d columns, not 10" % (r[0], len(w))); bad += 1; continue
    hres, hdet, sres, sdet, elf, ores, odet, simres, simdet = w[1:10]
    ok = False
    if res == "KILLED" and len(r) > 6 and r[6].strip():
        k = r[6].strip()
        if k.startswith("scenario-harness: "): ok = hres == "KILLED" and k == "scenario-harness: " + hdet.strip()
        elif k.startswith("e2e/custody-guards-e2e.ts: "):
            first = k[len("e2e/custody-guards-e2e.ts: "):].split("[")[0].strip()
            ok = sres == "KILLED" and ("GD." + first) in ids and sdet.strip().startswith(first)
        elif k.startswith("e2e-suites: "): ok = ores == "KILLED" and k == "e2e-suites: " + odet.strip() and len(odet.strip()) > 0
        elif k.startswith("arith-sim: "): ok = simres == "KILLED" and k == "arith-sim: " + simdet.strip()
        ok = ok and (len(elf) == 64 or hres == "BUILDFAIL")
    elif res == "EQUIVALENT" and len(r) > 7:
        ok = hres == "SURVIVED" and sres == "SURVIVED" and ores != "KILLED" and simres != "KILLED" and len(elf) == 64 and len(r[7].split()) >= 8 and len(r[7].strip()) >= 60
    elif res == "BUILDFAIL" and len(r) > 7:
        ok = hres == "BUILDFAIL" and len(r[7].split()) >= 8 and len(r[7].strip()) >= 60
    if ok: continue
    bad += 1; print("FAIL: %s %s: %s does not agree with the raw run results or has no killer / reason" % (r[0], r[1], res or "no result"))
if bad: sys.exit(1)
print("custody guard mutants: %d guards, %s; table is for PositionCustody.lean %s" % (len(body), ", ".join("%s %d" % kv for kv in sorted(cnt.items())), sha[:12]))
