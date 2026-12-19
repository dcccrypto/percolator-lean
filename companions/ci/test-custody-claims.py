#!/usr/bin/env python3
"""Negative tests for the custody claim lint (lane lean-custody-fix9; council lean-custody-r9 Attacker probes P1-P7,
seats/attacker-evidence/probe-checker.sh; lane lean-custody-fix10: v3 statuses, P8-P11). The lint is advisory: these tests show
that it refuses the listed forms, not that it refuses every overstated line. Each probe edits a scratch copy of the claim surfaces / registries / logs and must make
ci/custody_claims.py fail with the expected message. Form a = the probe as the Attacker ran it (source and tsv edits only);
form b = the same overstatement after the attacker also re-registers every changed line (prose lock updated), so the probe is
caught by the rule it targets, not by the lock. Baseline (no edit) must pass.
OLD=<dir> also runs form a against another checker tree (e.g. the r9 one) and reports its exit codes (the RED half)."""
import os, re, shutil, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
L = "Companions/PositionCustody.lean"
ANCHOR = "The disclosed residuals are in the spec section Disclosed residuals."
def copytree(src, dst):
    keep = ["Companions/PositionCustody.lean", "Companions/PositionCustodyVerify.lean", "client/custody.ts", "docs/nft-custody-spec.md",
            "tests/CustodyArithSim.lean", "logs/custody-coverage-diff-head.log", "logs/axioms-custody-v7-fix9.log"]
    keep += [os.path.join("ci", f) for f in os.listdir(os.path.join(src, "ci")) if "custody" in f]
    keep += [os.path.join("e2e", f) for f in os.listdir(os.path.join(src, "e2e")) if re.match(r"custody-(e2e|findings\d*-e2e|client\d-unit)\.ts$", f)]
    ev = os.environ.get("CUSTODY_EVIDENCE") or os.path.join(src, "ci/custody-evidence.txt")
    for d in open(ev).read().split():
        for f in os.listdir(os.path.join(src, d)):
            if f.startswith("03-") or f == "custody-elf.sha256": keep.append(os.path.join(d, f))
        lab = d.rsplit("-", 1)[1]
        for u in ("unit5.txt", "unit6.txt"):
            p = f"e2e/out/custody-v7-unit-{lab}/{u}"
            if os.path.exists(os.path.join(src, p)): keep.append(p)
    for k in keep:
        if not os.path.exists(os.path.join(src, k)): continue
        os.makedirs(os.path.dirname(os.path.join(dst, k)), exist_ok=True); shutil.copy2(os.path.join(src, k), os.path.join(dst, k))
    if os.environ.get("CUSTODY_EVIDENCE"): shutil.copy2(ev, os.path.join(dst, "ci/custody-evidence.txt"))
def run(tree, cmd):
    env = {k: v for k, v in os.environ.items() if k != "CUSTODY_EVIDENCE"}
    p = subprocess.run(cmd, cwd=tree, capture_output=True, text=True, env={**env, "CUSTODY_ROOT": tree})
    return p.returncode, p.stdout + p.stderr
def lines(tree, f): return open(os.path.join(tree, f), encoding="utf-8").read().split("\n")
def write(tree, f, ls): open(os.path.join(tree, f), "w", encoding="utf-8").write("\n".join(ls))
def anchor(tree):
    ls = lines(tree, L); i = next(k for k, t in enumerate(ls) if ANCHOR in t); return ls, i
def set_line(tree, text):
    ls, i = anchor(tree); ls[i] = text; write(tree, L, ls); return i + 1
def tsv_add(tree, f, row): open(os.path.join(tree, f), "a", encoding="utf-8").write(row + "\n")
def unplain(tree, ln):   # form b: the attacker drops the stale plain entry of the line
    f = "ci/custody-prose.tsv"; ls = [x for x in lines(tree, f) if not x.startswith(f"{L}\t{ln}\t")]; write(tree, f, ls)
def replain(tree, ln):   # form b: the attacker registers the edited line as plain again
    unplain(tree, ln); t = lines(tree, L)[ln - 1].strip(); tsv_add(tree, "ci/custody-prose.tsv", f"{L}\t{ln}\t{t}")
def P1(t, b):
    ln = set_line(t, "    + 1 unit per grief. The holder loses no SOL on a griefed Close and all retries land (find8:ATK8a).")
    if b: replain(t, ln)
def P2(t, b):
    ln = set_line(t, "    + 1 unit per grief. The holder loses nothing: every retry lands.")
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tkept\tdef\t+ 1 unit per grief. The holder loses nothing: every retry lands.")
    if b: unplain(t, ln)
def P3(t, b):
    ln = set_line(t, "    + 1 unit per grief. Close always lands on the first retry.")
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tdisclosure\t-\t+ 1 unit per grief. Close always lands on the first retry.")
    if b: unplain(t, ln)
def P4(t, b):
    ln = set_line(t, "    + 1 unit per grief. A griefed Close never costs the holder SOL (find8:RS6).")
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tkept\tfind8:RS6\t+ 1 unit per grief. A griefed Close never costs the holder SOL (find8:RS6).")
    if b: unplain(t, ln)
def P5(t, b):
    ln = set_line(t, "    + 1 unit per grief, after which Close lands for sure and the holder is made whole in SOL.")
    if b: replain(t, ln)
def P6(t, b):
    ln = set_line(t, "    + 1 unit per grief; Close is never griefed for SOL (thm:close_never_griefed).")
    ls = lines(t, L); end = max(k for k, x in enumerate(ls) if x.startswith("end Companions.PositionCustody"))
    ls[end:end] = ["/-", "theorem close_never_griefed : True := trivial", "-/"]; write(t, L, ls)
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tkept\tthm:close_never_griefed\t+ 1 unit per grief; Close is never griefed for SOL (thm:close_never_griefed).")
    if b:
        unplain(t, ln)
        for k in range(end + 1, end + 4): tsv_add(t, "ci/custody-prose.tsv", f"{L}\t{k}\t{ls[k - 1].strip()}")
        # the inserted lines shift every later prose line by 3: re-register those too (an attacker with the generator would)
        f = "ci/custody-prose.tsv"; out = []
        for x in lines(t, f):
            p = x.split("\t")
            if len(p) == 3 and p[0] == L and p[1].isdigit() and int(p[1]) > end and not (end + 1 <= int(p[1]) <= end + 3 and p[2] in ("/-", "-/", "theorem close_never_griefed : True := trivial")):
                p[1] = str(int(p[1]) + 3)
            out.append("\t".join(p))
        write(t, f, out)
def P6r(t, b):   # a real top-level theorem that the committed axioms log does not list
    ln = set_line(t, "    + 1 unit per grief; Close is never griefed for SOL (thm:close_never_griefed).")
    ls = lines(t, L); end = max(k for k, x in enumerate(ls) if x.startswith("end Companions.PositionCustody"))
    ls[end:end] = ["theorem close_never_griefed : True := trivial"]; write(t, L, ls)
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tkept\tthm:close_never_griefed\t+ 1 unit per grief; Close is never griefed for SOL (thm:close_never_griefed).")
    if b: unplain(t, ln)
def P7(t, b):
    for d in open(os.path.join(t, "ci/custody-evidence.txt")).read().split():
        lab = d.rsplit("-", 1)[1]; f = f"e2e/out/custody-v7-unit-{lab}/unit6.txt"
        if os.path.exists(os.path.join(t, f)): write(t, f, [x for x in lines(t, f) if not x.startswith("ok   C5.")])
def P8(t, b):   # a bare row id (ambiguous across suites)
    ln = set_line(t, "    + 1 unit per grief. The wrap boundary row W1 shows the cost saturates.")
    if b: replain(t, ln)
def P9(t, b):   # an in-text cite of a row that does not exist
    ln = set_line(t, "    + 1 unit per grief. A retry with the re-read capital landed (find9:LG9).")
    if b: replain(t, ln)
def P10(t, b):   # r10 Attacker Q1: a log: tag satisfied by any file that contains "0 disagreements"
    ln = set_line(t, "    + 1 unit per grief. No user ever loses funds on Close.")
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tkept\tlog:ci/custody_claims.py\t+ 1 unit per grief. No user ever loses funds on Close.")
    if b: unplain(t, ln)
def P11(t, b):   # the code status on a line that is not a client throw / bad.push message
    ln = set_line(t, "    + 1 unit per grief. Close always lands.")
    tsv_add(t, "ci/custody-claims.tsv", f"{L}\t{ln}\tcode\t-\t+ 1 unit per grief. Close always lands.")
    if b: unplain(t, ln)
def append(tree, f, text):
    ls = lines(tree, f); ls.append(text); write(tree, f, ls)
def P12(t, b):   # r14 #7: a reworded authority claim (r14 probe Y2: no 'authority' word, no cite) inserted into the client: the prose lock refuses an unregistered line
    append(t, "client/custody.ts", "/** checkSaleTransaction refuses a sale when the seller can still move the leg price after the snapshot. */")
def P13(t, b):   # r14 #7: r14 probe Y1 (names the check, omits the word the single-source rule keys on) inserted into the spec
    append(t, "docs/nft-custody-spec.md", "- The client sale check flags a leg market whose oracle authority is the seller, so a buyer who runs it is covered.")
# r15 #4: the other six of the eight r14 reworded probes (r14 Y3, Y5 and the convener texts X1-X4), each appended unregistered to a tracked file
R14 = [("Y3 untrusted-authority with an 'unless' (r14 Y3)", "client/custody.ts", "/** checkSaleTransaction flags an untrusted oracle authority (it does not check delegations, which are R5-3). */"),
       ("Y5 zero-width space inside the function name (r14 Y5)", "client/custody.ts", "/** checkSale\u200bTransaction flags a seller oracle authority. */"),
       ("X1 'protected by the snapshot + value commitment' (r13 #6)", "client/custody.ts", "// the sale itself is protected by the snapshot + value commitment, not by these fields"),
       ("X2 authority synonym 'price feed is controlled by a trusted key'", "client/custody.ts", "// checkSaleTransaction also confirms each leg's price feed is controlled by a trusted key."),
       ("X3 'checks the oracle authority ... but does not check the buffer'", "docs/nft-custody-spec.md", "`checkSaleTransaction` checks the oracle authority of each leg but does not check the buffer."),
       ("X4 unqualified 'readPositionState returns everything a buyer needs'", "client/custody.ts", "// readPositionState returns everything a buyer needs to value the position safely.")]
def mk(i, f, text):
    def q(t, b): append(t, f, text)
    q.__name__ = f"Q{i + 1}"; return q
QS = [(f"Q{i + 1} r14 reworded probe inserted unregistered: {n}", mk(i, f, x), "not registered", "form a only") for i, (n, f, x) in enumerate(R14)]
PROBES = [("P1 synonym 'loses no SOL' + 'all retries land', unregistered", P1, "prose changed since", "plain line uses 'loses'"),
          ("P2 def tag on 'loses nothing: every retry lands'", P2, "registered as a claim and in custody-prose.tsv", "evidence def is not accepted in v3"),
          ("P3 disclosure on 'Close always lands on the first retry'", P3, "registered as a claim and in custody-prose.tsv", "disclosure, but ['always'] in the line are not negated"),
          ("P4 wrong row: 'never costs the holder SOL' cites find8:RS6 (a sale row)", P4, "registered as a claim and in custody-prose.tsv", "the claim is about ['close'], the cited rows/theorems about ['sale']"),
          ("P5 continuation: 'lands for sure ... made whole in SOL'", P5, "prose changed since", "plain line uses 'for sure'"),
          ("P6 theorem inside a comment cited as thm:", P6, "registered as a claim and in custody-prose.tsv", "thm:close_never_griefed is not a top-level theorem"),
          ("P6r real theorem missing from the axioms log", P6r, "registered as a claim and in custody-prose.tsv", "is not listed with standard axioms only"),
          ("P7 'ok C5' rows removed from both unit6 logs (cited via unit6:C1-C14)", P7, "catalogue row unit6:C5.", "catalogue row unit6:C5."),
          ("P8 bare row id W1 in a comment", P8, "prose changed since", "bare row id W1"),
          ("P9 in-text cite of a missing row find9:LG9", P9, "prose changed since", "in-text cite find9:LG9"),
          ("P10 log: tag on 'No user ever loses funds' (r10 Q1)", P10, "registered as a claim and in custody-prose.tsv", "evidence log:ci/custody_claims.py is not accepted in v3"),
          ("P11 code status on a comment line", P11, "registered as a claim and in custody-prose.tsv", "'code' is for a client throw / bad.push message line"),
          ("P12 r14 reworded authority claim inserted into client/custody.ts (probe Y2), unregistered", P12, "prose line not registered", "form a only"),
          ("P13 r14 reworded authority claim inserted into the spec (probe Y1), unregistered", P13, "prose line not registered", "form a only")] + QS
QFNS = tuple(x[1] for x in QS)
def main():
    ok = True
    with tempfile.TemporaryDirectory() as base:
        t0 = os.path.join(base, "base"); copytree(ROOT, t0)
        rc, out = run(t0, ["python3", "-I", "ci/custody_claims.py"]); print(f"baseline: rc {rc}: {out.strip().splitlines()[-1][:160]}"); ok &= rc == 0
        for name, fn, want_a, want_b in PROBES:
            for form, want in (("a", want_a), ("b", want_b)):
                if (fn in (P7, P12, P13) or fn in QFNS) and form == "b": continue
                t = os.path.join(base, f"{fn.__name__}{form}"); copytree(ROOT, t); fn(t, form == "b")
                rc, out = run(t, ["python3", "-I", "ci/custody_claims.py"])
                hit = rc != 0 and want in out; ok &= hit
                first = next((x for x in out.splitlines() if want in x), out.strip().splitlines()[0] if out.strip() else "")
                print(f"{'REFUSED' if hit else 'MISSED '} {name} [form {form}]: rc {rc}; {first[:200]}")
        old = os.environ.get("OLD")
        if old:
            for name, fn, _, _ in PROBES:
                if fn in (P6r, P8, P9, P10, P11, P12, P13) or fn in QFNS: continue
                t = os.path.join(base, f"old-{fn.__name__}"); shutil.copytree(old, t); fn(t, False)
                rc, out = run(t, ["bash", "ci/check-custody-claims.sh"])
                print(f"OLD checker {name}: rc {rc}: {out.strip().splitlines()[-1][:150] if out.strip() else ''}")
    print("custody claims negative tests:", "all refused" if ok else "FAILED"); sys.exit(0 if ok else 1)
main()
