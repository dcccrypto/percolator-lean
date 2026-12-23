#!/usr/bin/env python3
"""Tests of ci/feedrelay-evidence.py (r19, council r18 #5): a copy of the repo files the checker reads plus the FIRST committed evidence directory is tampered with
in every way the council's evidence-binding repros used; each must fail, the untouched copy must pass.
Run: python3 -I -B ci/test-feedrelay-evidence.py"""
import os, sys, json, shutil, tempfile, subprocess, glob
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EV = os.path.join(HERE, "ci", "feedrelay-evidence.py")
dirs = [x.strip() for x in open(os.path.join(HERE, "ci", "feedrelay-evidence.txt")).read().split("\n") if x.strip()]
bad = []; n = 0
def setup():
    t = tempfile.mkdtemp(prefix="frev-")
    for rel in ["ci/feedrelay-evidence.txt", "ci/feedrelay-elf-hashes.txt", "ci/feedrelay_imports.mjs", "package.json", "client/feedrelay.ts"] + [os.path.relpath(f, HERE) for pat in ("e2e/*.ts", "tools/live-svm/features/*") for f in glob.glob(os.path.join(HERE, pat))]:
        os.makedirs(os.path.dirname(os.path.join(t, rel)), exist_ok=True); shutil.copy(os.path.join(HERE, rel), os.path.join(t, rel))
    os.symlink(os.path.join(HERE, "node_modules"), os.path.join(t, "node_modules"))
    shutil.copytree(os.path.join(HERE, dirs[0]), os.path.join(t, dirs[0]))
    open(os.path.join(t, "ci/feedrelay-evidence.txt"), "w").write(dirs[0] + "\n")   # no final LF issue is tested below separately
    return t
def run(t):
    r = subprocess.run([sys.executable, "-I", "-B", EV, "check", "ci/feedrelay-evidence.txt", "ci/feedrelay-elf-hashes.txt"], capture_output=True, text=True, env={**os.environ, "FR_ROOT": t})
    return r.returncode, r.stdout
def case(name, edit, want_fail=True, frag=None):
    global n; n += 1
    t = setup()
    try:
        edit(t); rc, out = run(t)
        if want_fail and (rc == 0 or (frag and frag not in out)): bad.append(f"{name}: expected FAIL{' mentioning ' + repr(frag) if frag else ''}, rc={rc}: {out[-200:]}")
        if not want_fail and rc != 0: bad.append(f"{name}: expected pass, got {out[-300:]}")
    finally: shutil.rmtree(t)
D = dirs[0]
def mj(t, fn):
    p = os.path.join(t, D, "evidence-manifest.json"); m = json.load(open(p)); fn(m); json.dump(m, open(p, "w"))
case("control: the untouched evidence passes", lambda t: None, want_fail=False)
case("a test file edited after the run", lambda t: open(os.path.join(t, "e2e/feedrelay-e2e.ts"), "a").write("\n// x\n"), frag="committed file")
case("the client mirror edited after the run", lambda t: open(os.path.join(t, "client/feedrelay.ts"), "a").write("\n// x\n"), frag="committed file")
case("a manifest path with `..`", lambda t: mj(t, lambda m: m["files"].__setitem__("e2e/../client/feedrelay.ts", m["files"].get("client/feedrelay.ts", "0" * 64))), frag="exact repo-relative")
case("an absolute manifest path", lambda t: mj(t, lambda m: m["files"].__setitem__("/etc/hosts", "0" * 64)), frag="exact repo-relative")
case("a manifest path to the repo (../../companions/client/feedrelay.ts spelling)", lambda t: mj(t, lambda m: m["files"].__setitem__("../../companions/client/feedrelay.ts", "0" * 64)), frag="exact repo-relative")
case("an imported module not bound", lambda t: mj(t, lambda m: m["files"].pop("client/feedrelay.ts", None)), frag="does not bind")
case("a bound file the test does not import", lambda t: mj(t, lambda m: m["files"].__setitem__("e2e/feedrelay-atk-r8-e2e.ts" if m["test"] != "e2e/feedrelay-atk-r8-e2e.ts" else "e2e/feedrelay-e2e.ts", "0" * 64)), frag="")
case("a different relay ELF", lambda t: mj(t, lambda m: m.__setitem__("relay_elf", "1" * 64)), frag="pinned")
case("a feature flags override (hash differs)", lambda t: mj(t, lambda m: m["features"].__setitem__("flags_sha256", "2" * 64)), frag="feature set")
case("another net", lambda t: mj(t, lambda m: m["features"].__setitem__("net", "devnet")), frag="not mainnet")
case("the feature list edited after the run", lambda t: open(os.path.join(t, "tools/live-svm/features/mainnet.txt"), "a").write("\nzzz\n"), frag="feature")
case("the run log does not show the manifest's flags hash", lambda t: open(os.path.join(t, D, "run.log"), "w").write("live mainnet feature set\n"), frag="run.log")
case("a negated sentence in the run log does not count", lambda t: open(os.path.join(t, D, "run.log"), "w").write("NOT the live mainnet feature set\n"), frag="run.log")
case("the manifest is missing", lambda t: os.unlink(os.path.join(t, D, "evidence-manifest.json")), frag="missing")
def nofinal(t):
    p = os.path.join(t, D, "03-" + [f for f in os.listdir(os.path.join(t, D)) if f.startswith("03-")][0][3:]); s = open(p).read().rstrip("\n").split("\n"); s[-1] = s[-1].replace("0 failed", "3 failed"); open(p, "w").write("\n".join(s))   # last line, no final LF
case("failing rows on a summary line without a final LF", nofinal, frag="summary")
case("an evidence list whose last line has no final LF still checks every directory", lambda t: open(os.path.join(t, "ci/feedrelay-evidence.txt"), "w").write(D + "\n" + D + "-missing"), frag="missing")
for b in bad: print("TEST FAIL:", b)
print(f"feedrelay-evidence tests: {n - len(bad)} / {n} ok"); sys.exit(1 if bad else 0)
