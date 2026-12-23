#!/usr/bin/env python3
"""FeedRelay e2e evidence binding (r19, council r18 #5). Replaces the shell `read` loops of check-feedrelay-elf.sh that mis-read a file with no final LF, treated
`../../companions/...` as outside the repo, grepped substrings, and took the feature-set label from an environment variable.

`write OUT --root C --test T --elf SO --net NET --flags "<surfpool flags>"`  (called by e2e/e2e-feedrelay.sh) writes OUT/evidence-manifest.json:
    relay_elf          sha256 of the relay ELF the run deployed
    files              {repo-relative path: sha256} of the test file and of EVERY in-repo module it imports, transitively (TypeScript's own pre-processor,
                       ci/feedrelay_imports.mjs); paths are exact (normalised, no `..`, no absolute path)
    external           {name relative to the CLI helper checkout: sha256} of the modules imported from outside this repository (not checkable in CI; listed)
    features           {net, flags_sha256, flags_count, source_sha256}: the surfpool flags the run used (sha256 of the flags, words joined by one space), and the
                       sha256 of the committed feature lists they come from (tools/live-svm/features/<net>.txt, surfpool-1.10.0-default.txt, surfpool-flags.sh)
`check LIST ELFHASHES` (CI, job feedrelay): for every evidence directory in LIST: the manifest exists and is well formed; relay_elf == the pinned ELF; every path is exact and
    equals the committed file's sha256; the set of files holds the test file and everything it imports; the feature flags recomputed from the committed lists equal the
    recorded flags hash (an override fails); run.log shows the same flags hash; the e2e summary has 0 failures.
Run: python3 -I -B ci/feedrelay-evidence.py check ci/feedrelay-evidence.txt ci/feedrelay-elf-hashes.txt"""
import os, re, sys, json, hashlib, shutil, subprocess
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXT_ROOT_NAME = "percolator-cli-local"
def sha(path):
    with open(path, "rb") as fh: return hashlib.sha256(fh.read()).hexdigest()
def sha_s(s): return hashlib.sha256(s.encode("utf-8")).hexdigest()
def norm_flags(f): return " ".join(f.split())
def feature_sources(root, net):
    d = os.path.join(root, "tools", "live-svm", "features")
    return {f"tools/live-svm/features/{n}": sha(os.path.join(d, n)) for n in (f"{net}.txt", "surfpool-1.10.0-default.txt", "surfpool-flags.sh")}
def default_flags(root, net):
    r = subprocess.run(["bash", os.path.join(root, "tools", "live-svm", "features", "surfpool-flags.sh"), net], capture_output=True, text=True)
    if r.returncode != 0: raise SystemExit(f"surfpool-flags.sh {net} failed: {r.stderr[-200:]}")
    return norm_flags(r.stdout)
def ts_lib(root):
    for base in (root, HERE):
        p = os.path.join(base, "node_modules", "typescript", "lib", "typescript.js")
        if os.path.isfile(p): return p
    raise SystemExit("typescript is not installed (npm ci --ignore-scripts in companions)")
def imports(root, rel):
    r = subprocess.run([shutil.which("node") or "node", os.path.join(HERE, "ci", "feedrelay_imports.mjs"), ts_lib(root), os.path.join(root, rel)], capture_output=True, text=True)
    if r.returncode != 0: raise SystemExit(f"feedrelay_imports.mjs {rel}: {r.stderr[-200:]}")
    return [x for x in r.stdout.split("\n") if x]
def closure(root, test_rel):
    """-> (in-repo files, transitive), {external name: absolute path} for the direct imports that leave the repository"""
    files = []; ext = {}; todo = [test_rel]
    while todo:
        rel = todo.pop(0)
        if rel in files: continue
        files.append(rel)
        for spec in imports(root, rel):
            if not spec.startswith("."): continue
            tgt = os.path.normpath(os.path.join(os.path.dirname(rel), re.sub(r"\.js$", ".ts", spec)))
            if tgt.startswith(".."):
                absp = os.path.normpath(os.path.join(root, os.path.dirname(rel), re.sub(r"\.js$", ".ts", spec)))
                m = re.search(r"/" + EXT_ROOT_NAME + r"/(.+)$", absp)
                ext[(m.group(1) if m else absp)] = absp
            else: todo.append(tgt)
    return files, ext
def write(out, root, test, elf, net, flags):
    test_rel = os.path.join("e2e", test)
    files, ext = closure(root, test_rel)
    m = {"version": 1, "test": test_rel, "relay_elf": sha(elf), "files": {f: sha(os.path.join(root, f)) for f in sorted(files)},
         "external": {k: sha(v) for k, v in sorted(ext.items())},
         "features": {"net": net, "flags_sha256": sha_s(norm_flags(flags)), "flags_count": len(norm_flags(flags).split()), "source_sha256": feature_sources(root, net)}}
    with open(os.path.join(out, "evidence-manifest.json"), "w", encoding="utf-8", newline="\n") as fh: json.dump(m, fh, indent=1, sort_keys=True); fh.write("\n")
    print(f"feature set (live {net}): flags sha256 {m['features']['flags_sha256']} ({m['features']['flags_count']} words); {len(files)} in-repo files + {len(ext)} external modules bound in evidence-manifest.json")
def check(root, lst, elfhashes):
    errs = []
    pinned = open(elfhashes, encoding="utf-8").read().split()[0]
    for d in [x.strip() for x in open(lst, encoding="utf-8").read().split("\n") if x.strip()]:
        def bad(m): errs.append(f"{d}: {m}")
        dd = os.path.join(root, d)
        mp = os.path.join(dd, "evidence-manifest.json")
        if not os.path.isfile(mp): bad("evidence-manifest.json missing"); continue
        try: m = json.load(open(mp, encoding="utf-8"))
        except Exception as e: bad(f"evidence-manifest.json unreadable ({e})"); continue
        if m.get("version") != 1 or not all(k in m for k in ("test", "relay_elf", "files", "external", "features")): bad("evidence-manifest.json is not a version-1 manifest"); continue
        if m["relay_elf"] != pinned: bad(f"relay ELF {m['relay_elf'][:12]} is not the pinned {pinned[:12]}")
        t = [f for f in sorted(os.listdir(dd)) if re.fullmatch(r"03-feedrelay(?:-longrun|-atk-r8)?-e2e\.txt", f)]
        if len(t) != 1: bad(f"want exactly one 03-feedrelay*-e2e.txt, found {t}"); continue
        want = "ATTACKER E2E" if "atk-r8" in t[0] else "FEEDRELAY E2E"
        last = open(os.path.join(dd, t[0]), encoding="utf-8").read().rstrip("\n").split("\n")[-1]
        if not re.fullmatch(rf"{want}: [0-9]+ ok / 0 failed", last): bad(f"{t[0]} summary is `{last}`, not `{want}: N ok / 0 failed`")
        if not os.path.isfile(os.path.join(dd, "relay-elf.sha256")) or f" {pinned} " not in open(os.path.join(dd, "relay-elf.sha256"), encoding="utf-8").read(): bad("relay-elf.sha256 does not hold the pinned ELF hash")
        for f, h in m["files"].items():
            if os.path.isabs(f) or ".." in f.split("/") or os.path.normpath(f) != f or "\\" in f: bad(f"file path {f!r} is not an exact repo-relative path"); continue
            p = os.path.join(root, f)
            if not os.path.isfile(p): bad(f"{f} is not a file of this repository"); continue
            if sha(p) != h: bad(f"the run used {f} {h[:12]}, the committed file is {sha(p)[:12]}")
        test_rel = m["test"]
        if test_rel not in m["files"] or not os.path.isfile(os.path.join(root, test_rel)): bad(f"the test file {test_rel} is not bound"); continue
        want_files, want_ext = closure(root, test_rel)
        for f in want_files:
            if f not in m["files"]: bad(f"{test_rel} imports {f}, which the manifest does not bind")
        for f in m["files"]:
            if f not in want_files: bad(f"the manifest binds {f}, which {test_rel} does not import")
        for k in want_ext:
            if k not in m["external"]: bad(f"external module {k} (imported by the test) is not listed")
        for k, h in m["external"].items(): print(f"not checked (outside this repository): {k} {h[:16]}")
        ft = m["features"]; net = ft.get("net")
        if net != "mainnet": bad(f"feature set net is {net!r}, not mainnet"); continue
        flags = default_flags(root, net)
        if ft.get("flags_sha256") != sha_s(flags): bad(f"the run's surfpool flags hash {str(ft.get('flags_sha256'))[:12]} differs from the committed {net} feature set {sha_s(flags)[:12]} (a SURF_FLAGS override, or the lists changed)")
        if ft.get("source_sha256") != feature_sources(root, net): bad("the feature list files changed since the run (source_sha256)")
        rl = os.path.join(dd, "run.log")
        if not os.path.isfile(rl): bad("run.log missing"); continue
        if f"flags sha256 {ft.get('flags_sha256')}" not in open(rl, encoding="utf-8", errors="replace").read(): bad("run.log does not show the manifest's feature-set hash")
        if not errs or not any(e.startswith(d + ":") for e in errs): print(f"evidence ok: {d} ({t[0]}: {last}; {len(m['files'])} in-repo files, flags {ft['flags_sha256'][:12]})")
    for e in errs: print("FAIL:", e)
    return 1 if errs else 0
if __name__ == "__main__":
    a = sys.argv[1:]
    root = os.environ.get("FR_ROOT") or HERE
    if a and a[0] == "write":
        g = lambda k: a[a.index(k) + 1]
        write(a[1], g("--root"), g("--test"), g("--elf"), g("--net"), g("--flags")); sys.exit(0)
    if a and a[0] == "check": sys.exit(check(root, os.path.join(root, a[1]), os.path.join(root, a[2])))
    print(__doc__); sys.exit(2)
