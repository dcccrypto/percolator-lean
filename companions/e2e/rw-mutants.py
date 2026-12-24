#!/usr/bin/env python3
"""Mutants of BufferTranche and PositionCustody against the e2e suites of this directory: each drops one rule, and the named row must fail.
Usage: rw-mutants.py OUT_DIR [NAME ...]   (env: PIN_TREE = the Core tree the companions build against, plus the env of run-rw.sh). Uncertified builds, local only."""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); COMP = os.path.dirname(HERE)
PIN = os.environ["PIN_TREE"]; SVM = PIN + "/.lake/packages/lean-svm/.lake/build"
T, K, B = "BufferTranche", "PositionCustody", "BufferTrancheLink"
M = {  # name: (program, file, old, new, topics, rows that must fail)
 "bt_cfg_funded": (T, T, "  requireFunded cfg\n", "", "I", ["G1"]),
 "bt_im_funded": (T, T, "requireFunded imRec; ", "", "I", ["G2"]),
 "bt_rec_funded": (T, T, "  requireFunded rec_\n", "", "I", ["G3"]),
 "bt_exit_cap": (T, T, "let outVal := if live <= cap then live else cap", "let outVal := live", "M", ["E10b"]),
 "bt_junior_lock": (T, T, "SolanaM.require ((← loadU64 cData CfgOff.seniorShares) <= DEAD_SHARES) BErr.juniorLocked", "pure ()", "L", ["L1"]),
 "bt_live_release": (T, T, "  requireNoLiveRelease cData\n", "", "M", ["J6"]),
 "bt_price_guard": (T, T, "      requirePriceGuard credit ss sv m\n", "", "M", ["D16"]),
 "bt_deficit": (T, T, "SolanaM.require (claim <= sv) BErr.deficitOpen", "pure ()", "L", ["L9"]),
 "bt_least": (T, T, "  SolanaM.require (least > 0) BErr.dustExit\n", "", "L", ["L10d"]),
 "bt_notice": (T, T, "if gate != GATE_FINAL then requireNotice cData amount", "if gate == 77 then requireNotice cData amount", "F", ["F5"]),
 "bt_market_number": (T, B, "return dx && mi && oa", "return dx && oa", "I", ["I14c"]),
 "bt_oracle_key": (T, B, "return dx && mi && oa", "return dx && mi", "I", ["I16a"]),
 "bt_class": (T, B, "  SolanaM.require ((← loadU8 rData LrecOff.oracleClass) == 1) BErr.badRecord\n", "", "I", ["I14b"]),
 "bt_version": (T, B, "  SolanaM.require ((← loadU8 cData LcfgOff.version) == LAUNCHER_VERSION) BErr.badRecord\n", "", "I", ["I15a"]),
 "cu_holder": (K, K, "  SolanaM.require (holderGate mintEq ownerEq (← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder\n", "", "", ["holder"]),
 "cu_rec_funded": (K, K, "  requireFunded crec\n", "", "", ["G392"]),
 "cu_pfl_funded": (K, K, "  requireFunded portfolio\n", "", "", ["G392"]),  # survives: Core refuses such a portfolio itself, with the same code
 "cu_ctx_funded": (K, K, "  requireFunded ctx\n", "", "", ["S1a"]),
}
out = os.path.abspath(sys.argv[1]); names = sys.argv[2:] or list(M); bad = 0
env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
libs = [f"{SVM}/lib/lean", f"{PIN}/.lake/build/lib/lean", f"{COMP}/.lake/build/lib/lean"]
def sh(cmd, **kw): return subprocess.run(cmd, env=dict(env, **kw), cwd=COMP, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
for n in names:
    prog, file, old, new, topics, want = M[n]; d = f"{out}/{n}"; os.makedirs(d, exist_ok=True)
    src = open(f"{COMP}/Companions/{file}.lean").read()
    if src.count(old) != 1: print(f"{n}: BAD, the text occurs {src.count(old)} times"); bad += 1; continue
    files = {f"Mut{file}": src.replace(old, new)}
    if file != prog: files[f"Mut{prog}"] = open(f"{COMP}/Companions/{prog}.lean").read().replace(f"import Companions.{file}\n", f"import Mut{file}\n")
    ok, path = True, ":".join([d] + libs)
    for m, text in files.items():
        open(f"{d}/{m}.lean", "w").write(text); r = sh(["lean", f"--root={d}", "-o", f"{d}/{m}.olean", "-i", f"{d}/{m}.ilean", f"{d}/{m}.lean"], LEAN_PATH=path); ok &= r.returncode == 0
        if r.returncode: print(f"{n}: BAD, does not compile\n{r.stdout[-800:]}")
    so = f"{d}/{n}.so"
    if ok:
        r = sh([f"{SVM}/bin/lean-svm", "build", f"Mut{prog}", f"Companions.{prog}.entrypoint", "-o", so], LEAN_PATH=path); ok = r.returncode == 0 and os.path.exists(so)
        if not ok: print(f"{n}: BAD, no ELF\n{r.stdout[-800:]}")
    if not ok: bad += 1; continue
    suite = "btranche-rw-e2e.ts" if prog == T else "custody-rw-e2e.ts"; rows = f"{d}/run/rows.json"
    if os.path.exists(rows): os.remove(rows)
    r = sh(["bash", f"{HERE}/run-rw.sh", suite, os.environ.get("PORT", "19741")], OUT=f"{d}/run", TOPICS=topics, **{"BT_ELF" if prog == T else "CUSTODY_ELF": so})
    failed = re.findall(r"^FAIL (\S+?):", r.stdout, re.M); died = "" if os.path.exists(rows) else " (the suite stopped there)"
    hit = any(f.startswith(w) or w in f for f in failed for w in want); bad += not hit
    print(f"{n}: {'killed' if hit else 'SURVIVED'}; failed rows: {', '.join(failed[:6]) or 'none'}{died}", flush=True)
sys.exit(1 if bad else 0)
