#!/usr/bin/env python3
"""Mutants of the buffer's end (#128: Core, InsuranceModule; #129: Launcher): each takes one repair back, and a NAMED row of bufferend.ts must fail.
Usage, in companions/ of a throwaway copy: bufferend-mutants.py NAME ..|all|list|tsv. Env: P (Core's source with its build), S (lean-svm's .lake/build), LEAN_PATH. Builds are not certified."""
import os, shutil, subprocess, sys
P = os.environ.get("P", "../src/percolator-lean-a653dcf"); S = os.environ.get("S", P + "/.lake/packages/lean-svm/.lake/build")
CO = ("Percolator.Core.Program", "Percolator.Core.program", "percolator"); IM = ("Percolator.InsuranceModule", "Percolator.InsuranceModule.entrypoint", "insurance_module"); LA = ("Companions.Launcher", "Companions.Launcher.entrypoint", "launcher")
I = "Percolator/Insurance/Impl/"
M = [  # name, program, file, old, new, row that must fail, what the real program answers, what a missing repair allows
 ("bf_core_shut", CO, "Percolator/Core/Impl/Deposit.lean", "    bufferOpen (Market.q.buffer goal)", "    notResolved (Market.q.buffer goal)", "BE1.resolved-first-in-one-transaction", "the stakers' 16 %", "a payout in a resolved market with stakers is refused"),
 ("bf_floor", IM, I + "Deposit.lean", "      Scalar.require ((a.total - 1) / DEAD_INS_SHARES < a.nav) IErr.poolWipedOut\n", "", "BE2.no-deposit-at-that-price", "508", "one deposit at a price near nothing overflows the count of shares"),
 ("bf_forfeit", IM, I + "Forfeit.lean", "(do satAdd (← Percolator.Rec.Market.q.buffer mkt) (← Percolator.Rec.Market.q.rewardAccrued mkt))", "(Percolator.Rec.Market.q.buffer mkt)", "BE3.no-forfeit-while-fees-wait", "516", "a staker gives up shares that waiting fees are behind"),
 ("bf_request", IM, I + "Request.lean", "(Scalar.satAdd a.buffer a.fees)", "(return a.buffer)", "BE4.asked-first-paid-out-later", "their part of the fees", "who asks before the payout never gets their part of it"),
 ("bf_limit", IM, I + "Withdraw.lean", "if a.status == STATUS_RESOLVED || part <= most", "if part <= most", "BE5.the-last-one-gets-the-fees-of-after-the-request", "everything", "the last staker's fees stay behind for good"),
 ("bf_launcher_status", LA, "Companions/Launcher.lean", "  let bufOk := held != 0\n", "  let bufOk := held != 0 && ((← loadU8 mData MktOff.status) != STATUS_RESOLVED)\n", "BE1.resolved-first-in-one-transaction", "the stakers' 16 %", "whoever resolves first sends the stakers' part to the creator"),
 ("bf_line", LA, "Companions/Launcher.lean", "def MIN_POOL_SHARES : UInt64 := 2 * ", "def MIN_POOL_SHARES : UInt64 := 20 * ", "BE7.a-gift-of", "the fees go to those who stay", "a creator's gift, taken back, cuts the other stakers off from the fees"),
]
def path(m): return m[2] if m[1] is LA else f"{P}/{m[2]}"
def one(m):
    name, (mod, entry, so), f, old, new, row, code, allows = m; p = path(m); src = open(p).read(); line = src[:src.index(old)].count("\n") + 1 if old in src else 0
    if src.count(old) != 1: print(f"BAD {name}: the text occurs {src.count(old)} times"); return False
    out = f"/tmp/mutant-{name}"; shutil.rmtree(out, ignore_errors=True); os.makedirs(out); [shutil.copytree(d, f"{out}/{n}") for d, n in (("build", "ours"), (P + "/build", "core"))]; to = f"{out}/{'ours' if m[1] is LA else 'core'}/{so}.so"
    try:
        open(p, "w").write(src.replace(old, new))
        for cmd in (["lake", "build", mod], [S + "/bin/lean-svm", "build", mod, entry, "-o", to]):
            r = subprocess.run(cmd, capture_output=True, text=True, cwd="." if m[1] is LA else P)
            if r.returncode: print(f"BAD {name}: does not build\n" + (r.stdout + r.stderr)[-2500:]); return False
    finally: open(p, "w").write(src)
    r = subprocess.run(["node_modules/.bin/tsx", "e2e/litesvm/bufferend.ts"], capture_output=True, text=True, env={**os.environ, "CORE_DIR": f"{out}/core", "OURS_DIR": f"{out}/ours", "VERBOSE": "1", "SOFT": "1"})
    fails = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]; hit = [l for l in fails if l.startswith("FAIL " + row)]
    print("sha256 " + subprocess.run(["sha256sum", to], capture_output=True, text=True).stdout.strip())
    print(f"{'killed' if hit else 'SURVIVED'}: {name} at {f}:{line} by {row}, the real program answers {code}; mutant: {hit[0][5:].strip() if hit else (r.stdout + r.stderr)[-1500:]!r}; {len(fails)} rows failed; allows: {allows}", flush=True); return bool(hit)
def control():
    """the three programs that no mutant has touched, built the same way (not certified): bufferend.ts has to be green on them"""
    out = "/tmp/mutant-control"; shutil.rmtree(out, ignore_errors=True); os.makedirs(out); [shutil.copytree(d, f"{out}/{n}") for d, n in (("build", "ours"), (P + "/build", "core"))]; made = []
    for mod, entry, so in (CO, IM, LA):
        to = f"{out}/{'ours' if so == 'launcher' else 'core'}/{so}.so"; made.append(to); r = subprocess.run([S + "/bin/lean-svm", "build", mod, entry, "-o", to], capture_output=True, text=True, cwd="." if so == "launcher" else P)
        if r.returncode: print("BAD control: does not build\n" + (r.stdout + r.stderr)[-2500:]); return False
    r = subprocess.run(["node_modules/.bin/tsx", "e2e/litesvm/bufferend.ts"], capture_output=True, text=True, env={**os.environ, "CORE_DIR": f"{out}/core", "OURS_DIR": f"{out}/ours", "VERBOSE": "1"}); n, bad = (sum(l.startswith(w) for l in r.stdout.splitlines()) for w in ("ok ", "FAIL"))
    print("sha256 " + subprocess.run(["sha256sum", *made], capture_output=True, text=True).stdout.replace("\n", "  ")); print(f"control: bufferend on the unmutated build: {n} ok, {bad} failed, exit {r.returncode}", flush=True); return n > 0 and bad == 0 and r.returncode == 0
if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["bf_control"]: sys.exit(0 if control() else 1)
    if a == ["list"]: print(" ".join(m[0] for m in M)); sys.exit()
    if a == ["tsv"]: [print(f"{m[0]}\t{m[2]}:{(lambda s: s[:s.index(m[3])].count(chr(10)) + 1)(open(path(m)).read())}\t{m[5]}\t{m[6]}") for m in M]; sys.exit()
    sys.exit(0 if all([one(m) for m in M if a == ["all"] or m[0] in a]) else 1)
