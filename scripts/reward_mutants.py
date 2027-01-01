#!/usr/bin/env python3
"""Mutants of `Collect`, `StartEpoch` and the insurance `Deposit`: each takes one line away, and the row named for it must fail.
Usage, in a throwaway copy with all programs in build/ (it edits the sources and puts them back): reward_mutants.py list|all|NAME .. . `none` is the control: no edit, every row passes. Builds are not certified."""
import hashlib, os, re, shutil, subprocess, sys
S, C, M, D = "Percolator/Reward/Impl/StartEpoch.lean", "Percolator/Reward/Impl/Collect.lean", "Percolator/Reward/Impl/Market.lean", "Percolator/Insurance/Impl/Deposit.lean"
FEES = "  check (m.accrued == 0) RErr.notCollected\n"
GUARDS, OTHER = "accounts_of_somebody_else", "a_market_that_pays_another_address"
def same(a, f, e): return f"  check (← same (.account {a}) (.field config Rec.Reward.{f}Off)) RErr.{e}\n"
ROWS = [  # name, file, old, new, test, row in its output (or the test itself), what the program answers
 ("rs_owed", S, "Scalar.sub a.held a.pending", "Scalar.sub a.held 0", "a_claim_that_is_owed_is_not_in_the_next_pot", "", "held - owed"),
 ("rs_batch", S, "total > 0 && (total >= a.minBatch || a.over)", "total > 0", "only_money_that_is_there_is_sold", "", "refused"),
 ("rs_open", S, "  check ((← word config Rec.Reward.activeQuoteOff) == 0) RErr.epochActive\n", "", GUARDS, "START.one-is-open", "Custom(405)"),
 ("rs_market", S, same("market", "market", "mktMismatch"), "", GUARDS, "START.market", "Custom(402)"),
 ("rs_vault", S, same("quoteVault", "quoteVault", "vaultMismatch"), "", GUARDS, "START.vault", "Custom(413)"),
 ("rs_token", S, "  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg\n", "", GUARDS, "START.token", "Custom(120)"),
 ("rs_fees", S, FEES, "", GUARDS, "START.fees-first", "Custom(414)"),
 ("rs_fees_up", S, FEES, "", "row_f_the_rate_goes_up_on_all_the_fees", "", "Custom(414)"),
 ("rs_fees_down", S, FEES, "", "row_g_the_rate_goes_down_on_all_the_fees", "", "Custom(414)"),
 ("rc_core", C, same("core", "percProg", "progMismatch"), "", GUARDS, "COLLECT.core", "Custom(400)"),
 ("rc_dex", C, same("dex", "dex", "dexMismatch"), "", GUARDS, "COLLECT.dex", "Custom(401)"),
 ("rc_market", C, same("market", "market", "mktMismatch"), "", GUARDS, "COLLECT.market", "Custom(402)"),
 ("rc_mint", C, same("quoteMint", "quoteMint", "mintMismatch"), "", GUARDS, "COLLECT.mint", "Custom(403)"),
 ("rc_vault", C, same("quoteVault", "quoteVault", "vaultMismatch"), "", GUARDS, "COLLECT.vault", "Custom(413)"),
 ("rc_escrow", C, "  check (!(← same (.account dexVault) (.field config Rec.Reward.targetEscrowOff))) RErr.vaultMismatch\n", "", GUARDS, "COLLECT.escrow", "Custom(413)"),
 ("rc_token", C, "  check (LeanSVM.Verify.DslArith.pubkeyEq4 (← readKey token) splTokenProgId) PErr.invalidTokenProg\n", "", GUARDS, "COLLECT.token", "Custom(120)"),
 ("rc_dex_changes", C, "BoundEntries.cons dex false false", "BoundEntries.cons dex true false", "row_c_fees_with_a_read_only_dex", "", "Ok"),
 ("rm_recipient", M, "id == mine && recipient)", "id == mine && (recipient || true))", OTHER, "OTHER.collect", "Ok"),
 ("rm_over", M, "over := !live || (status == STATUS_RESOLVED", "over := (status == STATUS_RESOLVED", OTHER, "OTHER.the-last-pot", "Ok"),
 ("rm_gains", M, " && gains == 0 && accrued == 0", " && accrued == 0", "row_e_the_last_gain_comes_first", "", "Custom(408)"),
 ("in_dex_changes", D, ".cons dex false false", ".cons dex true false", "row_d_deposit_with_a_read_only_dex", "", "Ok"),
]
SVM = os.path.abspath(".lake/packages/lean-svm/.lake/build")
def run(*a, **k): return subprocess.run(a, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **k)
def build(name, insurance):
    module, entry, so = ("Percolator.InsuranceModule", "Percolator.InsuranceModule.entrypoint", "insurance_module.so") if insurance else ("Percolator.Reward.Impl.Module", "Percolator.Reward.Handlers.entrypoint", "reward_module.so")
    r = run("lake", "build", module)
    if r.returncode: print(f"BAD {name}: it does not compile\n{r.stdout[-1500:]}"); return None
    env = dict(os.environ, LEAN_PATH=f"{SVM}/lib/lean:.lake/build/lib/lean"); r = run(f"{SVM}/bin/lean-svm", "build", module, entry, "-o", f"build/{so}", env=env)
    if r.returncode: print(f"BAD {name}: no program\n{r.stdout[-1500:]}"); return None
    print(f"sha256 {hashlib.sha256(open('build/' + so, 'rb').read()).hexdigest()}  {so} of {name}", flush=True); return so
def test(*names):  # with one thread "test NAME ... " and the first row stand in one line
    return re.sub(r"(?m)^(test \S+ \.\.\. )(?=(ok|FAIL) [A-Z])", r"\1\n", run("cargo", "test", "--release", "--no-fail-fast", "--locked", "--", *names, "--nocapture", "--test-threads", "1", cwd="svm-runner").stdout)
def one(name):
    if name == "none":
        for insurance in (False, True):
            if not build(name, insurance): return False
        out = test(*sorted({r[4] for r in ROWS})); done = re.search(r"test result: ok\. (\d+) passed; 0 failed", out); rows = [r[5] for r in ROWS if r[5] and not re.search(rf"^ok {re.escape(r[5])}: ", out, re.M)]
        ok = bool(done) and int(done.group(1)) == len({r[4] for r in ROWS}) and not rows; print("\n".join(l for l in out.split("\n") if re.match(r"test \S|(ok|FAIL) [A-Z]", l))); print(f"control: {done.group(0) if done else out[-1500:]}; rows without an ok: {rows}"); return ok
    _, f, old, new, t, row, answer = next(r for r in ROWS if r[0] == name); src = open(f).read()
    if src.count(old) != 1: print(f"BAD {name}: the text occurs {src.count(old)} times"); return False
    line = src[:src.index(old)].count("\n") + 1; insurance = f == D; so = "insurance_module.so" if insurance else "reward_module.so"; shutil.copy(f"build/{so}", f"/tmp/{so}")
    try:
        open(f, "w").write(src.replace(old, new))
        if not build(name, insurance): return False
        out = test(t); failed = re.search(rf"^    \S*::{t}$", out, re.M); said = re.search(rf"^FAIL {re.escape(row)}: (.*)$", out, re.M) if row else re.search(r"panicked at .*\n(.*)", out)
        ok = bool(failed and said); print(f"{'killed' if ok else 'ALIVE'}: {name} at {f}:{line} by {t}{' ' + row if row else ''}, the program answers {answer}; mutant: {(said.group(1) if said else out[-600:])[:160]!r}", flush=True); return ok
    finally: open(f, "w").write(src); shutil.copy(f"/tmp/{so}", f"build/{so}")
def tsv():
    print("mutant\tfile:line\tkilling row\texpected code")
    for n, f, old, _, t, row, answer in ROWS: s = open(f).read(); assert s.count(old) == 1, n; print(f"{n}\t{f}:{s[:s.index(old)].count(chr(10)) + 1}\t{t}{' ' + row if row else ''}\t{answer}")
a = sys.argv[1:]
if a == ["list"]: tsv(); sys.exit()
names = ["none"] + [r[0] for r in ROWS] if a == ["all"] else a
bad = [n for n in names if not one(n)]; print(f"{len(names) - len(bad)} of {len(names)} as wanted; not: {bad}"); sys.exit(bool(bad) or not names)
