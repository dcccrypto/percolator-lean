#!/usr/bin/env python3
"""Mutants of OpeningStake: each takes one guard away, and a NAMED row of opening-stake-end.ts or litesvm/openingstake.ts must fail.
Usage, in companions/ of a throwaway copy (it edits the source and puts it back): opening-stake-mutants.py NAME ..|all|list. Env: CORE_SO, S (lean-svm's .lake/build), LEAN_PATH. Builds are not certified.
PROVE=1 also builds the proof on each mutant and says whether it still passes."""
import hashlib, os, subprocess, sys
F, END, OWN = "Companions/OpeningStake.lean", "end", "own"
def gone(line): return [(line, "")]
P = "  check "
M = [  # name, [(old, new)], suite, row that must fail, what a missing guard allows
 ("os_program", gone(P + "(← same (.owner risk) (Record.q.controller lock)) OErr.locked\n"), END, "FALSE.ask.a-pool-of-another-program", "any program's account says that the notice has run out"),
 ("os_size", gone(P + "((← size risk) == RiskController.CfgOff.size) OErr.locked\n"), END, "FALSE.ask.a-pool-too-long", "another kind of account of the controller counts as a pool"),
 ("os_marker", gone(P + "((← tag risk RiskController.CfgOff.magic) == MAGIC_RCFG) OErr.locked\n"), END, "FALSE.ask.a-pool-without-the-word-in-front", "the same"),
 ("os_core", gone(P + "(← same (.field risk RiskController.CfgOff.percProg) (Record.q.core lock)) OErr.locked\n"), END, "FALSE.ask.a-pool-for-another-core", "a pool that was made for a false market at the same address, before the real one"),
 ("os_dex", gone(P + "(← same (.field risk RiskController.CfgOff.dex) (Record.q.dex lock)) OErr.locked\n"), END, "FALSE.ask.a-pool-of-another-dex", "the pool of an earlier market at the address, with the same number in another dex (pre-read, finding 1)"),
 ("os_open_late", gone("    notYet mkt\n"), OWN, "OS7.no-lock-for-a-market-that-is-there", "a stake goes into an older market, whose pool can never have a notice (pre-read, finding 2)"),
 ("os_open_dex", gone("    check ((← Percolator.Rec.Dex.q.closed dex) != 0) OErr.notUsers\n"), OWN, "OS7.not-in-an-open-dex", "a stake goes into a market where the controller makes no pool of a user"),
 ("os_fee", gone("    check ((← Percolator.Rec.Market.q.mmBps mkt) + 2 * (← Percolator.Rec.Market.q.tradeFeeBps mkt) < (← Percolator.Rec.Market.q.imBps mkt)) OErr.notUsers\n"), END, "FEE.500.no-lock", "a stake goes into a market whose fee leaves no room for a pool (pre-read 3, finding 1)"),
 ("os_fee_edge", [("tradeFeeBps mkt) < (← Percolator.Rec.Market.q.imBps mkt)", "tradeFeeBps mkt) <= (← Percolator.Rec.Market.q.imBps mkt)")], END, "FEE.500.no-lock", "the same, one step off"),
 ("os_lock_dex", gone("    check (← same (Percolator.Rec.Market.q.dex mkt) (.account dex)) OErr.wrongMarket\n"), OWN, "OS7.not-another-dex", "the closed dex is not the market's"),
 ("os_ask_dex", [("    check (← same (Percolator.Rec.Market.q.dex mkt) (Record.q.dex lock)) OErr.wrongMarket\n    check ((← Record.q.amount lock) != 0) OErr.notUsed\n    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool\n    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt\n    free lock mkt risk clock\n    return { shares := ← Receipt", "    check ((← Record.q.amount lock) != 0) OErr.notUsed\n    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool\n    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt\n    free lock mkt risk clock\n    return { shares := ← Receipt")], OWN, "OS4.ask.the-same-number-in-another-dex", "another market frees the stake"),
 ("os_take_dex", [("    check (← same (Percolator.Rec.Market.q.dex mkt) (Record.q.dex lock)) OErr.wrongMarket\n    check ((← Record.q.amount lock) != 0) OErr.notUsed\n    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool\n    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt\n    free lock mkt risk clock\n    return { shares := ← arg", "    check ((← Record.q.amount lock) != 0) OErr.notUsed\n    check (← same (Record.q.pool lock) (.account pool)) OErr.wrongPool\n    check (← same (Record.q.receipt lock) (.account receipt)) OErr.wrongReceipt\n    free lock mkt risk clock\n    return { shares := ← arg")], OWN, "OS4.take.the-same-number-in-another-dex", "another market frees the stake"),
 ("os_market", gone(P + "(← same (.field risk RiskController.CfgOff.market) (.account mkt)) OErr.locked\n"), END, "FALSE.ask.a-pool-for-another-market", "the end of another market frees this stake"),
 ("os_number", gone(P + "((← word risk RiskController.CfgOff.marketId) == (← Record.q.marketId lock)) OErr.locked\n"), END, "FALSE.ask.a-pool-for-an-earlier-market-at-the-address", "the end of an earlier market at the address"),
 ("os_bit", gone(P + "(LOCK_BIT <= (← byte risk RiskController.CfgOff.attMaxTier)) OErr.locked\n"), END, "FALSE.ask.a-pool-not-born-locked", "an end that somebody wrote as a report key before the update"),
 ("os_mark_a", gone(P + "((← word risk RiskController.LockOff.markA) == LOCK_A) OErr.locked\n"), END, "FALSE.ask.a-pool-the-first-half-of-the-mark", "less than the controller itself asks"),
 ("os_mark_b", gone(P + "((← word risk RiskController.LockOff.markB) == LOCK_B) OErr.locked\n"), END, "FALSE.ask.a-pool-the-second-half", "the same"),
 ("os_clock", gone(P + "(← keyEqConst (.account clock) CLOCK) OErr.wrongClock\n"), END, "FALSE.another-clock", "a clock of the creator's own"),
 ("os_end", gone(P + "(last <= (← word clock 32)) OErr.locked\n"), END, "NOTICE.not-at-once", "the stake leaves on the day of the notice"),
 ("os_long", gone(P + "((← word risk RiskController.CfgOff.rcLong) == 0) OErr.holders\n"), END, "FALSE.ask.a-pool-with-a-long-open", "the stake leaves over the heads of the longs"),
 ("os_short", gone(P + "((← word risk RiskController.CfgOff.rcShort) == 0) OErr.holders\n"), END, "NOTICE.not-while-the-other-side-holds", "the same for the shorts"),
 ("os_resolved_only", [("(Query.pure ()) (poolEnd lock mkt risk clock)", "(Query.pure ()) (check false OErr.locked)")], END, "HELD.the-stake-comes-out-all-the-same", "the rule of #126: a stranger holds the stake"),
 ("os_ask_free", [("    free lock mkt risk clock\n    return { shares := ← Receipt.q.shares receipt }", "    return { shares := ← Receipt.q.shares receipt }")], END, "NOTICE.not-before-one", "he asks on the first day"),
 ("os_take_free", [("    free lock mkt risk clock\n    return { shares := ← arg 1, least", "    return { shares := ← arg 1, least")], OWN, "OS2.active.take", "he takes while the market runs, if he could ask"),
 ("os_users_only", gone("    check ((← Percolator.Rec.Market.q.maxMoveBps mkt) == USER_MOVE_BPS) OErr.notUsers\n"), OWN, "OS7.not-on-a-market-without-a-notice", "a stake goes into a market that has no notice"),
 ("os_controller", [("controller := ← readKey controller }", "controller := ← readKey mkt }")], END, "NOTICE.then-he-asks", "the record names another program, and the notice never counts"),
]
REAL = [("FALSE.ask.a-pool-with-a", "1408"), ("FALSE.another-clock", "1409"), ("FALSE.", "1400"), ("NOTICE.not-while", "1408"), ("NOTICE.not-", "1400"), ("NOTICE.then", "lands"), ("HELD.", "all of it"), ("OS2.", "1400"), ("OS4.", "1402"), ("FEE.", "1410"), ("OS7.no-lock", "1411"), ("OS7.not-another-dex", "1402"), ("OS7.", "1410")]  # what the real program answers in the named row
S = os.environ.get("S", ""); here = os.getcwd()
def one(name, subs, suite, row, allows):
    src = open(F).read(); new = src
    for a, b in subs:
        if new.count(a) != 1: print(f"BAD {name}: the text occurs {new.count(a)} times: {a[:60]!r}"); return False
        new = new.replace(a, b)
    out = f"/tmp/mutant-{name}.so"; line = src[:src.index(subs[0][0])].count("\n") + 1; proof = ""
    try:
        open(F, "w").write(new)
        for cmd in (["lake", "build", "Companions.OpeningStake"], [S + "/bin/lean-svm", "build", "Companions.OpeningStake", "Companions.OpeningStake.entrypoint", "-o", out]):
            r = subprocess.run(cmd, capture_output=True, text=True)
            if r.returncode: print(f"BAD {name}: does not build\n" + (r.stdout + r.stderr)[-1500:]); return False
        if os.environ.get("PROVE") == "1": proof = "; the proof " + ("STILL PASSES" if subprocess.run(["lake", "build", "Companions.OpeningStakeVerify"], capture_output=True).returncode == 0 else "fails")
    finally: open(F, "w").write(src)
    cmd = ["e2e/rw/run.sh", "opening-stake-end"] if suite == END else ["node_modules/.bin/tsx", "e2e/litesvm/openingstake.ts"]
    r = subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, "OPENING_STAKE_SO": out, "VERBOSE": "1"})
    fails = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]; hit = [l for l in fails if l.startswith("FAIL " + row)]
    print("sha256", hashlib.sha256(open(out, "rb").read()).hexdigest(), out)
    print(f"{'killed' if hit else 'SURVIVED'}: {name} at {F}:{line} by {row}, the real program answers {next(c for r_, c in REAL if row.startswith(r_))}; mutant: {hit[0][len('FAIL ' + row):].strip(' :')[:160] if hit else (r.stdout + r.stderr)[-400:]!r}; {len(fails)} rows failed{proof}; allows: {allows}", flush=True)
    return bool(hit)
if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["list"]: print(" ".join(m[0] for m in M)); sys.exit()
    print("sources of", subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()); subprocess.run(["sha256sum", "e2e/rw/opening-stake-end.ts", "e2e/litesvm/openingstake.ts", F, os.environ["CORE_SO"]])
    sys.exit(0 if all([one(*m) for m in M if a == ["all"] or m[0] in a]) else 1)
