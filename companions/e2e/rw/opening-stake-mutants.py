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
 *[(n, [(a, b)], END, f"TERMS.{row}.no-lock", "a stake goes into a market where the controller makes no pool, so no notice comes (pre-reads 3 and 4)") for n, a, b, row in [
  ("os_fee", "  check (mm + 2 * (← Percolator.Rec.Market.q.tradeFeeBps mkt) < im) OErr.notUsers\n", "", "tradeFeeBps-500"),
  ("os_fee_edge", "tradeFeeBps mkt) < im)", "tradeFeeBps mkt) <= im)", "tradeFeeBps-500"),
  ("os_im", "  check (USER_MIN_IM_BPS <= im) OErr.notUsers\n", "", "imBps-1999"),
  ("os_mm_low", "  check (USER_MIN_MM_BPS <= mm) OErr.notUsers\n", "", "mmBps-999"),
  ("os_mm_high", "  check (mm <= USER_MAX_MM_BPS) OErr.notUsers\n", "", "mmBps-1001"),
  ("os_stale_low", "  check (USER_MIN_STALE <= (← Percolator.Rec.Market.q.maxStaleness mkt)) OErr.notUsers\n", "", "maxStaleness-1499"),
  ("os_stale_high", "  check ((← Percolator.Rec.Market.q.maxStaleness mkt) <= USER_MAX_STALE) OErr.notUsers\n", "", "maxStaleness-9001"),
  ("os_liq", "  check ((← Percolator.Rec.Market.q.liqFeeBps mkt) <= USER_MAX_LIQ_FEE) OErr.notUsers\n", "", "liqFeeBps-101"),
  ("os_min_mm", "  check ((← Percolator.Rec.Market.q.minMm mkt) <= USER_MAX_MIN_MM) OErr.notUsers\n", "", "minMm-1001"),
  ("os_fund_limit", "((f >>> 32) &&& 0xFFFF) <= USER_MAX_FUND_8H && ", "", "fundingCfg-limit"),
  ("os_fund_base", "(f &&& 0xFFFF) == 0 && ", "", "fundingCfg-base"),
  ("os_fund_stays", "f >>> 48 >= 1 && ", "", "fundingCfg-stays"),
  ("os_fund_late", " && f >>> 48 <= USER_MAX_FADE", "", "fundingCfg-late")]],
 ("os_signed", [("(creator, { signer := true }), (receipt, { writable := true, minSize := Receipt.size })", "(creator, {}), (receipt, { writable := true, minSize := Receipt.size })")], END, "FALSE.without-his-signature", "a stranger starts the creator's request: the stake can gain no more, and `lockedStake` answers 0"),
 ("os_once", gone("    check ((← Record.q.amount lock) == 0) OErr.usedBefore\n"), OWN, "OS2.not-with-another-receipt", "a second deposit overwrites the record, and the first receipt is lost to him"),
 ("os_resolved", [("== STATUS_RESOLVED) (Query.pure ())", "== STATUS_RESOLVED) (check false OErr.locked)")], END, "RESOLVED.asks", "the price has died, and the stake stays in without a notice"),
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
 ("os_short", gone(P + "((← word risk RiskController.CfgOff.rcShort) == 0) OErr.holders\n"), END, "FALSE.ask.a-pool-with-a-short-open", "the same for the shorts"),
 ("os_legs", gone(P + "((← Percolator.Rec.Market.q.activeLegs mkt) == 0) OErr.holders\n"), END, "OWES.not-while-the-pool-owes", "in a wind-down the stake leaves before the buffer has paid what the pool owes the winners (council r1, F1)"),
 ("os_take_legs", gone(P + "((← Percolator.Rec.Market.q.activeLegs mkt) == 0) OErr.holders\n"), END, "DOWN.take-refused-by-core-s-count-alone", "the same guard, seen from `Take`: it pays while Core counts a position"),
 ("os_resolved_only", [("(Query.pure ()) (poolEnd lock mkt risk clock)", "(Query.pure ()) (check false OErr.locked)")], END, "HELD.the-stake-comes-out-all-the-same", "the rule of #126: a stranger holds the stake"),
 ("os_ask_free", [("    free lock mkt risk clock\n    return { shares := ← Receipt.q.shares receipt }", "    return { shares := ← Receipt.q.shares receipt }")], END, "NOTICE.not-before-one", "he asks on the first day"),
 ("os_take_free", [("    free lock mkt risk clock\n    return { shares := ← arg 1, least", "    return { shares := ← arg 1, least")], OWN, "OS2.active.take", "he takes while the market runs, if he could ask"),
 ("os_users_only", gone("  check ((← Percolator.Rec.Market.q.maxMoveBps mkt) == USER_MOVE_BPS) OErr.notUsers\n"), OWN, "OS7.not-on-a-market-without-a-notice", "a stake goes into a market that has no notice"),
 ("os_controller", [("controller := ← readKey controller }", "controller := ← readKey mkt }")], END, "NOTICE.then-he-asks", "the record names another program, and the notice never counts"),
]
REAL = [("OWES.", "1408"), ("DOWN.", "1408"), ("FALSE.without", "MissingRequiredSignature"), ("RESOLVED.", "lands"), ("OS2.not-with", "1405"), ("FALSE.ask.a-pool-with-a", "1408"), ("FALSE.another-clock", "1409"), ("FALSE.", "1400"), ("NOTICE.not-while", "1408"), ("NOTICE.not-", "1400"), ("NOTICE.then", "lands"), ("HELD.", "all of it"), ("OS2.", "1400"), ("OS4.", "1402"), ("TERMS.", "1410"), ("OS7.no-lock", "1411"), ("OS7.not-another-dex", "1402"), ("OS7.", "1410")]  # what the real program answers in the named row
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
