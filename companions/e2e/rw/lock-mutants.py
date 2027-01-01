#!/usr/bin/env python3
"""Mutants of the creator's lock and of the terms of a user's market: each takes one guard away, and a NAMED row of creator-lock.ts, creator-lock-ways.ts or creator-lock-old.ts must fail.
Usage, in companions/ of a throwaway copy (it edits the sources and puts them back): lock-mutants.py NAME ..|all|list. Env as for run.sh, and S (lean-svm's .lake/build), LEAN_PATH. Builds are not certified."""
import os, re, shutil, subprocess, sys
C = "Companions/"; R, K, O, F = C + "RiskController.lean", C + "PoolLock.lean", C + "PoolOrders.lean", C + "FeedRelay.lean"
LOCK, WAYS, OLD = "creator-lock", "creator-lock-ways", "creator-lock-old"
PROOF = "proof"  # no row can see it: the theorem named must fail instead
GATE = "  lockGate cData -- first of all, for both ways out of the pool below\n"
OPEN = "  openEnded cData (← loadU64 sim Sim.opening) -- from a locked pool's end on nothing opens; right after `pfgRec`, so that nothing stands between the two\n"
M = [  # name, file, [(old, new)], suite, parts, row that must fail, what the real program answers, what a missing guard allows
 ("lk_withdraw", R, [(GATE, "")], LOCK, "BIRTH", "BIRTH.nothing-leaves-an-empty-market", "1056", "the creator takes the money out while the market runs"),
 ("lk_deleted_market", R, [(GATE, ""), ("    -- before the Core call, so a refusal moves nothing\n", "    lockGate cData\n")], LOCK, "DOOR", "DOOR.the-first-attack", "1056", "the creator ends and deletes the market, and takes the money out"),
 ("lk_open_after_end", R, [(OPEN, "")], LOCK, "OPEN", "OPEN.a-new-position", "1057", "somebody keeps opening, and the pool is never empty"),
 ("lk_notice_anybody", R, [("  let _ ← canonBump TAG_CFG (cData + CfgOff.market) (AccountView.keyPtr creator) progId (AccountView.keyPtr rcfg) RErr.unauthorized\n  let (_, ts)", "  let (_, ts)")], LOCK, "NOTICE", "NOTICE.a-stranger-cannot", "1028", "a stranger ends any market in 7 days"),
 ("lk_notice_unsigned", R, [("  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature\n", "")], LOCK, "NOTICE", "NOTICE.not-without-a-signature", "MissingRequiredSignature", "the same, with the creator's address and no signature"),
 ("lk_notice_twice", K, [("  SolanaM.require ((← loadU64 cData LockOff.end_) == NEVER) LkErr.noNotice\n", "")], LOCK, "NOTICE", "NOTICE.once", "1058", "the end moves after it was announced"),
 ("lk_notice_no_lock", K, [("  SolanaM.require ((← bornLocked cData) == 1) LkErr.noNotice\n", ""), ("  SolanaM.require ((← loadU64 cData LockOff.end_) == NEVER) LkErr.noNotice\n", "")], LOCK, "PYTH", "PYTH.notice", "1058", "notice writes into the report key of a pool without a lock"),
 ("lk_six_days", K, [("def NOTICE_SECS : UInt64 := 604800", "def NOTICE_SECS : UInt64 := 518400")], LOCK, "NOTICE", "NOTICE.seven-days-of-the-chain", "604800", "the end comes a day early"),
 ("lk_not_born", R, [("  initLock mData cData\n", "")], LOCK, "BIRTH", "BIRTH.locked-for-ever", "a lock", "new pools have no lock"),
 ("lk_report_key", R, [("  SolanaM.require ((← bornLocked cData) == 0) RErr.unauthorized -- a locked pool has no report key\n", "")], LOCK, "BIRTH", "BIRTH.the-lock-is-no-key", "1028", "the 32 bytes of the lock count as a key"),
 ("lk_false_lock", R, [("  SolanaM.require ((← lockMark key) == 0) RErr.badParams\n", "")], LOCK, "PYTH", "PYTH.a-key-that-looks-like-a-lock", "1023", "a pool on a public feed shows a lock that it does not have"),
 ("lk_due_far", O, [("  if (← markBehind (← loadU64 mData MktOff.markPrice) (← loadU64 c 56) (← loadU64 c 64)) == 1 then return 0\n  return 1\n\n/-- The price for such a seat", "  return 1\n\n/-- The price for such a seat")], LOCK, "FAR", "FAR.a-dip-takes-nothing", "nothing", "after the end a short dip closes every healthy seat at its bottom"),
 ("lk_due_fee", O, [("let px ← if due == 1 then duePx mData (c + 56) can qty (!long) else underPx mData (c + 56) can qty (!long)", "let px ← underPx mData (c + 56) can qty (!long)")], LOCK, "CLOSE", "CLOSE.at-the-mark.the-price-and-no-fee-for-a-liquidation", "no fee", "whoever is still in at the end pays the fee of a liquidation"),
 ("lk_due_never", O, [("  storeU64 c 72 (← endStage (AccountView.dataPtr rcfg) ts)\n", "  storeU64 c 72 0\n")], LOCK, "CLOSE", "CLOSE.at-the-mark.both-flat", "both flat", "a dollar on each side holds the pool for ever"),
 ("lc_never", O, [("  if stage == 2 then return 1\n", "")], LOCK, "LAST", "LAST.a-day-after.all-closed", "all closed", "a day after the end the source's distance still decides"),
 ("lc_early", O, [("def LAST_CALL : UInt64 := 86400", "def LAST_CALL : UInt64 := 86399")], LOCK, "LAST", "LAST.a-second-before.nobody", "nobody", "the last day begins before its time"),
 ("lc_price", O, [("  let most ← lowerOf gap (← perOne can qty)\n", "  let most ← perOne can qty\n")], LOCK, "LAST", "LAST.source--5000", "at most 1 %", "a source far from the mark takes what it says, up to all that a seat has"),
 ("lc_share", O, [("  if (← loadU64 c 72) == 2 then return POOL_SHARE\n", "")], LOCK, "WIDE", "WIDE.nobody-is-left", "nobody", "two seats that are worth as much as the pool stay"),
 ("lk_no_close", R, [("  if ((← loadU64 sim Sim.opening) ||| (← loadU64 sim Sim.unc)) == 0 then\n", "  openEnded cData 1\n  if ((← loadU64 sim Sim.opening) ||| (← loadU64 sim Sim.unc)) == 0 then\n")], LOCK, "OPEN", "OPEN.a-part-closes", "lands", "after the end nobody can close"),
 ("lk_half_mark", K, [("  if (← loadU64 key 24) != LOCK_B then return 0\n", "")], LOCK, "PYTH", "PYTH.one-bit-less-is-a-key", "landed", "a key that only begins like the lock counts as one"),
 ("lk_mark_alone", K, [("  if (← loadU8 cData CfgOff.attMaxTier) < LOCK_BIT then return 0\n", "")], OLD, "MARK", "MARK.its-owner-takes-money-out-after-every-step", "lands", "whoever made a pool before step 5 has written the lock himself: somebody's money stays in for good"),
 ("lk_mark_alone_end", K, [("  if (← loadU8 cData CfgOff.attMaxTier) < LOCK_BIT then return 0\n", "")], OLD, "PLANTED", "PLANTED.nobody-closes-a-healthy-seat", "left alone", "a stranger closes healthy seats at an end that nobody announced"),
 ("lk_no_bit", K, [("  storeU8 cData CfgOff.attMaxTier ((← loadU8 cData CfgOff.attMaxTier) ||| LOCK_BIT)\n", "")], LOCK, "BIRTH", "BIRTH.locked-for-ever", "a lock", "new pools have no lock"),
 ("up_two_keys", R, [("  requireKeyEq lpAuth (AccountView.keyPtr payer) RErr.unauthorized\n", "")], WAYS, "KEYS", "KEYS.a-second-key-for-the-money-is-refused", "1028", "a lost key locks another owner's money for ever"),
 ("up_terms", R, [("  FeedRelay.checkUserTerms mData\n", "")], WAYS, "ORDER", "ORDER.no-pool-on-a-base-rate", "982", "a pool is locked on a market whose terms drain it, if the relay is upgraded second"),
 ("fr_terms", F, [("  checkUserTerms mData\n", "")], WAYS, "FUNDING", "FUNDING.a-base-rate-is-refused", "982", "any terms"),
 ("fr_base", F, [("(f &&& 0xFFFF) == 0 && fade >= 1", "fade >= 1")], WAYS, "FUNDING", "FUNDING.a-base-rate-is-refused", "982", "funding drains the pool while the price stands still"),
 ("fr_stays", F, [("fade >= 1 && fade <= USER_MAX_FADE", "fade <= USER_MAX_FADE")], WAYS, "FUNDING", "FUNDING.one-that-never-fades-is-refused", "982", "funding that a few trades have set goes on for ever"),
 ("fr_fades_late", F, [("fade >= 1 && fade <= USER_MAX_FADE", "fade >= 1")], WAYS, "FUNDING", "FUNDING.one-that-fades-late-is-refused", "982", "the same for days"),
 ("fr_least_margin", F, [("  SolanaM.require ((← loadU64 mData MktOff.minMm) <= USER_MAX_MIN_MM) RErr.userTerms\n", "")], WAYS, "FUNDING", "FUNDING.a-large-least-margin-is-refused", "982", "the last seats of a small pool cannot be closed"),
 ("fr_liq_fee", F, [("  checkUserLiqFee mData\n", "")], WAYS, "FUNDING", "FUNDING.a-liquidation-fee-over-1-percent-is-refused", "982", "op 22 takes nine tenths of a seat's money for the creator's pool"),
 ("up_liq_fee", F, [("  checkUserLiqFee mData\n", "")], WAYS, "ORDER", "ORDER.no-pool-on-a-high-liquidation-fee", "982", "the same on a market that an older relay took"),
 ("fr_mm", F, [("  checkUserMm mData\n", "")], WAYS, "FUNDING", "FUNDING.a-least-margin-over-10-percent-is-refused", "982", "one price far from the mark takes half of a seat's position"),
 ("up_mm", F, [("  checkUserMm mData\n", "")], WAYS, "ORDER", "ORDER.no-pool-on-a-high-least-margin", "982", "the same on a market that an older relay took"),
 ("up_margin", F, [("  SolanaM.require (userTermsU (← loadU64 mData MktOff.maxMoveBps) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.mmBps)\n    (← loadU64 mData MktOff.maxStaleness) (← loadU64 mData MktOff.fundingCfg)) RErr.userTerms\n", "")], WAYS, "ORDER", "ORDER.no-pool-on-a-thin-margin", "982", "a pool on a market with any opening margin, step or staleness"),
 ("lk_end_at_once", K, [("  if ts < e then return 0\n", "")], LOCK, "NOTICE", "NOTICE.flat-but-too-early", "1056", "the money leaves in the moment of the notice"),
 ("lk_all_born", K, [("  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return ()\n  storeU8", "  storeU8")], LOCK, "PYTH", "PYTH.a-key-and-no-lock", "no lock", "a pool on a public feed is locked too"),
 ("lk_cap_with_bit", R, [("def capOfByte (b : UInt8) : UInt64 := b.toUInt64 &&& 3", "def capOfByte (b : UInt8) : UInt64 := b.toUInt64")], PROOF, "", "cap_kept", "the proof", "the bit counts as part of the cap; no row can see it, for the cap counts only with a report and a locked pool has none"),
 ("fr_limit", F, [("def USER_MAX_FUND_8H  : UInt64 := 5 ", "def USER_MAX_FUND_8H  : UInt64 := 100 "), ("((f >>> 32) &&& 0xFFFF).toNat ≤ 5 := by", "((f >>> 32) &&& 0xFFFF).toNat ≤ 100 := by")], WAYS, "FUNDING", "FUNDING.a-limit-over-5-is-refused", "982", "twenty times the funding"),
]
S = os.environ.get("S", "")
def one(name, f, subs, suite, parts, row, code, allows):
    src = open(f).read(); new = src
    for a, b in subs:
        if new.count(a) != 1: print(f"BAD {name}: the text occurs {new.count(a)} times: {a[:60]!r}"); return False
        new = new.replace(a, b)
    out = f"/tmp/mutant-{name}"; shutil.rmtree(out, ignore_errors=True); shutil.copytree("build", out); line = src[:src.index(subs[0][0])].count("\n") + 1
    try:
        open(f, "w").write(new)
        if suite == PROOF:
            v = C + "PoolLockVerify.lean"; text = open(v).read().split("\n"); a = next(i for i, l in enumerate(text) if l.startswith(f"theorem {row} ")) + 1; b = next(i for i in range(a, len(text)) if not text[i]) + 1
            r = subprocess.run(["lake", "build", "Companions.PoolLockVerify"], capture_output=True, text=True); bad = [int(x) for x in re.findall(r"error: \S*PoolLockVerify\.lean:(\d+):", r.stdout + r.stderr)]; hit = [x for x in bad if a <= x <= b]
            print("sha256 " + subprocess.run(["sha256sum", v, f], capture_output=True, text=True).stdout.replace("\n", "  "))
            print(f"{'killed' if hit else 'SURVIVED'}: {name} at {f}:{line} by the proof of {row}, the real program answers {code}; mutant: {'the proof fails at line ' + str(hit[0]) if hit else (r.stdout + r.stderr)[-400:]!r}; {len(set(bad))} proofs failed; allows: {allows}", flush=True); return bool(hit)
        for mod, so in (("PoolOrders", "risk_controller"), ("FeedRelay", "feed_relay")):
            if mod == "FeedRelay" and f != F: continue
            for cmd in (["lake", "build", f"Companions.{mod}"], [S + "/bin/lean-svm", "build", f"Companions.{mod}", f"Companions.{mod}.entrypoint", "-o", f"{out}/{so}.so"]):
                r = subprocess.run(cmd, capture_output=True, text=True)
                if r.returncode: print(f"BAD {name}: does not build\n" + (r.stdout + r.stderr)[-1500:]); return False
    finally: open(f, "w").write(src)
    r = subprocess.run(["e2e/rw/creator-lock-old.sh"] if suite == OLD else ["e2e/rw/run.sh", suite], capture_output=True, text=True, env={**os.environ, "NEW_OURS": out, "OURS_DIR": out, "RISK_SO": out + "/risk_controller.so", "PARTS": parts, "VERBOSE": "1"})
    fails = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]; hit = [l for l in fails if l.startswith("FAIL " + row)]
    print("sha256 " + subprocess.run(["sha256sum", out + "/risk_controller.so", out + "/feed_relay.so"], capture_output=True, text=True).stdout.replace("\n", "  "))
    print(f"{'killed' if hit else 'SURVIVED'}: {name} at {f}:{line} by {row}, the real program answers {code}; mutant: {hit[0][len('FAIL ' + row):].strip(' :') if hit else (r.stdout + r.stderr)[-400:]!r}; {len(fails)} rows failed; allows: {allows}", flush=True); return bool(hit)
def control():
    """the build that no mutant has touched, made the same way (not certified): every suite that a mutant meets has to be green on it"""
    out, good = os.path.abspath("build"), True; print("sha256 " + subprocess.run(["sha256sum", out + "/risk_controller.so", out + "/feed_relay.so"], capture_output=True, text=True).stdout.replace("\n", "  "))
    for suite in sorted({m[3] for m in M} - {PROOF}):
        parts = ",".join(sorted({p for m in M if m[3] == suite for p in m[4].split(",") if p})); r = subprocess.run(["e2e/rw/creator-lock-old.sh"] if suite == OLD else ["e2e/rw/run.sh", suite], capture_output=True, text=True, env={**os.environ, "NEW_OURS": out, "OURS_DIR": out, "RISK_SO": out + "/risk_controller.so", "PARTS": parts, "VERBOSE": "1"})
        n, bad = (sum(l.startswith(w) for l in r.stdout.splitlines()) for w in ("ok ", "FAIL")); good &= bad == 0 and n > 0 and r.returncode == 0; print(f"control: {suite} {parts} on the unmutated build: {n} ok, {bad} failed, exit {r.returncode}", flush=True)
    return good
if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["control"]: sys.exit(0 if control() else 1)
    if a == ["list"]: print(" ".join(m[0] for m in M)); sys.exit()
    if a == ["tsv"]: print("mutant\tfile:line\tkilling row\texpected code"); [print(f"{m[0]}\t{m[1]}:{open(m[1]).read().split(m[2][0][0])[0].count(chr(10)) + 1}\t{m[5]}\t{m[6]}") for m in M]; sys.exit()
    sys.exit(0 if all([one(*m) for m in M if a == ["all"] or m[0] in a]) else 1)
