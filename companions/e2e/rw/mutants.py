#!/usr/bin/env python3
"""Mutants of RiskController and LongTailVault against the suites of this folder: each removes (or widens) one guard, and a NAMED row must
fail. Builds are uncertified and local only; nothing is written outside OUT_DIR (run.sh bundles into e2e/rw and removes it).
Usage: mutants.py OUT_DIR [NAME ...]        all mutants, or the named ones; `control` = the unmodified programs built the same way,
                                           `published` = the published ELFs
       mutants.py OUT_DIR --table TSV       write the table from the results in OUT_DIR
Env: PIN_TREE (the Core tree the companions build against), CORE_SO, ELFS (published add-on ELFs), JOBS (default 2, ~2 GB each)."""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); COMP = os.path.dirname(os.path.dirname(HERE))
R, V = "RiskController", "LongTailVault"
SUITES = {R: ["risk-main", "risk-exits", "risk-attacks", "risk-init-auth", "addon-392-risk"], V: ["ltv-main", "addon-392-ltv"]}
SO = {R: ("RISK_SO", "risk_controller"), V: ("LTV_SO", "long_tail_vault")}
NOTHING = "  pure ()\n"
M = []  # (name, program, old, new, rows expected to fail (prefixes), code the real program answers, what a missing guard allows)
def m(*a): M.append(a)
def drop(line): return (line + "\n", "")

# ---- RiskController ----
m("rc_report_key", R, *drop("  requireKeyEq (AccountView.keyPtr key) (cData + CfgOff.riskKey) RErr.unauthorized"), ["L0.report-needs-risk-key"], "1028", "anybody sends the risk report: capacity and leverage of any pool")
m("rc_dials_key", R, *drop("  requireKeyEq (AccountView.keyPtr auth) (cData + CfgOff.riskAuth) RErr.unauthorized"), ["D2.dials-need-risk-authority"], "1028", "anybody sets lambda, tiers and stress pad of a pool")
m("rc_lpwd_key", R, *drop("  requireKeyEq (AccountView.keyPtr lpAuth) (cData + CfgOff.lpAuth) RErr.unauthorized"), ["W0.withdraw-needs-lp-authority", "CM1.needs-the-authority"], "1028", "any signer withdraws the pool's money to his own token account")
m("rc_lpwd_signer", R, *drop("  SolanaM.require (← AccountView.isSigner lpAuth) Err.missingRequiredSignature"), ["SUB9.lpwd-unsigned"], "MissingRequiredSignature", "anybody names the LP authority without his signature and withdraws the pool")
m("rc_init_authority", R, *drop("  recAuthority n isRecip rcPda mkt payer"), ["W1.stranger-refused", "W2.admin-not-recipient-refused", "Z1.zero-recipient-stranger"], "1039", "anybody binds a controller (and its dials) to somebody else's market")
m("rc_core_key", R, "  checkCfg rcfg progId\n  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData\n  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData\n  let cData := AccountView.dataPtr rcfg\n  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch\n",
  "  checkCfg rcfg progId\n  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData\n  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData\n  let cData := AccountView.dataPtr rcfg\n", ["SUB1.fake-core"], "1020", "Trade calls a program of the trader's choice WITH the pool's signature: it can then empty the pool in Core")
m("rc_mkt_key", R, *drop("  requireKeyEq (AccountView.keyPtr mkt) (cData + CfgOff.market) RErr.bindMismatch"), ["SUB1.trade-market", "SUB6.sync-other-market", "Y2.cfg-market-binding"], "1021", "a pool is run on the numbers of another market")
m("rc_lp_key", R, *drop("  requireKeyEq (AccountView.keyPtr book) (cData + off) RErr.bindMismatch"), ["SUB1.trade-lp", "SUB7.lpwd"], "1021", "gates are computed on a portfolio that is not the pool's")
m("rc_sync_pfl", R, *drop("  requireKeyEq (rData + RecOff.pfl) (AccountView.keyPtr takerPfl) RErr.recMismatch"), ["SUB6.sync-other-portfolio"], "1032", "anybody syncs a holder's record against an empty portfolio: the pool unlocks while he is in")
m("rc_trade_rec_pfl", R, *drop("  requireKeyEq (rData + RecOff.pfl) pflKey RErr.recMismatch"), ["RC2.foreign-record-refused"], "1032", "a trader uses another's record: exits at the mark without spread or gates")
m("rc_lock_1036", R, "    SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← loadU8 mData MktOff.status))\n      RErr.recordsOpen\n    let lpData", "    let lpData", ["W1.records-open", "OBA1.locked", "OBV1.active-refuses", "RC7.stale-record-locks-withdraw"], "1036", "the LP takes money out while holders are in")
m("rc_lpwd_cover", R, *drop("    SolanaM.require (← lpCovers cData mData lpData mid lL lM rcLraw rcSraw) RErr.oiLock"), ["LPW3"], "1029", "the LP withdraws the margin of his own open position (LP withdraw limit, stress lock)")
m("rc_wgate", R, *drop("  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity"), ["X4.close-into-lp-past-N-refused", "X4b.handoff", "X6c.handoff", "WD2c.uncovered", "Z2b.handoff"], "1031", "a position opened elsewhere is pushed into the pool past its size limit")
m("rc_lplock_trade", R, *drop("  SolanaM.require (← lpCovers cData mData lpData mid laL laM rcL' rcS') RErr.lpLock"), ["WINL19.at-the-lock", "WINS19.at-the-lock"], "1035", "a fill the pool cannot margin on its stressed worst side lands")
m("rc_capacity", R, "SolanaM.require (n > 0 && users <= n) RErr.capacityFull", "pure ()", ["B1.capacity-full", "N0.over-capacity", "L1.report-cuts-capacity"], "1024", "one side grows past the size limit N = lambda*C/P")
m("rc_leverage", R, *drop("  SolanaM.require (eq >= req) RErr.leverage"), ["A2.leverage-cap-refuses", "B3.kinked-imr-refuses", "L2.report-caps-leverage"], "1025", "trader opens above the leverage in force, up to Core's own limit")
m("rc_spread", R, "let feeBps := (← loadU64 cData CfgOff.spreadBps) + ufFill", "let feeBps := ufFill", ["U1.util-fee-paid-to-lp", "OBF2.loops", "LOOP.taker-pays", "A1.limit-price"], "-", "fills without the spread: the pool pays Core's fee and earns nothing")
m("rc_reduce_only", R, "let qty := if ro && qtyIn > capT then capT else qtyIn", "let qty := qtyIn", ["RO4", "GRID"], "-", "a reduce-only order opens the other side")
m("rc_exit_quote", R, "let exitQuote := rValid && (rM >= tbR || burn <= rM)", "let exitQuote := rValid", ["EXQ4"], "-", "units the record does not cover leave at the mark: no spread, no margin")
m("rc_stress", R, "  if cur < seen then\n    storeU64 cData CfgOff.badDebtSlot", "  if cur < 0 then\n    storeU64 cData CfgOff.badDebtSlot", ["ST5.target-falls-at-once"], "-", "after bad debt leverage stays at the top tier (no stress window)")
m("rc_pad_lower", R, "    if pad < oldPad then\n      SolanaM.require (lpWdUnlocked (← loadU64 cData CfgOff.rcLong) (← loadU64 cData CfgOff.rcShort) (← loadU8 mData MktOff.status))\n        RErr.recordsOpen\n", "", ["OBD1.lowering-refused", "P3.lower-pad-while-records-open"], "1036", "the stress pad is lowered under open holders, who lose the band they were given")

# ---- LongTailVault ----
m("ltv_junior_key", V, "  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n  requireRcRecordsClosed", "  requireRcRecordsClosed", ["SB3.junior-owner-own-token"], "1044", "any signer takes the junior tranche to his own token account")
m("ltv_holder_owner", V, *drop("  requireKeyEq (hData + ShOff.owner) (AccountView.keyPtr owner) LErr.unauthorized"), ["SB4b"], "1044", "any signer redeems somebody's shares to his own token account")
m("ltv_holder_cfg", V, *drop("  requireKeyEq (hData + ShOff.cfg) (AccountView.keyPtr cfg) LErr.bindMismatch"), ["SB4c"], "1041", "shares of one vault are redeemed from another vault's money")
m("ltv_rcprog_key", V, *drop("  requireKeyEq (AccountView.keyPtr rcProg) (cData + CfgOff.rcProg) LErr.progMismatch"), ["SB1.fake-rc"], "1040", "a program of the caller's choice gets the vault's signature and can empty the LP through the real RC")
m("ltv_lp_auth", V, *drop("  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch"), ["PI12"], "1041", "a vault is made over an RC whose LP authority is a wallet: that wallet takes the depositors' money")
m("ltv_relay_guardian", V, *drop("  requireKeyEq (rData + Relay.guardian) (rt + RootOff.oracleGuardian) LErr.badGuardian"), ["PI1.foreign-guardian"], "1121", "the creator holds the price halt key (relay cfg check)")
m("ltv_root_auth", V, *drop("  requireUpgradeAuthority selfProg progData authority progId"), ["PI9.root-stranger"], "1059", "anybody writes a root that pins fake Core, RC and relay programs")
m("ltv_senior_creator", V, "  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed\n  -- and creator only, whatever the cfg says (PROD-017)\n  SolanaM.require isJr LErr.noExitLane\n", "", ["FL10.outsider-senior"], "1046", "outsiders' money enters a vault that is creator-only and has no exit for them")
m("ltv_records_junior", V, "  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n  let a ← loadU64 ix.ptr 8", "  let a ← loadU64 ix.ptr 8", ["LK12.winddown-is-not-final", "LK2.junior", "LO4.locked-while-records-open", "LK21.forced-record", "HO."], "1128", "the junior leaves while holders are in (vault side of the pool lock)")
m("ltv_junior_cover", V, *drop("  SolanaM.require (jrCoverOk j a need) LErr.juniorCover"), ["FL8.junior-one-atom-too-much", "LO11.junior-gets-nothing", "OP6.one-atom-too-much"], "1047", "the junior withdraws the floor under the seniors and the LP's margin (vault order)")
m("ltv_pay_min", V, "let pay := minU64 reqVal nowVal", "let pay := reqVal", ["LO10.exec-at-the-worse-value", "LO10b"], "-", "a redeemer is paid the old value after a loss: the loss moves to those who stay")
m("ltv_stale_price", V, *drop("      SolanaM.require (stale == 0) PErr.oracleStale"), ["OP9.old-price-junior", "OP10.old-price-senior-deposit"], "106", "junior withdraws and deposits are valued at a dead price")
m("ltv_unsettled", V, *drop("    SolanaM.require (bad == 0) PErr.stalePortfolioLeg"), ["LO2.unsettled-lp-is-not-priced", "OP8.unsettled"], "122", "money moves while the LP's loss is not booked: shares are mispriced")
m("ltv_cooldown", V, *drop("  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown"), ["FL16.cooldown"], "1049", "redeem in the same slot as the request: no notice period")

# ---- extras beyond the 35: requireFunded (an account without lamports is gone after the transaction) and the mint binding ----
m("rc_funded_cfg", R, "  requireFunded rcfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n", "  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n", ["G1.ghost-cfg"], "NotRentExempt", "a controller cfg that vanishes after the transaction, leaving its LP portfolio behind")
m("rc_funded_taker", R, "  requireFunded takerPfl\n  let takerBuys", "  let takerBuys", ["G5.trade-with-a-ghost"], "NotRentExempt", "a trade against a portfolio that vanishes after the transaction")
m("ltv_funded_cfg", V, "  requireFunded cfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0)", "  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0)", ["H3.ghost-cfg"], "NotRentExempt", "a vault that vanishes after the transaction")
m("ltv_funded_holder", V, *drop("  requireFunded holder"), ["H8.ghost-receipt"], "NotRentExempt", "a share receipt that vanishes: the deposit stays, the shares are lost")
m("ltv_mint_key", V, *drop("  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) LErr.bindMismatch"), ["SB1b.another-mint"], "1041", "a withdrawal names another mint than the Dex's")
m("ltv_records_exec", V, "  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n  let hData", "  let hData", ["LK4.senior", "LO6.senior-locked-too"], "1128", "senior money leaves through the vault while holders are in")

PIN = os.path.abspath(os.environ["PIN_TREE"]); SVM = PIN + "/.lake/packages/lean-svm/.lake/build"
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
LIBS = [f"{SVM}/lib/lean", f"{PIN}/.lake/build/lib/lean", f"{COMP}/.lake/build/lib/lean"]
def sh(cmd, **kw): return subprocess.run(cmd, env=dict(ENV, **kw), cwd=COMP, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
def source(prog): return open(f"{COMP}/Companions/{prog}.lean").read()
def where(prog, old, new):
    """file:line of the first line the mutant changes"""
    src = source(prog); i = src.index(old); k = 0
    while k < min(len(old), len(new)) and old[k] == new[k]: k += 1
    return f"Companions/{prog}.lean:{src[:i + k].count(chr(10)) + 1}"

def build(d, name, prog, text):
    mod = f"Mut{prog}"; path = ":".join([d] + LIBS); so = f"{d}/{name}.so"
    open(f"{d}/{mod}.lean", "w").write(text)
    r = sh(["lean", f"--root={d}", "-o", f"{d}/{mod}.olean", f"{d}/{mod}.lean"], LEAN_PATH=path)
    if r.returncode == 0: r = sh([f"{SVM}/bin/lean-svm", "build", mod, f"Companions.{prog}.entrypoint", "-o", so], LEAN_PATH=path)
    open(f"{d}/build.log", "w").write(r.stdout)
    for f in (f"{d}/{mod}.olean",):
        if os.path.exists(f): os.remove(f)
    return so if r.returncode == 0 and os.path.exists(so) else None

def suites(d, progs, elves):
    env = {"CORE_SO": os.environ["CORE_SO"], **elves}; fails, broken = {}, []
    for p in progs:
        for s in SUITES[p]:
            r = sh(["bash", f"{HERE}/run.sh", s], **env); open(f"{d}/{s}.log", "w").write(r.stdout)
            for n, detail in re.findall(r"^FAIL ([^:\n]+):?(.*)$", r.stdout, re.M): fails[f"{s}:{n}"] = detail.strip()[:200]
            if not re.search(rf"\d+ ok, \d+ failed", r.stdout): broken.append(s)
    return fails, broken

def one(out, name):
    d = f"{out}/{name}"; os.makedirs(d, exist_ok=True)
    real = {SO[p][0]: f"{os.environ['ELFS']}/{SO[p][1]}.so" for p in SO}
    if name == "published":
        fails, broken = suites(d, [R, V], real)
        print(f"published ELFs: {len(fails)} failed rows {list(fails)[:8]} {broken} ({ENV.get('NET', 'devnet')} features)", flush=True); return not fails and not broken
    if name == "control":
        for p in SO:
            so = build(d, SO[p][1], p, source(p))
            if not so: print(f"control: BAD, {p} does not build"); return False
            real[SO[p][0]] = so
        fails, broken = suites(d, [R, V], real)
        print(f"control (unmodified, uncertified build): {len(fails)} failed rows {list(fails)[:8]} {broken}", flush=True); return not fails and not broken
    _, prog, old, new, want, code, _ = next(x for x in M if x[0] == name)
    src = source(prog)
    if src.count(old) != 1: print(f"{name}: BAD, the text occurs {src.count(old)} times"); return False
    so = build(d, name, prog, src.replace(old, new))
    if not so: print(f"{name}: BAD, does not build (see {d}/build.log)"); return False
    real[SO[prog][0]] = so
    fails, broken = suites(d, [prog], real)
    hit = [f for f in fails if any(f.split(":", 1)[1].startswith(w) for w in want)]
    status = "killed" if hit else ("other-rows" if fails or broken else "SURVIVED")
    json.dump({"name": name, "status": status, "where": where(prog, old, new), "hit": hit, "fails": fails, "broken": broken}, open(f"{d}/result.json", "w"), indent=1)
    print(f"{name}: {status}; named: {', '.join(hit[:4]) or 'none'}; all failed ({len(fails)}): {', '.join(list(fails)[:4]) or 'none'}{' BROKEN ' + str(broken) if broken else ''}", flush=True)
    return status == "killed"

# survivors of the first run (suites as they were at 48394c734): "a" = another check refuses the same case, "b" = no row covered it
FIRST = {"rc_core_key": "b", "rc_lpwd_cover": "b", "rc_exit_quote": "b", "ltv_holder_owner": "b", "ltv_holder_cfg": "b", "ltv_lp_auth": "b",
  "rc_mkt_key": "a: RiskController.lean:683 (market number) and :685 (dex), same code 1021",
  "rc_funded_taker": "a: Core refuses it, AccountNotRentExempt (Core TradeRecords.lean:116 portfolioSpec; lean-svm VerifiedHandler.lean:406)",
  "ltv_rcprog_key": "a: LongTailVault.lean:1372 (rcfg must be owned by rcProg), IllegalOwner; a row now asks for 1040",
  "ltv_mint_key": "a: Core WithdrawCollateral.lean:53 mint mismatch; a row now asks for 1041"}

def answer(r):
    """what the mutant did on the first killing row: LANDED, another code, or a changed number"""
    d = r["fails"][r["hit"][0]] if r["hit"] else ""
    c = re.search(r"InstructionError\(\d+, (\w+)", d)
    return c.group(1) if c else (d.split(",")[0][:40] or "-")

def table(out, tsv):
    rows = ["mutant\tfile:line\tkilling row\texpected code\tstatus\tmutant answered\tfirst run\twhat a missing guard allows"]
    for name, prog, old, new, want, code, allows in M:
        f = f"{out}/{name}/result.json"; r = json.load(open(f)) if os.path.exists(f) else {"status": "not run", "hit": [], "fails": {}}
        rows.append("\t".join([name, where(prog, old, new), ", ".join(r["hit"][:3]) or "-", code, r["status"], answer(r), FIRST.get(name, "killed"), allows]))
    open(tsv, "w").write("\n".join(rows) + "\n")

if __name__ == "__main__":
    out = os.path.abspath(sys.argv[1]); names = sys.argv[2:]
    if names[:1] == ["--table"]: table(out, os.path.abspath(names[1])); sys.exit(0)
    names = names or [x[0] for x in M]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as pool: ok = list(pool.map(lambda n: one(out, n), names))
    sys.exit(0 if all(ok) else 1)
