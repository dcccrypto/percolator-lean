#!/usr/bin/env python3
"""Mutants of RiskController, PoolOrders (suite orders), LongTailVault, Launcher (pool waits, Distribute), FeedRelay (source type 4) and PushFeed against the suites of this folder: each removes (or widens) one guard, and a NAMED row must
fail. Builds are uncertified and local only; nothing is written outside OUT_DIR (run.sh bundles into e2e/rw and removes it).
Usage: mutants.py OUT_DIR [NAME ...]        all mutants, or the named ones; `control` = the unmodified programs built the same way,
                                           `published` = the published ELFs
       mutants.py OUT_DIR --table TSV       write the table from the results in OUT_DIR; rows without a result stay as they are
                                           (no table is kept in this folder: it belongs to one set of program files and is out of date with the next)
Env: PIN_TREE (the Core tree the companions build against), CORE_SO, ELFS (published add-on ELFs), JOBS (default 2, ~2 GB each), HEAVY (a queue command that each build is run under, e.g. "heavy run --prio 8 --mem 6").
RiskController and PoolOrders are one program (risk_controller.so, entry Companions.PoolOrders.entrypoint): a mutant of either is built with the other."""
import json, os, re, shlex, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); COMP = os.path.dirname(os.path.dirname(HERE))
R, V, F, P, L = "RiskController", "LongTailVault", "FeedRelay", "PushFeed", "Launcher"
O = "PoolOrders"
B, RULE = "PoolBook", "FeedRelay+"  # both programs contain them: the pool's book and stop, and `pushState` of the relay. The mutant is in both files
UM = "usermarket"  # the suite for markets on a pusher feed; it takes the add-ons from a folder (OURS_DIR)
SUITES = {R: ["risk-main", "risk-exits", "risk-attacks", "risk-init-auth", "addon-392-risk"], V: ["ltv-main", "addon-392-ltv"]}
SO = {R: ("RISK_SO", "risk_controller"), V: ("LTV_SO", "long_tail_vault")}
FILE = {R: "risk_controller", V: "long_tail_vault", F: "feed_relay", P: "push_feed", L: "launcher", O: "risk_controller"}
TWO = ("feed_relay.so", "risk_controller.so")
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
m("rc_core_key", R, "  checkCfg rcfg progId\n  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData\n  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData\n  let cData := AccountView.dataPtr rcfg\n  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly\n  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch\n",
  "  checkCfg rcfg progId\n  SolanaM.require (← AccountView.isWritable rcfg) Err.invalidAccountData\n  SolanaM.require (← AccountView.isWritable takerRec) Err.invalidAccountData\n  let cData := AccountView.dataPtr rcfg\n  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly\n", ["SUB1.fake-core"], "1020", "Trade calls a program of the trader's choice WITH the pool's signature: it can then empty the pool in Core")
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
m("rc_funded_cfg", R, "  requireFunded rcfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n", "  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n", ["G1.ghost-cfg", "INIT.crash", "ONCE.crash"], "NotRentExempt", "a controller cfg that vanishes after the transaction, leaving its LP portfolio behind")
m("rc_funded_taker", R, "  requireFunded takerPfl\n  let takerBuys", "  let takerBuys", ["G5.trade-with-a-ghost"], "NotRentExempt", "a trade against a portfolio that vanishes after the transaction")
m("ltv_funded_cfg", V, "  requireFunded cfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0)", "  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) 0) == 0)", ["H3.ghost-cfg"], "NotRentExempt", "a vault that vanishes after the transaction")
m("ltv_funded_holder", V, *drop("  requireFunded holder"), ["H8.ghost-receipt"], "NotRentExempt", "a share receipt that vanishes: the deposit stays, the shares are lost")
m("ltv_mint_key", V, *drop("  requireKeyEq (AccountView.dataPtr dex + DexOff.quoteMint) (AccountView.keyPtr mint) LErr.bindMismatch"), ["SB1b.another-mint"], "1041", "a withdrawal names another mint than the Dex's")
m("ltv_records_exec", V, "  requireRcRecordsClosed rcProg rcfg percProg mkt -- v7 (PROD-027)\n  let hData", "  let hData", ["LK4.senior", "LO6.senior-locked-too"], "1128", "senior money leaves through the vault while holders are in")

# ---- markets of users on a pusher feed (suite usermarket): RiskController's FeedCheck and ticket, FeedRelay source type 4, PushFeed's limit ----
USER = set()
def u(*a): M.append(a); USER.add(a[0])
u("um_ticket", R, *drop("    SolanaM.require (t >>> 27 == ticketHead now last) RErr.feedGate"), ["T1.", "T3.a-ticket"], "1034", "opening on an old price, or with no price at all")
u("um_ticket_cap", R, "      SolanaM.require (usdL <= ticketCap t) RErr.feedGate\n      SolanaM.require (usdS <= ticketCap t) RErr.feedGate", "      pure ()", ["C3.worth", "C6.nothing"], "1034", "open interest grows past the cap when the token goes up")
u("um_ticket_spent", R, *drop("  storeU64 cData CfgOff.lastTarget target"), ["T4.", "T6."], "1034", "one check serves many trades and cranks of a slot")
u("um_exit_free", R, "  if exitQ != 1 then\n    let t ←", "  if exitQ != 2 then\n    let t ←", ["T8.close", "O4.", "H3."], "lands", "a holder cannot leave while there is no price")
u("um_fc_age", R, *drop("  SolanaM.require (now - pub <= FEED_AGE) RErr.feedGate"), ["O2."], "1034", "opening on a price that nobody has posted for minutes")
u("um_fc_high", R, *drop("  SolanaM.require (mark <= raw + d) RErr.feedGate"), ["R1."], "1034", "shorting a dead token at the old price")
u("um_fc_low", R, *drop("  SolanaM.require (raw <= mark + d) RErr.feedGate"), ["P1.", "Q2."], "1034", "buying behind a price that has already moved")
u("um_fc_halt", R, *drop("  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate"), ["H2.no-opening"], "1034", "opening in a halted market")
u("um_fc_feed", R, *drop("  requireKeyEq (AccountView.keyPtr feed) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedProof"), ["T7.feed"], "1033", "the check reads a feed of the trader's choice")
u("um_fc_relay", R, *drop("  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rl FeedRelay.CfgOff.pdaBump) (AccountView.ownerPtr relay)\n    (mData + MktOff.oracleAuth) RErr.feedProof"), ["T7.copy"], "1033", "the check reads a forged relay cfg that names a forged feed")
u("um_guardian", F, *drop("  requireKeyEq guardianKey (root + RootOff.registrar) RErr.userTerms"), ["L3."], "982", "the creator halts his own market and freezes a falling price")
u("um_push_prog", F, *drop("  requireKeyEq (cData + CfgOff.sourceOwner) (root + RootOff.pushProg) RErr.notRegistered"), ["L6."], "976", "a feed written by the creator's own program")
u("um_push_set", F, *drop("  requireKeyEq (cData + CfgOff.sourceFeedId) (root + RootOff.pushSet) RErr.notRegistered"), ["L5.feed-of-another-set-named"], "976", "a feed whose pushers are the creator's own keys")
u("um_set_drift", F, *drop("  requireKeyEq (fd + PushFeed.FeedOff.set) (cData + CfgOff.sourceFeedId) RErr.sourceDrift"), ["L5.feed-of-another-set"], "978", "a feed of another set under the name of ours")
u("um_terms", F, "  SolanaM.require (userTermsU (← loadU64 mData MktOff.maxMoveBps) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.mmBps)\n    (← loadU64 mData MktOff.maxStaleness) (← loadU64 mData MktOff.fundingCfg)) RErr.userTerms", "  pure ()", ["L8."], "982", "a market without the marker: no check at all when opening")
u("um_relay_terms", F, *drop("  SolanaM.require (sourceType != SRC_PUSH || userRelayU mode alphaBps maxDevBps maxSourceAge maxConfBps multBps) RErr.userTerms"), ["L4."], "982", "a relay that takes old or uncertain prices")
u("um_init_cap", F, *drop("  SolanaM.require (most <= (← loadU64 fd PushFeed.FeedOff.capUsd)) RErr.oiCap"), ["L9.open"], "983", "a market whose own limit is over the cap of the feed")
u("um_pyth_marker", F, "  else SolanaM.require ((← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS) RErr.userTerms", "  else pure ()", ["L10."], "982", "a Pyth market that the RiskController takes for a user market: nobody can open in it")
u("um_crank_fresh", F, *drop("  checkPushFresh cData (AccountView.dataPtr source) curSlot curTs"), ["O3.", "Q3.the-pause-stops-the-mark"], "stale", "the mark follows a price that nobody confirms, also in a pause")
u("um_limit", P, "  let next := limitU lim raw (if nowSlot > ls then nowSlot - ls else 0)", "  let next := limitU 0 raw (if nowSlot > ls then nowSlot - ls else 0)", ["P2.", "P3.", "R3.", "O5.one", "Q1."], "-", "the mark jumps with the pool price: a pump of a minute is paid out in full")
u("um_limit_per_post", P, "  let next := limitU lim raw (if nowSlot > ls then nowSlot - ls else 0)", "  let next := limitU lim raw (if nowSlot > ls then LIM_SLOTS else 0)", ["P3.the-feeds-limited-price-too"], "-", "each post moves the price by a whole minute's step")
u("um_gap_wide", R, "  let d := mark * gapBps spread / BPS_DEN", "  let d := mark / 50", ["J1."], "-", "the last 2 % of every jump is certain money for whoever is let in, and the pool pays it")
u("um_agree", P, *drop("  if nA < k then return 0"), ["B2.nor-from-a-low-one", "B2.no-opening"], "-", "two pushers that do not agree make a price")
u("um_cap_raise", P, *drop("  SolanaM.require (cap <= old) PFErr.notTighter"), ["C5."], "1313", "the cap is raised at once, without the day's notice")
u("um_cap_delay", P, *drop("  SolanaM.require (nowSlot >= eff) PFErr.tooEarly"), ["C7.not-before"], "1311", "a proposal, also one that raises the cap, takes effect at once")

# ---- the open gate on Pyth markets (suite opengate) ----
GATE = "opengate"
def g(*a): M.append(a); USER.add(a[0]); SUITE_OF[a[0]] = GATE
SUITE_OF = {}
g("og_gate", R, "  if exitQ != 1 then\n    let t ←", "  if exitQ == 2 then\n    let t ←", ["LAG.105.no-opening", "SIL.no-opening", "ROUTE.100.no-closing"], "1034", "the pool sells at a mark that is behind the public price")
g("og_core_route", R, "  feedGate cData mData now exitQ\n", "  if (← loadU64 sim Sim.capT) == 0 then feedGate cData mData now exitQ\n", ["ROUTE.100.no-closing"], "1034", "a position made in Core between two own accounts is closed into the pool at the late mark")
g("og_band_40", R, "  let d := mark * gapBps spread / BPS_DEN", "  let d := mark * 40 / BPS_DEN", ["SMALL.38.nothing-to-win", "EDGE.20.above-by-one"], "1034", "a small order pays 0.30 % to open and wins up to 0.40 %")
g("og_band_spread", R, "def gapBps (spread : UInt64) : UInt64 := if spread < GAP_MAX_BPS then spread else GAP_MAX_BPS", "def gapBps (_ : UInt64) : UInt64 := GAP_MAX_BPS", ["EDGE.20.above-by-one", "EDGE.2.above-by-one"], "1034", "a pool with a small spread sells below the public price")
g("og_band_cap", R, "def gapBps (spread : UInt64) : UInt64 := if spread < GAP_MAX_BPS then spread else GAP_MAX_BPS", "def gapBps (spread : UInt64) : UInt64 := spread", ["EDGE.100.above-by-one", "EDGE.31.above-by-one"], "1034", "a wide spread, meant against who knows the price early, is given away to the lag")
g("og_low", R, *drop("  SolanaM.require (raw <= mark + d) RErr.feedGate"), ["LAG.105.no-opening", "EDGE.20.above-by-one"], "1034", "buying below a price that has gone up")
g("og_high", R, *drop("  SolanaM.require (mark <= raw + d) RErr.feedGate"), ["LAG.95.no-opening", "EDGE.20.below-by-one"], "1034", "selling above a price that has gone down")
g("og_stepped", R, "(now <<< 1) ||| (if last == now then 1 else 0)", "(now <<< 1) ||| (if last == 0 then 1 else 0)", ["TK.a-price-between", "TK.the-price-of-this-slot"], "1034", "the mark moves between the check and the order")
g("og_slot", R, "    SolanaM.require (t >>> 27 == ticketHead now last) RErr.feedGate", "    SolanaM.require (t >>> 27 != 0) RErr.feedGate", ["TK.of-an-earlier-slot"], "1034", "a check from calm times opens the pool after a jump")
g("og_age", R, *drop("  SolanaM.require (ts <= pub + PYTH_AGE_SECS) RErr.feedGate"), ["SRC.age-41-s"], "1034", "opening on a price that the relay still takes but that is up to 60 s old")
g("og_conf", R, *drop("  SolanaM.require (conf <= most) RErr.feedGate"), ["SRC.one-atom-wider", "CLOSES.unsure"], "1034", "opening on a price that its publishers do not agree on")
g("og_halt", R, *drop("  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate"), ["CLOSES.halted"], "1034", "opening in a halted market")
g("og_relay_pda", R, *drop("  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rl FeedRelay.CfgOff.pdaBump) (AccountView.ownerPtr relay)\n    (mData + MktOff.oracleAuth) RErr.feedProof"), ["SRC.copy-of-the-relay"], "1033", "anybody brings a relay cfg of his own that names a price account of his own")
g("og_feed_key", R, *drop("  requireKeyEq (AccountView.keyPtr feed) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedProof"), ["SRC.copy-of-the-price-account", "SRC.feed-of-another-market"], "1033", "the check reads a price account of the trader's choice")
g("og_spread_dial", R, "util <= 2000 && spread <= BPS_DEN &&", "util <= 2000 &&", ["NEG."], "1023", "a pool whose spread is minus one percent: it sells below the mark and buys above it")
g("og_spread_old", R, "  SolanaM.require (spread <= BPS_DEN) RErr.feedGate", "  pure ()", ["EDGE.an-old-pool"], "1034", "the same for a pool made before the dial was bounded")

# ---- the buffer pool of a launch (suite ../litesvm/poolwaits), and the smallest spread of a user market (suite usermarket) ----
WAITS = "poolwaits"
def w(*a): M.append(a); USER.add(a[0]); SUITE_OF[a[0]] = WAITS
w("pw_cooldown", L, *drop("  SolanaM.require (cooldown >= MIN_BUF_COOLDOWN) LErr.badParams"), ["PW1.launcher-with-waits-149-1500", "PW2.launch-on-an-old-cfg-149-1500"], "907", "a pool with no wait after the deposit")
w("pw_delay", L, *drop("  SolanaM.require (delay >= MIN_BUF_DELAY) LErr.badParams"), ["PW1.launcher-with-waits-150-1499", "PW2.launch-on-an-old-cfg-150-1499"], "907", "a pool with no wait after the request: in and out around a payout or a loss")
w("pw_init", L, *drop("  bufWaits bufCooldown bufDelay"), ["PW1."], "907", "a launcher whose launches are all refused")
w("pw_launch", L, *drop("  bufWaits (← loadU64 cData CfgOff.bufCooldown) (← loadU64 cData CfgOff.bufDelay)"), ["PW2."], "907", "a launch on a launcher from before the rule makes a pool without waits")
w("pw_pool_key", L, *drop("  requireKeyEq (AccountView.keyPtr pool) (mData + MktOff.bufferAuth) LErr.badBufferAuth"), ["PW10."], "911", "whoever calls decides with an account of his choice whether the pool is paid")
w("pw_pool_owner", L, "  if (← pubkeyEq (AccountView.ownerPtr pool) (cData + CfgOff.insModuleProg)) then\n    SolanaM.require ((← AccountView.dataLen pool)", "  if true then\n    SolanaM.require ((← AccountView.dataLen pool)", ["PW3."], "lands", "no payout at all before the pool is made")
w("pw_pool_size", L, *drop("    SolanaM.require ((← AccountView.dataLen pool) == PoolOff.size) LErr.badBufferAuth"), ["PW10.pool-of-another-size"], "911", "shares are read from an account that is no pool")
w("pw_dead", L, "    if total >= MIN_POOL_SHARES then return total else return 0", "    if total > InsuranceModule.DEAD_INS_SHARES then return total else return 0", ["PW7.a-cent-is-no-pool", "PW7.one-below"], "-", "a stranger puts $0.001 in first, and nearly all of the fees belong to nobody")
w("pw_thousand", L, "def MIN_POOL_SHARES : UInt64 := 20 *", "def MIN_POOL_SHARES : UInt64 := 1000 *", ["PW7.a-gift-of", "PW7.at-the-line"], "-", "a gift of $1.01 keeps a pool of $1,000 from earning")
w("pw_held", L, "  let bufOk := held != 0 && (st", "  let bufOk := held != 1 && (st", ["PW3.", "PW4.", "PW6."], "-", "fees paid before the first deposit belong to nobody, and the market cannot be closed")
u("um_spread_init", R, *drop("  userSpread (← loadU64 mData MktOff.maxMoveBps) spread"), ["SP1."], "1023", "a pool for a thin token at 20 bps: it pays for every late price")
u("um_spread_dials", R, *drop("  userSpread (← loadU64 mData MktOff.maxMoveBps) (← loadU64 cData CfgOff.spreadBps)"), ["SP2.a-pool-from-before"], "1023", "a pool from before the rule goes on as if there were none")
u("um_spread_99", R, "SolanaM.require (spread >= USER_MIN_SPREAD_BPS)", "SolanaM.require (spread >= USER_MIN_SPREAD_BPS - 1)", ["SP1.no-pool-with-a-spread-of-99"], "1023", "one below the smallest")

# ---- pool orders (PoolOrders.lean, the program's entry point; suite orders, only the sections that hold the named rows) ----
ORDERS = "orders"
def o(name, old, new, *a, prog=O): M.append((name, prog, old, new) + a); USER.add(name); SUITE_OF[name] = ORDERS
def cut(text): return (text, "")
# the form of the signed order
o("po_ixs_account", "  SolanaM.require ((← loadU64 k 0)  == 0x66d17b1817d5a706) OErr.badOrder\n  SolanaM.require ((← loadU64 k 8)  == 0xc0c2fd5504d4da35) OErr.badOrder\n  SolanaM.require ((← loadU64 k 16) == 0xa57556218fc624c1) OErr.badOrder\n  SolanaM.require ((← loadU64 k 24) == 0x000000085fcbbadb) OErr.badOrder\n", "", ["FORGE.own-instructions-account"], "1043", "an account of the sender's own stands for the instructions sysvar: orders without a signature trade any seat")
o("po_ed_program", "  SolanaM.require ((← loadU64 e 2)  == 0xbefb937cd6467d03) OErr.badOrder\n  SolanaM.require ((← loadU64 e 10) == 0xff408d838f42f912) OErr.badOrder\n  SolanaM.require ((← loadU64 e 18) == 0x648af42749747005) OErr.badOrder\n  SolanaM.require ((← loadU64 e 26) == 0x000000804470cafc) OErr.badOrder\n", "", ["FORGE.another-program-holds-the-order"], "1043", "instruction 0 of any program is read as a signed order: nobody checked the signature")
o("po_ed_sig_place", *drop("  SolanaM.require ((← loadU64 b 0) == ED_HEAD0) OErr.badOrder"), ["FORGE.signature-in-another-instruction"], "1043", "signature and key offsets are free")
o("po_ed_msg_place", *drop("  SolanaM.require ((← loadU64 b 8) == ED_HEAD1) OErr.badOrder"), ["FORGE.key-in-another-instruction"], "1043", "the signature is the sender's own key over the message, the program reads the trader's key: any seat is traded")
o("po_ed_tag", *drop("  SolanaM.require ((← loadU64 b 112) == ORDER_TAG) OErr.badOrder"), ["FORGE.another-kind-of-message"], "1043", "a signature over another kind of message counts as an order")
o("po_ed_accounts", *drop("  SolanaM.require ((← loadU16 e 0) == 0) OErr.badOrder"), [], "1043", "-")
o("po_order_seat", *drop("  requireKeyEq (o + OrdOff.seat) (AccountView.keyPtr seat) OErr.badSeat"), ["STR.order-for-another-seat"], "1041", "an order is replayed on another seat where its key may trade")
o("po_who", *drop("  mayTrade s (b + 16) now"), ["WHO.stranger-signs"], "1044", "anybody's signature trades a seat")
o("po_key_end", *drop("  if (← loadU64 e 32) < now then return 0"), ["WHO.key-ends"], "1044", "a trading key lasts for ever")
o("po_zero_key", *drop("  SolanaM.require (!(← OldKernels.pubkeyIsZero k)) OErr.notTrader"), [], "1044", "-")
o("po_flags", *drop("  SolanaM.require ((← loadU64 o OrdOff.flags) <= 15) OErr.badOrder"), ["REST.pyth.unknown-flag", "REST.user.unknown-flag"], "1043", "bits that mean nothing yet are accepted")
o("po_worst_zero", *drop("  SolanaM.require ((← loadU64 o OrdOff.worst) != 0) OErr.badOrder"), ["FORGE.no-worst-price"], "1043", "a sell without a worst price")
o("po_last_slot", *drop("  SolanaM.require (now <= (← loadU64 o OrdOff.last)) OErr.expired"), ["ORD.over"], "1046", "an order never ends")
o("po_seen_before_order", *drop("  SolanaM.require ((← loadU64 o OrdOff.made) <= seen) OErr.expired"), ["ORD.price-from-before-the-order"], "1046", "prices from before the order fill it")
o("po_seen_future", *drop("  SolanaM.require (seen <= now) OErr.expired"), [], "1046", "-")
o("po_seen_old", *drop("  SolanaM.require (now - seen <= FRESH_SLOTS) OErr.expired"), ["ORD.old-price"], "1046", "old prices fill an order")
o("po_seen_old_by_one", "def FRESH_SLOTS : UInt64 := 10", "def FRESH_SLOTS : UInt64 := 11", ["ORD.old-price"], "1046", "prices one slot older")
# order numbers
o("po_number", "SolanaM.require ((← loadU64 o OrdOff.seq) == (← loadU64 s SeatOff.seq)) OErr.usedUp", "pure ()", ["ORD.not-twice"], "1045", "a signed order is filled again and again")
o("po_number_kept", *drop("  numberUse s o"), ["ORD.not-twice"], "1045", "a signed order is filled again and again")
o("po_rest_window", *drop("  SolanaM.require (n - base < 64) OErr.usedUp"), ["STR.rest.number-64-of-a-fresh-seat", "REST.pyth.number-64", "REST.user.number-64"], "1045", "numbers past the window share the bits of others")
o("po_rest_base", *drop("  SolanaM.require (base <= n) OErr.usedUp"), [], "1045", "-")
o("po_rest_outside", "  SolanaM.require (base <= n) OErr.usedUp\n  SolanaM.require (n - base < 64) OErr.usedUp\n", "", ["STR.rest.number-before-of-a-fresh-seat", "STR.rest.number-64-of-a-fresh-seat"], "1045", "orders of numbers that are over are filled")
o("po_rest_used", *drop("  SolanaM.require (((← loadU64 s SeatOff.restUsed) >>> (n - base)) &&& 1 == 0) OErr.usedUp"), ["REST.pyth.cancelled", "REST.user.cancelled", "STR.filled-stays-filled"], "1045", "a filled or cancelled resting order is filled again")
o("po_cancel_none", "((← loadU64 s SeatOff.restUsed) ||| which)", "(← loadU64 s SeatOff.restUsed)", ["REST.pyth.cancelled", "REST.user.cancelled"], "1045", "cancel does nothing")
o("po_cancel_forgets", "((← loadU64 s SeatOff.restUsed) ||| which)", "which", ["STR.filled-stays-filled"], "1045", "a cancel frees the numbers of filled orders: they fill again")
o("po_cancel_all_base", *drop("    storeU64 s SeatOff.restBase (← checkedAdd64 (← loadU64 s SeatOff.restBase) 64)"), ["REST.pyth.next-64", "REST.pyth.old-ones-are-over"], "1045", "cancel all brings every old order back")
o("po_first_number", "let first := (← OldKernels.getClockSlot) * 65536\n  storeU64 s SeatOff.seq first", "let first ← pure (0 : UInt64)\n  storeU64 s SeatOff.seq first", ["LEAVE.same-seat-new-numbers"], "-", "a seat that is opened again takes orders of its earlier life")
o("po_rest_bit", "(first ||| 0x8000000000000000)", "first", ["REST.pyth.numbers", "REST.user.numbers"], "-", "resting and ordinary numbers meet")
# triggers
o("po_trigger_first", "SolanaM.require ((← loadU64 q 8) <= t) OErr.notHit", "SolanaM.require ((← loadU64 q 0) <= t) OErr.notHit", ["REST.pyth.one-price-is-not-enough", "REST.user.one-price-is-not-enough"], "1054", "one price server alone triggers a stop")
o("po_trigger_second", "SolanaM.require (t <= (← loadU64 q 0)) OErr.notHit", "SolanaM.require (t <= (← loadU64 q 8)) OErr.notHit", ["REST.pyth.above-waits", "REST.user.above-waits"], "1054", "one price server alone triggers a buy stop")
o("po_trigger_off", *drop("  triggerHit o q"), ["REST.pyth.stop-waits", "REST.user.stop-waits"], "1054", "a stop fills at once")
o("po_trigger_direction", "  if t == 0 then SolanaM.require (up == 0) OErr.badOrder\n", "  if t == 0 then pure ()\n", ["REST.pyth.direction-alone", "REST.user.direction-alone"], "1043", "a direction without a trigger")
# the prices
o("po_relay_pda", "  verifyPda3 FeedRelay.TAG_FRLY (AccountView.keyPtr relay) (← loadU8 rl FeedRelay.CfgOff.pdaBump) (AccountView.ownerPtr relay)\n    (AccountView.dataPtr mkt + MktOff.oracleAuth) RErr.feedProof\n", "", ["FORGE.user.own-relay-and-feed"], "1033", "a relay cfg of the sender's own names his pusher set: he sets every price")
o("po_relay_market", *drop("  requireKeyEq (rl + FeedRelay.CfgOff.market) (AccountView.keyPtr mkt) RErr.feedProof"), [], "1033", "-")
o("po_set_push", *drop("    requireKeyEq (AccountView.keyPtr set) (rl + FeedRelay.CfgOff.sourceFeedId) OErr.badQuote"), ["FORGE.user.own-set"], "1047", "a user market takes the prices of the sender's own pusher set")
o("po_set_root", *drop("    requireKeyEq (AccountView.keyPtr set) (g + FeedRelay.RootOff.pushSet) OErr.badQuote"), ["FORGE.own-set"], "1047", "a Pyth market takes the prices of the sender's own pusher set")
o("po_root_owner", *drop("  requireKeyEq (AccountView.ownerPtr root) (AccountView.ownerPtr relay) OErr.badQuote"), ["FORGE.own-root"], "1047", "a root of the sender's own names his pusher set")
o("po_root_magic", *drop("  SolanaM.require ((← loadU32 (AccountView.dataPtr root) 0) == FeedRelay.MAGIC_FRRT) OErr.badQuote"), ["FORGE.user.blank-root"], "1047", "a blank account of the root's size stands for the root of a user market")
o("po_push_signer", *drop("  SolanaM.require (← AccountView.isSigner who) OErr.badQuote"), ["QUO.pyth.did-not-sign", "QUO.user.did-not-sign"], "1047", "the sender writes a pusher's price himself")
o("po_push_live", *drop("  SolanaM.require ((← loadU8 e PushFeed.KeyOff.live) == 1) OErr.badQuote"), ["QUO.pyth.removed-key", "QUO.user.removed-key"], "1047", "a removed price key still prices")
o("po_push_key", *drop("  requireKeyEq (e + PushFeed.KeyOff.key) (AccountView.keyPtr who) OErr.badQuote"), ["QUO.pyth.not-the-key", "QUO.user.not-the-key"], "1047", "any signer is a price server")
o("po_push_max", *drop("  SolanaM.require (px <= MAX_PRICE) OErr.badQuote"), ["STR.absurd-price"], "1047", "prices outside of the range of the arithmetic")
o("po_two_order", *drop("  SolanaM.require (ia < ib) OErr.badQuote"), ["QUO.pyth.wrong-order-of-keys", "QUO.user.wrong-order-of-keys"], "1047", "the keys in any order")
o("po_two_different", "  nonDup a; nonDup b\n  SolanaM.require (ia < ib) OErr.badQuote\n", "  SolanaM.require (ia <= ib) OErr.badQuote\n", ["QUO.pyth.one-key-twice", "QUO.user.one-key-twice"], "-", "one price server is the quorum")
o("po_third_order", *drop("  SolanaM.require (ib < ic) OErr.badQuote"), ["K3.third-before-the-second"], "1047", "the third key may be one of the two")
o("po_third_price", *drop("  widen pc out"), ["K3.third-apart", "K3.third-is-the-worst"], "1048", "the third price does not count")
o("po_apart", *drop("  SolanaM.require (agreeU (← loadU64 out 0) (← loadU64 out 8) (← loadU64 sd (PushFeed.SetOff.params + PushFeed.ParOff.bandBps))) OErr.apart"), ["QUO.pyth.apart", "QUO.user.apart"], "1048", "prices that disagree fill")
o("po_halt", *drop("  SolanaM.require ((← loadU8 rl FeedRelay.CfgOff.halt) == 0) RErr.feedGate"), ["R7.no-opening"], "1034", "opening in a halted market")
o("po_gap_high", *drop("  SolanaM.require (hi <= mark + d) OErr.far"), ["STR.gap.buy-above", "JUMP.pyth.5.no-opening"], "1050", "opening while the mark is far below the prices")
o("po_gap_low", *drop("  SolanaM.require (mark <= lo + d) OErr.far"), ["STR.gap.sell-below", "JUMP.pyth.-5.no-opening"], "1050", "opening while the mark is far above the prices")
o("po_gap_wide", "def ORDER_GAP  : UInt64 := 100", "def ORDER_GAP  : UInt64 := 101", ["STR.gap.buy-above", "STR.gap.sell-below"], "1050", "one bps more gap")
# the price of a fill
o("po_base_mark_buy", "if buys then higher mark hi else lower mark lo", "if buys then hi else lower mark lo", ["STR.buy-not-below-the-mark"], "-", "a buyer pays less than the mark")
o("po_base_mark_sell", "if buys then higher mark hi else lower mark lo", "if buys then higher mark hi else lo", ["STR.sell-not-above-the-mark"], "-", "a seller gets more than the mark")
o("po_base_one_price", "(← loadU64 q 0) (← loadU64 q 8) buys\n  limitOf", "(← loadU64 q 0) (← loadU64 q 0) buys\n  limitOf", ["QUO.pyth.buys-at-the-higher", "QUO.user.buys-at-the-higher"], "-", "a buyer gets the lower of the two prices")
o("po_spread", "((← loadU64 cData CfgOff.spreadBps) + uf)", "uf", ["LIFE.pyth.costs-the-spread", "LIFE.user.costs-the-spread"], "-", "openings pay no spread")
o("po_crowd_fee", "((← loadU64 cData CfgOff.spreadBps) + uf)", "(← loadU64 cData CfgOff.spreadBps)", ["CAP.dearer-near-the-limit", "R8.same-fee"], "-", "no crowd fee on priced orders")
o("po_exit_pays", *drop("  if exitQ == 1 then return base"), ["NOREC.a-covered-close-pays-no-spread", "NOREC.covered.out"], "-", "a covered close pays the spread (the trader's loss, and it meets the opening gates)")
o("po_exit_free", "  if exitQ == 1 then return base\n", "  if exitQ == 1 || (← loadU64 sim Sim.capT) != 0 then return base\n", ["NOREC.pays-the-spread"], "-", "a position that was not opened against the pool is closed into it without spread and without the opening's price gap")
o("po_round_buy", "if buys then mulDiv64Ceil base", "if buys then mulDiv64 base", ["STR.rounded-up-for-a-buyer"], "-", "the pool loses the rounding")
o("po_round_sell", "else mulDiv64 base (BPS_DEN - fee) BPS_DEN", "else mulDiv64Ceil base (BPS_DEN - fee) BPS_DEN", ["STR.rounded-down-for-a-seller"], "-", "the pool loses the rounding")
o("po_worst", *drop("  SolanaM.require (worstOk px (← loadU64 o OrdOff.worst) buys) OErr.worstPrice"), ["ORD.worst-price", "R2.never-past-the-worst-price"], "1049", "a fill past the trader's worst price")
o("po_worst_short", "else worst <= px", "else true", ["ORD.worst-price-short"], "1049", "a sell below the trader's worst price")
o("po_reduce_only", "((flags &&& 3) ||| 4)", "((flags &&& 1) ||| 4)", ["R9.flat", "R9.wrong-side"], "1023", "a reduce-only order opens")
o("po_post_gate", *drop("  postFillGate cData mData lpData tData sim"), ["R1a.keeper"], "1025", "no leverage, size or LP gates on a priced fill")
o("po_cap_long", *drop("  SolanaM.require (usdL <= cap) OErr.full"), ["CAP.outside"], "1051", "open interest past the signed limit")
o("po_cap_short", *drop("  SolanaM.require (usdS <= cap) OErr.full"), ["STR.short.outside"], "1051", "short open interest past the signed limit")
# the pool's accounts and the seat
o("po_cap_both", "  SolanaM.require (usdL <= cap) OErr.full\n  SolanaM.require (usdS <= cap) OErr.full\n", "  pure ()\n", ["CAP.outside", "STR.short.outside"], "1051", "open interest past the signed limit")
o("po_old_pool", "SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_ORDERS) OErr.notOrders", "pure ()", ["KIND.no-seat-in-an-old-pool"], "1053", "a pool from before trades by orders and by op 1")
o("po_plain_op1", *drop("  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly"), ["KIND.no-trade-at-the-mark"], "1040", "a pool of priced orders trades at the mark too: the late mark is for sale again", prog=R)
o("po_no_ticket", *drop("  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly -- a pool of priced orders takes no tickets"), ["LEVER.no-ticket"], "1040", "anybody writes tickets into the record of a pool of priced orders", prog=R)
o("po_fill_core", "  checkOrders cData\n  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) RErr.progMismatch\n  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch\n  checkBoundMkt", "  checkOrders cData\n  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) RErr.bindMismatch\n  checkBoundMkt", ["FORGE.other-core"], "1020", "a program of the sender's choice gets the signatures of the pool and the seat")
o("po_fill_lp", "  checkLp lp cData\n  verifyPda3 TAG_RC", "  verifyPda3 TAG_RC", ["FORGE.other-pool-portfolio"], "1021", "gates are computed on a portfolio that is not the pool's")
o("po_seat_pool", *drop("  requireKeyEq (s + SeatOff.rcfg) (AccountView.keyPtr rcfg) OErr.badSeat"), ["FORGE.seat-in-another-pool"], "1041", "a seat's portfolio is used in another pool's market")
o("po_seat_owner", "  requireKeyEq (AccountView.ownerPtr seat) progId OErr.badSeat\n  SolanaM.require ((← AccountView.dataLen seat) == SeatOff.size) OErr.badSeat\n  let s := AccountView.dataPtr seat\n  SolanaM.require ((← loadU32 s SeatOff.magic) == MAGIC_SEAT)", "  SolanaM.require ((← AccountView.dataLen seat) == SeatOff.size) OErr.badSeat\n  let s := AccountView.dataPtr seat\n  SolanaM.require ((← loadU32 s SeatOff.magic) == MAGIC_SEAT)", ["FORGE.seat-of-another-program"], "1041", "an account of another program is read as a seat")
o("po_seat_pfl", "  requireKeyEq (AccountView.dataPtr seat + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat\n", "", ["WHO.portfolio-of-another"], "1041", "a fill with another seat's portfolio")
o("po_open_twice", *drop("  SolanaM.require ((← loadU32 s SeatOff.magic) == 0) Err.accountAlreadyInitialized"), ["WHO.no-second-opening"], "AccountAlreadyInitialized", "a seat is opened over itself: the old portfolio is orphaned")
o("po_open_unsigned", "  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature\n  SolanaM.require (← AccountView.isWritable seat)", "  SolanaM.require (← AccountView.isWritable seat)", ["STR.unsigned-opening"], "MissingRequiredSignature", "a stranger opens a wallet's seat with a trading key of his own")
# wallet only
o("po_owner_signer", "@[noinline] def byOwner (s : Ptr) (who : AccountView) : SolanaM Unit := do\n  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature\n", "@[noinline] def byOwner (s : Ptr) (who : AccountView) : SolanaM Unit := do\n", ["STR.unsigned-withdrawal", "STR.unsigned-set-key"], "MissingRequiredSignature", "anybody names the wallet without its signature: sets keys, withdraws to his own account")
_AS_KEY = "  byOwner s owner\n", "  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature\n  mayTrade s (AccountView.keyPtr owner) (← OldKernels.getClockSlot)\n"
o("po_setkey_wallet", "  checkSeat seat rcfg progId\n  let s := AccountView.dataPtr seat\n" + _AS_KEY[0] + "  let i", "  checkSeat seat rcfg progId\n  let s := AccountView.dataPtr seat\n" + _AS_KEY[1] + "  let i", ["KEYS.0-cannot-set-keys"], "1044", "a trading key sets keys")
o("po_withdraw_wallet", _AS_KEY[0] + "  forceOver s (← OldKernels.getClockSlot)\n  SolanaM.require ((← loadU8 s SeatOff.state) != ASKED) OErr.busy\n  requireKeyEq (s + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat\n  let mid", _AS_KEY[1] + "  forceOver s (← OldKernels.getClockSlot)\n  SolanaM.require ((← loadU8 s SeatOff.state) != ASKED) OErr.busy\n  requireKeyEq (s + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat\n  let mid", ["WHO.key-cannot-withdraw", "KEYS.0-cannot-withdraw"], "1044", "a trading key withdraws")
o("po_close_wallet", _AS_KEY[0] + "  SolanaM.require (← AccountView.isWritable owner)", _AS_KEY[1] + "  SolanaM.require (← AccountView.isWritable owner)", ["LEAVE.only-the-owner"], "1044", "a trading key closes the seat and takes the rent")
o("po_key_place", "  SolanaM.require (i < KEYS) RErr.badParams\n", "", ["KEYS.four-are-the-most"], "-", "a fifth key is written over the order numbers")
o("po_setkey_orders", "  storeU64 e 32 (← loadU64 ix.ptr 8)\n  nextSeq s\n", "  storeU64 e 32 (← loadU64 ix.ptr 8)\n", ["STR.set-key-ends-orders"], "1045", "orders on their way outlive a change of keys")
# cancel, ask, settle, drop
o("po_cancel_signer", "  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature\n  mayTrade s (AccountView.keyPtr who) (← OldKernels.getClockSlot)\n  restCancel", "  mayTrade s (AccountView.keyPtr who) (← OldKernels.getClockSlot)\n  restCancel", ["STR.unsigned-cancel"], "MissingRequiredSignature", "anybody cancels a trader's stop loss")
o("po_cancel_who", "  mayTrade s (AccountView.keyPtr who) (← OldKernels.getClockSlot)\n  restCancel", "  restCancel", ["REST.pyth.stranger-cannot-cancel", "REST.user.stranger-cannot-cancel"], "1044", "any signer cancels a trader's stop loss")
_ASK = "  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature\n  let (now, ts) ← FeedRelay.getClock\n  mayTrade s (AccountView.keyPtr who) now\n  "
o("po_ask_signer", _ASK + "let qty ← loadU64 ix.ptr 8\n  let worst", _ASK[_ASK.index("  let"):] + "let qty ← loadU64 ix.ptr 8\n  let worst", ["STR.unsigned-ask"], "MissingRequiredSignature", "anybody writes a wish to close for a trader")
o("po_ask_who", "  mayTrade s (AccountView.keyPtr who) now\n  let qty ← loadU64 ix.ptr 8\n  let worst", "  let qty ← loadU64 ix.ptr 8\n  let worst", ["STR.stranger-cannot-ask"], "1044", "any signer writes a wish to close for a trader")
o("po_drop_signer", _ASK + "SolanaM.require ((", _ASK[_ASK.index("  let"):] + "SolanaM.require ((", ["STR.unsigned-drop"], "MissingRequiredSignature", "anybody drops a trader's wish")
o("po_drop_who", "  mayTrade s (AccountView.keyPtr who) now\n  SolanaM.require ((", "  SolanaM.require ((", ["ASK.stranger-cannot-drop"], "1044", "any signer drops a trader's wish")
o("po_busy_fill", *drop("  mayFill s (← loadU64 o OrdOff.flags)"), ["REST.pyth.not-during-a-wish", "REST.user.not-during-a-wish"], "1042", "orders fill while a wish is open")
o("po_forced_open", *drop("  SolanaM.require (flags &&& 2 != 0) OErr.busy"), ["OWN.nothing-but-a-close", "FORCE.no-order"], "1042", "a winner grows while the pool closes him")
o("po_own_wish_and_close", *drop("  SolanaM.require (st == FORCED) OErr.busy"), ["ASK.nor-a-close"], "1042", "a close is filled beside the owner's own wish")
o("po_forced_locked", "  SolanaM.require (st == FORCED) OErr.busy\n", "  SolanaM.require (st == 9) OErr.busy\n", ["OWN.closes-a-part"], "1042", "AL-56: without a price a stranger locks a winner in for ever")
o("po_flat_stays_marked", *drop("  endIfFlat s tData (← loadU64 cData CfgOff.marketId)"), ["OWN.free-at-once"], "-", "his money waits behind a close of nothing")
o("po_part_ends_the_close", *drop("  if (← legRawMag tData mid) != 0 then return ()"), ["OWN.a-part-does-not-end-it"], "-", "AL-1 again: a winner sells one contract and keeps the rest")
o("po_busy_withdraw", *drop("  SolanaM.require ((← loadU8 s SeatOff.state) != ASKED) OErr.busy"), ["ASK.no-withdrawal-now"], "1042", "margin leaves while a close waits")
o("po_busy_ask", "    else requireState s 0\n    startAsk s qty worst now ts\n", "    startAsk s qty worst now ts\n", ["ASK.not-twice"], "1042", "a wish is renewed for ever")
o("po_busy_settle", "  if (← loadU8 s SeatOff.state) == 0 then return () -- somebody was faster\n", "", ["ASK.no-wish-no-fill", "ASK.once"], "1042", "a settled wish is filled again by anybody")
o("po_ask_ends_orders", "  nextSeq s\n  askOwn s qty worst now ts\n", "  askOwn s qty worst now ts\n", ["STR.a-wish-ends-orders"], "1045", "an order from before the wish fills after it")
o("po_push_delay", *drop("  SolanaM.require (asked + PUSH_DELAY <= (← loadU64 (AccountView.dataPtr feed) OracleAdapter.FeedOff.publishSlot)) OErr.notYet"), ["PSH.post-too-early"], "1052", "a wish is filled at a price that was known when it was made")
o("rc_age_wraps", "  SolanaM.require (satAdd (← loadU64 cData CfgOff.t0Slot) (← loadU64 cData CfgOff.minAgeSlots) <= now) RErr.tooYoung", "  SolanaM.require ((← loadU64 cData CfgOff.t0Slot) + (← loadU64 cData CfgOff.minAgeSlots) <= now) RErr.tooYoung", ["ENDS.too-young-the-largest"], "1026", "a minimum age near 2^64 wraps, and the market opens at once", prog=R)
o("po_push_age", "      storeTwo ts PUSH_AGE out\n", "      storeTwo ts 100000 out\n", ["PSH.post-too-old"], "1052", "the filler picks an old price")
o("po_push_since", *drop("  if curTs > (← loadU64 fd PushFeed.FeedOff.aggTime) + age then return 2"), ["HALT.ask-17895s.old-price", "HALT.thin.old-price", "HALT.two.old-price"], "1052", "after a halt the first transaction trades at a price that is hours old", prog=RULE)
o("po_push_since_any", "  storeU64 p PostOff.postSlot nowSlot\n", "  storeU64 p PostOff.postSlot nowSlot\n  storeU64 fd FeedOff.aggTime nowTs\n", ["HALT.ask-17895s.one-pusher-is-not-enough"], "1052", "one new post makes the price from before the halt look new", prog=P)
o("po_push_since_long", "PushFeed.FeedOff.aggTime) + age then", "PushFeed.FeedOff.aggTime) + age + 1 then", ["HALT.one-more-is-too-old", "HALT.thin.151-do-not"], "1052", "the age in seconds is not the one that is written down", prog=RULE)
o("po_pyth_delay", "firstPyth rl price (asked + ASK_DELAY)", "firstPyth rl price asked", ["STR.ask.first-price-before-the-delay-is-over"], "1052", "a price from the second of the wish")
o("po_pyth_after", *drop("  SolanaM.require (t <= made) OErr.notYet"), ["ASK.price-too-early"], "1052", "a price from before the wish")
o("po_pyth_first", *drop("  SolanaM.require (before < t) OErr.notYet"), ["ASK.second-price"], "1052", "the filler picks a later price")
o("po_ask_life", *drop("    SolanaM.require (ts <= asked + ASK_LIFE) OErr.notYet"), ["STR.ask.over-after-20-s"], "1052", "the filler waits and settles when it pays")
o("po_unsure", "  if c <= most then storeTwo p p out", "  if true then storeTwo p p out", ["ASK.unsure-at-its-worse-end"], "-", "an unsure price counts at its middle")
o("po_settle_mark", "let px ← forcedNear s mData tData (baseU (← loadU64 mData MktOff.markPrice) (← loadU64 q 0) (← loadU64 q 8) (!long)) qty (!long)", "let px ← loadU64 q 0", ["STR.ask.no-better-than-the-mark"], "-", "a settled wish ignores the mark")
o("po_ask_worst", "  if worstOk px worst buys then return 1\n  return 0\n", "  return 1\n", ["ASK.limit-kept"], "-", "a wish is filled past its worst price")
o("po_ask_band", "  if ours < qty then return 0\n  return 1\n", "  return 1\n", ["R11.ends"], "103", "a wish that Core refuses stays open instead of ending")
o("po_drop_early", "  else\n    SolanaM.require ((← ownOver s now ts pyth) == 1) OErr.notYet\n", "  else\n    return ()\n", ["ASK.not-dropped-at-once"], "1052", "a wish is taken back after seeing the price")
o("po_drop_early_forced", "    SolanaM.require ((← ownOver s now ts pyth) == 1) OErr.notYet\n    noWish s", "    noWish s", ["WAVE.", "KEPT.", "FORCE."], "1052", "a wish beside the pool's close is taken back after seeing the price")
# a seat that closes, and a feed that was closed
o("po_leave_same_slot", *drop("  SolanaM.require ((← loadU64 s SeatOff.seq) < first) OErr.notYet"), ["LEAVE.not-with-more-numbers-than-a-slot-has"], "1052", "a seat closes in the slot of its opening, is opened again with the same numbers, and a filled order fills once more")
o("po_leave_same_window", *drop("  SolanaM.require ((← checkedAdd64 (← loadU64 s SeatOff.restBase) 64) <= first ||| 0x8000000000000000) OErr.notYet"), ["LEAVE.not-with-more-resting-numbers"], "1052", "the same for resting orders")
o("po_limit_owner", *drop("  requireKeyEq (AccountView.ownerPtr source) (rl + FeedRelay.CfgOff.sourceOwner) RErr.feedProof -- a closed feed's address can come back under another program"), ["FORGE.feed-of-another-program"], "1033", "whoever holds the key of a closed feed writes the feed's limit himself")
o("po_limit_magic", *drop("  SolanaM.require ((← loadU32 fd OracleAdapter.FeedOff.magic) == PushFeed.MAGIC_PFR2) RErr.feedProof"), ["FORGE.feed-without-its-mark-0"], "1033", "an account that is no feed gives the limit")
o("po_limit_magic2", *drop("  SolanaM.require ((← loadU32 fd PushFeed.FeedOff.magic2) == PushFeed.MAGIC_PFDA) RErr.feedProof"), ["FORGE.feed-without-its-mark-32"], "1033", "the same, second word")
o("po_cap_units", "  nCap cap BPS_DEN mark --", "  mulDiv64 cap 1000000 mark --", ["CAP.tiny-price"], "-", "no opening on a token that costs a cent")

# ---- the loss book of a user market's pool (RiskController.lean), seen by priced orders ----
def k(name, old, new, *a): o(name, old, new, *a, prog=R)
k("po_bk_none", "  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return 0\n  return 1\n", "  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return 0\n  return 0\n", ["PUSH.loss-is-booked"], "-", "no loss book: twelve pushes empty the pool (F2)")
k("po_bk_day_short", "def BOOK_DAY   : UInt64 := 216000", "def BOOK_DAY   : UInt64 := 21600", ["PUSH.half-a-day"], "-", "the book forgets a tenth in a tenth of a day")
k("po_bk_day_long", "def BOOK_DAY   : UInt64 := 216000", "def BOOK_DAY   : UInt64 := 2160000", ["PUSH.half-a-day"], "-", "the book forgets ten times too slowly")
k("po_bk_fade_whole", "mulDiv64 (eq / LOSS_PARTS) (if", "mulDiv64 eq (if", ["PUSH.half-a-day"], "-", "the book forgets the whole pool a day")
k("po_bk_fade_one_day", "def BOOK_YEAR  : UInt64 := 78840000", "def BOOK_YEAR  : UInt64 := 216000", ["SHUT-UP.opens-again", "PUSH.forgets-for-all-the-time"], "1024", "AL-58: after a loss of a fifth the market never opens again")
k("po_bk_fade_unbounded", "(if dt < BOOK_YEAR then dt else BOOK_YEAR) BOOK_DAY", "dt BOOK_DAY", ["PUSH.years-forget-all"], "-", "the sum overflows and every fill is refused")
k("po_bk_no_fade", "  let l := if loss < fade then 0 else loss - fade\n", "  let l := loss\n", ["PUSH.half-a-day"], "-", "the book never forgets")
k("po_bk_fade_wraps", "  let l := if loss < fade then 0 else loss - fade\n", "  let l := loss - fade\n", ["PUSH.first-fill-of-a-fresh-pool"], "-", "a small loss fades into a huge one")
k("po_bk_gain_lost", "  if lost then satAdd l v else if l < v then 0 else l - v", "  if lost then satAdd l v else l", ["PUSH.a-gain-pays-back"], "-", "a gain does not pay a loss back")
k("po_bk_gain_ahead", "  if lost then satAdd l v else if l < v then 0 else l - v", "  if lost then satAdd l v else l - v", ["PUSH.no-gain-counts-ahead"], "-", "a gain larger than the loss wraps round")
k("po_bk_sign", "let lost := heldLong held == (mark < was)", "let lost := heldLong held != (mark < was)", ["PUSH.loss-is-booked"], "-", "gains are booked as losses and losses as gains")
k("po_bk_round_loss", "if lost then OldKernels.mulDiv64CeilSat m d POS_SCALE else mulDiv64 m d POS_SCALE", "mulDiv64 m d POS_SCALE", ["PUSH.a-loss-is-rounded-up"], "-", "a loss is rounded for the winner")
k("po_bk_round_gain", "if lost then OldKernels.mulDiv64CeilSat m d POS_SCALE else mulDiv64 m d POS_SCALE", "OldKernels.mulDiv64CeilSat m d POS_SCALE", ["PUSH.a-gain-is-rounded-down"], "-", "a gain is rounded up")
k("po_bk_mark_kept", "  storeU64 cData CfgOff.bookMark (← loadU64 mData MktOff.markPrice)\n", "", ["PUSH.loss-is-booked"], "-", "a move is counted against an old mark")
k("po_bk_slot_kept", "  storeU64 cData CfgOff.bookSlot now\n", "", ["PUSH.the-same-time-fades-once"], "-", "the same time is forgotten at every look")
k("po_bk_tenth_wide", "let most := eq / LOSS_PARTS", "let most := eq / 9", ["PUSH.not-more"], "1024", "more than a tenth of the pool is at risk")
k("po_bk_tenth_narrow", "let most := eq / LOSS_PARTS", "let most := eq / 11", ["PUSH.up-to-it"], "-", "less than a tenth")
k("po_bk_factor_3", "def LOSS_LEVER : UInt64 := 2", "def LOSS_LEVER : UInt64 := 3", ["PUSH.not-more"], "1024", "a side is three times the tenth")
k("po_bk_factor_1", "def LOSS_LEVER : UInt64 := 2", "def LOSS_LEVER : UInt64 := 1", ["PUSH.up-to-it"], "-", "a side is only the tenth")
k("po_bk_room_wraps", "if most < loss then 0 else (most - loss) * LOSS_LEVER", "(most - loss) * LOSS_LEVER", ["PUMP.shut-for-openings"], "-", "past a tenth of loss the room wraps to no limit")
k("po_bk_version", "  if (← loadU8 cData CfgOff.version) != CFG_ORDERS then return 0\n", "", ["PUSH.old-pool-has-no-book"], "-", "an older pool's report words are read and written as a loss book")
k("po_bk_market", "  if (← loadU64 mData MktOff.maxMoveBps) != USER_MOVE_BPS then return 0\n", "", ["PUSH.pyth-no-book", "PUSH.pyth-nobody-is-closed"], "-", "a pool on a public feed gets a book in its report words")
k("po_bk_lambda_cap", "(if lam < BPS_DEN then lam else BPS_DEN) mark", "lam mark", ["PUSH.whatever-the-creator-sets"], "1024", "the creator's lambda multiplies the room")
k("po_bk_lambda_ignored", "(if lam < BPS_DEN then lam else BPS_DEN) mark", "BPS_DEN mark", ["PUSH.a-lower-lambda-counts"], "1024", "the creator's lower lambda does not count")
k("po_bk_gate_no_room", "  let n0 ← sideMost cData mData c mark\n  storeU64 sim Sim.c c", "  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark\n  storeU64 sim Sim.c c", ["PUSH.not-more"], "1024", "the gate after a fill does not know the book")
k("po_bk_fee_no_room", "  let n0 ← sideMost cData mData c mark\n  let nPool", "  let n0 ← nCap c (← loadU64 cData CfgOff.lambdaBps) mark\n  let nPool", ["PUSH.dearer-near-the-books-limit"], "-", "no crowd fee near the book's limit")
k("po_bk_report_key", "  if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then return ()\n", "", ["PUSH.no-report-key"], "-", "a report key that writes over the loss book")
k("po_bk_report_key_none", "if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then return ()", "if (← loadU64 mData MktOff.maxMoveBps) != 0 then return ()", ["PUSH.pyth-report-key"], "-", "no pool gets its report key")

# ---- the limits of an opening and the age of a wish ----
o("po_push_life", *drop("  SolanaM.require (now <= asked + WISH_LIFE) OErr.notYet"), ["PSH.wish-too-old", "PSH.one-slot-past-its-life"], "1052", "a wish is filled long after it was made")
o("po_push_life_321", "SolanaM.require (now <= asked + WISH_LIFE)", "SolanaM.require (now <= asked + WISH_LIFE + 1)", ["PSH.one-slot-past-its-life"], "1052", "one slot more")
o("po_look", "  bookLoss cData mData lpData now\n  tradePreW", "  tradePreW", ["PUSH.loss-is-booked"], "-", "fills do not count the pool's loss")
o("po_look_openings_only", "  bookLoss cData mData lpData now\n  tradePreW", "  if (flags &&& 2) == 0 then bookLoss cData mData lpData now\n  tradePreW", ["PUSH.loss-is-booked"], "-", "a reduce-only close changes the position without a look: the gain it takes is never booked")
_ROOT = "  nonDup root; nonDup set\n  checkRootOf relay root\n"
o("po_root_user", _ROOT, "  nonDup root; nonDup set\n  if (← loadU8 (AccountView.dataPtr relay) FeedRelay.CfgOff.sourceType) != FeedRelay.SRC_PUSH then checkRootOf relay root\n", ["FORGE.user.own-root"], "1047", "a user market takes any account as the root")
o("po_root_size", *drop("  SolanaM.require ((← AccountView.dataLen root) == FeedRelay.RootOff.size) OErr.badQuote"), ["FORGE.root-of-another-size"], "1047", "an account of another size is read as the root")
o("po_limit_index", *drop("  SolanaM.require (idx < FeedRelay.ROOT_MAX) RErr.feedGate"), [], "1034", "-")
o("po_limit_entry", *drop("  requireKeyEq (e + FeedRelay.EntOff.feedAccount) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedGate"), ["FORGE.entry-of-another-feed"], "1034", "the entry of another feed answers for this one")
o("po_limit_retired", *drop("  SolanaM.require ((← loadU8 e FeedRelay.EntOff.status) == 1) RErr.feedGate"), ["SHUT.pyth.retired"], "1034", "a retired source still opens")
o("po_limit_higher", "  if a < b then storeU64 out 0 a\n  else storeU64 out 0 b", "  if a < b then storeU64 out 0 b\n  else storeU64 out 0 a", ["SHUT.user.the-lower-limit-counts"], "1051", "the higher of the two limits counts")
o("po_limit_signed_only", "storeLower (← loadU64 fd PushFeed.FeedOff.capUsd) cap out", "storeU64 out 0 cap", ["SHUT.user.the-lower-limit-counts"], "1051", "the feed's own limit does not count")
o("po_limit_feed_only", "storeLower (← loadU64 fd PushFeed.FeedOff.capUsd) cap out", "storeU64 out 0 (← loadU64 fd PushFeed.FeedOff.capUsd)", ["CAP.outside", "STR.short.outside"], "1051", "the signed limit does not count")
o("po_limit_unused", "let cap ← loadU64 q 16", "let cap ← loadU64 ix.ptr 32", ["SHUT.user.the-lower-limit-counts"], "1051", "the computed limit is not used")
o("po_limit_paused", *drop("  SolanaM.require ((← loadU8 fd PushFeed.FeedOff.paused) == 0) RErr.feedGate"), ["SHUT.user.paused"], "1034", "a paused feed still opens")
o("po_limit_set", *drop("  requireKeyEq (fd + PushFeed.FeedOff.set) (rl + FeedRelay.CfgOff.sourceFeedId) RErr.feedProof"), ["FORGE.feed-of-another-set"], "1033", "a feed re-made under other pushers gives its limit")
o("po_limit_size", *drop("  SolanaM.require ((← AccountView.dataLen source) == PushFeed.FeedOff.size) RErr.feedProof"), ["FORGE.feed-of-another-size"], "1033", "an account of another size is read as a feed")
o("po_limit_source", *drop("  requireKeyEq (AccountView.keyPtr source) (rl + FeedRelay.CfgOff.sourceAccount) RErr.feedProof"), ["SHUT.user.other-source", "SHUT.pyth.other-source"], "1033", "the sender picks the feed whose limit and pause count")
o("po_limit_exit", "  if exitQ == 1 then storeU64 out 0 cap\n  else openLimit rl root out source cap", "  openLimit rl root out source cap", ["SHUT.user.paused-close", "SHUT.pyth.retired-close", "SHUT.pyth.retired-stop-loss"], "1034", "a stopped source holds the holders in")

# ---- CloseWinner (op 21) ----
o("po_cw_book", "(← bookAt cData mData lpData mid now)) == 0", "(← loadU64 cData CfgOff.bookLossAt)) == 0", ["PUMP.anybody-asks", "PUMP.all-that"], "1055", "the loss since the last fill is not seen: the winners stay")
o("po_cw_calm_book", "  if (← hasBook cData mData) == 0 then return 0\n  pastStop", "  pastStop", ["PUSH.pyth-nobody-is-closed"], "1055", "report words of a public-feed pool are read as a loss: its winners are closed")
o("po_cw_quarter", "def LOSS_STOP  : UInt64 := 5", "def LOSS_STOP  : UInt64 := 4", ["PUMP.op21-writes-the-book"], "1055", "closes from a quarter only", prog=R)
o("po_cw_sixth", "def LOSS_STOP  : UInt64 := 5", "def LOSS_STOP  : UInt64 := 6", ["PUMP.a-fifth-is-lost"], "-", "closes from a sixth", prog=R)
o("po_cw_at_a_fifth", "  if eq / LOSS_STOP < loss then return 1", "  if eq / LOSS_STOP <= loss then return 1", ["PUMP.exactly-a-fifth"], "1055", "closes at exactly a fifth")
o("po_cw_calm", *drop("  if (← lostTooMuch cData mData lpData mid (← bookAt cData mData lpData mid now)) == 0 then return ()"), ["PUMP.not-yet"], "1055", "anybody closes winners of a pool that has lost little")
o("po_cw_against", *drop("  if (← poolSide mData (AccountView.dataPtr pfl) lpData mid) == 0 then return ()"), ["PUMP.not-the-loser"], "1055", "anybody closes any seat once the pool has lost")
o("po_cw_same_side", *drop("  if t == l then return 0"), ["PUMP.not-the-loser"], "1055", "seats on the pool's own side are closed: its position grows")
o("po_cw_flat_seat", *drop("  if (← legRawMag tData mid) == 0 then return 0"), ["RUG.a-flat-seat-is-left"], "1055", "a flat seat gets a wish and is held")
o("po_cw_flat_pool", *drop("  if (← legRawMag lpData mid) == 0 then return 0"), ["PUMP.a-flat-pool-closes-nobody"], "1055", "a pool with no position closes holders")
o("po_cw_live_ask", "  if (← stillForced s now) == 1 then return ()\n  bookLoss cData mData lpData now\n", "  bookLoss cData mData lpData now\n", ["PUMP.not-twice", "FORCE.not-asked-anew"], "1042", "anybody renews a forced close for ever: it is never filled")
o("po_cw_own_ask", "  if (← stillForced s now) == 1 then return ()\n  bookLoss cData mData lpData now\n", "  if (← loadU8 s SeatOff.state) != 0 then return ()\n  bookLoss cData mData lpData now\n", ["FORCE.at-any-price", "FORCE.over-his-own-wish"], "-", "a wish at a price that never comes shelters the winner")
o("po_cw_half", *drop("  if eq / POOL_SHARE < (← poolHeld mData lpData mid) then return 1"), ["HALF."], "-", "a pool whose own position is worth far more than its money waits for the loss")
o("po_cw_half_share", "def POOL_SHARE : UInt64 := 2", "def POOL_SHARE : UInt64 := 3", ["HALF.client-and-chain"], "1055", "winners are closed from a third")
o("po_cw_record", *drop("  if (← clampRec (AccountView.dataPtr rec) (AccountView.dataPtr pfl) mid) == 0 then return ()"), ["FORCE.rec.none"], "1055", "a seat is held by a close that can take nothing")
o("po_cw_not_forced", "  startAsk s 0 0 now ts\n  storeU8 s SeatOff.state FORCED\n", "  startAsk s 0 0 now ts\n", ["FORCE.it-says-so", "FORCE.no-drop"], "1052", "the winner drops the pool's close and keeps the position")
o("po_fc_drop_clock", "  if (← loadU8 s SeatOff.state) == FORCED then\n    SolanaM.require (now >", "  if (← loadU8 s SeatOff.state) == 9 then\n    SolanaM.require (now >", ["FORCE.no-drop-after-a-minute-of-clock"], "1052", "a forced close is dropped after 20 s, while it can be filled")
o("po_fc_drop_last_slot", "    SolanaM.require (now > (← loadU64 s SeatOff.askSlot) + PUSH_LIFE) OErr.notYet", "    SolanaM.require (now >= (← loadU64 s SeatOff.askSlot) + PUSH_LIFE) OErr.notYet", ["FORCE.no-drop-in-its-last-slot"], "1052", "one slot too early")
o("po_fc_whole", "  if (← loadU8 s SeatOff.state) != FORCED then return (← loadU64 s SeatOff.askQty)\n", "  if true then return 0xFFFFFFFFFFFFFFFF\n", ["FORCE.part.as-far-as-the-pool", "FORCE.rec.covered-part"], "-", "a forced close turns the pool's position round, or meets a gate for openings and never lands")
o("po_fc_pool_side", "  lowerOf ours his\n", "  return his\n", ["FORCE.part.as-far-as-the-pool"], "-", "more than the pool holds")
o("po_fc_record", "  lowerOf ours his\n", "  return ours\n", ["FORCE.rec.covered-part"], "-", "more than was opened here")
_CW = "  checkCfg rcfg progId\n  let cData := AccountView.dataPtr rcfg\n  checkOrders cData\n  checkBoundMkt mkt cData\n  checkLp lp cData\n  let mData := AccountView.dataPtr mkt\n  let lpData := AccountView.dataPtr lp\n  let mid ← loadU64 cData CfgOff.marketId\n  let (now, ts) ← FeedRelay.getClock\n  lookIfCut cData mData lpData now\n  if n == 3 then return ()\n  SolanaM.require (n >= 6) Err.invalidInstructionData\n  let seat ← AccountView.nextCursor lp\n  let pfl  ← AccountView.nextCursor seat\n  let rec  ← AccountView.nextCursor pfl\n  checkSeatAccounts rcfg pfl seat rec progId\n"
def cw(name, drop_, *a): o(name, _CW, _CW.replace(drop_, ""), *a)
cw("po_cw_cfg", "  checkCfg rcfg progId\n", ["FORGE.cw.cfg-of-another-program"], "IllegalOwner", "an account of another program is read as the pool (the seat check still binds the key)")
cw("po_cw_orders", "  checkOrders cData\n", ["FORGE.cw.old-pool"], "1053", "an older pool is taken for one of priced orders")
cw("po_cw_market", "  checkBoundMkt mkt cData\n", ["FORGE.cw.other-market"], "1021", "the loss is computed on another market's mark")
cw("po_cw_lp", "  checkLp lp cData\n", ["FORGE.cw.other-pool-portfolio"], "1021", "another portfolio decides what the pool lost and holds")
cw("po_cw_seat", "  checkSeatAccounts rcfg pfl seat rec progId\n", ["FORGE.cw.seat-of-another-pool"], "1041", "a seat of another pool is written")
o("po_cw_seat_pfl", "  requireKeyEq (AccountView.dataPtr seat + SeatOff.pfl) (AccountView.keyPtr pfl) OErr.badSeat\n", "", ["PUMP.anothers-portfolio"], "1041", "the loser's seat is closed by showing the winner's portfolio")
_PFL = "  SolanaM.require ((← AccountView.dataLen pfl) == PflOff.size) Err.invalidAccountData\n  checkRec rec"
o("po_cw_pfl_owner", "  requireKeyEq (AccountView.ownerPtr pfl) (AccountView.dataPtr rcfg + CfgOff.percProg) RErr.progMismatch\n" + _PFL, _PFL, ["FORGE.cw.portfolio-of-another-program"], "1020", "an account of another program is read as the portfolio")
o("po_cw_pfl_size", _PFL, "  checkRec rec", ["FORGE.cw.portfolio-of-another-size"], "InvalidAccountData", "an account of another size is read as the portfolio")
o("po_cw_rec", "  checkRec rec (AccountView.keyPtr rcfg) (AccountView.keyPtr pfl) progId\n", "", ["FORGE.cw.record-of-another"], "1032", "another holder's record decides what is closed")
o("po_cw_count", "  SolanaM.require (n >= 6) Err.invalidInstructionData\n  let seat ← AccountView.nextCursor lp", "  SolanaM.require (n >= 5) Err.invalidInstructionData\n  let seat ← AccountView.nextCursor lp", ["FORGE.cw.five-accounts"], "InvalidInstructionData", "the accounts are read past the last one")

# no row can fail: another check refuses the same case (they were run and survived, as expected)
# ---- CloseUnder (op 22) ----
o("pu_healthy", *drop("  if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()"), ["UNDER.pyth.the-others-keep-theirs", "UNDER.user.the-others-keep-theirs", "UNDER.pyth.and-does-nothing"], "-", "anybody closes healthy positions for a fee")
o("pu_line", "  if need <= (← overOr0 all (← loadU64 st 16)) then return 0", "  if need < (← overOr0 all (← loadU64 st 16)) then return 0", ["UNDER.pyth.exactly-enough-stays"], "-", "a seat with exactly its margin is closed")
o("pu_line_low", "  if need <= (← overOr0 all (← loadU64 st 16)) then return 0", "  if need <= (← overOr0 all (← loadU64 st 16)) + 1 then return 0", ["UNDER.pyth.one-atom-less-goes"], "-", "a seat that is short of its margin stays")
o("pu_im", "let need ← sideMarginAdl mData long qty mark line", "let need ← sideMarginAdl mData long qty mark (← loadU64 mData MktOff.imBps)", ["UNDER.pyth.the-others-keep-theirs", "UNDER.pyth.unbooked-gain-protects", "UNDER.user.unbooked-gain-protects", "UNDER.pyth.exactly-enough-stays"], "-", "a seat below its initial margin is closed")
o("pu_gain", "let all := satAdd (← loadU64 st 8)", "let all := satAdd (← loadU64 st 0)", ["UNDER.pyth.unbooked-gain-protects", "UNDER.user.unbooked-gain-protects"], "-", "a gain that nobody booked does not count: closed too early")
o("pu_loss", "  let loss ← movedBy mData pData mid false", "  let loss : UInt64 := 0", ["UNDER.pyth.closed-whole", "UNDER.pyth.broke-in-the-same-one"], "-", "a loss that nobody booked is not seen")
o("pu_broke", "  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty --", "  --", ["UNDER.pyth.broke", "UNDER.user.broke", "UNDER.pyth.closed"], "107", "one broke seat refuses the whole list")
o("pu_broke_record", *drop("  putRec cData (AccountView.dataPtr rec_) false 0"), ["UNDER.pyth.broke-by-op-12", "UNDER.user.broke-by-op-12"], "-", "the record of a closed position stays in the sums: the pool counts a holder who is gone")
o("pu_broke_look", *drop("  bookLoss cData mData lpData (← loadU64 c 48)"), ["UNDER.user.broke-looks-at-the-book"], "-", "Core cuts the pool's position before the book has counted its loss")
o("pu_fee", "feePx (← loadU64 mData MktOff.markPrice) (← loadU64 mData MktOff.liqFeeBps) buys", "feePx (← loadU64 mData MktOff.markPrice) 0 buys", ["UNDER.pyth.says-which", "UNDER.user.says-which"], "-", "no liquidation fee for the pool")
o("pu_source", "  return baseU px (← loadU64 q 0) (← loadU64 q 8) buys", "  return px", ["UNDER.pyth.at-the-source", "UNDER.user.at-the-source", "UNDER.pyth.jump-is-his-loss", "UNDER.user.jump-is-his-loss"], "-", "a jump that the mark does not show yet is paid by the pool")
o("pu_most_buy", "then base else mark + most)", "then base else base)", ["UNDER.pyth.short-jump"], "-", "a short in a jump is asked for more than it has: Core refuses the list")
o("pu_most_sell", "then base else mark - most)", "then base else base)", ["UNDER.pyth.jump", "UNDER.user.jump"], "-", "a long in a jump is asked for more than it has: Core refuses the list")
o("pu_holds", "  if qty <= ours then closeThin", "  if qty != 0 then closeThin", ["UNDER.pyth.only-what-the-pool-holds"], "-", "a pool on a public feed takes over contracts when it closes a seat")
o("pu_side", "  if (← againstPool tData lpData mid) == 0 then return 0\n  poolHas", "  poolHas", ["UNDER.pyth.the-pool-never-takes-more", "UNDER.pyth.same-side"], "-", "a seat on the pool's own side is closed as if the pool held the other one")
o("pu_take_public", *drop("    if (← hasBook (AccountView.dataPtr rcfg) mData) == 0 then return ()"), ["UNDER.pyth.the-pool-never-takes-more"], "-", "the same on a public feed, where nobody can move the price and no book stops the loss")
o("pu_take_poor", *drop("    if (← carries mData lpData (← poolAfter mData lpData ours qty) qty (← legLong tData mid)) == 0 then return ()"), ["UNDER.user.a-poor-pool"], "-", "a pool that cannot carry the contracts refuses the whole list")
o("pu_take_sum", "(← poolAfter mData lpData ours qty) qty (← legLong tData mid)", "(← poolAfter mData lpData 0 qty) qty (← legLong tData mid)", ["WAVE."], "-", "crews-01: the pool is asked for the margin of its contracts and the seat's together; one that gives contracts back leaves a thin seat open until it owes")
o("pu_take_band", "closeThin c t (← lowerOf most (← loadU64 st 0)) qty", "closeThin c t (← loadU64 st 0) qty", ["UNDER.user.narrow-band"], "103", "a price outside of Core's band refuses the whole list")
o("pu_line_core", "  return mm + (← overOr0 (← loadU64 mData MktOff.imBps) mm) / 4", "  return mm", ["UNDER.user.closed-before-cores-line"], "-", "a position goes to an ordinary wallet, where nothing stops its gains against the pool")
o("pu_line_public", *drop("  if (← hasBook cData mData) == 0 then return mm"), ["UNDER.pyth.exactly-enough-stays"], "-", "seats on public feeds are closed before their maintenance margin")
o("pu_ahead", "satAdd (← loadU64 st 8) (← aheadBy mData q qty long)", "satAdd (← loadU64 st 8) 0", ["UNDER.pyth.a-price-that-is-over", "UNDER.user.a-price-that-is-over"], "-", "a mark that is behind a jump closes a seat whose price is over")
o("pu_ahead_short", "(if long then mark else hi)", "(if long then mark else mark)", ["UNDER.pyth.short-is-left-too", "UNDER.user.short-is-left-too"], "-", "the same for shorts")
o("pu_uncovered", "  if exitQ == 1 then\n    let px ← underPx", "  if exitQ <= 1 then\n    let px ← underPx", ["UNDER.pyth.uncovered-is-left-out", "UNDER.pyth.uncovered"], "-", "a position that did not come from the pool ends at the pool")
o("pu_number", "  storeU8 s SeatOff.state 0\n  storeU8 s SeatOff.askNear 0\n  nextSeq s\n  restCancel s 0xFFFFFFFFFFFFFFFF\n  log64 EVT_UNDER", "  storeU8 s SeatOff.state 0\n  storeU8 s SeatOff.askNear 0\n  restCancel s 0xFFFFFFFFFFFFFFFF\n  log64 EVT_UNDER", ["UNDER.pyth.next-number", "UNDER.user.next-number"], "1045", "an order from before fills after the seat was closed")
o("pu_wish", "  storeU8 s SeatOff.state 0\n  storeU8 s SeatOff.askNear 0\n  nextSeq s\n  restCancel s 0xFFFFFFFFFFFFFFFF\n  log64 EVT_UNDER", "  storeU8 s SeatOff.askNear 0\n  nextSeq s\n  restCancel s 0xFFFFFFFFFFFFFFFF\n  log64 EVT_UNDER", ["UNDER.pyth.the-wish-ends", "UNDER.user.the-wish-ends"], "-", "a wish without a position holds the seat")
o("pu_ended", *drop("  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return () -- the one before has ended the market"), ["UNDER.pyth.the-market-ends", "UNDER.user.the-market-ends"], "-", "goes on in a market that the seat before has ended")
o("pu_no_position", "  if qty == 0 then return ()\n  let st ← stackAlloc 24", "  let st ← stackAlloc 24", ["UNDER.pyth.dust", "UNDER.user.dust"], "1023", "a position worth no contract refuses the whole list")
o("pu_old_mark", *drop("  SolanaM.require (now <= satAdd (← loadU64 mData MktOff.lastOracleSlot) (← loadU64 mData MktOff.maxStaleness)) PErr.oracleStale"), ["UNDER.pyth.old-mark-judges-nobody", "UNDER.user.old-mark-judges-nobody"], "106", "judges seats by an old mark")
o("pu_push_age", *drop("  if curSlot - pub > age then return 2"), ["UNDER.user.old-source"], "1052", "an old pusher price counts", prog=RULE)
o("pu_push_sixty", "    storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n    pushNow rl source", "    storeTwo ts PUSH_AGE out\n    pushNow rl source", ["AGAIN.both.62.op-23", "WAVE3.line.two.150-slots"], "1052", "ops 22 and 23 stop for a price that still moves the mark: sides grow, seats go broke meanwhile")
o("p2_push_old", "    storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n    pushNow rl source", "    storeTwo ts ((← loadU64 rl FeedRelay.CfgOff.maxSourceAge) + 1) out\n    pushNow rl source", ["WAVE3.line.two.151-slots"], "1052", "one slot older than the relay takes it")
o("pu_pyth_age", "FeedRelay.readSource rl source false now ts", "FeedRelay.readSource rl source true now ts", ["UNDER.pyth.old-source"], "300", "nothing: the next line refuses the pair (0, 0) that is read then, with another code (1052)")
o("pu_relay", "  nonDup relay; nonDup source\n  checkRelay mkt relay", "  nonDup relay; nonDup source", ["UNDER.pyth.other-relay", "UNDER.user.other-relay"], "1033", "the sender brings his own relay account and with it his own price")
# no mutant for the lowest number of accounts of op 22: without it the program does not build ("unsafe destination")
o("pu_odd", *drop("  SolanaM.require ((n - 8) % 3 == 0) Err.invalidInstructionData"), ["UNDER.pyth.odd-list"], "-", "a list that ends in the middle of a seat")
o("pu_seat", "  checkSeatAccounts rcfg pfl seat rec_ progId\n  storeU64 t at_ pfl", "  storeU64 t at_ pfl", ["UNDER.pyth.seat-of-another-pool", "UNDER.pyth.anothers-portfolio", "UNDER.pyth.other-record"], "1041", "the sender pairs a seat with another portfolio or record")
o("pu_eight", "close7 c t; closeOne c (t + 168)", "close7 c t", ["UNDER.pyth.all-8", "UNDER.user.all-8"], "-", "the last seat of a full list is forgotten")

# ---- two seats against each other (op 23), the end of a forced close's price, and the reports of 25 Dec ----
o("p2_limit", "  lowerOf (← sideOver cData mData (AccountView.dataPtr lp) share) (← lowerOf a b)", "  lowerOf a b", ["TWO.calm-at-the-double"], "1055", "anybody closes any two seats against each other at any time")
o("p2_share", "perOne (eq / share)", "perOne (eq / 3)", ["TWO.client-and-chain", "TWO.2"], "1055", "sides are cut from a third of the pool's money on")
o("p2_short_part", "(← lowerOf a b)", "(← lowerOf a a)", ["TWO.on-a-forced-seat", "TWO.larger-side", "TWO.with-a-pool-position", "TWO.two-longs"], "-", "the short seat's size is not looked at")
o("p2_long_part", "(← lowerOf a b)", "(← lowerOf b b)", ["TWO.small", "TWO.no-record"], "-", "the long seat's size is not looked at")
o("p2_record", "  sideWorth mData long (← clampRec (AccountView.dataPtr rec_) tData mid)", "  sideWorth mData long (← legRawMag tData mid)", ["TWO.no-record"], "1055", "contracts that were not opened here are closed")
o("p2_side", *drop("  if (← legLong tData mid) != long then return 0"), ["TWO.wrong-way-round", "TWO.two-longs"], "1055", "the first seat may be the short one: the trade runs the wrong way round")
o("p2_status", "  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return 0\n  if (← hasBook cData mData) == 0 then return 0\n  let mid", "  if (← hasBook cData mData) == 0 then return 0\n  let mid", ["TWO.wind-down-with-a-price"], "1055", "goes on to Core in a wind-down")
o("p2_book", "  if (← hasBook cData mData) == 0 then return 0\n  let mid", "  let mid", ["TWO.pyth"], "1055", "seats on a public feed are closed against each other")
o("p2_market_limit", "  else lowerOf recs oi\n", "  else return recs\n", ["TWO.records-too-high"], "1055", "a record that a broke seat left behind makes a side look larger than the market")
o("p2_pools_part", "lowerOf recs (← overOr0 oi (← legPosMag lpData mData mid))", "lowerOf recs oi", ["TWO.open-dex.pools-own-part"], "1055", "the pool's own contracts count as a seat's")
o("pu_wait", *drop("    if (← markBehind mark (← loadU64 q 0) (← loadU64 q 8)) == 1 then return 0"), ["UNDER.user.wait."], "-", "aw9-profit-1226-3: whoever pushes the price by an eighth takes all the money of a seat that Core still finds good")
o("pu_wait_below", "  if mm < line then\n    if (← overOr0 (← loadU64 st 8)", "  if mm < line then\n    if (← markBehind mark (← loadU64 q 0) (← loadU64 q 8)) == 1 then return 0\n    if (← overOr0 (← loadU64 st 8)", ["UNDER.user.jump"], "-", "whoever keeps the price away from the mark holds a seat open until it is broke")
o("p2_behind", "pairQty c t (← pairShare mark (← loadU64 c 56) (← loadU64 c 64))", "pairQty c t POOL_SHARE", ["TWO.behind."], "-", "after a jump the seat that loses gets out at the old mark, and the sender picks who pays")
o("p2_behind_never", "  let qty ← pairQty c t (← pairShare mark (← loadU64 c 56) (← loadU64 c 64))", "  let share ← pairShare mark (← loadU64 c 56) (← loadU64 c 64)\n  if share == 1 then return ()\n  let qty ← pairQty c t share", ["TWO.ahead."], "-", "while somebody keeps the price ahead of the mark a side outgrows the pool")
o("p2_behind_up", *drop("  if most < (← overOr0 hi mark) then return 1"), ["TWO.behind.one-unit-above", "TWO.behind.up-30"], "-", "the same, only after a rise")
o("p2_behind_down", *drop("  if most < (← overOr0 mark lo) then return 1"), ["TWO.behind.one-unit-below", "TWO.behind.down-30"], "-", "the same, only after a fall")
o("p2_behind_line", "  let most ← mulDiv64 mark ORDER_GAP BPS_DEN\n  if most < (← overOr0 hi mark)", "  let most ← mulDiv64 mark (ORDER_GAP / 2) BPS_DEN\n  if most < (← overOr0 hi mark)", ["TWO.price.at-the-line-"], "-", "nothing is closed at a mark that is near enough")
o("p2_px_gap", "nearer mark lo most true", "nearer mark lo 0xFFFFFFFFFFFF true", ["TWO.ahead.up-"], "-", "a push of the source takes the short seat's money")
o("p2_px_gap_down", "nearer mark hi most false", "nearer mark hi mark false", ["TWO.ahead.down-"], "-", "a push of the source takes the long seat's money")
o("p2_px_mark", "  if mark < lo then nearer mark lo most true\n  else if hi < mark", "  if hi < mark", ["TWO.price.near-above.says"], "-", "the long seat is closed at a mark that is behind")
o("p2_wish", "  endIfFlat (AccountView.dataPtr seat) tData mid\n  log64 EVT_UNDER 3", "  log64 EVT_UNDER 3", ["TWO.small-is-gone"], "-", "a wish without a position holds the seat")
o("p2_records", *drop("  putRec cData rData ((← loadU8 rData RecOff.isLong) == 1) (← clampRec rData tData mid)"), ["TWO.small-is-gone"], "-", "the records keep what was closed: the limit never comes down")
o("p2_count", "  SolanaM.require (n == 14) Err.invalidInstructionData", "  SolanaM.require (n >= 14) Err.invalidInstructionData", ["TWO.three-seats"], "InvalidInstructionData", "a third seat is passed and nothing happens to it")
o("pg2_gap", "  nearer mark base (← lowerOf (← forcedMost mData mark) (← payMost mData tData qty true)) buys\n", "  return base\n", ["GAP.long-pushed-down.price", "GAP.short-pushed-up.price"], "-", "whoever pushes the price for some seconds takes a winner's gain and margin")
o("pg2_own", *drop("  if (← loadU8 s SeatOff.state) != FORCED then return base"), ["GAP.own.at-the-source"], "-", "an owner who sees a crash gets out at a tenth under the old mark")
o("pc_owed", "  let eq ← poolWorth mData lpData mid\n", "  let eq ← freshEquity mData lpData mid\n", ["CALM.never-settled-again.op21", "CALM.owed.op21"], "1055", "not settling a calm pool closes its winners")
o("pc_owed_two", "  let eq ← poolWorth mData lpData (← loadU64 cData CfgOff.marketId)\n", "  let eq ← freshEquity mData lpData (← loadU64 cData CfgOff.marketId)\n", ["CALM.two.owed"], "1055", "the same for seats against each other")
o("pc_wind_down", "  if (← loadU8 mData MktOff.status) != STATUS_ACTIVE then return 0\n  if (← hasBook cData mData) == 0 then return 0\n  pastStop", "  if (← hasBook cData mData) == 0 then return 0\n  pastStop", ["TWO.wind-down.op21"], "1055", "a winner is held for 150 slots in a market that has no price any more")
o("pc_broke_first", "  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty -- whatever the source says: Core lets anybody do this, but would leave the record\n  if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()\n", "  if (← isUnder mData tData st (c + 56) (← lineBps (AccountView.dataPtr rcfg) mData)) == 0 then return ()\n  if (← loadU64 st 16) != 0 then return ← closeBroke c t qty\n", ["UNDER.pyth.broke-and-bounced.closed"], "-", "a bounce of the source keeps a broke seat in the list's way")
o("pc_key_rest", "  storeU64 e 32 (← loadU64 ix.ptr 8)\n  nextSeq s\n  restCancel s 0xFFFFFFFFFFFFFFFF\n", "  storeU64 e 32 (← loadU64 ix.ptr 8)\n  nextSeq s\n", ["DEAD.its-old-order-does-not"], "1045", "a key that comes back brings its old resting orders back")
o("pc_under_rest", "  nextSeq s\n  restCancel s 0xFFFFFFFFFFFFFFFF\n  log64 EVT_UNDER", "  nextSeq s\n  log64 EVT_UNDER", ["DEAD.closed", "DEAD.a-resting-opening-after-op22"], "1045", "a resting order from before opens a new position after the close")
o("pc_out_lever", *drop("    staysCovered cData (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) mid"), ["LEVER.user.far-too-much", "LEVER.user.one-atom-too-much", "LEVER.pyth.one-atom-too-much"], "1025", "a seat opens at the pool's leverage and takes the money out down to Core's: 2x becomes 5x, 3x becomes 20x")
o("pc_out_report", "let l ← lInForce cData (← loadU64 cData CfgOff.ceilX100) now\n  let need", "let l ← loadU64 cData CfgOff.ceilX100\n  let need", ["LEVER.pyth.report"], "1025", "the risk report's lower leverage binds openings only")
o("pc_ticket", "  SolanaM.require ((← loadU8 cData CfgOff.version) == CFG_VERSION) RErr.ordersOnly -- a pool of priced orders takes no tickets\n", "", ["LEVER.no-ticket"], "1040", "anybody overwrites the ceiling that a pool of priced orders shows", prog=R)
o("pc_fee", "satAdd need (← mostFee mData qty)", "satAdd need 0", ["EDGE.never-refused"], "-", "a pool without Core's fee refuses the whole list")

# ---- the closed dex, op 26 (suite closed-dex, and section dex of orders), and what came with it ----
CLOSED = "closed-dex"
# what the owner asked for goes with a close by the pool (council rw-closed-1225-r1, N1)
_KEEPS = "    if now <= (← loadU64 s SeatOff.askSlot) + WISH_LIFE then\n      forceBeside s now\n      return ()\n"
o("pk_forgets", _KEEPS, "", ["KEPT.long.is-the-pools-and-keeps-its-size", "KEPT.story."], "-", "N1: a stranger hands the pool a unit at a time and keeps a winner in")
o("pk_worst_past", *drop("  if (← askFits s px buys) == 0 then return 0"), ["KEPT.worst.long.one-past", "KEPT.worst.short.never", "KEPT.worst.long.source-missed"], "-", "the owner's part is filled past their worst price")
o("pk_worst_shelter", *drop("  if (← loadU8 s SeatOff.state) == FORCED then return 1"), ["KEPT.worst.long.never", "KEPT.worst.long.less-than-ours"], "-", "a worst price that is never met keeps the pool from closing its part")
o("pk_older_clock", "  storeU64 s SeatOff.askSlot at_\n  storeU8 s SeatOff.state FORCED\n", "  storeU8 s SeatOff.state FORCED\n", ["WAVE3.clocks.", "KEPT.long."], "-", "the pool's close beside an older wish has that one's slot: it is over too soon")
o("pk_new_clock", "  storeU64 s SeatOff.askTime (wishWord (← loadU64 s SeatOff.askSlot) (← wishTime s))\n", "  storeU64 s SeatOff.askTime (wishWord at_ (← wishTime s))\n", ["WAVE3.clocks.", "KEPT."], "-", "a stranger marks a seat again and again and keeps its owner in: their wish begins to wait anew each time")
o("pk_own_younger", "0xFFFFFFFF <= PUSH_LIFE then at_ +", "0xFFFFFFFF < 90 then at_ +", ["AGAIN.own.", "WAVE3."], "-", "a wish that came 90 slots after the pool's close counts as over")
o("pk_slot_kept_on", _KEEPS, _KEEPS.replace("if now <= (← loadU64 s SeatOff.askSlot) + WISH_LIFE then", "if true then"), ["KEPT.one-later", "KEPT.again.", "WAVE."], "-", "stuck-01: a wish that is over comes back and closes the whole seat")
o("pk_slot_one_less", _KEEPS, _KEEPS.replace("<=", "<"), ["KEPT.last-slot"], "-", "one slot too few")
o("pk_band", *drop("  if (← forcedMost mData mark) < off then return 0"), ["WAVE3.line.long.record.only-that-part"], "-", "the owner hands the pool contracts at a tenth from the mark while the source is much further")
o("pk_carries", "  if (← carries mData lpData (← poolAfter mData lpData ours qty) qty long) == 1 then return qty\n", "  if ours != 1 then return qty\n", ["KEPT.long.carries.", "WAVE."], "108", "stuck-03: a wish for more than the pool can carry: Core refuses all of it")
o("pk_after_ours", *drop("  if ours != 0 then return (← overOr0 qty ours)"), ["KEPT.long.gives-back."], "-", "what the pool gives back is counted as if it took it on top")
o("pk_after_same_side", "  return satAdd (← legPosMag lpData mData (← loadU64 mData MktOff.marketId)) qty\n", "  return qty\n", ["KEPT.long.turned.not-both"], "108", "the pool's position on the owner's side is left out: Core refuses")
o("pk_part_less", *drop("  if own <= part then return part"), ["KEPT.long.pools-part-stands", "FORCE."], "-", "a winner asks for a unit and the pool's close takes only that")
o("pk_own_all", "  let own ← lowerOf (← loadU64 s SeatOff.askQty) have_\n", "  let own ← loadU64 s SeatOff.askQty\n", ["KEPT.", "WAVE."], "-", "what is asked for is not held against what is there: no pool carries it")
# the wave of 25 December: the pool's close and the owner's wish each have a clock, and neither stops the other
o("pw_key_keeps_wish", *drop("  keysChanged s now ts"), ["WAVE."], "-", "stuck-02: the wish of a stolen key outlives the key")
o("pw_key_always", "  if (← ownOver s now ts 0) == 1 then noWish s\n", "  if true then noWish s\n", ["WAVE3.long.key.then"], "-", "fixes-06: a wish is taken back after a look at the price")
o("pw_key_before", "  if (← ownOver s now ts 0) == 1 then noWish s\n", "  if now < (← ownSlot s) + PUSH_DELAY then noWish s\n  else if (← ownOver s now ts 0) == 1 then noWish s\n", ["WAVE3.long.key.at-once", "WAVE3.long.key.a-slot-before", "WISH.back.key-at-129"], "-", "the rule of before: a wish is taken back by a new key as long as no price can fill it. Most of that price is known by then")
o("pw_key_pyth", "  if (← ownOver s now ts 0) == 1 then noWish s\n", "  if (← ownOver s now ts 1) == 1 then noWish s\n", ["WAVE3.long.key.then", "WAVE3.long.key.a-slot-before"], "-", "a new key ends every wish after 20 s")
o("pw_key_over", "  if (← ownOver s now ts 0) == 1 then noWish s\n  else if", "  if", ["WAVE3.long.key.over"], "-", "the wish of a stolen key stays though its owner could drop it")
o("pw_key_near", *drop("  else if (← loadU8 s SeatOff.state) == ASKED then storeU8 s SeatOff.askNear 1"), ["WAVE3.long.key.then"], "-", "the wish of a stolen key closes the seat at any price after the key is gone")
o("pw_key_alone", "  forceOver s now\n  if (← ownOver s now ts 0)", "  if (← ownOver s now ts 0)", ["WAVE3.long.late.key"], "1042", "fixes-02: a new key leaves the seat shut")
o("pw_key_ends_force", "  if st == ASKED then storeU8 s SeatOff.state 0\n", "  storeU8 s SeatOff.state 0\n", ["WAVE."], "-", "a new key takes back the pool's close")
o("pw_forced_withdraw", "  SolanaM.require ((← loadU8 s SeatOff.state) != ASKED) OErr.busy\n", "  requireState s 0\n", ["FORCE.his-money-is-his"], "-", "whoever marks a seat locks its money")
o("pw_money_alone", *drop("  forceOver s (← OldKernels.getClockSlot)"), ["WAVE3.long.late.no-money-out"], "-", "fixes-02: the money leaves a seat whose own wish is still open")
o("pw_fill_alone", "  forceOver s now\n  mayFill s", "  mayFill s", ["WAVE3.long.late.no-fast-close"], "-", "fixes-02: an order fills beside the owner's open wish")
o("pw_mark_alone", "  forceOver s now\n  takeOver s now ts\n", "  takeOver s now ts\n", ["AGAIN.own."], "-", "a new mark takes the owner's younger wish away")
o("pw_drop_alone", "  forceOver s now\n  if (← stillForced s now) == 1 then\n    SolanaM.require ((← loadU64 s SeatOff.askQty) != 0)", "  if (← stillForced s now) == 1 then\n    SolanaM.require ((← loadU64 s SeatOff.askQty) != 0)", ["WAVE3.line.long.young"], "-", "a wish is taken back before its 20 s")
o("pw_near_none", *drop("      nearOnly s mData px"), ["WAVE3.long.late.not-past-a-tenth"], "-", "move-01: the rest of a forced close goes at any distance from the mark")
o("pw_near_band", "  SolanaM.require ((← apartBy px mark) <= (← forcedMost mData mark)) OErr.notYet\n", "  SolanaM.require ((← apartBy px mark) <= (← bandOf mData mark)) OErr.notYet\n", ["WAVE.long.wide."], "-", "in a market with little leverage the rest goes further than a tenth")
o("pw_time", *drop("  signedNow ix.ptr (← loadU64 clk 32)"), ["WAVE3.halt."], "1046", "outage-04: a fill from before a halt lands at the old price")
o("pw_time_less", "(← loadU32 d 4).toUInt64 + FRESH_TIME) OErr.expired", "(← loadU32 d 4).toUInt64 + 19) OErr.expired", ["WAVE3.halt.20-s"], "1046", "one second too few")
o("pw_time_more", "(← loadU32 d 4).toUInt64 + FRESH_TIME) OErr.expired", "(← loadU32 d 4).toUInt64 + 21) OErr.expired", ["WAVE3.halt.21-s"], "1046", "one second too many")
o("pw_ended_clock", "  storeU8 s SeatOff.state 0\n  storeU8 s SeatOff.askNear 0\n  log64 EVT_ASK", "  storeU8 s SeatOff.state 0\n  log64 EVT_ASK", ["WAVE3.long.late.all"], "-", "move-02: byte 7 outlives the wish")
o("pw_under_clock", "  storeU8 s SeatOff.state 0\n  storeU8 s SeatOff.askNear 0\n  nextSeq s", "  storeU8 s SeatOff.state 0\n  nextSeq s", ["WAVE3.line.long.clock"], "-", "move-02: byte 7 outlives the wish, after op 22")
o("pw_twice", "    SolanaM.require ((← loadU64 s SeatOff.askQty) == 0) OErr.busy\n    storeU64 s SeatOff.askQty qty\n", "    storeU64 s SeatOff.askQty qty\n", ["KEPT.", "WAVE.", "FORCE."], "1042", "a wish beside the pool's close is renewed for ever")
o("pw_clock_anew", "    storeU64 s SeatOff.askTime (wishWord now ts)\n  else\n", "    storeU64 s SeatOff.askTime (wishWord now ts)\n    storeU64 s SeatOff.askSlot now\n  else\n", ["WAVE."], "1052", "crews-02: a winner's wish puts the pool's close off")
o("pw_clock_none", "    storeU64 s SeatOff.askTime (wishWord now ts)\n  else\n", "    storeU64 s SeatOff.askTime (wishWord (← loadU64 s SeatOff.askSlot) ts)\n  else\n", ["WAVE."], "-", "the owner's part gets a price from before their wish")
o("pw_wait_own", *drop("  if made < own + PUSH_DELAY then return 1"), ["WAVE."], "-", "the owner's part gets a price that was made before it could be")
o("pw_wait_own_less", "own + PUSH_DELAY then return 1", "own + 129 then return 1", ["WAVE."], "-", "one slot too early for the owner's part")
o("pw_wait_own_more", "own + PUSH_DELAY then return 1", "own + 131 then return 1", ["WAVE."], "-", "one slot too late for the owner's part")
o("pw_part_asked", "    if (← loadU8 d 1) == 1 then return 1\n", "    if (← loadU8 d 1) == 9 then return 1\n", ["WAVE."], "-", "no way round a refusal of the owner's part that the program does not foresee")
o("pw_part_any", "  if (← loadU8 s SeatOff.state) != FORCED then return 0\n  if len >= 2", "  if len >= 2", ["WAVE3.line."], "-", "anybody ends an owner's wish without a fill")
o("pw_over", "  if (← stillForced s now) == 1 then return ()\n  if (← loadU64 s SeatOff.askQty) == 0 then return ()\n  if (← ownSlot s) + WISH_LIFE < now then return ()\n  ownAlone s\n", "  return ()\n", ["WAVE3.long.late."], "1042", "the owner's wish dies with the pool's close, though its time is not over")
o("pw_over_early", "  if (← stillForced s now) == 1 then return ()\n  if (← loadU64 s SeatOff.askQty) == 0", "  if (← loadU64 s SeatOff.askQty) == 0", ["WAVE.", "FORCE.", "KEPT."], "-", "a wish turns the pool's close into the owner's: he drops it")
o("pw_over_own_past", *drop("  if (← ownSlot s) + WISH_LIFE < now then return ()"), ["WAVE3.line.long.young.both-over"], "-", "stuck-01: a wish that is over comes back as an ordinary one")
o("pw_alone_slot", "  storeU64 s SeatOff.askSlot (← ownSlot s)\n", "", ["WAVE."], "-", "the owner's rest gets the pool's clock: a price from before the wish")
o("pw_alone_late", "  storeU8 s SeatOff.askNear 1\n  storeU8 s SeatOff.state ASKED\n", "  storeU8 s SeatOff.state ASKED\n", ["KEPT.long.far."], "-", "the rest of a forced close goes at any distance from the mark")
o("pw_rest", "  if qty < (← lowerOf own have_) then\n", "  if false then\n", ["WAVE."], "-", "whoever settles the pool's part, or has the pool full, ends the owner's wish")
o("pw_rest_qty", *drop("    if own != ALL then storeU64 s SeatOff.askQty (own - qty)"), ["WAVE."], "-", "a wish for a part closes more than was asked for")
o("pw_rest_says", "    if qty != 0 then log64 EVT_ASK how px qty", "    if true then log64 EVT_ASK how px qty", ["WAVE3.long.split.0.says"], "-", "fixes-04: the log says that a wish ended which stands")
o("pw_number", "  startAsk s 0 0 now ts\n  storeU8 s SeatOff.state FORCED\n", "  startAsk s 0 0 now ts\n  nextSeq s\n  storeU8 s SeatOff.state FORCED\n", ["WAVE."], "1045", "op 21 ends a close that is on its way")
# the pool's close waits once (final review of 26 Dec): op 21 again, and how old its price may be
o("pa_wait", "      pushNow rl price now out\n    else\n", "      laterPush rl price (← loadU64 s SeatOff.askSlot) now out\n    else\n", ["AGAIN.now.filled-in-the-same-slot", "AGAIN.long.young"], "1052", "HIGH of the review of 26 Dec, first round: each close by the pool waits anew, the pushers agree only then, and the mark goes on without an end")
o("pa_age_sixty", "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n      pushNow", "      storeTwo ts PUSH_AGE out\n      pushNow", ["AGAIN.long.old", "AGAIN.age."], "1052", "the pushers agree only on posts of 61 to 75 slots: the mark goes on, no seat is closed")
o("pa_age_105", "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n      pushNow", "      storeTwo ts 105 out\n      pushNow", ["AGAIN.rhythm.long.old.40", "AGAIN.age."], "1052", "HIGH of the review's second round: a keeper that looks every 31 slots finds no price that may be taken")
o("pa_age_less", "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n      pushNow", "      storeTwo ts ((← loadU64 rl FeedRelay.CfgOff.maxSourceAge) - 1) out\n      pushNow", ["AGAIN.age.before.150"], "1052", "one slot less than the mark moves on")
o("pa_age_more", "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n      pushNow", "      storeTwo ts ((← loadU64 rl FeedRelay.CfgOff.maxSourceAge) + 1) out\n      pushNow", ["AGAIN.age.before.151"], "1052", "one slot too old")
o("pa_age_ours", "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n      pushNow", "      storeTwo ts PUSH_LIFE out\n      pushNow", ["AGAIN.setting.41"], "1052", "a number of ours in place of the relay's setting")
o("pa_own_free", "    if (← loadU8 s SeatOff.state) == FORCED then\n      SolanaM.require", "    if (← loadU8 s SeatOff.state) != 0 then\n      SolanaM.require", ["PSH."], "1052", "an owner's own wish waits for nothing: a pool traded at a price that is known already")
o("pa_none_wait", "      storeTwo ts PUSH_AGE out\n      laterPush rl price (← loadU64 s SeatOff.askSlot) now out", "      storeTwo ts PUSH_AGE out\n      pushNow rl price now out", ["PSH."], "1052", "the same, only the wait")
o("pa_over", *drop("      SolanaM.require ((← stillForced s now) == 1) OErr.notYet"), ["AGAIN.over."], "1052", "a close that is long over is filled all the same: its owner may have opened anew since the pool was at its stop")
o("pa_own_old", *drop("  if made + PUSH_AGE < now then return 1"), ["AGAIN.part.130-and-61"], "-", "with the pool's close the owner's wish takes a price of 150 slots")
o("pa_own_old_less", "  if made + PUSH_AGE < now then return 1", "  if made + PUSH_AGE <= now then return 1", ["AGAIN.part.130-and-60"], "-", "one slot too few for the owner's part")
o("pa_own_soon", *drop("  if made < own + PUSH_DELAY then return 1"), ["AGAIN.part.129", "KEPT.long.only-the-pools-part-then"], "-", "with the pool's close the owner's wish is filled at a price that is known already")
o("pa_own_soon_less", "  if made < own + PUSH_DELAY then return 1", "  if made < own + 129 then return 1", ["AGAIN.part.129", "KEPT.long.only-the-pools-part-then"], "-", "one slot too early for the owner's part")
o("pa_own_soon_more", "  if made < own + PUSH_DELAY then return 1", "  if made < own + 131 then return 1", ["AGAIN.part.130"], "-", "one slot too late for the owner's part")
o("pw_young", *drop("  if (← markYoung mData now) == 0 then return 0"), ["WAVE."], "106", "on an old mark the owner's part stops the pool's")
o("pw_seat_pays", *drop("  if (← payMost mData tData own false) < off then return 0"), ["WAVE3.line.long.cannot-pay"], "-", "edges-02: the owner's part, which the seat cannot pay, stops the pool's")
o("pw_seat_owed", "(← payMost mData tData own false)", "(← payMost mData tData own true)", ["WAVE."], "108", "a gain that is not paid counts as money: Core refuses, the pool's part does not go")
o("pw_tenth", "  lowerOf (← bandOf mData mark) (mark / 10)\n", "  bandOf mData mark\n", ["WAVE.", "GAP."], "-", "edges-04: in a market with little leverage whoever pushes the price takes a winner's margin")
o("pw_near_worth", "(← lowerOf (← forcedMost mData mark) (← payMost mData tData qty true))", "(← forcedMost mData mark)", ["WAVE."], "107", "edges-03: a seat with less than the way to the price is never closed")
o("pw_near_paid", "(← payMost mData tData qty true)) buys", "(← payMost mData tData qty false)) buys", ["WAVE."], "-", "a winner whose gain is not paid yet gets a better price")
o("pw_rest_margin", "  let rest ← overOr0 (← legPosMag pData mData mid) qty\n", "  let rest : UInt64 := 0\n", ["WAVE."], "107", "the margin of what stays is forgotten: Core refuses the close")
o("pw_two_near", "(← payMost mData (AccountView.dataPtr pfl) qty false) false\n", "0xFFFFFFFFFFFFFFFF false\n", ["WAVE."], "107", "stuck-04: a thin long seat stops the closing of the larger side")
o("pw_two_near_owed", "(← payMost mData (AccountView.dataPtr pfl) qty false) false\n", "(← payMost mData (AccountView.dataPtr pfl) qty true) false\n", ["WAVE3.two."], "107", "blind-05: a winner's unpaid gain counts as money: Core refuses op 23, and the pool stands against ever more")
o("pw_two_near_short", "(← payMost mData (AccountView.dataPtr pfl) qty false) true\n", "0xFFFFFFFFFFFFFFFF true\n", ["WAVE."], "107", "stuck-04: a thin short seat stops the closing of the larger side")
o("pw_two_near_short_owed", "(← payMost mData (AccountView.dataPtr pfl) qty false) true\n", "(← payMost mData (AccountView.dataPtr pfl) qty true) true\n", ["WAVE3.two.short-that-is-owed"], "-", "blind-05: a winner's unpaid gain counts as money: Core refuses op 23, and the pool stands against ever more")
o("pw_per_one", "  if OldKernels.mulHi64 money POS_SCALE >= qty then return 0xFFFFFFFFFFFFFFFF\n", "", ["WAVE3.line."], "-", "edges-05: a seat with a crumb stops the list")
o("pw_takes_some", "  if (← carries mData lpData (← poolAfter mData lpData ours some_) some_ long) == 1 then return some_\n", "", ["WAVE."], "107", "stuck-03: a seat larger than the pool can carry is refused whole")
o("pw_takes_has", "  let has ← if ours == 0 then legPosMag lpData mData mid else pure 0\n", "  let has : UInt64 := 0\n", ["WAVE.", "KEPT."], "-", "what the pool holds already is not counted: nothing goes")
o("pw_takes_fee", "(satAdd need (← mostFee mData ours))", "need", ["WAVE."], "-", "without room for Core's fee for the pool's part a wish in part does not go")
o("pw_takes_rate", "  let each := satAdd im (← OldKernels.mulDiv64CeilSat (← loadU64 mData MktOff.tradeFeeBps) (satAdd BPS_DEN far) BPS_DEN)\n", "  let each := im\n", ["WAVE3.long.poor-pool."], "-", "without room for Core's fee for the rest a wish in part does not go")
o("pw_takes_free", "(← sizeFor mData (← freeFor mData lpData ours long))", "(← sizeFor mData (← overOr0 (← freeFor mData lpData ours long) (← mostFee mData qty)))", ["WAVE3.long.poor-pool."], "107", "fixes-03: Core's fee for all that was asked for leaves a poor pool nothing")
o("pw_wish_far", "  if (← apartBy (baseU mark (← loadU64 q 0) (← loadU64 q 8) (!long)) mark) <= most then return ← poolTakes mData lpData ours own long\n", "  if most != 0 then return ← poolTakes mData lpData ours own long\n", ["WAVE."], "-", "a wish that Core refuses at the source's price ends, though the pool holds a part of it")
def cd(name, old, new, *a): M.append((name, R, old, new) + a); USER.add(name); SUITE_OF[name] = CLOSED
_POOL, _SEAT = ["DEX.a-pool-opens"], ["DEX.a-seat-opens"]
k("cd_pool_not_signing", "  writeMeta metas        dex   0 (if shut then 1 else 0)", "  writeMeta metas        dex   0 0", _POOL, "-", "no pool opens in the closed dex")
k("cd_pool_second_signer", "storeU64 two 16 (buf + 352)", "storeU64 two 16 (buf + 360)", _POOL, "-", "no pool opens in the closed dex")
k("cd_pool_one_signer", "let rc ← sysInvokeSignedC buf infos 3 two 2", "let rc ← sysInvokeSignedC buf infos 3 two 1", _POOL, "-", "no pool opens in the closed dex")
k("cd_pool_first_signer", "storeU64 two 0  (buf + 272)", "storeU64 two 0  (buf + 280)", _POOL, "-", "no pool opens in the closed dex")
o("cd_seat_not_signing", "  writeMeta metas        dex  0 (if shut then 1 else 0)", "  writeMeta metas        dex  0 0", _SEAT, "-", "nobody gets a seat")
o("cd_seat_second_signer", "storeU64 two 16 (buf + 368)", "storeU64 two 16 (buf + 376)", _SEAT, "-", "nobody gets a seat")
o("cd_seat_one_signer", "let rc ← sysInvokeSignedC buf infos 3 two 2", "let rc ← sysInvokeSignedC buf infos 3 two 1", _SEAT, "-", "nobody gets a seat")
cd("cd_open_pool", *drop("  if (← loadU64 mData MktOff.maxMoveBps) == USER_MOVE_BPS then SolanaM.require (← dexClosed dex) RErr.bindMismatch"), ["POOL.user-market-in-an-open-dex"], "1021", "a pool of a user's market stands where ordinary wallets trade: two of them take nearly all of it")
cd("cd_make_open", "storeU8 data 1 3", "storeU8 data 1 1", ["MAKE.closed-and-freeze"], "-", "op 26 makes an open dex at the address of the closed one")
cd("cd_make_no_freeze", "storeU8 data 1 3", "storeU8 data 1 2", ["MAKE.closed-and-freeze"], "-", "no closed dex for USDC")
cd("cd_make_any_core", "  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch\n  let core :=", "  let core :=", ["MAKE.core-no-program"], "1040", "the dex goes to an address that is no program")
cd("cd_make_core_is_us", "  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr percProg) progId)) RErr.progMismatch\n  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch\n  let core", "  SolanaM.require (← AccountView.isExecutable percProg) RErr.progMismatch\n  let core", ["MAKE.core-is-this-program"], "1040", "the dex is given to this program itself")
cd("cd_make_readonly", "  SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData\n  SolanaM.require (!", "  SolanaM.require (!", ["MAKE.not-writable"], "InvalidAccountData", "another refusal, later")
cd("cd_make_any_system", "  checkSystemProg sysProg\n  if (← pubkeyEq (AccountView.ownerPtr dex) core)", "  if (← pubkeyEq (AccountView.ownerPtr dex) core)", ["MAKE.false-system-program"], "-", "a false System program gets the signature of the dex")
_FLOOR = "  if mm < line then\n    if (← overOr0 (← loadU64 st 8) (← loadU64 st 16)) < (← sideMarginAdl mData long qty mark mm) then return 1\n"
o("po_floor", *cut(_FLOOR), ["BOUNCE.buffer.", "UNDER.user.bounced"], "-", "who lifts the source for a moment before every call keeps a seat until it is broke, and the buffer pays")
o("po_floor_at_the_line", "(← sideMarginAdl mData long qty mark mm) then return 1", "(← sideMarginAdl mData long qty mark line) then return 1", ["UNDER.user.a-price-that-is-over", "UNDER.user.short-is-left-too"], "-", "a seat with Core's margin is closed for a price that is over")
o("po_floor_everywhere", "  if mm < line then\n    if (← overOr0", "  if mm <= line then\n    if (← overOr0", ["UNDER.pyth."], "-", "on a public feed too the source no longer saves a seat")
o("po_floor_without_debts", "if (← overOr0 (← loadU64 st 8) (← loadU64 st 16)) < (← sideMarginAdl mData long qty mark mm)", "if (← loadU64 st 8) < (← sideMarginAdl mData long qty mark mm)", ["UNDER.user.bounced", "BOUNCE."], "-", "a loss that is not booked yet does not count, the seat stays")
_DEADP = "  clearDeadPool percProg mkt lp (← loadU64 cData CfgOff.marketId)\n"
o("po_dead_kept", *cut(_DEADP), ["DEAD-UNITS.pool.the-next-order"], "ArithmeticOverflow", "after a seat went broke alone against the pool, nobody can open on that side until somebody finds Core's op 13")
o("po_dead_any", *drop("  if (← legPosMag lpData mData mid) != 0 then return ()"), ["BOUNCE.", "DEAD-UNITS."], "-", "an order asks Core to clear a living position and is refused")
o("po_dead_none", *drop("  if (← legRawMag lpData mid) == 0 then return ()"), ["BOUNCE.", "DEAD-UNITS."], "-", "the first order of a pool asks Core to clear nothing and is refused")

# ---- the mark waits for the closes of a pool at its stop, one function says whether a price counts, and the mark has a speed of its own (suite closed-waits) ----
CWAITS = "closed-waits"
def x(name, prog, *a): M.append((name, prog) + a); USER.add(name); SUITE_OF[name] = CWAITS
_W = "  if target == mark then return 0\n"
x("mw_never", F, "  if waits != 0 then\n", "  if waits == 2 then\n", ["long.the-mark-stays", "short.the-mark-stays"], "-", "r3: the mark runs away from a winner whom nobody can close: 74 % of the pool")
x("mw_always", B, *drop("  if (← longWord lpData mid) == up then return 0"), ["long.back.moves", "short.back.moves"], "-", "the mark stands though the pool would win by the step")
x("mw_other_way", B, "  if (← longWord lpData mid) == up then return 0\n", "  if (← longWord lpData mid) != up then return 0\n", ["long.the-mark-stays", "short.the-mark-stays"], "-", "the mark waits on the wrong side")
x("mw_book_old", B, "(← bookAt cData mData lpData mid now)", "(← loadU64 cData CfgOff.bookLossAt)", ["alone."], "-", "the loss since the last look is not seen: nobody looks, nothing waits")
x("mw_calm", B, "  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", "  return 1\n", ["calm.moves"], "-", "the mark stands with a pool that has lost nothing")
x("mw_crumb", B, "  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", "  if (← poolHeld mData lpData mid) < (← poolWorth mData lpData mid) / 200 then return 0\n  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", ["atom.", "dust.", "crumb."], "-", "final review, HIGH: pieces under a 200th of the pool take a third of it after its stop")
x("mw_dust", B, "  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", "  if (← poolHeld mData lpData mid) < (← poolWorth mData lpData mid) / 5000 then return 0\n  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", ["atom.", "dust."], "-", "the same with smaller pieces")
x("mw_atom", B, "  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", "  if (← poolHeld mData lpData mid) < 200 then return 0\n  pastStop mData lpData mid (← bookAt cData mData lpData mid now)\n", ["atom."], "-", "an exception for what is worth nothing")
x("mw_empty", F, "  let user := srcType == SRC_PUSH && !isEmpty\n", "  let user := srcType == SRC_PUSH\n", ["accounts.empty-market", "accounts.crash"], "984", "a market without positions needs the accounts of a pool")
x("mw_none", F, *drop("  if asks then SolanaM.require (n >= 8) RErr.noPool"), ["accounts.none"], "984", "whoever leaves the pool's accounts out moves the mark past the stop")
x("mw_owner", F, *drop("  requireKeyEq (AccountView.ownerPtr rcfg) (g + RootOff.control) RErr.noPool"), ["accounts.copy-of-another-program"], "984", "a forged config says that the pool has lost nothing")
x("mw_root", F, "  let g ← checkRoot root progId\n  let c := AccountView.dataPtr rcfg\n", "  let g := AccountView.dataPtr root\n  let c := AccountView.dataPtr rcfg\n", ["accounts.another-root"], "975", "a forged root names a forged controller")
x("mw_size", F, *drop("  SolanaM.require ((← AccountView.dataLen rcfg) == RiskController.CfgOff.size) RErr.noPool"), ["accounts.a-pool"], "984", "another account of the controller stands in for the config")
x("mw_magic", F, *drop("  SolanaM.require ((← loadU32 c RiskController.CfgOff.magic) == RiskController.MAGIC_RCFG) RErr.noPool"), ["accounts.no-config"], "984", "another account of the controller stands in for the config")
x("mw_market", F, *drop("  requireKeyEq (c + RiskController.CfgOff.market) (AccountView.keyPtr mkt) RErr.noPool"), ["accounts.of-another-market"], "984", "the pool of another market, which has lost nothing, speaks for this one")
x("mw_dex", F, *drop("  requireKeyEq (c + RiskController.CfgOff.dex) (m + MktOff.dex) RErr.noPool"), ["accounts.of-another-dex"], "984", "a creator makes the market on another dex first and keeps that config")
x("mw_number", F, *drop("  SolanaM.require ((← loadU64 c RiskController.CfgOff.marketId) == (← loadU64 m MktOff.marketId)) RErr.noPool"), ["accounts.of-its-earlier-life"], "984", "a creator closes the market, makes it again with the same key and keeps the old config")
x("mw_version", F, *drop("  SolanaM.require ((← loadU8 c RiskController.CfgOff.version) == RiskController.CFG_ORDERS) RErr.noPool"), ["accounts.a-pool-of-before"], "984", "review of 26 Dec: a pool from before the priced orders has no loss book, and loses 94 %")
x("mw_lp", F, *drop("  requireKeyEq (c + RiskController.CfgOff.lpPfl) (AccountView.keyPtr lp) RErr.noPool"), ["accounts.anothers-portfolio"], "984", "a portfolio that holds nothing stands in for the pool's")
x("mw_saved", F, "  if waits != 0 then\n    log64 EVT_WAIT", "  if waits != 0 then\n    storeU64 cData CfgOff.paceLeft 0\n    log64 EVT_WAIT", ["long.the-wait-writes-nothing", "short.the-wait-writes-nothing"], "-", "a wait takes away what the mark still had to go")
x("mw_clock", F, "  let target ← if user || waits != 0 then pacedTarget", "  if waits != 0 then paceSeen cData (AccountView.dataPtr source) curSlot\n  let target ← if user || waits != 0 then pacedTarget", ["held.", "long.the-wait-writes-nothing", "short.the-wait-writes-nothing"], "-", "aw12-c48: a crank during the wait uses the agreement up, and one atom after each close holds the mark for hours")
x("mw_slot", F, "let minDt ← if waits != 0 then pure holdDt else loadU64 cData CfgOff.minFundDt", "let minDt ← loadU64 cData CfgOff.minFundDt", ["lead.", "owed.", "fresh."], "-", "aw14-c49: a crank in the wait takes the one update of the slot, and the crank after the closes moves nothing")
x("mp_free", F, "  return towardsU mark target ((← paceRoom cData mark paid) / PACE_DIV)\n", "  return target\n", ["pace.", "long.well.", "short.well."], "-", "after a wait the mark runs after the feed, and the other side is broke before anybody can close it")
x("aim_limit", F, "  if empty == 0 then raw\n  else if mark == 0", "  if empty == 0 then lim\n  else if mark == 0", ["back."], "-", "review of 26 Dec, HIGH: the mark goes towards the feed's limited price, minutes after everybody agrees on another")
x("aim_past_up", F, "if hi < lim then hi else lim", "lim", ["back.long.empty."], "-", "an empty market jumps away from the price")
x("aim_past_down", F, "if lim < lo then lo else ", "", ["back.short.empty."], "-", "the same downwards")
x("aim_empty_jumps", F, "  else if mark == 0 then lim\n  else\n    let lo", "  else if mark == 0 then lim\n  else if lim != 0 then raw\n  else\n    let lo", ["accounts.empty-market-far."], "-", "an empty market goes to a price of one moment in one step")
x("aim_first", F, "  else if mark == 0 then lim\n", "", ["accounts.first-price.is-the-limited-one"], "-", "the first price of a market")
x("mp_not_spent", F, "    paceSpend cData (AccountView.dataPtr source) curSlot paid\n  storeU64 cData CfgOff.cumFundK", "  storeU64 cData CfgOff.cumFundK", ["pace.", "paid."], "-", "an agreement pays again in every crank")
x("mp_empty", F, "  if srcType == SRC_PUSH && waits == 0 then\n    paceRest cData oldP np aim paid", "  if user && waits == 0 then\n    paceRest cData oldP np aim paid", ["paid."], "-", "the first position finds a payment that the empty market saved up")
x("mp_held", F, "    if srcType == SRC_PUSH && dt != 0 && waits == 0 then", "    if false then", ["paid."], "-", "aw7, HIGH: a quiet market saves up, and one jump moves it by all of that")
x("mp_held_same_slot", F, "    if srcType == SRC_PUSH && dt != 0 && waits == 0 then", "    if srcType == SRC_PUSH && waits == 0 then", ["paid."], "-", "whoever cranks around every post uses the payment up, and the mark stands")
x("mp_always", F, "  if (← loadU64 fd PushFeed.FeedOff.aggCount).toUInt32 == (← loadU32 cData CfgOff.paceAgg) then return 0\n", "", ["paid.", "pace."], "-", "every crank is paid, agreement or not")
x("mp_seen", F, *drop("  storeU32 cData CfgOff.paceAgg (← loadU64 fd PushFeed.FeedOff.aggCount).toUInt32"), ["paid.", "pace."], "-", "the same agreement pays for ever: aw7, one false price moves the mark by 14 %")
x("mp_post_slot", F, "  return paidU now (← loadU64 cData CfgOff.paceSlot)", "  return paidU (← loadU64 fd PushFeed.FeedOff.lastAggSlot) (← loadU64 cData CfgOff.paceSlot)", ["paid."], "-", "the slots of posts count and not those of cranks")
x("mp_two_payments", F, "  storeU64 cData CfgOff.paceSlot now\n", "  storeU64 cData CfgOff.paceSlot (← loadU64 fd PushFeed.FeedOff.lastAggSlot)\n", ["paid."], "-", "aw8-c43-b: an old agreement and a new one three slots later pay 25 slots each")
x("mp_same_slot_used", F, "  if paid != 0 then paceSeen cData fd now", "  paceSeen cData fd now", ["paid."], "-", "a crank in the slot of another uses an agreement up that nobody was paid for")
x("mp_wider", F, "def PACE_DIV  : UInt64 := 1500", "def PACE_DIV  : UInt64 := 1499", ["pace.", "long.well."], "-", "not the speed that is written down")
x("mp_longer", F, "def PAY_SLOTS : UInt64 := 25", "def PAY_SLOTS : UInt64 := 40", ["gap.", "paid."], "-", "after a pause a seat above its line is broke before the keeper looks (reviews of 26 Dec)")
x("mp_shorter", F, "def PAY_SLOTS : UInt64 := 25", "def PAY_SLOTS : UInt64 := 20", ["gap.", "paid."], "-", "the robots agree every 15 to 22 slots: the mark falls behind")
x("mp_left_lost", F, "then rest % PACE_DIV else rest", "then rest % PACE_DIV else 0", ["paid.", "pace."], "-", "what was left is lost: a mark that is moved each slot is slower than one that is not")
x("mp_left_kept", F, "  if gap * 2000 <= np then rest % PACE_DIV else rest", "  rest", ["paid."], "-", "a mark that has arrived keeps the rest for later")
x("mp_part_lost", F, "then rest % PACE_DIV else rest", "then 0 else rest", ["long.something-was-left"], "-", "a price of a few hundred units never moves")
x("mp_not_less", F, "then room - went * PACE_DIV else 0", "then room else 0", ["paid.", "pace."], "-", "the way that the mark has gone is not taken off")
x("mp_over_full", F, "(if left + mark * paid < most then left + mark * paid else most)", "(left + mark * paid)", ["paid.", "pace."], "-", "the rests of several payments come together")
x("mp_down", F, "  else (if mark - target < room then target else mark - room)", "  else target", ["pace.", "short."], "-", "a falling mark has no limit")
x("ps_relay_older", F, "  let r ← pushState cData fd curSlot curTs (← loadU64 cData CfgOff.maxSourceAge)\n", "  let r ← pushState cData fd curSlot curTs ((← loadU64 cData CfgOff.maxSourceAge) + 100)\n", ["same."], "-", "r3 F1 the other way round: the mark moves on a price at which nobody can be closed")
x("ps_forced_60", O, "      storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n", "      storeTwo ts PUSH_AGE out\n", ["same.16."], "1052", "r2 and r3: the close by the pool takes a younger price than the relay")
x("ps_source_60", O, "    storeTwo ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge) out\n    pushNow rl source now out\n", "    storeTwo ts PUSH_AGE out\n    pushNow rl source now out\n", ["same.22.", "same.23."], "1052", "the same for ops 22 and 23")
# somebody goes past the controller: the book keeps what the pool held (suite closed-cuts)
def z(name, prog, *a): M.append((name, prog) + a); USER.add(name); SUITE_OF[name] = "closed-cuts"
z("ct_no_wait", B, *drop("  if (← wasCut cData mData lpData mid) == 1 then return 1"), ["waits.", "empty."], "-", "r2, HIGH: Core cuts the pool, the mark goes on, and the loss is mixed with what comes after")
z("ct_live", B, "  let held ← if seen == 0 then heldNow mData lpData mid else pure seen\n", "  let held ← heldNow mData lpData mid\n", ["rounds.", "waits.", "empty."], "-", "r2, HIGH: the book reckons with what Core has left: 49 % of a pool in 42 minutes")
z("ct_side", B, "  let lost := heldLong held == (mark < was)\n", "  let lost := (← legLong lpData mid) == (mark < was)\n", ["waits.", "empty."], "-", "a pool that has nothing left counts as short")
z("ct_old_pool", B, "  let held ← if seen == 0 then heldNow mData lpData mid else pure seen\n", "  let held := seen\n", ["older."], "-", "a pool of the program before loses unseen until its next fill")
z("ct_fill", O, "  postFillGate cData mData lpData tData sim\n  bookHolds cData mData lpData\n", "  postFillGate cData mData lpData tData sim\n", ["waits.", "rounds.", "older."], "-", "the book reckons with the contracts before the fill")
z("ct_broke", O, "  cpiCloseBroke percProg dex pfl mkt\n  bookHolds cData mData lpData\n", "  cpiCloseBroke percProg dex pfl mkt\n", ["broke."], "-", "the mark waits for a look after each broke seat that op 22 closes")
z("ct_look", R, "  storeU64 cData CfgOff.bookHeld (← heldNow mData lpData mid)\n", "", ["waits.", "empty."], "-", "a look does not end the wait")
z("ct_op21", O, "  lookIfCut cData mData lpData now\n  if n == 3", "  if n == 3", ["waits.", "empty."], "-", "nobody can end the wait without a fill")
z("ct_always", O, *drop("  if (← wasCut cData mData lpData (← loadU64 mData MktOff.marketId)) == 0 then return ()"), ["older."], "-", "a stranger writes the pool's book whenever he likes")
z("ct_empty", F, "  let asks := user || had == 1\n", "  let asks := user\n", ["empty."], "-", "the emptied market's mark jumps away from the loss")
z("ct_byte", F, *drop("  if user && had == 0 then storeU8 cData CfgOff.hadPool 1"), ["empty."], "-", "the same")
z("ct_empty_free", F, "  let target ← if user || waits != 0 then", "  let target ← if user then", ["empty."], "-", "the same")
z("ct_round_up", B, "@[noinline] def poolHas (mData lpData mid : UInt64) : SolanaM UInt64 := do\n  sideWorth mData (← legLong lpData mid) (← legRawMag lpData mid)\n", "@[noinline] def poolHas (mData lpData mid : UInt64) : SolanaM UInt64 := do\n  legPosMag lpData mData mid\n", ["dust."], "-", "r2, MED: one atom on a cut side holds the mark, and no op can close it")
def y(name, *a): o(name, *a, prog=RULE)
y("ps_age_wide", "  if curSlot - pub > age then return 2\n", "  if curSlot - pub > age + 1 then return 2\n", ["HALT.runs.", "AGAIN.age.", "UNDER.user."], "1052", "one slot older")
y("ps_none", *drop("  if raw == 0 then return 1"), ["PUSH.", "FEED."], "1052", "a feed that has no price yet")
x("ps_max", F, *drop("  if raw > MAX_PRICE then return 1"), ["unsure.absurd."], "973", "a price outside of the arithmetic")
y("ps_future", *drop("  if pub > curSlot then return 1"), ["PUSH."], "1052", "a price from a slot that has not been")
y("ps_unsure", *drop("  if (← loadU64 fd OracleAdapter.FeedOff.conf) > (← mulDiv64 raw (← loadU64 cData CfgOff.maxConfBps) BPS_DEN) then return 3"), ["unsure."], "965", "a price that the pushers do not agree on"); SUITE_OF["ps_unsure"] = CWAITS
# ops 16, 21 and 23 leave out who has nothing to do, without an error and without a trace
o("sk_over_16", *drop("  if (← forceGone s now) == 1 then return ()"), ["AGAIN.over.", "FORCE.", "WAVE."], "1052", "a close whose time is over makes the keeper's whole transaction fail")
o("sk_flat_23", "  if qty == 0 then return ()\n  let px ← pairNear", "  let px ← pairNear", ["TWO."], "-", "nothing to close makes the keeper's whole transaction fail")
o("sk_book_21", "  if (← stillForced s now) == 1 then return ()\n  bookLoss cData mData lpData now\n", "  bookLoss cData mData lpData now\n  if (← stillForced s now) == 1 then return ()\n", ["PUMP.not-twice", "AGAIN.", "LATE.not-again"], "-", "a stranger writes the pool's book without closing anybody")
o("sk_no_book_21", "  bookLoss cData mData lpData now\n  forceOver s now", "  forceOver s now", ["PUMP.op21-writes-the-book"], "-", "op 21 does not write the book")
# the registrar names the controller, once
u("sc_signer", F, "  SolanaM.require (← AccountView.isSigner registrar) RErr.notRegistrar\n  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar\n  SolanaM.require (← keyIsZero (g + RootOff.control))", "  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar\n  SolanaM.require (← keyIsZero (g + RootOff.control))", ["L2.the-registrar-signs"], "974", "a stranger names the controller")
u("sc_who", F, "  requireKeyEq (AccountView.keyPtr registrar) (g + RootOff.registrar) RErr.notRegistrar\n  SolanaM.require (← keyIsZero (g + RootOff.control))", "  SolanaM.require (← keyIsZero (g + RootOff.control))", ["L2.only-the-registrar-names-the-controller"], "974", "a stranger names the controller")
u("sc_once", F, *drop("  SolanaM.require (← keyIsZero (g + RootOff.control)) RErr.badRoot"), ["L2.once-and-for-all"], "975", "the registrar changes the controller under markets that are there")
u("sc_zero", F, *drop("  SolanaM.require (!(← keyIsZero (ix.ptr + 8))) RErr.badParams"), ["L2.not-nobody"], "963", "nobody is named")
u("sc_needed", F, *drop("  SolanaM.require (!(← keyIsZero (root + RootOff.control))) RErr.notRegistered"), ["L2.no-controller-named-yet"], "976", "a market whose mark can never move again once somebody has a position")

# the book and the stop of the pool stand in PoolBook.lean
for _n in ("po_seen_old_by_one", "po_gap_wide", "po_bk_none", "po_bk_day_short", "po_bk_day_long", "po_bk_fade_whole", "po_bk_fade_one_day", "po_bk_fade_unbounded", "po_bk_no_fade", "po_bk_fade_wraps", "po_bk_gain_lost", "po_bk_gain_ahead",
           "po_bk_sign", "po_bk_round_loss", "po_bk_round_gain", "po_bk_tenth_wide", "po_bk_tenth_narrow", "po_bk_factor_3", "po_bk_factor_1", "po_bk_room_wraps", "po_bk_version", "po_bk_market", "po_cw_quarter", "po_cw_sixth", "po_cw_at_a_fifth",
           "po_cw_half", "po_cw_half_share", "pu_loss", "pc_owed"): _i = next(i for i, x in enumerate(M) if x[0] == _n); M[_i] = (_n, B) + M[_i][2:]

EQUIV = {
    "pw_key_alone": "a new key ends a wish only when its 320 slots are over (`ownOver`), and then `forceOver` does nothing; before that every op that looks at the state calls `forceOver` itself, and `ownAlone` sets byte 7 as `keysChanged` would. It mattered while a wish could end after 20 s",
    "po_cw_flat_pool": "since c51 op 21 asks `poolSide`, as op 16 does, and that ends with `poolHas`: a pool without units holds 0 contracts, so the answer is 0 with or without this line of `againstPool`, which has no other caller",
    "mp_held_same_slot": "since c47 a second crank in a slot finds the payment kept as the rest (`paceRest`) while the mark is on its way; when it has arrived the next slot's crank would drop it anyway",
    "pa_over": "op 16 asks `forceGone` first and leaves such a seat out (mutants sk_over_16 and po_fc_* hold that); the line stays as the rule of `askPrice` itself, which a theorem speaks about",
    "ps_none": "a feed has no price only when it is new or paused, and then its slot is 0 as well (PushFeed `pauseOne`): too old, refused all the same",
    "ps_future": "a slot of the future makes `curSlot - pub` larger than any age, so the price is refused all the same",
    "mw_none": "without them the call is refused as well (984): what stands behind the accounts is no config, and a second account would begin 10,240 bytes further on, behind the data of any instruction",
    "mw_size": "Core and the controller make no other account of 472 bytes or more that starts with this magic; the row that failed on the first run was a fault of the row",
    "mw_market": "the dex and the number name one market, and the next two lines compare both",
    "pk_part_less": "what is asked for is then at most `part`, and `withOwn` gives `part` whenever the pool takes no more than that",
    "po_fc_drop_clock": "op 17 comes to `mayDrop` with a seat that the pool closes only when `stillForced` said no: the last slot is over",
    "po_fc_drop_last_slot": "the same: `stillForced` has the same last slot",
    "pw_seat_owed": "a seat that needs its unpaid gain for its own part needs it for the pool's part as well, and Core refuses both until the gain is paid",
    "po_floor_without_debts": "a portfolio that owes something has nothing at `st 8` (`settledEq` and `settledDebt` are the two sides of one difference), so the floor is not reached either way",
    "po_cap_units": "overflows only at a mark under 6: a feed's cap is at most 10^14, a first price at least 10,000, and a mark that falls stands still at 111",
    "po_cw_flat_seat": "the next check refuses a flat seat with the same code (`clampRec` gives 0), and `askNow` takes the least of that and `poolSide`",
    "po_bk_fade_unbounded": "a tenth of the pool x days fits in 64 bits for a pool of a billion dollars (10^14 atoms a day) for 500 years",
    "po_ed_accounts": "with accounts, byte 2 of the instruction is a meta's flags: to equal the Ed25519 program id there it must be a signer with a fixed key that nobody holds",
    "po_zero_key": "an empty place has last slot 0 (refused as over), and no signature of the key of zeros passes the runtime",
    "po_seen_future": "now - seen wraps far past FRESH_SLOTS: po_seen_old's line refuses with the same 1046",
    "po_rest_base": "n - base wraps past 64: the window line refuses with the same 1045 (both removed: po_rest_outside)",
    "po_relay_market": "the PDA check binds the relay account to this market's oracleAuth (both removed lets a copy in: po_relay_pda)",
    "po_cap_long": "Core's open interest is the same on both sides: the short line refuses the same fill (both removed: po_cap_both)",
    "po_cap_short": "the long line refuses the same fill (both removed: po_cap_both)",
    "rc_mkt_key": "the market number and the dex lines refuse every other market with the same 1021; Core makes no second account with one market's number",
    "rc_funded_taker": "Core refuses a portfolio without rent itself in the same transaction",
    "po_limit_index": "the relay writes rootIdx only for an entry below ROOT_MAX; an index past the entries reads bytes whose key is not the source: the next line refuses with the same 1034",
}

# ---- an owner's wish waits for a price from after it, nobody takes it back before that, no opening on a silent feed (suite closed-wish) ----
WISH = "closed-wish"
def wi(name, *a): M.append((name, O) + a); USER.add(name); SUITE_OF[name] = WISH
def wn(name, *a): M.append((name, B) + a); USER.add(name); SUITE_OF[name] = WISH
wi("pk_own_unknown", "  else at_ - (WISH_LIFE + 1)", "  else at_", ["WISH.old-seat."], "-", "a seat of the program before this one: its wish gets the slot of the pool's close, and is filled as if asked then")
wi("pk_own_oldest", "0xFFFFFFFF <= WISH_LIFE then at_ -", "0xFFFFFFFF < WISH_LIFE then at_ -", ["WISH.beside.settled-at-320"], "-", "the wish of 320 slots counts as over beside the pool's close")
wi("pw_no_wish_clock", "  storeU8 s SeatOff.askNear 0\n  if st == ASKED", "  if st == ASKED", ["WISH.back.two-keys.nothing-of-it-is-left"], "-", "byte 7 outlives a wish that a new key ended")
wn("wi_delay_15", "def PUSH_DELAY : UInt64 := 130", "def PUSH_DELAY : UInt64 := 15", ["WISH.fall-2", "WISH.fall-3", "WISH.post-at-15.", "WISH.post-at-110."], "1052", "the program before: who asks after a fall is filled at a mean from before it")
wn("wi_delay_110", "def PUSH_DELAY : UInt64 := 130", "def PUSH_DELAY : UInt64 := 110", ["WISH.post-at-110.", "WISH.post-at-129."], "1052", "the first proposal: on a chain of 0.216 s a slot 85 of 100 posts hold a look from before the wish")
wn("wi_delay_129", "def PUSH_DELAY : UInt64 := 130", "def PUSH_DELAY : UInt64 := 129", ["WISH.post-at-129."], "1052", "one slot too early")
wn("wi_delay_131", "def PUSH_DELAY : UInt64 := 130", "def PUSH_DELAY : UInt64 := 131", ["WISH.post-at-130.", "WISH.beside.the-owners-at-130"], "1052", "one slot too late")
wn("wi_life_319", "def WISH_LIFE  : UInt64 := 320", "def WISH_LIFE  : UInt64 := 319", ["WISH.post-at-320.", "WISH.back.drop-at-320."], "1052", "one slot too short")
wn("wi_life_321", "def WISH_LIFE  : UInt64 := 320", "def WISH_LIFE  : UInt64 := 321", ["WISH.nothing-fills-it", "WISH.back.drop-at-321."], "1052", "one slot too long")
wi("wi_drop_20_s", *drop("  if now <= (← ownSlot s) + WISH_LIFE then return 0"), ["WISH.back.drop-at-60.", "WISH.back.drop-at-100.", "WISH.back.drop-at-129."], "1052", "a wish is dropped after 20 s, slot 84: the owner has seen most of the mean and keeps only the good ones")
wi("wi_drop_slots_only", *drop("  if ts <= (← wishTime s) + ASK_LIFE then return 0"), ["WISH.back.slots-alone-do-not-free-it"], "1052", "the seconds are not asked for")
wi("wi_pyth_any", *drop("  if (← loadU8 (AccountView.dataPtr relay) FeedRelay.CfgOff.sourceType) == FeedRelay.SRC_PUSH then return 0"), ["WISH.back.naming-the-relay-shortens-nothing"], "1052", "a wish on our robots' feed goes after 20 s when its owner names the relay")
wi("wi_pyth_mkt", *drop("  checkBoundMkt mkt (AccountView.dataPtr rcfg)"), ["WISH.pyth.robots.a-pyth-market-does-not-help"], "1021", "the accounts of some Pyth market free a wish on our robots' feed")
wi("wi_pyth_relay", "  checkRelay mkt relay\n  if (← loadU8 (AccountView.dataPtr relay)", "  if (← loadU8 (AccountView.dataPtr relay)", ["WISH.pyth.a-copy-of-the-relay", "WISH.pyth.another-markets-relay"], "1033", "an account that looks like a relay frees the wish")
wi("wi_pyth_never", *drop("  if pyth == 1 then return 1"), ["WISH.pyth.with-it-after-20-s"], "1052", "a wish on a Pyth market, which no price fills after 20 s, shuts the seat for 320 slots")
wi("wi_part_over", *drop("  if own + WISH_LIFE < now then return 1"), ["WISH.beside.back."], "-", "beside a close by the pool a wish is filled after its own time, when its owner may take it back as well: a choice after the price")
wi("wi_silent", *drop("  freshFeed (AccountView.dataPtr relay) source clk (← onlyOut flags exitQ)"), ["WISH.silent-151.", "WISH.silent-1000.", "WISH.silent-4400."], "1034", "seats open against a pool that cannot close them")
wi("wi_silent_closes", "  freshFeed (AccountView.dataPtr relay) source clk (← onlyOut flags exitQ)", "  freshFeed (AccountView.dataPtr relay) source clk 0", ["WISH.silent-151.", "WISH.silent-160."], "-", "a silent feed stops closes too")
wi("wi_silent_uncovered", "  return (flags >>> 1) &&& 1", "  return 0", ["WISH.silent-151.", "WISH.silent-160."], "-", "a silent feed stops a reduce-only order that the record does not cover")
wi("wi_silent_age", "source) now ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge)) == 0) RErr.feedGate", "source) now ts ((← loadU64 rl FeedRelay.CfgOff.maxSourceAge) + 1)) == 0) RErr.feedGate", ["WISH.silent-151."], "1034", "one slot older than the relay takes it")
wi("wi_silent_less", "source) now ts (← loadU64 rl FeedRelay.CfgOff.maxSourceAge)) == 0) RErr.feedGate", "source) now ts ((← loadU64 rl FeedRelay.CfgOff.maxSourceAge) - 1)) == 0) RErr.feedGate", ["WISH.silent-150."], "-", "one slot less")
wi("wi_silent_secs", "  let ts ← loadU64 clk 32\n  SolanaM.require", "  let ts := (0 : UInt64)\n  SolanaM.require", ["WISH.silent.the-chain-stood-151-s"], "1034", "after a stop of the chain a price from before it is one slot old: seats open at it")
wi("wi_silent_pyth", *drop("  if (← loadU8 rl FeedRelay.CfgOff.sourceType) != FeedRelay.SRC_PUSH then return ()"), ["WISH.silent.pyth-as-before", "start.long"], "-", "a Pyth account is read as a feed of our pushers: nobody opens there")

# ---- who may change what in PushFeed (suite ../litesvm/pushgov) ----
GOV = "pushgov"
def v(*a): M.append(a); USER.add(a[0]); SUITE_OF[a[0]] = GOV
v("pg_cap_cancel", P, *drop("  if (← loadU8 fd FeedOff.pKind) == Kind.setPolicy then zeroWords fd FeedOff.pKind PENDING_FEED_WORDS"), ["L3."], "1310", "the guardian cuts the cap, and anybody applies an older change that puts it back")
v("pg_cap_cancel_all", P, "  if (← loadU8 fd FeedOff.pKind) == Kind.setPolicy then zeroWords fd FeedOff.pKind PENDING_FEED_WORDS", "  zeroWords fd FeedOff.pKind PENDING_FEED_WORDS", ["L4."], "-", "cutting the cap also stops the closing of the feed")
v("pg_tighten_cancel", P, "  copyParams cur par\n  zeroWords sd SetOff.pKind PENDING_SET_WORDS\n", "  copyParams cur par\n", ["G1.and-a-waiting-change-is-gone"], "-", "an older, looser change undoes a tightening")
v("pg_tighten_band", P, *drop("    (← loadU64 par ParOff.bandBps) <= (← loadU64 cur ParOff.bandBps) &&"), ["G1.tighten-cannot-loosen-bandBps"], "1313", "the admin widens the band at once")
v("pg_expiry", P, *drop("  SolanaM.require (nowSlot - eff < (← loadU64 g RootOff.addDelaySlots) * TTL_MULT) PFErr.expired"), ["G3.too-late"], "1312", "a forgotten change is applied months later")
v("pg_close_to", P, *drop("      requireKeyEq (AccountView.keyPtr recip) (g + RootOff.admin) PFErr.badRecipient"), ["F2.the-rent-goes-to-nobody-else"], "-", "whoever applies the closing of a feed keeps its rent")
v("pg_pauser_once", P, *drop("    SolanaM.require (on == 1) PFErr.notPauser"), ["P1.and-cannot-undo-it"], "-", "a pauser key lifts a pause of the guardian")
v("pg_gate_set", R, *drop("  requireKeyEq (fd + PushFeed.FeedOff.set) (rl + FeedRelay.CfgOff.sourceFeedId) RErr.feedProof"), ["F4.other-pushers"], "1033", "the pool opens on the price of pushers that the market did not choose")
v("pg_relay_set", F, *drop("  requireKeyEq (fd + PushFeed.FeedOff.set) (cData + CfgOff.sourceFeedId) RErr.sourceDrift"), ["F4."], "978", "a feed at the same address under other pushers moves a running market")

v("pf_oldest", P, "let pubS ← kthNewestU (buf + Scr.aSlots) nA k", "let pubS ← kthNewestU (buf + Scr.aSlots) nA nA", ["N1.", "N3.", "N5."], "-", "one silent pusher makes a fresh price look old: closes that need a new price are refused")
v("pf_newest", P, "let pubS ← kthNewestU (buf + Scr.aSlots) nA k", "let pubS ← kthNewestU (buf + Scr.aSlots) nA 1", ["N2.", "N3."], "-", "one pusher alone makes an old price look new")
v("pf_outsider", P, *drop("  if !(withinU band m price) then return 0"), ["O6.after-a-pause"], "-", "a robot that disagrees writes the price that two others made before it, with the time of now")
v("pf_again", P, *drop("  if pubS <= (← loadU64 fd OracleAdapter.FeedOff.publishSlot) then return 0"), ["O3."], "-", "a robot renews what others said long ago: one false agreement moves the mark by 5 to 9 % (aw8-c43-a)")
v("pf_agreed_now", P, "  storeU64 fd FeedOff.lastAggSlot pubS", "  storeU64 fd FeedOff.lastAggSlot nowSlot", ["O4.the-slot"], "-", "the mark is paid for slots in which only one robot had posted")
v("pf_limit_now", P, "    limitFeed fd (← loadU64 fd OracleAdapter.FeedOff.publishSlot)", "    limitFeed fd nowSlot", ["O4.the-slot"], "-", "the limited price counts slots in which only one robot had posted")
v("pf_least", P, "def LIM_LEAST        : UInt64 := 10", "def LIM_LEAST        : UInt64 := 9", ["Z1.", "Z2.", "Z3."], "-", "the limited price of a fallen token never moves again")

# ---- the Launcher and a halted relay (suite ../litesvm/launcher) ----
LAU = "launcher"
def h(*a): M.append(a); USER.add(a[0]); SUITE_OF[a[0]] = LAU
h("la_halt", L, *drop("  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.halt) == 0) LErr.badRelay"), ["RH1.nobody-activates-it-while-halted"], "913", "anybody makes a market verified again while its price is halted")

# ---- funding on sides that a bankruptcy cut, while the price moves (suite ../litesvm/fundbooks) ----
BOOKS = "fundbooks"
def b(*a): M.append(a); USER.add(a[0]); SUITE_OF[a[0]] = BOOKS
b("fb_alone", F, "let c ← (if cut then payerCharge oiP rP whole (diff * K_SCALE)", "let c ← (if cut then payerCharge oiP rP whole (0 * K_SCALE)", ["BOOKS."], "-", "the relay books the funding as if Core rounded it apart from the price move: a part is lost at each crank")
b("fb_direction", F, "(decide (np < oldP) == (oDir == 0)) else pure 0)", "(decide (np < oldP) != (oDir == 0)) else pure 0)", ["BOOKS."], "-", "the rounding is taken for a gain where it is a loss")
b("fb_less", F, "(if less then oDir else if oDir == 0 then 1 else 0)", "(if oDir == 0 then 1 else 0)", ["BOOKS."], "-", "what Core did not take is booked as paid twice")
b("fb_no_cut", F, "let cut := !(whole == 0 || rP <= oiP || oiP == 0);", "let cut := !(whole == 0 || rP <= oiP || oiP == 0 || true);", ["BOOKS."], "-", "a cut side is booked like a whole one: the payers pay more than is due")

PIN = os.path.abspath(os.environ["PIN_TREE"]); SVM = PIN + "/.lake/packages/lean-svm/.lake/build"
ENV = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
LIBS = [f"{SVM}/lib/lean", f"{PIN}/.lake/build/lib/lean", f"{COMP}/.lake/build/lib/lean"]
def sh(cmd, cwd=None, **kw): return subprocess.run(cmd, env=dict(ENV, **kw), cwd=cwd or COMP, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
def module(prog): return "FeedRelay" if prog == RULE else prog
def source(prog): return open(f"{COMP}/Companions/{module(prog)}.lean").read()
def where(prog, old, new):
    """file:line of the first line the mutant changes"""
    src = source(prog); i = src.index(old); k = 0
    while k < min(len(old), len(new)) and old[k] == new[k]: k += 1
    return f"Companions/{module(prog)}.lean:{src[:i + k].count(chr(10)) + 1}"

def build(d, name, prog, text):
    mod = f"Mut{prog}"; path = ":".join([d] + LIBS); so = f"{d}/{name}.so"
    src = f"{d}/{mod}.lean"   # REUSE=1: only the suites changed, take the program that was built from this same text
    if os.environ.get("REUSE") and os.path.exists(so) and os.path.exists(src) and open(src).read() == text: return so
    open(src, "w").write(text)
    mods, entry = [mod], f"Companions.{prog}.entrypoint"
    if prog == R:   # the program's entry point is PoolOrders: built against the mutated RiskController, under another module name
        was = "import Companions.RiskController\n"; top = source(O); assert top.count(was) == 1
        open(f"{d}/Mut{O}.lean", "w").write(top.replace(was, f"import {mod}\n")); mods.append(f"Mut{O}")
    if prog in (R, O): entry = f"Companions.{O}.entrypoint"
    q = []
    if os.environ.get("HEAVY"): q = shlex.split(os.environ["HEAVY"]) + ["--name", f"po-mut-{name}", "--"]
    steps = [["lean", f"--root={d}", "-o", f"{d}/{m_}.olean", f"{d}/{m_}.lean"] for m_ in mods] + [[f"{SVM}/bin/lean-svm", "build", mods[-1], entry, "-o", so]]
    r = sh(q + ["bash", "-c", " && ".join(shlex.join(c) for c in steps)], LEAN_PATH=path)
    open(f"{d}/build.log", "w").write(r.stdout)
    for m_ in mods:
        if os.path.exists(f"{d}/{m_}.olean"): os.remove(f"{d}/{m_}.olean")
    return so if r.returncode == 0 and os.path.exists(so) else None

def build_both(d, name, prog, text):
    """The mutant of a file that both programs contain, under its own module name: a library of links to our .olean files in which it and all that import it are built anew."""
    lib, srcs = f"{d}/lib/Companions", f"{d}/src/Companions"; os.makedirs(lib, exist_ok=True); os.makedirs(srcs, exist_ok=True); out = {f: f"{d}/{f}" for f in TWO}
    same = f"{srcs}/{module(prog)}.lean"
    if os.environ.get("REUSE") and all(os.path.exists(x) for x in out.values()) and os.path.exists(same) and open(same).read() == text: return out
    chain = [m_ for m_ in (B, F, R, O) if m_ != B or prog == B]
    for f in os.listdir(f"{COMP}/.lake/build/lib/lean/Companions"):
        t = f"{lib}/{f}"
        if os.path.lexists(t): os.remove(t)
        if f.endswith(".olean") and f[:-6] not in chain: os.symlink(f"{COMP}/.lake/build/lib/lean/Companions/{f}", t)
    for m_ in chain: open(f"{srcs}/{m_}.lean", "w").write(text if m_ == module(prog) else source(m_))
    steps = [["lean", f"--root={d}/src", "-o", f"{lib}/{m_}.olean", f"{srcs}/{m_}.lean"] for m_ in chain] + [[f"{SVM}/bin/lean-svm", "build", f"Companions.{m_}", f"Companions.{m_}.entrypoint", "-o", out[f]] for m_, f in ((F, TWO[0]), (O, TWO[1]))]
    q = shlex.split(os.environ["HEAVY"]) + ["--name", f"po-mut-{name}", "--"] if os.environ.get("HEAVY") else []
    # not from COMP: `lean-svm build` looks in the .lake of the directory that it runs in first, and would find our unchanged files there
    x = sh(q + ["bash", "-c", " && ".join(shlex.join(c) for c in steps)], cwd=d, ELAN_TOOLCHAIN=open(f"{COMP}/lean-toolchain").read().strip(), LEAN_PATH=":".join([f"{d}/lib"] + LIBS[:2])); open(f"{d}/build.log", "w").write(x.stdout); shutil.rmtree(f"{d}/lib")
    return out if x.returncode == 0 and all(os.path.exists(y) for y in out.values()) else None

def user_suite(d, prog=None, so=None, UM=UM, only=""):
    """usermarket (or opengate, or orders: `only` names its sections) on the published ELFs, with one of them replaced"""
    ours = f"{d}/ours"; os.makedirs(ours, exist_ok=True); swap = so if isinstance(so, dict) else {FILE[prog] + ".so": so} if prog else {}
    for f in os.listdir(os.environ["ELFS"]):
        t = f"{ours}/{f}"
        if not f.endswith(".so"): continue
        if os.path.lexists(t): os.remove(t)
        os.symlink(swap.get(f) or os.path.abspath(f"{os.environ['ELFS']}/{f}"), t)
    cmd = [f"{COMP}/node_modules/.bin/tsx", f"{COMP}/e2e/litesvm/{UM}.ts"] if UM in (WAITS, GOV, LAU, BOOKS) else ["bash", f"{HERE}/run.sh", UM]
    r = sh(cmd, CORE_SO=os.path.abspath(os.environ["CORE_SO"]), CORE_DIR=os.path.dirname(os.path.abspath(os.environ["CORE_SO"])), OURS_DIR=ours, RISK_SO=f"{ours}/{FILE[R]}.so", ONLY=only); open(f"{d}/{UM}.log", "w").write(r.stdout)
    return {f"{UM}:{n}": x.strip()[:200] for n, x in re.findall(r"^FAIL ([^:\n]+):?(.*)$", r.stdout, re.M)}, ([] if re.search(r"\d+ ok / \d+ failed", r.stdout) else [UM])

def suites(d, progs, elves):
    env = {"CORE_SO": os.environ["CORE_SO"], **elves}; fails, broken = {}, []
    for p in progs:
        for s in SUITES[p]:
            r = sh(["bash", f"{HERE}/run.sh", s], **env); open(f"{d}/{s}.log", "w").write(r.stdout)
            for n, detail in re.findall(r"^FAIL ([^:\n]+):?(.*)$", r.stdout, re.M): fails[f"{s}:{n}"] = detail.strip()[:200]
            if not re.search(rf"\d+ ok, \d+ failed", r.stdout): broken.append(s)
    return fails, broken

SECTIONS = {"DEX": "dex", "BOUNCE": "bounce", "DEAD-UNITS": "bounce", "UNDER": "under", "LIFE": "life", "WHO": "who", "ORD": "order", "REST": "rest", "QUO": "quotes", "JUMP": "jump", "ASK": "ask", "PSH": "askpush", "KIND": "kinds",
    "KEYS": "keys", "LEAVE": "leave", "CAP": "cap", "MAR": "margin", "FORGE": "forge", "PUSH": "push", "PUMP": "push", "SHUT-UP": "push", "LATE": "push", "RUG": "push", "SHUT": "shut", "STR": "strict", "K3": "three", "FORCE": "force", "KEPT": "kept", "WAVE": "wave,wave2", "WAVE3": "wave3", "HALT": "halt", "AGAIN": "again", "NOREC": "norec", "OWN": "force", "HALF": "force", "GAP": "force", "TWO": "two", "CALM": "calm", "BROKE": "calm", "DEAD": "calm", "EDGE": "calm", "LEVER": "lever", "GONE": "gone", "ENDS": "ends"}
def sections(want):
    """the sections of orders.ts that hold these rows; none named (an equivalent mutant): all"""
    return ",".join(sorted({SECTIONS.get(w.split(".")[0], "breaks") for w in want}))

def one(out, name):
    d = f"{out}/{name}"; os.makedirs(d, exist_ok=True)
    real = {SO[p][0]: f"{os.environ['ELFS']}/{SO[p][1]}.so" for p in SO}
    if name == "published":
        fails, broken = suites(d, [R, V], real); f2, b2 = user_suite(d); f3, b3 = user_suite(d, UM=GATE); f4, b4 = user_suite(d, UM=WAITS); f5, b5 = user_suite(d, UM=GOV); f6, b6 = user_suite(d, UM=BOOKS); f8, b8 = user_suite(d, UM=LAU); fails.update(f8); f9, b9 = user_suite(d, UM=CWAITS); fails.update(f9); b8 += b9; fails.update(f5); fails.update(f6); b4 += b5 + b6 + b8; f5, b5 = user_suite(d, UM=GOV); fails.update(f5); b4 += b5; fails.update(f2); fails.update(f3); fails.update(f4); broken += b2 + b3 + b4
        print(f"published ELFs: {len(fails)} failed rows {list(fails)[:8]} {broken} ({ENV.get('NET', 'devnet')} features)", flush=True); return not fails and not broken
    if name == "control":
        for p in SO:
            so = build(d, SO[p][1], O if p == R else p, source(O if p == R else p))
            if not so: print(f"control: BAD, {p} does not build"); return False
            real[SO[p][0]] = so
        fails, broken = suites(d, [R, V], real)
        for um in (ORDERS, UM, GATE, CWAITS):
            f2, b2 = user_suite(d, R, real[SO[R][0]], um); fails.update(f2); broken += b2
        print(f"control (unmodified, uncertified build): {len(fails)} failed rows {list(fails)[:8]} {broken}", flush=True); return not fails and not broken
    _, prog, old, new, want, code, _ = next(x for x in M if x[0] == name)
    src = source(prog)
    if src.count(old) != 1: print(f"{name}: BAD, the text occurs {src.count(old)} times"); return False
    so = (build_both if prog in (B, RULE) else build)(d, name, prog, src.replace(old, new))
    if not so: print(f"{name}: BAD, does not build (see {d}/build.log)"); return False
    if name in USER: fails, broken = user_suite(d, prog, so, SUITE_OF.get(name, UM), sections(want) if SUITE_OF.get(name) == ORDERS and name not in EQUIV else "")
    else: real[SO[prog][0]] = so; fails, broken = suites(d, [prog], real)
    hit = [f for f in fails if any(f.split(":", 1)[1].startswith(w) for w in want)]
    status = "killed" if hit else ("BROKEN" if broken else "other-rows" if fails else ("equivalent" if name in EQUIV else "SURVIVED"))
    json.dump({"name": name, "status": status, "where": where(prog, old, new), "hit": hit, "fails": fails, "broken": broken}, open(f"{d}/result.json", "w"), indent=1)
    print(f"{name}: {status}; named: {', '.join(hit[:4]) or 'none'}; all failed ({len(fails)}): {', '.join(list(fails)[:4]) or 'none'}{' BROKEN ' + str(broken) if broken else ''}", flush=True)
    return status in ("killed", "equivalent")

# survivors of the first run (suites as they were at 48394c734): "a" = another check refuses the same case, "b" = no row covered it
FIRST = {"um_agree": "b", "rc_core_key": "b", "rc_lpwd_cover": "b", "rc_exit_quote": "b", "ltv_holder_owner": "b", "ltv_holder_cfg": "b", "ltv_lp_auth": "b",
  "pw_two_near_short_owed": "b", "po_round_buy": "b", "po_round_sell": "b", "po_ask_ends_orders": "b", "po_pyth_delay": "b", "po_rest_window": "b", "po_rest_outside": "b",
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
    had = {l.split("\t")[0]: l for l in open(tsv).read().splitlines()[1:]} if os.path.exists(tsv) else {}   # not run this time: the row stays
    rows = ["mutant\tfile:line\tkilling row\texpected code\tstatus\tmutant answered\tfirst run\twhat a missing guard allows"]
    for name, prog, old, new, want, code, allows in M:
        f = f"{out}/{name}/result.json"
        if name in had and not os.path.exists(f): rows.append(had[name]); continue
        r = json.load(open(f)) if os.path.exists(f) else {"status": "not run", "hit": [], "fails": {}}
        rows.append("\t".join([name, where(prog, old, new), ", ".join(r["hit"][:3]) or "-", code, r["status"], answer(r), FIRST.get(name, "killed") if name not in EQUIV else "a: " + EQUIV[name], allows]))
    open(tsv, "w").write("\n".join(rows) + "\n")

if __name__ == "__main__":
    out = os.path.abspath(sys.argv[1]); names = sys.argv[2:]
    if names[:1] == ["--table"]: table(out, os.path.abspath(names[1])); sys.exit(0)
    names = names or [x[0] for x in M]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as pool: ok = list(pool.map(lambda n: one(out, n), names))
    sys.exit(0 if all(ok) else 1)
