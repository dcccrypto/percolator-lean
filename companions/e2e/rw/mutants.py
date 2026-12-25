#!/usr/bin/env python3
"""Mutants of RiskController, LongTailVault, Launcher (pool waits, Distribute), FeedRelay (source type 4) and PushFeed against the suites of this folder: each removes (or widens) one guard, and a NAMED row must
fail. Builds are uncertified and local only; nothing is written outside OUT_DIR (run.sh bundles into e2e/rw and removes it).
Usage: mutants.py OUT_DIR [NAME ...]        all mutants, or the named ones; `control` = the unmodified programs built the same way,
                                           `published` = the published ELFs
       mutants.py OUT_DIR --table TSV       write the table from the results in OUT_DIR; rows without a result stay as they are
Env: PIN_TREE (the Core tree the companions build against), CORE_SO, ELFS (published add-on ELFs), JOBS (default 2, ~2 GB each)."""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); COMP = os.path.dirname(os.path.dirname(HERE))
R, V, F, P, L = "RiskController", "LongTailVault", "FeedRelay", "PushFeed", "Launcher"
UM = "usermarket"  # the suite for markets on a pusher feed; it takes the add-ons from a folder (OURS_DIR)
SUITES = {R: ["risk-main", "risk-exits", "risk-attacks", "risk-init-auth", "addon-392-risk"], V: ["ltv-main", "addon-392-ltv"]}
SO = {R: ("RISK_SO", "risk_controller"), V: ("LTV_SO", "long_tail_vault")}
FILE = {R: "risk_controller", V: "long_tail_vault", F: "feed_relay", P: "push_feed", L: "launcher"}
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
u("um_crank_fresh", F, *drop("  checkPushFresh cData (AccountView.dataPtr source) curSlot"), ["O3.", "Q3.the-pause-stops-the-mark"], "stale", "the mark follows a price that nobody confirms, also in a pause")
u("um_limit", P, "  let next := limitU lim raw (if nowSlot > ls then nowSlot - ls else 0)", "  let next := limitU 0 raw (if nowSlot > ls then nowSlot - ls else 0)", ["P2.", "P3.", "R3.", "O5.one", "Q1."], "-", "the mark jumps with the pool price: a pump of a minute is paid out in full")
u("um_limit_per_post", P, "  let next := limitU lim raw (if nowSlot > ls then nowSlot - ls else 0)", "  let next := limitU lim raw (if nowSlot > ls then LIM_SLOTS else 0)", ["P3.", "R3.", "Q1."], "-", "each post moves the price by a whole minute's step")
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

v("pf_oldest", P, "let minS ← kthNewestU (buf + Scr.aSlots) nA k", "let minS ← kthNewestU (buf + Scr.aSlots) nA nA", ["N1.", "N3.", "N5."], "-", "one silent pusher makes a fresh price look old: closes that need a new price are refused")
v("pf_newest", P, "let minS ← kthNewestU (buf + Scr.aSlots) nA k", "let minS ← kthNewestU (buf + Scr.aSlots) nA 1", ["N2.", "N3."], "-", "one pusher alone makes an old price look new")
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
def sh(cmd, **kw): return subprocess.run(cmd, env=dict(ENV, **kw), cwd=COMP, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
def source(prog): return open(f"{COMP}/Companions/{prog}.lean").read()
def where(prog, old, new):
    """file:line of the first line the mutant changes"""
    src = source(prog); i = src.index(old); k = 0
    while k < min(len(old), len(new)) and old[k] == new[k]: k += 1
    return f"Companions/{prog}.lean:{src[:i + k].count(chr(10)) + 1}"

def build(d, name, prog, text):
    mod = f"Mut{prog}"; path = ":".join([d] + LIBS); so = f"{d}/{name}.so"
    src = f"{d}/{mod}.lean"   # REUSE=1: only the suites changed, take the program that was built from this same text
    if os.environ.get("REUSE") and os.path.exists(so) and os.path.exists(src) and open(src).read() == text: return so
    open(f"{d}/{mod}.lean", "w").write(text)
    r = sh(["lean", f"--root={d}", "-o", f"{d}/{mod}.olean", f"{d}/{mod}.lean"], LEAN_PATH=path)
    if r.returncode == 0: r = sh([f"{SVM}/bin/lean-svm", "build", mod, f"Companions.{prog}.entrypoint", "-o", so], LEAN_PATH=path)
    open(f"{d}/build.log", "w").write(r.stdout)
    for f in (f"{d}/{mod}.olean",):
        if os.path.exists(f): os.remove(f)
    return so if r.returncode == 0 and os.path.exists(so) else None

def user_suite(d, prog=None, so=None, UM=UM):
    """usermarket (or opengate) on the published ELFs, with one of them replaced"""
    ours = f"{d}/ours"; os.makedirs(ours, exist_ok=True)
    for f in os.listdir(os.environ["ELFS"]):
        t = f"{ours}/{f}"
        if not f.endswith(".so"): continue
        if os.path.lexists(t): os.remove(t)
        os.symlink(so if prog and f == FILE[prog] + ".so" else os.path.abspath(f"{os.environ['ELFS']}/{f}"), t)
    cmd = [f"{COMP}/node_modules/.bin/tsx", f"{COMP}/e2e/litesvm/{UM}.ts"] if UM in (WAITS, GOV, LAU, BOOKS) else ["bash", f"{HERE}/run.sh", UM]
    r = sh(cmd, CORE_SO=os.path.abspath(os.environ["CORE_SO"]), CORE_DIR=os.path.dirname(os.path.abspath(os.environ["CORE_SO"])), OURS_DIR=ours); open(f"{d}/{UM}.log", "w").write(r.stdout)
    return {f"{UM}:{n}": x.strip()[:200] for n, x in re.findall(r"^FAIL ([^:\n]+):?(.*)$", r.stdout, re.M)}, ([] if re.search(r"\d+ ok / \d+ failed", r.stdout) else [UM])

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
        fails, broken = suites(d, [R, V], real); f2, b2 = user_suite(d); f3, b3 = user_suite(d, UM=GATE); f4, b4 = user_suite(d, UM=WAITS); f5, b5 = user_suite(d, UM=GOV); f6, b6 = user_suite(d, UM=LAU); fails.update(f5); fails.update(f6); b4 += b5 + b6; fails.update(f2); fails.update(f3); fails.update(f4); broken += b2 + b3 + b4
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
    if name in USER: fails, broken = user_suite(d, prog, so, SUITE_OF.get(name, UM))
    else: real[SO[prog][0]] = so; fails, broken = suites(d, [prog], real)
    hit = [f for f in fails if any(f.split(":", 1)[1].startswith(w) for w in want)]
    status = "killed" if hit else ("BROKEN" if broken else "other-rows" if fails else "SURVIVED")
    json.dump({"name": name, "status": status, "where": where(prog, old, new), "hit": hit, "fails": fails, "broken": broken}, open(f"{d}/result.json", "w"), indent=1)
    print(f"{name}: {status}; named: {', '.join(hit[:4]) or 'none'}; all failed ({len(fails)}): {', '.join(list(fails)[:4]) or 'none'}{' BROKEN ' + str(broken) if broken else ''}", flush=True)
    return status == "killed"

# survivors of the first run (suites as they were at 48394c734): "a" = another check refuses the same case, "b" = no row covered it
FIRST = {"um_agree": "b", "rc_core_key": "b", "rc_lpwd_cover": "b", "rc_exit_quote": "b", "ltv_holder_owner": "b", "ltv_holder_cfg": "b", "ltv_lp_auth": "b",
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
        rows.append("\t".join([name, where(prog, old, new), ", ".join(r["hit"][:3]) or "-", code, r["status"], answer(r), FIRST.get(name, "killed"), allows]))
    open(tsv, "w").write("\n".join(rows) + "\n")

if __name__ == "__main__":
    out = os.path.abspath(sys.argv[1]); names = sys.argv[2:]
    if names[:1] == ["--table"]: table(out, os.path.abspath(names[1])); sys.exit(0)
    names = names or [x[0] for x in M]
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "2"))) as pool: ok = list(pool.map(lambda n: one(out, n), names))
    sys.exit(0 if all(ok) else 1)
