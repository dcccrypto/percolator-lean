#!/bin/bash
# Test-only variants of Companions/Launcher.lean (v10 r12; r12 identity / launch-staleness mutants after VnBand199; r11 mutants at the end of the python block; UrGrace3x retired in r11: at the
# canonical maxAge 60 it equals the r11 grace maxAge + 120 s; one-site mutants listed in the python block; ELFs build/launcher12_<name>.so) for fail-first evidence (never deployed outside the local simnet):
#  stub     = before Distribute existed (op 2 -> invalidInstruction): the e2e Distribute rows must go RED
#  noskip   = mutant without the zero-share guards (Core reads amount 0 as "all"): the dust row D3 must go RED
#  nobufpin = mutant without the bufferAuth = IM buf_pool PDA pin: the L1 buffer-auth rows must go RED
#  nolppin  = mutant without the Distribute lpPfl == record.lpPortfolio check: D1.lp-portfolio-not-bound must go RED
# v5 (council lean-launcher-r1 fixes), one mutant per fix:
#  noinitauth  = F2 upgrade-authority check removed: L0.init-by-stranger must go RED
#  nobindauth  = F1 protocolOwner signature on BindVault removed: V0.bind-by-stranger / bind-by-creator must go RED
#  novaultterms= F1/F4 public + lockup terms removed: V0.private-vault / zero-lockup-vault (and the skim) must go RED
#  noescrow    = F3 creator takes the undeliverable legs again (v3 remainder): E1 rows must go RED
#  nooraclepin = F5 oracleAuth pin at launch removed: L1.oracle-auth-* must go RED
#  nogatepin   = BetaGate hook without the GateCfg pin: betagate H1.substituted-gate-cfg must go RED
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
import re
src=open('Companions/Launcher.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.Launcher',f'namespace Companions.Variants.{name}').replace('end Companions.Launcher',f'end Companions.Variants.{name}')
    for old,new in pairs:
        if old not in s:   # lane lean-launcher-fix14: Launcher.lean comments were removed; match the anchor's code only, and only if unique
            old = '\n'.join(re.sub(r'\s+--.*$', '', l) for l in old.split('\n') if not l.strip().startswith('--'))
            assert s.count(old) == 1, (name, 'comment-free anchor not unique', s.count(old), old[:60])
        assert old in s, (name, old[:60]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
D="    let d := unverifyDecideU live k p spot\n"
GOOD="  let good := sOk && cg <= (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN)\n"
HALT="  if (← loadU8 rData FeedRelay.CfgOff.halt) != 0 then return (READ_UNREADABLE, 0)\n"
OPLIM="  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness)\n"
VNR="  return verifiedRuleU live k p spot\n"
PG="(pastGraceU curTs pubTime (graceAgeU maxAge))"
def inl(band): return f"    let d := if k == READ_UNREADABLE then UM_STRIP_UNREADABLE else if k == READ_OK && !({band}) then UM_STRIP_BAND else UM_KEEP"
variant('Stub', [("  else if op == 2 then handleDistribute input\n", "  -- (stub: Distribute not implemented yet)\n")])
variant('NoSkip', [("""  if protoAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg protoAmt
      (AccountView.keyPtr mrec) bump
""", """  cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg protoAmt
      (AccountView.keyPtr mrec) bump
"""), ("  if cAmt > 0 then\n    cpiClaimReward", "  if true then\n    cpiClaimReward")])
variant('NoBufPin', [("""  verifyBufPoolPda (AccountView.keyPtr mkt) (← loadU64 cData CfgOff.bufCooldown)
    (← loadU64 cData CfgOff.bufDelay) (← loadU8 ix.ptr LaunchIx.bufBump)
    (cData + CfgOff.insModuleProg) (ix.ptr + LaunchIx.bufferAuth)
""", "  -- (mutant: bufferAuth pin removed)\n")])
variant('NoLpPin', [("  requireKeyEq (AccountView.keyPtr lpPfl) recPfl LErr.badVault\n", "  -- (mutant: lpPortfolio pin removed)\n")])
variant('NoInitAuth', [("  requireUpgradeAuthority launcherProg programData authority progId\n", "  -- (mutant: upgrade-authority check removed)\n")])
variant('NoBindAuth', [("""  SolanaM.require (← AccountView.isSigner binder) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr binder) (cData + CfgOff.protocolOwner) LErr.notAuthorized
""", "  -- (mutant: protocolOwner signature removed)\n")])
variant('NoEscrow', [("  let cAmt := planCreator a pb bb lb\n", "  let cAmt := a + held - pAmt - bAmt - lAmt - xAmt -- (mutant: v3 remainder to the creator)\n"),
  ("  let heldNew := planHeld a held lb toProto lpOk num w\n", "  let heldNew : UInt64 := 0 -- (mutant: nothing held)\n")])
variant('NoOraclePin', [("""  if oClass == 0 then
    verifyPda3 OracleAdapter.TAG_ORAC_AUTH (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.oracleAdapterProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter
  else
    SolanaM.require (oClass == 1) LErr.badAdapter
    SolanaM.require (!(← keyIsZero (cData + CfgOff.feedRelayProg))) LErr.badAdapter
    verifyPda3 FeedRelay.TAG_FRLY (ix.ptr + LaunchIx.oracleCfg) oBump
      (cData + CfgOff.feedRelayProg) (AccountView.keyPtr oracleAuth) LErr.badAdapter
""", "  -- (mutant: oracleAuth pin removed)\n")])
variant('NoGatePin', [("    requireKeyEq (AccountView.keyPtr gateCfg) (cData + CfgOff.betaGateProg) LErr.gateMismatch   -- the pinned GateCfg\n", "    -- (mutant: GateCfg pin removed)\n")])
# --- v5 fix sites split so each has its own one-site mutant (Clerk-Skeptic r2 #6)
variant('NoLockupFloor', [("  SolanaM.require (minLpLockup >= LP_LOCKUP_FLOOR && minLpLockup <= PercolatorVault.MAX_PV_LOCKUP) LErr.badParams\n", "  -- (mutant: minLpLockup range removed)\n")])
variant('NoExecCheck', [("""  SolanaM.require (← AccountView.isExecutable percProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable imProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable oaProg) LErr.badParams
  SolanaM.require (← AccountView.isExecutable pvProg) LErr.badParams
""", "  -- (mutant: pinned-program executable checks removed)\n")])
variant('NoVaultCap', [("  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.depositCap) == 0) LErr.badVault\n", "  -- (mutant: public-vault term removed)\n")])
variant('NoVaultLockup', [("  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.lockupSlots) >= (← loadU64 cData CfgOff.minLpLockup)) LErr.badVault\n", "  -- (mutant: vault lockup term removed)\n")])
# --- v6 (council lean-launcher-r2, FeedRelay r1 #3): one mutant per fix site
variant('NoQuotePin', [("""  if hasQuote then
    checkOracleLeg cData g qIdx qType (aData + OracleAdapter.AdpOff.quoteFeed) (aData + OracleAdapter.AdpOff.quoteFeedOwner)
      (aData + OracleAdapter.AdpOff.quoteFeedId) ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0) qFeed
""", "  -- (mutant: quote leg unchecked, as in v5)\n")])
variant('NoFidPin', [("""  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (pinned && !(← keyIsZero fidPtr)) LErr.feedNotPinned
""", "  -- (mutant: Pyth feed-id pin not required)\n")])
variant('NoLegType', [("""    (feed : AccountView) : SolanaM Unit := do
  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
""", "    (feed : AccountView) : SolanaM Unit := do\n  -- (mutant: Custom leg type allowed)\n")])
variant('NoOracleTerms', [("""  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) == canonMaxAge anyPyth) LErr.oracleTerms
  let mcb ← loadU64 aData OracleAdapter.AdpOff.maxConfBps
  SolanaM.require (mcb >= CANON_MIN_CONF_BPS && mcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  SolanaM.require ((flags &&& OracleAdapter.FLAG_HYBRID_AH) == 0) LErr.oracleTerms
  let alpha ← loadU64 aData OracleAdapter.AdpOff.ewmaAlphaBps
  requireEwmaTerms alpha (← loadU64 aData OracleAdapter.AdpOff.ewmaMaxDevBps) (← loadU64 mData MktOff.maxMoveBps)
""", "  let _ := anyPyth\n  let alpha ← loadU64 aData OracleAdapter.AdpOff.ewmaAlphaBps -- (mutant: adapter age/conf/hybrid/EWMA terms unchecked)\n")])
variant('NoRelayTerms', [("""  SolanaM.require (age == canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms
  let rcb ← loadU64 rData FeedRelay.CfgOff.maxConfBps
  SolanaM.require (rcb >= CANON_MIN_CONF_BPS && rcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  requireEwmaTerms (← loadU64 rData FeedRelay.CfgOff.ewmaAlphaBps) (← loadU64 rData FeedRelay.CfgOff.ewmaMaxDevBps)
    (← loadU64 mData MktOff.maxMoveBps)
  let mult ← loadU64 rData FeedRelay.CfgOff.multBps
  SolanaM.require (mult >= CANON_MIN_MULT_BPS && mult <= CANON_MAX_MULT_BPS) LErr.oracleTerms
  let fdt ← loadU64 rData FeedRelay.CfgOff.minFundDt
  SolanaM.require (fdt >= CANON_MIN_FUND_DT && fdt <= CANON_MAX_FUND_DT) LErr.oracleTerms
  SolanaM.require (fdt * 2 <= (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms
""", "  let rcb ← loadU64 rData FeedRelay.CfgOff.maxConfBps -- (mutant: relay birth terms unchecked, as in v5)\n")])
variant('NoStaleBound', [("  SolanaM.require (fdt * 2 <= (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms\n", "  -- (mutant: minFundDt < maxStaleness not required)\n")])
variant('NoLiveBind', [("  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.totalShares) >=\n    PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES) LErr.vaultEmpty\n", "  -- (mutant: bind to an empty vault allowed)\n")])
variant('NoLiveDist', [("  return (if ts >= PercolatorVault.DEAD_PV_SHARES + LP_MIN_LIVE_SHARES then 2 else 1)\n", "  return (if ts >= 0 then 2 else 1) -- (mutant: dead-only vault counts as live)\n")])
variant('NoVaultPin', [("  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) recPfl LErr.badVault\n", "  -- (mutant: Distribute's vault account not tied to the bound portfolio)\n")])
variant('NoDrip', [("  let num := if dtw < cap then dtw else cap\n", "  let num := w -- (mutant: the whole bucket at once, as in v5)\n")])
variant('NoVersion', [("  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == LAUNCHER_VERSION) LErr.badVersion\n", "  -- (mutant: cfg version unchecked)\n")])
variant('NoTerminalLp', [("  let toProto := !bufOk && vs != 2\n", "  let toProto := false -- (mutant: LP bucket held forever on a terminal unbound market)\n")])
variant('NoDripFloor', [("  SolanaM.require (lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams\n", "  -- (mutant: lpDripSlots range removed)\n")])
# --- v7 (council lean-launcher-r3): one mutant per fix site
variant('NoRegistry', [("  SolanaM.require ((← legState g idx keyPtr ownerPtr ftype fidPtr feed) == 0) LErr.feedNotRegistered\n", "  -- (mutant: adapter legs need no registry entry, as in v6)\n")])
variant('NoRelayRegistry', [("""  SolanaM.require ((← legState g sIdx (rData + FeedRelay.CfgOff.sourceAccount) (rData + FeedRelay.CfgOff.sourceOwner) sType
    (rData + FeedRelay.CfgOff.sourceFeedId) src) == 0) LErr.feedNotRegistered
""", "  -- (mutant: relay source needs no registry entry, as in v6)\n")])
variant('NoPushPda', [("    verifyPushPda shard fid (← loadU8 ix.ptr 4) (cData + CfgOff.pythPushProg) (AccountView.keyPtr feed)\n", "    -- (mutant: any Pyth-owned account can be registered)\n")])
variant('NoCtlDrift', [("  if (← loadU8 e EntOff.status) != 1 then return 1\n  ctlState feed ftype e\n", "  if (← loadU8 e EntOff.status) != 1 then return 1\n  pure 0 -- (mutant: controller / owner / format drift ignored)\n")])
variant('NoRetire', [("  if (← loadU8 e EntOff.status) != 1 then return 1\n  ctlState feed ftype e\n", "  ctlState feed ftype e -- (mutant: retired entries still count)\n")])
variant('NoStillValid', [("  SolanaM.require (bad != 0) LErr.stillValid\n", "  -- (mutant: Unverify of a still-valid market allowed)\n")])
variant('NoMarkTerms', [("  -- v7 (r3 #3): the Core mark terms the creator chose at launch are canonical (v8: checked first; the mark check uses maxMoveBps)\n  checkMarkTerms mData\n", "  -- (mutant: Core mark terms unchecked, as in v6)\n")])
variant('NoFundStep', [("  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.fundingBpsPerStep) <= CANON_MAX_FUND_STEP_BPS) LErr.markTerms\n", "  -- (mutant: adapter fundingBpsPerStep unchecked)\n")])
variant('NoDeadShares', [("  SolanaM.require (owned == (← loadU64 vData PercolatorVault.PvOff.totalShares)) LErr.deadShares\n", "  let _ := owned -- (mutant: dead shares not accounted, as in v6)\n")])
variant('NoDripCap', [("  let num := if dtw < cap then dtw else cap\n", "  let num := dtw -- (mutant: an idle gap pays up to the whole bucket, as in v6)\n")])
variant('NoDripSteps', [("  SolanaM.require (lpDripSlots >= LP_DRIP_MIN_STEPS * minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams\n", "  SolanaM.require (lpDripSlots >= minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams -- (mutant: v6 floor)\n")])
variant('NoTerminalLive', [("  let toProto := !bufOk && vs != 2\n", "  let toProto := !bufOk && vs == 0 -- (mutant: a dead-only vault keeps the bucket, as in v6)\n")])
variant('NoStaleHalf', [("  SolanaM.require (fdt * 2 <= (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms\n", "  SolanaM.require (fdt < (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms -- (mutant: v6 bound)\n")])
# --- v8 (council lean-launcher-r4): one mutant per fix site
variant('NoMarkSync', [("  SolanaM.require (withinStepU p spot mv) LErr.markOffFeed\n", "  -- (mutant: the Core mark is not compared with the feed, as in v7)\n")])
variant('NoEwmaSync', [("  if ewma != 0 then\n    SolanaM.require (ewma == rawBase) LErr.markOffFeed\n", "  let _ := (ewma, rawBase) -- (mutant: a seeded EWMA is not compared with the feed)\n")])
variant('NoRelaySync', [("  checkMarkSynced mData spot 0 spot curSlot\n    (markAgeLimitU 1 (← loadU64 mData MktOff.maxStaleness))\n", "  let _ := (spot, curSlot) -- (mutant: relay class mark not compared with the source)\n")])
variant('NoPinnableReg', [("  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable\n  requireAllowedOwner cData (AccountView.ownerPtr feed)\n", "  requireAllowedOwner cData (AccountView.ownerPtr feed) -- (mutant: Chainlink / Switchboard registrable, as in v7)\n")])
variant('NoPinnableLeg', [("  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable\n  requireAllowedOwner cData ownerPtr\n", "  requireAllowedOwner cData ownerPtr -- (mutant: Chainlink / Switchboard legs reach the registry check, as in v7)\n")])
variant('NoLegConf', [("  SolanaM.require (c <= (← mulDiv64 p maxConfBps BPS_DEN)) LErr.markOffFeed\n", "  let _ := c -- (mutant: the leg confidence is not bounded at Activate)\n")])
variant('NoRefreshAuth', [("""  SolanaM.require (← AccountView.isSigner owner) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr owner) (cData + CfgOff.protocolOwner) LErr.notAuthorized
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr feed)""", """  -- (mutant: anyone may re-attest)
  checkRegistry reg cfg progId
  let g := AccountView.dataPtr reg
  let idx := (← loadU8 ix.ptr 1).toUInt64
  SolanaM.require (idx < (← loadU64 g RegOff.count)) LErr.badRegistry
  let e := g + RegOff.entries + idx * EntOff.size
  requireKeyEq (AccountView.keyPtr feed)""")])
# --- v9 (council lean-launcher-r5): one mutant per fix site (call sites, so the theorems about the pure checks still compile)
variant('NoResolution', [("  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution\n", "  -- (mutant: no clamp resolution at Activate, as in v8)\n")])
variant('NoHalfResolution', [("  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution\n", "  SolanaM.require (stepU p mv >= 1 && stepU spot mv >= 1) LErr.markResolution -- (mutant: full step only, not the halved one)\n")])
variant('NoEwmaEq', [("  if ewma != 0 then\n    SolanaM.require (ewma == rawBase) LErr.markOffFeed\n", "  if ewma != 0 then\n    SolanaM.require (withinStepU ewma rawBase mv) LErr.markOffFeed -- (mutant: v8 one-step EWMA band)\n")])
variant('NoEwmaReach', [("  SolanaM.require (mv <= CANON_MAX_MOVE_BPS && ewmaTermsU alpha maxDev mv) LErr.oracleTerms\n", """  if alpha > 0 then -- (mutant: v8 EWMA floors alpha >= 100, maxDev off or >= 10, no reach rule)
    SolanaM.require (alpha >= 100 && alpha <= BPS_DEN) LErr.oracleTerms
    SolanaM.require (maxDev == 0 || (maxDev >= CANON_MIN_DEV_BPS && maxDev <= BPS_DEN)) LErr.oracleTerms
  let _ := mv
""")])
variant('NoEwmaBand', [("  if ewma != 0 then\n    SolanaM.require (ewma == rawBase) LErr.markOffFeed\n", "  if ewma != 0 then\n    SolanaM.require (withinStepU rawBase ewma (mv >>> 1)) LErr.markOffFeed -- (mutant: v9 half-step EWMA band; v10 added the confidence clause)\n")])
variant('NoStatus', [("  SolanaM.require ((← loadU8 mData MktOff.status) == STATUS_ACTIVE) LErr.mktNotActive\n", "  -- (mutant: Core status not read at Activate, as in v8)\n")])
variant('NoUnverifyMark', [("  else if op == 9 then handleUnverifyMark input\n", "  -- (mutant: no UnverifyMark op, as in v8)\n")])
variant('NoUmLive', [("  SolanaM.require (!live) LErr.stillValid\n", "  let _ := live -- (mutant: UnverifyMark of a healthy market allowed)\n")])
variant('NoUmMkt', [("!= 0) LErr.stillValid\n  requireKeyEq (AccountView.keyPtr mkt) (rData + RecOff.market) LErr.mktMismatch\n", "!= 0) LErr.stillValid\n  -- (mutant: UnverifyMark reads any market account)\n")])
variant('NoUmStatus', [("  let live := markLiveU st p mv age lim\n", "  let live := p ≤ CANON_MAX_MARK && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && headroomU p mv -- (mutant: Core status not read)\n")])
variant('NoRelayPyth', [("  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2) LErr.notPinnable\n", "  -- (mutant: relay source type not limited to Pyth here)\n")])
# --- v10 (council lean-launcher-r6): one mutant per fix site
variant('NoUmAge', [("  let live := markLiveU st p mv age lim\n", "  let live := markLiveU st p mv 0 lim -- (mutant: mark age ignored by UnverifyMark, as in v9)\n")])
variant('NoUmCeiling', [("  let live := markLiveU st p mv age lim\n", "  let live := st == STATUS_ACTIVE && p ≤ MAX_PRICE && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && headroomU p mv -- (mutant: no ceiling headroom in Op 9)\n")])
variant('NoUmHeadroom', [("  let live := markLiveU st p mv age lim\n", "  let live := st == STATUS_ACTIVE && p ≤ CANON_MAX_MARK && mv ≤ CANON_MAX_MOVE_BPS && age ≤ lim && resolvedU p mv -- (mutant: v9 resolution threshold in Op 9)\n")])
variant('UmAgeTight', [("  let live := markLiveU st p mv age lim\n", "  let live := markLiveU st p mv (age * 1000) lim -- (mutant: a near-zero mark age makes a healthy market unverifiable)\n")])
variant('RelayAge150', [("  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness)\n", "  let lim := markAgeLimitU 0 0 -- (mutant: the adapter limit 150 for the relay class strips honest relay holds)\n"),
  ("    (markAgeLimitU 1 (← loadU64 mData MktOff.maxStaleness))\n", "    (markAgeLimitU 0 0) -- (mutant: relay Activate at the adapter limit)\n")])
variant('RelayAgeNoCap', [("  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness)\n", "  let ms ← loadU64 mData MktOff.maxStaleness\n  let lim := if cls == 1 then ms else CANON_MAX_MARK_AGE -- (mutant: relay limit at maxStaleness, no room before Op 14)\n")])
variant('NoActCeiling', [("  SolanaM.require (p <= CANON_MAX_MARK && spot <= CANON_MAX_MARK) LErr.markHeadroom\n", "  -- (mutant: no ceiling headroom at Activate, as in v9)\n")])
variant('NoActAge', [("  SolanaM.require (markAgeU curSlot (← loadU64 mData MktOff.lastOracleSlot) <= lim) LErr.markStale\n", "  let _ := (curSlot, lim) -- (mutant: mark age not read at Activate, as in v9)\n")])
variant('NoResHeadroom', [("  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution\n", "  SolanaM.require (resolvedU p mv && resolvedU spot mv) LErr.markResolution -- (mutant: v9 bare threshold)\n")])
variant('NoSpotHeadroom', [("  SolanaM.require (headroomU p mv && headroomU spot mv) LErr.markResolution\n", "  SolanaM.require (headroomU p mv) LErr.markResolution -- (mutant: spot-side clause dropped)\n")])
# --- v10 r7 (council lean-launcher-r7): one mutant per fix site (call sites, so the theorems still compile)
variant('NoUmDeviation', [("  if live && n >= 5 then\n", "  if false then -- (mutant: UnverifyMark has no deviation rule, as in v10)\n")])
variant('NoUmFeedKey', [("  requireKeyEq (AccountView.keyPtr oc) (rData + RecOff.adapterCfg) LErr.badAdapter\n  if (← loadU8 rData RecOff.oracleClass) == 1", "  -- (mutant: Op 9 / verifiedNow take any oracle cfg account)\n  if (← loadU8 rData RecOff.oracleClass) == 1")])
variant('NoUmQuote', [("  adapterRead ocData f0 f1\n", "  adapterRead ocData f0 f0 -- (mutant: the quote leg's account is not the quote feed)\n")])
variant('NoUmClass', [("  if (← loadU8 rData RecOff.oracleClass) == 1 then relayClassRead cData oc f0\n", "  if false then relayClassRead cData oc f0 -- (mutant: relay class read as an adapter)\n")])
# --- v10 r8 (council lean-launcher-r8): the distance band (call sites, so the theorems still compile)
variant('UmDevR7', [(D, "    let d := if k == READ_UNREADABLE then UM_STRIP_UNREADABLE else if k == READ_OK && !(decide (distU p spot ≤ (150 : UInt64) * stepU p (mv >>> 1))) then UM_STRIP_BAND else UM_KEEP -- (mutant: r7 trackingU, 150 slots of catch-up)\n")])
variant('BandLoose', [(D, "    let d := if k == READ_UNREADABLE then UM_STRIP_UNREADABLE else if k == READ_OK && !(p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 400 * spot) then UM_STRIP_BAND else UM_KEEP -- (mutant: band 400 bps)\n")])
variant('BandTight', [(D, "    let d := if k == READ_UNREADABLE then UM_STRIP_UNREADABLE else if k == READ_OK && !(p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 100 * spot) then UM_STRIP_BAND else UM_KEEP -- (mutant: band 100 bps)\n")])
variant('VnNoBand', [("  return verifiedRuleU live k p spot\n", "  let _ := spot\n  return live && k == READ_OK -- (mutant: verifiedNow ignores the band, r7 InitTranche)\n")])
variant('VnNoCfgKey', [("  requireKeyEq (rData + RecOff.cfg) (AccountView.keyPtr lcfg) LErr.cfgMismatch\n  if !(← instanceBound", "  -- (mutant: verifiedNow takes any launcher cfg)\n  if !(← instanceBound")])
# --- v10 r9 (council lean-launcher-r9 #1, #4): band edges / one-sided band (Op 9 call site), verifiedNow conjuncts, the unreadable-strip sites
variant('Band201', [(D, inl('p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 201 * spot') + " -- (mutant: band 201 bps)\n")])
variant('Band199', [(D, inl('p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 199 * spot') + " -- (mutant: band 199 bps)\n")])
variant('BandOneSidedHi', [(D, inl('p ≤ MAX_PRICE && spot ≤ MAX_PRICE && (if p ≥ spot then p - spot else 0) * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * spot') + " -- (mutant: only a mark ABOVE the source counts)\n")])
variant('BandOneSidedLo', [(D, inl('p ≤ MAX_PRICE && spot ≤ MAX_PRICE && (if spot ≥ p then spot - p else 0) * BPS_DEN ≤ CANON_MAX_MARK_DEV_BPS * spot') + " -- (mutant: only a mark BELOW the source counts)\n")])
variant('UmNoUnreadable', [(D, "    let d := if k == READ_OK && !markBandU p spot then UM_STRIP_BAND else UM_KEEP -- (mutant: r8, an unreadable price keeps the label)\n")])
variant('UmGapStrips', [(D, "    let d := if k != READ_OK || !markBandU p spot then UM_STRIP_BAND else UM_KEEP -- (mutant: a plain gap strips)\n")])
variant('VnNoLive', [("  if !live then return false\n", "  -- (mutant: verifiedNow without markLiveU)\n"), ("  return verifiedRuleU live k p spot\n", "  return verifiedRuleU true k p spot\n")])
variant('VnGapOk', [("  return verifiedRuleU live k p spot\n", "  return live && k != READ_UNREADABLE && markBandU p spot -- (mutant: verifiedNow admits a gap)\n")])
variant('VnNoCheckCfg', [("  checkCfg lcfg lProg\n  requireKeyEq (rData + RecOff.cfg) (AccountView.keyPtr lcfg) LErr.cfgMismatch\n", "  let _ := lProg -- (mutant: verifiedNow without checkCfg)\n  requireKeyEq (rData + RecOff.cfg) (AccountView.keyPtr lcfg) LErr.cfgMismatch\n")])
variant('UrNoStale', [("  return (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge)) fresh good, if good then pg else 0)\n", "  return (printClassU false fresh good, if good then pg else 0) -- (mutant: past the grace is a gap)\n")])
variant('UrNoGrace', [("(pastGraceU curTs pubTime (graceAgeU maxAge))", "(pastGraceU curTs pubTime maxAge) -- (mutant: no grace, any gap strips)\n   ")])
variant('UrGrace3x', [("(pastGraceU curTs pubTime (graceAgeU maxAge))", "(pastGraceU curTs pubTime (maxAge + maxAge + maxAge)) -- (mutant: grace 3 x maxAge)\n   ")])
variant('UrNoConf', [(GOOD, "  let good := sOk && cg == cg -- (mutant: a wide confidence is readable)\n")])
variant('UrNoRatio', [("  if r == 0 || r > MAX_PRICE then return (READ_GAP, 0)\n", "  SolanaM.require (r > 0 && r <= MAX_PRICE) LErr.markOffFeed -- (mutant: r8, an out-of-range ratio refuses)\n")])
variant('UrNoHalt', [(HALT, "  -- (mutant: the relay halt byte not read)\n")])
variant('UrNoPin', [("  SolanaM.require (← pubkeyEq (AccountView.keyPtr feed) keyPtr) OracleAdapter.OErr.feedMismatch\n", "  -- (mutant: the leg's key not pinned)\n")])
variant('UrNoAgeTest', [("  let fresh := tolyFreshU curTs pubTime maxAge &&", "  let fresh := tolyFreshU curTs pubTime (graceAgeU maxAge) && -- (mutant: the maxAge test at the grace, a gap reads as fresh)\n   ")])
variant('UrWorstBase', [("  let k := worstU kb kq\n", "  let k := kb -- (mutant: the quote leg's class ignored)\n")])
variant('NoConfFloor', [("  SolanaM.require (mcb >= CANON_MIN_CONF_BPS && mcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms\n", "  SolanaM.require (mcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms -- (mutant: v9 one-sided conf bound)\n")])
variant('NoAgeExact', [("  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) == canonMaxAge anyPyth) LErr.oracleTerms\n", "  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) <= canonMaxAge anyPyth) LErr.oracleTerms -- (mutant: v9 one-sided age bound)\n")])
variant('NoRelayConfFloor', [("  SolanaM.require (rcb >= CANON_MIN_CONF_BPS && rcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms\n", "  SolanaM.require (rcb <= CANON_MAX_CONF_BPS) LErr.oracleTerms -- (mutant: v9 one-sided relay conf bound)\n")])
variant('NoRelayAgeExact', [("  SolanaM.require (age == canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms\n", "  SolanaM.require (age >= 1 && age <= canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms -- (mutant: v9 relay age bound)\n")])
# --- v10 r10 (council lean-launcher-r10 #1-#4, owner decision PROD-009): one mutant per new site and per exact edge (call sites)
variant('UrGrace5s', [(PG, "(pastGraceU curTs pubTime (graceAgeU maxAge + 5)) -- (mutant: grace + 5 s)\n   ")])
variant('UrGraceGe', [(PG, "(pubTime ≤ curTs && curTs - pubTime ≥ graceAgeU maxAge) -- (mutant: > vs >= at the grace)\n   ")])
variant('UrGraceFuture', [(PG, "(curTs - pubTime > graceAgeU maxAge) -- (mutant: a publish time ahead of the clock wraps past the grace)\n   ")])
variant('UrConfLt', [(GOOD, "  let good := sOk && cg < (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN) -- (mutant: < vs <= at the conf bound)\n")])
variant('UrConfPlus1', [(GOOD, "  let good := sOk && cg <= (← mulDiv64 (if sOk then pg else 0) maxConfBps BPS_DEN) + 1 -- (mutant: conf bound + 1)\n")])
variant('UrScaleRevert', [(GOOD, "  SolanaM.require sOk OracleAdapter.OErr.badFeedFormat -- (mutant: r10 #1, an unscalable print reverts as in r9)\n" + GOOD)])
variant('UrNoRange', [("  let (sOk, pg, cg) := pythScaleU (← loadU64", "  let (sOk, pg, cg) := pythScaleRawU (← loadU64")])
variant('UrNoSign', [("  if !(rawPrice > 0 && (rawPrice >>> 63) == 0) then (false, 0, 0)\n", "  if rawPrice == 0 then (false, 0, 0) -- (mutant: the i64 sign bit not checked)\n")])
variant('UrRatioStrips', [("  if r == 0 || r > MAX_PRICE then return (READ_GAP, 0)\n", "  if r == 0 || r > MAX_PRICE then return (READ_UNREADABLE, 0) -- (mutant: r9, an out-of-range ratio strips at once)\n")])
variant('UrBadStrips', [("  return (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge)) fresh good, if good then pg else 0)\n", "  return (printClassU (pastGraceU curTs pubTime (graceAgeU maxAge) || !good) fresh good, if good then pg else 0) -- (mutant: r9 PROD-007, one bad print strips at once)\n")])
variant('UrHaltLast', [(HALT, ""), ("    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs\n\n@[noinline] def adapterClassRead",
  "    (← loadU64 rData FeedRelay.CfgOff.maxSourceAge) (← loadU64 rData FeedRelay.CfgOff.maxConfBps) curSlot curTs >>= fun kp =>\n    do if (← loadU8 rData FeedRelay.CfgOff.halt) != 0 then return (READ_UNREADABLE, 0) else return kp -- (mutant: r9 order, the source read first)\n\n@[noinline] def adapterClassRead")])
variant('UmAgeNoGrace', [(OPLIM, "  let lim := markAgeLimitU cls (← loadU64 mData MktOff.maxStaleness) -- (mutant: r9, Op 9 at the 150-slot limit)\n")])
variant('UmAgePlus5', [(OPLIM, "  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness) + 5 -- (mutant: Op 9 limit + 5 slots)\n")])
variant('UmAgeLt', [("  let live := markLiveU st p mv age lim\n  if live && n >= 5 then\n", "  let live := markLiveU st p mv (age + 1) lim -- (mutant: < vs <= at Op 9's age limit)\n  if live && n >= 5 then\n")])
# --- v10 r11 (council lean-launcher-r11 #1 / #3 / #7, owner decisions PROD-009 / PROD-011): call-site mutants of Op 9's state-rule limit and of
# path A's grace (the definitions stay, so the variant's theorems still build)
MS="  let ms ← loadU64 mData MktOff.maxStaleness\n"
variant('UmRelayGraceOld', [(OPLIM, MS + "  let lim := if cls == 1 then markAgeLimitU cls ms else unverifyAgeLimitU cls ms -- (mutant: r10, the relay class at ms - ms/16)\n")])
variant('UmRelayNoHold', [(OPLIM, MS + "  let lim := unverifyAgeLimitU 0 ms -- (mutant: the relay's hold horizon ignored, 316 slots for both classes)\n")])
variant('UmRelayHoldMs', [(OPLIM, MS + "  let lim := if cls == 1 then ms + CANON_GRACE_SLOTS else unverifyAgeLimitU cls ms -- (mutant: the relay's hold horizon taken as ms, not holdDt)\n")])
variant('UmGrace300', [(OPLIM, MS + "  let lim := holdHorizonU cls ms + 300 -- (mutant: r10's 300-slot grace, 114 s at 380 ms slots)\n")])
variant('UmAgeMinus1', [(OPLIM, "  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness) - 1 -- (mutant: grace - 1 slot, 315)\n")])
variant('UmAgePlus1', [(OPLIM, "  let lim := unverifyAgeLimitU cls (← loadU64 mData MktOff.maxStaleness) + 1 -- (mutant: grace + 1 slot, 317)\n")])
variant('UrGrace2x', [(PG, "(pastGraceU curTs pubTime (maxAge + maxAge)) -- (mutant: r9 / r10 grace 2 x maxAge from the publish time)\n   ")])
variant('NoRelayVersion', [("  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelay\n", "  -- (mutant: relay cfg version not checked)\n")])
variant('VnBand201', [(VNR, "  return live && k == READ_OK && (p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 201 * spot) -- (mutant: verifiedNow band 201 bps)\n")])
variant('VnBand199', [(VNR, "  return live && k == READ_OK && (p ≤ MAX_PRICE && spot ≤ MAX_PRICE && distU p spot * BPS_DEN ≤ 199 * spot) -- (mutant: verifiedNow band 199 bps)\n")])
# --- v10 r12 (council lean-launcher-r12 #1 veto, #4): one mutant per identity conjunct, the recorded bump, the relay-class authority, and the
# adapter-class LaunchMarket staleness rule at its edges
variant('IdGoneReverts', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return false\n", "  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) Err.illegalOwner -- (mutant: r11, a gone / foreign market account reverts)\n")])
# r13 (council lean-launcher-r13 G3): the owner part of `ex` alone (size / magic / instance still checked); killed by findings12 X5 (the same
# bytes at the same address under a non-Core owner) and the native check ci/check-launcher-identity-native.lean
variant('IdNoOwner', [("  if !(← pubkeyEq (AccountView.ownerPtr mkt) (cData + CfgOff.percProg)) then return false\n", "  -- (mutant: the market's owner not bound)\n")])
variant('IdNoDex', [("  let dx ← pubkeyEq (mData + MktOff.dex) (cData + CfgOff.dex)\n", "  let dx := true -- (mutant: the dex not bound)\n")])
variant('IdNoMarketId', [("  let mi := (← loadU64 mData MktOff.marketId) == (← loadU64 rData RecOff.marketId)\n", "  let mi := true -- (mutant: the marketId not bound)\n")])
variant('IdNoAuth', [("  let oa ← oracleAuthBound cData rData mData\n", "  let oa := true -- (mutant: the oracle authority not bound)\n")])
variant('IdAuthOneClass', [("  if (← loadU8 rData RecOff.oracleClass) == 1 then\n    pda3Eq FeedRelay.TAG_FRLY", "  if false then -- (mutant: the relay class's authority derived as an adapter PDA)\n    pda3Eq FeedRelay.TAG_FRLY")])
variant('NoStoreBump', [("  storeU8 rData RecOff.oracleBump (← loadU8 (AccountView.dataPtr adp)\n    (if isRelay then FeedRelay.CfgOff.pdaBump else OracleAdapter.AdpOff.pdaBump))\n", "  -- (mutant: Activate does not record the oracleAuth bump)\n")])
LS="  SolanaM.require (launchStaleOkU oClass (← loadU64 ix.ptr LaunchIx.maxStaleness)) LErr.markTerms\n"
variant('NoLaunchStale', [(LS, "  -- (mutant: no adapter-class staleness floor at launch)\n")])
variant('LaunchStale315', [(LS, "  SolanaM.require (oClass != 0 || (← loadU64 ix.ptr LaunchIx.maxStaleness) ≥ 315) LErr.markTerms -- (mutant: floor 315)\n")])
variant('LaunchStale317', [(LS, "  SolanaM.require (oClass != 0 || (← loadU64 ix.ptr LaunchIx.maxStaleness) ≥ 317) LErr.markTerms -- (mutant: floor 317)\n")])
variant('LaunchStaleBoth', [(LS, "  SolanaM.require ((← loadU64 ix.ptr LaunchIx.maxStaleness) ≥ CANON_GRACE_SLOTS) LErr.markTerms -- (mutant: the floor for the relay class too)\n")])
AS="  SolanaM.require (launchStaleOkU (← loadU8 rData RecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness)) LErr.markTerms\n"
variant('ActNoIdentity', [("  SolanaM.require (← instanceBound cData rData mData) LErr.mktMismatch\n", "  -- (mutant: Activate grants without the instance identity)\n")])
variant('ActNoStale', [(AS, "  -- (mutant: no adapter-class staleness floor at Activate)\n")])
variant('ActStale315', [(AS, "  SolanaM.require ((← loadU8 rData RecOff.oracleClass) != 0 || (← loadU64 mData MktOff.maxStaleness) ≥ 315) LErr.markTerms -- (mutant: Activate floor 315)\n")])
variant('ActStaleBoth', [(AS, "  SolanaM.require ((← loadU64 mData MktOff.maxStaleness) ≥ CANON_GRACE_SLOTS) LErr.markTerms -- (mutant: Activate floor for the relay class too)\n")])
variant('VnNoIdentity', [("  if !(← instanceBound (AccountView.dataPtr lcfg) rData mData) then return false\n", "  -- (mutant: verifiedNow without the identity check)\n")])
PY
for v in ${VARIANTS:-Stub NoSkip NoBufPin NoLpPin NoInitAuth NoBindAuth NoEscrow NoOraclePin NoGatePin NoLockupFloor NoExecCheck NoVaultCap NoVaultLockup NoQuotePin NoFidPin NoLegType NoOracleTerms NoRelayTerms NoStaleBound NoLiveBind NoLiveDist NoVaultPin NoDrip NoVersion NoTerminalLp NoDripFloor NoRegistry NoRelayRegistry NoPushPda NoCtlDrift NoRetire NoStillValid NoMarkTerms NoFundStep NoDeadShares NoDripCap NoDripSteps NoTerminalLive NoStaleHalf NoMarkSync NoEwmaSync NoRelaySync NoPinnableReg NoPinnableLeg NoRefreshAuth NoLegConf NoResolution NoHalfResolution NoEwmaEq NoEwmaBand NoEwmaReach NoStatus NoUnverifyMark NoUmLive NoUmMkt NoUmStatus NoRelayPyth NoUmAge NoUmCeiling NoUmHeadroom UmAgeTight NoActCeiling NoActAge NoResHeadroom NoSpotHeadroom NoUmDeviation NoUmFeedKey NoUmQuote NoUmClass UmDevR7 BandLoose BandTight VnNoBand VnNoCfgKey NoConfFloor NoAgeExact NoRelayConfFloor NoRelayAgeExact RelayAge150 RelayAgeNoCap Band201 Band199 BandOneSidedHi BandOneSidedLo UmNoUnreadable UmGapStrips VnNoLive VnGapOk VnNoCheckCfg UrNoStale UrNoGrace UrNoConf UrNoRatio UrNoHalt UrNoPin UrNoAgeTest UrWorstBase UrGrace5s UrGraceGe UrGraceFuture UrConfLt UrConfPlus1 UrScaleRevert UrNoRange UrNoSign UrRatioStrips UrBadStrips UrHaltLast UmAgeNoGrace UmAgePlus5 UmAgeLt UmRelayGraceOld UmRelayNoHold UmRelayHoldMs UmGrace300 UmAgeMinus1 UmAgePlus1 UrGrace2x NoRelayVersion IdGoneReverts IdNoOwner IdNoDex IdNoMarketId IdNoAuth IdAuthOneClass NoStoreBump NoLaunchStale LaunchStale315 LaunchStale317 LaunchStaleBoth ActNoIdentity ActNoStale ActStale315 ActStaleBoth}; do
  lake build Companions.Variants.$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/launcher12_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/launcher12_*.so
