#!/bin/bash
# Test-only variants of Companions/Launcher.lean (v6; v6 one-site mutants listed in the python block) for fail-first evidence (never deployed outside the local simnet):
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
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/Launcher.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.Launcher',f'namespace Companions.Variants.{name}').replace('end Companions.Launcher',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:60]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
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
    checkOracleLeg cData qType (aData + OracleAdapter.AdpOff.quoteFeedOwner) (aData + OracleAdapter.AdpOff.quoteFeedId)
      ((flags &&& OracleAdapter.FLAG_PIN_QFID) != 0)
""", "  -- (mutant: quote leg unchecked, as in v5)\n")])
variant('NoFidPin', [("""  if ftype == OracleAdapter.FEED_PYTH_V2 then
    SolanaM.require (pinned && !(← keyIsZero fidPtr)) LErr.feedNotPinned
""", "  -- (mutant: Pyth feed-id pin not required)\n")])
variant('NoLegType', [("""  SolanaM.require (ftype == OracleAdapter.FEED_PYTH_V2 || ftype == OracleAdapter.FEED_CHAINLINK ||
                   ftype == OracleAdapter.FEED_SWITCHBOARD) LErr.feedNotAllowed
""", "  -- (mutant: Custom leg type allowed)\n")])
variant('NoOracleTerms', [("""  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxFeedAge) <= canonMaxAge anyPyth) LErr.oracleTerms
  SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.maxConfBps) <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  SolanaM.require ((flags &&& OracleAdapter.FLAG_HYBRID_AH) == 0) LErr.oracleTerms
  let alpha ← loadU64 aData OracleAdapter.AdpOff.ewmaAlphaBps
  requireEwmaTerms alpha (← loadU64 aData OracleAdapter.AdpOff.ewmaMaxDevBps)
  if alpha > 0 then
    SolanaM.require ((← loadU64 aData OracleAdapter.AdpOff.ewmaPrice) == 0) LErr.oracleTerms
""", "  let _ := anyPyth -- (mutant: adapter age/conf/hybrid/EWMA terms unchecked)\n")])
variant('NoRelayTerms', [("""  let age ← loadU64 rData FeedRelay.CfgOff.maxSourceAge
  SolanaM.require (age >= 1 && age <= canonMaxAge (sType == OracleAdapter.FEED_PYTH_V2)) LErr.oracleTerms
  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.maxConfBps) <= CANON_MAX_CONF_BPS) LErr.oracleTerms
  requireEwmaTerms (← loadU64 rData FeedRelay.CfgOff.ewmaAlphaBps) (← loadU64 rData FeedRelay.CfgOff.ewmaMaxDevBps)
  let mult ← loadU64 rData FeedRelay.CfgOff.multBps
  SolanaM.require (mult >= CANON_MIN_MULT_BPS && mult <= CANON_MAX_MULT_BPS) LErr.oracleTerms
  let fdt ← loadU64 rData FeedRelay.CfgOff.minFundDt
  SolanaM.require (fdt >= CANON_MIN_FUND_DT && fdt <= CANON_MAX_FUND_DT) LErr.oracleTerms
  SolanaM.require (fdt < (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms
""", "  -- (mutant: relay birth terms unchecked, as in v5)\n")])
variant('NoStaleBound', [("  SolanaM.require (fdt < (← loadU64 mData MktOff.maxStaleness)) LErr.oracleTerms\n", "  -- (mutant: minFundDt < maxStaleness not required)\n")])
variant('NoLiveBind', [("  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.totalShares) > PercolatorVault.DEAD_PV_SHARES) LErr.vaultEmpty\n", "  -- (mutant: bind to an empty vault allowed)\n")])
variant('NoLiveDist', [("  return (if ts > PercolatorVault.DEAD_PV_SHARES then 2 else 1)\n", "  return (if ts >= 0 then 2 else 1) -- (mutant: dead-only vault counts as live)\n")])
variant('NoVaultPin', [("  requireKeyEq (vData + PercolatorVault.PvOff.vaultPortfolio) recPfl LErr.badVault\n", "  -- (mutant: Distribute's vault account not tied to the bound portfolio)\n")])
variant('NoDrip', [("  let num := if dt < w then dt else w\n", "  let num := w -- (mutant: the whole bucket at once, as in v5)\n")])
variant('NoVersion', [("  SolanaM.require ((← loadU8 (AccountView.dataPtr cfg) CfgOff.version) == LAUNCHER_VERSION) LErr.badVersion\n", "  -- (mutant: cfg version unchecked)\n")])
variant('NoTerminalLp', [("  let toProto := !bufOk && vs == 0\n", "  let toProto := false -- (mutant: LP bucket held forever on a terminal unbound market)\n")])
variant('NoDripFloor', [("  SolanaM.require (lpDripSlots >= minLpLockup && lpDripSlots <= LP_DRIP_MAX) LErr.badParams\n", "  -- (mutant: lpDripSlots range removed)\n")])
PY
for v in ${VARIANTS:-Stub NoSkip NoBufPin NoLpPin NoInitAuth NoBindAuth NoEscrow NoOraclePin NoGatePin NoLockupFloor NoExecCheck NoVaultCap NoVaultLockup NoQuotePin NoFidPin NoLegType NoOracleTerms NoRelayTerms NoStaleBound NoLiveBind NoLiveDist NoVaultPin NoDrip NoVersion NoTerminalLp NoDripFloor}; do
  lake build Companions.Variants.$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/launcher_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/*.so
