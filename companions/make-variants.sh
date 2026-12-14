#!/bin/bash
# Test-only variants of Companions/Launcher.lean (v5) for fail-first evidence (never deployed outside the local simnet):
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
variant('NoSkip', [("""  if pAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg pAmt
      (AccountView.keyPtr mrec) bump
""", """  cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg pAmt
      (AccountView.keyPtr mrec) bump
"""), ("  if cAmt > 0 then\n    cpiClaimReward", "  if true then\n    cpiClaimReward")])
variant('NoBufPin', [("""  verifyBufPoolPda (AccountView.keyPtr mkt) (← loadU64 cData CfgOff.bufCooldown)
    (← loadU64 cData CfgOff.bufDelay) (← loadU8 ix.ptr LaunchIx.bufBump)
    (cData + CfgOff.insModuleProg) (ix.ptr + LaunchIx.bufferAuth)
""", "  -- (mutant: bufferAuth pin removed)\n")])
variant('NoLpPin', [("""  if lpOk then
    requireKeyEq (AccountView.keyPtr lpPfl) (rData + RecOff.lpPortfolio) LErr.badVault
""", "  -- (mutant: lpPortfolio pin removed)\n")])
variant('NoInitAuth', [("  requireUpgradeAuthority launcherProg programData authority progId\n", "  -- (mutant: upgrade-authority check removed)\n")])
variant('NoBindAuth', [("""  SolanaM.require (← AccountView.isSigner binder) LErr.notAuthorized
  requireKeyEq (AccountView.keyPtr binder) (cData + CfgOff.protocolOwner) LErr.notAuthorized
""", "  -- (mutant: protocolOwner signature removed)\n")])
variant('NoVaultTerms', [("""  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.depositCap) == 0) LErr.badVault
  SolanaM.require ((← loadU64 vData PercolatorVault.PvOff.lockupSlots) >= (← loadU64 cData CfgOff.minLpLockup)) LErr.badVault
""", "  -- (mutant: vault terms removed)\n")])
variant('NoEscrow', [("  let cAmt := planCreator a pb bb lb\n", "  let cAmt := a + held - pAmt - bAmt - lAmt -- (mutant: v3 remainder to the creator)\n"),
  ("  let heldNew := planHeld a held lb lpOk\n", "  let heldNew : UInt64 := 0 -- (mutant: nothing held)\n")])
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
PY
for v in ${VARIANTS:-Stub NoSkip NoBufPin NoLpPin NoInitAuth NoBindAuth NoVaultTerms NoEscrow NoOraclePin NoGatePin}; do
  lake build Companions.Variants.$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/launcher_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/*.so
