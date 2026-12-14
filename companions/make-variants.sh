#!/bin/bash
# Test-only variants of Companions/Launcher.lean (v2) for fail-first evidence (never deployed outside the local simnet):
#  stub     = before Distribute existed (op 2 -> invalidInstruction): the e2e Distribute rows must go RED
#  noskip   = mutant without the zero-share guards (Core reads amount 0 as "all"): the dust row D3 must go RED
#  nobufpin = mutant without the bufferAuth = IM buf_pool PDA pin: the L1 buffer-auth rows must go RED
#  nolppin  = mutant without the Distribute lpPfl == record.lpPortfolio check: D1.lp-portfolio-not-bound must go RED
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
variant('NoLpPin', [("""  if lpBound then
    requireKeyEq (AccountView.keyPtr lpPfl) (rData + RecOff.lpPortfolio) LErr.badVault
""", "  -- (mutant: lpPortfolio pin removed)\n")])
PY
for v in Stub NoSkip NoBufPin NoLpPin; do
  lake build Companions.Variants.$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/launcher_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/*.so
