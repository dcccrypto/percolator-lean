#!/bin/bash
# Test-only mutants of Companions/EarnTranche.lean for fail-first (RED) evidence; never deployed outside the local simnet.
#  stub        = before RequestExit existed (op 3 -> invalidInstruction): every exit row must go RED
#  nocover     = no junior-cover check on senior deposits: the over-subscription row D3 must go RED
#  nodelay     = CompleteExit without the tranche unlock check (PV's own delay still applies, but with another code): X3 must go RED
#  badwaterfall= junior value = whole NAV (ignores the senior claim): the junior-exit-at-zero row X0 must go RED
#  noimpaired  = deposits accepted while NAV < claim: W4 rows must go RED
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/EarnTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.EarnTranche',f'namespace Companions.Variants.{name}').replace('end Companions.EarnTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:70], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Stub', [("  else if op == 3 then handleRequestExit input\n", "  -- (stub: RequestExit not implemented yet)\n")])
variant('NoCover', [("    SolanaM.require (vj >= need) TErr.coverViolated\n    pure m\n", "    pure m -- (mutant: junior cover check removed)\n")])
variant('NoDelay', [("  SolanaM.require (slot >= (← loadU64 t TktOff.unlockSlot)) TErr.delayActive -- E5: both delays\n", "  -- (mutant: tranche unlock check removed)\n")])
variant('BadWaterfall', [("  let vj := navPre - vs\n  let sx :=", "  let vj := navPre -- (mutant: junior = whole NAV)\n  let sx :=")])
variant('NoImpaired', [("  SolanaM.require (navPre >= claim) TErr.impaired\n  let hw ← loadU64 cData CfgOff.hwNav\n  storeU64 cData CfgOff.hwNav (← checkedAdd64 hw aEff)\n  if cls == 0 then\n", "  let hw ← loadU64 cData CfgOff.hwNav\n  storeU64 cData CfgOff.hwNav (← checkedAdd64 hw aEff)\n  if cls == 0 then\n")])
PY
for v in ${@:-Stub NoCover NoDelay BadWaterfall NoImpaired}; do
  lake build Companions.Variants.$v 2>&1 | grep -E "error" -A6 || true
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/tranche_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "CERTIFIED|error|violation" || true
done
shasum -a 256 build/*.so
