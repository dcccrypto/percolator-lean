#!/bin/bash
# Test-only mutants of Companions/RiskController.lean for fail-first (RED) evidence (local simnet only, never deployed elsewhere):
#  RcNoGate      = the taker gate on the opening part is skipped (no capacity / dynamic IMR / age check) -> A2, B1, B3, N0, L1, L2, Y1 go RED
#  RcRatchetJump = the ratchet moves the stored ceiling straight to the target (no +1x per epoch)    -> K0/K1 go RED
#  RcNoWGate     = the LP-side W gate (r1 #1, r2 #1/#3) is skipped                                     -> X4, X4b, X6c, X9, K3, WD2, Z2b go RED
# Usage: ./make-variants-risk.sh   (builds build/risk_<variant>.so, log logs/elf-risk-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new,1)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('RcNoGate', [("  if opening > 0 then\n    -- LevGuard D-j","  if false then -- (mutant: taker gate removed)\n    -- LevGuard D-j")])
variant('RcNoWGate', [("  SolanaM.require (wGateOk wb wa n0 active (unc > 0)) RErr.lpCapacity","  -- (mutant: LP-side W gate removed)")])
variant('RcRatchetJump', [("  else if prevSlot + ep <= now then\n    storeU64 cData CfgOff.ceilX100 (if prev + 100 < target then prev + 100 else target)",
                            "  else if true then -- (mutant: no epoch wait, no +1x step)\n    storeU64 cData CfgOff.ceilX100 target")])
PY
: > logs/elf-risk-variants.log
for v in RcNoGate RcRatchetJump RcNoWGate; do
  n=risk_$(echo ${v#Rc} | tr A-Z a-z)
  ./build-risk.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace\|deprecated\|Hint\|i̵\|^Note" >> logs/elf-risk-variants.log
done
grep -E "error|refinement" logs/elf-risk-variants.log
shasum -a 256 build/risk_*.so
