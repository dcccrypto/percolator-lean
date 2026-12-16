#!/bin/bash
# Test-only mutant of the BufferTranche v6 r12 build (lane lean-launcher-fix12, council lean-launcher-r12 #1). Local simnet only.
#  Bt12VnNoIdentity  verifiedNow from launcher mutant VnNoIdentity (no identity check)  -> btranche-findings8 BT17
# The dex / marketId conjuncts of verifiedNow are also enforced by BufferTranche itself (pool.market, pool.marketId, mkt.dex == dex), so a
# mutant of those conjuncts alone is masked in InitTranche; the oracleAuth conjunct is not (BT17). Needs the launcher variants (make-variants.sh).
# Usage: ./make-variants-btranche-r12.sh (build/btranche12_<name>.so)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
CALL="  SolanaM.require (← Companions.Launcher.verifiedNow (AccountView.keyPtr lProg) lcfg lData mData oc f0 f1 (n >= 19)) BErr.badRecord\n"
def variant(name, pairs, imp=None):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    if imp: s=s.replace('import Companions.Launcher\n', f'import Companions.Launcher\nimport Companions.Variants.{imp}\n', 1); assert f'import Companions.Variants.{imp}' in s
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt12VnNoIdentity', [(CALL, CALL.replace('Companions.Launcher.verifiedNow', 'Companions.Variants.VnNoIdentity.verifiedNow'))], imp='VnNoIdentity')
PY
for v in ${BT12V:-Bt12VnNoIdentity}; do
  n=btranche12_$(echo ${v#Bt12} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
