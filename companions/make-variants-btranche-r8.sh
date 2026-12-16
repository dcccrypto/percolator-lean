#!/bin/bash
# Test-only one-check mutants of the BufferTranche v6 r8 revision (lane lean-launcher-fix8, council lean-launcher-r8 #3): InitTranche applies the
# launcher's whole verified rule (`Launcher.verifiedNow`: markLiveU AND the 2% band against the pinned oracle's live price). Local simnet only.
#  Bt8NoVerifiedNow  the verifiedNow requirement is removed (record.verified trusted alone)          -> btranche-findings7 BT3, BT5, BT6 (and findings6 BT1)
#  Bt8LiveOnly       the r7 rule (markLiveU of the Core market only, no band, no oracle read)         -> btranche-findings7 BT3, BT5, BT6
#  Bt8VnNoBand       verifiedNow from the launcher mutant VnNoBand (the band not applied)             -> btranche-findings7 BT3
#  Bt8VnNoCfgKey     verifiedNow from the launcher mutant VnNoCfgKey (any launcher cfg accepted)      -> btranche-findings7 BT6
# Needs Companions/Variants/VnNoBand.lean and VnNoCfgKey.lean (make-variants.sh python block). Usage: ./make-variants-btranche-r8.sh (build/btranche8_<name>.so)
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
variant('Bt8NoVerifiedNow', [(CALL, "  let _ := (lcfg, oc, f0, f1) -- (mutant: record.verified trusted alone)\n")])
variant('Bt8LiveOnly', [(CALL, """  let _ := (lcfg, oc, f0, f1) -- (mutant: the r7 rule, markLiveU only)
  SolanaM.require (Companions.Launcher.markLiveU (← loadU8 mData MktOff.status) (← loadU64 mData MktOff.markPrice)
    (← loadU64 mData MktOff.maxMoveBps)
    (Companions.Launcher.markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot))
    (Companions.Launcher.markAgeLimitU (← loadU8 lData LrecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness))) BErr.badRecord
""")])
for m in ['VnNoBand','VnNoCfgKey']:
    variant('Bt8'+m, [(CALL, CALL.replace('Companions.Launcher.verifiedNow', f'Companions.Variants.{m}.verifiedNow'))], imp=m)
PY
grep -q "^import Companions.Launcher$" Companions/BufferTranche.lean || { echo "BufferTranche does not import Companions.Launcher directly"; exit 2; }
for v in Bt8NoVerifiedNow Bt8LiveOnly Bt8VnNoBand Bt8VnNoCfgKey; do
  n=btranche8_$(echo ${v#Bt8} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
