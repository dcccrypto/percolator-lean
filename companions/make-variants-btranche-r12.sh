#!/bin/bash
# Test-only mutant of the BufferTranche v6 r12 build (lane lean-launcher-fix12, council lean-launcher-r12 #1). Local simnet only.
#  Bt12VnNoIdentity  verifiedNow from launcher mutant VnNoIdentity (no identity check)   -> btranche-findings8 BT17, BT18, BT18b
#  Bt12VnIdNoMarketId verifiedNow from launcher mutant IdNoMarketId (no marketId conjunct) -> BT18b (r13: council r7 ATK-R7-1, canonical pool: LANDS)
#  Bt12VnIdNoDex     verifiedNow from launcher mutant IdNoDex (no dex conjunct)              -> BT18c (r13: fresh dex, same marketId, canonical pool: LANDS)
#  Bt12VnIdNoAuth    verifiedNow from launcher mutant IdNoAuth (no oracleAuth conjunct)    -> BT17
#  Bt12NoCanonPool   InitTranche without requireCanonicalBufPool                          -> BT19
# BufferTranche checks pool.marketId == mkt.marketId, not record.marketId (council lean-buffertranche-r6 #1: a re-created market gets a
# second pool at a lower bump), so the record binding is verifiedNow's (`Launcher.instanceBound`, shared). r13: each instance conjunct has a
# BufferTranche row where only it differs (BT17 oracleAuth, BT18b marketId, BT18c dex); the launcher's own rows are findings12 I2-I4.
# Needs the launcher variants (make-variants.sh).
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
variant('Bt12VnIdNoMarketId', [(CALL, CALL.replace('Companions.Launcher.verifiedNow', 'Companions.Variants.IdNoMarketId.verifiedNow'))], imp='IdNoMarketId')
variant('Bt12VnIdNoDex', [(CALL, CALL.replace('Companions.Launcher.verifiedNow', 'Companions.Variants.IdNoDex.verifiedNow'))], imp='IdNoDex')
variant('Bt12VnIdNoAuth', [(CALL, CALL.replace('Companions.Launcher.verifiedNow', 'Companions.Variants.IdNoAuth.verifiedNow'))], imp='IdNoAuth')
variant('Bt12NoCanonPool', [("  requireCanonicalBufPool (AccountView.keyPtr mkt) (AccountView.keyPtr imProg) (AccountView.keyPtr pool)\n", "  -- (mutant: any buffer pool bump)\n")])
PY
for v in ${BT12V:-Bt12VnNoIdentity Bt12VnIdNoMarketId Bt12VnIdNoDex Bt12VnIdNoAuth Bt12NoCanonPool}; do
  n=btranche12_$(echo ${v#Bt12} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
