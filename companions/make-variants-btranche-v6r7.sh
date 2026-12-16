#!/bin/bash
# Test-only one-check mutants of the BufferTranche v6 r7 revision (lane lean-launcher-fix7, council lean-launcher-r7 #4): InitTranche derives
# liveness from the Core market (launcher markLiveU) instead of trusting record.verified alone. Local simnet only, never deployed.
#  Bt6NoInitLive  the markLiveU requirement is removed (the raw byte is trusted again)   -> btranche-findings6 BT1.stale-mark-verified-byte-refused
#  Bt6InitAgeZero the mark age is read as 0 (status / ceiling / headroom still checked)   -> btranche-findings6 BT1.stale-mark-verified-byte-refused
# Usage: ./make-variants-btranche-v6r7.sh   (build/btranche6r7_<name>.so)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt6NoInitLive', [("""  SolanaM.require (Companions.Launcher.markLiveU (← loadU8 mData MktOff.status) (← loadU64 mData MktOff.markPrice)
    (← loadU64 mData MktOff.maxMoveBps)
    (Companions.Launcher.markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot))
    (Companions.Launcher.markAgeLimitU (← loadU8 lData LrecOff.oracleClass) (← loadU64 mData MktOff.maxStaleness))) BErr.badRecord
""", "  -- (mutant: record.verified trusted alone)\n")])
variant('Bt6InitAgeZero', [("    (Companions.Launcher.markAgeU (← getSlot) (← loadU64 mData MktOff.lastOracleSlot))\n", "    0 -- (mutant: mark age ignored)\n")])
PY
for v in Bt6NoInitLive Bt6InitAgeZero; do
  n=btranche6r7_$(echo ${v#Bt6} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}" 
done
