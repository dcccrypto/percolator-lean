#!/bin/bash
# Test-only one-check mutants of the BufferTranche v6 r9 revision (lane lean-launcher-fix9, council lean-launcher-r9 #1, #4, #5). Local simnet only.
#  Bt9HasF1False   InitTranche passes hasF1 = false (the quote leg never read)                 -> btranche-findings8 BT7
#  Bt9HasF1True    InitTranche passes hasF1 = true (18 accounts: the quote read from leg 0)    -> btranche-findings8 BT8
#  Bt9F1NoCursor   leg 1 is never advanced to account 18 (f1 = f0)                             -> btranche-findings8 BT7
#  Bt9MinAccts17   InitTranche accepts 17 accounts (n >= 17)                                   -> btranche-findings8 BT9
#  Bt9NoNonDup     accounts 15-18 not passed through requireNonDup (the r8 code)               -> btranche-findings8 BT10
#  Bt9VnNoLive     verifiedNow from launcher mutant VnNoLive (no markLiveU conjunct)          -> btranche-findings8 BT12, findings6 BT1
#  Bt9VnGapOk      verifiedNow from launcher mutant VnGapOk (a 60-120 s gap admitted)         -> btranche-findings8 BT11
#  Bt9VnNoCheckCfg verifiedNow from launcher mutant VnNoCheckCfg (no checkCfg)                -> btranche-findings8 BT14
#  Bt9UrNoHalt     verifiedNow from launcher mutant UrNoHalt (the relay halt byte not read)   -> btranche-findings8 BT13
# The r8 mutants (make-variants-btranche-r8.sh) are rebuilt on the r9 code by that script. Needs the launcher variants (make-variants.sh python block).
# Usage: ./make-variants-btranche-r9.sh (build/btranche9_<name>.so)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
CALL="  SolanaM.require (← Companions.Launcher.verifiedNow (AccountView.keyPtr lProg) lcfg lData mData oc f0 f1 (n >= 19)) BErr.badRecord\n"
ND="  requireNonDup lcfg; requireNonDup oc; requireNonDup f0\n  if n >= 19 then requireNonDup f1\n"
def variant(name, pairs, imp=None):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    if imp: s=s.replace('import Companions.Launcher\n', f'import Companions.Launcher\nimport Companions.Variants.{imp}\n', 1); assert f'import Companions.Variants.{imp}' in s
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt9HasF1False', [(CALL, CALL.replace('(n >= 19)', 'false'))])
variant('Bt9HasF1True', [(CALL, CALL.replace('(n >= 19)', 'true'))])
variant('Bt9F1NoCursor', [("  let f1         ← if n >= 19 then AccountView.nextCursor f0 else pure f0\n", "  let f1         ← pure f0 -- (mutant: leg 1 never read from account 18)\n")])
variant('Bt9MinAccts17', [("  SolanaM.require (n >= 18 && ix.len >= 56)", "  SolanaM.require (n >= 17 && ix.len >= 56)")])
variant('Bt9NoNonDup', [(ND, "  -- (mutant: accounts 15-18 not checked for duplicates, the r8 code)\n")])
for m in ['VnNoLive','VnGapOk','VnNoCheckCfg','UrNoHalt']:
    variant('Bt9'+m, [(CALL, CALL.replace('Companions.Launcher.verifiedNow', f'Companions.Variants.{m}.verifiedNow'))], imp=m)
PY
for v in ${BT9V:-Bt9HasF1False Bt9HasF1True Bt9F1NoCursor Bt9MinAccts17 Bt9NoNonDup Bt9VnNoLive Bt9VnGapOk Bt9VnNoCheckCfg Bt9UrNoHalt}; do
  n=btranche9_$(echo ${v#Bt9} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
