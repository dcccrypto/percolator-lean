#!/bin/bash
# Test-only one-check mutants of the BufferTranche v6 r10 build (lane lean-launcher-fix10, council lean-launcher-r10 #4). Local simnet only.
#  Bt10NoNdLcfg   account 15 (launcher cfg) not passed through requireNonDup              -> btranche-findings8 BT10a
#  Bt10NoNdOc     account 16 (oracle cfg) not passed through requireNonDup                -> btranche-findings8 BT10b
#  Bt10NoNdF0     account 17 (leg 0) not passed through requireNonDup                     -> btranche-findings8 BT10c
#  Bt10NoNdF1     account 18 (leg 1, n >= 19) not passed through requireNonDup            -> btranche-findings8 BT10d
#  Bt10VnBand201  verifiedNow from launcher mutant VnBand201 (verifiedNow's band 201 bps) -> btranche-findings8 BT15
#  Bt10VnBand199  verifiedNow from launcher mutant VnBand199 (verifiedNow's band 199 bps) -> btranche-findings8 BT15
# Replaces Bt9NoNonDup (all four checks at once). Needs the launcher variants (make-variants.sh python block).
# Usage: ./make-variants-btranche-r10.sh (build/btranche10_<name>.so)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/BufferTranche.lean').read()
CALL="  SolanaM.require (← Companions.Launcher.verifiedNow (AccountView.keyPtr lProg) lcfg lData mData oc f0 f1 (n >= 19)) BErr.badRecord\n"
ND3="  requireNonDup lcfg; requireNonDup oc; requireNonDup f0\n"
ND1="  if n >= 19 then requireNonDup f1\n"
def variant(name, pairs, imp=None):
    s=src.replace('namespace Companions.BufferTranche',f'namespace Companions.Variants.{name}').replace('end Companions.BufferTranche',f'end Companions.Variants.{name}')
    if imp: s=s.replace('import Companions.Launcher\n', f'import Companions.Launcher\nimport Companions.Variants.{imp}\n', 1); assert f'import Companions.Variants.{imp}' in s
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:80], s.count(old)); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('Bt10NoNdLcfg', [(ND3, "  requireNonDup oc; requireNonDup f0 -- (mutant: lcfg not checked for duplicates)\n")])
variant('Bt10NoNdOc', [(ND3, "  requireNonDup lcfg; requireNonDup f0 -- (mutant: oc not checked for duplicates)\n")])
variant('Bt10NoNdF0', [(ND3, "  requireNonDup lcfg; requireNonDup oc -- (mutant: f0 not checked for duplicates)\n")])
variant('Bt10NoNdF1', [(ND1, "  -- (mutant: f1 not checked for duplicates)\n")])
for m in ['VnBand201','VnBand199']:
    variant('Bt10'+m, [(CALL, CALL.replace('Companions.Launcher.verifiedNow', f'Companions.Variants.{m}.verifiedNow'))], imp=m)
PY
for v in ${BT10V:-Bt10NoNdLcfg Bt10NoNdOc Bt10NoNdF0 Bt10NoNdF1 Bt10VnBand201 Bt10VnBand199}; do
  n=btranche10_$(echo ${v#Bt10} | tr A-Z a-z)
  ./build-btranche.sh Companions.Variants.$v $n 2>&1 | grep -E "refinement|error|^[0-9a-f]{64}"
done
