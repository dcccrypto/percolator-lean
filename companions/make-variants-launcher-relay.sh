#!/bin/bash
# Test-only mutants of the Launcher v4 relay oracle class (Companions/Launcher.lean checkRelayOracle) for fail-first (RED) evidence:
#   noguardian = Activate does not require relay.guardian == protocolOwner: A1.guardian-is-not-protocol must go RED
#   noallow    = Activate skips the source-owner allowlist for the relay class: A2.source-owner-not-allowed must go RED
# Third RED run = the v3 launcher ELF (build/percolator_launcher.so, no relay class): every relay row must go RED.
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
s=open('Companions/Launcher.lean').read()
def mk(name, old, new):
    t=s.replace('namespace Companions.Launcher','namespace Companions.Variants.LR'+name).replace('end Companions.Launcher','end Companions.Variants.LR'+name)
    assert old in t, name
    t=t.replace(old,new,1)
    open('Companions/Variants/LR%s.lean'%name,'w').write(t)
mk('NoGuardian',"  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (cData + CfgOff.protocolOwner) LErr.badRelay\n","")
mk('NoAllow',"  let so := rData + FeedRelay.CfgOff.sourceOwner\n  let ok0 ← allowEntry cData CfgOff.feedOwner0 so\n  let ok1 ← allowEntry cData CfgOff.feedOwner1 so\n  let ok2 ← allowEntry cData CfgOff.feedOwner2 so\n  SolanaM.require (ok0 || ok1 || ok2) LErr.feedNotAllowed\n\n","\n")
PY
for v in ${@:-NoGuardian NoAllow}; do
  lake build Companions.Variants.LR$v
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.LR$v Companions.Variants.LR$v.entrypoint -o build/launcher_lr_$(echo $v | tr A-Z a-z).so --certify
done
shasum -a 256 build/launcher_lr_*.so
