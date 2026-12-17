#!/bin/bash
# BetaGate: (1) the launcher gate-hook integration, generated from FROZEN launcher bases (Companions/Launcher.lean is owned by
# lean-companions and is not edited): v2 @ 3b8ac89 -> Variants/GateLauncher + beta-gate/launcher-gate-hook.v2.patch;
# v3 @ ea35ca1 (ships; it reserved InitLauncher data 144..176 for the pin) -> Variants/GateLauncherV3 + beta-gate/launcher-gate-hook.patch.
# LAUNCHER_SRC=<path> re-targets the v3 generation at a newer launcher (anchors are asserted). ONLY="A B" builds just those variants.
# (2) test-only mutants of BetaGate.lean for fail-first RED evidence (never deployed outside the local simnet).
#   GateLauncher[V3]NoPin  the launcher hook without the GateCfg pin (attacker's own open gate could be substituted)
#   BgStub      RecordLaunch is a no-op (gate not implemented): every refusal row must go RED
#   BgNoCaps    caps not enforced on launch (G2)
#   BgNoPermit  permit never required (G1): `open` treated as 1
#   BgNoAuth    authority key/signer not checked on admin ops (G3)
#   BgNoRenounce Renounce does nothing (G3 after GA freeze)
#   BgNoSig     RecordLaunch does not verify the launcher PDA signer (anyone could count / forge a launch)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-a653dcf; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs beta-gate
python3 - <<'PY'
import difflib
# ---- (1) launcher hook
def rep(s, old, new):
    assert s.count(old)==1, (old[:70], s.count(old)); return s.replace(old,new)
import os
HOOK_LERR_ANCHOR="  def alreadyActive  : UInt64 := 915\n"
def make_hook(base, name, patch, nopin=False):
    src=open(base).read(); h=src
    h=rep(h,HOOK_LERR_ANCHOR,HOOK_LERR_ANCHOR+"  def gateMismatch   : UInt64 := 918\n")
    h=rep(h,"  pubkeyCopy (cData + CfgOff.feedOwner2) (ix.ptr + 112)\n",
"""  pubkeyCopy (cData + CfgOff.feedOwner2) (ix.ptr + 112)
  -- optional BetaGate pin (ix data bytes 144..176): the GateCfg account (owned by the gate program) every launch must pass; zero = no gate.
  -- Pinning the cfg (not only the program) stops anyone from substituting their own open, uncapped GateCfg.
  if ix.len >= 176 then pubkeyCopy (cData + CfgOff.betaGateProg) (ix.ptr + 144)
""")
    h=rep(h,"/-! ### Instructions -/\n",
"""/-- Outlined 5-account PDA-signed CPI into BetaGate `RecordLaunch` (op 6):
    `[gateCfg, permit(w), splitPda(s), mrec, mkt]`. `splitPda` is this launcher's `["lspl", mrec, bump]` PDA: only this
    program can sign it, which is how the gate authenticates the caller (a replay or forgery by a third party is impossible). -/
@[noinline] def cpiRecordLaunch (gateProg gateCfg permit splitPda mrec mkt : AccountView)
    (recKeyPtr : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 496
  let metas := buf + 40
  let infos := buf + 120
  let data  := buf + 400
  let sbuf  := buf + 408
  storeU8 data 0 6
  writeMeta metas        gateCfg  0 0
  writeMeta (metas + 16) permit   1 0
  writeMeta (metas + 32) splitPda 0 1
  writeMeta (metas + 48) mrec     0 0
  writeMeta (metas + 64) mkt      0 0
  writeAccountInfo infos         gateCfg
  writeAccountInfo (infos + 56)  permit
  writeAccountInfo (infos + 112) splitPda
  writeAccountInfo (infos + 168) mrec
  writeAccountInfo (infos + 224) mkt
  writeInstruction buf (AccountView.keyPtr gateProg) metas 5 data 1
  let signersArr ← writeSplitSeeds sbuf recKeyPtr bump
  let rc ← sysInvokeSignedC buf infos 5 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Instructions -/
""")
    h=rep(h,"  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.marketCount) 1\n",
"""  -- BetaGate hook (extra accounts `9. gateProg`, `10. gateCfg`, `11. permit (W)`): when a gate is pinned, the launch
  -- must pass `RecordLaunch` (caps on the born market; permit when the gate is closed). Atomic with the launch.
  if !(← keyIsZero (cData + CfgOff.betaGateProg)) then
    SolanaM.require (n >= 12) Err.notEnoughAccountKeys
    let gateProg ← AccountView.nextCursor splitPda
    let gateCfg  ← AccountView.nextCursor gateProg
    let permit   ← AccountView.nextCursor gateCfg
    requireNonDup gateProg; requireNonDup gateCfg; requireNonDup permit
    requireKeyEq (AccountView.keyPtr gateCfg) (cData + CfgOff.betaGateProg) LErr.gateMismatch   -- the pinned GateCfg
    requireKeyEq (AccountView.keyPtr gateProg) (AccountView.ownerPtr gateCfg) LErr.gateMismatch  -- = the program that owns it
    cpiRecordLaunch gateProg gateCfg permit splitPda mrec mkt (AccountView.keyPtr mrec) bump
  let cnt ← checkedAdd64 (← loadU64 cData CfgOff.marketCount) 1
""")
    open(patch,'w').write(''.join(difflib.unified_diff(src.splitlines(1),h.splitlines(1),'a/Companions/Launcher.lean ('+os.path.basename(base)+')','b/Companions/Launcher.lean')))
    def ren(t,n): return t.replace('namespace Companions.Launcher','namespace Companions.Variants.'+n).replace('end Companions.Launcher','end Companions.Variants.'+n)
    open('Companions/Variants/'+name+'.lean','w').write(ren(h,name))
    np=h.replace("    requireKeyEq (AccountView.keyPtr gateCfg) (cData + CfgOff.betaGateProg) LErr.gateMismatch   -- the pinned GateCfg\n","    -- (mutant: GateCfg not pinned)\n")
    assert np!=h
    open('Companions/Variants/'+name+'NoPin.lean','w').write(ren(np,name+'NoPin'))
# launcher v2 (frozen @ 3b8ac89) and v3 (frozen @ ea35ca1); v3 is the one that ships (the launcher lane reserved InitLauncher data 144..176 for the pin)
make_hook('beta-gate/base/Launcher.v2-3b8ac89.lean','GateLauncher','beta-gate/launcher-gate-hook.v2.patch')
make_hook(os.environ.get('LAUNCHER_SRC','beta-gate/base/Launcher.v3-ea35ca1.lean'),'GateLauncherV3','beta-gate/launcher-gate-hook.patch')
# ---- (2) BetaGate mutants
bg=open('Companions/BetaGate.lean').read()
def variant(name, pairs):
    s=bg.replace('namespace Companions.BetaGate',f'namespace Companions.Variants.{name}').replace('end Companions.BetaGate',f'end Companions.Variants.{name}')
    for old,new in pairs: s=rep(s,old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('BgStub',[("  else if op == 6 then handleRecordLaunch input\n","  else if op == 6 then pure ()  -- (stub: RecordLaunch not implemented)\n")])
variant('BgNoCaps',[("""    (← loadU64 mData MktOff.maxOi) (← loadU64 mData MktOff.imBps) (← loadU64 mData MktOff.maxMoveBps)
    (← loadU64 mData MktOff.maxStaleness) (← loadU64 mData MktOff.tradeFeeBps)
""","    0 10000 0 0 0  -- (mutant: the born market's parameters are not compared with the caps)\n")])
variant('BgNoPermit',[("  let verdict := launchVerdict (← loadU8 cData CfgOff.open_) bound","  let verdict := launchVerdict 1 bound")])
variant('BgNoAuth',[("""  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (!(← keyIsZero (cData + CfgOff.authority))) GErr.notAuthority
  requireKeyEq (AccountView.keyPtr authority) (cData + CfgOff.authority) GErr.notAuthority
""","  -- (mutant: no authority check)\n")])
variant('BgNoRenounce',[("  zeroWords cData CfgOff.authority 4\n","  -- (mutant: renounce does nothing)\n")])
variant('BgNoSig',[("""  SolanaM.require (← AccountView.isSigner sig) GErr.badLauncher
  verifyPda3 LauncherRec.tagSplit (AccountView.keyPtr rec_) (← loadU8 rData LauncherRec.splitBump)
    (cData + CfgOff.launcherProg) (AccountView.keyPtr sig) GErr.badLauncher
""","  -- (mutant: launcher PDA signer not verified)\n")])
PY
for v in ${ONLY:-GateLauncher GateLauncherNoPin GateLauncherV3 GateLauncherV3NoPin BgStub BgNoCaps BgNoPermit BgNoAuth BgNoRenounce BgNoSig}; do
  lake build Companions.Variants.$v 2>&1 | grep -E "error|Build completed" 
  LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" \
    "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/betagate_$(echo $v | tr A-Z a-z).so --certify 2>&1 | grep -E "refinement|error|ELF .so"
done
shasum -a 256 build/betagate_*.so build/percolator_betagate.so
