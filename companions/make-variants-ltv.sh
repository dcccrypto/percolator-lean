#!/bin/bash
# Test-only mutants of Companions/LongTailVault.lean for fail-first (RED) evidence (never deployed outside the local simnet):
#  LtvSeniorFirst = seniors charged first: senior value := V - juniorNet (not min(V, C))   -> R1 / W3c / R7 price rows go RED
#  LtvNoCover     = no junior-cover check on senior deposits                                -> S3.junior-cover-floor lands (RED)
#  LtvNoJrFloor   = no floor check on junior withdrawals                                    -> J3.breaks-the-floor lands / wrong code (RED)
#  LtvNoCooldown  = redemption cooldown removed                                             -> R4.exec-before-cooldown lands (RED)
#  LtvNoFresh     = LP freshness requirement removed                                        -> W2.stale-lp-refused lands (RED)
#  LtvNoOutside   = RC27-3 closed-vault rule removed                                        -> O1.outsider-refused lands (RED)
#  LtvNoOwner     = junior-owner check removed on junior withdrawals                        -> J3.not-the-junior-owner lands (RED)
#  LtvNoImpaired  = impaired vaults accept senior deposits at the old claim                 -> W5.impaired-no-senior-deposits lands (RED)
#  LtvNoMinJunior = junior residual minimum ($500 or zero) removed on withdrawals          -> J3.min-junior-residual lands (RED)
#  LtvNoWorseOf   = payout ignores the request-time value                                   -> R12.worse-of-uses-request-value goes RED
#  LtvNoLpAuthPin = InitVault does not check that the RC's lpAuth is our PDA                -> I0.rc-lpauth-is-not-our-pda lands (RED)
# Usage: ./make-variants-ltv.sh   (builds build/ltv_<variant>.so, logs/elf-ltv-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/LongTailVault.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.LongTailVault',f'namespace Companions.Variants.{name}').replace('end Companions.LongTailVault',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('LtvSeniorFirst', [
 ("  let val ← mulDiv64 sh (minU64 v c) s\n","  let jn ← loadU64 cData CfgOff.juniorNet\n  let val ← mulDiv64 sh (if v > jn then v - jn else 0) s\n"),
 ("  let nowVal ← mulDiv64 sh (minU64 v c) s\n","  let jn ← loadU64 cData CfgOff.juniorNet\n  let nowVal ← mulDiv64 sh (if v > jn then v - jn else 0) s\n")])
variant('LtvNoCover', [("  SolanaM.require (v - c >= need) LErr.juniorCover\n","  -- (mutant: junior cover not required)\n")])
variant('LtvNoJrFloor', [("  SolanaM.require (j2 >= need) LErr.juniorCover\n","  -- (mutant: junior floor not required)\n")])
variant('LtvNoCooldown', [("  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown\n","  -- (mutant: no cooldown)\n")])
variant('LtvNoFresh', [("  Core.Kernels.checkAllLegsFreshLoop lpData 0 now 0 false\n","  pure ()\n")])
variant('LtvNoOutside', [("  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed\n","  -- (mutant: closed-vault rule removed)\n")])
variant('LtvNoOwner', [("  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n  let a ← loadU64 ix.ptr 8\n","  let a ← loadU64 ix.ptr 8\n")])
variant('LtvNoImpaired', [("  SolanaM.require (v >= c) LErr.impaired\n","  -- (mutant: impaired deposits allowed)\n")])
variant('LtvNoMinJunior', [("  SolanaM.require (j2 == 0 || j2 >= (← loadU64 cData CfgOff.minJunior)) LErr.minJunior\n","  -- (mutant: no junior residual minimum)\n")])
variant('LtvNoWorseOf', [("  let pay := minU64 reqVal nowVal\n","  let pay := nowVal\n  let _ := reqVal\n")])
variant('LtvNoLpAuthPin', [("  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch\n","  -- (mutant: RC lpAuth not pinned to our PDA)\n")])
PY
: > logs/elf-ltv-variants.log
for v in LtvSeniorFirst LtvNoCover LtvNoJrFloor LtvNoCooldown LtvNoFresh LtvNoOutside LtvNoOwner LtvNoImpaired LtvNoMinJunior LtvNoWorseOf LtvNoLpAuthPin; do
  n=ltv_$(echo ${v#Ltv} | tr A-Z a-z)
  ./build-ltv.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-ltv-variants.log
done
shasum -a 256 build/ltv_*.so build/long_tail_vault.so
