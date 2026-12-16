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
# v2 (lane lean-ltv-fix, council lean-ltv-r1), run with TEST=ltv-findings-e2e.ts:
#  LtvNoRootPin     = InitVault does not pin percProg / rcProg to the root                  -> P2 / P3 land (RED)
#  LtvNoUpgradeAuth = InitRoot without the upgrade-authority check                          -> P1 lands (RED)
#  LtvNoRelayPin    = InitVault does not require the smoothed FeedRelay oracle              -> O1 / O2 land (RED)
#  LtvNoPostOracle  = v1 freshness (lastRefreshSlot only, no market context)                -> F1 lands (RED)
#  LtvNoOracleAge   = no oracle-age check with an open LP                                   -> F3 / F4 land (RED)
#  LtvDeadFloor     = floor on the full claim incl. the dead shares (v1)                    -> B1 / B5 refused (RED)
#  LtvNoImCushion   = junior withdrawal ignores the LP's Core IM                            -> I1 lands (RED)
# v3 (lane lean-ltv-fix2, council lean-ltv-r2), run with TEST=ltv-findings2-e2e.ts:
#  LtvNoSrcOwner  = InitVault does not check the relay's source owner against the root allowlist  -> S1 lands (RED)
#  LtvNoGuardian  = InitVault does not check the relay guardian against the root's                -> S2 lands (RED)
#  LtvNoSrcAge    = no canonical bound on the relay's maxSourceAge                                -> S3 lands (RED)
#  LtvNoSrcConf   = no canonical bound on the relay's maxConfBps                                  -> S4 lands (RED)
#  LtvNoDialAuth  = InitVault does not pin the RC's riskAuth to the root's dialAuth               -> S5 lands (RED)
# v4 (lane lean-feedrelay-fix6, council lean-feedrelay-r6 #5), killed by ci/check-ltv-relay-native.lean and ci/check-identity-rule.lean:
#  LtvNoRelayVer       = checkRelayOracle accepts any relay cfg version                         -> native V2 / V4 cases, term check
#  LtvRelaySwitchboard = checkRelayOracle accepts a Switchboard relay again (the v3 set)        -> native SB case, term check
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
variant('LtvNoCover', [("  SolanaM.require (depCoverU v c need) LErr.juniorCover\n","  -- (mutant: junior cover not required)\n")])
variant('LtvNoJrFloor', [("  SolanaM.require (jrCoverOk j a need) LErr.juniorCover\n","  SolanaM.require (a <= j) LErr.juniorCover -- (mutant: junior floor not required)\n")])
variant('LtvNoCooldown', [("  SolanaM.require (now >= (← loadU64 hData ShOff.reqSlot) + (← loadU64 cData CfgOff.cooldown)) LErr.cooldown\n","  -- (mutant: no cooldown)\n")])
variant('LtvNoFresh', [("  Core.Kernels.checkAllLegsFreshLoop lpData ctx now 0 true\n","  pure ()\n")])
variant('LtvNoOutside', [("  SolanaM.require (allow == 1 || isJr) LErr.outsideClosed\n","  -- (mutant: closed-vault rule removed)\n")])
variant('LtvNoOwner', [("  requireKeyEq (AccountView.keyPtr jr) (cData + CfgOff.juniorOwner) LErr.unauthorized\n  let a ← loadU64 ix.ptr 8\n","  let a ← loadU64 ix.ptr 8\n")])
variant('LtvNoImpaired', [("  SolanaM.require (depSolventU v c) LErr.impaired\n","  -- (mutant: impaired deposits allowed)\n")])
variant('LtvNoMinJunior', [("  SolanaM.require (jrResidualOk j2 (← loadU64 cData CfgOff.minJunior)) LErr.minJunior\n","  -- (mutant: no junior residual minimum)\n")])
variant('LtvNoWorseOf', [("  let pay := minU64 reqVal nowVal\n","  let pay := nowVal\n  let _ := reqVal\n")])
variant('LtvNoLpAuthPin', [("  requireKeyEq (rData + 168) (AccountView.keyPtr ltvPda)   LErr.bindMismatch\n","  -- (mutant: RC lpAuth not pinned to our PDA)\n")])
variant('LtvNoRootPin', [("  requireKeyEq (AccountView.keyPtr percProg) (rt + RootOff.percProg) LErr.progMismatch\n  requireKeyEq (AccountView.keyPtr rcProg)   (rt + RootOff.rcProg)   LErr.progMismatch\n","  -- (mutant: program ids not pinned)\n")])
variant('LtvNoUpgradeAuth', [("  requireUpgradeAuthority selfProg progData authority progId\n","  -- (mutant: anyone may write the root)\n")])
variant('LtvNoRelayPin', [("  checkRelayOracle rt relay mkt mData\n","  -- (mutant: any oracle)\n")])
variant('LtvNoPostOracle', [("  Core.Kernels.checkAllLegsFreshLoop lpData ctx now 0 true\n","  Core.Kernels.checkAllLegsFreshLoop lpData 0 now 0 false -- (mutant: v1 freshness)\n")])
variant('LtvNoOracleAge', [("  if needOracle && isOpen then\n","  if needOracle && isOpen && false then\n")])
variant('LtvDeadFloor', [("  let fl ← floorNeed (← liveClaim c (← getS cData)) (← loadU64 cData CfgOff.floorBps)\n","  let fl ← floorNeed c (← loadU64 cData CfgOff.floorBps) -- (mutant: v1 floor incl. dead claim)\n")])
variant('LtvNoImCushion', [("  let need ← checkedAdd64 fl (← PortfolioHeader.get_totalIm lpData)\n","  let need := fl -- (mutant: no IM cushion)\n")])
variant('LtvNoSrcOwner', [("  SolanaM.require (ok0 || ok1 || ok2) LErr.badSource\n","  let _ := ok0 || ok1 || ok2 -- (mutant: source owner not on the allowlist is accepted)\n")])
variant('LtvNoGuardian', [("  requireKeyEq (rData + FeedRelay.CfgOff.guardian) (rt + RootOff.oracleGuardian) LErr.badGuardian\n","  -- (mutant: any relay guardian)\n")])
variant('LtvNoSrcAge', [("  SolanaM.require (age >= 1 && age <= CANON_MAX_AGE_SECS) LErr.badTerms   -- v4: Pyth only (publish-time seconds)\n","  let _ := age -- (mutant: any source age)\n")])
variant('LtvNoRelayVer', [("  SolanaM.require ((← loadU8 rData FeedRelay.CfgOff.version) == FeedRelay.RELAY_VERSION) LErr.badRelayVer\n","  -- (mutant: any relay cfg version)\n")])
variant('LtvRelaySwitchboard', [("  SolanaM.require (FeedRelay.relayAcceptsType sType) LErr.badSource\n","  SolanaM.require (sType == OracleAdapter.FEED_PYTH_V2 || sType == OracleAdapter.FEED_SWITCHBOARD) LErr.badSource -- (mutant: the v3 set)\n")])
variant('LtvNoSrcConf', [("  SolanaM.require ((← loadU64 rData FeedRelay.CfgOff.maxConfBps) <= CANON_MAX_CONF_BPS) LErr.badTerms\n","  -- (mutant: any source confidence)\n")])
variant('LtvNoDialAuth', [("  requireKeyEq (rData + 136) (rt + RootOff.dialAuth)       LErr.badDialAuth\n","  -- (mutant: any RC dial authority)\n")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0   # GEN_ONLY=1: write Companions/Variants/Ltv*.lean only (no ELF builds)
if [ -z "${ONLY:-}" ]; then : > logs/elf-ltv-variants.log; fi
for v in ${ONLY:-LtvSeniorFirst LtvNoCover LtvNoJrFloor LtvNoCooldown LtvNoFresh LtvNoOutside LtvNoOwner LtvNoImpaired LtvNoMinJunior LtvNoWorseOf LtvNoLpAuthPin LtvNoRootPin LtvNoUpgradeAuth LtvNoRelayPin LtvNoPostOracle LtvNoOracleAge LtvDeadFloor LtvNoImCushion LtvNoSrcOwner LtvNoGuardian LtvNoSrcAge LtvNoSrcConf LtvNoDialAuth}; do
  n=ltv_$(echo ${v#Ltv} | tr A-Z a-z)
  ./build-ltv.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-ltv-variants.log
done
shasum -a 256 build/ltv_*.so build/long_tail_vault.so
