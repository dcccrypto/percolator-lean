#!/bin/bash
# Test-only mutants of Companions/RiskController.lean v8c (M4b, InitRisk authority) for fail-first (RED) evidence (local simnet only).
# Each weakens ONE part of the authority rule; the row of e2e/v8/risk-init-auth-e2e.ts it must turn RED (and the native case of
# ci/check-rc-initauth-native.lean, ci/check-rc-initauth-mutants.sh):
#  RcAuthNoAuth        = no authority check at all (pre-M4b behaviour)                                 -> W1.stranger-refused
#  RcAuthNoMarketBind  = the record need not name this market                                          -> M13.record-of-twin-market (and the native case A3)
#  RcAuthNoCreator     = the record need not name the payer as creator                                 -> M1.stranger-with-creators-record
#  RcAuthNoPdaBind     = the record's PDA need not be the market's rewardRecipient (forged records)    -> M5.forged-record-wrong-pda
#  RcAuthNoPayerSigner = `require isSigner payer` (handleInit) dropped: the recipient's KEY in the payer slot suffices  -> W7.recipient-key-unsigned-refused
#  RcAuthModeBSwapped  = the wallet rule compares the payer with the market's oracleAuth               -> W4.recipient-lands (honest refused)
# Usage: ./make-variants-rc-initauth.sh [names...]   GEN_ONLY=1: write the .lean variants only. ELFs: build/rcauth_<v>.so (direct
# lean-svm build, no --certify: test-only), log logs/elf-rc-initauth-variants.log
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
mkdir -p Companions/Variants build logs
python3 - <<'PY'
src=open('Companions/RiskController.lean').read()
def variant(name, pairs):
    s=src.replace('namespace Companions.RiskController',f'namespace Companions.Variants.{name}').replace('end Companions.RiskController',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert s.count(old)==1, (name, old[:70], s.count(old)); s=s.replace(old,new,1)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('RcAuthNoAuth', [("  recAuthority n isRecip rcPda mkt payer\n","  -- (mutant: no authority check)\n")])
variant('RcAuthNoMarketBind', [("    requireKeyEq (rData + MREC_MARKET) (AccountView.keyPtr mkt) RErr.notAuthority\n","    -- (mutant: the record need not name this market)\n")])
variant('RcAuthNoCreator', [("    requireKeyEq (rData + MREC_CREATOR) (AccountView.keyPtr payer) RErr.notAuthority\n","    -- (mutant: the record need not name the payer)\n")])
variant('RcAuthNoPdaBind', [("    verifyPda3 TAG_SPLIT (AccountView.keyPtr mrec) (← loadU8 rData MREC_BUMP) (AccountView.ownerPtr mrec)\n      (AccountView.dataPtr mkt + Market.rewardRecipientOff) RErr.notAuthority\n","    -- (mutant: the record's PDA is not the recipient)\n")])
variant('RcAuthModeBSwapped', [("  let isRecip ← pubkeyEq (mData + Market.rewardRecipientOff) (AccountView.keyPtr payer)\n","  let isRecip ← pubkeyEq (mData + Market.oracleAuthOff) (AccountView.keyPtr payer) -- (mutant: wrong market field)\n")])
variant('RcAuthNoPayerSigner', [("  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n  SolanaM.require (← AccountView.isSigner payer) Err.missingRequiredSignature\n","  SolanaM.require ((← loadU32 (AccountView.dataPtr rcfg) 0) == 0) Err.accountAlreadyInitialized\n  -- (mutant: payer need not sign)\n")])
PY
[ "${GEN_ONLY:-0}" = 1 ] && exit 0
: > logs/elf-rc-initauth-variants.log
D=${PIN_DIR:-$HOME/leanmig/src/percolator-lean-a653dcf}; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
for v in ${@:-RcAuthNoAuth RcAuthNoMarketBind RcAuthNoCreator RcAuthNoPdaBind RcAuthModeBSwapped RcAuthNoPayerSigner}; do
  n=rcauth_$(echo ${v#RcAuth} | tr A-Z a-z)
  { lake build Companions.Variants.$v 2>&1 | grep -E "error" || true; \
    LEAN_PATH="$D/.lake/packages/lean-svm/.lake/build/lib/lean:$D/.lake/build/lib/lean:.lake/build/lib/lean" "$LSB" build Companions.Variants.$v Companions.Variants.$v.entrypoint -o build/$n.so 2>&1 | tail -2; } >> logs/elf-rc-initauth-variants.log
done
grep -E "error" logs/elf-rc-initauth-variants.log || true
shasum -a 256 build/rcauth_*.so
