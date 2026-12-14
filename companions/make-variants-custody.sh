#!/bin/bash
# Test-only mutants of Companions/PositionCustody.lean for fail-first (RED) evidence (never deployed outside the local simnet):
#  CustNoHolder  = N1 removed: no holder gate on Withdraw/Trade/TWM/SetMatcher/Close  -> the non-holder / transferred-NFT rows go RED
#  CustNoLock    = N3 removed: mint authority is not revoked at Open (supply can grow)   -> O1.nft-supply-locked / O2 rows go RED
#  CustNoPda     = N2 removed at Open: the owner PDA is not verified and may sign       -> O0.pda-is-a-wallet-that-signs lands (RED)
#  CustNoPflBind = portfolio != rec.portfolio is not checked                             -> T3.portfolio-not-the-records rows go RED
#  v2 (council lean-custody-r1):
#  CustNoXferClear = Transfer does not clear the Core matcher binding                    -> X0.binding-cleared-on-sale, F1b-F1d go RED
#  CustNoFreeze    = Open does not freeze the NFT account (gate accepts any state)       -> X0.plain-spl/burn/approve/owner rows, F1a, F3a go RED
#  CustNoPin       = Open does not check percProg/dex against the cfg pins               -> O0.foreign-dex/unpinned-core, F2a/F2b go RED
#  CustNoUpgAuth   = InitConfig does not check the upgrade authority                     -> CF0.non-upgrade-authority-cannot-pin goes RED
#  v3 (council lean-custody-r2):
#  CustNoGuard      = Op 7 does not check the buyer guard                                -> findings2 G1/G2/G4/G5a/G5b RED
#  CustNoDestSigner = Op 7 does not require destOwner to sign                            -> findings2 D1/D2 RED
#  CustNoDestOwnerKey = Op 7 does not tie destOwner to destTok's token owner             -> findings2 D3 RED
#  CustNoInitCanon  = InitConfig accepts a non-canonical cfg address / bump              -> findings2 C0 RED
#  CustNoOpenCanon  = Open accepts any program-owned PCCF account as cfg                 -> findings2 C1 RED
#  CustNoCfgChecks  = checkCfg without the owner / size / magic checks                   -> findings2 C2-C4 RED
#  CustNoFreshDeleg = checkFreshNftTokAcct without the delegate / close-authority check  -> findings2 D4-D6 RED
#  CustNoCloseTok   = Close does not close the NFT token account (rent stays)            -> findings F3c, main K6 RED
#  CustNoCloseThaw  = Close does not thaw before the burn                                -> main K rows RED (burn of a frozen account refused)
# Usage: ./make-variants-custody.sh   (builds build/custody_<variant>.so, logs/elf-custody-variants.log)
set -euo pipefail; cd "$(dirname "$0")"; export PATH=$HOME/.elan/bin:$PATH
D=$HOME/leanmig/src/percolator-lean-d8dee78; LSB=$D/.lake/packages/lean-svm/.lake/build/bin/lean-svm
mkdir -p Companions/Variants build logs
python3 - <<'PY'
import re
src=open('Companions/PositionCustody.lean').read()
def variant(name, pairs, regex=()):
    s=src.replace('namespace Companions.PositionCustody',f'namespace Companions.Variants.{name}').replace('end Companions.PositionCustody',f'end Companions.Variants.{name}')
    for old,new in pairs:
        assert old in s, (name, old[:70]); s=s.replace(old,new)
    for pat,new in regex:
        s,n=re.subn(pat,new,s,flags=re.M); assert n>0,(name,pat)
    open(f'Companions/Variants/{name}.lean','w').write(s)
variant('CustNoHolder', [("  SolanaM.require (holderGate mintEq ownerEq (← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder\n","  -- (mutant: holder gate removed)\n")])
variant('CustNoLock', [("  cpiRevokeMintAuth tokProg nftMint custPda (AccountView.keyPtr crec) bump\n  checkFinalNftMint nftMint openerTok custPda\n","  -- (mutant: mint authority not revoked)\n")])
variant('CustNoPda', [("""  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint""","""  -- (mutant: custody PDA not verified)
  -- NFT mint""")])
variant('CustNoPflBind', [], regex=[(r'^.*CErr\.pflMismatch.*\n','  -- (mutant: portfolio pin removed)\n')])
# v2 mutants (council lean-custody-r1 fixes)
variant('CustNoXferClear', [("  cpiClearMatcher percProg pfl custPda (AccountView.keyPtr crec) bump\n  cpiFreezeThaw tokProg holderTok nftMint custPda 11","  -- (mutant: Transfer keeps the matcher binding)\n  cpiFreezeThaw tokProg holderTok nftMint custPda 11")])
variant('CustNoFreeze', [("  cpiFreezeThaw tokProg openerTok nftMint custPda 10 (AccountView.keyPtr crec) bump\n","  -- (mutant: NFT account not frozen at Open)\n"),
  ("  SolanaM.require ((← loadU64 t 64) == 1 && (← loadU8 t 108) == TOK_FROZEN) CErr.birthMismatch\n","  -- (mutant)\n"),
  ("(← loadU64 tData 64) (← loadU8 tData 108)) CErr.notHolder","(← loadU64 tData 64) 2) CErr.notHolder")])
variant('CustNoPin', [("  requireKeyEq (AccountView.keyPtr percProg) (cData + CfgOff.percProg) CErr.progMismatch\n  requireKeyEq (AccountView.keyPtr dex) (cData + CfgOff.dex) CErr.dexMismatch\n","  -- (mutant: Core/Dex pins not checked)\n")])
variant('CustNoUpgAuth', [("  SolanaM.require (← keyAtEq (pdData + 13) (AccountView.keyPtr authority)) CErr.notUpgradeAuth\n","  -- (mutant: upgrade authority not checked)\n")])
# v3 mutants (council lean-custody-r2 fixes)
variant('CustNoGuard', [("  checkTransferGuard pfl ix\n","  -- (mutant: buyer guard not checked)\n")])
variant('CustNoDestSigner', [("  SolanaM.require (← AccountView.isSigner destOwner) Err.missingRequiredSignature\n","  -- (mutant: destOwner need not sign)\n")])
variant('CustNoDestOwnerKey', [("  requireKeyEq (AccountView.dataPtr destTok + 32) (AccountView.keyPtr destOwner) CErr.badTokenAcct\n","  -- (mutant: destOwner not tied to destTok)\n")])
variant('CustNoInitCanon', [("  SolanaM.require ((← requireCanonicalCfg cfg progId) == bump) CErr.badCfg\n","  -- (mutant: InitConfig takes any bump)\n")])
variant('CustNoOpenCanon', [("  let _ ← requireCanonicalCfg cfg progId\n","  -- (mutant: cfg address not checked at Open)\n")])
variant('CustNoCfgChecks', [("  SolanaM.require (← pubkeyEq (AccountView.ownerPtr cfg) progId) CErr.badCfg\n  SolanaM.require ((← AccountView.dataLen cfg) == CfgOff.size) CErr.badCfg\n  SolanaM.require ((← loadU32 (AccountView.dataPtr cfg) CfgOff.magic) == MAGIC_CCFG) CErr.badCfg\n","  -- (mutant: cfg owner / size / magic not checked)\n")])
variant('CustNoFreshDeleg', [("  SolanaM.require ((← loadU32 tData 72) == 0 && (← loadU8 tData 129) == 0) CErr.badTokenAcct -- delegate / close auth None\n","  -- (mutant: delegate / close authority allowed)\n")])
variant('CustNoCloseTok', [("  cpiCloseTokAcct tokProg holderTok holder holder\n","  -- (mutant: NFT token account not closed)\n")])
variant('CustNoCloseThaw', [("  cpiFreezeThaw tokProg holderTok nftMint custPda 11 (AccountView.keyPtr crec) bump\n  tokenBurn tokProg holderTok nftMint holder 1\n","  tokenBurn tokProg holderTok nftMint holder 1\n")])
PY
: > logs/elf-custody-variants.log
for v in CustNoHolder CustNoLock CustNoPda CustNoPflBind CustNoXferClear CustNoFreeze CustNoPin CustNoUpgAuth CustNoGuard CustNoDestSigner CustNoDestOwnerKey CustNoInitCanon CustNoOpenCanon CustNoCfgChecks CustNoFreshDeleg CustNoCloseTok CustNoCloseThaw; do
  n=custody_$(echo ${v#Cust} | tr A-Z a-z)
  ./build-custody.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-custody-variants.log
done
shasum -a 256 build/custody_*.so build/position_custody.so
