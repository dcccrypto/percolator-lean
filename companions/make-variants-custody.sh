#!/bin/bash
# Test-only mutants of Companions/PositionCustody.lean for fail-first (RED) evidence (never deployed outside the local simnet):
#  CustNoHolder  = N1 removed: no holder gate on Withdraw/Trade/TWM/SetMatcher/Close  -> the non-holder / transferred-NFT rows go RED
#  CustNoLock    = N3 removed: mint authority is not revoked at Open (supply can grow)   -> O1.nft-supply-locked / O2 rows go RED
#  CustNoPda     = N2 removed at Open: the owner PDA is not verified and may sign       -> O0.pda-is-a-wallet-that-signs lands (RED)
#  CustNoPflBind = portfolio != rec.portfolio is not checked                             -> T3.portfolio-not-the-records rows go RED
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
variant('CustNoLock', [("  cpiRevokeMintAuth tokProg nftMint custPda (AccountView.keyPtr crec) bump\n  checkFinalNftMint nftMint\n","  -- (mutant: mint authority not revoked)\n")])
variant('CustNoPda', [("""  SolanaM.require (!(← AccountView.isSigner custPda)) CErr.badPda
  verifyPda3 TAG_CUST (AccountView.keyPtr crec) bump progId (AccountView.keyPtr custPda) CErr.badPda
  -- NFT mint""","""  -- (mutant: custody PDA not verified)
  -- NFT mint""")])
variant('CustNoPflBind', [], regex=[(r'^.*CErr\.pflMismatch.*\n','  -- (mutant: portfolio pin removed)\n')])
PY
: > logs/elf-custody-variants.log
for v in CustNoHolder CustNoLock CustNoPda CustNoPflBind; do
  n=custody_$(echo ${v#Cust} | tr A-Z a-z)
  ./build-custody.sh Companions.Variants.$v $n 2>&1 | grep -v "^info\|Replayed\|^ℹ\|^trace" >> logs/elf-custody-variants.log
done
shasum -a 256 build/custody_*.so build/position_custody.so
