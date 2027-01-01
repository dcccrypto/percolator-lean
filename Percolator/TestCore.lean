import LeanSVM.CPI
import LeanSVM.Input
import LeanSVM.Compiler.CertifyDriver

/-!
# A second Core for the tests

It is not deployed. The runner tests name it as the Core of a reward. It answers Op 21 `ClaimReward` with the accounts
it was given: asked for one unit it sends all of the sixth account to the fifth, signed by the third; asked for anything
else it does nothing and says yes.
-/
set_option autoImplicit false

namespace Percolator.TestCore
open LeanSVM

def entry (input : Ptr) : SolanaM Unit := do
  let (_, _, signer, mint, fifth, sixth, token, ix, _) ← Input.parse7 input
  let asked ← loadU64 ix.ptr 1
  if asked == 1 then do
    let all ← AccountView.readDataU64 sixth 64
    let decimals ← AccountView.readDataU8 mint 44
    CPI.tokenTransferChecked token sixth mint fifth signer all decimals
  else pure ()

end Percolator.TestCore
