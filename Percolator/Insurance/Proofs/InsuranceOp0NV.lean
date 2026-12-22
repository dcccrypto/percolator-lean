/-
  Percolator.Insurance.Proofs.InsuranceOp0NV
  Frozen kernel-decided `Op 0 InitPool` concrete witness (`initPool_genesis_ok`) for
  `ShareLedgerGenesisNV` Part 1 (reusing the `initPoolPreFundedAccts` fixture).
-/
import Percolator.Insurance.Abi.Insurance
import Percolator.Insurance.Audit.Insurance

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open Percolator.Insurance.Audit Percolator.Insurance.Abi

theorem initPool_genesis_ok :
    insOk (mkInsChain 10 initPoolPreFundedAccts) insPid
      (initPoolMetas insPoolKey insPayerKey insMktKey insDexKey insMintKey insCoreProgKey)
      [insPayerKey] (initPoolIx insPoolBump insPoolCooldown insPoolRent insPoolDelay 0) = true := by
  decide +kernel

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
