import Percolator.Governance.Abi.Governance
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Governance.Proofs.GovernanceKernelWitnesses

Cached `decide +kernel` real-dispatch `govOk` certificates for the heavy-CPI fixtures
(`Op 0 InitGovRealm` and `Op 1 LockVoteCoins`), isolated in a tiny leaf so `GovernanceNV`
rebuilds in seconds.
-/
namespace Percolator.Governance.Proofs

open Percolator.Governance.Impl
open Percolator.Governance.Audit
open Percolator.Governance.Abi

theorem initRealm_ok :
    govOk initRealmChain abiGovPid initRealmMs [abiRealmKey] initRealmIx50 = true := by
  decide +kernel

theorem lockSig_ok :
    govOk lockPassChain abiGovPid lockMs [abiOwnerKey] (lockVoteIx 100) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
