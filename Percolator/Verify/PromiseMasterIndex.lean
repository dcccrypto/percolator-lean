import Percolator.Verify.CoreGenesisLedgerTrace
import Percolator.Verify.CoreGenesisTraceWitness
import Percolator.Verify.CoreGenesisTraceExtraWitness
import Percolator.Verify.CoreGenesisTraceOp23Witness
import Percolator.Verify.LedgerTraceInitDexAccounting
import Percolator.Verify.LedgerTraceNonNative
import Percolator.Verify.LedgerTraceOpAccounting
import Percolator.Verify.LedgerTraceSplTransferWitness
import Percolator.Verify.Promise6ProgCompanionKit
import Percolator.Verify.Promise6ProgCompanionSteps
import Percolator.Verify.Promise6ProgGovIncSteps
import Percolator.Verify.Promise6ProgGovIncExtra
import Percolator.Verify.Promise6ProgCompanionCpi
import Percolator.Verify.Promise6ProgLinkedCpi
import Percolator.Verify.Promise6ProgCompiledRefinement
import Percolator.Verify.PromiseCrossProgramAudit
import Percolator.Verify.Promise6ProgLinkedWitness
import Percolator.Verify.PromiseCertifiedForward
import Percolator.Verify.PromiseCompBackwardSafety
import Percolator.Verify.PromiseCoreBackwardSafety
import Percolator.Verify.PromiseCoreCompiledBridge
import Percolator.Verify.PromiseCoreCranksFwd
import Percolator.Verify.PromiseCoreFlatExit
import Percolator.Verify.PromiseCoreMultiDex
import Percolator.Verify.PromiseCoreOutageWindDown
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Verify.PromiseGovIncRewardFwd
import Percolator.Verify.PromiseGovernanceAndIncentives
import Percolator.Verify.PromiseInsBufDelayedExitFwd
import Percolator.Verify.PromiseInsBufWithdrawCpi
import Percolator.Verify.PromiseInsBufWithdrawFwd
import Percolator.Verify.PromiseIncentiveClaim
import Percolator.Verify.PromiseLinkedCoreCpi
import Percolator.Verify.PromiseRewardAndOracles
import Percolator.Verify.PromiseRewardClaimFwd
import Percolator.Verify.PromiseVaultDelayedExitFwd
import Percolator.Verify.PromiseVaultPayFwd
import Percolator.Verify.PureTradeCore
import Percolator.Verify.Simd0460Safety
import Percolator.Verify.TypedCertifiedElfNonVacuity
import Percolator.Verify.TypedCertifiedMatcherBytes

/-!
# Audit entry points

This module imports the proof families. `TypedHygieneCheck` audits their transitive closure.
The numbered claims, theorem links, assumptions and remaining gaps are in `INVARIANTS.md`.

* Start at `PromiseCoreWaveHandlersLiq.core_wave_handlers` for all 21 Core handlers.
  `TypedChainComposition.typed_of_exec` connects dispatch to the typed step relation.
  `PromiseCoreCompiledBridge.reaped_trace_safety` tracks market lifetimes across zero-lamport deletion.
* `PromiseCoreWaveHandlersSimple.core_dispatch_funding_cap` checks the serialized oracle update.
  The adapter and matcher claims are grouped in `PromiseRewardAndOracles`.
* For exit liveness see `PromiseCoreFlatWithdrawFwd` and the two delayed-exit queue modules.
  `PromiseInsBufWithdrawCpi.delayed_settlement_of_ledger` links the request and wait to the 4-effect
  Core + classic SPL withdrawal settlement directly from pre-state ledger facts (`withdraw_cpi_settled`).
  `PromiseVaultPayFwd.delayed_settlement_of_ledger` connects the queued vault request and wait to the
  7-effect Core + classic SPL withdrawal settlement directly from pre-state ledger facts (`withdrawVault_cpi_settled`).
  `PromiseIncentiveClaim` and `PromiseRewardClaimFwd` prove mint and transfer under SPL checks.
  See `PromiseLpExitGame` for model strategies.
* `Promise6ProgCompiledRefinement` maps Core operations to ledger changes with arbitrary
  `0 ≤ s.vNav ≤ s.userCash` (via `CoreStep.vaultTradePnl`), discharging `CoreRely` directly from
  compiled handler footprints on covered non-Core-CPI companion ops (`Promise6ProgCompanionCpi`)
  and lifting real 2-level linked `InsuranceModule` Op 2 → `Core.dispatch` → SPL v1 steps from
  purely pre-state `LinkedInsWithdrawPre` (`Promise6ProgLinkedCpi`, ZERO `CoreRely` and ZERO
  existential post-state decomposition). Insurance reserves remain pinned at `s.iReserved = 0`
  matching the on-chain cap-only queue. `PromiseCrossProgramAudit` proves the cross-program
  `Percolator.Audit.CrossProgramCustody` C13 + depositor-claim promise, its concrete numerical
  witness, and the concrete linked `MultiProgTxStep` witness `insurance_linked_multiProg_witness`.
* `PromiseCertifiedForward` transfers successful runs to machine executions under certificate and
  runtime hypotheses. The witness below concerns model histories only.
-/

set_option autoImplicit false

namespace Percolator.Verify.PromiseMasterIndex

open Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.PromiseCoreWorld
open Percolator.Verify.PromiseCoreFlatExit
open Percolator.Verify.PromiseCrossProgram6

/-- Master non-vacuity witness confirming Core outage exit, Vault LP ledger, and
    6-program Rely-Guarantee composition are all simultaneously inhabited. -/
theorem master_promise_layers_inhabited :
    (∃ w w' u m, CoreTrace GenesisCoreWorld w ∧
      (∃ mk, w.markets m = some mk ∧ ¬ w.Fresh mk) ∧
      FullExit u w w' ∧ w'.paidOut u = 100) ∧
    (∃ sₙ, Star (MultiModuleStep (percolator6 7 9 2000)) genesis sₙ ∧
      GlobalSafe 7 9 2000 sₙ ∧ sₙ.coreVault = 205 ∧ sₙ.vNav = 40 ∧
      sₙ.insurance = 75 ∧ sₙ.gEscrow = 10) ∧
    (AbstractWorld.AbstractTrace PromiseVaultLp.VaultStep
      ⟨1_000, 2_000, 0, 0⟩ ⟨1_200, 2_400, 500, 300⟩) :=
  ⟨by
      obtain ⟨w, w', h1, h2, h3, h4⟩ := outage_exit_witness
      exact ⟨w, w', _, _, h1, h2, h3, h4⟩,
    by
      obtain ⟨sₙ, hTr, hSafe, h1, _, h3, _, h5, _, _, _, _, h9, _, _⟩ := percolator6_trace_witness
      exact ⟨sₙ, hTr, hSafe, h1, h3, h5, h9⟩,
    PromiseVaultLp.vault_ledger_witness⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseMasterIndex."

end Percolator.Verify.PromiseMasterIndex
