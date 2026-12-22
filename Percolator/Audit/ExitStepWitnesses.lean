import Percolator.Audit.ExitStepQueueChains
import Percolator.Insurance.Abi.Insurance
import Percolator.Vault.Proofs.VaultWitnessOpen

/-!
# Percolator.Audit.ExitStepWitnesses

Concrete states on which the premises of the two request instances hold together (`percolator-lean#352`):
a live insurance market for `insRequest_exitStep`, and a vault portfolio with an open leg for
`pvRequest_exitStep`. Success comes from the `Enabled → ok` direction of the instance.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler (prefixIndex)

/-! ### 1. Insurance Op 4: exit cap 40 -/

section Insurance
open Percolator.InsuranceModule Percolator.Insurance.Abi Percolator.Insurance.Audit
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit (ixReq)

/-- Insurance 1000, 100 fronted and 1100 pool shares, so 40 requested shares are capped at 40. -/
def insLiveChain : Chain :=
  mkInsChain 1000
    [ mkInsPoolAcct 1_100 insPoolDelay insMktId
    , mkInsReceiptAcct insOwnerKey 100 0 0 0 0 10
    , mkSysAcct insOwnerKey 500_000
    , mkInsMktAcct insMktId 1_000 100 ]

abbrev insLiveMetas : List TxAccMeta := requestMetas insPoolKey insReceiptKey insOwnerKey insMktKey

theorem insLive_setup : LocalTxSetup insLiveChain insLiveMetas [insOwnerKey] (requestWithdrawIx 40) insPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem insLive_ready :
    RequestReady insLiveChain insPid insPoolKey insReceiptKey insOwnerKey insMktKey (requestWithdrawIx 40) := by
  constructor
  all_goals decide +kernel

theorem insLive_funded : Funded insLiveChain insLiveMetas := by
  unfold Funded
  decide +kernel

/-- The fixture as an Op 4 setup. -/
theorem insLive_requeue : InsRequeueReady insPid insPoolKey insReceiptKey insOwnerKey insMktKey {} insLiveChain
    insLiveChain [insOwnerKey] (requestWithdrawIx 40) :=
  { keeps := ⟨rfl, rfl⟩
    setup := PrefixWithDup.ofLocal (fun _ => trivial) insLive_setup (by decide)
    funded := insLive_funded
    auth := by decide
    writable := rfl
    request := insLive_ready }

/-- **A live Insurance request** succeeds through real dispatch and writes exit cap 40 to the receipt. -/
theorem ins_requestWithdraw_live_witness :
    insDispatch.ok insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40) = true ∧
      (recOf (insDispatch.run insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40))
        insReceiptKey).exitCap = 40 := by
  have S := insLive_requeue.setup
  have idle : (recOf insLiveChain insReceiptKey).pending = 0 := by decide +kernel
  have hIn := insReq_input insLiveChain insPid ⟨insPoolKey, false⟩ ⟨insReceiptKey, true⟩ ⟨insOwnerKey, false⟩
    ⟨insMktKey, false⟩ [] [insOwnerKey] (requestWithdrawIx 40) S.lenLe
  have hE := price (q := {}) (sg := [insOwnerKey]) S.toStrict insLive_ready (by decide) idle (by decide +kernel)
  have en : InsRequestEnabled (Query.inputs insLiveChain insLiveMetas [insOwnerKey] (requestWithdrawIx 40) insPid
      (prefixIndex 4 S.lenLe)) insLiveChain :=
    ⟨_, (congrArg (fun y => (requestAction (poolOf insLiveChain insPoolKey).kind).eval y insLiveChain.slot)
      hIn).trans hE⟩
  have main := insRequest_exitStep.1 insLiveChain insPid insLiveMetas [insOwnerKey] (requestWithdrawIx 40) S
    (by decide) (by decide +kernel) trivial
  refine ⟨main.1.mpr ⟨en, trivial⟩, ?_⟩
  rw [insRequeue_readback insLive_requeue idle (main.2.2.2 ⟨en, trivial⟩)]
  decide +kernel

end Insurance

/-! ### 2. Vault Op 5 with an open leg -/

section Vault
open Percolator.PercolatorVault Percolator.Vault.Audit Percolator.Vault.Proofs Percolator.Vault.Proofs.Witness248
open Percolator.Verify.PromiseVaultDelayedExitFwd
open Percolator.Verify.PromiseDelayedExitFwdKit
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition (legOf)

/-- The open leg of the fixture passes Op 5's leg checks: the walk reaches its market at account 5. -/
theorem open0_legs : PvLegs openChain0 openReqMetas0 wPflPk wCorePid 0 := by
  refine ⟨open0_ready, fun i hi act _ => ?_⟩
  have market : (legOf (openChain0.acctOrEmpty wPflPk) i).market = wMktPk := by
    by_cases h : i = 0
    · exact h ▸ open0_leg.2.1
    · exact absurd (open0_idle i hi h) act
  refine ⟨5, by decide, Nat.le_refl _, market.symm, fun k hk lo hi a ha => ?_⟩
  obtain rfl : k = 5 := Nat.le_antisymm hi lo
  exact (List.nodup_iff_pairwise_ne.mp open0_reqSetup.keys |> List.pairwise_map.mp |> List.pairwise_iff_getElem.mp)
    a 5 (Nat.lt_trans ha hk) hk ha

/-- Op 5 succeeds once its query evaluates and the leg checks pass, stated on the account keys. -/
theorem pvRequest_ok_of_eval {c : Chain} {pid vault receipt owner pfl perc : Pubkey} {mkts : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {fs : Contract.Words × Contract.Words} {pnl : UInt64}
    (S : PrefixWithDup 5 (fun _ => .distinct) c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = 5)
    (hE : requestAction.eval (reIdx pvReqPos (Query.inputs c
      (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix pid
      (prefixIndex 5 S.lenLe))) c.slot = .ok fs)
    (legs : PvLegs c (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) pfl perc pnl)
    (fit : (equity (pflOf c pfl)).toNat + pnl.toNat < 2 ^ 64) :
    pvDispatch.ok c pid (exitMetas vault receipt owner false (⟨pfl, false⟩ :: ⟨perc, false⟩ :: mkts)) sg ix
      = true :=
  (vault_request_delayed_exists S hPos hOp ⟨⟨_, hE⟩, pnl, legs, fit⟩).1

/-- **A live Vault request with an open leg** succeeds through real dispatch. -/
theorem vault_requestWithdraw_open_leg_witness :
    pvDispatch.ok openChain0 wPid openReqMetas0 wSg (requestWithdrawIx 100000) = true ∧
      (legOf (openChain0.acctOrEmpty wPflPk) 0).active ≠ 0 ∧
      (legOf (openChain0.acctOrEmpty wPflPk) 0).side ≠ SIDE_FLAT := by
  have metas : openReqMetas0 =
      exitMetas wVaultPk wRecPk wOwnPk false (⟨wPflPk, false⟩ :: ⟨wCorePid, false⟩ :: [⟨wMktPk, false⟩]) := rfl
  have legs := open0_legs
  rw [metas] at legs ⊢
  have S : PrefixWithDup 5 (fun _ => .distinct) openChain0
      (exitMetas wVaultPk wRecPk wOwnPk false (⟨wPflPk, false⟩ :: ⟨wCorePid, false⟩ :: [⟨wMktPk, false⟩])) wSg
      (requestWithdrawIx 100000) wPid := PrefixWithDup.ofLocal (fun _ => trivial) (metas ▸ open0_reqSetup) (by decide)
  have hE := pvRequest_eval (sg := wSg) (ix := requestWithdrawIx 100000) (mkts := [⟨wMktPk, false⟩])
    open0_bound open0_pinned (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) S.lenLe
  have fit : (equity (pflOf openChain0 wPflPk)).toNat + (0 : UInt64).toNat < 2 ^ 64 := by decide +kernel
  exact ⟨pvRequest_ok_of_eval S (by decide) (by decide +kernel) hE legs fit, open0_leg.1 ▸ by decide,
    open0_leg.2.2 ▸ by decide⟩

end Vault

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Audit.")

end Percolator.Audit
