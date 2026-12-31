import Percolator.Reward.Proofs.ClaimArrivesWitness

/-!
# Percolator.Reward.Proofs.ClaimArrivesStart

The `Collect` of the witness of `ClaimArrives`, and its premises together.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimArrivesWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerCpiWriteback (acctOrEmpty_key)
open Percolator Percolator.Reward Percolator.Reward.Audit.Collect Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wClaim)
open Percolator.Core.Audit.PotPayout (exampleDex)

/-! ### `Collect` with this `cpi` -/

def metas : List TxAccMeta :=
  [⟨wConfig, false⟩, ⟨abiWMktKey, true⟩, ⟨wClaim, false⟩, ⟨abiDexKey, false⟩, ⟨abiWMintKey, false⟩,
    ⟨abiVaultKey, true⟩, ⟨abiWDestKey, true⟩, ⟨splTokenProgId, false⟩, ⟨abiVaultPid, false⟩]

noncomputable def attempt : Call :=
  { c := chain, pid := wPid, sg := [], ix := ⟨⟨[5]⟩⟩, metas := metas, cpi := cpi,
    linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel
    policy := policy, unlinked := by unfold PinnedUnlinked; decide +kernel }

private theorem claims : attempt.claim = 500000 := by decide +kernel

private theorem allowed : attempt.Allowed := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals
    first
      | decide +kernel
      | (unfold Attempt.Distinct
         decide +kernel)
      | (unfold IsRecord
         decide +kernel)
      | exact ⟨252, by unfold CanonicalBump; decide +kernel⟩

private theorem grants : attempt.Grants := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | decide +kernel
      | (change metaIsWritable _ _ = true
         decide +kernel)

/-- The core of this `cpi` accepts the claim of every `Collect` that claims from these accounts. -/
theorem accepts_of (d : Call) (answered : d.cpi = cpi) (core : d.core.key = abiVaultPid) (claim : d.claim = 500000)
    (keys : [(d.dex.key, false, false), (d.market.key, true, false), (d.authority.key, false, true),
      (d.quoteMint.key, false, false), (d.dexVault.key, true, false), (d.quoteVault.key, true, false),
      (d.token.key, false, false)] = claimAccounts)
    (agree : ∀ a ∈ claimAccounts, d.c.acctOrEmpty a.1 = chain.acctOrEmpty a.1) : d.CoreAccepts := by
  intro _ mem inv shown
  unfold Call.coreData Call.coreAccounts at shown
  rw [claim, keys, core] at shown
  change Presents mem inv abiVaultPid claimData claimAccounts d.c at shown
  have same : ∀ a ∈ claimAccounts, chain.acctOrEmpty a.1 = d.c.acctOrEmpty a.1 := fun a member =>
    (agree a member).symm
  have ours : Presents mem inv abiVaultPid claimData claimAccounts chain :=
    { shown with
      infos := shown.infos.trans (List.map_congr_left fun a member =>
        congrArg CpiAccountSnapshot.of (same a member).symm)
      executable := fun i a info declared found plain =>
        shown.executable i a info declared found (same a (List.mem_of_getElem? declared) ▸ plain) }
  have here : memReadPubkey mem inv.progKeyPtr = abiVaultPid :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans ours.program)
  refine ⟨written mem inv, ?_, limits ours⟩
  rw [answered]
  change cpi mem inv = (0, written mem inv)
  unfold cpi
  rw [ite_eq_left here, ite_eq_left ours]

private theorem accepts : attempt.CoreAccepts :=
  accepts_of attempt rfl (by decide +kernel) claims (by decide +kernel) (fun _ _ => rfl)

theorem premisesHold : ∃ d : Call, d.ok ∧ d.claim ≠ 0 ∧ CoreIsDeployed d :=
  ⟨attempt, Percolator.Reward.Proofs.Collect.works attempt allowed grants accepts,
    by rw [claims]; decide, deployed⟩

/-- The premises of `SucceedsWithTheRealCore` hold together on this call, with something to claim. -/
theorem realCorePremisesHold : ∃ d : Call, d.Allowed ∧ d.Grants ∧ d.claim ≠ 0 ∧ d.CoreWouldTake ∧ d.CoreAnswers := by
  have some_ : attempt.claim ≠ 0 := by
    rw [claims]
    decide
  refine ⟨attempt, allowed, grants, some_, ?_, fun _ _ => accepts some_⟩
  have ready : Percolator.Core.Audit.Payment.VaultReady attempt.core.key attempt.dex.key
      (Percolator.Rec.Dex.readBytes attempt.dex.old.data).vaultBump
      (Percolator.Rec.Dex.readBytes attempt.dex.old.data).decimals attempt.dexVault.old attempt.quoteMint.old
      attempt.quoteVault.old attempt.dexVault.key attempt.quoteMint.key attempt.claim := by
    refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
    constructor
    all_goals decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ready, ?_, ?_, ?_⟩
  · unfold IsRecord
    decide +kernel
  all_goals decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.ClaimArrivesWitness."

end Percolator.Reward.Proofs.ClaimArrivesWitness
