import Percolator.Core.Proofs.ClaimRewardRuns
import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.ClaimArrivesStart

/-!
# Percolator.Reward.Proofs.CollectRealCore

`Collect` with the real Core: its claim is one that Core would pay (`ClaimReward.runs`), so it is enough that
Solana runs a call that would succeed. And the premises hold together.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.Collect

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedCpiHandler
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.Collect

theorem succeedsWithTheRealCore : SucceedsWithTheRealCore := fun d may grants real => by
  refine works d may grants fun some_ => ?_
  obtain ⟨would, answers⟩ := real some_
  have facts := would
  obtain ⟨dexRec, apart, mktLives, nonzero, atVault, atMint, vaultLives, ready, other, destLives, sizes⟩ := facts
  have live : d.live := by
    refine Decidable.byContradiction fun dead => some_ ?_
    unfold Call.claim
    exact ite_eq_right dead
  have claimed : d.claim = d.market.before.rewardAccrued := by
    unfold Call.claim
    exact ite_eq_left live
  obtain ⟨owner, size, marker, sameDex, -, recipient⟩ := live
  have different (i j : Fin Collect.count) (ne : i ≠ j) : d.key i ≠ d.key j :=
    d.apart_of_distinct may.count may.distinct ne
  let ix : ByteArray := ⟨d.coreData.toArray⟩
  have data : ix.data.toList = d.coreData := by simp [ix]
  have long : ix.size = 9 := by
    change d.coreData.toArray.size = 9
    rw [List.size_toArray]
    rfl
  have opcode : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimReward := ⟨by omega, rfl⟩
  have amount : byteArrayReadU64 ix 1 = d.claim := (claimAsked data).1
  have small : ∀ m ∈ metasOf d.coreAccounts, (d.c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro m member
    obtain ⟨a, listed, rfl⟩ := List.mem_map.mp member
    exact sizes a listed
  have keys : ((metasOf d.coreAccounts).map TxAccMeta.key).Nodup := by
    change [d.key Collect.dex, d.key Collect.market, d.key Collect.authority, d.key Collect.quoteMint,
      d.key Collect.dexVault, d.key Collect.quoteVault, d.key Collect.token].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals exact different _ _ (by decide)
  have packet : ix.size ≤ PACKET_DATA_SIZE := by
    rw [long]
    decide
  have few : (metasOf d.coreAccounts).length ≤ MAX_TX_ACCOUNTS := by
    change 7 ≤ MAX_TX_ACCOUNTS
    decide
  let core : Percolator.Core.Audit.ClaimReward.Call :=
    { c := d.c
      pid := d.core.key
      sg := [d.authority.key]
      ix := ix
      metas := metasOf d.coreAccounts
      cpi := defaultCpiHandler
      linked := []
      returns := fun _ _ => none
      enough := (by decide : 7 ≤ 7)
      fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes few packet small
      opcode := opcode
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have dexOld : core.dex.old = d.dex.old := rfl
  have mktOld : core.mkt.old = d.market.old := rfl
  have mintOld : core.mint.old = d.quoteMint.old := rfl
  have vaultOld : core.vault.old = d.dexVault.old := rfl
  have destOld : core.dest.old = d.quoteVault.old := rfl
  have dexRead : core.dex.before = Percolator.Rec.Dex.readBytes d.dex.old.data := by
    change Percolator.Rec.Dex.readBytes core.dex.old.data = _
    rw [dexOld]
  have mktRead : core.mkt.before = d.market.before := by
    change Percolator.Rec.Market.readBytes core.mkt.old.data = Percolator.Rec.Market.readBytes d.market.old.data
    rw [mktOld]
  have asked_ : core.asked = d.claim := amount
  have paid : core.amount = d.claim := by
    unfold Percolator.Core.Audit.ClaimReward.Call.amount
    rw [asked_, ite_eq_right some_]
  have writes (k : Pubkey) (listed : (⟨k, true⟩ : TxAccMeta) ∈ metasOf d.coreAccounts) :
      metaIsWritable (metasOf d.coreAccounts) k = true :=
    List.any_eq_true.mpr ⟨_, listed, by simp⟩
  have allowed : core.Allowed := by
    have record : IsRecord d.market.old d.core.key Percolator.Rec.Market.size Percolator.Rec.Market.marker :=
      ⟨mktLives, owner, size, marker⟩
    refine ⟨rfl, keys, Nat.le_of_eq long.symm, writes d.market.key ?_, writes d.quoteVault.key ?_,
      writes d.dexVault.key ?_, dexOld.symm ▸ dexRec, mktOld.symm ▸ record, mktRead ▸ sameDex, mktRead ▸ recipient,
      List.mem_singleton_self _, mktRead ▸ recipient ▸ nonzero, dexRead ▸ atVault, dexRead ▸ atMint,
      may.accounts.2.2.2.2.2, destOld.symm ▸ destLives, vaultOld.symm ▸ vaultLives, ?_, ?_⟩
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    · rw [paid]
      exact UInt64.pos_iff_ne_zero.mpr some_
    · rw [paid, mktRead, claimed]
      exact UInt64.le_refl _
  have tokens : core.TokensReady := by
    unfold Percolator.Core.Audit.ClaimReward.Call.TokensReady
    rw [dexRead, paid, vaultOld, mintOld, destOld]
    exact ready
  have run := Percolator.Core.Audit.ClaimReward.runs core allowed tokens ⟨small, few, packet, keys⟩
    (caller := d.pid) (by exact other) (accounts := d.coreAccounts) rfl (fun key => by
      change key ∈ [d.authority.key] ↔ _
      simp [Call.coreAccounts])
  exact answers apart (data ▸ run)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.Collect.succeedsWithTheRealCore"

end Percolator.Reward.Proofs.Collect
