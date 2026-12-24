import Percolator.Insurance.Proofs.DepositExamples
import Percolator.Insurance.Proofs.ForfeitPromises

/-!
# A buffer pool that losses have closed opens again

A buffer of 1 unit for 1,000,000 shares. The pool takes no deposit. The holder of all shares but the locked 1,000
forfeits them, which costs nothing, and the pool that this leaves takes a deposit (`Deposit.OpensAgain`).
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.ReopenExample

open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec
open Percolator.Insurance.Abi Percolator.Insurance.Audit
open DepositExamples

/-- A buffer pool with `total` shares. -/
def poolWith (total : UInt64) : ChainAcct :=
  ⟨poolKey, insPid, insPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.poolKindOff.toNat, [1]), (Pool.totalSharesOff.toNat, u64ToLeBytes total),
     (Pool.percolatorProgOff.toNat, pubkeyToBytes insCoreProgKey), (Pool.dexOff.toNat, pubkeyToBytes insDexKey),
     (Pool.marketOff.toNat, pubkeyToBytes insMktKey), (Pool.quoteMintOff.toNat, pubkeyToBytes insMintKey),
     (Pool.marketIdOff.toNat, u64ToLeBytes insMktId)], false⟩

/-- The owner's receipt, with `shares` shares. -/
def receiptWith (shares : UInt64) : ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes shares),
     (Receipt.poolOff.toNat, pubkeyToBytes poolKey), (Receipt.ownerOff.toNat, pubkeyToBytes insOwnerKey)], false⟩

/-- An active market whose buffer has 1 unit left. -/
def lostMarket : ChainAcct :=
  ⟨insMktKey, insCoreProgKey, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), (Percolator.Rec.Market.statusOff.toNat, [STATUS_ACTIVE]),
     (Percolator.Rec.Market.dexOff.toNat, pubkeyToBytes insDexKey),
     (Percolator.Rec.Market.marketIdOff.toNat, u64ToLeBytes insMktId),
     (Percolator.Rec.Market.bufferOff.toNat, u64ToLeBytes 1)], false⟩

def world (total shares : UInt64) : Chain :=
  mkInsChain 200 [poolWith total, receiptWith shares, mkSysAcct insOwnerKey 500_000, mkInsDexAcct, lostMarket,
    mkSysAcct source 1, mkMintAcct, mkSysAcct vault 1, mkCoreProgAcct]

/-- Before the forfeit, and after it: only the locked shares are left. -/
def shutWorld : Chain := world 1_000_000 999_000
def openWorld : Chain := world 1_000 0

theorem smallShut : ∀ m ∈ DepositExamples.metas, (shutWorld.acctOrEmpty m.key).data.size ≤ 10_000 := by decide +kernel
theorem smallOpen : ∀ m ∈ DepositExamples.metas, (openWorld.acctOrEmpty m.key).data.size ≤ 10_000 := by decide +kernel

def forfeitMetas : List TxAccMeta := [⟨poolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insMktKey, false⟩]

def forfeit : Audit.Forfeit where
  c := shutWorld
  pid := insPid
  sg := [insOwnerKey]
  ix := ⟨#[6]⟩
  metas := forfeitMetas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 4
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 4 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans ((show ∀ m ∈ forfeitMetas, (shutWorld.acctOrEmpty m.key).data.size ≤ 10_000 by decide +kernel)
      m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed insPid
  unlinked := unlinked_nil

/-- The deposit of `DepositExamples` (5,000 units, at least 1,000 shares) on one of the two chains. -/
def pay (c : Chain) (small : ∀ m ∈ DepositExamples.metas, (c.acctOrEmpty m.key).data.size ≤ 10_000) : Audit.Deposit where
  c := c
  pid := insPid
  sg := [insOwnerKey, insReceiptKey]
  ix := packet
  metas := DepositExamples.metas
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member =>
    Nat.le_trans (small m member) (by decide)
  opcode := by decide +kernel
  policy := othersAccept_allowed insPid
  unlinked := unlinked_nil

theorem forfeit_ok : forfeit.ok := by
  refine (ForfeitPromises.only_and_always.2 forfeit).mpr ?_
  have there : IsMarketOf forfeit.pool.before forfeit.mkt := by
    unfold IsMarketOf
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Forfeit.Allowed Forfeit.WellFormed Forfeit.worth Attempt.Distinct IsRecord
  rw [ite_eq_left there]
  exact ⟨⟨rfl, by decide +kernel, .head _, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem shut : (pay shutWorld smallShut).WellFormed ∧ (pay shutWorld smallShut).MarketTakesMoney ∧
    0 < (pay shutWorld smallShut).minted ∧ ¬ (pay shutWorld smallShut).ok := by
  have used : (pay shutWorld smallShut).InUse := by
    unfold Deposit.InUse
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨?_, ?_, by decide +kernel, fun ok => ?_⟩
  · unfold Deposit.WellFormed Attempt.Distinct IsRecord
    exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, .inr used, by decide +kernel,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · unfold Deposit.MarketTakesMoney IsMarketOf
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · have low := ((DepositPromises.only_and_always.2 _).1 ok).2.2.2.2.2.2
    revert low
    decide +kernel

theorem again_allowed : (pay openWorld smallOpen).Allowed := by
  have used : (pay openWorld smallOpen).InUse := by
    unfold Deposit.InUse
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf Attempt.Distinct IsRecord
  exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, .inr used, by decide +kernel,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem again_accepts : (pay openWorld smallOpen).CoreAccepts := by
  refine ⟨by decide +kernel, fun c₁ ⟨_, same⟩ =>
    takes (show insCoreProgKey ≠ _ by decide) (show insCoreProgKey ≠ _ by decide) fun a listed => ?_⟩
  rw [(same a.1).2]
  have passed : a.1 ∈ DepositExamples.metas.map TxAccMeta.key := by
    change a ∈ [(insDexKey, true, false), (insMktKey, true, false), (insOwnerKey, false, true),
      (source, true, false), (insMintKey, false, false), (vault, true, false),
      (splTokenProgId, false, false)] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    unfold DepositExamples.metas
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
    all_goals simp
  obtain ⟨m, member, is⟩ := List.mem_map.mp passed
  rw [← is]
  exact smallOpen m member

theorem left_by_forfeit : (pay openWorld smallOpen).pool.before = forfeit.pool.after := by
  have fewer := ForfeitPromises.pool_has_fewer forfeit forfeit_ok
  have total : forfeit.pool.after.totalShares = 1000 := by
    refine UInt64.toNat_inj.mp ?_
    have sum := fewer.2
    have held : forfeit.receipt.before.shares.toNat = 999_000 := by decide +kernel
    have all : forfeit.pool.before.totalShares.toNat = 1_000_000 := by decide +kernel
    change _ = 1000
    omega
  rw [fewer.1, total]
  decide +kernel

theorem opensAgain : Deposit.OpensAgain :=
  ⟨forfeit, pay shutWorld smallShut, pay openWorld smallOpen, forfeit_ok, by decide +kernel, by decide +kernel, shut.1, shut.2.1, shut.2.2.1,
    shut.2.2.2, left_by_forfeit, by decide +kernel, DepositPromises.works_if _ again_allowed again_accepts⟩

end Percolator.Insurance.Proofs.ReopenExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.ReopenExample."
