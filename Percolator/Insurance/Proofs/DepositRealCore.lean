import Percolator.Core.Proofs.PotPayoutExample
import Percolator.Core.Proofs.RealCall
import Percolator.Insurance.Proofs.DepositArrives
import Percolator.Insurance.Proofs.DepositExamples
import Percolator.Insurance.Proofs.ReopenExample

/-!
# Percolator.Insurance.Proofs.DepositRealCore

Op 1 `Deposit` with the real Core, for both kinds of pool: a deposit that succeeds while `CoreIsDeployed` holds. With
it every promise of `Audit/InsuranceDeposit.lean` is proved.
-/
set_option autoImplicit false

namespace Percolator.Insurance.Proofs.DepositRealCore

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi Percolator.Core.Abi
open Percolator.Core.Audit.PayIn (Goal)
open Percolator.Core.Audit.PotPayout (exampleDex)
open DepositArrives DepositExamples

def poolKey : Pubkey := ⟨51, 52, 53, 54⟩

/-- A pool of this kind with 2,000 shares, whose Core is Percolator Core. -/
def poolAccount (kind : PoolKind) : ChainAcct :=
  ⟨poolKey, insPid, insPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.poolKindOff.toNat, [kind.byte]),
     (Pool.totalSharesOff.toNat, u64ToLeBytes 2_000), (Pool.percolatorProgOff.toNat, pubkeyToBytes abiVaultPid),
     (Pool.dexOff.toNat, pubkeyToBytes abiDexKey), (Pool.marketOff.toNat, pubkeyToBytes abiWMktKey),
     (Pool.quoteMintOff.toNat, pubkeyToBytes abiWMintKey), (Pool.marketIdOff.toNat, u64ToLeBytes insMktId)], false⟩

/-- A receipt of that pool with 1,000 shares. -/
def receiptAccount : ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes poolKey), (Receipt.ownerOff.toNat, pubkeyToBytes insOwnerKey)], false⟩

/-- An active market of the dex, with 10,000 of each kind of money. -/
def marketAccount : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1_000_000, patchFieldList Percolator.Rec.Market.size.toNat
    [(0, u32ToLeBytes Percolator.Rec.Market.marker), (Percolator.Rec.Market.statusOff.toNat, [STATUS_ACTIVE]),
     (Percolator.Rec.Market.dexOff.toNat, pubkeyToBytes abiDexKey),
     (Percolator.Rec.Market.marketIdOff.toNat, u64ToLeBytes insMktId),
     (Percolator.Rec.Market.insuranceOff.toNat, u64ToLeBytes 10_000),
     (Percolator.Rec.Market.bufferOff.toNat, u64ToLeBytes 10_000)], false⟩

/-- The owner's token account. -/
def sourceAccount : ChainAcct := mkTokAcct abiWDestKey insOwnerKey 500_000

def chain (kind : PoolKind) : Chain :=
  mkInsChain 200 [poolAccount kind, receiptAccount, mkSysAcct insOwnerKey 500_000, exampleDex, marketAccount,
    sourceAccount, abiMintAcct, openVaultAcct]

def metas : List TxAccMeta :=
  [⟨poolKey, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨abiDexKey, true⟩, ⟨abiWMktKey, true⟩,
   ⟨abiWDestKey, true⟩, ⟨abiWMintKey, false⟩, ⟨abiVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨abiVaultPid, false⟩]

/-- What Core is asked. -/
def asked : List (Pubkey × Bool × Bool) :=
  [(abiDexKey, true, false), (abiWMktKey, true, false), (insOwnerKey, false, true), (abiWDestKey, true, false),
   (abiWMintKey, false, false), (abiVaultKey, true, false), (splTokenProgId, false, false)]

def request (kind : PoolKind) : List UInt8 := (goalOf kind).op :: u64ToLeBytes 5_000

/-- The payment as one instruction of Core. -/
def payment (kind : PoolKind) : Percolator.Core.Audit.PayIn.Call (goalOf kind) where
  c := chain kind
  pid := abiVaultPid
  sg := [insOwnerKey]
  ix := ⟨(request kind).toArray⟩
  metas := metasOf asked
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 7
  fits := by
    cases kind
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by
    cases kind
    all_goals decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem paymentAllowed (kind : PoolKind) : (payment kind).Allowed := by
  cases kind
  all_goals
    unfold Percolator.Core.Audit.PayIn.Call.Allowed Attempt.Distinct Goal.Takes goalOf IsRecord
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
            by decide +kernel, .inl (by decide +kernel)⟩
        | exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
        | decide +kernel
        | exact List.mem_singleton_self _
        | (change metaIsWritable _ _ = true
           decide +kernel)

theorem paymentOk (kind : PoolKind) : (payment kind).ok := by
  refine Percolator.Core.Audit.PayIn.works _ _ (paymentAllowed kind) ?_ ?_
  · cases kind
    all_goals
      unfold Percolator.Core.Audit.PayIn.Call.TokensReady
      constructor
      all_goals decide +kernel
  · cases kind
    all_goals exact ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem paymentRan (kind : PoolKind) : CalleeRan abiVaultPid Percolator.Core.program (request kind) asked (chain kind)
    (payment kind).committed := by
  obtain ⟨post, run⟩ := paymentOk kind
  have committed : (payment kind).committed = commitIx (chain kind) (metasOf asked) [insOwnerKey] post := by
    unfold Attempt.committed
    rw [run]
    rfl
  have entry : Percolator.Core.program ACC_MEM_LO (payment kind).start = .ok () post := run
  rw [committed]
  refine ⟨defaultCpiHandler, [], fun _ _ => none, [insOwnerKey], (payment kind).ix, post,
    (payment kind).policy, (payment kind).unlinked, rfl, fun key => ?_, (payment kind).fits, entry,
    rfl⟩
  simp [asked]

/-- Core leaves the owner, the lamports and the size of every account that it is given. -/
theorem kept (kind : PoolKind) : ∀ a ∈ asked,
    ((payment kind).committed.acctOrEmpty a.1).owner = ((chain kind).acctOrEmpty a.1).owner ∧
    ((payment kind).committed.acctOrEmpty a.1).lamports = ((chain kind).acctOrEmpty a.1).lamports ∧
    ((payment kind).committed.acctOrEmpty a.1).data.size = ((chain kind).acctOrEmpty a.1).data.size := by
  intro a _
  have ok := paymentOk kind
  have moved := (Percolator.Core.Audit.PayIn.tokensArrive _ _ ok).2.2.2
  obtain ⟨_, ⟨live, only, size⟩, _, _⟩ := Percolator.Core.Audit.PayIn.goalGetsIt _ _ ok
  have rest := (Percolator.Core.Audit.PayIn.nothingElseChanges _ _ ok).1
  unfold Attempt.OnlyChanges at rest
  have stays : ((payment kind).after.acctOrEmpty abiWMktKey).lamports ≠ 0 := by
    intro none
    exact live ((congrArg (·.lamports) only).symm.trans none)
  have new : (payment kind).goal.new = (payment kind).committed.acctOrEmpty abiWMktKey :=
    (payment kind).after_survivor ok stays
  rw [new] at only size
  have sourceKey : (payment kind).source.key = abiWDestKey := rfl
  have vaultKey : (payment kind).vault.key = abiVaultKey := rfl
  have goalKey : (payment kind).goal.key = abiWMktKey := rfl
  rw [sourceKey, vaultKey] at moved
  rw [goalKey, sourceKey, vaultKey] at rest
  have plainSource : ((chain kind).acctOrEmpty abiWDestKey).splIsNative = 0 := by
    cases kind
    all_goals decide +kernel
  have plainVault : ((chain kind).acctOrEmpty abiVaultKey).splIsNative = 0 := by
    cases kind
    all_goals decide +kernel
  by_cases here : a.1 ∈ [abiWMktKey, abiWDestKey, abiVaultKey]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at here
    rcases here with is | is | is
    · rw [is]
      exact ⟨congrArg (·.owner) only, congrArg (·.lamports) only, size⟩
    · rw [is]
      have bytes := moved.sourceBytes
      exact ⟨bytes.1, bytes.2.2.1 plainSource, bytes.2.1⟩
    · rw [is]
      have bytes := moved.destinationBytes
      exact ⟨bytes.1, bytes.2.2.1 plainVault, bytes.2.1⟩
  · rw [rest a.1 here]
    exact ⟨rfl, rfl, rfl⟩

def real (kind : PoolKind) : Percolator.Core.Proofs.RealCall where
  program := abiVaultPid
  entry := Percolator.Core.program
  data := request kind
  accounts := asked
  start := chain kind
  left := (payment kind).committed
  ran := paymentRan kind
  kept := kept kind
  small := by
    cases kind
    all_goals decide +kernel

theorem policy (kind : PoolKind) : CpiPolicyNested insPid (real kind).cpi := by
  refine (real kind).policy (show abiVaultPid ≠ splTokenProgId by decide) (show abiVaultPid ≠ systemProgId by decide) ?_
  change ∀ a ∈ asked, a.2.1 = true → ((chain kind).acctOrEmpty a.1).owner ≠ insPid
  cases kind
  all_goals decide +kernel

/-- A deposit of 5,000 into a pool whose Core is Percolator Core. -/
noncomputable def attempt (kind : PoolKind) : Audit.Deposit where
  c := chain kind
  pid := insPid
  sg := [insOwnerKey]
  ix := packet
  metas := metas
  cpi := (real kind).cpi
  linked := [pubkeyToBytes abiVaultPid]
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by decide) fun m member => by
    have small : ∀ m ∈ metas, ((chain kind).acctOrEmpty m.key).data.size ≤ 10_000 := by
      cases kind
      all_goals decide +kernel
    exact Nat.le_trans (small m member) (by decide)
  opcode := by decide +kernel
  policy := policy kind
  unlinked := by
    unfold PinnedUnlinked
    decide +kernel

theorem allowed (kind : PoolKind) : (attempt kind).Allowed := by
  have used : (attempt kind).InUse := by
    unfold Deposit.InUse
    change byteArrayReadU32 ((chain kind).acctOrEmpty insReceiptKey).data 0 = Receipt.marker ∧
      (Receipt.readBytes ((chain kind).acctOrEmpty insReceiptKey).data).pool = poolKey ∧
      (Receipt.readBytes ((chain kind).acctOrEmpty insReceiptKey).data).owner = insOwnerKey
    cases kind
    all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold Deposit.Allowed Deposit.WellFormed Deposit.MarketTakesMoney IsMarketOf Attempt.Distinct IsRecord
  revert used
  cases kind
  all_goals
    intro used
    exact ⟨⟨rfl, by decide +kernel, by decide +kernel, .head _, by decide +kernel, .inr used, by decide +kernel,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem accepts (kind : PoolKind) : (attempt kind).CoreAccepts := by
  have request_ : (attempt kind).request = request kind := by
    cases kind
    all_goals decide +kernel
  have asked_ : (attempt kind).asked = asked := rfl
  refine ⟨?_, fun c₁ others _ => ?_⟩
  · change ∀ a ∈ [(chain kind).acctOrEmpty abiDexKey, (chain kind).acctOrEmpty abiWMktKey,
      (chain kind).acctOrEmpty abiWDestKey, (chain kind).acctOrEmpty abiVaultKey], a.executable = false
    cases kind
    all_goals decide +kernel
  · rw [request_, asked_]
    refine (real kind).accepts fun a member => others a.1 ?_ ?_
    all_goals
      change a ∈ asked at member
      simp only [asked, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        intro same
        cases kind
        all_goals revert same
        all_goals decide +kernel

theorem withTheRealCore : ∀ kind, ∃ d : Audit.Deposit, d.ok ∧ d.kind = kind ∧ d.CoreIsDeployed := by
  intro kind
  refine ⟨attempt kind, DepositPromises.works_if _ (allowed kind) (accepts kind), ?_, (real kind).deployed⟩
  unfold Deposit.kind
  cases kind
  · exact ite_eq_left (by decide +kernel)
  · exact ite_eq_right (by decide +kernel)

theorem someCallSucceeds : Deposit.SomeCallSucceeds := ⟨stand_in.1, stand_in.2, withTheRealCore⟩

theorem deposit_promises : Deposit.Promises :=
  ⟨DepositPromises.only_and_always, DepositPromises.asks, DepositPromises.pool_has_more,
    DepositPromises.receipt_has_more, DepositPromises.only_rounding, DepositPromises.others, moneyArrives,
    someCallSucceeds, ReopenExample.opensAgain, DepositPromises.stays_above_floor⟩

end Percolator.Insurance.Proofs.DepositRealCore

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs.DepositRealCore."
