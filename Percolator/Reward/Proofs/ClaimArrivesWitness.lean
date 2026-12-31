import LeanSVM.Verify.InputCpiSpecs
import LeanSVM.Verify.TokenLayout
import LeanSVM.Verify.CpiCommitAuto
import LeanSVM.Verify.DslPdaSeedTable
import LeanSVM.Verify.HandlerCpiWriteback
import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Abi.Fixtures
import Percolator.Core.Proofs.PotPayoutExample
import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.StartEpochWitness
import Percolator.Reward.Proofs.CollectWorks

/-!
# Percolator.Reward.Proofs.ClaimArrivesWitness

The chain and the `cpi` of the witness that the premises of `ClaimArrives` hold together: the `cpi` answers a claim
of 500,000 with what one instruction of Percolator Core leaves. Nothing is evaluated through Core: that the claim
succeeds there is Core's `Works`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.ClaimArrivesWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.HandlerCpiWriteback (acctOrEmpty_key)
open Percolator Percolator.Reward Percolator.Reward.Audit.Collect Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority wClaim)
open Percolator.Core.Audit.PotPayout (exampleDex)

/-! ### The chain -/

/-- A reward of the DEX and market of Core's example, with no epoch running. Its Core is that example's program. -/
def configData : ByteArray :=
  ⟨⟨u32ToLeBytes MAGIC_REWARD ++ [253, 0, 6, 6] ++ pubkeyToBytes abiVaultPid ++ pubkeyToBytes abiDexKey ++
    pubkeyToBytes abiWMktKey ++ pubkeyToBytes abiWMintKey ++ pubkeyToBytes abiWDestKey ++ List.replicate 128 0 ++
    u64ToLeBytes 100 ++ u64ToLeBytes 1 ++ u64ToLeBytes 1000000 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++
    List.replicate 24 0 ++ u64ToLeBytes 1⟩⟩

/-- The market owes 500,000 to the claim address. -/
def market : ChainAcct :=
  ⟨abiWMktKey, abiVaultPid, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50] ++ List.replicate 12 0 ++ pubkeyToBytes abiDexKey ++
    List.replicate 32 0 ++ pubkeyToBytes wClaim ++ List.replicate 288 0 ++ u64ToLeBytes 500000 ++
    List.replicate 16 0⟩⟩, false⟩

def chain : Chain :=
  WitnessAuto.mkChain 60
    [⟨wConfig, wPid, 1000, configData, false⟩, ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 96 0⟩⟩, false⟩, exampleDex,
     market, ⟨wClaim, Pubkey.zero, 0, ByteArray.empty, false⟩, abiMintAcct, openVaultAcct,
     mkTokAcct abiWDestKey wAuthority 0]

def claimAccounts : List (Pubkey × Bool × Bool) :=
  [(abiDexKey, false, false), (abiWMktKey, true, false), (wClaim, false, true), (abiWMintKey, false, false),
    (abiVaultKey, true, false), (abiWDestKey, true, false), (splTokenProgId, false, false)]

def claimData : List UInt8 := IxOp.claimReward :: u64ToLeBytes 500000

/-! ### The claim, run by Core on this chain -/

def coreCall : Percolator.Core.Audit.ClaimReward.Call where
  c := chain
  pid := abiVaultPid
  sg := [wClaim]
  ix := ⟨claimData.toArray⟩
  metas := metasOf claimAccounts
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := (by decide : 7 ≤ 7)
  fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

private theorem coreAllowed : coreCall.Allowed := by
  unfold Percolator.Core.Audit.ClaimReward.Call.Allowed Attempt.Distinct IsRecord
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  all_goals
    first
      | decide +kernel
      | exact List.mem_singleton_self _
      | (change metaIsWritable _ _ = true
         decide +kernel)

private theorem coreReady : coreCall.TokensReady := by
  refine ⟨?_, show ed25519IsOffCurve abiVaultKey = true by decide +kernel, by decide +kernel⟩
  constructor
  all_goals decide +kernel

theorem coreOk : coreCall.ok :=
  Percolator.Core.Audit.ClaimReward.works _ coreAllowed coreReady
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

/-- Every account of a claim on this chain keeps its owner, lamports and size. -/
private theorem keptBy (d : Percolator.Core.Audit.ClaimReward.Call) (ok : d.ok)
    (metas : d.metas = metasOf claimAccounts) (start : d.c = chain) : ∀ a ∈ claimAccounts,
    (d.committed.acctOrEmpty a.1).owner = (chain.acctOrEmpty a.1).owner ∧
    (d.committed.acctOrEmpty a.1).lamports = (chain.acctOrEmpty a.1).lamports ∧
    (d.committed.acctOrEmpty a.1).data.size = (chain.acctOrEmpty a.1).data.size := by
  have others := (Percolator.Core.Audit.ClaimReward.nothingElseChanges d ok).1
  have mkt := Percolator.Core.Audit.ClaimReward.onlyTheRewardPays d ok
  have paid := (Percolator.Core.Audit.ClaimReward.tokensArrive d ok).2.2
  have keyAt : ∀ (i : Nat) (inside : i < d.metas.length) (inner : i < (metasOf claimAccounts).length),
      (d.metas[i]'inside).key = ((metasOf claimAccounts)[i]'inner).key := fun i _ _ => by simp only [metas]
  have seven : 7 ≤ d.metas.length := d.enough
  have mktKey : d.mkt.key = abiWMktKey := keyAt 1 (by omega) (by decide)
  have vaultKey : d.vault.key = abiVaultKey := keyAt 4 (by omega) (by decide)
  have destKey : d.dest.key = abiWDestKey := keyAt 5 (by omega) (by decide)
  have same : ∀ k, k ∉ [abiWMktKey, abiWDestKey, abiVaultKey] →
      (d.committed.acctOrEmpty k).owner = (chain.acctOrEmpty k).owner ∧
      (d.committed.acctOrEmpty k).lamports = (chain.acctOrEmpty k).lamports ∧
      (d.committed.acctOrEmpty k).data.size = (chain.acctOrEmpty k).data.size := fun k out => by
    rw [others k (by rw [mktKey, destKey, vaultKey]; exact out), start]
    exact ⟨rfl, rfl, rfl⟩
  have vaultOld : d.vault.old = chain.acctOrEmpty abiVaultKey := by
    rw [← vaultKey, ← start]
    rfl
  have destOld : d.dest.old = chain.acctOrEmpty abiWDestKey := by
    rw [← destKey, ← start]
    rfl
  intro a member
  simp only [claimAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact same _ (by decide +kernel)
  · have old : d.mkt.old = chain.acctOrEmpty abiWMktKey := by
      rw [← mktKey, ← start]
      rfl
    have new : d.mkt.new = d.after.acctOrEmpty abiWMktKey := by
      rw [← mktKey]
      rfl
    have was : (chain.acctOrEmpty abiWMktKey).lamports ≠ 0 := by decide +kernel
    have data := mkt.2.1.2.1
    have size := mkt.2.1.2.2
    rw [new, old] at data size
    have lives : (d.committed.acctOrEmpty abiWMktKey).lamports ≠ 0 := by
      intro zero
      have removed : (d.after.acctOrEmpty abiWMktKey).lamports = 0 := by
        rw [Attempt.after_eq d ok, start]
        cases get : d.committed.accts abiWMktKey with
        | none => simp [Chain.acctOrEmpty, removeEmptied, get]
        | some b =>
          have here : d.committed.acctOrEmpty abiWMktKey = b := by simp only [Chain.acctOrEmpty, get]
          have gone : b.lamports = 0 ∧
              ¬ SameAcct (d.committed.acctOrEmpty abiWMktKey) (chain.acctOrEmpty abiWMktKey) :=
            ⟨here ▸ zero, fun same => was (same.2.2.1.symm.trans zero)⟩
          have none_ : (removeEmptied chain d.committed).accts abiWMktKey = none := by
            simp only [removeEmptied, get, gone, not_false_eq_true, and_self, ↓reduceIte]
          simp [Chain.acctOrEmpty, none_]
      exact was ((congrArg (·.lamports) data).symm.trans removed)
    rw [Attempt.after_acct ok (.inl lives)] at data size
    exact ⟨congrArg (·.owner) data, congrArg (·.lamports) data, size⟩
  · exact same _ (by decide +kernel)
  · exact same _ (by decide +kernel)
  · have bytes := paid.sourceBytes
    change OnlyBytes 64 129 d.vault.old (d.committed.acctOrEmpty d.vault.key) at bytes
    rw [vaultOld, vaultKey] at bytes
    exact ⟨bytes.1, bytes.2.2.1 (by decide +kernel), bytes.2.1⟩
  · have bytes := paid.destinationBytes
    change OnlyBytes 64 72 d.dest.old (d.committed.acctOrEmpty d.dest.key) at bytes
    rw [destOld, destKey] at bytes
    exact ⟨bytes.1, bytes.2.2.1 (by decide +kernel), bytes.2.1⟩
  · exact same _ (by decide +kernel)

def left : Chain := coreCall.committed

private theorem kept : ∀ a ∈ claimAccounts,
    (left.acctOrEmpty a.1).owner = (chain.acctOrEmpty a.1).owner ∧
    (left.acctOrEmpty a.1).lamports = (chain.acctOrEmpty a.1).lamports ∧
    (left.acctOrEmpty a.1).data.size = (chain.acctOrEmpty a.1).data.size :=
  keptBy coreCall coreOk rfl rfl

/-- A successful claim is one successful instruction of Core. -/
private theorem ranBy (d : Percolator.Core.Audit.ClaimReward.Call) (ok : d.ok) {data : List UInt8}
    {accounts : List (Pubkey × Bool × Bool)} (metas : d.metas = metasOf accounts) (ix : d.ix.data.toList = data)
    (signers : ∀ k, k ∈ d.sg ↔ ∃ w, (k, w, true) ∈ accounts) :
    CalleeRan d.pid Percolator.Core.program data accounts d.c d.committed := by
  obtain ⟨post, ran⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [ran]
  refine ⟨d.cpi, d.linked, d.returns, d.sg, d.ix, post, d.policy, d.unlinked, ix, signers, ?_⟩
  rw [← metas]
  exact ⟨d.fits, ran, committed⟩

private theorem coreRan : CalleeRan abiVaultPid Percolator.Core.program claimData claimAccounts chain left := by
  refine ranBy coreCall coreOk rfl rfl fun k => ?_
  constructor
  · intro member
    rw [List.mem_singleton.mp member]
    exact ⟨false, by simp [claimAccounts]⟩
  · rintro ⟨w, member⟩
    simp only [claimAccounts, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.true_eq_false,
      and_false, false_or, and_true] at member
    exact List.mem_singleton.mpr member.1

attribute [local irreducible] coreCall left

/-! ### The `cpi`: the caller's memory with what Core left in the data of the accounts -/

def writtenFrom (after : Chain) (mem : UInt64 → UInt8) (inv : CpiInvocation) : UInt64 → UInt8 := fun x =>
  match (inv.infos.zip claimAccounts).find? fun p =>
    decide (p.1.dataPtr.toNat ≤ x.toNat ∧ x.toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1 with
  | some p => byteArrayRead (after.acctOrEmpty p.2.1).data (x.toNat - p.1.dataPtr.toNat)
  | none => mem x

def written : (UInt64 → UInt8) → CpiInvocation → UInt64 → UInt8 := writtenFrom left

open Classical in
/-- Answers a call of Core that shows the accounts of this chain; any other call of Core fails. -/
noncomputable def cpi : VerifyCpiHandler := fun mem inv =>
  if memReadPubkey mem inv.progKeyPtr = abiVaultPid then
    if Presents mem inv abiVaultPid claimData claimAccounts chain then (0, written mem inv) else (1, mem)
  else defaultCpiHandler mem inv

section Call
variable {mem : UInt64 → UInt8} {inv : CpiInvocation}
  (shown : Presents mem inv abiVaultPid claimData claimAccounts chain)
include shown

theorem at_ {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : claimAccounts[i]? = some a) (here : inv.infos[i]? = some info) :
    cpiSnapshot mem info = CpiAccountSnapshot.of (chain.acctOrEmpty a.1) := by
  have each := congrArg (fun l => l[i]?) shown.infos
  simp only [List.getElem?_map, here, declared, Option.map_some] at each
  exact Option.some.inj each

private theorem size_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : claimAccounts[i]? = some a) (here : inv.infos[i]? = some info) :
    (chain.acctOrEmpty a.1).data.size = info.dataLen.toNat := by
  have length := congrArg (fun a => a.data.length) (at_ shown declared here)
  have read : ∀ (n : Nat) (p : UInt64), (memReadBytes mem p n).length = n := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
  simp only [cpiSnapshot, CpiAccountSnapshot.of, Array.length_toList] at length
  exact length.symm.trans (read _ _)

private theorem key_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : claimAccounts[i]? = some a) (here : inv.infos[i]? = some info) :
    memReadBytes mem info.keyPtr 32 = pubkeyToBytes a.1 := by
  have key := congrArg (·.key) (at_ shown declared here)
  simpa only [cpiSnapshot, CpiAccountSnapshot.of, acctOrEmpty_key] using key

theorem indexed {info : CpiAccountInfo} (member : info ∈ inv.infos) :
    ∃ (i : Nat) (a : Pubkey × Bool × Bool), claimAccounts[i]? = some a ∧ inv.infos[i]? = some info := by
  obtain ⟨i, here⟩ := List.getElem?_of_mem member
  have lengths := congrArg List.length shown.infos
  simp only [List.length_map] at lengths
  have inside : i < claimAccounts.length := lengths ▸ (List.getElem?_eq_some_iff.mp here).1
  exact ⟨i, _, List.getElem?_eq_getElem inside, here⟩

/-- The bytes around the lamports of an account are not in the data of any account. -/
theorem header {info : CpiAccountInfo} (member : info ∈ inv.infos) {x : UInt64}
    (low : info.lamportsPtr.toNat ≤ x.toNat + 32) (high : x.toNat < info.lamportsPtr.toNat + 16) :
    written mem inv x = mem x := by
  unfold written writtenFrom
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  have other : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within
  have placed := shown.placed other
  have := within.1
  have := within.2
  rw [placed.data] at *
  by_cases same : info.lamportsPtr = p.1.lamportsPtr
  · rw [same] at low high
    omega
  · have := shown.apart info member p.1 other same
    have := (shown.placed member).low
    omega

theorem word {info : CpiAccountInfo} (member : info ∈ inv.infos) {q : UInt64}
    (low : info.lamportsPtr.toNat ≤ q.toNat + 32) (high : q.toNat + 8 ≤ info.lamportsPtr.toNat + 16) :
    memReadU64 (written mem inv) q = memReadU64 mem q := by
  have bound := (shown.placed member).high
  refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
  have := inside.1
  have := inside.2
  have size : (8 : UInt64).toNat = 8 := rfl
  exact header shown member (by omega) (by omega)

/-- Memory below the accounts, the caller's stack, is untouched. -/
private theorem below {x : UInt64} (low : x.toNat < ACC_MEM_LO.toNat) : written mem inv x = mem x := by
  unfold written writtenFrom
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  have other : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within
  have := within.1
  have := (shown.placed other).data
  have := (shown.slots p.1 other).low
  omega

private theorem data_from (after : Chain) (sizes : ∀ a ∈ claimAccounts,
      (after.acctOrEmpty a.1).data.size = (chain.acctOrEmpty a.1).data.size)
    {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : claimAccounts[i]? = some a) (here : inv.infos[i]? = some info) (writable : a.2.1 = true) :
    memReadBytes (writtenFrom after mem inv) info.dataPtr info.dataLen.toNat = (after.acctOrEmpty a.1).data.data.toList := by
  have member : info ∈ inv.infos := List.mem_of_getElem? here
  have placed := shown.placed member
  have size : (after.acctOrEmpty a.1).data.size = info.dataLen.toNat :=
    (sizes a (List.mem_of_getElem? declared)).trans (size_at shown declared here)
  have each : ∀ k : Nat, k < info.dataLen.toNat →
      writtenFrom after mem inv (info.dataPtr + UInt64.ofNat k) = byteArrayRead (after.acctOrEmpty a.1).data k := by
    intro k lt
    have bound := placed.high
    have address : (info.dataPtr + UInt64.ofNat k).toNat = info.dataPtr.toNat + k := by
      have data := placed.data
      have small : k < 2 ^ 64 := by omega
      rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
    unfold writtenFrom
    have found : ((inv.infos.zip claimAccounts).find? fun p =>
        decide (p.1.dataPtr.toNat ≤ (info.dataPtr + UInt64.ofNat k).toNat ∧
          (info.dataPtr + UInt64.ofNat k).toNat < p.1.dataPtr.toNat + p.1.dataLen.toNat) && p.2.2.1).isSome := by
      rw [List.find?_isSome]
      refine ⟨(info, a), List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨here, declared⟩⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, writable⟩
    obtain ⟨p, is⟩ := Option.isSome_iff_exists.mp found
    rw [is]
    have holds := List.find?_some is
    simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
    obtain ⟨j, both⟩ := List.getElem?_of_mem (List.mem_of_find?_eq_some is)
    obtain ⟨hereJ, declaredJ⟩ := List.getElem?_zip_eq_some.mp both
    have other : p.1 ∈ inv.infos := List.mem_of_getElem? hereJ
    have otherPlaced := shown.placed other
    have shared : p.1.lamportsPtr = info.lamportsPtr := by
      refine Classical.byContradiction fun differ => ?_
      have := shown.apart p.1 other info member differ
      have := holds.1.1
      have := holds.1.2
      have := otherPlaced.data
      have := placed.data
      omega
    have keys : p.2.1 = a.1 := by
      refine pubkeyToBytes_injective ?_
      rw [← key_at shown declaredJ hereJ, ← key_at shown declared here, (shown.slots p.1 other).key,
        (shown.slots info member).key, shared]
    have start : p.1.dataPtr = info.dataPtr := by
      rw [(shown.slots p.1 other).data, (shown.slots info member).data, shared]
    simp only [keys, start, address, Nat.add_sub_cancel_left]
  refine List.ext_getElem ?_ fun k first second => ?_
  · have read : ∀ (n : Nat) (p : UInt64), (memReadBytes (writtenFrom after mem inv) p n).length = n := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun p => congrArg Nat.succ (ih (p + 1))
    rw [read, Array.length_toList, ByteArray.size_data]
    exact size.symm
  · have at_k : ∀ (n : Nat) (p : UInt64) (k : Nat), k < n →
        (memReadBytes (writtenFrom after mem inv) p n)[k]? = some (writtenFrom after mem inv (p + UInt64.ofNat k)) := by
      intro n
      induction n with
      | zero => exact fun _ _ no => absurd no (Nat.not_lt_zero _)
      | succ n ih =>
        intro p k lt
        cases k with
        | zero => simp [memReadBytes]
        | succ k =>
          have next : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
            rw [UInt64.add_assoc, show (1 : UInt64) = UInt64.ofNat 1 from rfl, ← UInt64.ofNat_add, Nat.add_comm]
          simp only [memReadBytes, List.getElem?_cons_succ]
          rw [ih (p + 1) k (Nat.lt_of_succ_lt_succ lt), next]
    have inside : k < info.dataLen.toNat := size ▸ (by simpa using second)
    have value := (at_k _ info.dataPtr k inside).symm.trans (List.getElem?_eq_getElem first)
    rw [← Option.some.inj value, each k inside]
    unfold byteArrayRead
    rw [dite_eq_left (show k < (after.acctOrEmpty a.1).data.size by omega), Array.getElem_toList]
    rfl

/-- The data of an account after the call is what Core left. -/
theorem data_at {info : CpiAccountInfo} {a : Pubkey × Bool × Bool} {i : Nat}
    (declared : claimAccounts[i]? = some a) (here : inv.infos[i]? = some info) (writable : a.2.1 = true) :
    memReadBytes (written mem inv) info.dataPtr info.dataLen.toNat = (left.acctOrEmpty a.1).data.data.toList :=
  data_from shown left (fun a listed => (kept a listed).2.2) declared here writable

theorem limits : cpiDataLensValid mem (written mem inv) inv (cpiActiveInfos mem inv) = true ∧
    cpiCommittedWritebackOk mem (written mem inv) inv = true ∧
    (cpiTotalDataIncrease mem (written mem inv) inv (cpiActiveInfos mem inv)).toNat ≤ MAX_TX_DATA_ALLOC.toNat := by
  refine shown.within_limits_moving (fun info member _ => ?_) (fun x clear => ?_)
    (CpiCommitAuto.cpiLamportsSumDedup_eq_of_pointwise _ fun info member _ => ?_).symm
  · obtain ⟨i, a, declared, here⟩ := indexed shown member
    refine UInt64.le_iff_toNat_le.mpr (size_at shown declared here ▸ ?_)
    have small : ∀ a ∈ claimAccounts, (chain.acctOrEmpty a.1).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := by
      decide +kernel
    exact small a (List.mem_of_getElem? declared)
  · unfold written writtenFrom
    rw [List.find?_eq_none.mpr fun p listed => ?_]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact fun within => absurd within (clear p.1 (List.of_mem_zip listed).1).1
  · exact word shown (cpiActiveInfos_mem member) (by omega) (by omega)

end Call

/-! ### What this `cpi` satisfies -/

private theorem ownerless : ∀ a ∈ claimAccounts, (chain.acctOrEmpty a.1).owner ≠ wPid := by decide +kernel

theorem policy : CpiPolicyNested wPid cpi := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other self run => ?_⟩
  · unfold cpi
    by_cases here : memReadPubkey mem inv.progKeyPtr = abiVaultPid
    · have w0 : memReadU64 mem inv.progKeyPtr = abiVaultPid.w0 := congrArg Pubkey.w0 here
      have w1 : memReadU64 mem (inv.progKeyPtr + 8) = abiVaultPid.w1 := congrArg Pubkey.w1 here
      have w2 : memReadU64 mem (inv.progKeyPtr + 16) = abiVaultPid.w2 := congrArg Pubkey.w2 here
      have w3 : memReadU64 mem (inv.progKeyPtr + 24) = abiVaultPid.w3 := congrArg Pubkey.w3 here
      rcases known with ⟨system, -⟩ | ⟨token, -⟩
      · unfold isSystemProgInv memIsZero32 at system
        rw [w0, w1, w2, w3] at system
        exact absurd system (by decide)
      · exact absurd (w0.symm.trans token.1) (by decide)
    · rw [ite_eq_right here]
  unfold cpi at run
  by_cases here : memReadPubkey mem inv.progKeyPtr = abiVaultPid
  rotate_left
  · rw [ite_eq_right here] at run
    exact (defaultCpiHandler_satisfies_cpiPolicyNested wPid).2 mem mem' inv other self run
  rw [ite_eq_left here] at run
  by_cases shown : Presents mem inv abiVaultPid claimData claimAccounts chain
  rotate_left
  · rw [ite_eq_right shown] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left shown] at run
  obtain rfl : written mem inv = mem' := congrArg Prod.snd run
  have foreign : ∀ info ∈ inv.infos, ¬ OwnedByProg wPid mem info := by
    intro info member owned
    obtain ⟨i, a, declared, here⟩ := indexed shown member
    have owner := congrArg (·.owner) (at_ shown declared here)
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at owner
    refine ownerless a (List.mem_of_getElem? declared) (pubkeyToBytes_injective (owner.symm.trans ?_))
    have key : memReadPubkey mem info.ownerPtr = wPid := by
      unfold memReadPubkey
      rw [owned.1, owned.2.1, owned.2.2.1, owned.2.2.2]
    rw [memReadBytes_32_eq_pubkeyToBytes_mem, key]
  have unowned : ∀ info ∈ inv.infos, OwnedByProg wPid (written mem inv) info → OwnedByProg wPid mem info := by
    intro info member owned
    have slot := shown.slots info member
    have under : ACC_MEM_LO.toNat = 17179869184 := by decide
    have low := slot.low
    have bound := slot.high
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have at32 : info.ownerPtr.toNat = info.lamportsPtr.toNat - 32 := by
      rw [slot.owner, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h32]
    have each (o : UInt64) (inside : o.toNat ≤ 24) :
        memReadU64 (written mem inv) (info.ownerPtr + o) = memReadU64 mem (info.ownerPtr + o) := by
      have sum : (info.ownerPtr + o).toNat = info.lamportsPtr.toNat - 32 + o.toNat := by
        rw [u64_add_toNat_noWrap (by omega), at32]
      exact word shown member (by omega) (by omega)
    have first := each 0 (by decide)
    rw [UInt64.add_zero] at first
    unfold OwnedByProg at owned ⊢
    rwa [first, each 8 (by decide), each 16 (by decide), each 24 (by decide)] at owned
  refine ⟨fun x keep => ?_, fun info member _ owned => absurd owned (foreign info member),
    fun _ x low _ => below shown low,
    fun info member _ _ owned => absurd (unowned info member owned) (foreign info member)⟩
  unfold written writtenFrom
  rw [List.find?_eq_none.mpr fun p listed => ?_]
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro within writable
  have member : p.1 ∈ inv.infos := (List.of_mem_zip listed).1
  obtain ⟨i, both⟩ := List.getElem?_of_mem listed
  obtain ⟨here, declared⟩ := List.getElem?_zip_eq_some.mp both
  have allowed := cpiMetaAllowsWrite_of_calleeWritable mem inv i p.1
    ((shown.privileges i p.2 p.1 declared here).1 writable)
  refine (keep p.1 member allowed).2 (foreign p.1 member) (.inl ⟨within.1, ?_⟩)
  have := within.2
  omega

theorem deployed : Deployed abiVaultPid Percolator.Core.program cpi [pubkeyToBytes abiVaultPid] := by
  refine ⟨List.mem_singleton.mpr rfl, fun mem inv mem' data accounts c₁ shown run => ?_⟩
  have here : memReadPubkey mem inv.progKeyPtr = abiVaultPid :=
    pubkeyToBytes_injective ((memReadBytes_32_eq_pubkeyToBytes_mem _ _).symm.trans shown.program)
  unfold cpi at run
  rw [ite_eq_left here] at run
  by_cases ours : Presents mem inv abiVaultPid claimData claimAccounts chain
  rotate_left
  · rw [ite_eq_right ours] at run
    exact absurd (congrArg Prod.fst run) (show (1 : UInt64) ≠ 0 by decide)
  rw [ite_eq_left ours] at run
  obtain rfl : written mem inv = mem' := congrArg Prod.snd run
  obtain rfl : claimData = data := ours.data.symm.trans shown.data
  obtain rfl : claimAccounts = accounts := by
    refine (List.map_inj_right fun x y same => ?_).mp (ours.metas.symm.trans shown.metas)
    obtain ⟨key, flags⟩ := Prod.mk.inj same
    exact Prod.ext (pubkeyToBytes_injective key) flags
  have same : SameContents claimAccounts chain c₁ := by
    intro a member
    have both := ours.infos.symm.trans shown.infos
    obtain ⟨j, at_⟩ := List.getElem?_of_mem member
    have each := congrArg (fun l => l[j]?) both
    simp only [List.getElem?_map, at_, Option.map_some] at each
    exact Option.some.inj each
  refine ⟨chain, left, same, coreRan, fun i a info declared found writable _ => ?_,
    fun i a info declared found writable => ?_⟩
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := ours.placed member
    have low := placed.low
    have high := placed.high
    have shape := at_ ours declared found
    have keeps := kept a (List.mem_of_getElem? declared)
    have lamports : memReadU64 (written mem inv) info.lamportsPtr = memReadU64 mem info.lamportsPtr :=
      word ours member (by omega) (by omega)
    have owner : memReadBytes (written mem inv) info.ownerPtr 32 = memReadBytes mem info.ownerPtr 32 := by
      refine DslPdaExt.memReadBytes_congr 32 fun k lt => ?_
      have address : (info.ownerPtr + UInt64.ofNat k).toNat = info.ownerPtr.toNat + k := by
        have := placed.owner
        have small : k < 2 ^ 64 := by omega
        rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]; omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      have := placed.owner
      exact header ours member (by omega) (by omega)
    show CpiAccountSnapshot.of (left.acctOrEmpty a.1) = _
    have lamportsIs := congrArg (·.lamports) shape
    have ownerIs := congrArg (·.owner) shape
    simp only [cpiSnapshot, CpiAccountSnapshot.of] at lamportsIs ownerIs
    simp only [CpiAccountSnapshot.of, cpiSnapshot, CpiAccountSnapshot.mk.injEq, acctOrEmpty_key, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rw [keeps.2.1, ← lamportsIs, lamports]
    · rw [keeps.1, ← ownerIs, owner]
    · exact (data_at ours declared found writable).symm
  · have member : info ∈ inv.infos := List.mem_of_getElem? found
    have placed := ours.placed member
    have low := placed.low
    have high := placed.high
    have eight : (8 : UInt64).toNat = 8 := rfl
    have address : (info.lamportsPtr + 8).toNat = info.lamportsPtr.toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), eight]
    have length : memReadU64 (written mem inv) (info.lamportsPtr + 8) = info.dataLen :=
      (word ours member (by omega) (by omega)).trans (ours.lengths info member).symm
    refine ⟨?_, fun other also shared => ?_⟩
    · rw [length, (kept a (List.mem_of_getElem? declared)).2.2]
      exact (size_at ours declared found).symm
    · have slot := ours.slots other also
      have entry := slot.entry
      have top : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have sixteen : (16 : UInt64).toNat = 16 := rfl
      have stacked : memReadU64 (written mem inv) (other.infoPtr + 16) = memReadU64 mem (other.infoPtr + 16) := by
        have at16 : (other.infoPtr + 16).toNat = other.infoPtr.toNat + 16 := by
          have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
          rw [u64_add_toNat_noWrap (by omega), sixteen]
        have : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
        refine SplTokenSpecs.memReadU64_eq_of_span (by omega) fun x inside => ?_
        have := inside.2
        exact below ours (by omega)
      rw [stacked, ours.stored other also, length, ours.lengths other also, shared, ← ours.lengths info member]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.ClaimArrivesWitness."

end Percolator.Reward.Proofs.ClaimArrivesWitness
