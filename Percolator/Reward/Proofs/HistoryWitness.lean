import LeanSVM.Verify.CallLamports
import Percolator.HistoryEffect
import Percolator.Reward.Proofs.HistoryVault
import Percolator.Reward.Proofs.ClaimArrivesRule
import Percolator.Reward.Proofs.ClaimArrivesStart
import Percolator.Reward.Proofs.InitRewardWitness

/-!
# Percolator.Reward.Proofs.HistoryWitness

The start of one history on which the premises of the money sentences hold, so they are not empty: from a chain on which
the program owns nothing, the accounts of a reward are made, `InitReward` sets it up, `Collect` claims 500,000 from
Percolator Core and `StartEpoch` opens an epoch of them. `HistoryWitnessClaim` ends it with two bids, the settlement
and two paid claims.

One thing is assumed: the program's addresses do not include Core's vault. It is true unless SHA-256 has a collision,
and no computation can show it.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Core.Audit.PotPayout (exampleDex)
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority wClaim)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow vaultData)
open Percolator.Reward.Proofs.ClaimArrivesWitness (market cpi claimAccounts)

def wReceipt : Pubkey := ⟨31, 31, 32, 33⟩
def wReceipt2 : Pubkey := ⟨35, 31, 32, 33⟩
def wBidder : Pubkey := ⟨40, 41, 42, 43⟩
def wSource : Pubkey := ⟨150, 151, 152, 153⟩
def wBidderQuote : Pubkey := ⟨160, 161, 162, 163⟩

/-- The target mint, with a supply of 1,000,000. -/
def targetData : ByteArray :=
  ⟨⟨List.replicate 36 0 ++ u64ToLeBytes 1000000 ++ [6, 1] ++ List.replicate 36 0⟩⟩

/-- A token account of `mint` that holds `amount` of `owner`. -/
def tokenData (mint owner : Pubkey) (amount : UInt64) : ByteArray :=
  ⟨⟨pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ List.replicate 36 0 ++ [1] ++
    List.replicate 56 0⟩⟩

/-- The accounts that others own: Core, its DEX, market and vault, the quote mint, the reward's two empty token
    accounts, and a bidder with 1,000,000 target tokens and an empty quote account. -/
def others : List ChainAcct :=
  [⟨abiVaultPid, Pubkey.zero, 1, ByteArray.empty, true⟩, exampleDex, market,
    ⟨wAuthority, Pubkey.zero, 0, ByteArray.empty, false⟩, abiMintAcct, openVaultAcct,
    mkTokAcct abiWDestKey wAuthority 0, ⟨wTargetMint, splTokenProgId, 1000, targetData, false⟩,
    ⟨wTargetEscrow, splTokenProgId, 1000, vaultData wTargetMint, false⟩,
    ⟨wBidder, Pubkey.zero, 1000, ByteArray.empty, false⟩,
    ⟨wSource, splTokenProgId, 1000, tokenData wTargetMint wBidder 1000000, false⟩,
    ⟨wBidderQuote, splTokenProgId, 1000, tokenData abiWMintKey wBidder 0, false⟩]

def blankEpoch : ChainAcct := ⟨wEpoch, wPid, 1000, ⟨⟨List.replicate 96 0⟩⟩, false⟩

/-- A blank account of the program that a receipt will use. -/
def blankReceipt (k : Pubkey) : ChainAcct := ⟨k, wPid, 1000, ⟨⟨List.replicate 120 0⟩⟩, false⟩

def withConfig (data : List UInt8) : Chain :=
  WitnessAuto.mkChain 60 (⟨wConfig, wPid, 1000, ⟨⟨data⟩⟩, false⟩ :: blankEpoch :: blankReceipt wReceipt ::
    blankReceipt wReceipt2 :: others)

def c₀ : Chain := WitnessAuto.mkChain 60 others
def c₁ : Chain := withConfig (List.replicate 368 0)
def c₂ : Chain := withConfig (Audit.InitReward.record 253 6 6 abiVaultPid abiDexKey abiWMktKey abiWMintKey abiWDestKey
  wTargetMint wTargetEscrow splTokenProgId 100 1000 1000000 0 1)

def dep : Deployment :=
  { progId := wPid, entrypoint := dispatch,
    isOffCurve := fun k => Ed25519.isOffCurveBytes (pubkeyToBytes k) = true,
    isProgPda := fun k => ∃ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid k = true,
    userSigns := fun _ => True, pdaSigns := fun _ => False }

theorem addresses : ProgramAddresses dep := fun seeds _ matched =>
  ⟨⟨seeds, matched⟩, ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp matched).2, fun h => h⟩

/-! ### The accounts are made -/

theorem made : AgaveExternalIxStep systemProgId dep.isOffCurve dep.isProgPda dep.userSigns c₀ c₁ := by
  have apart : ∀ a ∈ others, a.key ≠ wConfig ∧ a.key ≠ wEpoch ∧ a.key ≠ wReceipt ∧ a.key ≠ wReceipt2 := by
    decide +kernel
  have kept : ∀ k a, c₀.accts k = some a → c₁.accts k = some a := fun k a was => by
    have found : others.find? (fun a => a.key == k) = some a := was
    have key : a.key = k := c₀.keysConsistent k a was
    have out := apart a (List.mem_of_find?_eq_some found)
    rw [c₁, withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key] using Ne.symm out.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankEpoch] using Ne.symm out.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankReceipt] using Ne.symm out.2.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, ← key, blankReceipt] using Ne.symm out.2.2.2)]
    exact found
  refine
    { slotMono := Nat.le_refl _
      ownerRule := fun k a was _ => ⟨a.lamports, Nat.le_refl _, kept k a was⟩
      assignZeroInit := fun target k a' _ before now owned i inside => ?_
      splTokenRule := fun is => absurd is (by decide) }
  rw [c₁, withConfig, WitnessAuto.mkChain_accts] at now
  have listed := List.mem_of_find?_eq_some now
  have zeros (n i : Nat) : byteArrayRead ⟨⟨List.replicate n 0⟩⟩ i = 0 := by
    unfold byteArrayRead
    split
    · exact List.getElem_replicate ..
    · rfl
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 368 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 96 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 120 i
  rcases List.mem_cons.mp listed with rfl | listed
  · exact zeros 120 i
  have was : c₀.accts k = some a' := by
    have key : a'.key = k := by
      have at_ : (withConfig (List.replicate 368 0)).accts k = some a' := by
        rw [withConfig, WitnessAuto.mkChain_accts]
        exact now
      exact (withConfig (List.replicate 368 0)).keysConsistent k a' at_
    subst key
    simp only [others, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rcases before with none_ | ⟨a, is, other⟩
  · exact absurd (none_.symm.trans was) (by simp)
  obtain rfl : a = a' := Option.some.inj (is.symm.trans was)
  exact absurd owned other

theorem madeStep : EntryStep dep c₀ (.other systemProgId) c₁ :=
  .other (by change systemProgId ≠ wPid; decide) made rfl

/-! ### `InitReward` -/

def initMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨abiVaultPid, false⟩, ⟨abiDexKey, false⟩, ⟨abiWMktKey, false⟩, ⟨wAuthority, false⟩,
    ⟨abiWMintKey, false⟩, ⟨abiWDestKey, false⟩, ⟨wTargetMint, false⟩, ⟨wTargetEscrow, false⟩,
    ⟨splTokenProgId, false⟩]

noncomputable def init : Audit.InitReward.Call :=
  { c := c₁, pid := wPid, sg := [wConfig], ix := Percolator.Reward.Proofs.InitReward.initIx, metas := initMetas,
    cpi := cpi, linked := [], returns := fun _ _ => none, enough := by decide,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy, unlinked := unlinked_nil }

theorem initReady : Percolator.Reward.Audit.InitReward.Ready init := by
  refine
    { usual := ⟨rfl, by unfold Attempt.Distinct; decide +kernel, by decide +kernel⟩
      funded := fun a listed => ?_
      config := ⟨List.mem_singleton.mpr rfl, by change metaIsWritable initMetas wConfig = true; decide +kernel,
        by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      dex := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      market := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      authority := ⟨253, by unfold CanonicalBump; decide +kernel⟩
      vaults := ⟨by decide +kernel, ?_, ?_⟩
      mints := ?_
      numbers := by unfold Audit.InitReward.LimitsOk; decide +kernel }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold Audit.InitReward.EmptyVault
    decide +kernel
  · unfold Audit.InitReward.EmptyVault
    decide +kernel
  · unfold Audit.InitReward.IsMint Audit.InitReward.NoFreeze Audit.InitReward.TargetAllowed
    decide +kernel

theorem initOk : init.ok := Percolator.Reward.Proofs.InitReward.setUpWorks _ initReady

/-- Said of any such call, because the kernel would run the program to compare the one above. -/
theorem leavesConfig (d : Audit.InitReward.Call) (ok : d.ok) (on : d.c = c₁) (metas : d.metas = initMetas)
    (configKey : d.config.key = wConfig) (known : CanonicalBump d.seeds d.pid d.authority.key 253)
    (bytes : Audit.InitReward.record 253 (Audit.InitReward.decimals d.quoteMint.old)
      (Audit.InitReward.decimals d.targetMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key
      d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots d.minBatch d.rate
        d.market.before.marketId d.minRate =
      (c₂.acctOrEmpty wConfig).data.data.toList) : d.committed = c₂ := by
  obtain ⟨bump, canonical, data⟩ := Percolator.Reward.Proofs.InitReward.configRecords _ ok
  obtain ⟨shape, _, _⟩ := Percolator.Reward.Proofs.InitReward.nothingElseChanges _ ok
  obtain rfl : bump = 253 := (Prod.mk.inj (Option.some.inj (canonical.symm.trans known))).2
  change d.committed.acctOrEmpty d.config.key =
    { d.c.acctOrEmpty d.config.key with data := (d.committed.acctOrEmpty d.config.key).data } at shape
  have lives : (d.committed.acctOrEmpty d.config.key).lamports ≠ 0 := by
    rw [shape, on, configKey]
    change (c₁.acctOrEmpty wConfig).lamports ≠ 0
    decide +kernel
  have after : d.config.after = (d.committed.acctOrEmpty d.config.key).data :=
    congrArg (·.data) (Attempt.after_acct ok (.inl lives))
  rw [after, bytes] at data
  rw [ByteArray.ext (Array.toList_inj.mp data), on, configKey] at shape
  rw [configKey] at lives
  refine HistoryKit.committed_accts ok (by rw [on]; rfl) (funext fun k => ?_)
  by_cases is : k = wConfig
  · subst is
    rw [HistoryKit.accts_of lives, shape]
    rfl
  have readonly : metaIsWritable d.metas k = false := by
    simp [metas, metaIsWritable, initMetas, Ne.symm is]
  have same : d.committed.accts k = c₁.accts k := by
    obtain ⟨post, left⟩ := HistoryKit.committed_eq ok
    rw [left, Handler.commitIx_untouched post k readonly, on]
  have skip (data : List UInt8) : (withConfig data).accts k =
      (blankEpoch :: blankReceipt wReceipt :: blankReceipt wReceipt2 :: others).find? (fun a => a.key == k) := by
    rw [withConfig, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm is)]
  rw [same, c₁, c₂, skip, skip]

/-- What `InitReward` leaves is the chain with the record in the config. -/
theorem initLeaves : init.committed = c₂ :=
  leavesConfig init initOk rfl rfl rfl (by unfold CanonicalBump; decide +kernel) (by decide +kernel)

/-! ### `Collect` -/

noncomputable def collect : Audit.Collect.Call :=
  { c := c₂, pid := wPid, sg := [], ix := ⟨⟨[5]⟩⟩, metas := Percolator.Reward.Proofs.ClaimArrivesWitness.metas,
    cpi := cpi, linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
    unlinked := by unfold PinnedUnlinked; decide +kernel }

theorem claims : collect.claim = 500000 := by decide +kernel

theorem collectOk : collect.ok := by
  refine Percolator.Reward.Proofs.Collect.works collect ?_ (fun _ => ?_) ?_
  · refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals
      first
        | decide +kernel
        | (unfold Attempt.Distinct
           decide +kernel)
        | (unfold IsRecord
           decide +kernel)
        | exact ⟨252, by unfold CanonicalBump; decide +kernel⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | decide +kernel
        | (change metaIsWritable _ _ = true
           decide +kernel)
  · exact Percolator.Reward.Proofs.ClaimArrivesWitness.accepts_of collect rfl (by decide +kernel) claims
      (by decide +kernel) (fun a member => by
        simp only [claimAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals rfl)

/-! ### The history -/

/-- A successful call of the program is a step, if what the sentences assume about other programs holds for it. -/
theorem stepOf {op : UInt8} {n : Nat} (d : Attempt dispatch op n) (ok : d.ok) (ours : d.pid = wPid)
    (good : CalleeKeepsTokenRule dep d.cpi)
    (signers : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg) :
    MoneyStep dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.committed ∧ d.committed.slot = d.c.slot := by
  obtain ⟨post, ran⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [ran]
  have calls : post.cpiCalls = d.calls := by
    unfold Attempt.calls
    rw [ran]
  have policy := d.policy
  have start : d.start = { serializeTxWithCpi d.c d.metas d.sg d.ix d.pid d.cpi with
      linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } := rfl
  rw [start] at ran
  rw [ours] at ran policy
  exact ⟨⟨d.cpi, d.linked, d.returns, post, good, policy, signers, d.fits, d.unlinked, ran, calls, committed⟩,
    by rw [committed]; rfl⟩

theorem nobody : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId := fun k => by
  have each : ∀ a ∈ others, a.owner ≠ wPid := by decide +kernel
  unfold Chain.acctOrEmpty
  cases found : c₀.accts k with
  | none => exact (by decide : (Pubkey.zero : Pubkey) ≠ wPid)
  | some a =>
    rw [c₀, WitnessAuto.mkChain_accts] at found
    exact each a (List.mem_of_find?_eq_some found)

end Percolator.Reward.Proofs.HistoryWitness
