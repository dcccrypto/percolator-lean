import Percolator.Reward.Proofs.HistoryWitness

/-!
# Percolator.Reward.Proofs.HistoryWitnessState

What the witness history carries from instruction to instruction. Everything here is about a chain that is a variable,
so the kernel never runs the program to see what a chain holds.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority wClaim)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

/-- The accounts that the calls after `StartEpoch` name, but for the receipts. -/
def fixedKeys : List Pubkey :=
  [wConfig, wEpoch, wBidder, wSource, wTargetEscrow, wTargetMint, splTokenProgId, wAuthority, abiWDestKey,
    wBidderQuote, abiWMintKey]

def ourKeys : List Pubkey := [wConfig, wEpoch, wReceipt, wReceipt2]

/-- A token account in order, with this much in it. -/
structure Tok (a : ChainAcct) (mint owner : Pubkey) (amount : Nat) : Prop where
  program : a.owner = splTokenProgId
  size : a.data.size = 165
  lives : a.lamports ≠ 0
  plain : a.executable = false
  mint_ : a.splMint = mint
  holder : a.splOwner = owner
  init : byteArrayRead a.data 108 = 1
  native : a.splIsNative = 0
  delegate : a.splDelegateOpt = 0
  amount_ : a.splAmount.toNat = amount

/-- A record of this kind that holds `value`. -/
structure Holds {R : Type} (c : Chain) (k : Pubkey) (size : UInt64) (tag : UInt32) (read : ByteArray → R)
    (value : R) : Prop where
  is : IsRecord (c.acctOrEmpty k) wPid size tag
  now : read (c.acctOrEmpty k).data = value

structure State (c : Chain) (slot : Nat) (cfg : Rec.Reward) (ep : Rec.Epoch) (vault escrow source quote : Nat) :
    Prop where
  path : ∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es c
  time : c.slot.toNat = slot
  bump : cfg.pdaBump = 253
  sized : ∀ k ∈ fixedKeys, (c.acctOrEmpty k).data.size = (c₂.acctOrEmpty k).data.size
  owns : ∀ g, (c.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c.acctOrEmpty g).data 0 = 0
  notReward : ¬ IsReward c wPid wReceipt ∧ ¬ IsReward c wPid wReceipt2
  config : Holds c wConfig Rec.Reward.size Rec.Reward.marker Rec.Reward.readBytes cfg
  epoch : Holds c wEpoch Rec.Epoch.size Rec.Epoch.marker Rec.Epoch.readBytes ep
  vault_ : Tok (c.acctOrEmpty abiWDestKey) abiWMintKey wAuthority vault
  escrow_ : Tok (c.acctOrEmpty wTargetEscrow) wTargetMint wAuthority escrow
  source_ : Tok (c.acctOrEmpty wSource) wTargetMint wBidder source
  quote_ : Tok (c.acctOrEmpty wBidderQuote) abiWMintKey wBidder quote
  kept : ∀ k ∈ [wAuthority, abiWMintKey], c.acctOrEmpty k = c₂.acctOrEmpty k

/-! ### What a call leaves -/

/-- A call does not make an account executable, or stop it from being one. -/
theorem commit_executable (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (post : SvmState) (k : Pubkey) :
    ((commitIx c ms sg post).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  rcases commitIx_accts_cases c ms sg post k with same | ⟨j, inside, key, _, single, now⟩
  · unfold Chain.acctOrEmpty
    rw [same]
  have fields := (txAccSpecs_nonDup_fields c ms sg inside single).2.2.2.2.2.1
  unfold Chain.acctOrEmpty at fields ⊢
  dsimp only at now
  rw [now]
  change (((txAccSpecs c ms sg)[j]'_).isExecutable != 0) = _
  rw [fields, key]
  cases (match c.accts k with | some a => a | none => _ : ChainAcct).executable <;> rfl

variable {op : UInt8} {n : Nat}

theorem keeps_executable (d : Attempt Handlers.dispatch op n) (ok : d.ok) (k : Pubkey) :
    (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable := by
  obtain ⟨post, is⟩ := HistoryKit.committed_eq ok
  rw [is]
  exact commit_executable ..

theorem keeps_slot (d : Attempt Handlers.dispatch op n) (ok : d.ok) : d.committed.slot = d.c.slot := by
  obtain ⟨post, is⟩ := HistoryKit.committed_eq ok
  rw [is]
  rfl

/-- A token account of which a call changed the balance alone. -/
theorem Tok.move (d : Attempt Handlers.dispatch op n) (ok : d.ok) {k mint owner : Pubkey} {before after : Nat}
    (was : Tok (d.c.acctOrEmpty k) mint owner before)
    (only : OnlyBalance (d.c.acctOrEmpty k) (d.committed.acctOrEmpty k))
    (now : (d.committed.acctOrEmpty k).splAmount.toNat = after) :
    Tok (d.committed.acctOrEmpty k) mint owner after := by
  obtain ⟨sameOwner, sameSize, lamports, bytes⟩ := only
  have byte (i : Nat) (out : i < 64 ∨ 72 ≤ i) :
      byteArrayRead (d.committed.acctOrEmpty k).data i = byteArrayRead (d.c.acctOrEmpty k).data i := bytes i out
  have word (o : Nat) (out : o + 4 ≤ 64 ∨ 72 ≤ o) :
      byteArrayReadU32 (d.committed.acctOrEmpty k).data o = byteArrayReadU32 (d.c.acctOrEmpty k).data o := by
    unfold byteArrayReadU32
    rw [byte o (by omega), byte (o + 1) (by omega), byte (o + 2) (by omega), byte (o + 3) (by omega)]
  have key (o : Nat) (out : o + 32 ≤ 64 ∨ 72 ≤ o) :
      byteArrayReadPubkey (d.committed.acctOrEmpty k).data o = byteArrayReadPubkey (d.c.acctOrEmpty k).data o := by
    have long (q : Nat) (inside : o ≤ q ∧ q + 8 ≤ o + 32) :
        byteArrayReadU64 (d.committed.acctOrEmpty k).data q = byteArrayReadU64 (d.c.acctOrEmpty k).data q := by
      unfold byteArrayReadU64
      rw [word q (by omega), word (q + 4) (by omega)]
    unfold byteArrayReadPubkey
    rw [long o (by omega), long (o + 8) (by omega), long (o + 16) (by omega), long (o + 24) (by omega)]
  refine
    { program := sameOwner.trans was.program, size := sameSize.trans was.size,
      lives := lamports was.native ▸ was.lives, plain := (keeps_executable d ok k).trans was.plain,
      mint_ := (key 0 (by omega)).trans was.mint_, holder := (key 32 (by omega)).trans was.holder,
      init := (byte 108 (by omega)).trans was.init, native := (word 109 (by omega)).trans was.native,
      delegate := (word 72 (by omega)).trans was.delegate, amount_ := now }

/-- A token account that a call did not name. -/
theorem Tok.same {a b : ChainAcct} {mint owner : Pubkey} {amount : Nat} (was : Tok a mint owner amount)
    (is : b = a) : Tok b mint owner amount := is ▸ was

/-- A record that a call rewrote: its account stays, with lamports. -/
theorem survives (d : Attempt Handlers.dispatch op n) (ok : d.ok) {k : Pubkey}
    (lives : (d.c.acctOrEmpty k).lamports ≠ 0)
    (data : d.after.acctOrEmpty k = { d.c.acctOrEmpty k with data := (d.after.acctOrEmpty k).data }) :
    d.committed.acctOrEmpty k = d.after.acctOrEmpty k :=
  (d.after_survivor ok (by rw [data]; exact lives)).symm

/-! ### A step of the history -/

theorem signs (k : Pubkey) (listed : k ∈ [wConfig, wEpoch, wBidder, wReceipt, wReceipt2]) :
    dep.userSigns k ∧ ¬ dep.isOffCurve k := by
  have each : ∀ k ∈ [wConfig, wEpoch, wBidder, wReceipt, wReceipt2],
      ¬ Ed25519.isOffCurveBytes (pubkeyToBytes k) = true := by decide +kernel
  exact ⟨trivial, each k listed⟩

/-- A call of this history that succeeds is a step of it: the calls it makes keep the token program's rule. -/
theorem step_of (d : Attempt Handlers.dispatch op n) (ok : d.ok)
    (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) (ours : d.pid = wPid)
    (handler : d.cpi = cpi)
    (signed : ∀ k ∈ d.sg, k ∈ [wConfig, wEpoch, wBidder, wReceipt, wReceipt2]) :
    MoneyStep dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  have rule : CalleeKeepsTokenRule dep d.cpi := by
    rw [handler]
    refine Percolator.Reward.Proofs.ClaimArrivesWitness.keeps_token_rule dep fun cannot => ?_
    rcases cannot with ⟨-, seeds, matched⟩ | ⟨_, no⟩
    · exact vault seeds matched
    · exact no trivial
  exact (stepOf d ok ours rule fun k listed => .inl (signs k (signed k listed))).1

theorem longer {c c' : Chain} {e : TxEntry} (path : ∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es c)
    (step : MoneyStep dep wConfig c e c') : ∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es c' := by
  obtain ⟨es, path⟩ := path
  exact ⟨_, HistoryKit.append path (.entry step (.nil _))⟩

theorem notSystem : dep.progId ≠ systemProgId := by
  change wPid ≠ systemProgId
  decide

theorem notToken : dep.progId ≠ splTokenProgId := by
  change wPid ≠ splTokenProgId
  decide

/-- An instruction leaves the program no record but its own: what it changed was its own or somebody else's. -/
theorem owns_after {c c' : Chain} {keys : List Pubkey} (blank : Percolator.Reward.Proofs.History.Blank wPid c c')
    (rest : ∀ g ∉ keys, c'.acctOrEmpty g = c.acctOrEmpty g)
    (mine : ∀ k ∈ keys, k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid)
    (was : ∀ g, (c.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c.acctOrEmpty g).data 0 = 0) :
    ∀ g, (c'.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c'.acctOrEmpty g).data 0 = 0 := by
  intro g owned
  by_cases named : g ∈ keys
  · exact (mine g named).elim .inl fun other => .inr (blank g other owned)
  rw [rest g named] at owned ⊢
  exact was g owned

theorem State.backed {c : Chain} {t : Nat} {cfg : Rec.Reward} {ep : Rec.Epoch} {v e s q : Nat}
    (state : State c t cfg ep v e s q) : Backed dep wConfig c := by
  obtain ⟨es, path⟩ := state.path
  exact ⟨rfl, notSystem, notToken, c₀, es, nobody, path⟩

theorem State.alone {c : Chain} {t : Nat} {cfg : Rec.Reward} {ep : Rec.Epoch} {v e s q : Nat}
    (state : State c t cfg ep v e s q) : OwnAuthority c wPid wConfig := by
  have only : ∀ g, IsReward c wPid g → g = wConfig := fun g isReward => by
    have mine : g ∈ ourKeys := (state.owns g isReward.2.1).resolve_right fun zero =>
      absurd (isReward.2.2.2.symm.trans zero) (by decide)
    simp only [ourKeys, List.mem_cons, List.not_mem_nil, or_false] at mine
    rcases mine with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (isReward.2.2.2.symm.trans state.epoch.is.2.2.2) (by decide)
    · exact absurd isReward state.notReward.1
    · exact absurd isReward state.notReward.2
  refine ⟨fun g _ isReward _ _ => only g isReward, fun g k isReward is claim => ?_⟩
  have bump : (rewardAt c wConfig).pdaBump = 253 := by
    change (Rec.Reward.readBytes (c.acctOrEmpty wConfig).data).pdaBump = 253
    rw [state.config.now]
    exact state.bump
  have mine : IsAuthority c wPid wConfig wAuthority := by
    unfold IsAuthority
    rw [bump]
    decide +kernel
  have key : k = wAuthority := by
    unfold IsAuthority at is mine
    exact pubkeyToBytes_injective (((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp is).1.symm.trans
      ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp mine).1)
  subst key
  rw [only g isReward] at claim
  obtain ⟨b, found⟩ := claim
  have known : tryFindPda (u32ToLeBytes TAG_REW_CLAIM ++ pubkeyToBytes wConfig) (pubkeyToBytes wPid) =
      some (pubkeyToBytes wClaim, 252) := by decide +kernel
  exact absurd (pubkeyToBytes_injective (Prod.mk.inj (Option.some.inj (found.symm.trans known))).1)
    (by decide : (wAuthority : Pubkey) ≠ wClaim)

/-! ### From one state to the next -/

/-- A history of money steps is a history. -/
theorem forget {a b : Chain} {es : List TxEntry} (path : HistoryPath (MoneyStep dep wConfig) a es b) :
    HistoryPath (EntryStep dep) a es b := by
  induction path with
  | nil => exact .nil _
  | entry step _ ih => exact .entry (EntryStepWhere.step step) ih
  | reap _ ih => exact .reap ih
  | time slot accts _ ih => exact .time slot accts ih

/-- A successful call on a state: a step of the history, at the same slot, that leaves the program no record but its
    own. -/
theorem advance {t v e s q : Nat} {cfg : Rec.Reward} {ep : Rec.Epoch} (d : Attempt Handlers.dispatch op n)
    (state : State d.c t cfg ep v e s q) (ok : d.ok)
    (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) (ours : d.pid = wPid)
    (handler : d.cpi = cpi)
    (signed : ∀ k ∈ d.sg, k ∈ [wConfig, wEpoch, wBidder, wReceipt, wReceipt2])
    (keys : List Pubkey) (rest : ∀ g ∉ keys, d.committed.acctOrEmpty g = d.c.acctOrEmpty g)
    (mine : ∀ k ∈ keys, k ∈ ourKeys ∨ (d.c.acctOrEmpty k).owner ≠ wPid) :
    MoneyStep dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.committed ∧
    (∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es d.committed) ∧ d.committed.slot.toNat = t ∧
    ∀ g, (d.committed.acctOrEmpty g).owner = wPid →
      g ∈ ourKeys ∨ byteArrayReadU32 (d.committed.acctOrEmpty g).data 0 = 0 := by
  have step := step_of d ok vault ours handler signed
  obtain ⟨es, path⟩ := state.path
  have began : Began dep d.c := ⟨rfl, notSystem, notToken, c₀, es, nobody, forget path⟩
  have blank := Percolator.Reward.Proofs.History.step_blank rfl notSystem (EntryStepWhere.step step)
    (Percolator.Reward.Proofs.History.inv_of_began began)
  refine ⟨step, longer state.path step, ?_, owns_after blank rest mine state.owns⟩
  rw [keeps_slot d ok]
  exact state.time

/-- Time passes. -/
theorem State.wait {c : Chain} {t : Nat} {cfg : Rec.Reward} {ep : Rec.Epoch} {v e s q : Nat}
    (state : State c t cfg ep v e s q) (later : UInt64) (after : t ≤ later.toNat) :
    State { c with slot := later } later.toNat cfg ep v e s q := by
  obtain ⟨es, path⟩ := state.path
  have waited : HistoryPath (MoneyStep dep wConfig) c [] { c with slot := later } :=
    HistoryKit.waited c (by
      rw [state.time]
      exact after) (.nil _)
  exact
    { path := ⟨_, HistoryKit.append path waited⟩, time := rfl, bump := state.bump, sized := state.sized, owns := state.owns,
      notReward := state.notReward, config := ⟨state.config.is, state.config.now⟩,
      epoch := ⟨state.epoch.is, state.epoch.now⟩, vault_ := state.vault_, escrow_ := state.escrow_,
      source_ := state.source_, quote_ := state.quote_, kept := state.kept }

/-- The accounts of fixed length keep theirs. -/
theorem sized_of {c : Chain} {v e s q : Nat}
    (config : IsRecord (c.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker)
    (epoch : IsRecord (c.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker)
    (vault : Tok (c.acctOrEmpty abiWDestKey) abiWMintKey wAuthority v)
    (escrow : Tok (c.acctOrEmpty wTargetEscrow) wTargetMint wAuthority e)
    (source : Tok (c.acctOrEmpty wSource) wTargetMint wBidder s)
    (quote : Tok (c.acctOrEmpty wBidderQuote) abiWMintKey wBidder q)
    (rest : ∀ k ∈ [wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey],
      (c.acctOrEmpty k).data.size = (c₂.acctOrEmpty k).data.size) :
    ∀ k ∈ fixedKeys, (c.acctOrEmpty k).data.size = (c₂.acctOrEmpty k).data.size := by
  have each : (c₂.acctOrEmpty wConfig).data.size = 368 ∧ (c₂.acctOrEmpty wEpoch).data.size = 96 ∧
      ∀ k ∈ [abiWDestKey, wTargetEscrow, wSource, wBidderQuote], (c₂.acctOrEmpty k).data.size = 165 := by
    decide +kernel
  intro k listed
  simp only [fixedKeys, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact config.2.2.1.trans each.1.symm
  · exact epoch.2.2.1.trans each.2.1.symm
  · exact rest _ (by simp)
  · exact source.size.trans (each.2.2 _ (by simp)).symm
  · exact escrow.size.trans (each.2.2 _ (by simp)).symm
  · exact rest _ (by simp)
  · exact rest _ (by simp)
  · exact rest _ (by simp)
  · exact vault.size.trans (each.2.2 _ (by simp)).symm
  · exact quote.size.trans (each.2.2 _ (by simp)).symm
  · exact rest _ (by simp)

/-! ### Bounds -/

/-- A call fits if the accounts it names are as long as they were when the epoch was opened. -/
theorem fits_of {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (size : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size)
    (fits : AgaveTxBounds c₂ ms sg ix) : AgaveTxBounds c ms sg ix := by
  have strides : ∀ (list : List TxAccMeta) (seen : List Pubkey), (∀ m ∈ list, m ∈ ms) →
      (txAccSpecsAux c ms sg seen list).map SerializedAccSpec.stride =
      (txAccSpecsAux c₂ ms sg seen list).map SerializedAccSpec.stride := by
    intro list
    induction list with
    | nil => intros; rfl
    | cons m list ih =>
      intro seen inside
      simp only [txAccSpecsAux, List.map_cons]
      rw [ih _ fun x listed => inside x (List.mem_cons_of_mem _ listed)]
      congr 1
      split
      · rfl
      · simp only [SerializedAccSpec.stride, size m (inside m List.mem_cons_self)]
  have same := strides ms [] fun _ listed => listed
  have total : totalAccsBytes (txAccSpecs c ms sg) = totalAccsBytes (txAccSpecs c₂ ms sg) := by
    have length : (txAccSpecs c ms sg).length = (txAccSpecs c₂ ms sg).length := by
      rw [txAccSpecs_length, txAccSpecs_length]
    unfold totalAccsBytes
    rw [length]
    refine CpiCallerFrame.accOffsetNat_congr length (fun j first second => ?_) _
    have at_ := congrArg (fun l => l[j]?) same
    simp only [List.getElem?_map] at at_
    change ((txAccSpecs c ms sg)[j]?).map _ = ((txAccSpecs c₂ ms sg)[j]?).map _ at at_
    rw [List.getElem?_eq_getElem first, List.getElem?_eq_getElem second] at at_
    exact Option.some.inj at_
  refine ⟨fits.1, fun m listed => ?_, ?_⟩
  · rw [size m listed]
    exact fits.2.1 m listed
  · rw [total]
    exact fits.2.2

end Percolator.Reward.Proofs.HistoryWitness
