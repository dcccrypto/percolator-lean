import Percolator.Reward.Proofs.ClaimArrives
import Percolator.Reward.Proofs.HistoryWitnessState
import Percolator.Reward.Proofs.SubmitBidWorks

/-!
# Percolator.Reward.Proofs.HistoryWitnessBid

The history of `HistoryWitness` with an open epoch of 500,000, and a bid on it: tokens go to the escrow and the bidder's
receipt counts them.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority wClaim)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

/-! ### The open epoch -/

/-- The reward as `InitReward` wrote it. -/
def cfg₀ : Rec.Reward := Rec.Reward.readBytes (c₂.acctOrEmpty wConfig).data

def cfg₃ : Rec.Reward :=
  { cfg₀ with activeEpochAcc := wEpoch, activeEpochId := cfg₀.activeEpochId + 1, activeQuote := 500000 }

/-- The epoch of 500,000, with this many tokens bid. -/
def ep₃ (bids : UInt64) : Rec.Epoch :=
  { cfg := wConfig, settled := 0, reserved := 0, reserved2 := 0, epochId := cfg₀.activeEpochId + 1, pot := 500000,
    virtBids := 500000, totalBids := bids, quotePaid := 0, startSlot := 60, endSlot := 60 + cfg₀.epochSlots }

theorem tok_of (k mint owner : Pubkey) (amount : Nat)
    (h : (c₂.acctOrEmpty k).owner = splTokenProgId ∧ (c₂.acctOrEmpty k).data.size = 165 ∧
      (c₂.acctOrEmpty k).lamports ≠ 0 ∧ (c₂.acctOrEmpty k).executable = false ∧ (c₂.acctOrEmpty k).splMint = mint ∧
      (c₂.acctOrEmpty k).splOwner = owner ∧ byteArrayRead (c₂.acctOrEmpty k).data 108 = 1 ∧
      (c₂.acctOrEmpty k).splIsNative = 0 ∧ (c₂.acctOrEmpty k).splDelegateOpt = 0 ∧
      (c₂.acctOrEmpty k).splAmount.toNat = amount) : Tok (c₂.acctOrEmpty k) mint owner amount :=
  let ⟨a, b, c, d, e, f, g, i, j, l⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, l⟩

theorem vaultAt₂ : Tok (c₂.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 0 := tok_of _ _ _ _ (by decide +kernel)

theorem escrowAt₂ : Tok (c₂.acctOrEmpty wTargetEscrow) wTargetMint wAuthority 0 :=
  tok_of _ _ _ _ (by decide +kernel)

theorem sourceAt₂ : Tok (c₂.acctOrEmpty wSource) wTargetMint wBidder 1000000 := tok_of _ _ _ _ (by decide +kernel)

theorem quoteAt₂ : Tok (c₂.acctOrEmpty wBidderQuote) abiWMintKey wBidder 0 := tok_of _ _ _ _ (by decide +kernel)

/-- The program's accounts after the setup. -/
theorem ownedByUs₂ (g : Pubkey) (owned : (c₂.acctOrEmpty g).owner = wPid) : g ∈ ourKeys := by
  refine Classical.byContradiction fun out => ?_
  simp only [ourKeys, List.mem_cons, List.not_mem_nil, or_false, not_or] at out
  have same : c₂.accts g = c₀.accts g := by
    rw [c₂, c₀, withConfig, WitnessAuto.mkChain_accts, WitnessAuto.mkChain_accts,
      List.find?_cons_of_neg (by simpa only [beq_iff_eq] using Ne.symm out.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankEpoch] using Ne.symm out.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankReceipt] using Ne.symm out.2.2.1),
      List.find?_cons_of_neg (by simpa only [beq_iff_eq, blankReceipt] using Ne.symm out.2.2.2)]
  have : (c₂.acctOrEmpty g).owner = (c₀.acctOrEmpty g).owner := by
    unfold Chain.acctOrEmpty
    rw [same]
  exact absurd (this.symm.trans owned) (nobody g)

theorem toSetUp (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es c₂ := by
  have rule : CalleeKeepsTokenRule dep cpi :=
    Percolator.Reward.Proofs.ClaimArrivesWitness.keeps_token_rule dep fun cannot => by
      rcases cannot with ⟨-, seeds, matched⟩ | ⟨_, no⟩
      · exact vault seeds matched
      · exact no trivial
  have initStep : MoneyStep dep wConfig c₁ (.ours init.metas init.sg init.ix init.calls) c₂ := by
    obtain ⟨post, ran⟩ := initOk
    have committed : init.committed = commitIx c₁ init.metas init.sg post := by
      unfold Attempt.committed
      rw [ran]
      rfl
    have calls : post.cpiCalls = init.calls := by
      unfold Attempt.calls
      rw [ran]
    refine ⟨cpi, [], fun _ _ => none, post, rule, init.policy, fun k listed => .inl (signs k ?_), init.fits, unlinked_nil, ran, calls,
      initLeaves.symm.trans committed⟩
    obtain rfl := List.mem_singleton.mp (show k ∈ [wConfig] from listed)
    exact List.mem_cons_self
  exact ⟨_, .entry (show MoneyStep dep wConfig c₀ (.other systemProgId) c₁ from madeStep) <|
    .entry initStep (.nil _)⟩

/-- Whom `Collect` leaves alone. -/
theorem collectKeeps (k : Pubkey) (out : k ∉ [abiWMktKey, abiVaultKey, abiWDestKey]) :
    collect.committed.acctOrEmpty k = c₂.acctOrEmpty k := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  refine Percolator.Reward.Proofs.Collect.nothingElseChanges _ collectOk k ?_
  rw [ite_eq_right claimed]
  exact out

theorem collectPays : Tok (collect.committed.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 500000 := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  have arrived := Percolator.Reward.Proofs.Collect.claimArrives collect collectOk claimed
    Percolator.Reward.Proofs.ClaimArrivesWitness.deployed
  refine Tok.move collect collectOk vaultAt₂ arrived.1 (arrived.2.trans ?_)
  decide +kernel

def startMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨abiWMktKey, false⟩, ⟨wClaim, false⟩, ⟨abiWDestKey, false⟩,
    ⟨splTokenProgId, false⟩]

theorem startFits : AgaveTxBounds collect.committed startMetas [wEpoch] ⟨⟨[1]⟩⟩ := by
  have claimed : collect.claim ≠ 0 := by rw [claims]; decide
  refine fits_of (fun m listed => ?_) (show AgaveTxBounds c₂ startMetas [wEpoch] ⟨⟨[1]⟩⟩ from
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)
  simp only [startMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg (·.data.size) (collectKeeps wConfig (by decide +kernel))
  · exact congrArg (·.data.size) (collectKeeps wEpoch (by decide +kernel))
  · exact Percolator.Reward.Proofs.Collect.marketSized collect collectOk claimed
      Percolator.Reward.Proofs.ClaimArrivesWitness.deployed
  · exact congrArg (·.data.size) (collectKeeps wClaim (by decide +kernel))
  · exact collectPays.size.trans vaultAt₂.size.symm
  · exact congrArg (·.data.size) (collectKeeps splTokenProgId (by decide +kernel))

noncomputable def start : Audit.StartEpoch.Call :=
  { c := collect.committed, pid := wPid, sg := [wEpoch], ix := ⟨⟨[1]⟩⟩, metas := startMetas,
    cpi := cpi, linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
    fits := startFits, opcode := by decide +kernel,
    policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
    unlinked := by unfold PinnedUnlinked; decide +kernel }

/-- What `StartEpoch` finds, and that it succeeds. -/
theorem startOk : start.ok ∧ start.total = 500000 ∧ start.pot = 500000 ∧ start.virtBids = 500000 := by
  have configHeld : start.config.old = c₂.acctOrEmpty wConfig := collectKeeps wConfig (by decide +kernel)
  have epochHeld : start.epoch.old = c₂.acctOrEmpty wEpoch := collectKeeps wEpoch (by decide +kernel)
  have before : start.config.before = cfg₀ := congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) configHeld
  have vaultIs : Tok start.quoteVault.old abiWMintKey wAuthority 500000 := collectPays
  have slot : start.c.slot.toNat = 60 := by
    change collect.committed.slot.toNat = 60
    rw [keeps_slot collect collectOk]
    rfl
  have facts : cfg₀.pendingClaims.toNat = 0 ∧ cfg₀.minBatch.toNat = 1000 ∧ cfg₀.rate.toNat = 1000000 ∧
      cfg₀.epochSlots.toNat = 100 ∧ cfg₀.activeEpochId.toNat + 1 < 2 ^ 64 ∧ cfg₀.activeQuote = 0 ∧
      cfg₀.market = abiWMktKey ∧ cfg₀.quoteVault = abiWDestKey := by decide +kernel
  obtain ⟨pending, batch, rate, slots, next, idle, market, vaultKey⟩ := facts
  have total : start.total = 500000 := by
    unfold Audit.StartEpoch.Call.total
    rw [vaultIs.amount_, before, pending]
  have calm : ¬ start.dust := fun dust => by
    have small := dust.2
    rw [total, before, batch] at small
    omega
  have pot : start.pot = 500000 := by
    unfold Audit.StartEpoch.Call.pot
    simp only [before, rate, calm, total, false_or]
    decide
  have virtual : start.virtBids = 500000 := by
    unfold Audit.StartEpoch.Call.virtBids
    rw [ite_eq_right calm, pot, before, rate]
  have allowed : start.Allowed :=
    { count := rfl
      distinct := by unfold Attempt.Distinct; decide +kernel
      writable := ⟨show metaIsWritable startMetas wConfig = true by decide +kernel,
        show metaIsWritable startMetas wEpoch = true by decide +kernel⟩
      signed := List.mem_singleton_self wEpoch
      config := by
        refine ⟨?_, by rw [before]; exact idle⟩
        rw [configHeld]
        change IsRecord (c₂.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker
        unfold IsRecord
        decide +kernel
      blank := by
        rw [epochHeld]
        change IsRecord (c₂.acctOrEmpty wEpoch) wPid Rec.Epoch.size 0
        unfold IsRecord
        decide +kernel
      accounts := by
        rw [before, market, vaultKey]
        exact ⟨rfl, rfl, rfl⟩
      vault := ⟨vaultIs.lives, vaultIs.program, by rw [vaultIs.size]; decide⟩
      authority := ⟨252, by unfold CanonicalBump; decide +kernel⟩
      collected := fun _ => by
        have claimed : collect.claim ≠ 0 := by rw [claims]; decide
        exact (Percolator.Reward.Proofs.Collect.claimEmptiesTheMarket collect collectOk claimed
          Percolator.Reward.Proofs.ClaimArrivesWitness.deployed).1
      pot := by
        rw [total, pot, before, pending, batch, rate, vaultIs.amount_]
        exact ⟨Nat.zero_le _, by decide, .inl (by decide), by decide, by decide⟩
      room := by
        rw [slot, before, slots]
        exact ⟨by decide, next⟩ }
  exact ⟨Percolator.Reward.Proofs.StartEpoch.works start allowed, total, pot, virtual⟩

/-- A call of this history that succeeds on a chain reached so far keeps the history and leaves the program no record
    but its own. -/
theorem goOn {c c' : Chain} {e : TxEntry} {keys : List Pubkey}
    (path : ∃ es, HistoryPath (MoneyStep dep wConfig) c₀ es c)
    (step : MoneyStep dep wConfig c e c') (rest : ∀ g ∉ keys, c'.acctOrEmpty g = c.acctOrEmpty g)
    (mine : ∀ k ∈ keys, k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid)
    (owns : ∀ g, (c.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c.acctOrEmpty g).data 0 = 0) :
    ∀ g, (c'.acctOrEmpty g).owner = wPid → g ∈ ourKeys ∨ byteArrayReadU32 (c'.acctOrEmpty g).data 0 = 0 := by
  obtain ⟨es, path⟩ := path
  have began : Began dep c := ⟨rfl, notSystem, notToken, c₀, es, nobody, forget path⟩
  have blank := Percolator.Reward.Proofs.History.step_blank rfl notSystem (EntryStepWhere.step step)
    (Percolator.Reward.Proofs.History.inv_of_began began)
  exact owns_after blank rest mine owns

/-- `Collect` brings Core's 500,000 into the vault and `StartEpoch` opens the epoch with them; the bidder's accounts
    stay. -/
theorem opened (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ c, State c 60 cfg₃ (ep₃ 0) 500000 0 1000000 0 ∧
      ∀ k ∈ [wReceipt, wReceipt2, wBidder, wTargetMint],
        c.acctOrEmpty k = c₂.acctOrEmpty k := by
  obtain ⟨startOk, total, pot, virtual⟩ := startOk
  have configHeld : collect.committed.acctOrEmpty wConfig = c₂.acctOrEmpty wConfig := collectKeeps wConfig (by decide +kernel)
  have collectStep := step_of collect collectOk vault rfl rfl (fun k listed => nomatch listed)
  have setUp := toSetUp vault
  have collectMine : ∀ k ∈ [abiWMktKey, abiVaultKey, abiWDestKey],
      k ∈ ourKeys ∨ (c₂.acctOrEmpty k).owner ≠ wPid := by decide +kernel
  have owns₁ := goOn (keys := [abiWMktKey, abiVaultKey, abiWDestKey]) setUp collectStep
    (fun g out => collectKeeps g out) collectMine (fun g owned => .inl (ownedByUs₂ g owned))
  have path₁ := longer setUp collectStep
  have step := step_of start startOk vault rfl rfl (fun k listed => by
      obtain rfl := List.mem_singleton.mp (show k ∈ [wEpoch] from listed)
      exact List.mem_cons_of_mem _ List.mem_cons_self)
  have frame := Percolator.Reward.Proofs.StartEpoch.nothingElseChanges _ startOk
  have startKeeps (k : Pubkey) (out : k ∉ [wConfig, wEpoch]) :
      start.committed.acctOrEmpty k = collect.committed.acctOrEmpty k := frame.2.2.2.2.1 k out
  have before : start.config.before = cfg₀ :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data)
      (show start.config.old = c₂.acctOrEmpty wConfig from configHeld)
  have quote : start.config.after.activeQuote = 500000 := UInt64.toNat_inj.mp (by
    rw [(Percolator.Reward.Proofs.StartEpoch.sellsOnlyWhatIsThere _ startOk).1, pot]
    rfl)
  have configNow : start.config.after = cfg₃ := by
    rw [frame.1, quote, before]
    rfl
  have epochNow : start.epoch.after = ep₃ 0 := by
    have slot : start.c.slot = 60 := by
      change collect.committed.slot = 60
      rw [keeps_slot collect collectOk]
      rfl
    rw [(Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch _ startOk).1, pot, virtual, before, slot]
    rfl
  have configKept := survives start startOk (k := wConfig) frame.2.1.1 frame.2.1.2.1
  have epochKept := survives start startOk (k := wEpoch) frame.2.2.2.1.1 frame.2.2.2.1.2.1
  have configIs : IsRecord (start.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [configKept]
    exact frame.2.2.1
  have epochIs : IsRecord (start.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact (Percolator.Reward.Proofs.StartEpoch.opensTheNextEpoch _ startOk).2
  have vaultNow : Tok (start.committed.acctOrEmpty abiWDestKey) abiWMintKey wAuthority 500000 :=
    collectPays.same (startKeeps abiWDestKey (by decide +kernel))
  have others : ∀ k ∈ [wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, wReceipt, wReceipt2,
      wTargetEscrow, wSource, wBidderQuote],
      start.committed.acctOrEmpty k = c₂.acctOrEmpty k := fun k listed => by
    have apart : ∀ k ∈ [wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, wReceipt, wReceipt2,
        wTargetEscrow, wSource, wBidderQuote],
        k ∉ [wConfig, wEpoch] ∧ k ∉ [abiWMktKey, abiVaultKey, abiWDestKey] := by
      decide +kernel
    exact (startKeeps k (apart k listed).1).trans (collectKeeps k (apart k listed).2)
  have escrow := escrowAt₂.same (others wTargetEscrow (by simp))
  have source := sourceAt₂.same (others wSource (by simp))
  have bidderQuote := quoteAt₂.same (others wBidderQuote (by simp))
  have startMine : ∀ k ∈ [wConfig, wEpoch], k ∈ ourKeys ∨ (collect.committed.acctOrEmpty k).owner ≠ wPid :=
    fun k listed => .inl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> simp [ourKeys])
  have owns := goOn (keys := [wConfig, wEpoch]) path₁ step startKeeps startMine owns₁
  have slot : start.committed.slot.toNat = 60 := by
    rw [keeps_slot start startOk]
    change collect.committed.slot.toNat = 60
    rw [keeps_slot collect collectOk]
    rfl
  have blankNotReward : ∀ k ∈ [wReceipt, wReceipt2], ¬ IsRecord (c₂.acctOrEmpty k) wPid Rec.Reward.size
      Rec.Reward.marker := by
    unfold IsRecord
    decide +kernel
  refine ⟨start.committed, ?_, fun k listed => others k ?_⟩
  · exact
      { path := longer path₁ step, time := slot,
        bump := by decide +kernel,
        sized := sized_of configIs epochIs vaultNow escrow source bidderQuote fun k listed => by
          refine congrArg (·.data.size) (others k ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp
        owns := owns
        notReward := ⟨fun is => by
            have := is
            unfold IsReward at this
            rw [others wReceipt (by simp)] at this
            exact blankNotReward _ (by simp) this,
          fun is => by
            have := is
            unfold IsReward at this
            rw [others wReceipt2 (by simp)] at this
            exact blankNotReward _ (by simp) this⟩
        config := ⟨configIs, by rw [configKept]; exact configNow⟩
        epoch := ⟨epochIs, by rw [epochKept]; exact epochNow⟩
        vault_ := vaultNow, escrow_ := escrow, source_ := source, quote_ := bidderQuote
        kept := fun k listed => others k (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl <;> simp) }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with rfl | rfl | rfl | rfl <;> simp

/-! ### A bid -/

def bidMetas (r : Pubkey) : List TxAccMeta :=
  [⟨wConfig, false⟩, ⟨wEpoch, true⟩, ⟨r, true⟩, ⟨wBidder, false⟩, ⟨wSource, true⟩, ⟨wTargetEscrow, true⟩,
    ⟨wTargetMint, false⟩, ⟨splTokenProgId, false⟩]

def bidIx (a : UInt64) : ByteArray := ⟨⟨[2] ++ u64ToLeBytes a⟩⟩

/-- What a computation says about the instruction that bids `a` with the receipt `r`. -/
structure BidShape (r : Pubkey) (a : UInt64) : Prop where
  receipt : r = wReceipt ∨ r = wReceipt2
  nodup : ((bidMetas r).map TxAccMeta.key).Nodup
  writable : metaIsWritable (bidMetas r) wEpoch = true ∧ metaIsWritable (bidMetas r) r = true ∧
    metaIsWritable (bidMetas r) wTargetEscrow = true ∧ metaIsWritable (bidMetas r) wSource = true
  fits : AgaveTxBounds c₂ (bidMetas r) [wBidder, r] (bidIx a)
  opcode : 0 < (bidIx a).size ∧ byteArrayRead (bidIx a) 0 = 2
  sent : 9 ≤ (bidIx a).size ∧ byteArrayReadU64 (bidIx a) 1 = a

/-- A bid on a blank receipt: the tokens go to the escrow, and the receipt and the epoch count them. -/
theorem bidding (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) {c : Chain}
    {r : Pubkey} {a : UInt64} {t e s : Nat} (state : State c 60 cfg₃ (ep₃ (UInt64.ofNat t)) 500000 e s 0)
    (shape : BidShape r a) (fresh : c.acctOrEmpty r = c₂.acctOrEmpty r)
    (bidder : c.acctOrEmpty wBidder = c₂.acctOrEmpty wBidder)
    (mint : c.acctOrEmpty wTargetMint = c₂.acctOrEmpty wTargetMint)
    (some : 0 < a.toNat) (held : a.toNat ≤ s) (small : t ≤ 500000 ∧ e ≤ 500000 ∧ s ≤ 1000000) :
    ∃ c', State c' 60 cfg₃ (ep₃ (UInt64.ofNat (t + a.toNat))) 500000 (e + a.toNat) (s - a.toNat) 0 ∧
      Holds c' r Rec.Bid.size Rec.Bid.marker Rec.Bid.readBytes
        { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a } ∧
      (c'.acctOrEmpty r).lamports = (c₂.acctOrEmpty r).lamports ∧
      ∀ k ∉ [wEpoch, r, wSource, wTargetEscrow], c'.acctOrEmpty k = c.acctOrEmpty k := by
  have which := shape.receipt
  have apart : r ∉ [wConfig, wEpoch, wSource, wTargetEscrow, wBidder, wTargetMint, splTokenProgId, wAuthority,
      abiWMintKey, abiWDestKey, wBidderQuote] ∧ r ∈ ourKeys := by
    rcases which with rfl | rfl <;> decide +kernel
  have size : ∀ m ∈ bidMetas r, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size := by
    intro m listed
    simp only [bidMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact congrArg (·.data.size) fresh
      | exact state.sized _ (by simp [fixedKeys])
  let bid : Audit.SubmitBid.Call :=
    { c := c, pid := wPid, sg := [wBidder, r], ix := bidIx a, metas := bidMetas r, cpi := cpi,
      linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
      fits := fits_of size shape.fits, opcode := shape.opcode,
      policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
      unlinked := by unfold PinnedUnlinked; decide +kernel }
  have configNow : bid.config.before = cfg₃ := state.config.now
  have epochNow : bid.epoch.before = ep₃ (UInt64.ofNat t) := state.epoch.now
  have amount : bid.amount = a.toNat := congrArg UInt64.toNat shape.sent.2
  have totalNow : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (by
    change t < 2 ^ 64
    omega)
  have blank : bid.blank := by
    change byteArrayReadU32 (c.acctOrEmpty r).data 0 = 0
    rw [fresh]
    rcases which with rfl | rfl <;> decide +kernel
  have before : bid.bidSoFar = 0 := ite_eq_left blank
  have blankRecord : IsRecord (c₂.acctOrEmpty r) wPid Rec.Bid.size 0 ∧ (c₂.acctOrEmpty r).lamports ≠ 0 := by
    unfold IsRecord
    rcases which with rfl | rfl <;> decide +kernel
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ 0 < cfg₃.activeQuote.toNat ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = wTargetMint ∧ cfg₃.targetTokProg = splTokenProgId ∧ cfg₃.targetDecimals = 6 ∧
      cfg₃.percProg = abiVaultPid ∧ 60 < (60 + cfg₀.epochSlots).toNat := by decide +kernel
  have ok : bid.ok := by
    refine Percolator.Reward.Proofs.SubmitBid.works bid ?_ ⟨shape.writable.2.2.2, ?_⟩ ?_
    · constructor
      case distinct => exact shape.nodup
      case signed =>
        change wBidder ∈ [wBidder, r]
        exact List.mem_cons_self
      case writable => exact ⟨shape.writable.1, shape.writable.2.1, shape.writable.2.2.1⟩
      case data => exact ⟨shape.sent.1, amount ▸ some⟩
      case config =>
        refine ⟨state.config.is, ?_, ?_⟩
        · rw [configNow]
          exact facts.2.1
        · rw [configNow]
          exact facts.1
      case epoch =>
        refine ⟨state.epoch.is, ?_, ?_, ?_⟩
        · rw [epochNow]
          rfl
        · rw [epochNow]
          rfl
        · rw [epochNow]
          change c.slot.toNat < (60 + cfg₀.epochSlots).toNat
          rw [state.time]
          exact facts.2.2.2.2.2.2.2
      case accounts =>
        rw [configNow]
        exact ⟨facts.2.2.1.symm, facts.2.2.2.1.symm, facts.2.2.2.2.1.symm, rfl⟩
      case escrow =>
        exact ⟨state.escrow_.lives, state.escrow_.program, Nat.le_of_eq state.escrow_.size.symm⟩
      case receipt =>
        refine Or.inl ⟨?_, ?_⟩
        · change IsRecord (c.acctOrEmpty r) wPid Rec.Bid.size 0
          rw [fresh]
          exact blankRecord.1
        · change r ∈ [wBidder, r]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      case room =>
        rw [epochNow, amount, before]
        change (UInt64.ofNat t).toNat + a.toNat + 500000 < 2 ^ 64 ∧ 0 + a.toNat < 2 ^ 64
        rw [totalNow]
        omega
      all_goals
        first
          | rfl
          | decide +kernel
    · change (c.acctOrEmpty wBidder).data.size ≤ _
      rw [bidder]
      decide +kernel
    · unfold Audit.SubmitBid.Call.TokensReady
      rw [configNow, facts.2.2.2.2.2.1]
      change SplTransferFacts (c.acctOrEmpty wSource) (c.acctOrEmpty wTargetMint) (c.acctOrEmpty wTargetEscrow)
        wTargetMint wBidder (byteArrayReadU64 (bidIx a) 1) 6
      rw [shape.sent.2, mint]
      exact
        { srcOwner := state.source_.program, mintOwner := by decide +kernel, dstOwner := state.escrow_.program,
          srcSize := state.source_.size, mintSize := by decide +kernel, dstSize := state.escrow_.size,
          mintInit := by decide +kernel, mintDecimals := by decide +kernel, srcInit := state.source_.init,
          dstInit := state.escrow_.init, srcMint := state.source_.mint_, dstMint := state.escrow_.mint_,
          srcNative := state.source_.native, dstNative := state.escrow_.native,
          srcAuthority := state.source_.holder,
          noMatchingDelegate := .inl (by rw [state.source_.delegate]; decide),
          debit := by rw [state.source_.amount_]; exact held,
          credit := by rw [state.escrow_.amount_]; omega,
          srcNonExec := state.source_.plain, dstNonExec := state.escrow_.plain }
  have counted := Percolator.Reward.Proofs.SubmitBid.countsTheBid _ ok
  have frame : ∀ k ∉ [wEpoch, r, wSource, wTargetEscrow], bid.committed.acctOrEmpty k = c.acctOrEmpty k :=
    Percolator.Reward.Proofs.SubmitBid.nothingElseChanges _ ok
  have moved : Transferred c bid.committed wTargetMint wSource wTargetEscrow wBidder a := by
    have this : Transferred c bid.committed wTargetMint wSource wTargetEscrow wBidder
        (byteArrayReadU64 (bidIx a) 1) := Percolator.Reward.Proofs.SubmitBid.tokensArrive _ ok
    rwa [shape.sent.2] at this
  have sourceNow : Tok (bid.committed.acctOrEmpty wSource) wTargetMint wBidder (s - a.toNat) := by
    refine Tok.move bid ok state.source_ (moved.sourceByOwner state.source_.delegate) ?_
    have left : (bid.committed.acctOrEmpty wSource).splAmount.toNat + a.toNat = s := by
      rw [moved.left]
      exact state.source_.amount_
    omega
  have escrowNow : Tok (bid.committed.acctOrEmpty wTargetEscrow) wTargetMint wAuthority (e + a.toNat) :=
    Tok.move bid ok state.escrow_ moved.destinationBytes (by
      rw [moved.arrived, state.escrow_.amount_])
  have receiptKept := survives bid ok (k := r) counted.2.1.1 counted.2.1.2.1
  have epochKept := survives bid ok (k := wEpoch) counted.2.2.2.2.1.1 counted.2.2.2.2.1.2.1
  have receiptIs : IsRecord (bid.committed.acctOrEmpty r) wPid Rec.Bid.size Rec.Bid.marker := by
    rw [receiptKept]
    exact counted.2.2.1
  have epochIs : IsRecord (bid.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact counted.2.2.2.2.2
  have epochAfter : bid.epoch.after = ep₃ (UInt64.ofNat (t + a.toNat)) := by
    rw [counted.2.2.2.1, epochNow, amount]
    change { ep₃ (UInt64.ofNat t) with totalBids := UInt64.ofNat ((UInt64.ofNat t).toNat + a.toNat) } = _
    rw [totalNow]
    rfl
  have receiptAfter : bid.receipt.after =
      { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a } := by
    rw [counted.1, epochNow, before, amount, Nat.zero_add, UInt64.ofNat_toNat]
    rfl
  have mine : ∀ k ∈ [wEpoch, r, wSource, wTargetEscrow], k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid := by
    have spl : splTokenProgId ≠ wPid := by decide +kernel
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact .inl (by simp [ourKeys])
    · exact .inl apart.2
    · exact .inr (state.source_.program ▸ spl)
    · exact .inr (state.escrow_.program ▸ spl)
  obtain ⟨-, path, time, owns⟩ := advance bid state ok vault rfl rfl (fun k listed => by
      change k ∈ [wBidder, r] at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      rcases listed with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr which)))
    [wEpoch, r, wSource, wTargetEscrow] frame mine
  have still (k : Pubkey) (out : k ∉ [wEpoch, wSource, wTargetEscrow]) (other : k ≠ r) :
      bid.committed.acctOrEmpty k = c.acctOrEmpty k := by
    refine frame k ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, other, out.2.1, out.2.2⟩
  have notR : ∀ k ∈ [wConfig, wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
      wBidderQuote], k ≠ r := by
    intro k listed same
    refine apart.1 (same ▸ ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have others : ∀ k ∈ [wConfig, wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
      wBidderQuote], bid.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k listed
    have out : ∀ k ∈ [wConfig, wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
        wBidderQuote], k ∉ [wEpoch, wSource, wTargetEscrow] := by decide +kernel
    exact still k (out k listed) (notR k listed)
  have configIs : IsRecord (bid.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [others wConfig (by simp)]
    exact state.config.is
  have vaultNow := state.vault_.same (others abiWDestKey (by simp))
  have quoteNow := state.quote_.same (others wBidderQuote (by simp))
  have receiptNot : ¬ IsReward bid.committed wPid r := fun is =>
    absurd (receiptIs.2.2.2.symm.trans is.2.2.2) (by decide)
  have otherNot (k : Pubkey) (ourReceipt : k = wReceipt ∨ k = wReceipt2) (was : ¬ IsReward c wPid k) :
      ¬ IsReward bid.committed wPid k := by
    by_cases is : k = r
    · exact is ▸ receiptNot
    have out : k ∉ [wEpoch, wSource, wTargetEscrow] := by
      rcases ourReceipt with rfl | rfl <;> decide +kernel
    unfold IsReward at was ⊢
    rw [still k out is]
    exact was
  refine ⟨bid.committed, ?_, ⟨receiptIs, by rw [receiptKept]; exact receiptAfter⟩, ?_, frame⟩
  · exact
      { path := path, time := time, bump := state.bump,
        sized := sized_of configIs epochIs vaultNow escrowNow sourceNow quoteNow fun k listed => by
          have inside : k ∈ [wConfig, wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
              wBidderQuote] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
            rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp
          rw [others k inside]
          refine state.sized k ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with rfl | rfl | rfl | rfl | rfl <;> simp [fixedKeys]
        owns := owns
        notReward := ⟨otherNot _ (.inl rfl) state.notReward.1, otherNot _ (.inr rfl) state.notReward.2⟩
        config := ⟨configIs, by rw [others wConfig (by simp)]; exact state.config.now⟩
        epoch := ⟨epochIs, by rw [epochKept]; exact epochAfter⟩
        vault_ := vaultNow, escrow_ := escrowNow, source_ := sourceNow, quote_ := quoteNow
        kept := fun k listed => by
          have inside : k ∈ [wConfig, wTargetMint, splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey,
              wBidderQuote] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
            rcases listed with rfl | rfl <;> simp
          exact (others k inside).trans (state.kept k listed) }
  · have data : bid.after.acctOrEmpty r = { c.acctOrEmpty r with data := (bid.after.acctOrEmpty r).data } :=
      counted.2.1.2.1
    rw [receiptKept, data, fresh]

end Percolator.Reward.Proofs.HistoryWitness
