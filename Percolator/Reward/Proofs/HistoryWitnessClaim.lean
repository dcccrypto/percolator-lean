import Percolator.Reward.Proofs.HistoryWitnessSettle

/-!
# Percolator.Reward.Proofs.HistoryWitnessClaim

The witness history from the start to its end. Two bids of 300,000 and 200,000 with two receipts wait for the epoch of
500,000 to be settled; then both are claimed, for 150,000 and 100,000. So one history meets the premises of
`NeverStuck`, `ClaimNeverStuck` and `ClaimsWithinPot`, with two paid claims of one epoch.

One thing is assumed: the program's addresses do not include Core's vault. Core's vault has to be Core's own program
address, so that it is not one of this program's addresses too rests on SHA-256, like `OwnAuthority`.

No proof here runs the program: each call succeeds by its `…_works` sentence, and the next chain is known from the
effect sentences.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

/- Unfolding it would read the record out of the bytes. -/
attribute [local irreducible] cfg₀

def claimMetas (r : Pubkey) : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, false⟩, ⟨r, true⟩, ⟨wBidder, true⟩, ⟨wAuthority, false⟩, ⟨abiWDestKey, true⟩,
    ⟨wBidderQuote, true⟩, ⟨abiWMintKey, false⟩, ⟨splTokenProgId, false⟩]

/-- What a computation says about the instruction that claims with the receipt `r`. -/
structure ClaimShape (r : Pubkey) : Prop where
  receipt : r = wReceipt ∨ r = wReceipt2
  nodup : ((claimMetas r).map TxAccMeta.key).Nodup
  writable : metaIsWritable (claimMetas r) wConfig = true ∧ metaIsWritable (claimMetas r) r = true ∧
    metaIsWritable (claimMetas r) wBidder = true ∧ metaIsWritable (claimMetas r) abiWDestKey = true ∧
    metaIsWritable (claimMetas r) wBidderQuote = true
  fits : AgaveTxBounds c₂ (claimMetas r) [wBidder] ⟨⟨[4]⟩⟩

/-- A claim on the settled epoch: it succeeds, pays its share, and closes the receipt. -/
theorem claiming (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) {c : Chain}
    {r : Pubkey} {a rate : UInt64} {p owed v q : Nat} {l : UInt64}
    (state : State c 200 (cfg₄ rate (UInt64.ofNat owed)) ep₄ v 0 500000 q) (shape : ClaimShape r)
    (receipt : Holds c r Rec.Bid.size Rec.Bid.marker Rec.Bid.readBytes
      { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a })
    (rent : (c.acctOrEmpty r).lamports = (c₂.acctOrEmpty r).lamports)
    (bidder : c.acctOrEmpty wBidder = { c₂.acctOrEmpty wBidder with lamports := l }) (poor : l.toNat ≤ 2000)
    (share : 500000 * a.toNat / 1000000 = p) (some : 0 < p) (due : p ≤ owed) (held : p ≤ v)
    (small : owed ≤ 250000 ∧ v ≤ 500000 ∧ q ≤ 250000) :
    ∃ claim : Audit.ClaimQuote.Call, claim.c = c ∧ claim.pid = wPid ∧ claim.config.key = wConfig ∧
      claim.epoch.key = wEpoch ∧ claim.receipt.key = r ∧ Backed dep wConfig c ∧ IsReward c dep.progId wConfig ∧
      OwnAuthority c dep.progId wConfig ∧ IsEpochOf c dep.progId wConfig wEpoch ∧ (epochAt c wEpoch).settled = 1 ∧
      IsReceiptOf c dep.progId wConfig wEpoch r ∧ claim.pay = p ∧ claim.ok ∧
      MoneyStep dep wConfig c (.ours claim.metas claim.sg claim.ix claim.calls) claim.committed ∧
      State claim.committed 200 (cfg₄ rate (UInt64.ofNat (owed - p))) ep₄ (v - p) 0 500000 (q + p) ∧
      (∃ l' : UInt64, claim.committed.acctOrEmpty wBidder = { c₂.acctOrEmpty wBidder with lamports := l' } ∧
        l'.toNat = l.toNat + (c₂.acctOrEmpty r).lamports.toNat) ∧
      ∀ k ∉ [wConfig, r, wBidder, abiWDestKey, wBidderQuote], claim.committed.acctOrEmpty k = c.acctOrEmpty k := by
  have which := shape.receipt
  have apart : r ∉ [wConfig, wEpoch, wSource, wTargetEscrow, wBidder, wTargetMint, splTokenProgId, wAuthority,
      abiWMintKey, abiWDestKey, wBidderQuote] ∧ r ∈ ourKeys := by
    rcases which with rfl | rfl <;> decide +kernel
  have rentNow : (c₂.acctOrEmpty r).lamports.toNat = 1000 := by
    rcases which with rfl | rfl <;> decide +kernel
  have size : ∀ m ∈ claimMetas r, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size := by
    intro m listed
    simp only [claimMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine receipt.is.2.2.1.trans ?_
         rcases which with rfl | rfl <;> decide +kernel)
      | exact state.sized _ (by simp [fixedKeys])
  let claim : Audit.ClaimQuote.Call :=
    { c := c, pid := wPid, sg := [wBidder], ix := ⟨⟨[4]⟩⟩, metas := claimMetas r, cpi := cpi,
      linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := Nat.le_refl _,
      fits := fits_of size shape.fits, opcode := by decide +kernel,
      policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
      unlinked := by unfold PinnedUnlinked; decide +kernel }
  have configNow : claim.config.before = cfg₄ rate (UInt64.ofNat owed) := state.config.now
  have epochNow : claim.epoch.before = ep₄ := state.epoch.now
  have receiptNow : claim.receipt.before =
      { cfg := wConfig, epochAcc := wEpoch, bidder := wBidder, epochId := cfg₀.activeEpochId + 1, amount := a } :=
    receipt.now
  have pays : claim.pay = p := by
    unfold Audit.ClaimQuote.Call.pay Audit.ClaimQuote.Call.share
    rw [epochNow, receiptNow]
    change (if (500000 : UInt64) = 0 then 0 else 500000 * a.toNat / 1000000) = p
    rw [ite_eq_right (by decide)]
    exact share
  have facts : cfg₀.quoteDecimals = 6 ∧ cfg₃.quoteVault = abiWDestKey ∧ cfg₃.quoteMint = abiWMintKey ∧
      cfg₃.quoteDecimals = 6 ∧ cfg₃.percProg = abiVaultPid ∧
      DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[cfg₃.pdaBump]⟩⟩] wPid wAuthority = true := by decide +kernel
  have mintFacts : (c₂.acctOrEmpty abiWMintKey).owner = splTokenProgId ∧
      (c₂.acctOrEmpty abiWMintKey).data.size = 82 ∧ byteArrayRead (c₂.acctOrEmpty abiWMintKey).data 45 = 1 ∧
      byteArrayRead (c₂.acctOrEmpty abiWMintKey).data 44 = 6 ∧
      (c₂.acctOrEmpty wAuthority).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
      (c₂.acctOrEmpty wBidder).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat ∧
      (c₂.acctOrEmpty wBidder).owner ≠ wPid ∧ (c₂.acctOrEmpty wBidder).lamports ≠ 0 := by decide +kernel
  have mintNow : c.acctOrEmpty abiWMintKey = c₂.acctOrEmpty abiWMintKey := state.kept _ (by simp)
  have authorityNow : c.acctOrEmpty wAuthority = c₂.acctOrEmpty wAuthority := state.kept _ (by simp)
  have reward : IsReward c dep.progId wConfig := state.config.is
  have recordNow : epochAt c wEpoch = ep₄ := state.epoch.now
  have isEpoch : IsEpochOf c dep.progId wConfig wEpoch := ⟨state.epoch.is, by rw [recordNow]; rfl⟩
  have settled : (epochAt c wEpoch).settled = 1 := by
    rw [recordNow]
    rfl
  have isReceipt : IsReceiptOf c dep.progId wConfig wEpoch r := by
    refine ⟨receipt.is, ?_, ?_⟩
    · change claim.receipt.before.cfg = _
      rw [receiptNow]
    · change claim.receipt.before.epochAcc = _
      rw [receiptNow]
  have amount : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt' (by
    change p < 2 ^ 64
    omega)
  have ok : claim.ok := by
    refine Percolator.Reward.Proofs.History.claimNeverStuck dep claim state.backed addresses rfl reward state.alone
      isEpoch settled isReceipt (by rw [receiptNow]; rfl) rfl ?_ ?_ ?_ (by rw [configNow]; exact facts.2.1.symm)
      (by rw [configNow]; exact facts.2.2.1.symm) rfl ?_ (fun _ => ?_) (fun _ _ => ?_)
    · exact shape.nodup
    · change wBidder ∈ [wBidder]
      exact List.mem_cons_self
    · exact ⟨shape.writable.1, shape.writable.2.1, shape.writable.2.2.1, shape.writable.2.2.2.1⟩
    · change (c.acctOrEmpty wBidder).lamports.toNat + (c.acctOrEmpty r).lamports.toNat < 2 ^ 64
      rw [bidder, rent, rentNow]
      change l.toNat + 1000 < 2 ^ 64
      omega
    · refine ⟨shape.writable.2.2.2.2, ?_, ?_⟩
      · change DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
          ⟨⟨[claim.config.before.pdaBump]⟩⟩] wPid wAuthority = true
        rw [configNow]
        exact facts.2.2.2.2.2
      · change (c.acctOrEmpty wAuthority).data.size ≤ _
        rw [authorityNow]
        exact mintFacts.2.2.2.2.1
    · rw [pays, configNow]
      change SplTransferFacts (c.acctOrEmpty abiWDestKey) (c.acctOrEmpty abiWMintKey)
        (c.acctOrEmpty wBidderQuote) abiWMintKey wAuthority (UInt64.ofNat p) cfg₃.quoteDecimals
      rw [mintNow, facts.2.2.2.1]
      exact
        { srcOwner := state.vault_.program, mintOwner := mintFacts.1, dstOwner := state.quote_.program,
          srcSize := state.vault_.size, mintSize := mintFacts.2.1, dstSize := state.quote_.size,
          mintInit := mintFacts.2.2.1, mintDecimals := mintFacts.2.2.2.1, srcInit := state.vault_.init,
          dstInit := state.quote_.init, srcMint := state.vault_.mint_, dstMint := state.quote_.mint_,
          srcNative := state.vault_.native, dstNative := state.quote_.native,
          srcAuthority := state.vault_.holder,
          noMatchingDelegate := .inl (by rw [state.vault_.delegate]; decide),
          debit := by rw [amount, state.vault_.amount_]; exact held,
          credit := by rw [amount, state.quote_.amount_]; omega,
          srcNonExec := state.vault_.plain, dstNonExec := state.quote_.plain }
  have less := Percolator.Reward.Proofs.ClaimQuote.owesLess _ ok
  have closes := Percolator.Reward.Proofs.ClaimQuote.closesTheReceipt _ ok
  have positive : claim.pay ≠ 0 := by omega
  have moved : Transferred c claim.committed abiWMintKey abiWDestKey wBidderQuote wAuthority (UInt64.ofNat p) := by
    have this : Transferred c claim.committed abiWMintKey abiWDestKey wBidderQuote wAuthority
        (UInt64.ofNat claim.pay) := Percolator.Reward.Proofs.ClaimQuote.tokensArrive _ ok positive
    rwa [pays] at this
  have frame : ∀ k ∉ [wConfig, r, wBidder, abiWDestKey, wBidderQuote],
      claim.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k out
    refine Percolator.Reward.Proofs.ClaimQuote.nothingElseChanges _ ok k ?_
    rw [ite_eq_right positive]
    exact out
  have vaultNow : Tok (claim.committed.acctOrEmpty abiWDestKey) abiWMintKey wAuthority (v - p) := by
    refine Tok.move claim ok state.vault_ (moved.sourceByOwner state.vault_.delegate) ?_
    have left : (claim.committed.acctOrEmpty abiWDestKey).splAmount.toNat + (UInt64.ofNat p).toNat =
        (c.acctOrEmpty abiWDestKey).splAmount.toNat := moved.left
    rw [amount, state.vault_.amount_] at left
    omega
  have quoteNow : Tok (claim.committed.acctOrEmpty wBidderQuote) abiWMintKey wBidder (q + p) :=
    Tok.move claim ok state.quote_ moved.destinationBytes (by
      rw [moved.arrived, amount, state.quote_.amount_])
  have configKept := survives claim ok (k := wConfig) less.2.1.1 less.2.1.2.1
  have configIs : IsRecord (claim.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [configKept]
    exact less.2.2
  have configAfter : claim.config.after = cfg₄ rate (UInt64.ofNat (owed - p)) := by
    rw [less.1, configNow, pays]
    change { cfg₄ rate (UInt64.ofNat owed) with pendingClaims := UInt64.ofNat owed - UInt64.ofNat p } = _
    rw [← UInt64.ofNat_sub due]
    rfl
  have epochSame : claim.committed.acctOrEmpty wEpoch = c.acctOrEmpty wEpoch := by
    have out : wEpoch ∉ [wConfig, wBidder, abiWDestKey, wBidderQuote] := by decide +kernel
    refine frame _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
    exact ⟨out.1, fun same => apart.1 (same ▸ by simp), out.2.1, out.2.2.1, out.2.2.2⟩
  have epochIs : IsRecord (claim.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochSame]
    exact state.epoch.is
  have others : ∀ k ∈ [wTargetMint, splTokenProgId, wAuthority, abiWMintKey, wSource, wTargetEscrow],
      claim.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k listed
    have out : ∀ k ∈ [wTargetMint, splTokenProgId, wAuthority, abiWMintKey, wSource, wTargetEscrow],
        k ∉ [wConfig, wBidder, abiWDestKey, wBidderQuote] := by decide +kernel
    refine frame _ ?_
    have this := out k listed
    have notR : k ≠ r := fun same => apart.1 (same ▸ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
    exact ⟨this.1, notR, this.2.1, this.2.2.1, this.2.2.2⟩
  have sum : claim.bidder.new.lamports.toNat = l.toNat + (c₂.acctOrEmpty r).lamports.toNat := by
    refine closes.2.1.trans ?_
    change (c.acctOrEmpty wBidder).lamports.toNat + (c.acctOrEmpty r).lamports.toNat = _
    rw [bidder, rent]
  have bidderKept : claim.committed.acctOrEmpty wBidder =
      { c₂.acctOrEmpty wBidder with lamports := claim.bidder.new.lamports } := by
    have whole : claim.after.acctOrEmpty wBidder =
        { c.acctOrEmpty wBidder with lamports := claim.bidder.new.lamports } := closes.2.2
    have lives : claim.bidder.new.lamports ≠ 0 := fun zero => by
      rw [zero] at sum
      change 0 = l.toNat + (c₂.acctOrEmpty r).lamports.toNat at sum
      omega
    refine (claim.after_survivor ok (k := wBidder) (by rw [whole]; exact lives)).symm.trans ?_
    rw [whole, bidder]
  have mine : ∀ k ∈ [wConfig, r, wBidder, abiWDestKey, wBidderQuote],
      k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid := by
    have spl : splTokenProgId ≠ wPid := by decide +kernel
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp [ourKeys])
    · exact .inl apart.2
    · refine .inr ?_
      rw [bidder]
      exact mintFacts.2.2.2.2.2.2.1
    · exact .inr (state.vault_.program ▸ spl)
    · exact .inr (state.quote_.program ▸ spl)
  obtain ⟨step, path, time, owns⟩ := advance claim state ok vault rfl rfl (fun k listed => by
      change k ∈ [wBidder] at listed
      obtain rfl := List.mem_singleton.mp listed
      simp) [wConfig, r, wBidder, abiWDestKey, wBidderQuote] frame mine
  have closedNot : ¬ IsReward claim.committed wPid r := fun is => is.1 closes.1.1
  have otherNot (k : Pubkey) (ourReceipt : k = wReceipt ∨ k = wReceipt2) (was : ¬ IsReward c wPid k) :
      ¬ IsReward claim.committed wPid k := by
    by_cases is : k = r
    · exact is ▸ closedNot
    have out : k ∉ [wConfig, wBidder, abiWDestKey, wBidderQuote] := by
      rcases ourReceipt with rfl | rfl <;> decide +kernel
    have same : claim.committed.acctOrEmpty k = c.acctOrEmpty k := by
      refine frame _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at out ⊢
      exact ⟨out.1, is, out.2.1, out.2.2.1, out.2.2.2⟩
    unfold IsReward at was ⊢
    rw [same]
    exact was
  refine ⟨claim, rfl, rfl, rfl, rfl, rfl, state.backed, reward, state.alone, isEpoch, settled, isReceipt, pays, ok,
    step, ?_, ⟨_, bidderKept, sum⟩, frame⟩
  exact
    { path := path, time := time
      bump := by simpa only [cfg₄] using state.bump
      sized := sized_of configIs epochIs vaultNow (state.escrow_.same (others _ (by simp)))
        (state.source_.same (others _ (by simp))) quoteNow fun k listed => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl
        iterate 2
          rw [others _ (by simp)]
          exact state.sized _ (by simp [fixedKeys])
        · rw [bidderKept]
        all_goals
          rw [others _ (by simp)]
          exact state.sized _ (by simp [fixedKeys])
      owns := owns
      notReward := ⟨otherNot _ (.inl rfl) state.notReward.1, otherNot _ (.inr rfl) state.notReward.2⟩
      config := ⟨configIs, by rw [configKept]; exact configAfter⟩
      epoch := ⟨epochIs, by rw [epochSame]; exact state.epoch.now⟩
      vault_ := vaultNow, escrow_ := state.escrow_.same (others _ (by simp))
      source_ := state.source_.same (others _ (by simp)), quote_ := quoteNow
      kept := fun k listed => by
        have inside : k ∈ [wTargetMint, splTokenProgId, wAuthority, abiWMintKey, wSource, wTargetEscrow] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl <;> simp
        exact (others k inside).trans (state.kept k listed) }

/-! ### The whole history -/

theorem bidShape₁ : BidShape wReceipt 300000 :=
  { receipt := .inl rfl, nodup := by decide +kernel, writable := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    sent := by decide +kernel }

theorem bidShape₂ : BidShape wReceipt2 200000 :=
  { receipt := .inr rfl, nodup := by decide +kernel, writable := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    sent := by decide +kernel }

theorem claimShape₁ : ClaimShape wReceipt :=
  { receipt := .inl rfl, nodup := by decide +kernel, writable := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ }

theorem claimShape₂ : ClaimShape wReceipt2 :=
  { receipt := .inr rfl, nodup := by decide +kernel, writable := by decide +kernel,
    fits := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ }

/-- One history of the deployed program on which the premises of `NeverStuck` hold while bids wait for their epoch, the
    premises of `ClaimNeverStuck` hold for each of two receipts, and both claims of that one epoch are paid, so the
    premises of `ClaimsWithinPot` hold with a list that pays. -/
theorem premisesTogether (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) :
    ∃ (dep : Deployment) (settle : Audit.SettleEpoch.Call) (first second : Audit.ClaimQuote.Call)
      (cfg e : Pubkey),
      dep.entrypoint = Percolator.Reward.Handlers.dispatch ∧ dep.progId ≠ systemProgId ∧ dep.progId ≠ splTokenProgId ∧
      ProgramAddresses dep ∧
      (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) ∧
      -- the epoch is over and nobody has settled it: `NeverStuck`
      Backed dep cfg settle.c ∧ IsReward settle.c dep.progId cfg ∧ OwnAuthority settle.c dep.progId cfg ∧
      IsEpochOf settle.c dep.progId cfg e ∧ (epochAt settle.c e).settled = 0 ∧
      (epochAt settle.c e).totalBids = 500000 ∧ (rewardAt settle.c cfg).activeEpochAcc = e ∧
      (rewardAt settle.c cfg).activeQuote ≠ 0 ∧ (epochAt settle.c e).endSlot.toNat ≤ settle.c.slot.toNat ∧
      settle.ok ∧
      -- two receipts to claim: `ClaimNeverStuck`
      (∀ d ∈ [first, second], Backed dep cfg d.c ∧ IsReward d.c dep.progId cfg ∧ OwnAuthority d.c dep.progId cfg ∧
        IsEpochOf d.c dep.progId cfg e ∧ (epochAt d.c e).settled = 1 ∧
        IsReceiptOf d.c dep.progId cfg e d.receipt.key) ∧
      -- the two claims of the epoch in this history: `ClaimsWithinPot`
      InRow dep c₀ [first, second] second.committed ∧ (∀ d ∈ [first, second], d.ok ∧ d.epoch.key = e) ∧
      first.pay = 150000 ∧ second.pay = 100000 := by
  obtain ⟨c₃, state₃, same₃⟩ := opened vault
  have mint₃ := same₃ wTargetMint (by simp)
  have bidder₃ := same₃ wBidder (by simp)
  obtain ⟨c₄, state₄, receipt₄, rent₄, frame₄⟩ := bidding vault (r := wReceipt) (a := 300000) (t := 0) state₃
    bidShape₁ (same₃ wReceipt (by simp)) bidder₃ mint₃ (by decide) (by decide) (by decide)
  have out₄ : ∀ k ∈ [wReceipt2, wBidder, wTargetMint], k ∉ [wEpoch, wReceipt, wSource, wTargetEscrow] := by
    decide +kernel
  have still₄ (k : Pubkey) (listed : k ∈ [wReceipt2, wBidder, wTargetMint]) := frame₄ k (out₄ k listed)
  obtain ⟨c₅, state₅, receipt₅, rent₅, frame₅⟩ := bidding vault (r := wReceipt2) (a := 200000) (t := 300000)
    state₄ bidShape₂ ((still₄ _ (by simp)).trans (same₃ wReceipt2 (by simp)))
    ((still₄ _ (by simp)).trans bidder₃) ((still₄ _ (by simp)).trans mint₃) (by decide) (by decide) (by decide)
  have out₅ : ∀ k ∈ [wReceipt, wBidder, wTargetMint], k ∉ [wEpoch, wReceipt2, wSource, wTargetEscrow] := by
    decide +kernel
  have still₅ (k : Pubkey) (listed : k ∈ [wReceipt, wBidder, wTargetMint]) := frame₅ k (out₅ k listed)
  have waited := state₅.wait 200 (by decide)
  obtain ⟨settle, atSettle, -, reward, alone, isEpoch, open_, bids, active, quoted, over, settleOk, rate, state₆,
      frame₆⟩ := settling vault (c := { c₅ with slot := 200 }) waited (by
    change c₅.acctOrEmpty wTargetMint = _
    exact (still₅ _ (by simp)).trans ((still₄ _ (by simp)).trans mint₃))
  have out₆ : ∀ k ∈ [wReceipt, wReceipt2, wBidder], k ∉ [wConfig, wEpoch, wTargetEscrow, wTargetMint] := by
    decide +kernel
  have still₆ (k : Pubkey) (listed : k ∈ [wReceipt, wReceipt2, wBidder]) :
      settle.committed.acctOrEmpty k = c₅.acctOrEmpty k := frame₆ k (out₆ k listed)
  have first₆ : settle.committed.acctOrEmpty wReceipt = c₄.acctOrEmpty wReceipt :=
    (still₆ _ (by simp)).trans (still₅ _ (by simp))
  have second₆ : settle.committed.acctOrEmpty wReceipt2 = c₅.acctOrEmpty wReceipt2 := still₆ _ (by simp)
  have bidder₆ : settle.committed.acctOrEmpty wBidder =
      { c₂.acctOrEmpty wBidder with lamports := (c₂.acctOrEmpty wBidder).lamports } :=
    (still₆ _ (by simp)).trans ((still₅ _ (by simp)).trans ((still₄ _ (by simp)).trans bidder₃))
  have wealth : (c₂.acctOrEmpty wBidder).lamports.toNat = 1000 ∧ (c₂.acctOrEmpty wReceipt).lamports.toNat = 1000 := by
    decide +kernel
  obtain ⟨first, at₁, pid₁, -, epoch₁, key₁, backed₁, reward₁, alone₁, isEpoch₁, settled₁, isReceipt₁, pay₁, ok₁,
      step₁, state₇, ⟨l, bidder₇, lamports⟩, frame₇⟩ := claiming vault (r := wReceipt) (a := 300000) (p := 150000)
    (owed := 250000) state₆ claimShape₁
    ⟨by rw [first₆]; exact receipt₄.is, by rw [first₆]; exact receipt₄.now⟩ (by rw [first₆]; exact rent₄)
    bidder₆ (by rw [wealth.1]; decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have out₇ : wReceipt2 ∉ [wConfig, wReceipt, wBidder, abiWDestKey, wBidderQuote] := by decide +kernel
  have second₇ : first.committed.acctOrEmpty wReceipt2 = c₅.acctOrEmpty wReceipt2 :=
    (frame₇ _ out₇).trans second₆
  obtain ⟨second, at₂, pid₂, -, epoch₂, key₂, backed₂, reward₂, alone₂, isEpoch₂, settled₂, isReceipt₂, pay₂, ok₂,
      step₂, -, -, -⟩ := claiming vault (r := wReceipt2) (a := 200000) (p := 100000) (owed := 100000) state₇
    claimShape₂ ⟨by rw [second₇]; exact receipt₅.is, by rw [second₇]; exact receipt₅.now⟩
    (by rw [second₇]; exact rent₅) bidder₇ (by rw [lamports, wealth.1, wealth.2]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have together : second.c = first.committed := at₂
  have stepped (d : Audit.ClaimQuote.Call) (ours : d.pid = wPid)
      (step : MoneyStep dep wConfig d.c (.ours d.metas d.sg d.ix d.calls) d.committed) : Stepped dep d :=
    ⟨ours, EntryStepWhere.step step⟩
  have row : InRow dep c₀ [first, second] second.committed := by
    obtain ⟨es, path⟩ := state₆.path
    rw [← at₁] at path step₁
    rw [← together] at step₂
    refine ⟨⟨es, forget path⟩, stepped first pid₁ step₁, ⟨[], ?_⟩, stepped second pid₂ step₂, [], .nil _⟩
    rw [together]
    exact .nil _
  have backed : Backed dep wConfig settle.c := atSettle ▸ waited.backed
  rw [← atSettle] at reward alone isEpoch open_ bids active quoted over
  refine ⟨dep, settle, first, second, wConfig, wEpoch, rfl, notSystem, notToken, addresses, nobody,
    backed, reward, alone, isEpoch, open_, bids, active, quoted, over, settleOk, ?_, row, ?_, pay₁, pay₂⟩
  · intro d listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · rw [at₁, key₁]
      exact ⟨backed₁, reward₁, alone₁, isEpoch₁, settled₁, isReceipt₁⟩
    · rw [at₂, key₂]
      exact ⟨backed₂, reward₂, alone₂, isEpoch₂, settled₂, isReceipt₂⟩
  · intro d listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨ok₁, epoch₁⟩
    · exact ⟨ok₂, epoch₂⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.HistoryWitness."

end Percolator.Reward.Proofs.HistoryWitness
