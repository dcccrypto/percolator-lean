import Percolator.Reward.Proofs.HistoryWitnessBid

/-!
# Percolator.Reward.Proofs.HistoryWitnessSettle

The epoch of the witness history is over with 500,000 tokens bid on it: `SettleEpoch` meets the premises of
`NeverStuck`, succeeds, burns the tokens and owes the bidders 250,000.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.HistoryWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Audit.History
open Percolator.Core.Abi
open Percolator.Reward.Proofs.StartEpoch (wPid wConfig wEpoch wAuthority)
open Percolator.Reward.Proofs.InitReward (wTargetMint wTargetEscrow)
open Percolator.Reward.Proofs.ClaimArrivesWitness (cpi)

/-- The reward once the epoch is settled: the next rate, and this much owed. -/
def cfg₄ (rate : UInt64) (owed : UInt64) : Rec.Reward :=
  { cfg₃ with rate := rate, activeQuote := 0, pendingClaims := owed }

/-- The settled epoch. -/
def ep₄ : Rec.Epoch := { ep₃ 500000 with settled := 1, reserved := 0, reserved2 := 0, quotePaid := 250000 }

def settleMetas : List TxAccMeta :=
  [⟨wConfig, true⟩, ⟨wEpoch, true⟩, ⟨wAuthority, false⟩, ⟨wTargetEscrow, true⟩, ⟨wTargetMint, true⟩,
    ⟨splTokenProgId, false⟩]

/-- The premises of `NeverStuck` on a state whose epoch is over, and what the settlement then does. -/
theorem settling (vault : ∀ seeds, DslPdaQuery.pdaMatchesBytes seeds wPid abiVaultKey ≠ true) {c : Chain}
    (state : State c 200 cfg₃ (ep₃ 500000) 500000 500000 500000 0)
    (mint : c.acctOrEmpty wTargetMint = c₂.acctOrEmpty wTargetMint) :
    ∃ settle : Audit.SettleEpoch.Call, settle.c = c ∧ settle.config.key = wConfig ∧
      IsReward c dep.progId wConfig ∧ OwnAuthority c dep.progId wConfig ∧ IsEpochOf c dep.progId wConfig wEpoch ∧
      (epochAt c wEpoch).settled = 0 ∧ (epochAt c wEpoch).totalBids = 500000 ∧
      (rewardAt c wConfig).activeEpochAcc = wEpoch ∧ (rewardAt c wConfig).activeQuote ≠ 0 ∧
      (epochAt c wEpoch).endSlot.toNat ≤ c.slot.toNat ∧ settle.ok ∧
      ∃ rate, State settle.committed 200 (cfg₄ rate 250000) ep₄ 500000 0 500000 0 ∧
        ∀ k ∉ [wConfig, wEpoch, wTargetEscrow, wTargetMint],
          settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
  have facts : cfg₃.activeEpochAcc = wEpoch ∧ cfg₃.activeQuote ≠ 0 ∧ cfg₃.targetEscrow = wTargetEscrow ∧
      cfg₃.targetMint = wTargetMint ∧ cfg₃.targetTokProg = splTokenProgId ∧ cfg₃.percProg = abiVaultPid ∧
      cfg₃.pendingClaims = 0 ∧ (60 + cfg₀.epochSlots).toNat ≤ 200 ∧
      DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[cfg₃.pdaBump]⟩⟩] wPid wAuthority = true := by decide +kernel
  have size : ∀ m ∈ settleMetas, (c.acctOrEmpty m.key).data.size = (c₂.acctOrEmpty m.key).data.size := by
    intro m listed
    simp only [settleMetas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact state.sized _ (by simp [fixedKeys])
  let settle : Audit.SettleEpoch.Call :=
    { c := c, pid := wPid, sg := [], ix := ⟨⟨[3]⟩⟩, metas := settleMetas, cpi := cpi,
      linked := [pubkeyToBytes abiVaultPid], returns := fun _ _ => none, enough := by decide,
      fits := fits_of size ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
      opcode := by decide +kernel, policy := Percolator.Reward.Proofs.ClaimArrivesWitness.policy,
      unlinked := by unfold PinnedUnlinked; decide +kernel }
  have configNow : settle.config.before = cfg₃ := state.config.now
  have epochNow : settle.epoch.before = ep₃ 500000 := state.epoch.now
  have rewardNow : rewardAt c wConfig = cfg₃ := state.config.now
  have recordNow : epochAt c wEpoch = ep₃ 500000 := state.epoch.now
  have paid : settle.paid = 250000 := by
    unfold Audit.SettleEpoch.Call.paid
    rw [epochNow]
    decide
  have reward : IsReward c dep.progId wConfig := state.config.is
  have isEpoch : IsEpochOf c dep.progId wConfig wEpoch := ⟨state.epoch.is, by rw [recordNow]; rfl⟩
  have open_ : (epochAt c wEpoch).settled = 0 := by
    rw [recordNow]
    rfl
  have active : (rewardAt c wConfig).activeEpochAcc = wEpoch := by
    rw [rewardNow]
    exact facts.1
  have quoted : (rewardAt c wConfig).activeQuote ≠ 0 := by
    rw [rewardNow]
    exact facts.2.1
  have over : (epochAt c wEpoch).endSlot.toNat ≤ c.slot.toNat := by
    rw [recordNow, state.time]
    exact facts.2.2.2.2.2.2.2.1
  have mintFacts : (c₂.acctOrEmpty wTargetMint).lamports ≠ 0 ∧ (c₂.acctOrEmpty wTargetMint).executable = false ∧
      (c₂.acctOrEmpty wTargetMint).owner = splTokenProgId ∧ (c₂.acctOrEmpty wTargetMint).data.size = 82 ∧
      byteArrayRead (c₂.acctOrEmpty wTargetMint).data 45 = 1 ∧
      (500000 : UInt64) ≤ (c₂.acctOrEmpty wTargetMint).splSupply := by decide +kernel
  have some : settle.epoch.before.totalBids ≠ 0 := by
    rw [epochNow]
    decide
  have total : settle.epoch.before.totalBids = 500000 := by
    rw [epochNow]
    rfl
  have ok : settle.ok := by
    refine Percolator.Reward.Proofs.History.neverStuck dep settle state.backed addresses rfl reward state.alone
      quoted active over rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ (fun _ => ?_) (fun _ => ?_)
    · change (settleMetas.map TxAccMeta.key).Nodup
      decide +kernel
    · change metaIsWritable settleMetas wConfig = true ∧ metaIsWritable settleMetas wEpoch = true ∧
        metaIsWritable settleMetas wTargetEscrow = true
      decide +kernel
    · rw [configNow]
      exact facts.2.2.1.symm
    · rw [configNow]
      exact facts.2.2.2.1.symm
    · change DslPdaQuery.pdaMatchesBytes [⟨⟨u32ToLeBytes TAG_REW_AUTH⟩⟩, ⟨⟨pubkeyToBytes wConfig⟩⟩,
        ⟨⟨[settle.config.before.pdaBump]⟩⟩] wPid wAuthority = true
      rw [configNow]
      exact facts.2.2.2.2.2.2.2.2
    · intro _
      change (c.acctOrEmpty wTargetMint).lamports ≠ 0
      rw [mint]
      exact mintFacts.1
    · change metaIsWritable settleMetas wTargetMint = true ∧ (c.acctOrEmpty wTargetMint).executable = false ∧
        (c.acctOrEmpty wTargetEscrow).executable = false
      rw [mint]
      exact ⟨by decide +kernel, mintFacts.2.1, state.escrow_.plain⟩
    · rw [total]
      change SplBurn.BurnReady c wTargetEscrow wTargetMint wAuthority 500000
      refine
        { source := ⟨state.escrow_.program, state.escrow_.size, state.escrow_.mint_⟩,
          mintAccount := by rw [mint]; exact ⟨mintFacts.2.2.1, mintFacts.2.2.2.1⟩,
          initialized := by rw [mint]; exact ⟨mintFacts.2.2.2.2.1, state.escrow_.init⟩,
          native := state.escrow_.native, allowed := ?_, balance := ?_,
          supply := by rw [mint]; exact mintFacts.2.2.2.2.2 }
      · rw [state.escrow_.delegate, ite_eq_right (fun h => absurd h.1 (by decide))]
        exact state.escrow_.holder
      · refine UInt64.le_iff_toNat_le.mpr ?_
        rw [state.escrow_.amount_]
        decide
  have kept := Percolator.Reward.Proofs.SettleEpoch.nothingElseChanges _ ok
  have closed := Percolator.Reward.Proofs.SettleEpoch.settlesTheEpoch _ ok
  have shared := Percolator.Reward.Proofs.SettleEpoch.potIsShared _ ok
  have owed : settle.config.after.pendingClaims = 250000 := by
    refine UInt64.toNat_inj.mp ?_
    rw [shared.2.1, configNow, facts.2.2.2.2.2.2.1, paid]
    rfl
  have configAfter : settle.config.after = cfg₄ settle.config.after.rate 250000 := by
    refine kept.1.trans ?_
    rw [configNow, owed]
    rfl
  have epochAfter : settle.epoch.after = ep₄ := by
    rw [closed.1, epochNow, paid]
    rfl
  have configKept := survives settle ok (k := wConfig) kept.2.1.1 kept.2.1.2.1
  have epochKept := survives settle ok (k := wEpoch) closed.2.1.1 closed.2.1.2.1
  have configIs : IsRecord (settle.committed.acctOrEmpty wConfig) wPid Rec.Reward.size Rec.Reward.marker := by
    rw [configKept]
    exact kept.2.2.1
  have epochIs : IsRecord (settle.committed.acctOrEmpty wEpoch) wPid Rec.Epoch.size Rec.Epoch.marker := by
    rw [epochKept]
    exact closed.2.2
  have frame : ∀ k ∉ [wConfig, wEpoch, wTargetEscrow, wTargetMint],
      settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k out
    refine kept.2.2.2 k ?_
    rw [ite_eq_right some]
    exact out
  have burned := Percolator.Reward.Proofs.SettleEpoch.tokensAreBurned _ ok some
  have lives (k : Pubkey) (stays : (settle.after.acctOrEmpty k).lamports = (c.acctOrEmpty k).lamports)
      (before : (c.acctOrEmpty k).lamports ≠ 0) : settle.committed.acctOrEmpty k = settle.after.acctOrEmpty k :=
    (settle.after_survivor ok (by rw [stays]; exact before)).symm
  have escrowKept := lives wTargetEscrow burned.lamports.1 state.escrow_.lives
  have mintKept := lives wTargetMint burned.lamports.2 (by rw [mint]; exact mintFacts.1)
  have mintSize : (settle.committed.acctOrEmpty wTargetMint).data.size = (c.acctOrEmpty wTargetMint).data.size := by
    rw [mintKept]
    exact burned.mintBytes.2.1
  have mintOwner : (c.acctOrEmpty wTargetMint).owner ≠ wPid := by
    rw [mint, mintFacts.2.2.1]
    decide +kernel
  have escrowNow : Tok (settle.committed.acctOrEmpty wTargetEscrow) wTargetMint wAuthority 0 := by
    refine Tok.move settle ok state.escrow_ ?_ ?_
    · rw [escrowKept]
      exact burned.sourceByOwner state.escrow_.delegate
    · rw [escrowKept]
      have left := burned.left
      change (settle.after.acctOrEmpty wTargetEscrow).splAmount.toNat + settle.epoch.before.totalBids.toNat =
        (c.acctOrEmpty wTargetEscrow).splAmount.toNat at left
      rw [total, state.escrow_.amount_] at left
      change (settle.after.acctOrEmpty wTargetEscrow).splAmount.toNat + 500000 = 500000 at left
      omega
  have mine : ∀ k ∈ [wConfig, wEpoch, wTargetEscrow, wTargetMint],
      k ∈ ourKeys ∨ (c.acctOrEmpty k).owner ≠ wPid := by
    have spl : splTokenProgId ≠ wPid := by decide +kernel
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact .inl (by simp [ourKeys])
    · exact .inl (by simp [ourKeys])
    · exact .inr (state.escrow_.program ▸ spl)
    · exact .inr mintOwner
  obtain ⟨-, path, time, owns⟩ := advance settle state ok vault rfl rfl
    (fun _ listed => absurd listed List.not_mem_nil) [wConfig, wEpoch, wTargetEscrow, wTargetMint] frame mine
  have others : ∀ k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
      wReceipt, wReceipt2], settle.committed.acctOrEmpty k = c.acctOrEmpty k := by
    intro k listed
    have out : ∀ k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
        wReceipt, wReceipt2], k ∉ [wConfig, wEpoch, wTargetEscrow, wTargetMint] := by decide +kernel
    exact frame k (out k listed)
  have vaultNow := state.vault_.same (others abiWDestKey (by simp))
  have sourceNow := state.source_.same (others wSource (by simp))
  have quoteNow := state.quote_.same (others wBidderQuote (by simp))
  refine ⟨settle, rfl, rfl, reward, state.alone, isEpoch, open_, by rw [recordNow]; rfl, active, quoted, over, ok,
    settle.config.after.rate, ?_, frame⟩
  exact
    { path := path, time := time
      bump := by simpa only [cfg₄] using state.bump
      sized := sized_of configIs epochIs vaultNow escrowNow sourceNow quoteNow fun k listed => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl | rfl | rfl | rfl
        · exact mintSize.trans (state.sized _ (by simp [fixedKeys]))
        all_goals
          rw [others _ (by simp)]
          exact state.sized _ (by simp [fixedKeys])
      owns := owns
      notReward := by
        unfold IsReward
        rw [others wReceipt (by simp), others wReceipt2 (by simp)]
        exact state.notReward
      config := ⟨configIs, by rw [configKept]; exact configAfter⟩
      epoch := ⟨epochIs, by rw [epochKept]; exact epochAfter⟩
      vault_ := vaultNow, escrow_ := escrowNow, source_ := sourceNow, quote_ := quoteNow
      kept := fun k listed => by
        have inside : k ∈ [splTokenProgId, wBidder, wAuthority, abiWMintKey, abiWDestKey, wSource, wBidderQuote,
            wReceipt, wReceipt2] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed ⊢
          rcases listed with rfl | rfl <;> simp
        exact (others k inside).trans (state.kept k listed) }

end Percolator.Reward.Proofs.HistoryWitness
