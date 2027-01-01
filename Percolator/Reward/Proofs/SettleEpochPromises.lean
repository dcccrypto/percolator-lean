import Percolator.Reward.Proofs.SettleEpochRun
import Percolator.Reward.Proofs.SettleEpochWrites
import LeanSVM.Verify.MemBytesCore

/-!
# Percolator.Reward.Proofs.SettleEpochPromises

Op 3 `SettleEpoch`: proofs of the promises in `Audit/SettleEpoch.lean` that say what a successful call does.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SettleEpoch
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)
open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

private theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨pot, total, virt, _, pend, stop⟩ := r.fields
  have funded : ∀ i : Fin 6, ∀ spec : AccountSpec (Fin 6), spec.Sat x i → spec.owner.needsLamports = true →
      (d.c.acctOrEmpty (x.key i)).lamports ≠ 0 := fun i spec sat yes => by
    rw [← r.saw.acct]
    exact sat.lamports yes
  have writable : ∀ i : Fin 6, ∀ spec : AccountSpec (Fin 6), spec.Sat x i → spec.writable = true →
      metaIsWritable d.metas (x.key i) = true := fun i spec sat yes => (r.saw.writable i).symm.trans (sat.writable yes)
  have record : ∀ i : Fin 6, ∀ spec : AccountSpec (Fin 6), spec.Sat x i → spec.owner.needsLamports = true →
      (x.acct i).owner = d.pid → ∀ key, x.key i = key → ∀ (size : UInt64) (tag : UInt32),
      (x.acct i).data.size = size.toNat → byteArrayReadU32 (x.acct i).data 0 = tag →
      IsRecord (d.c.acctOrEmpty key) d.pid size tag := fun i spec sat yes own key named size tag sized tagged => by
    have held : x.acct i = d.c.acctOrEmpty key := by rw [r.saw.acct, named]
    exact ⟨named ▸ funded i spec sat yes, held ▸ own, held ▸ sized, held ▸ tagged⟩
  have cfg : (x.acct Settle.config).owner = d.pid := by simpa using (r.configSat.owner).trans r.saw.program
  have epoch : (x.acct Settle.epoch).owner = d.pid := by simpa using (r.epochSat.owner).trans r.saw.program
  have cfgSize : (x.acct Settle.config).data.size = Rec.Reward.size.toNat := by
    rw [r.configData]
    exact r.configAfter.2
  have epochSize : (x.acct Settle.epoch).data.size = Rec.Epoch.size.toNat := by
    rw [r.epochData]
    exact r.epochAfter.2
  have cfgTag : byteArrayReadU32 (x.acct Settle.config).data 0 = Rec.Reward.marker := r.configSat.tag 0 _ rfl
  have epochTag : byteArrayReadU32 (x.acct Settle.epoch).data 0 = Rec.Epoch.marker := r.epochSat.tag 0 _ rfl
  have token : d.token.key = splTokenProgId := r.named.token ▸ r.read.token
  have owed : d.config.before.pendingClaims.toNat + d.paid < 2 ^ 64 := by
    change (rewPending (d.cfgData d.c)).toNat + d.paid < 2 ^ 64
    rw [← pend, ← r.paid, ← r.priced.pending]
    exact b.pending.toNat_lt
  refine
    { count := r.six
      distinct := ?_
      writable := ⟨?_, ?_, ?_⟩
      config := ⟨record _ _ r.configSat rfl cfg _ r.named.config _ _ cfgSize cfgTag, ?_, ?_⟩
      epoch := ⟨record _ _ r.epochSat rfl epoch _ r.named.epoch _ _ epochSize epochTag, ?_, ?_, ?_⟩
      accounts := ⟨?_, ?_, token⟩
      escrow := ⟨?_, ?_, ?_⟩
      mintLive := fun some_ => ?_
      authority := ?_
      room := ⟨total ▸ virt ▸ r.priced.sum, owed⟩ }
  · have all : d.metas.take 6 = d.metas := List.take_of_length_le (Nat.le_of_eq r.six)
    unfold Attempt.Distinct
    rw [← all, show (d.metas.take 6).map TxAccMeta.key = List.ofFn x.key from r.saw.keys]
    exact r.distinct
  · change metaIsWritable d.metas d.config.key = true
    exact r.named.config ▸ writable _ _ r.configSat rfl
  · change metaIsWritable d.metas d.epoch.key = true
    exact r.named.epoch ▸ writable _ _ r.epochSat rfl
  · change metaIsWritable d.metas d.escrow.key = true
    exact r.named.escrow ▸ writable _ _ r.escrowSat rfl
  · change 0 < (byteArrayReadU64 (d.cfgData d.c) Rec.Reward.activeQuoteOff.toNat).toNat
    rw [← r.configData]
    exact UInt64.lt_iff_toNat_lt.mp r.read.open_
  · change rewActiveEpochAcc (d.cfgData d.c) = d.epoch.key
    rw [← r.configData, ← r.named.epoch]
    exact r.read.current.symm
  · change epCfg (d.epochData d.c) = d.config.key
    rw [← r.epochData, ← r.named.config]
    exact r.read.parent
  · change epSettled (d.epochData d.c) = 0
    rw [← r.epochData]
    exact r.read.unsettled
  · change (epEndSlot (d.epochData d.c)).toNat ≤ d.c.slot.toNat
    rw [← stop]
    exact r.priced.ended
  · change d.escrow.key = rewTargetEscrow (d.cfgData d.c)
    rw [← r.named.escrow, ← r.configData]
    exact r.read.escrow
  · change d.mint.key = rewTargetMint (d.cfgData d.c)
    rw [← r.named.mint, ← r.configData]
    exact r.read.mint
  · change (d.c.acctOrEmpty d.escrow.key).lamports ≠ 0
    exact r.named.escrow ▸ funded _ _ r.escrowSat rfl
  · change (d.c.acctOrEmpty d.escrow.key).owner = splTokenProgId
    have owner : (x.acct Settle.escrow).owner = x.key Settle.token := r.escrowSat.owner
    rw [← r.named.escrow, ← r.saw.acct, owner]
    exact r.read.token
  · change 165 ≤ (d.c.acctOrEmpty d.escrow.key).data.size
    have size := UInt64.le_iff_toNat_le.mp (r.escrowSat.minSize (by decide))
    rw [r.data, r.named.escrow] at size
    exact Nat.le_trans size (by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _)
  · change (d.c.acctOrEmpty d.mint.key).lamports ≠ 0
    rw [← r.named.mint, ← r.saw.acct]
    refine r.read.mintLive.resolve_left fun none => some_ ?_
    change epTotalBids (d.epochData d.c) = 0
    rw [← r.epochData]
    exact none
  · have valid := (Bool.and_eq_true_iff.mp r.address).2
    rw [← r.named.config, ← r.named.authority, ← r.saw.program]
    change _ = true
    have data : d.config.before.pdaBump =
        byteArrayRead (x.acct Settle.config).data Rec.Reward.pdaBumpOff.toNat := by
      rw [r.configData]
      rfl
    rw [data]
    exact valid

theorem onlyIf : OnlyIf := allowed

/-- The config and the epoch keep their lamports, so the end of the transaction leaves them as the instruction did. -/
private theorem survive (d : Call) (ok : d.ok) :
    d.after.acctOrEmpty d.config.key = d.committed.acctOrEmpty d.config.key ∧
    d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := by
  have A := allowed d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  have cfgKept := r.keptAll r.configSat rfl (List.mem_cons_self ..) (by decide)
  have epKept := r.keptAll r.epochSat rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.config] at cfgKept
  rw [r.named.epoch] at epKept
  refine ⟨d.after_acct ok (.inl ?_), d.after_acct ok (.inl ?_)⟩
  · rw [cfgKept]
    exact A.config.1.1
  · rw [epKept]
    exact A.epoch.1.1

private theorem configRead (d : Call) (ok : d.ok) :
    d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
  congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) (survive d ok).1

private theorem epochRead (d : Call) (ok : d.ok) :
    d.epoch.after = Rec.Epoch.readBytes (d.epochData d.committed) :=
  congrArg (fun a : ChainAcct => Rec.Epoch.readBytes a.data) (survive d ok).2

/-- The four numbers of the config and the one of the epoch that the program computes. -/
private theorem numbers (d : Call) (ok : d.ok) : ∃ x a b, Ran d x a b ∧
    rewRate (d.cfgData d.committed) = b.rate ∧ rewActiveQuote (d.cfgData d.committed) = 0 ∧
    rewPending (d.cfgData d.committed) = b.pending ∧
    epQuotePaid (d.epochData d.committed) = b.paid := by
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  obtain ⟨epAfter, epSize⟩ := r.epochAfter
  have cfg := config_word _ cfgSize b
  refine ⟨x, a, b, r, ?_, ?_, ?_, ?_⟩
  · rw [cfgAfter]
    exact cfg (312, b.rate) (by simp [configWords])
  · rw [cfgAfter]
    exact cfg (328, 0) (by simp [configWords])
  · rw [cfgAfter]
    exact cfg (344, b.pending) (by simp [configWords])
  · rw [epAfter]
    exact epoch_word _ epSize b (72, b.paid) (by simp [epochWords])

theorem potIsShared : PotIsShared := by
  intro d ok
  have cfg := configRead d ok
  have ep := epochRead d ok
  obtain ⟨x, a, b, r, _, _, owed, paid⟩ := numbers d ok
  obtain ⟨pot, _, _, _, pend, _⟩ := r.fields
  rw [cfg, ep]
  change (epQuotePaid (d.epochData d.committed)).toNat = d.paid ∧
    (rewPending (d.cfgData d.committed)).toNat = (rewPending (d.cfgData d.c)).toNat + d.paid ∧
    d.paid ≤ d.epoch.before.pot.toNat
  refine ⟨?_, ?_, ?_⟩
  · rw [paid, r.paid]
  · rw [owed, r.priced.pending, r.paid, pend]
  · rw [← r.paid, ← pot]
    exact r.priced.share

theorem burnsTheBids : BurnsTheBids := by
  intro d ok
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, total, _⟩ := r.fields
  have called := r.called
  rw [total] at called
  split
  · next none =>
    simp only [none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Handler.Called] at called
    exact called
  · next some_ =>
    have some' : (d.epoch.before.totalBids != 0) = true := bne_iff_ne.mpr some_
    simp only [some', ↓reduceIte, Handler.Called] at called
    obtain ⟨made, is, shape⟩ := called
    refine ⟨made, is, ?_⟩
    have program : x.key burnCall.progSlot = d.token.key := r.named.token
    have entries : Handler.calledWith x burnCall a d.c.slot b =
        [(d.escrow.key, true, false), (d.mint.key, true, false), (d.authority.key, false, true)] := by
      rw [← r.named.escrow, ← r.named.mint, ← r.named.authority]
      rfl
    have data : (burnCall.data a d.c.slot b).toBytes = 8 :: u64ToLeBytes d.epoch.before.totalBids := total ▸ rfl
    rw [program, entries, data] at shape
    exact shape

theorem tokensAreBurned : TokensAreBurned := by
  intro d ok some_
  have A := allowed d ok
  have mintLive := A.mintLive some_
  obtain ⟨x, a, b, r⟩ := ran d ok
  obtain ⟨_, total, _⟩ := r.fields
  obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := r.took (by
    rw [total]
    exact bne_iff_ne.mpr some_)
  have program : x.key burnCall.progSlot = splTokenProgId := r.read.token
  have entries : ((burnCall.entries a d.c.slot b).list.map fun e => (x.key e.1, e.2)) =
      SplBurn.accounts d.escrow.key d.mint.key d.authority.key := by
    rw [← r.named.escrow, ← r.named.mint, ← r.named.authority]
    rfl
  have data : (burnCall.data a d.c.slot b).toBytes = SplBurn.data d.epoch.before.totalBids := total ▸ rfl
  rw [program, entries, data] at presents
  rw [program, entries] at answered
  have op : mem inv.dataPtr ∈ modelledTokenOps := by
    obtain ⟨_, _, _, shown⟩ := SplBurn.shown presents
    rw [shown.op]
    decide
  rw [d.policy.token_call presents.program op] at accepted
  have apart : ∀ i j : Fin 6, i ≠ j → x.key i ≠ x.key j := fun i j ne same => ne (r.injective same)
  have burned := SplBurn.burned presents
    (by
      rw [← r.named.escrow, ← r.named.mint]
      exact apart _ _ (by decide))
    (by
      rw [← r.named.mint, ← r.named.authority]
      exact apart _ _ (by decide)) accepted answered
  have untouched : ∀ i : Fin 6, i ≠ Settle.config → i ≠ Settle.epoch →
      c₁.acctOrEmpty (x.key i) = d.c.acctOrEmpty (x.key i) := fun i one two => by
    refine wrote.others _ ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨apart _ _ one, apart _ _ two⟩
  have escrow : c₁.acctOrEmpty d.escrow.key = d.c.acctOrEmpty d.escrow.key :=
    r.named.escrow ▸ untouched _ (by decide) (by decide)
  have mint : c₁.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key :=
    r.named.mint ▸ untouched _ (by decide) (by decide)
  obtain ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept, byOwner, mintBytes, lamports⟩ := burned
  unfold IsTokenAccount at source
  rw [escrow] at source allowed left sourceBytes sourceKept byOwner lamports
  rw [mint] at mintAccount supply mintBytes lamports
  have escrowAfter : d.after.acctOrEmpty d.escrow.key = d.committed.acctOrEmpty d.escrow.key :=
    d.after_acct ok (.inl (by
      rw [lamports.1]
      exact A.escrow.1))
  have mintAfter : d.after.acctOrEmpty d.mint.key = d.committed.acctOrEmpty d.mint.key :=
    d.after_acct ok (.inl (by
      rw [lamports.2]
      exact mintLive))
  rw [← escrowAfter] at left sourceBytes sourceKept byOwner lamports
  rw [← mintAfter] at supply mintBytes lamports
  exact ⟨source, mintAccount, allowed, left, supply, sourceBytes, sourceKept, byOwner, mintBytes, lamports⟩

theorem settlesTheEpoch : SettlesTheEpoch := by
  intro d ok
  have A := allowed d ok
  have read := epochRead d ok
  have held := (survive d ok).2
  obtain ⟨x, a, b, r, _, _, _, paid⟩ := numbers d ok
  obtain ⟨epAfter, epSize⟩ := r.epochAfter
  have epKept := r.keptAll r.epochSat rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by decide)
  rw [r.named.epoch] at epKept
  have first : epochWords b = (0, Rec.Epoch.marker.toUInt64 + 0x100000000) :: [(72, b.paid)] := rfl
  have step : ∀ (data : ByteArray) (off v : UInt64) (rest : Contract.Words),
      patched data ((off, v) :: rest) = patched (patch data off.toNat (u64ToLeBytes v)) rest := fun _ _ _ _ => rfl
  have zeroOff : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
  have flag : ∀ i, 4 ≤ i → i < 8 →
      byteArrayRead (d.epochData d.committed) i = if i = 4 then 1 else 0 := fun i low high => by
    have bytes : ∀ i, 4 ≤ i → i < 8 →
        (u64ToLeBytes (Rec.Epoch.marker.toUInt64 + 0x100000000))[i]? = some (if i = 4 then 1 else 0) := by
      intro i low high
      match i, low, high with
      | 4, _, _ => decide
      | 5, _, _ => decide
      | 6, _, _ => decide
      | 7, _, _ => decide
    rw [epAfter, first, step, zeroOff, byte_patched_outside]
    · have inside : i < (d.epochData d.c).size := by omega
      rw [patch_byte inside, ite_eq_left (Nat.zero_le i), Nat.sub_zero, bytes i low high]
      rfl
    · intro w listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      subst listed
      left
      change i < 72
      omega
  have outside : ∀ {o w : Nat}, 8 ≤ o → o + w ≤ 72 ∨ 80 ≤ o → ∀ i < w,
      byteArrayRead (d.epochData d.committed) (o + i) = byteArrayRead (d.epochData d.c) (o + i) :=
      fun {o w} low out i lt => by
    rw [epAfter, byte_patched_outside]
    intro word listed
    simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    all_goals
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  have word := epoch_word _ epSize b (0, Rec.Epoch.marker.toUInt64 + 0x100000000) (List.mem_cons_self ..)
  have magic : byteArrayReadU32 (d.epochData d.committed) 0 = Rec.Epoch.marker := by
    have word' : byteArrayReadU64 (patched (d.epochData d.c) (epochWords b)) 0 =
        Rec.Epoch.marker.toUInt64 + 0x100000000 := by
      simpa only [zeroOff] using word
    rw [epAfter, byteArrayReadU32_eq_u64_toUInt32, word']
    decide
  have new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := held
  have size : (d.epochData d.committed).size = (d.epochData d.c).size := by rw [epAfter, patched_size]
  refine ⟨?_, ⟨A.epoch.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [read]
    unfold Rec.Epoch.readBytes
    rw [Rec.Epoch.mk.injEq]
    refine ⟨flag 4 (by omega) (by omega), flag 5 (by omega) (by omega), ?_,
      MemBytes.byteArrayReadPubkey_congr (outside (by decide) (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide)), ?_,
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide) (by decide))⟩
    · change (byteArrayRead (d.epochData d.committed) 6).toUInt16 |||
        ((byteArrayRead (d.epochData d.committed) 7).toUInt16 <<< 8) = 0
      rw [flag 6 (by omega) (by omega), flag 7 (by omega) (by omega)]
      rfl
    · change epQuotePaid (d.epochData d.committed) = UInt64.ofNat d.paid
      rw [paid, ← r.paid, UInt64.ofNat_toNat]
  · rw [new, epKept]
    rfl
  · rw [new]
    exact size
  · rw [new, epKept]
    exact A.epoch.1.1
  · rw [new, epKept]
    exact A.epoch.1.2.1
  · rw [new]
    exact size.trans A.epoch.1.2.2.1
  · rw [new]
    exact magic

theorem setsTheNextRate : SetsTheNextRate := by
  intro d ok
  have cfg := configRead d ok
  obtain ⟨x, a, b, r, stored, _⟩ := numbers d ok
  obtain ⟨pot, total, virt, rate, _⟩ := r.fields
  have lowest : a.minRate = rewMinRate (d.cfgData d.c) := by
    rw [r.read.read]
    dsimp only
    rw [r.configData]
  have value : b.rate.toNat = d.newRate := by
    rw [rate_ok r.priced.rate, pot, total, virt, rate, lowest]
    rfl
  rw [cfg]
  refine ⟨?_, fun low high => ?_⟩
  · change (rewRate (d.cfgData d.committed)).toNat = d.newRate
    rw [stored, value]
  · have most : MAX_RATE_E6.toNat = 1000000000000 := by decide
    unfold Call.newRate
    simp only [Nat.min_def, Nat.max_def]
    simp only [most] at low high ⊢
    repeat' split
    all_goals omega

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  have A := allowed d ok
  have cfg := configRead d ok
  have held := (survive d ok).1
  obtain ⟨x, a, b, r, _, closed, _⟩ := numbers d ok
  obtain ⟨_, total, _⟩ := r.fields
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have cfgKept := r.keptAll r.configSat rfl (List.mem_cons_self ..) (by decide)
  rw [r.named.config] at cfgKept
  have outside : ∀ {o w : Nat}, o + w ≤ 312 ∨ (320 ≤ o ∧ o + w ≤ 328) ∨ (336 ≤ o ∧ o + w ≤ 344) ∨ 352 ≤ o →
      ∀ i < w,
      byteArrayRead (d.cfgData d.committed) (o + i) = byteArrayRead (d.cfgData d.c) (o + i) := fun {o w} out i lt => by
    rw [cfgAfter, byte_patched_outside]
    intro word listed
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    all_goals
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  have new : d.config.new = d.committed.acctOrEmpty d.config.key := held
  have size : (d.cfgData d.committed).size = (d.cfgData d.c).size := by rw [cfgAfter, patched_size]
  refine ⟨?_, ⟨A.config.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun k out => ?_⟩
  · rw [cfg]
    unfold Rec.Reward.readBytes
    rw [Rec.Reward.mk.injEq]
    refine ⟨outside (o := 4) (w := 1) (by omega) 0 (by omega),
      outside (o := 5) (w := 1) (by omega) 0 (by omega),
      outside (o := 6) (w := 1) (by omega) 0 (by omega),
      outside (o := 7) (w := 1) (by omega) 0 (by omega),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadPubkey_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      rfl,
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      ?_,
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      rfl,
      MemBytes.byteArrayReadU64_congr (outside (by decide)),
      MemBytes.byteArrayReadU64_congr (outside (by decide))⟩
    exact closed
  · rw [new, cfgKept]
    rfl
  · rw [new]
    exact size
  · rw [new, cfgKept]
    exact A.config.1.1
  · rw [new, cfgKept]
    exact A.config.1.2.1
  · rw [new]
    exact size.trans A.config.1.2.2.1
  · rw [new]
    exact (MemBytes.byteArrayReadU32_congr (outside (o := 0) (w := 4) (by omega))).trans A.config.1.2.2.2
  · simp only [List.cons_append, List.nil_append, List.mem_cons, not_or] at out
    obtain ⟨notConfig, notEpoch, notPaid⟩ := out
    refine r.wrote.others k ?_ ?_
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or, r.named.config,
        r.named.epoch]
      exact ⟨notConfig, notEpoch⟩
    · rw [r.passed, total]
      split
      · next yes =>
        rw [ite_eq_right (bne_iff_ne.mp yes)] at notPaid
        rw [r.named.escrow, r.named.mint]
        exact notPaid
      · exact List.not_mem_nil

end Percolator.Reward.Proofs.SettleEpoch
