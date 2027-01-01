import LeanSVM.Verify.MemBytesCore
import Percolator.Reward.Proofs.StartEpochRun
import Percolator.Reward.Proofs.SubmitBidWrites

/-!
# Percolator.Reward.Proofs.StartEpochPromises

Op 1 `StartEpoch`: proofs of the promises in `Audit/StartEpoch.lean`, but that an allowed one succeeds.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.StartEpoch

open Percolator.Reward.Proofs.Scalar (ofNat_eq_iff)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.StartEpoch
open Percolator.Reward.Proofs.Market (Live)
open Percolator.Reward.Proofs.SubmitBid (patched afterWrites_eq patched_size byte_patched_outside word_patched)

variable {d : Call} {a : StartRead} {b : StartPlan}

theorem configData (d : Call) : (d.inputs.acct Start.config).data = d.cfgData d.c := by
  rw [acct_eq]
  rfl

theorem marketData (d : Call) : (d.inputs.acct Start.market).data = d.marketData := by
  rw [acct_eq]
  rfl

theorem vaultData (d : Call) : (d.inputs.acct Start.quoteVault).data = d.vaultData := by
  rw [acct_eq]
  rfl

theorem epochData (d : Call) : (d.inputs.acct Start.epoch).data = d.epochData d.c := by
  rw [acct_eq]
  rfl

theorem live_iff (d : Call) : Live Start.config Start.market Start.authority d.inputs ↔ d.live := by
  have owner : (d.inputs.acct Start.market).owner = d.market.old.owner := by
    rw [acct_eq]
    rfl
  unfold Live Call.live
  rw [owner, marketData, configData]
  exact Iff.rfl

theorem Ran.over (r : Ran d a b) : a.over = true ↔ d.over := by
  unfold Call.over
  rw [r.read.over, marketData, live_iff]
  exact Iff.rfl

theorem Ran.minBatch (r : Ran d a b) : a.minBatch = rewMinBatch (d.cfgData d.c) := by
  rw [r.read.minBatch, configData]

theorem Ran.rate (r : Ran d a b) : a.rate = rewRate (d.cfgData d.c) := by
  rw [r.read.rate, configData]

theorem Ran.held (r : Ran d a b) : a.held.toNat = d.quoteVault.old.splAmount.toNat := by
  rw [r.read.held, vaultData]
  rfl

theorem Ran.pending (r : Ran d a b) : a.pending.toNat = d.config.before.pendingClaims.toNat := by
  rw [r.read.pending, configData]
  rfl

theorem Ran.total (r : Ran d a b) : a.held.toNat - a.pending.toNat = d.total := by
  unfold Call.total
  rw [r.held, r.pending]

theorem Ran.dry (r : Ran d a b) : (a.over = true ∧ (a.held.toNat - a.pending.toNat < a.minBatch.toNat ∨
    a.held.toNat - a.pending.toNat = 1)) ↔ d.dust := by
  unfold Call.dust
  rw [r.over, r.total, r.minBatch]
  exact Iff.rfl

theorem Ran.pot (r : Ran d a b) : b.pot.toNat = d.pot := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.pot, r.total, r.rate]
  unfold Call.pot
  simp only [dry]
  rfl

theorem Ran.virtBids (r : Ran d a b) : b.virtBids.toNat = d.virtBids := by
  have dry := r.dry
  rw [r.total] at dry
  rw [r.priced.virt, r.total, r.pot, r.rate]
  unfold Call.virtBids
  simp only [dry]
  rfl

theorem Ran.configSat (r : Ran d a b) : AccountSpec.Sat d.inputs Start.config
    ((startEpoch (startAuthority.gate.signer d.inputs) d.c.slot).specs[0]'(Nat.zero_lt_succ _)).2 :=
  r.sat _ (List.mem_cons_self ..)

theorem Ran.epochSat (r : Ran d a b) : AccountSpec.Sat d.inputs Start.epoch
    ((startEpoch (startAuthority.gate.signer d.inputs) d.c.slot).specs[1]'(Nat.succ_lt_succ (Nat.zero_lt_succ _))).2 :=
  r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem Ran.vaultSat (r : Ran d a b) : AccountSpec.Sat d.inputs Start.quoteVault
    ((startEpoch (startAuthority.gate.signer d.inputs) d.c.slot).specs[2]'(Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))).2 :=
  r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem sized (d : Call) (i : Fin 6) (k : Pubkey) (named : d.inputs.key i = k) (n : UInt64)
    (exact_ : UInt64.ofNat (d.inputs.acct i).data.size = n) : (d.c.acctOrEmpty k).data.size = n.toNat := by
  rw [← named, ← acct_eq]
  exact (ofNat_eq_iff (small d i)).mp exact_

theorem apart_keys (r : Ran d a b) : d.epoch.key ≠ d.config.key :=
  (d.apart_of_distinct r.count r.distinct (i := 0) (j := 1) (by decide)).symm

/-- What a successful run says about the accounts it was given. -/
theorem accountsChecked (d : Call) (ok : d.ok) :
  let cfg := d.cfgData d.c
  (d.c.acctOrEmpty d.config.key).owner = d.pid ∧ cfg.size = Rec.Reward.size.toNat ∧ rewMagic cfg = MAGIC_REWARD ∧
  rewActiveQuote cfg = 0 ∧ d.epoch.key ≠ d.config.key ∧
  (d.c.acctOrEmpty d.epoch.key).owner = d.pid ∧ (d.epochData d.c).size = Rec.Epoch.size.toNat ∧
  epMagic (d.epochData d.c) = 0 ∧
  d.market.key = rewMarket cfg ∧ d.quoteVault.key = rewQuoteVault cfg ∧ d.token.key = splTokenProgId ∧
  (d.c.acctOrEmpty d.quoteVault.key).owner = splTokenProgId := by
  obtain ⟨a, b, r⟩ := ran d ok
  have cfg : (d.inputs.acct Start.config).owner = d.pid := by
    simpa using (r.configSat.owner).trans (saw d).program
  have epoch : (d.inputs.acct Start.epoch).owner = d.pid := by
    simpa using (r.epochSat.owner).trans (saw d).program
  have vault : (d.inputs.acct Start.quoteVault).owner = d.inputs.key Start.token := r.vaultSat.owner
  refine ⟨?_, ?_, ?_, ?_, apart_keys r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show d.config.key = d.inputs.key Start.config from (key_eq d 0).symm, ← acct_eq]
    exact cfg
  · exact sized d _ _ (key_eq d 0) Rec.Reward.size (r.configSat.exactSize _ rfl)
  · rw [← configData]
    exact r.configSat.tag _ _ rfl
  · rw [← configData]
    exact r.read.active
  · rw [show d.epoch.key = d.inputs.key Start.epoch from (key_eq d 1).symm, ← acct_eq]
    exact epoch
  · exact sized d _ _ (key_eq d 1) Rec.Epoch.size (r.epochSat.exactSize _ rfl)
  · rw [← epochData]
    exact r.epochSat.tag _ _ rfl
  · rw [← configData, show d.market.key = d.inputs.key Start.market from (key_eq d 2).symm]
    exact r.read.market
  · rw [← configData, show d.quoteVault.key = d.inputs.key Start.quoteVault from (key_eq d 4).symm]
    exact r.read.quoteVault
  · rw [show d.token.key = d.inputs.key Start.token from (key_eq d 5).symm]
    exact r.read.token
  · rw [show d.quoteVault.key = d.inputs.key Start.quoteVault from (key_eq d 4).symm, ← acct_eq, vault]
    exact r.read.token

/-- Bytes of the config that `StartEpoch` may change: the current epoch, its number and its pot. -/
def cfgBytes (i : Nat) : Prop := (264 ≤ i ∧ i < 296) ∨ (320 ≤ i ∧ i < 336)

def configWords (a : StartRead) (b : StartPlan) : Contract.Words :=
  [(264, a.epochKey.w0), (272, a.epochKey.w1), (280, a.epochKey.w2), (288, a.epochKey.w3), (320, b.epochId),
    (328, b.pot)]

def epochWords (a : StartRead) (slot : UInt64) (b : StartPlan) : Contract.Words :=
  [(0, MAGIC_EPOCH.toUInt64), (8, a.configKey.w0), (16, a.configKey.w1), (24, a.configKey.w2),
    (32, a.configKey.w3), (40, b.epochId), (48, b.pot), (56, b.virtBids), (64, 0), (72, 0), (80, slot),
    (88, b.endSlot)]

/-- A written record of the program: the same account, with the words in its data. -/
theorem Ran.written (r : Ran d a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat d.inputs i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (d.inputs.key i, words) ∈ [(d.config.key, (startConfigWrites a b).words),
      (d.epoch.key, (startEpochWrites a d.c.slot b).words)]) :
    ∃ old, d.c.accts (d.inputs.key i) = some old ∧ d.c.acctOrEmpty (d.inputs.key i) = old ∧
      d.committed.accts (d.inputs.key i) = some { old with data := patched old.data words } := by
  obtain ⟨old, found, same, _, _⟩ := (saw d).account sat program
  have after := r.wrote.written _ listed old found
  rw [afterWrites_eq] at after
  exact ⟨old, found, ((saw d).acct i).symm.trans same, after⟩

theorem Ran.configAfter (r : Ran d a b) :
    d.cfgData d.committed = patched (d.cfgData d.c) (configWords a b) ∧ (d.cfgData d.c).size = 368 := by
  have words : (startConfigWrites a b).words = configWords a b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.configSat rfl
    (by
      rw [words, show d.inputs.key Start.config = d.config.key from key_eq d 0]
      exact List.mem_cons_self ..)
  rw [show d.inputs.key Start.config = d.config.key from key_eq d 0] at before after
  have now : d.cfgData d.committed = patched old.data (configWords a b) := by
    unfold Call.cfgData Chain.acctOrEmpty
    rw [after]
  refine ⟨by rw [now, ← before]; rfl, ?_⟩
  exact sized d _ _ (key_eq d 0) Rec.Reward.size (r.configSat.exactSize _ rfl)

theorem Ran.epochAfter (r : Ran d a b) : ∃ old : ByteArray, old.size = 96 ∧
    d.epochData d.committed = patched old (epochWords a d.c.slot b) := by
  have words : (startEpochWrites a d.c.slot b).words = epochWords a d.c.slot b := rfl
  obtain ⟨old, _, before, after⟩ := r.written r.epochSat rfl
    (by
      rw [words, show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have size := sized d _ _ (key_eq d 1) Rec.Epoch.size (r.epochSat.exactSize _ rfl)
  rw [show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1] at before after
  refine ⟨old.data, ?_, ?_⟩
  · rw [← before]
    exact size
  · unfold Call.epochData Chain.acctOrEmpty
    rw [after]

theorem config_word (data : ByteArray) (size : data.size = 368) (a : StartRead) (b : StartPlan) :
    ∀ word ∈ configWords a b, byteArrayReadU64 (patched data (configWords a b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [configWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem epoch_word (data : ByteArray) (size : data.size = 96) (a : StartRead) (slot : UInt64) (b : StartPlan) :
    ∀ word ∈ epochWords a slot b,
      byteArrayReadU64 (patched data (epochWords a slot b)) word.1.toNat = word.2 := by
  refine word_patched data _ ?_ fun word listed => ?_
  · simp only [epochWords, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, UInt64.toNat_ofNat]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, fun _ h => h.elim, List.Pairwise.nil⟩
  · simp only [epochWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rw [size]
      dsimp only
      decide

theorem potChecked (d : Call) (ok : d.ok) :
  0 < d.total ∧ ((rewMinBatch (d.cfgData d.c)).toNat ≤ d.total ∨ d.over) ∧ 0 < d.pot ∧ d.pot ≤ d.total ∧
  d.config.before.pendingClaims.toNat ≤ d.quoteVault.old.splAmount.toNat ∧
  (rewActiveQuote (d.cfgData d.committed)).toNat = d.pot := by
  obtain ⟨a, b, r⟩ := ran d ok
  obtain ⟨after, size⟩ := r.configAfter
  have word := config_word _ size a b
  have quote : rewActiveQuote (d.cfgData d.committed) = b.pot := by
    rw [after]
    exact word (328, b.pot) (by simp [configWords])
  refine ⟨r.total ▸ r.priced.enough.1, ?_, r.pot ▸ r.priced.positive, ?_, ?_, ?_⟩
  · have enough := r.priced.enough.2
    rw [r.total, r.minBatch] at enough
    exact enough.imp id r.over.mp
  · rw [← r.pot, ← r.total]
    exact r.priced.less
  · rw [← r.held, ← r.pending]
    exact r.priced.covered
  · rw [quote, r.pot]

theorem epochWritten (d : Call) (ok : d.ok) :
  let e := d.epochData d.committed
  let cfg := d.cfgData d.c
  e.size = Rec.Epoch.size.toNat ∧ epMagic e = MAGIC_EPOCH ∧ (∀ i, 4 ≤ i → i < 8 → byteArrayRead e i = 0) ∧
  epCfg e = d.config.key ∧ (epEpochId e).toNat = (rewActiveEpochId cfg).toNat + 1 ∧
  (epQuotePot e).toNat = d.pot ∧ (epVirtBids e).toNat = d.virtBids ∧ d.virtBids ≤ MAX_VIRT_BIDS.toNat ∧
  epTotalBids e = 0 ∧ epQuotePaid e = 0 ∧ epStartSlot e = d.c.slot ∧
  (epEndSlot e).toNat = d.c.slot.toNat + (rewEpochSlots cfg).toNat ∧ rewActiveEpochAcc (d.cfgData d.committed) = d.epoch.key ∧ rewActiveEpochId (d.cfgData d.committed) = epEpochId e := by
  obtain ⟨a, b, r⟩ := ran d ok
  obtain ⟨old, size, now⟩ := r.epochAfter
  have word := epoch_word old size a d.c.slot b
  obtain ⟨cfgAfter, cfgSize⟩ := r.configAfter
  have cfgWord := config_word _ cfgSize a b
  have at_ : ∀ (off v : UInt64), (off, v) ∈ epochWords a d.c.slot b →
      byteArrayReadU64 (d.epochData d.committed) off.toNat = v := fun off v listed => by
    rw [now]
    exact word (off, v) listed
  have cfgAt : ∀ (off v : UInt64), (off, v) ∈ configWords a b →
      byteArrayReadU64 (d.cfgData d.committed) off.toNat = v := fun off v listed => by
    rw [cfgAfter]
    exact cfgWord (off, v) listed
  have id : epEpochId (d.epochData d.committed) = b.epochId := at_ 40 _ (by simp [epochWords])
  have pot : epQuotePot (d.epochData d.committed) = b.pot := at_ 48 _ (by simp [epochWords])
  have virt : epVirtBids (d.epochData d.committed) = b.virtBids := at_ 56 _ (by simp [epochWords])
  have cfgKey : a.configKey = d.config.key := r.read.configKey.trans (key_eq d 0)
  have epochKey : a.epochKey = d.epoch.key := r.read.epochKey.trans (key_eq d 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, at_ 64 _ (by simp [epochWords]), at_ 72 _ (by simp [epochWords]),
    at_ 80 _ (by simp [epochWords]), ?_, ?_, ?_⟩
  · rw [now, patched_size]
    exact size
  · refine (byteArrayReadU32_eq_u64_toUInt32 _ _).trans ((congrArg UInt64.toUInt32
      (at_ 0 MAGIC_EPOCH.toUInt64 (List.mem_cons_self ..))).trans ?_)
    rfl
  · intro i low high
    have split : epochWords a d.c.slot b = (0, MAGIC_EPOCH.toUInt64) :: (epochWords a d.c.slot b).tail := rfl
    have zeroOff : (0 : UInt64).toNat = 0 := UInt64.toNat_zero
    have step : ∀ (data : ByteArray) (off v : UInt64) (rest : Contract.Words),
        patched data ((off, v) :: rest) = patched (patch data off.toNat (u64ToLeBytes v)) rest := fun _ _ _ _ => rfl
    rw [now, split, step, zeroOff, byte_patched_outside]
    · have zero : (u64ToLeBytes MAGIC_EPOCH.toUInt64)[i - 0]? = some 0 := by
        have : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl
        all_goals decide
      rw [patch_byte (by omega), ite_eq_left (Nat.zero_le _), zero]
      rfl
    · intro w listed
      simp only [epochWords, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        left
        dsimp only
        exact Nat.lt_of_lt_of_le high (by decide)
  · have key : byteArrayReadPubkey (d.epochData d.committed) 8 = a.configKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.epochData d.committed) 8 = a.configKey.w0 from at_ 8 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 8) = a.configKey.w1 from at_ 16 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 16) = a.configKey.w2 from at_ 24 _ (by simp [epochWords]),
        show byteArrayReadU64 (d.epochData d.committed) (8 + 24) = a.configKey.w3 from at_ 32 _ (by simp [epochWords])]
    exact key.trans cfgKey
  · rw [id, r.priced.epochId, r.read.previous, configData]
  · rw [pot, r.pot]
  · rw [virt, r.virtBids]
  · exact r.virtBids ▸ r.priced.virtSmall
  · rw [show epEndSlot (d.epochData d.committed) = b.endSlot from at_ 88 _ (by simp [epochWords]), r.priced.endSlot,
      r.read.slots, configData]
  · have key : byteArrayReadPubkey (d.cfgData d.committed) 264 = a.epochKey := by
      unfold byteArrayReadPubkey
      rw [show byteArrayReadU64 (d.cfgData d.committed) 264 = a.epochKey.w0 from cfgAt 264 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (264 + 8) = a.epochKey.w1 from
          cfgAt 272 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (264 + 16) = a.epochKey.w2 from
          cfgAt 280 _ (by simp [configWords]),
        show byteArrayReadU64 (d.cfgData d.committed) (264 + 24) = a.epochKey.w3 from
          cfgAt 288 _ (by simp [configWords])]
    exact key.trans epochKey
  · rw [id]
    exact cfgAt 320 _ (by simp [configWords])

/-- A written record keeps its lamports, owner and size. -/
theorem Ran.kept (r : Ran d a b) {i : Fin 6} {spec : AccountSpec (Fin 6)} (sat : spec.Sat d.inputs i)
    (program : spec.owner = .program) {words : Contract.Words}
    (listed : (d.inputs.key i, words) ∈ [(d.config.key, (startConfigWrites a b).words),
      (d.epoch.key, (startEpochWrites a d.c.slot b).words)]) :
    d.committed.acctOrEmpty (d.inputs.key i) =
        { d.c.acctOrEmpty (d.inputs.key i) with data := (d.committed.acctOrEmpty (d.inputs.key i)).data } ∧
      (d.committed.acctOrEmpty (d.inputs.key i)).data.size = (d.c.acctOrEmpty (d.inputs.key i)).data.size := by
  obtain ⟨old, _, before, after⟩ := r.written sat program listed
  have now : d.committed.acctOrEmpty (d.inputs.key i) = { old with data := patched old.data words } := by
    unfold Chain.acctOrEmpty
    rw [after]
  rw [now, before]
  exact ⟨rfl, patched_size ..⟩

/-- What the run left as it was. -/
theorem framed (d : Call) (ok : d.ok) :
  (∀ i, ¬ cfgBytes i → byteArrayRead (d.cfgData d.committed) i = byteArrayRead (d.cfgData d.c) i) ∧
  d.committed.acctOrEmpty d.config.key = { d.c.acctOrEmpty d.config.key with data := d.cfgData d.committed } ∧
  d.committed.acctOrEmpty d.epoch.key = { d.c.acctOrEmpty d.epoch.key with data := d.epochData d.committed } ∧
  (d.cfgData d.committed).size = (d.cfgData d.c).size ∧ (d.epochData d.committed).size = (d.epochData d.c).size ∧
  ∀ k, k ≠ d.config.key → k ≠ d.epoch.key → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
  obtain ⟨a, b, r⟩ := ran d ok
  obtain ⟨cfgAfter, _⟩ := r.configAfter
  have config := r.kept r.configSat rfl (by
    rw [show d.inputs.key Start.config = d.config.key from key_eq d 0]
    exact List.mem_cons_self ..)
  have epoch := r.kept r.epochSat rfl (by
    rw [show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [show d.inputs.key Start.config = d.config.key from key_eq d 0] at config
  rw [show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1] at epoch
  refine ⟨fun i out => ?_, config.1, epoch.1, config.2, epoch.2, fun k notConfig notEpoch => ?_⟩
  · rw [cfgAfter, byte_patched_outside]
    intro w listed
    unfold cfgBytes at out
    simp only [configWords, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [UInt64.toNat_ofNat]
      simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · refine r.wrote.others k ?_
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notConfig, notEpoch⟩

theorem allowed (d : Call) (ok : d.ok) : d.Allowed := by
  obtain ⟨own, cfgSize, magic, idle, _, epochOwner, epochSize, blank, market, vault, token, vaultProgram⟩ :=
    accountsChecked d ok
  have pot := potChecked d ok
  obtain ⟨a, b, r⟩ := ran d ok
  have writable : ∀ i : Fin 6, ∀ spec : AccountSpec (Fin 6), spec.Sat d.inputs i → spec.writable = true →
      metaIsWritable d.metas (d.inputs.key i) = true := fun i spec sat yes =>
    ((saw d).writable i).symm.trans (sat.writable yes)
  have funded : ∀ i : Fin 6, ∀ spec : AccountSpec (Fin 6), spec.Sat d.inputs i → spec.owner.needsLamports = true →
      ∀ key, d.inputs.key i = key → (d.c.acctOrEmpty key).lamports ≠ 0 := fun i spec sat yes key named => by
    rw [← named, ← acct_eq]
    exact sat.lamports yes
  have slot : d.c.slot.toNat + d.config.before.epochSlots.toNat < 2 ^ 64 := by
    change d.c.slot.toNat + (rewEpochSlots (d.cfgData d.c)).toNat < 2 ^ 64
    rw [← configData, ← r.read.slots, ← r.priced.endSlot]
    exact b.endSlot.toNat_lt
  have number : d.config.before.activeEpochId.toNat + 1 < 2 ^ 64 := by
    change (rewActiveEpochId (d.cfgData d.c)).toNat + 1 < 2 ^ 64
    rw [← configData, ← r.read.previous, ← r.priced.epochId]
    exact b.epochId.toNat_lt
  have floor : d.pot * d.config.before.rate.toNat / 1000000 < 2 ^ 64 := by
    change d.pot * (rewRate (d.cfgData d.c)).toNat / 1000000 < 2 ^ 64
    rw [← r.pot, ← configData, ← r.read.rate]
    exact r.priced.floor
  refine
    { count := r.count
      distinct := r.distinct
      writable := ⟨?_, ?_⟩
      signed := ?_
      config := ⟨⟨funded _ _ r.configSat rfl _ (key_eq d 0), own, cfgSize, magic⟩, idle⟩
      blank := ⟨funded _ _ r.epochSat rfl _ (key_eq d 1), epochOwner, epochSize, blank⟩
      accounts := ⟨market, vault, token⟩
      vault := ⟨funded _ _ r.vaultSat rfl _ (key_eq d 4), vaultProgram, ?_⟩
      authority := ⟨_, canonical d r.address⟩
      collected := fun live => by
        have zero := r.read.collected ((live_iff d).mpr live)
        rw [marketData] at zero
        exact zero
      pot := ⟨pot.2.2.2.2.1, pot.1, pot.2.1, pot.2.2.1, floor⟩
      room := ⟨slot, number⟩ }
  · change metaIsWritable d.metas d.config.key = true
    exact (show d.inputs.key Start.config = d.config.key from key_eq d 0) ▸ writable _ _ r.configSat rfl
  · change metaIsWritable d.metas d.epoch.key = true
    exact (show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1) ▸ writable _ _ r.epochSat rfl
  · change d.epoch.key ∈ d.sg
    exact (show d.inputs.key Start.epoch = d.epoch.key from key_eq d 1) ▸ (saw d).signed r.epochSat rfl
  · have size := UInt64.le_iff_toNat_le.mp (r.vaultSat.minSize (by show (0 : UInt64) < 165; decide))
    rw [show d.inputs.acct Start.quoteVault = d.c.acctOrEmpty d.quoteVault.key from
      (acct_eq d _).trans (by rw [show d.inputs.key Start.quoteVault = d.quoteVault.key from key_eq d 4])] at size
    exact Nat.le_trans size (by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _)

/-- A call with another number of accounts than six is refused. -/
private theorem sixOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  exact (RanCalling.exactly d.fits (d.ran_routed routed ok) (by decide)).1

theorem onlyIf : OnlyIf := ⟨allowed, sixOnly⟩

/-- The config and the new epoch keep their lamports, so the end of the transaction leaves them as the instruction
    did. -/
theorem survive (d : Call) (ok : d.ok) :
    d.after.acctOrEmpty d.config.key = d.committed.acctOrEmpty d.config.key ∧
    d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := by
  have A := allowed d ok
  obtain ⟨_, config, epoch, _⟩ := framed d ok
  refine ⟨d.after_acct ok (.inl ?_), d.after_acct ok (.inl ?_)⟩
  · rw [config]
    exact A.config.1.1
  · rw [epoch]
    exact A.blank.1

theorem sellsOnlyWhatIsThere : SellsOnlyWhatIsThere := by
  intro d ok
  have held : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) (survive d ok).1
  have pot := potChecked d ok
  have quote : d.config.after.activeQuote.toNat = d.pot := by
    rw [held]
    exact pot.2.2.2.2.2
  refine ⟨quote, ?_⟩
  rw [quote]
  have less := pot.2.2.2.1
  have covered := pot.2.2.2.2.1
  unfold Call.total at less
  omega

private theorem only_config (d : Call) (ok : d.ok) :
    Rec.Reward.readBytes (d.cfgData d.committed) = { d.config.before with
      activeEpochAcc := d.epoch.key, activeEpochId := d.config.before.activeEpochId + 1,
      activeQuote := (Rec.Reward.readBytes (d.cfgData d.committed)).activeQuote } := by
  have written := epochWritten d ok
  obtain ⟨_, _, _, _, number, _, _, _, _, _, _, _, named, current⟩ := written
  have h := (framed d ok).1
  have outside : ∀ {j : Nat}, j < 264 ∨ (296 ≤ j ∧ j < 320) ∨ 336 ≤ j → ¬ cfgBytes j := fun {j} out => by
    unfold cfgBytes
    omega
  have next : byteArrayReadU64 (d.cfgData d.committed) 320 = d.config.before.activeEpochId + 1 := by
    have small := (allowed d ok).room.2
    refine UInt64.toNat_inj.mp ?_
    rw [UInt64.toNat_add]
    change (rewActiveEpochId (d.cfgData d.committed)).toNat =
      (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
    rw [current, number, Nat.mod_eq_of_lt small]
    rfl
  unfold Rec.Reward.readBytes
  rw [Rec.Reward.mk.injEq]
  refine ⟨h 4 (by unfold cfgBytes; decide),
    h 5 (by unfold cfgBytes; decide),
    h 6 (by unfold cfgBytes; decide),
    h 7 (by unfold cfgBytes; decide),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (8 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (40 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (72 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (104 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (136 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (168 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (200 + i) (outside (by omega)),
    MemBytes.byteArrayReadPubkey_congr fun i hi => h (232 + i) (outside (by omega)),
    ?_,
    MemBytes.byteArrayReadU64_congr fun i hi => h (296 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (304 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (312 + i) (outside (by omega)),
    ?_,
    rfl,
    MemBytes.byteArrayReadU64_congr fun i hi => h (336 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (344 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (352 + i) (outside (by omega)),
    MemBytes.byteArrayReadU64_congr fun i hi => h (360 + i) (outside (by omega))⟩
  · exact named
  · exact next

theorem opensTheNextEpoch : OpensTheNextEpoch := by
  intro d ok
  have A := allowed d ok
  obtain ⟨size, magic, zero, cfg, number, pot, virt, _, total, paid, start, ends, _, _⟩ := epochWritten d ok
  obtain ⟨_, _, held, _, keep, _⟩ := framed d ok
  have now : d.after.acctOrEmpty d.epoch.key = d.committed.acctOrEmpty d.epoch.key := (survive d ok).2
  have read : d.epoch.after = Rec.Epoch.readBytes (d.epochData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Epoch.readBytes a.data) now
  have potSmall : d.pot < 2 ^ 64 := by
    have := (potChecked d ok).2.2.2.2.2
    exact this ▸ UInt64.toNat_lt _
  have virtSmall : d.virtBids < 2 ^ 64 := virt ▸ UInt64.toNat_lt _
  have slot := A.room.1
  have number' := A.room.2
  refine ⟨?_, ?_⟩
  · rw [read]
    unfold Rec.Epoch.readBytes
    rw [Rec.Epoch.mk.injEq]
    refine ⟨zero 4 (by omega) (by omega), ?_, ?_, cfg, ?_, ?_, ?_, total, paid, start, ?_⟩
    · exact zero 5 (by omega) (by omega)
    · change (byteArrayRead (d.epochData d.committed) 6).toUInt16 |||
        ((byteArrayRead (d.epochData d.committed) 7).toUInt16 <<< 8) = 0
      rw [zero 6 (by omega) (by omega), zero 7 (by omega) (by omega)]
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEpochId (d.epochData d.committed)).toNat =
        (d.config.before.activeEpochId.toNat + 1) % 2 ^ 64
      rw [number, Nat.mod_eq_of_lt number']
      rfl
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt potSmall]
      exact pot
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt virtSmall]
      exact virt
    · refine UInt64.toNat_inj.mp ?_
      rw [UInt64.toNat_add]
      change (epEndSlot (d.epochData d.committed)).toNat =
        (d.c.slot.toNat + d.config.before.epochSlots.toNat) % 2 ^ 64
      rw [ends, Nat.mod_eq_of_lt slot]
      rfl
  · have new : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := now
    rw [new]
    refine ⟨?_, ?_, size, magic⟩
    · rw [held]
      exact A.blank.1
    · rw [held]
      exact A.blank.2.1

theorem noReserveOnlyWhenOver : NoReserveOnlyWhenOver := by
  intro d ok rate none
  have A := allowed d ok
  have some_ : 0 < d.pot := A.pot.2.2.2.1
  have written : d.epoch.after.virtBids = UInt64.ofNat d.virtBids :=
    congrArg (·.virtBids) (opensTheNextEpoch d ok).1
  obtain ⟨_, _, _, _, _, _, virt, _⟩ := epochWritten d ok
  have small : d.virtBids < 2 ^ 64 := virt ▸ UInt64.toNat_lt _
  have zero : d.virtBids = 0 := by
    have same := congrArg UInt64.toNat (written.symm.trans none)
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at same
  unfold Call.virtBids at zero
  split at zero
  · next dust => exact dust.1
  · have := Nat.mul_pos some_ rate
    omega

theorem feesComeFirst : FeesComeFirst := fun d ok => (allowed d ok).collected

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  have A := allowed d ok
  obtain ⟨_, config, epoch, configSize, epochSize, rest⟩ := framed d ok
  obtain ⟨nowConfig, nowEpoch⟩ := survive d ok
  have new : d.config.new = d.committed.acctOrEmpty d.config.key := nowConfig
  have newEpoch : d.epoch.new = d.committed.acctOrEmpty d.epoch.key := nowEpoch
  have read : d.config.after = Rec.Reward.readBytes (d.cfgData d.committed) :=
    congrArg (fun a : ChainAcct => Rec.Reward.readBytes a.data) nowConfig
  obtain ⟨a, b, r⟩ := ran d ok
  refine ⟨?_, ⟨A.config.1.1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨A.blank.1, ?_, ?_⟩, ?_, r.calls⟩
  · rw [read]
    exact only_config d ok
  · rw [new]
    exact config
  · rw [new]
    exact configSize
  · rw [new, config]
    exact A.config.1.1
  · rw [new, config]
    exact A.config.1.2.1
  · rw [new]
    exact configSize.trans A.config.1.2.2.1
  · rw [new]
    refine (MemBytes.byteArrayReadU32_congr fun i hi => ?_).trans A.config.1.2.2.2
    rw [Nat.zero_add]
    exact (framed d ok).1 i (by
      unfold cfgBytes
      omega)
  · rw [newEpoch]
    exact epoch
  · rw [newEpoch]
    exact epochSize
  · intro k outside
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
    exact rest k outside.1 outside.2

end Percolator.Reward.Proofs.StartEpoch
