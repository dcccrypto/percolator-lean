import LeanSVM.Verify.DslCalleeCompRouterInv
import Percolator.Reward.Proofs.HistoryInv

/-!
# Percolator.Reward.Proofs.HistoryInit

`InitReward` in a history: the only op that makes a config, and it records another program than this one as Core.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.History

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator Percolator.Reward Percolator.Reward.Audit.History
open Percolator.Reward.Audit.InitReward LeanSVM.Verify.DslCalleeCompRouterInv

/-- No account of the program looks like a DEX of Core, and every config of it is `Sound`. -/
def Inv (pid : Pubkey) (c : Chain) : Prop :=
  ∀ k, NoDex c pid k ∧ (Looks c pid k → Sound pid k (rewardAt c k))

theorem read_middle (pre mid post : List UInt8) (i : Nat) (hi : i < mid.length) :
    byteArrayRead ⟨(pre ++ mid ++ post).toArray⟩ (pre.length + i) = mid[i] := by
  have size : (⟨(pre ++ mid ++ post).toArray⟩ : ByteArray).size = pre.length + mid.length + post.length := by
    change (pre ++ mid ++ post).length = _
    rw [List.length_append, List.length_append]
  unfold byteArrayRead
  rw [dite_eq_left (by omega)]
  change (pre ++ mid ++ post)[pre.length + i]'(by
    rw [List.length_append, List.length_append]
    omega) = _
  rw [List.getElem_append_left (by
    rw [List.length_append]
    omega), List.getElem_append_right (by omega)]
  congr 1
  omega

theorem readPubkey_middle (pre post : List UInt8) (p : Pubkey) :
    byteArrayReadPubkey ⟨(pre ++ pubkeyToBytes p ++ post).toArray⟩ pre.length = p := by
  have length : (pubkeyToBytes p).length = 32 := rfl
  have word : ∀ (j : Nat) (v : UInt64) (hj : j + 8 ≤ 32),
      (∀ k (hk : k < 8), (pubkeyToBytes p)[j + k]'(by omega) = u64Byte v k) →
      byteArrayReadU64 ⟨(pre ++ pubkeyToBytes p ++ post).toArray⟩ (pre.length + j) = v := by
    intro j v hj bytes
    refine DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_
    rw [Nat.add_assoc, read_middle _ _ _ _ (by omega)]
    exact bytes k hk
  have each : ∀ k < 8, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := fun k hk => by omega
  obtain ⟨w0, w1, w2, w3⟩ := p
  have first := word 0 w0 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have second := word 8 w1 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have third := word 16 w2 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  have fourth := word 24 w3 (by decide) fun k hk => by
    rcases each k hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rfl
  rw [Nat.add_zero] at first
  unfold byteArrayReadPubkey
  rw [first, second, third, fourth]

theorem read_list (l : List UInt8) (i : Nat) : byteArrayRead ⟨l.toArray⟩ i = l.getD i 0 := by
  have size : (⟨l.toArray⟩ : ByteArray).size = l.length := rfl
  unfold byteArrayRead
  rw [List.getD_eq_getElem?_getD]
  split
  next h =>
    rw [List.getElem?_eq_getElem (size ▸ h)]
    rfl
  next h =>
    rw [List.getElem?_eq_none (Nat.le_of_not_lt (size ▸ h))]
    rfl

/-- A field behind `a` is read in the rest. -/
theorem readPubkey_skip (a rest : List UInt8) (off : Nat) (past : a.length ≤ off) :
    byteArrayReadPubkey ⟨(a ++ rest).toArray⟩ off = byteArrayReadPubkey ⟨rest.toArray⟩ (off - a.length) := by
  refine LeanSVM.Verify.MemBytes.byteArrayReadPubkey_eq_of_bytes (off1 := off) (off2 := off - a.length) fun i _ => ?_
  rw [read_list, read_list, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), show off + i - a.length = off - a.length + i by omega]

theorem readPubkey_head (p : Pubkey) (rest : List UInt8) :
    byteArrayReadPubkey ⟨(pubkeyToBytes p ++ rest).toArray⟩ 0 = p :=
  readPubkey_middle [] rest p

theorem keys_apart {d : Call} (distinct : d.Distinct) (i j : Fin 10) (ne : i ≠ j) :
    d.inputs.key i ≠ d.inputs.key j := by
  intro same
  have short : ∀ k : Fin 10, k.val < (d.metas.map (·.key)).length := fun k => by
    rw [List.length_map]
    exact Nat.lt_of_lt_of_le k.isLt d.enough
  have at_ : ∀ k : Fin 10, (d.metas.map (·.key))[k.val]'(short k) = d.inputs.key k := fun k => by
    rw [List.getElem_map, InitReward.key_eq]
  have := (List.Nodup.getElem_inj distinct (hi := short i) (hj := short j)).mp
    ((at_ i).trans (same.trans (at_ j).symm))
  exact ne (Fin.ext this)

theorem record_head (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    let data : ByteArray := ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
    data.size = Reward.Rec.Reward.size.toNat ∧ byteArrayReadU32 data 0 = Reward.Rec.Reward.marker := by
  intro data
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  obtain ⟨rest, split, long⟩ : ∃ rest, Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId minRate = u32ToLeBytes MAGIC_REWARD ++ rest ∧
      rest.length = 364 := by
    unfold Audit.InitReward.record
    simp only [List.append_assoc]
    refine ⟨_, rfl, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, l64, lpk]
  have is : data = ⟨(u32ToLeBytes MAGIC_REWARD ++ rest).toArray⟩ := by
    change (⟨(Audit.InitReward.record _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).toArray⟩ : ByteArray) = _
    rw [split]
  have size : data.size = 368 := by
    rw [is]
    change (u32ToLeBytes MAGIC_REWARD ++ rest).length = 368
    rw [List.length_append, long, l32]
  refine ⟨size, ?_⟩
  have at_ : ∀ i (h : i < 4), byteArrayRead data i = (u32ToLeBytes MAGIC_REWARD)[i]'h := fun i h => by
    rw [is]
    have := read_middle [] (u32ToLeBytes MAGIC_REWARD) rest i h
    simpa using this
  unfold byteArrayReadU32
  rw [at_ 0 (by decide), at_ (0 + 1) (by decide), at_ (0 + 2) (by decide), at_ (0 + 3) (by decide)]
  decide

theorem record_long (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    200 ≤ (Audit.InitReward.record bump q t core dex market quoteMint
      quoteVault targetMint targetEscrow token epochSlots minBatch rate marketId minRate).length := by
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  unfold Audit.InitReward.record
  simp only [List.length_append, List.length_cons, List.length_nil, l32, l64, lpk]
  omega

theorem record_bump (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    byteArrayRead ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint targetEscrow token
      epochSlots minBatch rate marketId minRate).toArray⟩ 4 = bump := by
  obtain ⟨rest, split⟩ : ∃ rest, Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId minRate = u32ToLeBytes MAGIC_REWARD ++ [bump] ++ rest := by
    unfold Audit.InitReward.record
    refine ⟨?_, ?_⟩
    case refine_2 =>
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      rfl
  rw [split]
  exact read_middle (u32ToLeBytes MAGIC_REWARD) [bump] rest 0 Nat.one_pos

/-- A new record holds the starting rate. -/
theorem record_rate (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    (Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩).rate = rate := by
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  obtain ⟨pre, post, around, long⟩ : ∃ pre post, Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate = pre ++ u64ToLeBytes rate ++ post ∧
      pre.length = 312 := by
    unfold Audit.InitReward.record
    refine ⟨u32ToLeBytes MAGIC_REWARD ++ [bump, 0, q, t] ++
      pubkeyToBytes core ++ pubkeyToBytes dex ++ pubkeyToBytes market ++ pubkeyToBytes quoteMint ++
      pubkeyToBytes quoteVault ++ pubkeyToBytes targetMint ++ pubkeyToBytes targetEscrow ++ pubkeyToBytes token ++
      pubkeyToBytes Pubkey.zero ++ u64ToLeBytes epochSlots ++ u64ToLeBytes minBatch,
      u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes marketId ++
        u64ToLeBytes minRate, ?_, ?_⟩
    · simp only [List.append_assoc]
    · simp only [List.length_append, List.length_cons, List.length_nil, l32, l64, lpk]
  have each : ∀ b : ByteArray, (Reward.Rec.Reward.readBytes b).rate = byteArrayReadU64 b 312 := fun _ => rfl
  rw [each, around, ← long]
  refine DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_
  rw [read_middle _ _ _ _ (show k < (u64ToLeBytes rate).length from hk)]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- A new record holds the lowest rate. -/
theorem record_minRate (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    (Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
      targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩).minRate = minRate := by
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  obtain ⟨pre, post, around, long⟩ : ∃ pre post, Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate = pre ++ u64ToLeBytes minRate ++ post ∧
      pre.length = 360 := by
    unfold Audit.InitReward.record
    refine ⟨u32ToLeBytes MAGIC_REWARD ++ [bump, 0, q, t] ++
      pubkeyToBytes core ++ pubkeyToBytes dex ++ pubkeyToBytes market ++ pubkeyToBytes quoteMint ++
      pubkeyToBytes quoteVault ++ pubkeyToBytes targetMint ++ pubkeyToBytes targetEscrow ++ pubkeyToBytes token ++
      pubkeyToBytes Pubkey.zero ++ u64ToLeBytes epochSlots ++ u64ToLeBytes minBatch ++ u64ToLeBytes rate ++
      u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes marketId,
      [], ?_, ?_⟩
    · simp only [List.append_assoc, List.append_nil]
    · simp only [List.length_append, List.length_cons, List.length_nil, l32, l64, lpk]
  have each : ∀ b : ByteArray, (Reward.Rec.Reward.readBytes b).minRate = byteArrayReadU64 b 360 := fun _ => rfl
  rw [each, around, ← long]
  refine DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_
  rw [read_middle _ _ _ _ (show k < (u64ToLeBytes minRate).length from hk)]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- A new record has no epoch running. -/
theorem record_zeros (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    let r := Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
    r.activeQuote = 0 := by
  intro r
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l64 : ∀ v : UInt64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  obtain ⟨pre, post, around, long⟩ : ∃ pre post, Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate = pre ++ u64ToLeBytes 0 ++ post ∧
      pre.length = 328 := by
    unfold Audit.InitReward.record
    refine ⟨u32ToLeBytes MAGIC_REWARD ++ [bump, 0, q, t] ++
      pubkeyToBytes core ++ pubkeyToBytes dex ++ pubkeyToBytes market ++ pubkeyToBytes quoteMint ++
      pubkeyToBytes quoteVault ++ pubkeyToBytes targetMint ++ pubkeyToBytes targetEscrow ++ pubkeyToBytes token ++
      pubkeyToBytes Pubkey.zero ++
      u64ToLeBytes epochSlots ++ u64ToLeBytes minBatch ++ u64ToLeBytes rate ++ u64ToLeBytes 0,
      u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes marketId ++
        u64ToLeBytes minRate, ?_, ?_⟩
    · simp only [List.append_assoc]
    · simp only [List.length_append, List.length_cons, List.length_nil, l32, l64, lpk]
  have each : ∀ b : ByteArray, (Reward.Rec.Reward.readBytes b).activeQuote = byteArrayReadU64 b 328 := fun _ => rfl
  rw [each, around, ← long]
  refine DslCalleeCompRouterInv.byteArrayReadU64_of_word fun k hk => ?_
  rw [read_middle _ _ _ _ (show k < (u64ToLeBytes 0).length from hk)]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- The fields of the new record that `Sound` reads. -/
theorem record_fields (bump q t : UInt8) (core dex market quoteMint quoteVault targetMint targetEscrow token : Pubkey)
    (epochSlots minBatch rate marketId minRate : UInt64) :
    let r := Reward.Rec.Reward.readBytes ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault
      targetMint targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
    r.percProg = core ∧ r.dex = dex ∧ r.market = market ∧ r.quoteMint = quoteMint ∧ r.quoteVault = quoteVault ∧
      r.targetEscrow = targetEscrow := by
  intro r
  have l32 : ∀ v : UInt32, (u32ToLeBytes v).length = 4 := fun _ => rfl
  have l8 : ([bump, 0, q, t] : List UInt8).length = 4 := rfl
  have lpk : ∀ p : Pubkey, (pubkeyToBytes p).length = 32 := fun _ => rfl
  have each : ∀ b : ByteArray, let r := Reward.Rec.Reward.readBytes b
      r.percProg = byteArrayReadPubkey b 8 ∧ r.dex = byteArrayReadPubkey b 40 ∧
      r.market = byteArrayReadPubkey b 72 ∧ r.quoteMint = byteArrayReadPubkey b 104 ∧
      r.quoteVault = byteArrayReadPubkey b 136 ∧ r.targetEscrow = byteArrayReadPubkey b 200 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, e, f⟩ := each ⟨(Audit.InitReward.record bump q t core dex market quoteMint quoteVault targetMint
    targetEscrow token epochSlots minBatch rate marketId minRate).toArray⟩
  dsimp only [r]
  rw [a, b, c, d, e, f]
  unfold Audit.InitReward.record
  simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (discharger := simp only [l32, l8, lpk, Nat.reduceSub, Nat.reduceLeDiff]) only
      [readPubkey_skip, l32, l8, lpk, Nat.reduceSub, readPubkey_head]

/-- The config after a setup is a reward record, with these bytes. -/
theorem init_record (d : Call) (ok : d.ok) (bump : UInt8)
    (bytes : d.config.after.data.toList = Audit.InitReward.record bump (decimals d.quoteMint.old)
      (decimals d.targetMint.old) d.core.key d.dex.key d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key
      d.targetEscrow.key d.token.key d.epochSlots d.minBatch d.rate d.market.before.marketId d.minRate) :
    IsReward d.committed d.pid d.config.key ∧ (d.committed.acctOrEmpty d.config.key).data =
      ⟨(Audit.InitReward.record bump (decimals d.quoteMint.old) (decimals d.targetMint.old) d.core.key d.dex.key
        d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots
        d.minBatch d.rate d.market.before.marketId d.minRate).toArray⟩ := by
  have only := InitReward.nothingElseChanges d ok
  have once := InitReward.setUpOnce d ok
  have live : (d.c.acctOrEmpty d.config.key).lamports ≠ 0 := by
    obtain ⟨a, r⟩ := InitReward.ran d ok
    exact (r.sat _ (List.mem_cons_self ..)).lamports rfl
  have committed : d.committed.acctOrEmpty d.config.key =
      { d.c.acctOrEmpty d.config.key with data := d.config.committed.data } := only.1
  have lamports : (d.committed.acctOrEmpty d.config.key).lamports ≠ 0 := by
    rw [committed]
    exact live
  have owner : (d.committed.acctOrEmpty d.config.key).owner = d.pid := by
    rw [committed]
    exact once.2.2.1
  have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
    obtain ⟨post, run⟩ := ok
    unfold Attempt.after
    rw [run]
  have now : d.config.after = (d.committed.acctOrEmpty d.config.key).data := by
    change (d.after.acctOrEmpty d.config.key).data = _
    rw [run]
    unfold Chain.acctOrEmpty at lamports
    unfold Chain.acctOrEmpty LeanSVM.Verify.removeEmptied
    cases get : d.committed.accts d.config.key with
    | none =>
      rw [get] at lamports
      exact absurd rfl lamports
    | some a =>
      rw [get] at lamports
      simp only [get, show a.lamports ≠ 0 from lamports, false_and, ↓reduceIte]
  have data : (d.committed.acctOrEmpty d.config.key).data =
      ⟨(Audit.InitReward.record bump (decimals d.quoteMint.old) (decimals d.targetMint.old) d.core.key d.dex.key
        d.market.key d.quoteMint.key d.quoteVault.key d.targetMint.key d.targetEscrow.key d.token.key d.epochSlots
        d.minBatch d.rate d.market.before.marketId d.minRate).toArray⟩ := by
    rw [← now]
    apply ByteArray.ext
    rw [← bytes, Array.toArray_toList]
  have size : (d.committed.acctOrEmpty d.config.key).data.size = Reward.Rec.Reward.size.toNat := by
    rw [data]
    exact (record_head ..).1
  have marker : byteArrayReadU32 (d.committed.acctOrEmpty d.config.key).data 0 = Reward.Rec.Reward.marker := by
    rw [data]
    exact (record_head ..).2
  exact ⟨⟨lamports, owner, size, marker⟩, data⟩

theorem init_fine (d : Call) (ok : d.ok) (inv : Inv d.pid d.c) (k : Pubkey) : Fine d.pid d.c d.committed k := by
  have only := InitReward.nothingElseChanges d ok
  by_cases is : k = d.config.key
  case neg => exact fine_same (only.2.1 k (by simpa using is))
  subst is
  have once := InitReward.setUpOnce d ok
  have market := InitReward.marketIsReal d ok
  have other : d.core.key ≠ d.pid := fun self =>
    (inv d.dex.key).1 (market.1.trans self) market.2.2.1
  obtain ⟨bump, canonical, bytes⟩ := InitReward.configRecords d ok
  obtain ⟨new, data⟩ := init_record d ok bump bytes
  have fields : let r := Reward.Rec.Reward.readBytes (d.committed.acctOrEmpty d.config.key).data
      r.percProg = d.core.key ∧ r.dex = d.dex.key ∧ r.market = d.market.key ∧ r.quoteMint = d.quoteMint.key ∧
        r.quoteVault = d.quoteVault.key ∧ r.targetEscrow = d.targetEscrow.key := by
    rw [data]
    exact record_fields ..
  obtain ⟨core, dex, market', quoteMint, quoteVault, escrow⟩ := fields
  have bumpIs : (Reward.Rec.Reward.readBytes (d.committed.acctOrEmpty d.config.key).data).pdaBump =
      byteArrayRead (d.committed.acctOrEmpty d.config.key).data 4 := rfl
  have stored : byteArrayRead (d.committed.acctOrEmpty d.config.key).data 4 = bump := by
    rw [data]
    exact record_bump ..
  rw [stored] at bumpIs
  refine fine_new once.2.2.2.2 new ?_
  have rateIs : (Reward.Rec.Reward.readBytes (d.committed.acctOrEmpty d.config.key).data).rate = d.rate := by
    rw [data]
    exact record_rate ..
  have lowestIs : (Reward.Rec.Reward.readBytes (d.committed.acctOrEmpty d.config.key).data).minRate = d.minRate := by
    rw [data]
    exact record_minRate ..
  have within : RateOk (Reward.Rec.Reward.readBytes (d.committed.acctOrEmpty d.config.key).data) := by
    have limits := InitReward.numbersInRange d ok
    unfold RateOk
    rw [rateIs, lowestIs]
    exact ⟨UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.1, UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2⟩
  have vaults := InitReward.vaultsAreEmpty d ok
  have token : d.token.key = splTokenProgId := vaults.1
  have apart : ∀ i j : Fin 10, i ≠ j → d.inputs.key i ≠ d.inputs.key j := by
    obtain ⟨a, r⟩ := InitReward.ran d ok
    exact keys_apart r.distinct
  have escrowIs : d.inputs.key (8 : Fin 10) = d.targetEscrow.key := InitReward.key_eq d 8
  have other_ : ∀ (i : Fin 10) (p : Pubkey), (8 : Fin 10) ≠ i → d.inputs.key i = p → d.targetEscrow.key ≠ p :=
    fun i p ne is same => apart _ _ ne (escrowIs.trans (same.trans is.symm))
  unfold rewardAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, within⟩
  · rw [core]
    exact other
  · rw [escrow, dex]
    exact other_ 2 _ (by decide) (InitReward.key_eq d 2)
  · rw [escrow, market']
    exact other_ 3 _ (by decide) (InitReward.key_eq d 3)
  · rw [escrow, quoteMint]
    exact other_ 5 _ (by decide) (InitReward.key_eq d 5)
  · rw [escrow, quoteVault]
    exact other_ 6 _ (by decide) (InitReward.key_eq d 6)
  · rw [escrow]
    exact other_ 9 _ (by decide) ((InitReward.key_eq d 9).trans token)
  · rw [escrow, bumpIs]
    refine Bool.eq_false_iff.mpr fun matched => ?_
    refine other_ 4 d.authority.key (by decide) (InitReward.key_eq d 4) (pubkeyToBytes_injective ?_)
    have hash := (LeanSVM.Verify.DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp matched
    have found := (tryFindPda_some_spec _ _ canonical).2.2.1
    rw [← hash.1, found]
    congr 1

end Percolator.Reward.Proofs.History
