import Percolator.Verify.AbstractRewardAccountComplete
import LeanSVM.Verify.WitnessAuto

/-!
# Reward AccountDb Multi-Tx Witness (Issue #106)

Concrete 2-tx compiled `RewardModule.dispatch` witness (`settleEpoch` -> `startEpoch`)
showing custodied vaults survive settlement and fresh serialization for a new epoch,
preserving `CompleteRewardDbInv`.
-/

namespace Percolator.Verify.AbstractRewardAccountDbWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.AbstractRewardAccountComplete

deriving instance DecidableEq for ChainAcct

private def rK (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩
private def rAu : Pubkey :=
  ⟨9068377242622758682, 11448869613565208533, 15477386028161981081, 13254376870828923399⟩
private def rCfg (ep : Nat) (r id a rl : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_REWARD, .u8 2, .zeros 3, .pub (rK 14), .pub (rK 9), .pub (rK 10), .pub (rK 11),
    .pub (rK 8), .pub (rK 5), .pub (rK 4), .pub splTokenProgId, .zeros 32, .pub (rK ep), .zeros 8,
    .word 11, .word r, .word id, .word a, .word rl, .zeros 24]
private def rEp (s : UInt8) (id : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_EPOCH, .u8 s, .zeros 3, .pub (rK 1), .word id, .word 10, .zeros 56]
private def rTok (m : Nat) (a : UInt64) : ByteArray :=
  baOfPieces [.pub (rK m), .pub rAu, .word a, .zeros 36, .u8 1, .zeros 56]
private def rDb (ph : Nat) : AccountDb :=
  { accts := fun k => some
      { key := k
        owner := if k = rK 8 ∨ k = rK 4 ∨ k = rK 5 ∨ k = rK 11 then splTokenProgId else Pubkey.zero
        lamports := 1
        data := if k = rK 1 then (if ph = 0 then rCfg 2 0 0 10 0 else if ph = 1 then rCfg 2 1 0 0 10
            else rCfg 7 1 1 10 0) else if k = rK 2 then (if ph = 0 then rEp 0 0 else rEp 1 0)
          else if k = rK 7 then (if ph = 2 then rEp 0 1 else baOfPieces [.zeros 112])
          else if k = rK 8 then rTok 11 10 else if k = rK 4 then rTok 5 0
          else if k = rK 5 ∨ k = rK 11 then baOfPieces [.zeros 45, .u8 1, .zeros 36] else ByteArray.empty }
    keysConsistent := fun _ _ h => congrArg ChainAcct.key (Option.some.inj h).symm }
private def rL0 : RewardDbLayout := ⟨Pubkey.zero, rK 1, rK 8, rK 4, some (rK 2), [], []⟩
private def rL1 : RewardDbLayout := rL0.settle (rK 2)
private def rL2 : RewardDbLayout := rL1.start (rK 7)
private def rTx1 : RewardDbTxn :=
  ⟨[⟨rK 1, true⟩, ⟨rK 2, true⟩, ⟨rAu, false⟩, ⟨rK 4, false⟩, ⟨rK 5, false⟩, ⟨splTokenProgId, false⟩], [], ⟨#[3]⟩⟩
private def rTx2 : RewardDbTxn :=
  ⟨[⟨rK 1, true⟩, ⟨rK 7, true⟩, ⟨rK 9, false⟩, ⟨rK 10, false⟩, ⟨rAu, false⟩, ⟨rK 11, false⟩,
    ⟨rK 12, false⟩, ⟨rK 8, false⟩, ⟨splTokenProgId, false⟩, ⟨rK 14, false⟩], [], ⟨#[1]⟩⟩
private def rOk : SvmStep Unit → Bool | .ok () _ => true | .err _ _ => false

private theorem rTxOk {tx : RewardDbTxn} {L : RewardDbLayout} {p0 p1 : Nat} {k1 k2 : Pubkey}
    (hC : Option.map TxAccMeta.key tx.metas[0]? = some L.cfgKey)
    (hOk : rOk (RewardModule.dispatch ACC_MEM_LO (tx.serialize L (rDb p0))) = true)
    (h1 : (tx.execute L (rDb p0)).accts k1 = (rDb p1).accts k1)
    (h2 : (tx.execute L (rDb p0)).accts k2 = (rDb p1).accts k2)
    (hRO : ∀ k, k ≠ k1 → k ≠ k2 → metaIsWritable tx.metas k = false ∧ (rDb p0).accts k = (rDb p1).accts k) :
    tx.Succeeds L (rDb p0) (rDb p1) := by
  cases run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L (rDb p0)) with
  | ok v post =>
    cases v
    have succ : tx.Succeeds L (rDb p0) (commitTx (rDb p0) tx.metas tx.signers post) := ⟨hC, post, run, rfl⟩
    have ha : (commitTx (rDb p0) tx.metas tx.signers post).accts = (rDb p1).accts := by
      funext k
      by_cases hk1 : k = k1
      · exact hk1 ▸ (congrArg (fun d : AccountDb => d.accts k1) succ.execute).symm.trans h1
      by_cases hk2 : k = k2
      · exact hk2 ▸ (congrArg (fun d : AccountDb => d.accts k2) succ.execute).symm.trans h2
      obtain ⟨ro, eq⟩ := hRO k hk1 hk2
      rw [commitTx_readOnly_eq _ _ _ _ ro, eq]
    have ext (a b : AccountDb) (h : a.accts = b.accts) (h1 : a.slot = b.slot)
        (h2 : a.epochStartTimestamp = b.epochStartTimestamp) (h3 : a.epoch = b.epoch)
        (h4 : a.leaderScheduleEpoch = b.leaderScheduleEpoch) (h5 : a.unixTimestamp = b.unixTimestamp)
        (h6 : a.rent = b.rent) : a = b := by
      cases a
      cases b
      simp_all
    exact ⟨hC, post, run, (ext _ _ ha rfl rfl rfl rfl rfl rfl).symm⟩
  | err _ _ =>
    rw [run] at hOk
    cases hOk

private theorem rNoRec {L : RewardDbLayout} {ph : Nat} (hp : ph = 0 ∨ ph = 2) (hA : L.activeReceipts = [])
    (hS : ∀ p ∈ L.settledEpochs, p.2 = []) : RewardReceiptExact L (rDb ph) := by
  have abs (rc ep : Pubkey) (id : UInt64) (b : RewardReceiptBound L (rDb ph) rc ep id) : False := by
    have m : (dbWord (rDb ph) rc BidOff.magic).toUInt32 = MAGIC_BID := b.2.1
    rcases hp with rfl | rfl
    all_goals dsimp only [dbWord, dbData, Chain.acctOrEmpty, rDb] at m
    all_goals repeat' split at m
    all_goals revert m
    all_goals decide +kernel
  exact ⟨fun ep _ rc => ⟨(fun m => by
      rw [hA] at m
      cases m), fun b => (abs rc ep _ b).elim⟩, fun ep _ rc id b => (abs rc ep id b).elim, fun _ => hA,
    fun p mp => ⟨(hS p mp) ▸ List.nodup_nil, fun rc => ⟨(fun m => by
      rw [hS p mp] at m
      cases m), fun b => (abs rc p.1 _ b).elim⟩⟩,
    fun p _ rc id b => (abs rc p.1 id b).elim, fun ep _ _ rc id => abs rc ep id⟩

private theorem r1Ok : rOk (RewardModule.dispatch ACC_MEM_LO (rTx1.serialize rL0 (rDb 0))) = true := by decide +kernel
private theorem r1A1 : (rTx1.execute rL0 (rDb 0)).accts (rK 1) = (rDb 1).accts (rK 1) := by decide +kernel
private theorem r1A2 : (rTx1.execute rL0 (rDb 0)).accts (rK 2) = (rDb 1).accts (rK 2) := by decide +kernel
private theorem r2Ok : rOk (RewardModule.dispatch ACC_MEM_LO (rTx2.serialize rL1 (rDb 1))) = true := by decide +kernel
private theorem r2A1 : (rTx2.execute rL1 (rDb 1)).accts (rK 1) = (rDb 2).accts (rK 1) := by decide +kernel
private theorem r2A7 : (rTx2.execute rL1 (rDb 1)).accts (rK 7) = (rDb 2).accts (rK 7) := by decide +kernel
private theorem rOff : ed25519IsOffCurve rAu = true := by decide +kernel

private theorem rI0 : CompleteRewardDbInv rAu rL0 (rDb 0) :=
  ⟨⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      (fun h => by cases h), (fun _ h => by cases h), Nat.zero_le _, by decide +kernel, List.nodup_nil, (fun _ => rfl),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun _ h => Option.some.inj h ▸ by decide +kernel, (fun _ h => by cases h), (fun _ h => by cases h),
        by decide +kernel, by decide +kernel⟩⟩, rNoRec (Or.inl rfl) rfl (fun _ h => by cases h),
    ⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel, (fun _ h => by cases h), List.nodup_nil⟩,
    ⟨by decide +kernel, rOff, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩⟩

private theorem rI2 : CompleteRewardDbInv rAu rL2 (rDb 2) :=
  ⟨⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      (fun h => by cases h), fun _ m => List.mem_singleton.mp m ▸
        ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, List.nodup_nil, (fun _ => rfl),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ m => List.mem_singleton.mp m ▸ by decide +kernel,
        (fun _ h => by cases h), by decide +kernel, by decide +kernel⟩⟩,
    rNoRec (Or.inr rfl) rfl (fun _ m => List.mem_singleton.mp m ▸ rfl),
    ⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ m => List.mem_singleton.mp m ▸ by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, rOff, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩⟩

/-- Custodied vaults survive compiled settlement and a fresh serialization that starts a different epoch. -/
theorem completeRewardDbTrace_multi_tx_witness :
    CompleteRewardDbInv rAu rL0 (rDb 0) ∧ CompleteRewardDbTrace rAu rL0 (rDb 0) rL2 (rDb 2) ∧
    CompleteRewardDbInv rAu rL2 (rDb 2) ∧ rK 7 ≠ rK 2 ∧
    rTx1.Succeeds rL0 (rDb 0) (rDb 1) ∧ rTx2.Succeeds rL1 (rDb 1) (rDb 2) := by
  have hS1 : rTx1.Succeeds rL0 (rDb 0) (rDb 1) := rTxOk (k1 := rK 1) (k2 := rK 2) rfl r1Ok r1A1 r1A2 fun k h1 h2 =>
    ⟨by simp [metaIsWritable, rTx1, List.any_cons, Ne.symm h1, Ne.symm h2],
      by simp only [rDb, h1, h2, ↓reduceIte, show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide]⟩
  have hS2 : rTx2.Succeeds rL1 (rDb 1) (rDb 2) := rTxOk (k1 := rK 1) (k2 := rK 7) rfl r2Ok r2A1 r2A7 fun k h1 h7 =>
    ⟨by simp [metaIsWritable, rTx2, List.any_cons, Ne.symm h1, Ne.symm h7],
      by simp only [rDb, h1, h7, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide]⟩
  have hB1 : rTx1.Bound rL0 (rDb 0) := ⟨⟨by decide +kernel, fun m hm => by
      simp only [rTx1, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel, by decide +kernel⟩,
    rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, (fun _ => rfl),
    by decide +kernel, defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _⟩
  have hB2 : rTx2.Bound rL1 (rDb 1) := ⟨⟨by decide +kernel, fun m hm => by
      simp only [rTx2, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide +kernel, by decide +kernel⟩,
    rfl, (fun h => by cases (show (1 : UInt8) = 0 from h)), (fun h => by cases (show (1 : UInt8) = 0 from h)),
    (fun _ => rfl), by decide +kernel, by decide +kernel, by decide +kernel,
    defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _⟩
  exact ⟨rI0, ((CompleteRewardDbTrace.refl _ _).step
      (.settleEpoch (tx := rTx1) (rK 2) (by decide +kernel) rfl rfl (by decide +kernel) hB1 hS1)).step
      (.startEpoch (tx := rTx2) (rK 7) (by decide +kernel) rfl (by decide +kernel) rfl
        (by decide +kernel) hB2 hS2), rI2, by decide +kernel, hS1, hS2⟩

end Percolator.Verify.AbstractRewardAccountDbWitness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountDbWitness."
