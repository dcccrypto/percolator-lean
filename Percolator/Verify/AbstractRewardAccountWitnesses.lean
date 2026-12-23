import Percolator.Verify.AbstractRewardAccountTrace
import Percolator.Verify.AbstractCpiWitnessKit
import LeanSVM.Verify.WitnessAuto

/-!
Concrete `RewardDbTrace` witnesses and receipt-tracking obstruction counterexample:
- `rewardDbTrace_settle_witness` & `rewardDbTrace_multi_tx_witness`: two freshly serialized
  compiled dispatches (`settleEpoch` -> `startEpoch`) committing different epoch pubkeys.
- `rewardDbStep_receipt_tracking_counterexample` & `rewardDbTrace_receipt_tracking_obstruction`:
  ownership and vault binding alone do not make arbitrary receipt lists complete.
-/
namespace Percolator.Verify.AbstractRewardAccountWitnesses

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WitnessAuto
open Percolator Percolator.RewardModule Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace

deriving instance DecidableEq for ChainAcct

private def wK (n : Nat) : Pubkey := ⟨UInt64.ofNat n, 0, 0, 0⟩
private def stepOut (tx : RewardDbTxn) (L : RewardDbLayout) (c : AccountDb) (k1 k2 : Pubkey) :
    Option (Option ChainAcct × Option ChainAcct) :=
  match RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
  | .ok () post =>
    let d := commitTx c tx.metas tx.signers post
    some (d.accts k1, d.accts k2)
  | .err _ _ => none

private theorem wStepOk {tx : RewardDbTxn} {L : RewardDbLayout} {c d : AccountDb} {k1 k2 : Pubkey}
    (hC : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (hOut : stepOut tx L c k1 k2 = some (d.accts k1, d.accts k2))
    (hRO : ∀ k, k ≠ k1 → k ≠ k2 → metaIsWritable tx.metas k = false ∧ c.accts k = d.accts k)
    (hSl : c.slot = d.slot := by rfl) (hEst : c.epochStartTimestamp = d.epochStartTimestamp := by rfl)
    (hEp : c.epoch = d.epoch := by rfl) (hLse : c.leaderScheduleEpoch = d.leaderScheduleEpoch := by rfl)
    (hUt : c.unixTimestamp = d.unixTimestamp := by rfl) (hRent : c.rent = d.rent := by rfl) :
    tx.Succeeds L c d := by
  unfold stepOut at hOut
  cases run : RewardModule.dispatch ACC_MEM_LO (tx.serialize L c) with
  | ok v post =>
    cases v
    rw [run] at hOut
    have pair := Option.some.inj hOut
    refine ⟨hC, post, run, chain_eq_of_accts_eq hSl.symm hEst.symm hEp.symm hLse.symm hUt.symm hRent.symm fun k => ?_⟩
    by_cases hk1 : k = k1
    · exact hk1 ▸ (congrArg Prod.fst pair).symm
    by_cases hk2 : k = k2
    · exact hk2 ▸ (congrArg Prod.snd pair).symm
    obtain ⟨ro, eq⟩ := hRO k hk1 hk2
    rw [commitTx_readOnly_eq _ _ _ _ ro, eq]
  | err _ _ =>
    rw [run] at hOut
    cases hOut

private theorem wExecOk {tx : RewardDbTxn} {L : RewardDbLayout} {db : AccountDb}
    (hC : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (hRun : ∃ post, RewardModule.dispatch ACC_MEM_LO (tx.serialize L db) = .ok () post) :
    tx.Succeeds L db (tx.execute L db) := by
  obtain ⟨post, run⟩ := hRun
  have s : tx.Succeeds L db (commitTx db tx.metas tx.signers post) := ⟨hC, post, run, rfl⟩
  exact s.execute ▸ s

private theorem wBoundHelper {tx : RewardDbTxn} {L : RewardDbLayout} {db : AccountDb}
    (h1 : tx.metas.length ≤ 255 ∧
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs db tx.metas tx.signers) + 8 + tx.ix.size + 32 < 2 ^ 64)
    (h2 : tx.metas.all (fun m =>
      decide ((db.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true)
    (hC : (tx.metas[0]?).map TxAccMeta.key = some L.cfgKey)
    (h0q : byteArrayRead tx.ix 0 = 0 → (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey)
    (h0t : byteArrayRead tx.ix 0 = 0 → (tx.metas[10]?).map TxAccMeta.key = some L.targetEscrowKey)
    (h1q : byteArrayRead tx.ix 0 = 1 → (tx.metas[7]?).map TxAccMeta.key = some L.quoteVaultKey)
    (h2t : byteArrayRead tx.ix 0 = 2 → (tx.metas[5]?).map TxAccMeta.key = some L.targetEscrowKey)
    (h3t : byteArrayRead tx.ix 0 = 3 → (tx.metas[3]?).map TxAccMeta.key = some L.targetEscrowKey)
    (h4q : byteArrayRead tx.ix 0 = 4 → (tx.metas[5]?).map TxAccMeta.key = some L.quoteVaultKey) :
    tx.Bound L db :=
  ⟨⟨h1.1, fun m hm => of_decide_eq_true (List.all_eq_true.mp h2 m hm), h1.2⟩,
    hC, h0q, h0t, h1q, h2t, h3t, h4q, defaultCpiHandler_satisfies_cpiPolicyAgaveStrict _⟩

private def witCfg (ep : Nat) (r id a rl : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_REWARD, .zeros 4, .pub (wK 14), .pub (wK 9), .pub (wK 10), .pub (wK 11),
    .pub (wK 8), .pub (wK 5), .pub (wK 4), .pub (wK 6), .zeros 32, .pub (wK ep), .zeros 8,
    .word 11, .word r, .word id, .word a, .word rl, .zeros 24]
private def witEp (s : UInt8) (id : UInt64) : ByteArray :=
  baOfPieces [.u32 MAGIC_EPOCH, .u8 s, .zeros 3, .pub (wK 1), .word id, .word 10, .zeros 56]
private def witDb (ph : Nat) : AccountDb :=
  { accts := fun k => some
      { key := k, owner := if k = wK 8 ∨ k = wK 4 ∨ k = wK 11 then splTokenProgId else Pubkey.zero
        lamports := 1
        data := if k = wK 1 then (if ph = 0 then witCfg 2 0 0 10 0 else if ph = 1 then witCfg 2 1 0 0 10
            else witCfg 7 1 1 10 0) else if k = wK 2 then (if ph = 0 then witEp 0 0 else witEp 1 0)
          else if k = wK 7 then (if ph = 2 then witEp 0 1 else baOfPieces [.zeros 112])
          else if k = wK 8 then baOfPieces [.zeros 64, .word 10, .zeros 93] else ByteArray.empty }
    keysConsistent := fun _ _ h => congrArg ChainAcct.key (Option.some.inj h).symm }

private def witL0 : RewardDbLayout := ⟨Pubkey.zero, wK 1, wK 8, wK 4, some (wK 2), [], []⟩
private def witL1 : RewardDbLayout := witL0.settle (wK 2)
private def witL2 : RewardDbLayout := witL1.start (wK 7)
private def witSettleTx : RewardDbTxn :=
  ⟨[⟨wK 1, true⟩, ⟨wK 2, true⟩, ⟨wK 3, false⟩, ⟨wK 4, false⟩, ⟨wK 5, false⟩, ⟨wK 6, false⟩], [], ⟨#[3]⟩⟩
private def witStartTx : RewardDbTxn :=
  ⟨[⟨wK 1, true⟩, ⟨wK 7, true⟩, ⟨wK 9, false⟩, ⟨wK 10, false⟩, ⟨wK 3, false⟩, ⟨wK 11, false⟩,
    ⟨wK 12, false⟩, ⟨wK 8, false⟩, ⟨splTokenProgId, false⟩, ⟨wK 14, false⟩], [], ⟨#[1]⟩⟩

private theorem witS1 : stepOut witSettleTx witL0 (witDb 0) (wK 1) (wK 2) =
    some ((witDb 1).accts (wK 1), (witDb 1).accts (wK 2)) := by
  decide +kernel
private theorem witS2 : stepOut witStartTx witL1 (witDb 1) (wK 1) (wK 7) =
    some ((witDb 2).accts (wK 1), (witDb 2).accts (wK 7)) := by
  decide +kernel
private theorem witSizes :
    witSettleTx.metas.all (fun m =>
      decide (((witDb 0).acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true ∧
    witStartTx.metas.all (fun m =>
      decide (((witDb 1).acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

private theorem witInv0 : RewardDbInv witL0 (witDb 0) :=
  ⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
    fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
    (fun h => by cases h), (fun _ h => by cases h), Nat.zero_le _, by decide +kernel, List.nodup_nil, (fun _ => rfl),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
      fun _ h => Option.some.inj h ▸ by decide +kernel, (fun _ h => by cases h), (fun _ h => by cases h),
      by decide +kernel, by decide +kernel⟩⟩

private theorem witSettleSucceeds : witSettleTx.Succeeds witL0 (witDb 0) (witDb 1) :=
  wStepOk (k1 := wK 1) (k2 := wK 2) rfl witS1 fun k h1 h2 =>
    ⟨by simp [metaIsWritable, witSettleTx, List.any_cons, Ne.symm h1, Ne.symm h2],
      by simp only [witDb, h1, h2, ↓reduceIte, show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide]⟩

private theorem witSettleBound : witSettleTx.Bound witL0 (witDb 0) :=
  wBoundHelper (by decide +kernel) witSizes.1 rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A concrete persistent database executes a real, freshly serialized compiled settlement. -/
theorem rewardDbTrace_settle_witness :
    RewardDbInv witL0 (witDb 0) ∧ RewardDbTrace witL0 (witDb 0) witL1 (witDb 1) :=
  ⟨witInv0, (RewardDbTrace.refl _ _).step
    (.settleEpoch (tx := witSettleTx) (wK 2) rfl rfl (by decide +kernel) witSettleBound witSettleSucceeds)⟩

/-- Two real compiled transactions commit and reserialize different epoch pubkeys in slot one. -/
theorem rewardDbTrace_multi_tx_witness :
    RewardDbInv witL0 (witDb 0) ∧ RewardDbTrace witL0 (witDb 0) witL2 (witDb 2) ∧
    RewardDbInv witL2 (witDb 2) ∧ wK 7 ≠ wK 2 ∧
    witSettleTx.Succeeds witL0 (witDb 0) (witDb 1) ∧ witStartTx.Succeeds witL1 (witDb 1) (witDb 2) := by
  have inv2 : RewardDbInv witL2 (witDb 2) :=
    ⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      (fun h => by cases h),
      fun _ m => List.mem_singleton.mp m ▸
        ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩,
      by decide +kernel, by decide +kernel, List.nodup_nil, (fun _ => rfl),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun _ h => Option.some.inj h ▸ by decide +kernel, fun _ m => List.mem_singleton.mp m ▸ by decide +kernel,
        (fun _ h => by cases h), by decide +kernel, by decide +kernel⟩⟩
  have hS2 : witStartTx.Succeeds witL1 (witDb 1) (witDb 2) :=
    wStepOk (k1 := wK 1) (k2 := wK 7) rfl witS2 fun k h1 h7 =>
      ⟨by simp [metaIsWritable, witStartTx, List.any_cons, Ne.symm h1, Ne.symm h7],
        by simp only [witDb, h1, h7, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide]⟩
  have hB2 : witStartTx.Bound witL1 (witDb 1) :=
    wBoundHelper (by decide +kernel) witSizes.2 rfl
      (fun h => by cases (show (1 : UInt8) = 0 from h)) (fun h => by cases (show (1 : UInt8) = 0 from h))
      (fun _ => rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨witInv0, rewardDbTrace_settle_witness.2.step
    (.startEpoch (tx := witStartTx) (wK 7) rfl (by decide +kernel) rfl (by decide +kernel) hB2 hS2),
    inv2, by decide +kernel, witSettleSucceeds, hS2⟩

private def ceCfg : ByteArray :=
  baOfPieces [.u32 MAGIC_REWARD, .zeros 132, .pub (wK 8), .pub (wK 5), .pub (wK 4), .pub splTokenProgId,
    .zeros 32, .pub (wK 2), .zeros 32, .word 10, .zeros 32]
private def ceRec : ByteArray :=
  baOfPieces [.u32 MAGIC_BID, .zeros 4, .pub (wK 1), .pub (wK 2), .pub (wK 6), .zeros 8, .word 1]
private def ceDb : AccountDb :=
  { accts := fun k => some
      { key := k, owner := if k = wK 4 ∨ k = wK 5 ∨ k = wK 7 ∨ k = wK 8 then splTokenProgId else Pubkey.zero
        lamports := 1
        data := if k = wK 1 then ceCfg
          else if k = wK 2 then baOfPieces [.u32 MAGIC_EPOCH, .zeros 4, .pub (wK 1), .zeros 8,
            .word 10, .zeros 8, .word 1, .zeros 16, .word 1, .zeros 16]
          else if k = wK 3 ∨ k = wK 9 then ceRec
          else if k = wK 4 then baOfPieces [.pub (wK 5), .zeros 32, .word 1, .zeros 36, .u8 1, .zeros 56]
          else if k = wK 5 then baOfPieces [.zeros 45, .u8 1, .zeros 36]
          else if k = wK 7 then baOfPieces [.pub (wK 5), .pub (wK 6), .word 10, .zeros 36, .u8 1, .zeros 56]
          else if k = wK 8 then baOfPieces [.zeros 64, .word 10, .zeros 93] else ByteArray.empty }
    keysConsistent := fun _ _ h => congrArg ChainAcct.key (Option.some.inj h).symm }
private def ceL : RewardDbLayout := ⟨Pubkey.zero, wK 1, wK 8, wK 4, some (wK 2), [wK 9], []⟩
private def ceTx : RewardDbTxn :=
  ⟨[⟨wK 1, false⟩, ⟨wK 2, true⟩, ⟨wK 3, true⟩, ⟨wK 6, false⟩, ⟨wK 7, true⟩, ⟨wK 4, true⟩,
    ⟨wK 5, false⟩, ⟨splTokenProgId, false⟩], [wK 6], ⟨#[2, 1, 0, 0, 0, 0, 0, 0, 0]⟩⟩
private def ceOut : Option TypedRewardTraceInv.Epoch :=
  match RewardModule.dispatch ACC_MEM_LO (ceTx.serialize ceL ceDb) with
  | .ok () post => some (dbEpoch (commitTx ceDb ceTx.metas ceTx.signers post) (wK 2) [wK 3, wK 9])
  | .err _ _ => none
private theorem ceRes : ceOut = some ⟨10, 2, 0, 0, 0, 0, [2, 1]⟩ := by decide +kernel
private theorem ceSizes :
    ceTx.metas.all (fun m =>
      decide ((ceDb.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) = true := by
  decide +kernel

/-- Ownership and vault binding alone do not make arbitrary receipt lists complete. -/
theorem rewardDbStep_receipt_tracking_counterexample :
    ∃ L c L' c', RewardDbStep L c L' c' ∧ RewardDbInv L c ∧ ¬ RewardDbInv L' c' := by
  have inv0 : RewardDbInv ceL ceDb :=
    ⟨by decide +kernel, fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ h => Option.some.inj h ▸ by decide +kernel,
      fun _ h => by cases Option.some.inj h
                    decide +kernel,
      (fun h => by cases h), (fun _ h => by cases h), Nat.zero_le _, by decide +kernel, by decide +kernel,
      (fun h => by cases h),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel),
        fun _ h => Option.some.inj h ▸ by decide +kernel, (fun _ h => by cases h),
        fun _ m => List.mem_singleton.mp m ▸ by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  have bd : ceTx.Bound ceL ceDb := wBoundHelper (by decide +kernel) ceSizes rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hRun : ∃ post, RewardModule.dispatch ACC_MEM_LO (ceTx.serialize ceL ceDb) = .ok () post := by
    have h := ceRes
    unfold ceOut at h
    cases run : RewardModule.dispatch ACC_MEM_LO (ceTx.serialize ceL ceDb) with
    | ok v post =>
      cases v
      exact ⟨post, rfl⟩
    | err _ _ =>
      rw [run] at h
      cases h
  have hEp : dbEpoch (ceTx.execute ceL ceDb) (wK 2) [wK 3, wK 9] = ⟨10, 2, 0, 0, 0, 0, [2, 1]⟩ := by
    obtain ⟨post, run⟩ := hRun
    have h := ceRes
    unfold ceOut at h
    rw [run] at h
    have s : ceTx.Succeeds ceL ceDb (commitTx ceDb ceTx.metas ceTx.signers post) := ⟨rfl, post, run, rfl⟩
    rw [s.execute]
    exact Option.some.inj h
  refine ⟨ceL, ceDb, ceL.bid (wK 3), ceTx.execute ceL ceDb,
    .submitBid (tx := ceTx) (wK 2) (wK 3) rfl rfl rfl rfl bd (wExecOk rfl hRun), inv0, fun inv => ?_⟩
  have acct := (inv.activeAccounting (wK 2) rfl).2.2.2
  change (dbEpoch (ceTx.execute ceL ceDb) (wK 2) [wK 3, wK 9]).unclaimed.sum =
    (dbEpoch (ceTx.execute ceL ceDb) (wK 2) [wK 3, wK 9]).totalBids at acct
  rw [hEp] at acct
  change 3 = 2 at acct
  omega

/-- Trace preservation needs a receipt-tracking condition in addition to ownership and key binding. -/
theorem rewardDbTrace_receipt_tracking_obstruction :
    ¬ (∀ {L c L' c'}, RewardDbInv L c → RewardDbTrace L c L' c' → RewardDbInv L' c') := fun preserves =>
  let ⟨L, c, _, _, step, inv, fails⟩ := rewardDbStep_receipt_tracking_counterexample
  fails (preserves inv ((RewardDbTrace.refl L c).step step))

end Percolator.Verify.AbstractRewardAccountWitnesses

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardAccountWitnesses."
