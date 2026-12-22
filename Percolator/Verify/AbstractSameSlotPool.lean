import Percolator.Verify.AbstractSameSlotPoolInsWithdraw
import Percolator.Verify.AbstractSameSlotPoolVaultWithdraw
import Percolator.Verify.TypedSameSlotPoolZeroDelay

/-!
Top-level compiled same-slot atomic extraction theorems (Issue #138):
`poolLedger_step`, `timing_step`, `rights_step`, `fresh_slot_payout`, `fresh_slot_net`.
-/
namespace Percolator.Verify.AbstractSameSlotPool
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace TypedShareLedgerOps TypedShareLedgerVault TypedShareLedgerVaultTrace
open Percolator.Verify.TypedSameSlotPoolTypes TypedSameSlotPoolTrace AbstractSameSlotPoolInsWithdraw
open Percolator.Verify.AbstractSameSlotPoolVaultWithdraw

private theorem external_pool_data {p : Pool} {ext : Pubkey} {c d : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop} (inv : PoolLedger p c)
    (hne : ext ≠ p.program) (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c d) :
    (d.acctOrEmpty p.key).data = (c.acctOrEmpty p.key).data := by
  cases hk : p.kind with
  | insurance | buffer => simp only [PoolLedger, hk] at inv
                          obtain ⟨_, _, _, hInv⟩ := inv
                          exact (external_owned_data hne run hInv.poolOwned hInv.poolPresent).2
  | vault => simp only [PoolLedger, hk] at inv
             obtain ⟨_, _, hInv⟩ := inv
             exact (external_owned_data hne run hInv.vaultOwned hInv.vaultPresent).2
private theorem external_receipt_eq {p : Pool} {ext : Pubkey} {c d : Chain}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop} (hne : ext ≠ p.program)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c d) (r : Pubkey) :
    receipt p d r = receipt p c r := by
  have helper (layout : ReceiptLayout) (ownOff sOff pOff lOff uOff : Nat) :
      (if (liveReceiptB layout p.program p.key d r && (byteArrayReadPubkey (d.acctOrEmpty r).data ownOff ==
          p.owner)) = true then ReceiptClock.mk (byteArrayReadU64 (d.acctOrEmpty r).data sOff).toNat
          (byteArrayReadU64 (d.acctOrEmpty r).data pOff).toNat (byteArrayReadU64 (d.acctOrEmpty r).data lOff).toNat
          (byteArrayReadU64 (d.acctOrEmpty r).data uOff).toNat else ReceiptClock.mk 0 0 0 0) =
      (if (liveReceiptB layout p.program p.key c r && (byteArrayReadPubkey (c.acctOrEmpty r).data ownOff ==
          p.owner)) = true then ReceiptClock.mk (byteArrayReadU64 (c.acctOrEmpty r).data sOff).toNat
          (byteArrayReadU64 (c.acctOrEmpty r).data pOff).toNat (byteArrayReadU64 (c.acctOrEmpty r).data lOff).toNat
          (byteArrayReadU64 (c.acctOrEmpty r).data uOff).toNat else ReceiptClock.mk 0 0 0 0) := by
    have hiff : liveReceiptB layout p.program p.key d r = true ↔ liveReceiptB layout p.program p.key c r = true :=
      (liveReceiptB_iff ..).trans ((external_liveReceipt_iff hne run).trans (liveReceiptB_iff ..).symm)
    by_cases hc : liveReceiptB layout p.program p.key c r = true
    · obtain ⟨a, ha, hown, _, _, _⟩ := (liveReceiptB_iff ..).mp hc
      have hownE : (c.acctOrEmpty r).owner = p.program := by
        simp only [Chain.acctOrEmpty, ha]
        exact hown
      have hdat := (external_owned_data hne run hownE ⟨a, ha⟩).2
      simp only [hc, hiff.mpr hc, hdat, Bool.true_and]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.eq_false_iff.mpr fun h => hc (hiff.mp h),
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold receipt
  dsimp only
  cases p.kind with
  | insurance | buffer =>
      exact helper insReceiptLayout InsRecOff.owner.toNat InsRecOff.shares.toNat
        InsRecOff.pendingWithdrawShares.toNat InsRecOff.lastDepositSlot.toNat InsRecOff.withdrawUnlockSlot.toNat
  | vault =>
      exact helper vaultReceiptLayout PvRecOff.owner.toNat PvRecOff.shares.toNat
        PvRecOff.pendingWithdrawShares.toNat PvRecOff.lastDepositSlot.toNat PvRecOff.withdrawUnlockSlot.toNat
private theorem poolLedger_of_accts_eq {p : Pool} {c d : Chain}
    (haccts : d.accts = c.accts) (inv : PoolLedger p c) : PoolLedger p d := by
  have hempty : ∀ k, d.acctOrEmpty k = c.acctOrEmpty k := fun k => by simp only [Chain.acctOrEmpty, haccts]
  cases hk : p.kind with
  | insurance | buffer =>
      simp only [PoolLedger, hk] at inv ⊢
      obtain ⟨hkind, keys, dead, hInv⟩ := inv
      have hlive : ∀ k, isLiveReceiptFor insReceiptLayout p.program p.key d k ↔
          isLiveReceiptFor insReceiptLayout p.program p.key c k := fun k => by simp only [isLiveReceiptFor, haccts]
      have hsum : insSharesSum d keys = insSharesSum c keys :=
        sumMap_congr (fun k _ => by simp only [insSharesOf, hempty])
      exact ⟨hempty p.key ▸ hkind, keys, dead, ⟨hInv.receipts.nodup,
          fun k h => (hlive k).mpr (hInv.receipts.sound k h), fun k h => hInv.receipts.complete k ((hlive k).mp h)⟩,
        by simpa only [haccts] using hInv.poolPresent, by simpa only [hempty] using hInv.poolOwned,
        by simpa only [isLiveInsPool, haccts] using hInv.poolLive,
        hsum ▸ by simpa only [insTotalShares, hempty] using hInv.totalShares_eq,
        by simpa only [insTotalShares, hempty] using hInv.phase,
        fun k hm => by simpa only [insPendingOf, insSharesOf, hempty] using hInv.pending_le k hm,
        fun k hm hp => by simpa only [insDelayOf, insPendingOf, hempty] using
          hInv.pending_delay k hm (by simpa only [insPendingOf, hempty] using hp)⟩
  | vault =>
      simp only [PoolLedger, hk] at inv ⊢
      obtain ⟨keys, dead, hInv⟩ := inv
      have hlive : ∀ k, isLiveReceiptFor vaultReceiptLayout p.program p.key d k ↔
          isLiveReceiptFor vaultReceiptLayout p.program p.key c k := fun k => by simp only [isLiveReceiptFor, haccts]
      have hsum : vaultSharesSum d keys = vaultSharesSum c keys :=
        sumMap_congr (fun k _ => by simp only [vaultSharesOf, hempty])
      have hpsum : vaultPendingSum d keys = vaultPendingSum c keys :=
        sumMap_congr (fun k _ => by simp only [vaultPendingOf, hempty])
      exact ⟨keys, dead, ⟨hInv.receipts.nodup,
          fun k h => (hlive k).mpr (hInv.receipts.sound k h), fun k h => hInv.receipts.complete k ((hlive k).mp h)⟩,
        by simpa only [haccts] using hInv.vaultPresent, by simpa only [hempty] using hInv.vaultOwned,
        by simpa only [isLiveVault, haccts] using hInv.vaultLive,
        hsum ▸ by simpa only [vaultTotalShares, hempty] using hInv.totalShares_eq,
        by simpa only [vaultTotalShares, hempty] using hInv.phase,
        hpsum ▸ by simpa only [vaultTotalPendingShares, hempty] using hInv.totalPendingShares_eq,
        fun k hm => by simpa only [vaultPendingOf, vaultSharesOf, hempty] using hInv.pending_le k hm⟩
theorem poolLedger_step {p : Pool} {c d : Chain} {f : Flow} (inv : PoolLedger p c)
    (h : PoolFlowStep p c d f) (ht : (timing p c).protectedPool) : PoolLedger p d := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ => exact (ins_dispatch_step kindOk ht bounds env inv).2.1
  | vaultExecute kindOk c metas signers ix hCpi bounds env noSettle =>
      simp only [PoolLedger, kindOk] at inv ⊢
      obtain ⟨keys, dead, hInv⟩ := inv
      obtain ⟨keys', dead', hInv', _, _⟩ := vault_compiled_step_preserves
        (TypedShareLedgerVaultWithdrawFinal.VaultCompiledStepNoSelf.execute c metas signers ix hCpi bounds env
          noSettle) hInv
      exact ⟨keys', dead', hInv'⟩
  | external ext different _ _ _ run _ =>
      have hpd := external_pool_data inv different run
      cases hk : p.kind with
      | insurance | buffer => simp only [PoolLedger, hk] at inv ⊢
                              obtain ⟨hk', keys, dead, hInv⟩ := inv
                              exact ⟨hpd ▸ hk', keys, dead, ins_external_preserves different run hInv⟩
      | vault => simp only [PoolLedger, hk] at inv ⊢
                 obtain ⟨keys, dead, hInv⟩ := inv
                 exact ⟨keys, dead, vault_external_preserves different run hInv⟩
  | frame accounts _ => exact poolLedger_of_accts_eq accounts inv
theorem timing_step {p : Pool} {c d : Chain} {f : Flow} (inv : PoolLedger p c)
    (h : PoolFlowStep p c d f) (ht : (timing p c).protectedPool) : timing p d = timing p c := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ => exact (ins_dispatch_step kindOk ht bounds env inv).1
  | vaultExecute kindOk _ _ _ _ _ bounds env noSettle =>
      exact (vault_dispatch_step kindOk bounds env noSettle ht inv).1
  | external ext different _ _ _ run _ =>
      have hpd := external_pool_data inv different run
      unfold timing
      cases p.kind
      all_goals simp only [hpd]
  | frame accounts _ => exact timing_eq_of_acct_eq (congrFun accounts p.key)
theorem rights_step {p : Pool} {c d : Chain} {f : Flow} (inv : PoolLedger p c) (h : PoolFlowStep p c d f)
    (hs : c.slot = d.slot) (ht : (timing p c).protectedPool) (r : Pubkey) :
    rights p d r + (if f.receipt = r then f.burn else 0) ≤ rights p c r := by
  cases h with
  | insExecute kindOk _ _ _ _ _ bounds env _ => exact (ins_dispatch_step kindOk ht bounds env inv).2.2 r
  | vaultExecute kindOk _ _ _ _ _ bounds env noSettle =>
      exact (vault_dispatch_step kindOk bounds env noSettle ht inv).2 r
  | external ext different _ _ _ run sameSlot =>
      simp only [ite_self, Nat.add_zero]
      unfold rights
      rw [timing_step inv (PoolFlowStep.external ext different _ _ _ run sameSlot) ht, ← hs,
        external_receipt_eq different run r]
      exact Nat.le_refl _
  | frame accounts _ =>
      simp only [ite_self, Nat.add_zero]
      unfold rights
      rw [timing_eq_of_acct_eq (congrFun accounts p.key), ← hs, receipt_eq_of_acct_eq (p := p) (congrFun accounts r)]
      exact Nat.le_refl _
private theorem trace_invariants {p : Pool} {c d : Chain} {fs : List Flow} (inv : PoolLedger p c)
    (h : PoolSlotTrace p c d fs) (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    PoolLedger p d ∧ timing p d = timing p c ∧ (∀ r, rights p d r = 0) ∧
      (∀ f ∈ fs, f.burn = 0 ∧ f.payout = 0) := by
  induction h with
  | refl => exact ⟨inv, rfl, fresh, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | @snoc c1 c2 fs1 f tr step ih =>
      obtain ⟨inv1, tim1, fresh1, zero1⟩ := ih
      have ht1 : (timing p c1).protectedPool := tim1 ▸ ht
      have hburn : f.burn = 0 := by
        have hr := rights_step inv1 step step.slot_eq ht1 f.receipt
        simp only [ite_true, fresh1 f.receipt] at hr
        omega
      refine ⟨poolLedger_step inv1 step ht1, (timing_step inv1 step ht1).trans tim1, fun r => by
        have hr := rights_step inv1 step step.slot_eq ht1 r
        rw [fresh1 r] at hr
        omega, fun g hg => (List.mem_append.mp hg).elim (zero1 g) fun hg2 =>
          (List.mem_singleton.mp hg2) ▸ ⟨hburn, step.burn_zero_payout_zero hburn⟩⟩
/-- Main #138 theorem (payout = 0): protected pool + fresh participant yields 0 same-slot payout. -/
theorem fresh_slot_payout {p : Pool} {c d : Chain} {fs : List Flow} (inv : PoolLedger p c)
    (h : PoolSlotTrace p c d fs) (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    (fs.map Flow.payout).sum = 0 := by
  have hall := (trace_invariants inv h ht fresh).2.2.2
  clear inv h ht fresh
  induction fs with
  | nil => rfl
  | cons f rest ih => simp only [List.map_cons, List.sum_cons, (hall f (List.mem_cons_self ..)).2,
      ih (fun g hg => hall g (List.mem_cons_of_mem f hg)), Nat.zero_add]
/-- Main #138 theorem (net ≤ 0): total same-slot payout never exceeds total same-slot deposits. -/
theorem fresh_slot_net {p : Pool} {c d : Chain} {fs : List Flow} (inv : PoolLedger p c)
    (h : PoolSlotTrace p c d fs) (ht : (timing p c).protectedPool) (fresh : ∀ r, rights p c r = 0) :
    (fs.map Flow.payout).sum ≤ (fs.map Flow.deposit).sum :=
  fresh_slot_payout inv h ht fresh ▸ Nat.zero_le _
end Percolator.Verify.AbstractSameSlotPool
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPool."