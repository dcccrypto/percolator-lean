import Percolator.Verify.TypedVaultQueueNiCommit
import LeanSVM.Verify.Hygiene

/-!
# Compiled `PercolatorVault.dispatch` Withdraw-Queue Non-Interference Trace (Issue #134)

Closes Issue #134 for `PercolatorVault`: states and proves exact prorated queued
payout non-interference
  `proratedClaimPayout burn (vaultCapNav c0 vaultPfl) (vaultTotalShares c0 vault) exitCap p`
  `≤ proratedClaimPayout burn (vaultCapNav c1 vaultPfl) (vaultTotalShares c1 vault) exitCap p`
for a matured withdraw receipt over compiled `PercolatorVault.dispatch` + compiled
Core `handleDepositCollateral` traces (other LPs' 10-account Op 2 deposits,
Op 3 instant/queued withdrawals, Op 5 requests, Op 6 cancels, invalid txs, read-only
ops, compiled Core `DepositCollateral`, and slot ticks), while keeping the protected
receipt byte-for-byte untouched and matured.
-/

namespace Percolator.Verify.TypedVaultQueueNiTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedWithdrawQueueNi
open Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiDeposit
open Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueNiDepositCommit
open Percolator.Verify.TypedVaultQueueNiCommit

/-- Compiled step relation over real `Chain` states for `PercolatorVault`
withdraw-queue non-interference. Every step is backed by a compiled handler proof. -/
inductive CompiledVaultQueueStep (vaultProgId percProgId vault vaultPfl rKey : Pubkey) :
    Chain → Chain → Prop where
  | vaultDeposit {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey)
      (hSpec : ∀ post, PercolatorVault.dispatch ACC_MEM_LO
        (serializeTxWithLinkedCpi c metas sg ix vaultProgId hCpi [pubkeyToBytes percProgId]) =
          .ok () post →
        VaultDepositCommitSpec vaultProgId percProgId vault vaultPfl c metas sg ix hCpi post) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c
        (executeChainTxnWithLinkedCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi
          [pubkeyToBytes percProgId])
  | vaultWithdraw {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas sg ix) (nonempty : 0 < ix.size)
      (opcode : byteArrayRead ix 0 = 3)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey)
      (hK0 : (metas[0]?).map TxAccMeta.key = some vault)
      (hK5 : (metas[5]?).map TxAccMeta.key = some vaultPfl)
      (hCpiOk : VaultWithdrawCpiContract vaultProgId percProgId vault vaultPfl c metas sg ix hCpi) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c
        (executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi)
  | vaultQueueOp {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hDisj : percProgId ≠ vaultProgId)
      (bounds : AgaveTxBounds c metas sg ix)
      (kind : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨
        10 ≤ byteArrayRead ix 0)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c
        (executeChainTxnWithCpi c vaultProgId PercolatorVault.dispatch metas sg ix hCpi)
  | vaultReadOnlyOp {c : Chain} (progId : Pubkey) (handler : Ptr → SolanaM Unit)
      (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (hRO : ∀ m ∈ metas, m.isWritable = true →
        m.key ≠ vault ∧ m.key ≠ vaultPfl ∧ m.key ≠ rKey) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c
        (executeChainTxnWithCpi c progId handler metas sg ix hCpi)
  | coreDeposit {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler)
      (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave percProgId hCpi)
      (hNe22 : percProgId ≠ splToken2022ProgId)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ vault)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey)
      (hPflKey : (metas[1]?).map TxAccMeta.key = some vaultPfl) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c
        (executeChainTxnWithCpi c percProgId Percolator.Core.VaultOps.handleDepositCollateral
          metas sg ix hCpi)
  | slotTick {c c' : Chain} (hSlot : c.slot ≤ c'.slot) (hAccts : c'.accts = c.accts) :
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c c'

/-- Multi-step compiled trace relation for `PercolatorVault` withdraw-queue NI. -/
inductive CompiledVaultQueueTrace (vaultProgId percProgId vault vaultPfl rKey : Pubkey) :
    Chain → Chain → Prop where
  | refl (c : Chain) : CompiledVaultQueueTrace vaultProgId percProgId vault vaultPfl rKey c c
  | snoc {c0 c1 c2 : Chain} :
      CompiledVaultQueueTrace vaultProgId percProgId vault vaultPfl rKey c0 c1 →
      CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c1 c2 →
      CompiledVaultQueueTrace vaultProgId percProgId vault vaultPfl rKey c0 c2

/-- Single-step invariant and NAV-per-share monotonicity for `CompiledVaultQueueStep`. -/
theorem compiledVaultQueueStep_preserves {vaultProgId percProgId vault vaultPfl rKey : Pubkey}
    {c c' : Chain} (live : VaultLive vaultProgId percProgId vault vaultPfl c)
    (step : CompiledVaultQueueStep vaultProgId percProgId vault vaultPfl rKey c c') :
    VaultLive vaultProgId percProgId vault vaultPfl c' ∧
      c'.accts rKey = c.accts rKey ∧ c.slot ≤ c'.slot ∧
      vaultCapNav c vaultPfl * vaultTotalShares c' vault ≤
        vaultCapNav c' vaultPfl * vaultTotalShares c vault := by
  cases step with
  | vaultDeposit metas sg ix hCpi hRecRO hSpec =>
    obtain ⟨hL, hRat⟩ := vault_deposit_commit_preserves live hSpec
    exact ⟨hL, executeChainTxnWithLinkedCpi_readOnly_eq c vaultProgId
        PercolatorVault.dispatch metas sg ix hCpi [pubkeyToBytes percProgId] hRecRO,
      by rw [executeChainTxnWithLinkedCpi_slot_eq]
         exact Nat.le_refl _, hRat⟩
  | vaultWithdraw metas sg ix hCpi bounds nonempty opcode hRecRO hK0 hK5 hCpiOk =>
    obtain ⟨hL, hRat⟩ := vault_withdraw_commit_preserves live bounds nonempty opcode hK0 hK5 hCpiOk
    exact ⟨hL, TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c vaultProgId
        PercolatorVault.dispatch metas sg ix hCpi hRecRO,
      by rw [executeChainTxnWithCpi_slot_eq]
         exact Nat.le_refl _, hRat⟩
  | vaultQueueOp metas sg ix hCpi hDisj bounds kind hRecRO =>
    obtain ⟨hL, hSh, hNav⟩ := vault_queue_dispatch_preserves hDisj bounds kind live
    exact ⟨hL, TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c vaultProgId
        PercolatorVault.dispatch metas sg ix hCpi hRecRO,
      by rw [executeChainTxnWithCpi_slot_eq]
         exact Nat.le_refl _,
      by rw [hSh, hNav]
         exact Nat.le_refl _⟩
  | vaultReadOnlyOp progId handler metas sg ix hCpi hRO =>
    have hV := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c progId handler metas sg ix
      hCpi (fun m hm hw => (hRO m hm hw).1)
    have hP := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c progId handler metas sg ix
      hCpi (fun m hm hw => (hRO m hm hw).2.1)
    have hR := TypedQueueNiMath.executeChainTxnWithCpi_readOnly_eq c progId handler metas sg ix
      hCpi (fun m hm hw => (hRO m hm hw).2.2)
    have hSh : vaultTotalShares (executeChainTxnWithCpi c progId handler metas sg ix hCpi) vault =
        vaultTotalShares c vault := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [hV]
    have hNav : vaultCapNav (executeChainTxnWithCpi c progId handler metas sg ix hCpi) vaultPfl =
        vaultCapNav c vaultPfl := by
      unfold vaultCapNav Chain.acctOrEmpty
      rw [hP]
    have hLV : isLiveVault vaultProgId
        (executeChainTxnWithCpi c progId handler metas sg ix hCpi) vault := by
      obtain ⟨a, ha, h1, h2, h3⟩ := live.1
      exact ⟨a, hV.trans ha, h1, h2, h3⟩
    have hLP : isLiveVaultPfl percProgId
        (executeChainTxnWithCpi c progId handler metas sg ix hCpi) vaultPfl := by
      obtain ⟨a, ha, h1, h2, h3⟩ := live.2.1
      exact ⟨a, hP.trans ha, h1, h2, h3⟩
    exact ⟨⟨hLV, hLP, hSh ▸ live.2.2⟩, hR,
      by rw [executeChainTxnWithCpi_slot_eq]
         exact Nat.le_refl _,
      by rw [hSh, hNav]
         exact Nat.le_refl _⟩
  | coreDeposit metas sg ix hCpi hB hPol hNe22 hVaultRO hRecRO hPflKey =>
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : Percolator.Core.VaultOps.handleDepositCollateral ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix percProgId hCpi) with
    | err _ _ => exact ⟨live, rfl, Nat.le_refl _, Nat.le_refl _⟩
    | ok res post =>
      cases res
      obtain ⟨hRec, hV, hLP, hNav, hSh⟩ := core_depositCollateral_vault_ni hB hPol hNe22 run
        hVaultRO hRecRO hPflKey
      have hLV : isLiveVault vaultProgId (commitTx c metas sg post) vault := by
        obtain ⟨a, ha, h1, h2, h3⟩ := live.1
        exact ⟨a, hV.trans ha, h1, h2, h3⟩
      refine ⟨⟨hLV, hLP, hSh ▸ live.2.2⟩, hRec, Nat.le_refl _, ?_⟩
      rw [hSh]
      exact Nat.mul_le_mul_right _ hNav
  | slotTick hSlot hAccts =>
    have hLV : isLiveVault vaultProgId c' vault := by
      obtain ⟨a, ha, h1, h2, h3⟩ := live.1
      exact ⟨a, by rw [hAccts]
                   exact ha, h1, h2, h3⟩
    have hLP : isLiveVaultPfl percProgId c' vaultPfl := by
      obtain ⟨a, ha, h1, h2, h3⟩ := live.2.1
      exact ⟨a, by rw [hAccts]
                   exact ha, h1, h2, h3⟩
    have hSh : vaultTotalShares c' vault = vaultTotalShares c vault := by
      unfold vaultTotalShares Chain.acctOrEmpty
      rw [hAccts]
    have hNav : vaultCapNav c' vaultPfl = vaultCapNav c vaultPfl := by
      unfold vaultCapNav Chain.acctOrEmpty
      rw [hAccts]
    exact ⟨⟨hLV, hLP, hSh ▸ live.2.2⟩, congrFun hAccts rKey, hSlot,
      by rw [hSh, hNav]
         exact Nat.le_refl _⟩

/-- **Headline Theorem (Issue #134 — `PercolatorVault` Compiled Payout Non-Interference):**
Across any compiled `PercolatorVault.dispatch` + compiled Core `DepositCollateral` trace
where other users' transactions never make the protected matured receipt `rKey` writable:
1. `VaultLive` is preserved.
2. The protected receipt account is byte-for-byte unchanged (`c1.accts rKey = c0.accts rKey`,
   preserving `ProtectedVaultReceipt`) and remains matured (`Matured`).
3. For any burn `burn`, the exact prorated queued claimable payout
   `min(floor(burn * nav / totalShares), floor(burn * exitCap / pending))` never shrinks
   (specializing to `min(floor(p * nav / totalShares), exitCap)` when `burn = p > 0`). -/
theorem compiled_vault_queue_ni {vaultProgId percProgId vault vaultPfl rKey pOwner : Pubkey}
    {c0 c1 : Chain} {sh p burn unlock exitCap lastDep cd : Nat}
    (live0 : VaultLive vaultProgId percProgId vault vaultPfl c0)
    (rec0 : ProtectedVaultReceipt c0 vaultProgId vault rKey pOwner sh p unlock exitCap lastDep)
    (mat0 : Matured unlock lastDep cd c0.slot.toNat)
    (trace : CompiledVaultQueueTrace vaultProgId percProgId vault vaultPfl rKey c0 c1) :
    VaultLive vaultProgId percProgId vault vaultPfl c1 ∧
      c1.accts rKey = c0.accts rKey ∧
      ProtectedVaultReceipt c1 vaultProgId vault rKey pOwner sh p unlock exitCap lastDep ∧
      Matured unlock lastDep cd c1.slot.toNat ∧
      proratedClaimPayout burn (vaultCapNav c0 vaultPfl) (vaultTotalShares c0 vault) exitCap p ≤
        proratedClaimPayout burn (vaultCapNav c1 vaultPfl) (vaultTotalShares c1 vault) exitCap p := by
  suffices h : VaultLive vaultProgId percProgId vault vaultPfl c1 ∧
      c1.accts rKey = c0.accts rKey ∧ c0.slot ≤ c1.slot ∧
      vaultCapNav c0 vaultPfl * vaultTotalShares c1 vault ≤
        vaultCapNav c1 vaultPfl * vaultTotalShares c0 vault by
    obtain ⟨hL1, hRecEq, hSl, hRat⟩ := h
    exact ⟨hL1, hRecEq, protectedVaultReceipt_of_acct_eq rec0 hRecEq,
      matured_of_slot_le mat0 hSl, proratedClaimPayout_mono_of_ratio live0.2.2 hL1.2.2 hRat⟩
  induction trace with
  | refl => exact ⟨live0, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | snoc _ step ih =>
    obtain ⟨hL1, hRec1, hSl1, hRat1⟩ := ih
    obtain ⟨hL2, hRec2, hSl2, hRat2⟩ := compiledVaultQueueStep_preserves hL1 step
    exact ⟨hL2, hRec2.trans hRec1, Nat.le_trans hSl1 hSl2, ratio_trans hL1.2.2 hRat1 hRat2⟩

#print axioms compiledVaultQueueStep_preserves
#print axioms compiled_vault_queue_ni

end Percolator.Verify.TypedVaultQueueNiTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiTrace."
