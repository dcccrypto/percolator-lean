import Percolator.Verify.AbstractVaultQueueLivePin
import Percolator.Verify.TypedVaultQueueNiSteps
import LeanSVM.Verify.Hygiene

/-!
# Vault Queue Ops (Op 5 / Op 6 / invalid) Preserve `VaultLiveBound`
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueLiveQueueOp

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open TypedShareLedgerTrace TypedShareLedgerVault TypedQueueNiMath TypedVaultLpDelta AbstractOpenOwnerBase
open TypedVaultLpStepProof TypedVaultQueueNiSteps TypedVaultQueueLiveMath AbstractVaultQueueLivePin

theorem vault_cancel_preserves_pin {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hLive : VaultLiveBound cfg c) (run : handleCancelWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix
    cfg.vaultProgId hCpi) = .ok () t) : VaultConfigPinned cfg (commitTx c metas sg t) := by
  have room : 41 ≤ (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).stackSp.toNat := by
    change 41 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨vault, receipt, owner, slice, pid, parsed, _, vowned, vlen, vmagic,
    rowned, rlen, rmagic, _, effect⟩ := vault_cancel_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix cfg.vaultProgId hCpi bounds
  obtain ⟨_, count, rfl, rfl, _, _, rfl, nd0, nd1, nd2⟩ := valid.parseStrict3_ok parsed
  let b : TxSlotBundle c metas sg ix cfg.vaultProgId (0 + 3) := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using count
    hNonDup := fun i _ => by
      have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hc with h | h | h
      · simpa only [h] using nd0
      · simpa only [h] using nd1
      · simpa only [h] using nd2 }
  exact queue_pin_of_slots b (fun _ => rfl) hLive vowned vlen vmagic rowned rlen rmagic
    (fun hv hr hd hh => ⟨(effect hv hr hd hh).1, (effect hv hr hd hh).2.1⟩)

theorem vault_request_preserves_pin {cfg : VaultLpConfig} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hLive : VaultLiveBound cfg c) (run : handleRequestWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas sg ix
    cfg.vaultProgId hCpi) = .ok () t) : VaultConfigPinned cfg (commitTx c metas sg t) := by
  have room : 272 ≤ (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi).stackSp.toNat := by
    change 272 ≤ STACK_MEM_HI.toNat
    decide
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    _, vowned, vlen, vmagic, rowned, rlen, rmagic, _, effect⟩ :=
    vault_request_effect room (Nat.le_refl _) run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas sg ix cfg.vaultProgId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have hLen5 : 5 ≤ (txAccSpecs c metas sg).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
    exact count
  rw [valid.nextCursor_at (by omega)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega)] at c4
  cases c4
  let b : TxSlotBundle c metas sg ix cfg.vaultProgId (2 + 3) := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using hLen5
    hNonDup := fun i _ => by
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have hc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases hc with h | h | h | h | h
      all_goals simp [h] }
  exact queue_pin_of_slots b (fun _ => rfl) hLive vowned vlen vmagic rowned rlen rmagic
    (fun hv hr hd hh => ⟨(effect hv hr hd hh).1, (effect hv hr hd hh).2.1⟩)

theorem vault_queue_dispatch_preserves_bound {cfg : VaultLpConfig} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix)
    (opKind : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ byteArrayRead ix 0)
    (hLive : VaultLiveBound cfg c) :
    let c' := executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi
    VaultLiveBound cfg c' ∧ vaultTotalShares c' cfg.vaultKey = vaultTotalShares c cfg.vaultKey ∧
      vaultCapNav c' cfg.lpPflKey = vaultCapNav c cfg.lpPflKey := by
  have hBasic := vault_queue_dispatch_preserves (hCpi := hCpi) cfg.hVaultNeCore.symm bounds opKind hLive.1
  have openOfEff : ∀ {c' : Chain}, Nonempty (VaultQueueEffect cfg.vaultProgId c c') →
      OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c' cfg.lpPflKey := by
    intro c' ⟨e⟩
    obtain ⟨pa, hpa, pOwn, _, _⟩ := hLive.1.2.1
    have hNe : ¬ (cfg.lpPflKey = e.vault ∨ cfg.lpPflKey = e.receipt) := by
      rintro (hEq | hEq)
      · exact cfg.hVaultNeCore.symm
          (pOwn.symm.trans ((Option.some.inj ((hEq ▸ hpa).symm.trans e.oldVault)) ▸ e.vaultOwner))
      · exact cfg.hVaultNeCore.symm (pOwn.symm.trans ((Option.some.inj ((hEq ▸ hpa).symm.trans e.oldRec)) ▸ e.recOwner))
    obtain ⟨pa', hpa', hOwn', hData', _⟩ := e.frame.present cfg.lpPflKey pa hNe hpa
    exact openPortfolio_of_owner_data hLive.2.1 hpa hpa' hOwn' hData'
  dsimp only
  rcases opKind with h0 | h5 | h6 | h9
  · rw [vault_compiled_invalid_eq bounds (Or.inl h0)]
    exact ⟨hLive, rfl, rfl⟩
  · by_cases hsz : ix.size = 0
    · rw [vault_compiled_invalid_eq bounds (Or.inl hsz)]
      exact ⟨hLive, rfl, rfl⟩
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        c metas sg ix cfg.vaultProgId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix cfg.vaultProgId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, h5] at read
      unfold executeChainTxnWithCpi at hBasic ⊢
      dsimp only at hBasic ⊢
      cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) with
      | err _ _ => exact ⟨hLive, rfl, rfl⟩
      | ok res post =>
        cases res
        simp only [run] at hBasic
        have hReq := vault_dispatch_request_run parsed read run
        exact ⟨⟨hBasic.1, openOfEff (vault_request_commit_effect bounds hReq),
          vault_request_preserves_pin bounds hLive hReq⟩, hBasic.2.1, hBasic.2.2⟩
  · by_cases hsz : ix.size = 0
    · rw [vault_compiled_invalid_eq bounds (Or.inl hsz)]
      exact ⟨hLive, rfl, rfl⟩
    · have parsed := (serializeTxWithCpi_valid_input_of_bounds
        c metas sg ix cfg.vaultProgId hCpi bounds).parseIxOnly_valid
      have read := ChainLiveness.serializeTx_ix_readU8 c metas sg ix cfg.vaultProgId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, h6] at read
      unfold executeChainTxnWithCpi at hBasic ⊢
      dsimp only at hBasic ⊢
      cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix cfg.vaultProgId hCpi) with
      | err _ _ => exact ⟨hLive, rfl, rfl⟩
      | ok res post =>
        cases res
        simp only [run] at hBasic
        have hCan := vault_dispatch_cancel_run parsed read run
        exact ⟨⟨hBasic.1, openOfEff (vault_cancel_commit_effect bounds hCan),
          vault_cancel_preserves_pin bounds hLive hCan⟩, hBasic.2.1, hBasic.2.2⟩
  · rw [vault_compiled_invalid_eq bounds (Or.inr h9)]
    exact ⟨hLive, rfl, rfl⟩

end Percolator.Verify.AbstractVaultQueueLiveQueueOp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveQueueOp."
