import Percolator.Verify.AbstractSameSlotPoolVaultInit
import Percolator.Verify.AbstractSameSlotPoolVaultTakeover
import Percolator.Verify.AbstractSameSlotPoolVaultQueue
import Percolator.Verify.AbstractSameSlotPoolVaultCpi

/-!
Same-slot timing and withdrawal-rights preservation for all non-liquidity
`PercolatorVault` opcodes (Ops 0, 1, 4, 5, 6, 7, 8, short, and invalid).
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultNonLiq

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedSameSlotPoolTypes
open Percolator.Verify.TypedSameSlotPoolTrace Percolator.Verify.TypedSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultInit Percolator.Verify.AbstractSameSlotPoolVaultTakeover
open Percolator.Verify.AbstractSameSlotPoolVaultQueue Percolator.Verify.AbstractSameSlotPoolVaultCpi

private theorem vault_set_matcher_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveStrict p.program hCpi) (inv : PoolLedger p c)
    (run : handleSetVaultMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, parsed, c1, c2, c3, c4, c5, cnt, markers, owned, cpi⟩ := matcher_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 6 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at cnt
    exact cnt
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  rw [valid.nextCursor_at (by omega : 4 < (txAccSpecs c metas signers).length)] at c5
  cases c5
  let b : TxSlotBundle c metas signers ix p.program 6 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by omega
      rcases cases with eq | eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have pre : MemStackOr b.sPre (serializeTxWithCpi c metas signers ix p.program hCpi) (fun _ => False) :=
    fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix p.program hCpi) x
  exact matcher_commit_same_slot b hk inv (fun _ => rfl) pre env
    (by decide : 337 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) owned cpi

private theorem amm_exit_from_split {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {op : UInt8} {t : SvmState} {k : Nat}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict p.program hCpi)
    (inv : PoolLedger p c) (hkStack : k ≤ 48)
    (split : ∃ (n : UInt64) (v pfl auth mp amm : AccountView) (sl : LeanSVM.ByteSlice) (pid : Ptr)
      (bump : UInt8) (u : SvmState),
      Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) =
        .ok (n, v, sl, pid) (serializeTxWithCpi c metas signers ix p.program hCpi) ∧
      v.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
        .ok pfl (serializeTxWithCpi c metas signers ix p.program hCpi) ∧
      pfl.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
        .ok auth (serializeTxWithCpi c metas signers ix p.program hCpi) ∧
      auth.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
        .ok mp (serializeTxWithCpi c metas signers ix p.program hCpi) ∧
      mp.nextCursor (serializeTxWithCpi c metas signers ix p.program hCpi) =
        .ok amm (serializeTxWithCpi c metas signers ix p.program hCpi) ∧
      5 ≤ n.toNat ∧ (∀ a ∈ [v, pfl, auth, mp, amm],
        (serializeTxWithCpi c metas signers ix p.program hCpi).readU8 a = ABI.nonDupMarker) ∧
      accOwner (serializeTxWithCpi c metas signers ix p.program hCpi) amm =
        accKey (serializeTxWithCpi c metas signers ix p.program hCpi) mp ∧
      SymExec.SymFrame (fun _ => False) (serializeTxWithCpi c metas signers ix p.program hCpi) u ∧
      MathSpecs.StackStep (serializeTxWithCpi c metas signers ix p.program hCpi) u k ∧
      u.cpiHandler = (serializeTxWithCpi c metas signers ix p.program hCpi).cpiHandler ∧
      cpiVaultAmmExit mp amm pfl auth v.keyPtr bump op u = .ok () t) :
    timing p (commitTx c metas signers t) = timing p c ∧
      (∀ r, rights p (commitTx c metas signers t) r ≤ rights p c r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, u, parsed, c1, c2, c3, c4, cnt, markers, owned, hframe, hstack, hhdl, cpi⟩ :=
    split
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : 5 ≤ (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at cnt
    exact cnt
  rw [valid.nextCursor_at (by omega : 0 < (txAccSpecs c metas signers).length)] at c1
  cases c1
  rw [valid.nextCursor_at (by omega : 1 < (txAccSpecs c metas signers).length)] at c2
  cases c2
  rw [valid.nextCursor_at (by omega : 2 < (txAccSpecs c metas signers).length)] at c3
  cases c3
  rw [valid.nextCursor_at (by omega : 3 < (txAccSpecs c metas signers).length)] at c4
  cases c4
  let b : TxSlotBundle c metas signers ix p.program 5 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
      rcases cases with eq | eq | eq | eq | eq
      all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true] }
  have nd : ∀ i : Fin 5, b.nonDup i = true := fun _ => rfl
  have pre : MemStackOr b.sPre u (fun _ => False) := hframe.to_memStackOr (Nat.le_refl _)
  have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (pre.weaken (fun _ h => h.elim)) (nd i))
  have hownU : accOwner u (b.slotPtr 4) = accKey u (b.slotPtr 3) := by
    have hown0 : accOwner b.sPre (b.slotPtr 4) = accKey b.sPre (b.slotPtr 3) := by
      simpa only [accOwner, accKey, serializeTxWithCpi_readPubkey, TxSlotBundle.sPre,
        TxSlotBundle.slotPtr, TxSlotBundle.specs] using owned
    exact (hdr 4).2.1.trans ((b.slot_info (nd 4)).2.2.2.2.1.symm.trans
      (hown0.trans ((b.slot_info (nd 3)).2.2.2.1.trans (hdr 3).1.symm)))
  have hsp : (serializeTxWithCpi c metas signers ix p.program hCpi).stackSp = STACK_MEM_HI := rfl
  have h1 := hstack.1
  have h2 := hstack.2
  rw [hsp] at h1 h2
  have h385 : 337 + 48 ≤ STACK_MEM_HI.toNat := by decide
  exact amm_exit_commit_same_slot b hk inv nd pre (hhdl ▸ env) (by omega) h2 hownU cpi

theorem vault_nonliq_step {p : Pool} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (hk : p.kind = .vault)
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c) (hnonliq : ix.size = 0 ∨
      (byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 9)) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let f := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if f.receipt = r then f.burn else 0) ≤ rights p c r) := by
  have hburn0 : (vaultStepFlow p c metas signers ix hCpi).burn = 0 := by
    unfold vaultStepFlow mkStepFlow
    cases PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
    | err _ _ => rfl
    | ok _ _ =>
        by_cases hcond : 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
            (metas[2]?).map TxAccMeta.key = some p.owner
        · rcases hnonliq with hz | ⟨hn2, hn3, _⟩
          · omega
          · simp only [hcond, and_self, ite_true, hn2, hn3, ite_false]
        · simp only [hcond, ite_false]
  suffices h : timing p (executeChainTxnWithCpi c p.program PercolatorVault.dispatch
      metas signers ix hCpi) = timing p c ∧
      (∀ r, rights p (executeChainTxnWithCpi c p.program PercolatorVault.dispatch
        metas signers ix hCpi) r ≤ rights p c r) from
    ⟨h.1, fun r => by
      simp only [hburn0, ite_self, Nat.add_zero]
      exact h.2 r⟩
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact ⟨rfl, fun _ => Nat.le_refl _⟩
  have nonempty : 0 < ix.size := by omega
  have allowed := hnonliq.resolve_left short
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds).parseIxOnly_valid
  have read0 := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read0
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ => exact ⟨rfl, fun _ => Nat.le_refl _⟩
  | ok r t =>
      cases r
      by_cases h0 : byteArrayRead ix 0 = 0
      · exact vault_init_step hk bounds env inv (vault_dispatch_init_run parsed (h0 ▸ read0) run)
      by_cases h1 : byteArrayRead ix 0 = 1
      · exact vault_set_matcher_step hk bounds env.1 inv (vault_dispatch_set_matcher_run parsed (h1 ▸ read0) run)
      by_cases h4 : byteArrayRead ix 0 = 4
      · exact vault_takeover_step hk bounds env inv (vault_dispatch_takeover_run parsed (h4 ▸ read0) run)
      by_cases h5 : byteArrayRead ix 0 = 5
      · exact vault_request_step hk bounds inv (vault_dispatch_request_run parsed (h5 ▸ read0) run)
      by_cases h6 : byteArrayRead ix 0 = 6
      · exact vault_cancel_step hk bounds inv (vault_dispatch_cancel_run parsed (h6 ▸ read0) run)
      by_cases h7 : byteArrayRead ix 0 = 7
      · exact amm_exit_from_split hk bounds env.1 inv (by decide)
          (amm_exit_split_req (by decide : 8 ≤ STACK_MEM_HI.toNat)
            (vault_dispatch_request_amm_exit_run parsed (h7 ▸ read0) run))
      by_cases h8 : byteArrayRead ix 0 = 8
      · exact amm_exit_from_split hk bounds env.1 inv (by decide)
          (amm_exit_split_can (by decide : 49 ≤ STACK_MEM_HI.toNat)
            (vault_dispatch_cancel_amm_exit_run parsed (h8 ▸ read0) run))
      have unsupported : 10 ≤ (byteArrayRead ix 0).toNat := by
        have ne (v : UInt8) (n : Nat) (hvn : v.toNat = n) (hv : byteArrayRead ix 0 ≠ v) :
            (byteArrayRead ix 0).toNat ≠ n := fun h => hv (UInt8.toNat_inj.mp (h.trans hvn.symm))
        have := ne 0 0 rfl h0
        have := ne 1 1 rfl h1
        have := ne 2 2 rfl allowed.1
        have := ne 3 3 rfl allowed.2.1
        have := ne 9 9 rfl allowed.2.2
        have := ne 4 4 rfl h4
        have := ne 5 5 rfl h5
        have := ne 6 6 rfl h6
        have := ne 7 7 rfl h7
        have := ne 8 8 rfl h8
        omega
      have heq := vault_compiled_invalid_eq (progId := p.program) (hCpi := hCpi) bounds (Or.inr unsupported)
      unfold executeChainTxnWithCpi at heq
      dsimp only at heq
      rw [run] at heq
      rw [heq]
      exact ⟨rfl, fun _ => Nat.le_refl _⟩

end Percolator.Verify.AbstractSameSlotPoolVaultNonLiq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultNonLiq."
