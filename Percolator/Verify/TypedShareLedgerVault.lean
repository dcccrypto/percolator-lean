import Percolator.Verify.TypedShareLedgerOps
import LeanSVM.Verify.SlotFrameAuto
import LeanSVM.Verify.OwnerNiAuto
import LeanSVM.Verify.CpiCommitAuto

/-!
Accounting lemmas for the vault share ledger.

Opcodes 0, 1 and 5 through 8 have end-to-end serialized dispatch preservation with the same
receipt keys and exact dead shares, including withdrawal requests with trailing market accounts.
The AMM-exit handlers share a one-byte external-CPI commit bridge with zero magic on
new owner assignments. Fresh NAV validation also has a local stack-frame proof.
Deposit, withdraw and takeover handler ledger refinements remain outstanding.
Trace composition therefore still has an explicit execution premise.

The strict CPI environment is inhabited by the canonical runtime callback and by
the external identity callback with self invocation rejected.

The current dispatch uses opcodes 7 and 8 for requesting and cancelling an AMM
exit. Receipt closure is part of opcode 3, rather than a separate opcode 7.
-/

namespace Percolator.Verify.TypedShareLedgerVault

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps

/-- Exact dead-share stability composes across the virgin-to-funded transition. -/
theorem dead_stability_trans {a b c : Nat}
    (first : a = 0 ∨ b = a) (second : b = 0 ∨ c = b) : a = 0 ∨ c = a := by
  rcases first with zero | fixed
  · exact Or.inl zero
  · rcases second with zero | fixed'
    · exact Or.inl (fixed.symm.trans zero)
    · exact Or.inr (fixed'.trans fixed)

/-- A virgin ledger may contain live receipts with zero balances. -/
theorem virgin_receipts_zero {progId vault : Pubkey} {keys : List Pubkey} {c : Chain}
    (inv : VaultShareLedgerInv progId vault keys 0 c)
    (virgin : vaultTotalShares c vault = 0) :
    ∀ k ∈ keys, vaultSharesOf c k = 0 ∧ vaultPendingOf c k = 0 := fun k member => by
  have total := inv.totalShares_eq
  have bound := le_sumMap_of_mem (f := vaultSharesOf c) member
  have pending := inv.pending_le k member
  change vaultTotalShares c vault = (keys.map (vaultSharesOf c)).sum + 0 at total
  omega

/-- Pending requests add to the stored aggregate and the receipt sum in lockstep. -/
theorem request_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total requested : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (empty : f k = 0)
    (changed : g k = requested) (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total + requested = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  omega

/-- Cancellation removes precisely the unique receipt's pending balance. -/
theorem cancel_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - f k = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  have bound := le_sumMap_of_mem (f := f) member
  omega

/-- Both instant and delayed withdrawals consume the minimum of burn and pending. -/
theorem withdraw_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = (keys.map g).sum := by
  have sums := sumMap_replace nodup member frame
  have bound := le_sumMap_of_mem (f := f) member
  omega

/-- Subtracting a burn from both receipt words preserves their ordering. -/
theorem withdraw_pending_le {pending shares burn : Nat} (bound : pending ≤ shares) :
    pending - burn ≤ shares - burn := by omega

/-- Removing a zero-balance receipt does not change an accounting sum. -/
theorem sumMap_filter_zero {keys : List Pubkey} {f : Pubkey → Nat} {k : Pubkey}
    (zero : f k = 0) :
    ((keys.filter (fun x => x != k)).map f).sum = (keys.map f).sum := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    by_cases equal : x = k
    · subst x
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, zero, Nat.zero_add, ih]
    · simp only [List.filter_cons, bne_iff_ne.mpr equal, ite_true, List.map_cons, List.sum_cons, ih]

/-- Auto-close retains exact dead shares after first proving the covered burn equation. -/
theorem withdraw_closed_share_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn dead : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum + dead) (covered : burn ≤ f k)
    (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - burn = ((keys.filter (fun x => x != k)).map g).sum + dead :=
  (sumMap_filter_zero closed).symm ▸ withdraw_share_sum nodup member supply covered changed frame

/-- Auto-close also removes the zero pending contribution from the complete enumeration. -/
theorem withdraw_closed_pending_sum {keys : List Pubkey} {f g : Pubkey → Nat} {k : Pubkey}
    {total burn : Nat} (nodup : keys.Nodup) (member : k ∈ keys)
    (supply : total = (keys.map f).sum) (changed : g k = f k - burn) (closed : g k = 0)
    (frame : ∀ x ∈ keys, x ≠ k → g x = f x) :
    total - min burn (f k) = ((keys.filter (fun x => x != k)).map g).sum :=
  (sumMap_filter_zero closed).symm ▸ withdraw_pending_sum nodup member supply changed frame

/-- Exact first-deposit slack also applies when old live receipts have zero balances. -/
theorem first_deposit_share_sum {keys : List Pubkey} {g : Pubkey → Nat} {k : Pubkey}
    {nav amount total : Nat} (amount_gt : DEAD_PV_SHARES.toNat < amount)
    (minted : g k = amount - DEAD_PV_SHARES.toNat)
    (supply : total = nav + amount) (frame : ∀ x ∈ keys, g x = 0) :
    total = ((k :: keys).map g).sum + (nav + DEAD_PV_SHARES.toNat) := by
  have zeros : (keys.map g).sum = 0 := by
    induction keys with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, frame x List.mem_cons_self,
        ih (fun y hy => frame y (List.mem_cons_of_mem x hy)), Nat.zero_add]
  simp only [List.map_cons, List.sum_cons, zeros, Nat.add_zero]
  exact first_deposit_slack amount_gt minted supply

/-- Positive dead shares remain in the fixed phase after a covered burn. -/
theorem withdraw_dead_phase {total live dead burn : Nat}
    (phase : DeadPhase DEAD_PV_SHARES.toNat total dead)
    (supply : total = live + dead) (covered : burn ≤ live) :
    DeadPhase DEAD_PV_SHARES.toNat (total - burn) dead :=
  phase.elim (fun v => Or.inl ⟨v.1, by omega⟩) Or.inr

/-- An external instruction preserves the exact existing enumeration and dead amount. -/
theorem vault_external_step_preserves_share_ledger
    {progId vault ext : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (different : ext ≠ progId)
    (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_external_preserves different run inv, Or.inr rfl⟩

/-- A frame step preserves the exact existing enumeration and dead amount. -/
theorem vault_frame_step_preserves_share_ledger
    {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (accounts : c'.accts = c.accts) (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_frame_preserves accounts inv, Or.inr rfl⟩

/-- A reverted dispatch preserves the original ledger, including exact dead shares. -/
theorem vault_reverted_step_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {error : UInt64} {post : SvmState}
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .err error post)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) :=
  ⟨keys, dead, vault_compiled_revert_preserves run inv, Or.inr rfl⟩

/-- Unsupported vault opcodes revert before executing a handler. -/
theorem vault_dispatch_unsupported {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (unsupported : 10 ≤ (s.readU8 ix.ptr).toNat) :
    ∃ error, PercolatorVault.dispatch input s = .err error s := by
  unfold PercolatorVault.dispatch
  by_cases enough : ix.len ≥ 1
  · have neOp (v : UInt8) (hv : v.toNat < 10) : (s.readU8 ix.ptr == v) = false :=
      beq_eq_false_iff_ne.mpr fun eq => by
        rw [eq] at unsupported
        omega
    exact ⟨PErr.invalidInstruction, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_true,
        ite_true, SolanaM.pure, loadU8, rawLoadU8, u64_add_0,
        neOp 0 (by decide), neOp 1 (by decide), neOp 2 (by decide), neOp 3 (by decide),
        neOp 4 (by decide), neOp 5 (by decide), neOp 6 (by decide), neOp 7 (by decide),
        neOp 8 (by decide), neOp 9 (by decide), Bool.false_eq_true, ite_false, SolanaM.fail]⟩
  · exact ⟨Err.invalidInstructionData, by
      simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, enough, decide_false,
        Bool.false_eq_true, ite_false, SolanaM.fail]⟩

/-- Empty instruction data fails before reading an opcode or touching account memory. -/
theorem vault_dispatch_short {input : Ptr} {s : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (short : ix.len = 0) :
    PercolatorVault.dispatch input s = .err Err.invalidInstructionData s := by
  unfold PercolatorVault.dispatch
  simp only [Bind.bind, SolanaM.bind, parsed, SolanaM.require, short, UInt64.le_iff_toNat_le]
  rfl

/-- Short instructions and unsupported opcodes preserve the whole chain by atomic rollback. -/
theorem vault_compiled_invalid_eq {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 10 ≤ (byteArrayRead ix 0).toNat) :
    executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c := by
  have parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have revertZero (h : ix.size = 0) :
      executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi = c :=
    compiled_revert (vault_dispatch_short parsed (by change UInt64.ofNat ix.size = 0
                                                     rw [h]
                                                     rfl))
  rcases invalid with short | unsupported
  · exact revertZero short
  · by_cases short : ix.size = 0
    · exact revertZero short
    · have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at read
      have op : 10 ≤ ((serializeTxWithCpi c metas signers ix progId hCpi).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)).toNat := by
        change 10 ≤ ((serializeTx c metas signers ix progId).readU8 _).toNat
        rw [read]
        exact unsupported
      obtain ⟨_, run⟩ := vault_dispatch_unsupported parsed op
      exact compiled_revert run

/-- Empty instructions and unknown opcodes preserve the exact enumeration and dead amount. -/
theorem vault_compiled_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (invalid : ix.size = 0 ∨ 10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rw [vault_compiled_invalid_eq bounds invalid]
  exact ⟨keys, dead, inv, Or.inr rfl⟩

private theorem clean_vault_receipt_iff {progId vault k : Pubkey} {c c' : Chain}
    {dirty : Pubkey → Prop} (frame : AgaveAuto.AccountFrame c c' dirty) (clean : ¬ dirty k) :
    VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k :=
  receipt_bound_frame (layout := vaultReceiptLayout) (by decide)
    (fun a old =>
      have ⟨b, hb, ho, hd, _⟩ := frame.present k a clean old
      ⟨b, hb, ho, hd⟩)
    (fun old b hb => (frame.absent k clean old b hb).2)

private theorem vault_ledger_core {progId vault : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (pendingSum : vaultTotalPendingShares c' vault = vaultPendingSum c' keys)
    (pendingLe : ∀ k ∈ keys, vaultPendingOf c' k ≤ vaultSharesOf c' k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  obtain ⟨a, post, owner, size, magic⟩ := live
  refine ⟨⟨inv.receipts.nodup, fun k hk => (receipts k).mpr (inv.receipts.sound k hk),
    fun k hk => inv.receipts.complete k ((receipts k).mp hk)⟩, ⟨a, post⟩,
    (AgaveAuto.acctOrEmpty_eq_of_lookup post).symm ▸ owner, ⟨a, post, owner, size, magic⟩,
    total.symm ▸ (show vaultSharesSum c' keys = vaultSharesSum c keys from sumMap_congr shares).symm ▸
      inv.totalShares_eq, total ▸ inv.phase, pendingSum, pendingLe⟩

/-- Preserving the ledger's observable fields preserves its exact enumeration and dead shares. -/
theorem vault_ledger_of_fields {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (pendingTotal : vaultTotalPendingShares c' vault = vaultTotalPendingShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (pending : ∀ k ∈ keys, vaultPendingOf c' k = vaultPendingOf c k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' :=
  vault_ledger_core receipts live total shares
    (pendingTotal.symm ▸ (show vaultPendingSum c' keys = vaultPendingSum c keys from sumMap_congr pending).symm ▸
      inv.totalPendingShares_eq)
    (fun k hk => shares k hk ▸ pending k hk ▸ inv.pending_le k hk) inv

private theorem vault_ledger_of_data_eq {progId vault : Pubkey} {c c' : Chain}
    {keys : List Pubkey} {dead : Nat}
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (vaultData : (c'.acctOrEmpty vault).data = (c.acctOrEmpty vault).data)
    (recData : ∀ k ∈ keys, (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' :=
  vault_ledger_of_fields receipts live
    (congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) vaultData)
    (congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) vaultData)
    (fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (recData k hk))
    (fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (recData k hk))
    inv

private theorem vault_dataEq {c post : Chain} {k : Pubkey} {x y : ChainAcct}
    (hx : c.accts k = some x) (hy : post.accts k = some y) (hd : y.data = x.data) :
    (post.acctOrEmpty k).data = (c.acctOrEmpty k).data :=
  (AgaveAuto.acctOrEmpty_eq_of_lookup hy).symm ▸ (AgaveAuto.acctOrEmpty_eq_of_lookup hx).symm ▸ hd

private theorem vault_excluded_ledger {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat} {D : Pubkey → Prop}
    (frame : AgaveAuto.AccountFrame c post D) (cleanVault : ¬ D vault)
    (oldNone : ∀ k, D k → ¬ VaultRecBound progId vault c k)
    (newNone : ∀ k, D k → ¬ VaultRecBound progId vault post k)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases dirty : D k
    · exact iff_of_false (newNone k dirty) (oldNone k dirty)
    · exact clean_vault_receipt_iff frame dirty
  obtain ⟨a, old, owner, size, magic⟩ := inv.vaultLive
  obtain ⟨b, lookup, bo, bd, _⟩ := frame.present vault a cleanVault old
  refine vault_ledger_of_data_eq receipts ⟨b, lookup, bo.trans owner, bd ▸ size, bd ▸ magic⟩
    (vault_dataEq old lookup bd) (fun k hk => ?_) inv
  obtain ⟨r, hr, _, _, _, _⟩ := inv.receipts.sound k hk
  obtain ⟨r', hr', _, same, _⟩ := frame.present k r (fun hit => oldNone k hit (inv.receipts.sound k hk)) hr
  exact vault_dataEq hr hr' same

/-- Initializing a zero-magic vault frames every existing live vault ledger. -/
theorem vault_init_ledger {progId vault fresh : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    {a : ChainAcct} (old : c.accts fresh = some a)
    (zero : byteArrayReadU32 a.data 0 = 0)
    (noReceipt : ¬ VaultRecBound progId vault c' fresh)
    (frame : AgaveAuto.AccountFrame c c' (fun k => k = fresh))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have notMagic {m : UInt32} (hm : (0 : UInt32) ≠ m) {b : ChainAcct}
      (hb : c.accts fresh = some b) (hz : byteArrayReadU32 b.data 0 = m) : False := by
    cases Option.some.inj (old.symm.trans hb)
    exact hm (zero.symm.trans hz)
  exact vault_excluded_ledger frame
    (fun eq => inv.vaultLive.elim fun _ h => notMagic (by decide) (eq ▸ h.1) h.2.2.2)
    (fun _ eq ⟨_, hb, _, _, magic, _⟩ => notMagic (by decide) (eq ▸ hb) magic)
    (fun _ eq => eq ▸ noReceipt) inv

/-- A single pending update preserves the ledger when its aggregate changes by the same amount. -/
theorem vault_queue_ledger {progId vault rec : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (receipts : ∀ k, VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k)
    (live : isLiveVault progId c' vault)
    (total : vaultTotalShares c' vault = vaultTotalShares c vault)
    (shares : ∀ k ∈ keys, vaultSharesOf c' k = vaultSharesOf c k)
    (member : rec ∈ keys)
    (pending : vaultPendingOf c' rec ≤ vaultSharesOf c rec)
    (clean : ∀ k ∈ keys, k ≠ rec → vaultPendingOf c' k = vaultPendingOf c k)
    (aggregate : vaultTotalPendingShares c' vault + vaultPendingOf c rec =
      vaultTotalPendingShares c vault + vaultPendingOf c' rec) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have sums := sumMap_replace inv.receipts.nodup member clean
  have before := inv.totalPendingShares_eq
  change vaultTotalPendingShares c vault = (keys.map (vaultPendingOf c)).sum at before
  refine vault_ledger_core receipts live total shares (by
    change vaultTotalPendingShares c' vault = (keys.map (vaultPendingOf c')).sum
    omega) (fun k hk => ?_) inv
  rw [shares k hk]
  by_cases equal : k = rec
  · exact equal ▸ pending
  · rw [clean k hk equal]
    exact inv.pending_le k hk

/-- Committed account observations shared by request and cancellation. -/
structure VaultQueueEffect (progId : Pubkey) (c c' : Chain) where
  vault : Pubkey
  receipt : Pubkey
  beforeVault : ChainAcct
  afterVault : ChainAcct
  beforeRec : ChainAcct
  afterRec : ChainAcct
  oldVault : c.accts vault = some beforeVault
  newVault : c'.accts vault = some afterVault
  oldRec : c.accts receipt = some beforeRec
  newRec : c'.accts receipt = some afterRec
  vaultOwner : beforeVault.owner = progId
  vaultSize : beforeVault.data.size = PvOff.size.toNat
  vaultMagic : byteArrayReadU32 beforeVault.data 0 = MAGIC_PVAULT
  vaultOwnerEq : afterVault.owner = beforeVault.owner
  vaultSizeEq : afterVault.data.size = beforeVault.data.size
  vaultMagicEq : byteArrayReadU32 afterVault.data 0 = byteArrayReadU32 beforeVault.data 0
  totalEq : byteArrayReadU64 afterVault.data PvOff.totalShares.toNat =
    byteArrayReadU64 beforeVault.data PvOff.totalShares.toNat
  recOwner : beforeRec.owner = progId
  recSize : beforeRec.data.size = PvRecOff.size.toNat
  recMagic : byteArrayReadU32 beforeRec.data 0 = MAGIC_PVREC
  recBinding : byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat = vault
  recOwnerEq : afterRec.owner = beforeRec.owner
  recSizeEq : afterRec.data.size = beforeRec.data.size
  recMagicEq : byteArrayReadU32 afterRec.data 0 = byteArrayReadU32 beforeRec.data 0
  recBindingEq : byteArrayReadPubkey afterRec.data PvRecOff.vault.toNat =
    byteArrayReadPubkey beforeRec.data PvRecOff.vault.toNat
  sharesEq : byteArrayReadU64 afterRec.data PvRecOff.shares.toNat =
    byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat
  pendingBound : (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat ≤
    (byteArrayReadU64 beforeRec.data PvRecOff.shares.toNat).toNat
  aggregate : (byteArrayReadU64 afterVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 beforeRec.data PvRecOff.pendingWithdrawShares.toNat).toNat =
    (byteArrayReadU64 beforeVault.data PvOff.totalPendingShares.toNat).toNat +
    (byteArrayReadU64 afterRec.data PvRecOff.pendingWithdrawShares.toNat).toNat
  frame : AgaveAuto.AccountFrame c c' (fun k => k = vault ∨ k = receipt)

/-- A committed queue update preserves every vault ledger, including unrelated vaults. -/
theorem VaultQueueEffect.preserves {progId vault : Pubkey} {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (effect : VaultQueueEffect progId c c') (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead c' := by
  have beforeLive : isLiveVault progId c effect.vault :=
    ⟨effect.beforeVault, effect.oldVault, effect.vaultOwner, effect.vaultSize, effect.vaultMagic⟩
  have afterLive : isLiveVault progId c' effect.vault :=
    ⟨effect.afterVault, effect.newVault, effect.vaultOwnerEq.trans effect.vaultOwner,
      effect.vaultSizeEq.trans effect.vaultSize, effect.vaultMagicEq.trans effect.vaultMagic⟩
  have beforeRec : VaultRecBound progId effect.vault c effect.receipt :=
    ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic, effect.recBinding⟩
  have equiv (k : Pubkey) : VaultRecBound progId vault c' k ↔ VaultRecBound progId vault c k := by
    by_cases atVault : k = effect.vault
    · exact atVault ▸ iff_of_false (fun h => afterLive.ne_receipt h rfl) (fun h => beforeLive.ne_receipt h rfl)
    by_cases atRec : k = effect.receipt
    · exact atRec ▸ ⟨fun ⟨_, ha, _, _, _, binding⟩ => by
          cases Option.some.inj (effect.newRec.symm.trans ha)
          exact ⟨effect.beforeRec, effect.oldRec, effect.recOwner, effect.recSize, effect.recMagic,
            effect.recBindingEq.symm.trans binding⟩,
        fun ⟨_, ha, _, _, _, binding⟩ => by
          cases Option.some.inj (effect.oldRec.symm.trans ha)
          exact ⟨effect.afterRec, effect.newRec, effect.recOwnerEq.trans effect.recOwner,
            effect.recSizeEq.trans effect.recSize, effect.recMagicEq.trans effect.recMagic,
            effect.recBindingEq.trans binding⟩⟩
    · exact clean_vault_receipt_iff effect.frame (not_or.mpr ⟨atVault, atRec⟩)
  have cleanData (k : Pubkey) (member : k ∈ keys) (clean : k ≠ effect.receipt) :
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨a, ha, _, _, _, _⟩ := inv.receipts.sound k member
    obtain ⟨b, hb, _, data, _⟩ := effect.frame.present k a
      (not_or.mpr ⟨fun eq => (beforeLive.ne_receipt (inv.receipts.sound k member)) eq.symm, clean⟩) ha
    exact vault_dataEq ha hb data
  have oe {x k} := @AgaveAuto.acctOrEmpty_eq_of_lookup x k
  have shares (k : Pubkey) (member : k ∈ keys) : vaultSharesOf c' k = vaultSharesOf c k := by
    by_cases eq : k = effect.receipt
    · simpa only [eq, vaultSharesOf, oe effect.oldRec, oe effect.newRec] using congrArg UInt64.toNat effect.sharesEq
    · exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (cleanData k member eq)
  by_cases same : vault = effect.vault
  · subst vault
    exact vault_queue_ledger inv equiv afterLive
      (by simpa only [vaultTotalShares, oe effect.oldVault, oe effect.newVault] using
        congrArg UInt64.toNat effect.totalEq)
      shares (inv.receipts.complete effect.receipt beforeRec)
      (by simpa only [vaultPendingOf, vaultSharesOf, oe effect.oldRec, oe effect.newRec] using effect.pendingBound)
      (fun k hk cl => congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
        (cleanData k hk cl))
      (by simpa only [vaultTotalPendingShares, vaultPendingOf, oe effect.oldRec, oe effect.newRec,
        oe effect.oldVault, oe effect.newVault] using effect.aggregate)
  · obtain ⟨a, ha, owner, size, magic⟩ := inv.vaultLive
    obtain ⟨b, hb, ho, hd, _⟩ :=
      effect.frame.present vault a (not_or.mpr ⟨same, inv.vaultLive.ne_receipt beforeRec⟩) ha
    refine vault_ledger_of_data_eq equiv ⟨b, hb, ho.trans owner, hd ▸ size, hd ▸ magic⟩
      (vault_dataEq ha hb hd) (fun k member => cleanData k member fun eq => by
        obtain ⟨r, hr, _, _, _, binding⟩ := inv.receipts.sound effect.receipt (eq ▸ member)
        cases Option.some.inj (effect.oldRec.symm.trans hr)
        exact same (binding.symm.trans effect.recBinding)) inv

private theorem vault_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (PercolatorVault.getClockSlot >>= f) s = .ok r t) :
    ∃ u, LeanSVM.getClockSlot s = .ok s.slot u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u 40 ∧ f s.slot u = .ok r t := by
  apply AgaveAuto.step_getClockSlot room
  obtain ⟨v, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  refine (bind_ok_iff ..).mpr ⟨v, u, ?_, tail⟩
  unfold PercolatorVault.getClockSlot at clock
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using clock

/-- Cancellation changes only the aggregate pending word and receipt queue, timers and rewards. -/
theorem vault_cancel_effect {input : Ptr} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (stackHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleCancelWithdrawVault input s = .ok () t) :
    ∃ (vault receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseStrict3 input PErr.aliasedAccounts s = .ok (vault, receipt, owner, ix, pid) s ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (receipt.dataPtr + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (receipt.dataPtr + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid receipt.dataPtr PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size receipt.dataPtr PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat →
        s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (receipt.dataPtr + PvRecOff.pendingWithdrawShares) 64 x) ∧
        t.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) = 0 ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat) := by
  unfold handleCancelWithdrawVault at run
  svm_symexec run using [checkPvVault, vault_clock, accruePvReceipt]
  refine ⟨vault, receipt, owner, _, progId, hparse, hreq, hreq_2, hreq_3,
    hreq_4, hreq_5, hreq_6, hreq_7, hreq_8, fun _ _ _ _ => ?_⟩
  have wr : s₁.readU8 (vault + ABI.accIsWritableOffset) =
      s.readU8 (vault + ABI.accIsWritableOffset) := by svm_pres_close
  have st : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) -
        s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  have vr : s₁.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
      s.readU64 (vault.dataPtr + PvOff.totalPendingShares) := by svm_pres_close
  have rr : s₁.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      s.readU64 (receipt.dataPtr + PvRecOff.pendingWithdrawShares) := by svm_pres_close
  rw [vr, rr] at hsub
  refine ⟨wr ▸ hreq_10, by svm_pres_close, by svm_pres_close, ?_⟩
  rw [st, vr, rr, u64_sub_toNat_noWrap hsub]
  omega

private theorem vault_queue_commit_of_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : Nat} {t : SvmState} (b : TxSlotBundle c metas signers ix progId (n + 3))
    (nd : ∀ i, b.nonDup i = true)
    (rwritable : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (vowned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (vlen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size)
    (vmagic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (AccountView.dataPtr (b.slotPtr 0) + PvOff.magic) = MAGIC_PVAULT)
    (rowned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 1) =
      readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr)
    (rlen : (serializeTxWithCpi c metas signers ix progId hCpi).readU64
      (b.slotPtr 1 + ABI.accDataLenOffset) = PvRecOff.size)
    (rmagic : (serializeTxWithCpi c metas signers ix progId hCpi).readU32
      (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = MAGIC_PVREC)
    (binding : readPubkey (serializeTxWithCpi c metas signers ix progId hCpi)
      (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) =
      accKey (serializeTxWithCpi c metas signers ix progId hCpi) (b.slotPtr 0))
    (body : SpanValid (b.dataPtr 0) PvOff.size → SpanValid (b.dataPtr 1) PvRecOff.size →
      spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size →
      STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat →
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8
          (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr (serializeTxWithCpi c metas signers ix progId hCpi) t
          (fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
            inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x) ∧
        (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat ≤
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat ∧
        (t.readU64 (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
            (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
          ((serializeTxWithCpi c metas signers ix progId hCpi).readU64
            (b.dataPtr 0 + PvOff.totalPendingShares)).toNat +
          (t.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  have own {i : Fin (n + 3)} (owned : accOwner (serializeTxWithCpi c metas signers ix progId hCpi)
      (b.slotPtr i.val) = readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) b.progIdPtr) :
      accOwner b.sPre (b.slotPtr i.val) = progId :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr i.val)).symm.trans owned).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans b.lift_progId)
  obtain ⟨va, vold, vo, vs, vmag, vspan⟩ := b.unpack_owned_magic_slot (i := 0) (sz := PvOff.size)
    (nd 0) (by decide) (own (by simpa only [Fin.val_zero] using vowned))
    (by simpa only [Fin.val_zero, serializeTxWithCpi_readU64, TxSlotBundle.sPre] using vlen)
    (by simpa only [Fin.val_zero, serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          PvOff.magic, u64_add_0] using vmagic)
  obtain ⟨ra, rold, ro, rs, rmag, rspan⟩ := b.unpack_owned_magic_slot (i := 1) (sz := PvRecOff.size)
    (nd 1) (by decide) (own (by simpa only [Fin.val_one] using rowned))
    (by simpa only [Fin.val_one, serializeTxWithCpi_readU64, TxSlotBundle.sPre] using rlen)
    (by simpa only [Fin.val_one, serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
          PvRecOff.magic, u64_add_0] using rmagic)
  have disjoint : spansDisjoint (b.dataPtr 0) PvOff.size (b.dataPtr 1) PvRecOff.size :=
    b.lift_disj_data (fun h => Nat.zero_ne_one (congrArg Fin.val h)) (nd 0) (nd 1)
      (by simp only [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup vold, vs, Nat.le_refl])
      (by simp only [TxSlotBundle.acct, AgaveAuto.acctOrEmpty_eq_of_lookup rold, rs, Nat.le_refl])
  have header : STACK_MEM_HI.toNat ≤ (b.slotPtr 0 + ABI.accIsWritableOffset).toNat := by
    have info := b.slot_info (nd 0)
    simp only [Fin.val_zero] at info
    have h2 : ABI.accIsWritableOffset.toNat = 2 := rfl
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have lower : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have add := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accIsWritableOffset) (by omega)
    omega
  obtain ⟨vwritable, frame, pending, aggregate⟩ := body vspan rspan disjoint header
  let s0 := serializeTxWithCpi c metas signers ix progId hCpi
  have dataFrame : MemStackOr s0 t (b.inDirtyDataSlots [0, 1]) := frame.weaken fun _ hx => hx.elim
    (fun h => TypedSimpleWire.in_slot_dirty (nd 0) (by simp) vold vs (vspan.inSpan_sub (by decide) h))
    (fun h => TypedSimpleWire.in_slot_dirty (nd 1) (by simp) rold rs (rspan.inSpan_sub (by decide) h))
  have wr (i : Fin (n + 3)) (g : s0.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp g
  obtain ⟨vb, vpost, voe, vse, _, _, _, v32, v64, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 0) vold (wr 0 vwritable)
  obtain ⟨rb, rpost, roe, rse, _, _, _, r32, r64, rkey⟩ :=
    b.commitTx_dirty_readback_of_dataWrites rfl dataFrame (nd 1) rold (wr 1 rwritable)
  let W := fun x => inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8 x ∨
    inSpan (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) 64 x
  have clean0 (off w : Ptr) (fit : off.toNat + w.toNat ≤ PvOff.totalPendingShares.toNat) :
      Avoids (b.dataPtr 0 + off) w W := fun _ hx h => h.elim
    (not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint vspan (Nat.le_trans fit (by decide)) (by decide) (Or.inl fit)).symm hx)
    (vspan.disj_other rspan (Nat.le_trans fit (by decide)) (by decide) disjoint hx)
  have clean1 (off w : Ptr) (fit : off.toNat + w.toNat ≤ PvRecOff.pendingWithdrawShares.toNat) :
      Avoids (b.dataPtr 1 + off) w W := fun _ hx h => h.elim
    (rspan.disj_other vspan (Nat.le_trans fit (by decide)) (by decide) disjoint.symm hx)
    (not_inSpan_of_spansDisjoint
      (FrameAuto.fields_disjoint rspan (Nat.le_trans fit (by decide)) (by decide) (Or.inl fit)).symm hx)
  have preU64 {i : Fin (n + 3)} {a : ChainAcct} (old : c.accts (b.key i) = some a)
      (off : UInt64) (fit : off.toNat + 8 ≤ a.data.size) :
      s0.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 a.data off.toNat :=
    (serializeTxWithCpi_readU64 ..).trans (ChainLiveness.serializeTx_slot_readU64_at
      c metas signers ix progId b.hB (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) old off fit)
  have postU64 {i : Fin (n + 3)} {a a' : ChainAcct} {off : UInt64}
      (h64 : ∀ k, k + 8 ≤ a.data.size →
        byteArrayReadU64 a'.data k = t.readU64 (b.dataPtr i.val + UInt64.ofNat k))
      (fit : off.toNat + 8 ≤ a.data.size) :
      byteArrayReadU64 a'.data off.toNat = t.readU64 (b.dataPtr i.val + off) := by
    simpa only [UInt64.ofNat_toNat] using h64 off.toNat fit
  have cleanU64 {i : Fin (n + 3)} {a a' : ChainAcct} {sz : UInt64} (old : c.accts (b.key i) = some a)
      (hsz : a.data.size = sz.toNat) (sv : SpanValid (b.dataPtr i.val) sz)
      (h64 : ∀ k, k + 8 ≤ a.data.size →
        byteArrayReadU64 a'.data k = t.readU64 (b.dataPtr i.val + UInt64.ofNat k))
      (off : UInt64) (fit : off.toNat + 8 ≤ sz.toNat) (cl : Avoids (b.dataPtr i.val + off) 8 W) :
      byteArrayReadU64 a'.data off.toNat = byteArrayReadU64 a.data off.toNat :=
    (postU64 h64 (hsz ▸ fit)).trans ((frame.readU64_outside sv fit cl).trans (preU64 old off (hsz ▸ fit)))
  have preKey : readPubkey s0 (b.dataPtr 1 + PvRecOff.vault) = byteArrayReadPubkey ra.data PvRecOff.vault.toNat :=
    (serializeTxWithCpi_readPubkey ..).trans (ChainLiveness.serializeTx_slot_readPubkey_at
      c metas signers ix progId b.hB (Nat.lt_of_lt_of_le (by omega : 1 < n + 3) b.hLen) (b.hNonDup 1 (nd 1))
      rold _ (rs ▸ (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)))
  have magicEq {i : Fin (n + 3)} {a a' : ChainAcct} {sz : UInt64} {m : UInt32}
      (sv : SpanValid (b.dataPtr i.val) sz) (hsz : a.data.size = sz.toNat) (fit : 0 + 4 ≤ sz.toNat)
      (h32 : ∀ k, k + 4 ≤ a.data.size →
        byteArrayReadU32 a'.data k = t.readU32 (b.dataPtr i.val + UInt64.ofNat k))
      (cl : Avoids (b.dataPtr i.val + 0) 4 W)
      (hpre : s0.readU32 (b.dataPtr i.val + 0) = m) (hmag : byteArrayReadU32 a.data 0 = m) :
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 a.data 0 := by
    rw [h32 0 (hsz ▸ fit)]
    simpa only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, serializeTxWithCpi_readU32] using
      (frame.readU32_outside (off := 0) sv fit cl).trans (hpre.trans hmag.symm)
  refine ⟨{
    vault := b.key 0, receipt := b.key 1, beforeVault := va, afterVault := vb, beforeRec := ra, afterRec := rb,
    oldVault := vold, newVault := vpost, oldRec := rold, newRec := rpost,
    vaultOwner := vo, vaultSize := vs, vaultMagic := vmag, vaultOwnerEq := voe, vaultSizeEq := vse,
    vaultMagicEq := magicEq vspan vs (by decide) v32 (clean0 0 4 (by decide)) vmagic vmag,
    totalEq := cleanU64 vold vs vspan v64 PvOff.totalShares (by decide) (clean0 _ 8 (by decide)),
    recOwner := ro, recSize := rs, recMagic := rmag,
    recBinding := preKey.symm.trans (binding.trans (SlotFrameAuto.keyAt b 0 (nd 0))),
    recOwnerEq := roe, recSizeEq := rse,
    recMagicEq := magicEq rspan rs (by decide) r32 (clean1 0 4 (by decide)) rmagic rmag,
    recBindingEq := by
      rw [rkey _ (rs ▸ (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat))]
      simpa only [Fin.val_one, UInt64.ofNat_toNat] using
        (frame.readPubkey_outside rspan (by decide) (clean1 _ 32 (by decide))).trans preKey,
    sharesEq := cleanU64 rold rs rspan r64 PvRecOff.shares (by decide) (clean1 _ 8 (by decide)),
    pendingBound := by
      rw [postU64 r64 (rs ▸ (by decide : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ _)),
        ← preU64 rold PvRecOff.shares (rs ▸ (by decide : PvRecOff.shares.toNat + 8 ≤ _))]
      exact pending,
    aggregate := by
      rw [postU64 v64 (vs ▸ (by decide : PvOff.totalPendingShares.toNat + 8 ≤ _)),
        postU64 r64 (rs ▸ (by decide : PvRecOff.pendingWithdrawShares.toNat + 8 ≤ _)),
        ← preU64 rold PvRecOff.pendingWithdrawShares (rs ▸ (by decide : _ + 8 ≤ _)),
        ← preU64 vold PvOff.totalPendingShares (vs ▸ (by decide : _ + 8 ≤ _))]
      exact aggregate,
    frame := AgaveAuto.accountFrame_of_avoid b.hB rfl dataFrame (AgaveAuto.SlotsAvoid.of_dirtyDataSlots
      fun i hi => (by simpa using hi : i.val = 0 ∨ i.val = 1).elim
        (fun eq => Or.inl (congrArg b.key (Fin.ext eq)))
        (fun eq => Or.inr (congrArg b.key (Fin.ext eq)))) }⟩

/-- The serialized cancellation handler commits the same pending subtraction to both accounts. -/
theorem vault_cancel_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCancelWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  obtain ⟨vault, receipt, _, _, pid, parsed, rwritable, vowned, vlen, vmagic,
    rowned, rlen, rmagic, binding, effect⟩ :=
    vault_cancel_effect (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run
  obtain ⟨_, count, hv, hr, _, _, hpid, nd0, nd1, nd2⟩ :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseStrict3_ok parsed
  let b : TxSlotBundle c metas signers ix progId 3 :=
    { hB := bounds, hLen := by simpa only [txAccSpecs_length] using count
      hNonDup := fun i _ => match i with
        | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨_ + 3, h⟩ => absurd h (by omega) }
  rw [show vault = b.slotPtr 0 from hv] at vowned vlen vmagic binding effect
  rw [show receipt = b.slotPtr 1 from hr] at rwritable rowned rlen rmagic binding effect
  rw [show pid = b.progIdPtr from hpid] at vowned rowned
  refine vault_queue_commit_of_bundle b (fun _ => rfl)
    rwritable vowned vlen vmagic rowned rlen rmagic binding fun vs rs dj hd => ?_
  obtain ⟨vw, fr, pend, agg⟩ := effect vs rs dj hd
  refine ⟨vw, fr, ?_, by simpa only [TxSlotBundle.dataPtr, pend, UInt64.toNat_zero, Nat.add_zero] using agg⟩
  change (t.readU64 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.pendingWithdrawShares)).toNat ≤ _
  rw [pend]
  exact Nat.zero_le _

private theorem vault_dispatch_after_parse {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (run : PercolatorVault.dispatch input s = .ok () t) :
    (let op := s.readU8 ix.ptr
    if op == 0 then handleInitVault input s = .ok () t
    else if op == 1 then handleSetVaultMatcher input s = .ok () t
    else if op == 2 then handleDepositVault input s = .ok () t
    else if op == 3 then handleWithdrawVault input s = .ok () t
    else if op == 4 then handleVaultTakeoverLiquidate input s = .ok () t
    else if op == 5 then handleRequestWithdrawVault input s = .ok () t
    else if op == 6 then handleCancelWithdrawVault input s = .ok () t
    else if op == 7 then handleRequestVaultAmmExit input s = .ok () t
    else if op == 8 then handleCancelVaultAmmExit input s = .ok () t
    else if op == 9 then handleSettleMaturedWithdrawVault input s = .ok () t
    else False) := by
  unfold PercolatorVault.dispatch at run
  obtain ⟨v, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rw [parsed] at head
  cases head
  svm_symexec tail
  have hfail : (SolanaM.fail PErr.invalidInstruction s = .ok () t) ↔ False := by simp [SolanaM.fail]
  simpa only [u64_add_0, apply_ite (fun m : SolanaM Unit => m s = .ok () t), hfail] using tail

/-- Successful opcode 0 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_init_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 0) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleInitVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 1 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_set_matcher_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 1) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleSetVaultMatcher input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 4 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_takeover_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 4) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleVaultTakeoverLiquidate input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 5 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 5) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 6 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 6) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 7 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_request_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 7) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleRequestVaultAmmExit input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 9 dispatch reaches exactly the permissionless settle handler (Issue #194). -/
theorem vault_dispatch_settle_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 9) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleSettleMaturedWithdrawVault input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

/-- Successful opcode 8 dispatch reaches exactly its vault handler. -/
theorem vault_dispatch_cancel_amm_exit_run {input : Ptr} {s t : SvmState}
    {n : UInt64} {first : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
    (parsed : Input.parseIxOnly input s = .ok (n, first, ix, pid) s)
    (opcode : s.readU8 ix.ptr = 8) (run : PercolatorVault.dispatch input s = .ok () t) :
    handleCancelVaultAmmExit input s = .ok () t := by
  simpa [opcode] using vault_dispatch_after_parse parsed run

private theorem vault_compiled_dispatch_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {op : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op) (inv : VaultShareLedgerInv progId vault keys dead c)
    (step : ∀ t,
      let s0 := serializeTxWithCpi c metas signers ix progId hCpi
      s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) = op →
      PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t)) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err _ _ => exact inv
  | ok result t =>
    cases result
    exact step t read run

private theorem vault_compiled_handler_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {op : UInt8} {handler : Ptr → SolanaM Unit}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = op) (inv : VaultShareLedgerInv progId vault keys dead c)
    (unfoldOp : ∀ {input : Ptr} {s t : SvmState} {n : UInt64} {first : AccountView}
      {slice : LeanSVM.ByteSlice} {pid : Ptr},
      Input.parseIxOnly input s = .ok (n, first, slice, pid) s → s.readU8 slice.ptr = op →
      PercolatorVault.dispatch input s = .ok () t → handler input s = .ok () t)
    (step : ∀ t, handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t →
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t)) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_dispatch_preserves bounds nonempty opcode inv fun t read run =>
    let parsed := (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
    step t (unfoldOp parsed read run)

/-- Opcode 6 preserves all vault ledgers with the same keys and exact dead shares. -/
theorem vault_compiled_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 6) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_cancel_run fun _ run =>
    (Classical.choice (vault_cancel_commit_effect bounds run)).preserves inv

/-- Cancellation and invalid instructions preserve the exact enumeration and dead amount. -/
theorem vault_compiled_cancel_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 6 ∨ 10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_cancel_preserves bounds (by omega) cancel inv, Or.inr rfl⟩
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv

/-- Trace composition, with successful serialized execution refinement explicitly outstanding. -/
theorem vault_compiled_trace_preserves_share_ledger_of_execute
    {progId vault : Pubkey}
    (execute : ∀ (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler),
      AgaveTxBounds c metas signers ix → CpiAgaveStrict progId hCpi → progId ≠ splTokenProgId →
      ∀ (keys : List Pubkey) (dead : Nat), VaultShareLedgerInv progId vault keys dead c →
      ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
        (dead = 0 ∨ dead' = dead))
    {c c' : Chain} {keys : List Pubkey} {dead : Nat}
    (trace : VaultCompiledTraceNoSelf progId c c')
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c' ∧
      (dead = 0 ∨ dead' = dead) := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, Or.inr rfl⟩
  | @snoc c1 c2 _ step ih =>
    obtain ⟨ks, d, before, stable⟩ := ih
    obtain ⟨ks', d', after, stable'⟩ : ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c2 ∧
        (d = 0 ∨ dead' = d) := by
      cases step with
      | execute metas sg ix hCpi bounds env distinct =>
        exact execute c1 metas sg ix hCpi bounds env distinct ks d before
      | external _ distinct _ _ _ run => exact vault_external_step_preserves_share_ledger distinct run before
      | frame accounts => exact vault_frame_step_preserves_share_ledger accounts before
    exact ⟨ks', d', after, dead_stability_trans stable stable'⟩

/-- Read back liquidity fields after a CPI segment that frames both account data spans.
The intermediate state may already contain the deposit or withdrawal's share updates.
Owner and length agreement is required separately because commit uses those headers. -/
theorem vault_liquidity_commit_readback {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) {v r : Fin n} {s t : SvmState}
    (vw : TxCommitFrame.WritableSlot b v) (rw : TxCommitFrame.WritableSlot b r)
    (vh : AccMemUnchanged b.sPre t (b.slotPtr v.val) 88)
    (rh : AccMemUnchanged b.sPre t (b.slotPtr r.val) 88)
    (vs : (b.acct v).data.size = PvOff.size.toNat)
    (rs : (b.acct r).data.size = PvRecOff.size.toNat)
    (vf : AccMemUnchanged s t (b.dataPtr v.val) PvOff.size)
    (rf : AccMemUnchanged s t (b.dataPtr r.val) PvRecOff.size) :
    let post := commitTx c metas signers t
    post.accts (b.key v) = some (post.acctOrEmpty (b.key v)) ∧
    post.accts (b.key r) = some (post.acctOrEmpty (b.key r)) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key v)).data PvOff.totalShares.toNat =
      s.readU64 (b.dataPtr v.val + PvOff.totalShares) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key v)).data PvOff.withdrawDelaySlots.toNat =
      s.readU64 (b.dataPtr v.val + PvOff.withdrawDelaySlots) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key r)).data PvRecOff.shares.toNat =
      s.readU64 (b.dataPtr r.val + PvRecOff.shares) ∧
    byteArrayReadU64 (post.acctOrEmpty (b.key r)).data PvRecOff.pendingWithdrawShares.toNat =
      s.readU64 (b.dataPtr r.val + PvRecOff.pendingWithdrawShares) ∧
    byteArrayReadU32 (post.acctOrEmpty (b.key r)).data PvRecOff.magic.toNat =
      s.readU32 (b.dataPtr r.val + PvRecOff.magic) ∧
    byteArrayReadPubkey (post.acctOrEmpty (b.key r)).data PvRecOff.vault.toNat =
      readPubkey s (b.dataPtr r.val + PvRecOff.vault) := by
  dsimp only
  have vr := (TxCommitFrame.readback_of_header vw vh).1
  have rr := (TxCommitFrame.readback_of_header rw rh).1
  have vspan : SpanValid (b.dataPtr v.val) PvOff.size := by
    have sv := vr.span_valid
    rwa [vs] at sv
  have rspan : SpanValid (b.dataPtr r.val) PvRecOff.size := by
    have sv := rr.span_valid
    rwa [rs] at sv
  have r64 {i : Fin n} {sz : UInt64} (rb : TxCommitFrame.SlotReadback b t i) (hsz : (b.acct i).data.size = sz.toNat)
      (spV : SpanValid (b.dataPtr i.val) sz) (uf : AccMemUnchanged s t (b.dataPtr i.val) sz)
      (off : UInt64) (fit : off.toNat + 8 ≤ sz.toNat) :
      byteArrayReadU64 ((commitTx c metas signers t).acctOrEmpty (b.key i)).data off.toNat =
        s.readU64 (b.dataPtr i.val + off) := by
    have := rb.span_valid.2
    rw [rb.data_eq, byteArrayReadU64_readByteArray _ _ _ _ (hsz ▸ fit) (by omega), UInt64.ofNat_toNat]
    exact (uf.readU64 spV fit).symm
  have := rr.span_valid.2
  refine ⟨vr.lookup, rr.lookup, r64 vr vs vspan vf _ (by decide), r64 vr vs vspan vf _ (by decide),
    r64 rr rs rspan rf _ (by decide), r64 rr rs rspan rf _ (by decide), ?_, ?_⟩
  · rw [rr.data_eq, byteArrayReadU32_readByteArray _ _ _ _
      (rs ▸ (by decide : PvRecOff.magic.toNat + 4 ≤ _)) (by omega), UInt64.ofNat_toNat]
    exact (rf.readU32 rspan (by decide)).symm
  · rw [rr.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _
      (rs ▸ (by decide : PvRecOff.vault.toNat + 32 ≤ _)) (by omega), UInt64.ofNat_toNat]
    exact (rf.readPubkey rspan (by decide)).symm

/-- The canonical runtime callback inhabits the witness program's strict environment. -/
theorem vault_deposit_program_strict_environment :
    CpiAgaveStrict (⟨303, 0, 0, 0⟩ : Pubkey) defaultCpiHandler :=
  defaultCpiHandler_cpiAgaveStrict (by decide) (by decide)

/-- The external identity callback also inhabits that environment after rejecting self calls. -/
theorem vault_deposit_program_identity_strict_environment :
    CpiAgaveStrict (⟨303, 0, 0, 0⟩ : Pubkey)
      (rejectSelfCpi ⟨303, 0, 0, 0⟩ externalIdentityCpi) :=
  externalIdentityCpi_cpiAgaveStrict (by decide) (by decide)

private theorem vault_cpi_mem_eq_of_safe {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl : UInt64} (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (notToken : ¬ isSplTokenV1Inv s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (notSystem : ¬ isSystemProgInv s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    {x : Ptr} (safe : ∀ info ∈ (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info = true →
      ¬ cpiAccountWritableByte s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info x) :
    t.mem x = s.mem x := by
  obtain ⟨_, _, _, proposed, callback, _, _, _, _, writeback, _⟩ :=
    sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have external := successful_cpi_not_self env.noSelf run
  have frame := (env.policy.2 s.mem proposed _ notToken notSystem external callback).1
  have eq : proposed x = s.mem x := frame x
    (fun info member writable owned inside => safe info member writable (Or.inr ⟨owned, Or.inl inside⟩))
    (fun info member writable inside => safe info member writable (Or.inl inside))
    (fun info member writable owned =>
      ⟨fun inside => safe info member writable (Or.inr ⟨owned, Or.inr (Or.inl inside)⟩),
       fun inside => safe info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inl inside))⟩)⟩)
    (fun info member writable owned zero inside =>
      safe info member writable (Or.inr ⟨owned, Or.inr (Or.inr (Or.inr ⟨zero, inside⟩))⟩))
  rw [writeback x]
  split
  · exact eq
  · rfl

/-- A successful external CPI preserves every span outside its Agave owner-write footprint. -/
theorem vault_cpi_span {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl base width : UInt64}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (inv : CpiInvocation)
    (decoded : inv = decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges)
    (notToken : ¬ isSplTokenV1Inv s.mem inv) (notSystem : ¬ isSystemProgInv s.mem inv)
    (safe : ∀ x, inSpan base width x → ∀ info ∈ inv.infos,
      cpiMetaAllowsWrite s.mem inv info = true → ¬ cpiAccountWritableByte s.mem inv info x) :
    AccMemUnchanged s t base width := by
  subst inv
  intro x hx
  exact (vault_cpi_mem_eq_of_safe env run notToken notSystem (safe x hx)).symm

private theorem bind_stack_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {r : β}
    {k : Nat} {s t : SvmState}
    (effect : ∀ {q u}, m s = .ok q u → SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u k)
    (run : (m >>= f) s = .ok r t) :
    ∃ q u, m s = .ok q u ∧ SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u k ∧
      f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h := effect head
  exact ⟨q, u, head, h.1, h.2, tail⟩

private theorem vault_margin_stack {eff oi raw mark bps floor q : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 := by
  unfold pvComputeMarginWithAdlFloor at run
  svm_symexec +split run
  · subst t
    exact ⟨SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _⟩
  · exact ⟨hframe, hstack⟩

private theorem vault_margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (room : 16 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 16 ∧ f q u = .ok r t :=
  bind_stack_step (vault_margin_stack room hi) run

private theorem vault_market_stack {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 24 := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, vault_margin_step]
  all_goals
    first
    | exact ⟨hframe, ⟨by have := hstack.1
                         omega, hstack.2⟩⟩
    | exact vault_market_stack room hi run
    | cases run
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hc
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    change 1 ≤ rem.toNat
    omega))]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem vault_market_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 24 ∧ f () u = .ok r t :=
  have ⟨_, u, head, frame, step, tail⟩ := bind_stack_step (vault_market_stack room hi) run
  ⟨u, head, frame, step, tail⟩

private theorem vault_scan_stack {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (room : (MAX_LEGS.toNat - idx.toNat) * 24 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t ((MAX_LEGS.toNat - idx.toNat) * 24) := by
  by_cases active : idx < MAX_LEGS
  · have less : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp active
    have next : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat < 8 at less
                               change idx.toNat + 1 < 2 ^ 64
                               omega)
    unfold scanPvPflPosPnlLoop at run
    simp only [active, ↓reduceDIte] at run
    svm_symexec +split run using [vault_market_step]
    all_goals
      try have lower := hstack.1
      try have upper := hstack.2
      have tail := vault_scan_stack (by omega) (by omega) run
      have frameTail := tail.1
      have stepTail1 := tail.2.1
      have stepTail2 := tail.2.2
      exact ⟨by svm_pres_close, ⟨by omega, by omega⟩⟩
  · unfold scanPvPflPosPnlLoop at run
    simp only [active, ↓reduceDIte] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _⟩
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by all_goals omega

private theorem vault_scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (room : (MAX_LEGS.toNat - idx.toNat) * 24 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧
      MathSpecs.StackStep s u ((MAX_LEGS.toNat - idx.toNat) * 24) ∧ f q u = .ok r t :=
  bind_stack_step (vault_scan_stack room hi) run

/-- Fresh NAV validation changes only stack memory, using at most 24 bytes per portfolio leg. -/
theorem vault_nav_stack {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) :
    SymExec.SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 192 := by
  unfold loadFreshPvNav at run
  svm_symexec run using [vault_scan_step]
  exact ⟨hframe, hstack⟩

private theorem vault_nav_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (loadFreshPvNav data pfl perc ctx slot mode >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot mode s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧ f q u = .ok r t :=
  bind_stack_step (vault_nav_stack room hi) run

private theorem vault_cursor_choice {β : Type} {f : Ptr → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {cursor : AccountView} {s t : SvmState}
    (run : (if cond then AccountView.nextCursor cursor >>= f else pure 0 >>= f) s = .ok r t) :
    ∃ p, f p s = .ok r t := by
  split at run
  · obtain ⟨p, u, head, tail⟩ := (bind_ok_iff ..).mp run
    exact ⟨p, SvmPeel.PureOp.pureM s p u head ▸ tail⟩
  · exact ⟨0, run⟩

private theorem vault_cap_choice {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {cond : Prop} [Decidable cond] {a b d : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (run : (if cond then pure 0 >>= f else Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 8 ∧ f q u = .ok r t := by
  split at run
  · exact ⟨0, s, SymExec.SymFrame.refl _ _, MathSpecs.StackStep.refl _ _, run⟩
  · obtain ⟨q, u, _, _, _, frame, step, tail⟩ := SymExec.step_mulDiv64 room run
    exact ⟨q, u, frame, step, tail⟩

private theorem mem3 {α : Type} (P : α → Prop) {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ [a, b, c], P x :=
  List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, List.forall_mem_singleton.mpr hc⟩⟩

private theorem mem5 {α : Type} (P : α → Prop) {a b c d e : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) : ∀ x ∈ [a, b, c, d, e], P x :=
  List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, mem3 P hc hd he⟩⟩

private theorem mem6 {α : Type} (P : α → Prop) {a b c d e f : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f) :
    ∀ x ∈ [a, b, c, d, e, f], P x :=
  List.forall_mem_cons.mpr ⟨ha, mem5 P hb hc hd he hf⟩

/-- Requests change only the vault queue aggregate and the covered receipt queue and timers. -/
theorem vault_request_effect {input : Ptr} {s t : SvmState}
    (room : 272 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleRequestWithdrawVault input s = .ok () t) :
    ∃ (n : UInt64) (vault receipt owner pfl perc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, pid) s ∧
      AccountView.nextCursor vault s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok perc s ∧
      5 ≤ n.toNat ∧
      (∀ a ∈ [vault, receipt, owner, pfl, perc], s.readU8 a = ABI.nonDupMarker) ∧
      s.readU8 (receipt + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 (vault.dataPtr + PvOff.magic) = MAGIC_PVAULT ∧
      accOwner s receipt = readPubkey s pid ∧
      s.readU64 (receipt + ABI.accDataLenOffset) = PvRecOff.size ∧
      s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey s (AccountView.dataPtr receipt + PvRecOff.vault) = readPubkey s vault.keyPtr ∧
      (SpanValid vault.dataPtr PvOff.size → SpanValid (AccountView.dataPtr receipt) PvRecOff.size →
        spansDisjoint vault.dataPtr PvOff.size (AccountView.dataPtr receipt) PvRecOff.size →
        STACK_MEM_HI.toNat ≤ (vault + ABI.accIsWritableOffset).toNat →
        s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
        MemStackOr s t (fun x => inSpan (vault.dataPtr + PvOff.totalPendingShares) 8 x ∨
          inSpan (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) 64 x) ∧
        (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.shares)).toNat ∧
        (t.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (s.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (vault.dataPtr + PvOff.totalPendingShares)).toNat +
          (t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares)).toNat) := by
  unfold handleRequestWithdrawVault at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, vault_clock]
  have clockLo := hstack.1
  have clockHi := hstack.2
  obtain ⟨mktStart, run⟩ := vault_cursor_choice run
  svm_symexec run using [vault_nav_step]
  have navLo := hstack.1
  have navHi := hstack.2
  obtain ⟨capPayout, before, capFrame, capStack, run⟩ := vault_cap_choice (by omega) run
  svm_symexec run using [accruePvReceipt]
  all_goals
    refine ⟨n, vault, receipt, owner, vaultPfl, percProg, ix, progId, hparse,
      hcursor, hcursor_1, hcursor_2, hcursor_3, UInt64.le_iff_toNat_le.mp hreq.1,
      mem5 (fun a => s.readU8 a = ABI.nonDupMarker) hreq_1 hreq_2 hreq_3 hreq_4 hreq_5,
      hreq_7, hreq_8, hreq_9, hreq_10, hreq_12, hreq_13, hreq_14, hreq_15, fun _ _ _ _ => ?_⟩
    have writable : s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 := by
      suffices eq : _ = s.readU8 (vault + ABI.accIsWritableOffset) from eq ▸ hreq_19
      svm_pres_close
    have pending : t.readU64 (AccountView.dataPtr receipt + PvRecOff.pendingWithdrawShares) =
        s.readU64 (ix.ptr + 1) := by svm_pres_close
    have stored : t.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
        before.readU64 (vault.dataPtr + PvOff.totalPendingShares) + s.readU64 (ix.ptr + 1) := by
      svm_pres_close
    have beforeEq : before.readU64 (vault.dataPtr + PvOff.totalPendingShares) =
        s.readU64 (vault.dataPtr + PvOff.totalPendingShares) := by svm_pres_close
    refine ⟨writable, by svm_pres_close, pending ▸ UInt64.le_iff_toNat_le.mp hreq_17.1.1.2, by
      rw [stored, u64_add_toNat_noWrap hadd_1, beforeEq, pending, hreq_18]
      simp only [UInt64.toNat_zero, Nat.add_zero]⟩

private def CursorChain (s : SvmState) : List AccountView → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => AccountView.nextCursor a s = .ok b s ∧ CursorChain s (b :: rest)

private theorem cursorChain_at {s : SvmState} {input : Ptr} {specs : List SerializedAccSpec}
    {len : UInt64} (valid : ValidSerializedInput s input specs len) :
    ∀ {views : List AccountView} {i : Nat},
      views ≠ [] → i + views.length ≤ specs.length →
      views.head? = some (accPtr input specs i) →
      CursorChain s views →
      ∀ (j : Nat) (hj : j < views.length), views[j]'hj = accPtr input specs (i + j)
  | [], _, hne, _, _, _ => (hne rfl).elim
  | [_], _, _, _, hhd, _ => fun j hj => by
    cases j with
    | zero => exact Option.some.inj hhd
    | succ => simp at hj
  | a :: b :: rest, i, _, hlen, hhd, ⟨hnext, htail⟩ => fun j hj => by
    cases j with
    | zero => exact Option.some.inj hhd
    | succ j' =>
      rw [Option.some.inj hhd, valid.nextCursor_at (by omega)] at hnext
      cases hnext
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j'] using
        cursorChain_at valid (i := i + 1) (by simp) (by simp only [List.length_cons] at hlen ⊢
                                                        omega)
          rfl htail j' (by simp only [List.length_cons] at hj ⊢
                           omega)

private theorem bundle_of_cursors {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {a0 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (views : List AccountView) (ne : views ≠ []) (bounds : AgaveTxBounds c metas signers ix)
    (parsed : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) =
      .ok (n, a0, slice, pid) (serializeTxWithCpi c metas signers ix progId hCpi))
    (head : views.head? = some a0)
    (chain : CursorChain (serializeTxWithCpi c metas signers ix progId hCpi) views)
    (count : views.length ≤ n.toNat)
    (markers : ∀ a ∈ views,
      (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = ABI.nonDupMarker) :
    ∃ b : TxSlotBundle c metas signers ix progId views.length,
      (∀ i, b.nonDup i = true) ∧ (∀ (i : Fin views.length), views[i.val] = b.slotPtr i.val) ∧
      pid = b.progIdPtr := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  rw [valid.parseIxOnly_valid] at parsed
  cases parsed
  have length : views.length ≤ (txAccSpecs c metas signers).length := by
    rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64] at count
  have atSlot := cursorChain_at valid (i := 0) ne (by simpa only [Nat.zero_add] using length) head chain
  exact ⟨{
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using length
    hNonDup := fun i _ => by
      apply nonDup_of_marker_on_validInput valid
      have slotEq : views[i.val] = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.val := by
        simpa only [Nat.zero_add] using atSlot i.val i.isLt
      rw [← slotEq]
      exact markers _ (List.getElem_mem i.isLt) },
    fun _ => rfl,
    fun i => by simpa only [Nat.zero_add, TxSlotBundle.slotPtr, TxSlotBundle.specs] using atSlot i.val i.isLt,
    rfl⟩

/-- A serialized withdrawal request commits a covered queue change and the matching aggregate. -/
theorem vault_request_commit_effect {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleRequestWithdrawVault ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t) :
    Nonempty (VaultQueueEffect progId c (commitTx c metas signers t)) := by
  obtain ⟨n, vault, receipt, owner, pfl, perc, slice, pid, parsed, c1, c2, c3, c4, count, markers,
    rwritable, vowned, vlen, vmagic, rowned, rlen, rmagic, binding, effect⟩ :=
    vault_request_effect (by change 272 ≤ STACK_MEM_HI.toNat
                             decide) (Nat.le_refl _) run
  obtain ⟨b, nd, slots, pidEq⟩ := bundle_of_cursors [vault, receipt, owner, pfl, perc] (by simp)
    bounds parsed rfl ⟨c1, c2, c3, c4, trivial⟩ count markers
  have h0 : vault = b.slotPtr 0 := slots 0
  have h1 : receipt = b.slotPtr 1 := slots 1
  rw [h0] at vowned vlen vmagic binding effect
  rw [h1] at rwritable rowned rlen rmagic binding effect
  rw [pidEq] at vowned rowned
  exact vault_queue_commit_of_bundle b nd rwritable vowned vlen vmagic rowned rlen rmagic binding effect

/-- Opcode 5 preserves the exact receipt enumeration and dead-share amount. -/
theorem vault_compiled_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (nonempty : 0 < ix.size)
    (opcode : byteArrayRead ix 0 = 5) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_request_run fun _ run =>
    (Classical.choice (vault_request_commit_effect bounds run)).preserves inv

private theorem vault_default_one_byte_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (short : inv.dataLen = 1) : defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
      cases isSplTokenV1
      · rfl
      · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
        repeat' split
        all_goals rfl
    · simp -zeta only [↓reduceIte, short, UInt64.reduceLT]
/-- A successful one-byte callback is external to both canonical built-in programs. -/
theorem vault_one_byte_cpi_external {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation}
    (env : CpiAgaveStrict progId hCpi) (short : inv.dataLen = 1)
    (run : hCpi mem inv = (0, proposed)) :
    ¬ isSystemProgInv mem inv ∧ ¬ isSplTokenV1Inv mem inv := by
  have reject := vault_default_one_byte_rejects (mem := mem) short
  have impossible (canonical : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : False := by
    rw [env.policy.1 mem inv canonical, reject] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  exact ⟨fun system => impossible (Or.inr system), fun token => impossible (Or.inl token)⟩

/-- Newly assigned external accounts have zero magic, even when their data length is positive. -/
theorem vault_external_assign_zero_magic {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId hCpi) (short : inv.dataLen = 1)
    (run : hCpi mem inv = (0, proposed)) (member : info ∈ inv.infos)
    (before : readPubkey { mem := mem } info.ownerPtr ≠ progId)
    (after : readPubkey { mem := proposed } info.ownerPtr = progId)
    (size : 4 ≤ (memReadU64 proposed (info.lamportsPtr + 8)).toNat) :
    memReadU32 proposed info.dataPtr = 0 := by
  have canonical := vault_one_byte_cpi_external env short run
  have zero := env.assignZero mem inv proposed canonical.1 canonical.2 run
    (env.noSelf mem inv proposed run) info member before after
  have b0 := zero 0 (by omega)
  have b1 := zero 1 (by omega)
  have b2 := zero 2 (by omega)
  have b3 := zero 3 (by omega)
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at b0
  change proposed (info.dataPtr + 1) = 0 at b1
  change proposed (info.dataPtr + 2) = 0 at b2
  change proposed (info.dataPtr + 3) = 0 at b3
  simp only [memReadU32, b0, b1, b2, b3]
  rfl

/-- An owner frame and zero magic on new assignments preserve the exact vault ledger. -/
theorem vault_ledger_of_external_frame {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId → 0 < a.data.size →
      ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ 0 < a.data.size) ∨
        byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, az⟩ | zero
      · obtain ⟨d, hd, _, data⟩ := owned k a ha ao az
        cases Option.some.inj (hb.symm.trans hd)
        exact ⟨a, ha, ao, data ▸ bs, data ▸ bm, data ▸ bv⟩
      · exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) (zero ▸ bm))
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      obtain ⟨b, hb, bo, data⟩ := owned k a ha ao (size ▸ (by decide : 0 < PvRecOff.size.toNat))
      exact ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  obtain ⟨b, hb, bo, data⟩ := owned vault a ha ao (size ▸ (by decide : 0 < PvOff.size.toNat))
  refine vault_ledger_of_data_eq receipts ⟨b, hb, bo.trans ao, data ▸ size, data ▸ magic⟩
    (vault_dataEq ha hb data) (fun k hk => ?_) inv
  obtain ⟨r, hr, ro, rsize, _, _⟩ := inv.receipts.sound k hk
  obtain ⟨r', hr', _, rdata⟩ := owned k r hr ro (rsize ▸ (by decide : 0 < PvRecOff.size.toNat))
  exact vault_dataEq hr hr' rdata

/-- A single external writable key cannot alter old caller-owned ledger accounts. -/
theorem vault_ledger_of_external_slot {progId vault changed : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (frame : AgaveAuto.AccountFrame c post (fun k => k = changed))
    (foreign : (c.acctOrEmpty changed).owner ≠ progId)
    (assigned : ∀ a, post.accts changed = some a → a.owner = progId →
      byteArrayReadU32 a.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have zeroOfEmpty {d : ByteArray} (h : d.size = 0) : byteArrayReadU32 d 0 = 0 :=
    (ByteArray.size_eq_zero_iff.mp h).symm ▸ rfl
  refine vault_ledger_of_external_frame (fun k a old owner _ => ?_) (fun k b lookup owner => ?_) inv
  · obtain ⟨b, lookup, sameOwner, sameData, _⟩ := frame.present k a
      (fun eq => foreign ((eq ▸ AgaveAuto.acctOrEmpty_eq_of_lookup old) ▸ owner)) old
    exact ⟨b, lookup, sameOwner, sameData⟩
  · by_cases eq : k = changed
    · exact Or.inr (assigned b (eq ▸ lookup) owner)
    · cases old : c.accts k with
      | none => exact Or.inr (zeroOfEmpty (frame.absent k eq old b lookup).2)
      | some a =>
        obtain ⟨d, hd, sameOwner, sameData, _⟩ := frame.present k a eq old
        cases Option.some.inj (lookup.symm.trans hd)
        by_cases positive : 0 < a.data.size
        · exact Or.inl ⟨a, rfl, sameOwner.symm.trans owner, positive⟩
        · exact Or.inr (zeroOfEmpty (sameData.symm ▸ (by omega : a.data.size = 0)))

/-- A successful one-byte syscall exposes the external Agave span frame directly. -/
theorem vault_one_byte_cpi_span {progId : Pubkey} {s t : SvmState}
    {ip ap al seedPtr sl base width : UInt64}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : sysInvokeSignedC ip ap al seedPtr sl s = .ok 0 t)
    (short : (decodeCpiInvocation s.mem ip ap al seedPtr sl
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataLen = 1)
    (safe : ∀ x, inSpan base width x → ∀ info ∈
      (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      cpiMetaAllowsWrite s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info = true →
      ¬ cpiAccountWritableByte s.mem (decodeCpiInvocation s.mem ip ap al seedPtr sl
        s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) info x) :
    AccMemUnchanged s t base width := by
  obtain ⟨_, _, _, proposed, callback, _⟩ := sysInvokeSignedC_ok0_elim ip ap al seedPtr sl s t run
  have canonical := vault_one_byte_cpi_external env short callback
  exact vault_cpi_span env run _ rfl canonical.2 canonical.1 safe

/-- Owned writable CPI fields read back the callback proposal, including reassigned owner bytes. -/
theorem vault_cpi_owned_header {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64) :
    readPubkey t info.ownerPtr = readPubkey { mem := CpiInvokeAuto.proposal call s } info.ownerPtr ∧
      t.readU64 (info.lamportsPtr + 8) =
        memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) :=
  cpi_owned_header_shared ok member writable owned ownerFit lengthFit

/-- One-byte external assignment remains zero after syscall writeback, even after growth. -/
theorem vault_one_byte_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (dataFit : info.dataPtr.toNat + info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have canonical := vault_one_byte_cpi_external env short ok.success
  exact external_cpi_assigned_zero_shared env ok canonical.2 canonical.1 member writable owned
    ownerFit lengthFit dataFit before after

/-- Commit a stack-only preamble and one external writable CPI account without changing the ledger. -/
theorem vault_one_byte_cpi_commit_frame {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n)
    {call : CpiCallArgs} {s t : SvmState} {info : CpiAccountInfo}
    {keys : List Pubkey} {dead : Nat}
    (nd : b.nonDup j = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (only : ∀ other ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) other = true → other = info)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (foreign : (b.acct j).owner ≠ progId)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have callFrame := cpi_preserves_other_slots b [j.val] run fun other mem wr => by
    obtain rfl := only other mem wr
    exact ⟨j, List.mem_cons_self, nd, scratch, ownerPtr, lamportsPtr, dataPtr, dataLen⟩
  have frame : MemStackOr b.sPre t (b.inDirtySlots [j.val]) :=
    (prep.trans callFrame.2.2.2.2.1).weaken (fun _ h => h.elim False.elim id)
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) (fun k => k = b.key j) :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl frame (AgaveAuto.SlotsAvoid.of_dirtySlots fun i hi =>
      congrArg b.key (Fin.ext (by simpa only [List.mem_singleton] using hi)))
  have ok := CpiInvokeAuto.signedCall_of_run run
  have canonical := vault_one_byte_cpi_external env short ok.success
  exact vault_ledger_of_external_slot accounts foreign (fun a lookup owner =>
    external_cpi_commit_zero_shared b j env ok canonical.2 canonical.1 nd member writable owned
      ownerPtr lamportsPtr dataPtr dataLen
      (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) nd)
      foreign lookup owner) inv

theorem vault_amm_exit_call_run {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 336 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiVaultAmmExit matcher amm pfl auth vk bump op s = .ok () t) :
    ∃ (ip ap seed : Ptr) (u : SvmState), sysInvokeSignedC ip ap 3 seed 1 u = .ok 0 t := by
  unfold cpiVaultAmmExit at run
  svm_symexec run
  obtain ⟨seed, u, _, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, v, call, finish⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨zero, same⟩ := SplTokenSpecs.require_ok_elim finish
  have rcZero : rc = 0 := by simpa only [beq_iff_eq] using zero
  subst rc
  subst t
  exact ⟨buf, buf + 88, seed, u, call⟩

open CpiInvokeAuto

private theorem vault_3acc_pda_wire {matcher a0 a1 a2 : AccountView}
    {w0 s0 w1 s1 w2 s2 : UInt8} {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [a0, a1, a2], AccWindow a)
    (run : (do
      let buf ← stackAlloc 336
      let metas := buf + 40
      let infos := buf + 88
      let data := buf + 256
      let sbuf := buf + 264
      storeU8 data 0 op
      CPI.writeMeta metas a0 w0 s0
      CPI.writeMeta (metas + 16) a1 w1 s1
      CPI.writeMeta (metas + 32) a2 w2 s2
      CPI.writeAccountInfo infos a0
      CPI.writeAccountInfo (infos + 56) a1
      CPI.writeAccountInfo (infos + 112) a2
      CPI.writeInstruction buf matcher.keyPtr metas 3 data 1
      let signersArr ← writePvPdaSeeds sbuf vk bump
      let rc ← sysInvokeSignedC buf infos 3 signersArr 1
      SolanaM.require (rc == 0) rc) s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)] [a0, a1, a2] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u := by
  svm_symexec run
  obtain ⟨seed, u, seeds, tail⟩ := (bind_ok_iff ..).mp run
  have bg : CpiScratchBudget s 336 buf :=
    ⟨⟨Nat.le_trans (by decide) room, hi⟩,
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le (by decide) room), hbuf⟩
  let L : CpiBufLayout := ⟨buf, buf + 40, buf + 88,
    [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)], [a0, a1, a2], buf + 264 + 56, 1⟩
  have fit : L.Fits buf s.stackSp := CpiBufLayout.Fits.of_metasFirst
    (buf := buf) (entries := L.entries) (views := L.views) (groups := buf + 264 + 56) (count := 1)
    (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 3 + 56 * 3 ≤ s.stackSp.toNat
      have := bg.fit (k := 0) (w := 256) (by decide)
      rw [u64_add_0] at this
      omega) hi (by simp [L]) (by simp [L])
  have sc1 : CpiScratchFrame buf s.stackSp s s₁ :=
    hs₁ ▸ (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ :
      CpiScratchFrame buf s.stackSp s (SymExec.withStackSp s buf))
  have hStoreBound : buf.toNat ≤ (buf + 256 + 0).toNat ∧ (buf + 256 + 0).toNat + 1 ≤ s.stackSp.toNat := by
    simpa only [u64_add_0] using bg.fit (k := 256) (w := 1) (by decide)
  have sc2 : CpiScratchFrame buf s.stackSp s s₂ :=
    sc1.step_storeU8 hStoreBound (by
      rw [hs₂]
      rfl)
  simp only [u64_add_assoc, UInt64.reduceAdd] at hwriteMeta_1 hwriteMeta_2 hwriteAccountInfo_1 hwriteAccountInfo_2
  obtain ⟨wire, _, sc9, _⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 256) (kM := 40) (kI := 88)
    matcher ⟨buf + 256, 1⟩ fit sc2 windows rfl rfl rfl rfl rfl (by simp) (by simp)
    (by simp only [L, List.length_cons, List.length_nil]
        decide) (by simp only [L, List.length_cons, List.length_nil]
                    decide)
    (by simp only [L, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
        exact ⟨(), s₃, hwriteMeta, (), s₄, hwriteMeta_1, (), s₅, hwriteMeta_2, True.intro, rfl⟩)
    (by simp only [L, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff]
        exact ⟨(), s₆, hwriteAccountInfo, (), s₇, hwriteAccountInfo_1, (), s₈, hwriteAccountInfo_2,
          True.intro, rfl⟩)
    hwriteInstruction
  have hdr9 := IxHdrReady.of_write (Nat.le_trans fit.ixBounds.2 hi) hwriteInstruction
  have metas9 : MetasReady s₉ L.metasPtr L.entries := ⟨Nat.le_trans fit.metasBounds.2 hi, by
    have eq := wire.metas
    change decodeCpiMetas s₉.mem (s₉.readU64 (buf + 8)) (s₉.readU64 (buf + 16)).toNat = _ at eq
    rwa [hdr9.2.2.1, hdr9.2.2.2.1] at eq⟩
  obtain ⟨_, spEq, handlerEq, callerEq, allocEq, slotEq, _, outside, _⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (buf + 264) TAG_PV_AUTH vk bump s₉ u seed
      (Nat.le_of_lt (bg.lim (k := 264) (w := 72) (by decide))) seeds
  subst seed
  have sameMem : u.cpiTrace = s₉.cpiTrace ∧ u.callerSlotPrivileges = s₉.callerSlotPrivileges := by
    cases seeds
    exact ⟨rfl, rfl⟩
  have scU := sc9.stepSpan (p := buf + 264) (w := 72) (bg.fit (k := 264) (w := 72) (by decide))
    spEq handlerEq callerEq allocEq slotEq sameMem.1 sameMem.2 outside
  exact ⟨buf, u, CpiInvokeSpec.of_slices (L := L) scU
    (metas9.preserve outside fun _ hx => bg.disjNat (k1 := 40) (w1 := 16 * 3) (k2 := 264) (w2 := 72)
      (by decide) (by decide) (by decide) hx)
    (InfosReady.preserve ⟨wire.infosEnd, wire.infos⟩ outside fun _ hx =>
      bg.disjNat (k1 := 88) (w1 := 56 * 3) (k2 := 264) (w2 := 72) (by decide) (by decide) (by decide) hx)
    (hdr9.preserve outside fun _ hx => bg.disjNat (k1 := 0) (w1 := 40) (k2 := 264) (w2 := 72)
      (by decide) (by decide) (by decide) (by simpa only [u64_add_0] using hx)),
    signedCall_of_checked tail, scU⟩

private theorem vault_3acc_writable_absurd {s u : SvmState} {call : CpiCallArgs}
    {prog a0 a1 a2 target : AccountView} {slice : LeanSVM.ByteSlice} {w0 s0 w1 s1 w2 s2 : UInt8}
    (wire : CpiInvokeSpec s u call prog slice [(a0, w0, s0), (a1, w1, s1), (a2, w2, s2)] [a0, a1, a2])
    (h0 : w0 = 0 ∨ accKey u a0 ≠ accKey u target) (h1 : w1 = 0 ∨ accKey u a1 ≠ accKey u target)
    (h2 : w2 = 0 ∨ accKey u a2 ≠ accKey u target)
    {p : Ptr} (writable : cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo s p target) = true) :
    False := by
  unfold cpiMetaAllowsWrite at writable
  split at writable
  · cases writable
  · rw [wire.metas] at writable
    simp only [expectedCpiMetasList, expectedCpiMeta, List.any_cons, List.any_nil,
      Bool.or_false, expectedCpiInfo] at writable
    have check (a : AccountView) (w sg : UInt8) (hw : w = 0 ∨ accKey u a ≠ accKey u target) :
        ((w != 0) && memEq32 u.mem target.keyPtr a.keyPtr) = false := by
      rcases hw with rfl | hne
      · rfl
      · exact Bool.and_eq_false_iff.mpr (Or.inr
          (Bool.eq_false_iff.mpr fun eq => hne ((memEq32_iff_memReadPubkey ..).mp eq).symm))
    rw [check a0 w0 s0 h0, check a1 w1 s1 h1, check a2 w2 s2 h2] at writable
    cases writable

private theorem vault_3acc_first_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher a0 a1 a2 : AccountView} {slice : LeanSVM.ByteSlice} {s1 s2 : UInt8}
    (wire : CpiInvokeSpec s u call matcher slice
      [(a0, 1, 0), (a1, 0, s1), (a2, 0, s2)] [a0, a1, a2])
    (k1 : accKey u a1 ≠ accKey u a0) (k2 : accKey u a2 ≠ accKey u a0) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr a0 := fun info member writable => by
  rw [wire.infos] at member
  simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · rfl
  · exact (vault_3acc_writable_absurd wire (Or.inr k1.symm) (Or.inl rfl) (Or.inl rfl) writable).elim
  · exact (vault_3acc_writable_absurd wire (Or.inr k2.symm) (Or.inl rfl) (Or.inl rfl) writable).elim

private theorem bundle_accWindow {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix pid n) {i : Fin n} (nd : b.nonDup i = true) :
    AccWindow (b.slotPtr i.val) :=
  ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) (b.slot_info nd).1, by
    have := (b.slot_info nd).2.1
    omega⟩

private theorem vault_3acc_first_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (iProg i0 i1 i2 : Fin n)
    {s u t : SvmState} {buf : Ptr} {s1 s2 : UInt8} {keys : List Pubkey} {dead : Nat}
    (ne1 : i1 ≠ i0) (ne2 : i2 ≠ i0)
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr i0.val) = accKey s (b.slotPtr iProg.val))
    (wire : CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ (b.slotPtr iProg.val) ⟨buf + 256, 1⟩
      [(b.slotPtr i0.val, 1, 0), (b.slotPtr i1.val, 0, s1), (b.slotPtr i2.val, 0, s2)]
      [b.slotPtr i0.val, b.slotPtr i1.val, b.slotPtr i2.val])
    (ok : SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t)
    (scratch : CpiScratchFrame buf s.stackSp s u)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have hdr (i : Fin n) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  have fullPrep : MemStackOr b.sPre u (fun _ => False) :=
    (prep.trans (fun x out => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => out (Or.inl h))))).weaken
      (fun _ h => h.elim id id)
  have hdrU (i : Fin n) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (fullPrep.weaken (fun _ h => h.elim)) (nd i))
  obtain ⟨info, found, rights⟩ := resolveMeta ok.privileges (by
    change (decodeCpiMetas u.mem _ _)[0]? = some (expectedCpiMeta (b.slotPtr i0.val) 1 0)
    rw [wire.metas]
    rfl)
  have resolved := wire.metaInfo 0
  change cpiMetaInfo u.mem _ 0 = resolveKey (cpiInfoKey u.mem) (expectedCpiInfosList s (buf + 88)
    [b.slotPtr i0.val, b.slotPtr i1.val, b.slotPtr i2.val]) (accKey u (b.slotPtr i0.val)) at resolved
  simp only [resolveKey, expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo,
    accKey, memReadPubkey_eq_readPubkey, beq_self_eq_true] at resolved
  obtain rfl := Option.some.inj (found.symm.trans resolved)
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  have foreign : (b.acct i0).owner ≠ progId := by
    have external := envU.noSelf _ _ _ ok.success
    have target := wire.programKey_window (bundle_accWindow b (nd iProg)) hi
    change readPubkey u _ ≠ progId at external
    rw [memReadPubkey_eq_readPubkey, (hdr iProg).1] at target
    rw [← (hdr i0).2.1, owned, (hdr iProg).1]
    exact target ▸ external
  have scratchBound : (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have bound := wire.infosEnd
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16 : (16 : UInt64).toNat = 16 := rfl
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at bound
    rw [u64_add_toNat_noWrap (by omega), h16]
    omega
  exact vault_one_byte_cpi_commit_frame b i0 (nd i0) fullPrep envU ok.run wire.dataLen
    rights.member (rights.writeAllowed rfl) (wire.owned_of_accOwner hi (bundle_accWindow b (nd i0))
      (bundle_accWindow b (nd iProg)) owned)
    (vault_3acc_first_only_writable wire
      (by rw [(hdrU i1).1, (hdrU i0).1]
          exact b.key_ne ne1 (nd i1) (nd i0))
      (by rw [(hdrU i2).1, (hdrU i0).1]
          exact b.key_ne ne2 (nd i2) (nd i0)))
    scratchBound rfl rfl rfl (hdr i0).2.2.1 foreign inv

/-- The shared AMM-exit helper has a one-byte wire and an entirely stack-only preamble. -/
theorem vault_amm_exit_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump op : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiVaultAmmExit matcher amm pfl auth vk bump op s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run

/-- The AMM-exit wire gives writable access only to its first account-info record. -/
theorem vault_amm_exit_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 0), (auth, 0, 1)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm :=
  vault_3acc_first_only_writable wire pflKey authKey

/-- The shared AMM-exit CPI helper preserves the exact ledger after any stack-only handler prefix. -/
theorem vault_amm_exit_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 5)
    {s t : SvmState} {vk : Ptr} {bump op : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 4) = accKey s (b.slotPtr 3))
    (run : cpiVaultAmmExit (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 1) (b.slotPtr 2)
      vk bump op s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_amm_exit_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 4)) (bundle_accWindow b (nd 1)) (bundle_accWindow b (nd 2))) run
  exact vault_3acc_first_commit_preserves b 3 4 1 2 (by decide) (by decide) nd prep env hi owned
    wire ok scratch inv

private theorem vault_amm_exit_5slots {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {v0 v1 v2 v3 v4 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {s1 t : SvmState} {keys : List Pubkey} {dead : Nat} {op : UInt8} {vk : Ptr} {bump : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller s1.cpiHandler)
    (hparse : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) =
      .ok (n, v0, slice, pid) (serializeTxWithCpi c metas signers ix caller hCpi))
    (chain : CursorChain (serializeTxWithCpi c metas signers ix caller hCpi) [v0, v1, v2, v3, v4])
    (hcount : (5 : UInt64) ≤ n)
    (markers : ∀ a ∈ [v0, v1, v2, v3, v4],
      (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker)
    (hown : readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.ownerPtr v4) =
      readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.keyPtr v3))
    (prep : MemStackOr (serializeTxWithCpi c metas signers ix caller hCpi) s1 (fun _ => False))
    (room : 337 ≤ s1.stackSp.toNat) (hi : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiVaultAmmExit v3 v4 v1 v2 vk bump op s1 = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  obtain ⟨b, nd, slots, _⟩ := bundle_of_cursors [v0, v1, v2, v3, v4] (by simp) bounds hparse rfl chain
    (UInt64.le_iff_toNat_le.mp hcount) markers
  have h1 : v1 = b.slotPtr 1 := slots 1
  have h2 : v2 = b.slotPtr 2 := slots 2
  have h3 : v3 = b.slotPtr 3 := slots 3
  have h4 : v4 = b.slotPtr 4 := slots 4
  rw [h3, h4] at hown
  rw [h1, h2, h3, h4] at run
  have hdr (i : Fin 5) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots (dirty := []) (prep.weaken (fun _ h => h.elim)) (nd i))
  simp only [serializeTxWithCpi_readPubkey] at hown
  have owned : accOwner s1 (b.slotPtr 4) = accKey s1 (b.slotPtr 3) :=
    (hdr 4).2.1.trans ((b.slot_info (nd 4)).2.2.2.2.1.symm.trans
      (hown.trans ((b.slot_info (nd 3)).2.2.2.1.trans (hdr 3).1.symm)))
  exact vault_amm_exit_commit_preserves b nd prep env room hi owned run inv

private theorem vault_amm_exit_5slots_mulDiv {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {n : UInt64} {v0 v1 v2 v3 v4 : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    {a b d q : UInt64} {s0 s1 t : SvmState} {keys : List Pubkey} {dead : Nat}
    {op : UInt8} {vk : Ptr} {bump : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (hparse : Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) =
      .ok (n, v0, slice, pid) (serializeTxWithCpi c metas signers ix caller hCpi))
    (chain : CursorChain (serializeTxWithCpi c metas signers ix caller hCpi) [v0, v1, v2, v3, v4])
    (hcount : (5 : UInt64) ≤ n)
    (markers : ∀ x ∈ [v0, v1, v2, v3, v4],
      (serializeTxWithCpi c metas signers ix caller hCpi).readU8 x = ABI.nonDupMarker)
    (hown : readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.ownerPtr v4) =
      readPubkey (serializeTxWithCpi c metas signers ix caller hCpi) (AccountView.keyPtr v3))
    (hmul : Math.mulDiv64 a b d s0 = .ok q s1)
    (hframe : SymExec.SymFrame (fun _ => False) (serializeTxWithCpi c metas signers ix caller hCpi) s1)
    (hstack : MathSpecs.StackStep (serializeTxWithCpi c metas signers ix caller hCpi) s1 8)
    (hmeta : s0.cpiHandler = hCpi)
    (run : cpiVaultAmmExit v3 v4 v1 v2 vk bump op s1 = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have lo : 345 ≤ STACK_MEM_HI.toNat := by decide
  have stackLower : STACK_MEM_HI.toNat - 8 ≤ s1.stackSp.toNat := hstack.1
  exact vault_amm_exit_5slots bounds
    ((MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmul).2.2.2.2.2.2.2 ▸ hmeta ▸ env)
    hparse chain hcount markers hown (hframe.to_memStackOr (Nat.le_refl _)) (by omega) hstack.2 run inv

private theorem vault_amm_exit_request_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleRequestVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix caller hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  unfold handleRequestVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  exact vault_amm_exit_5slots_mulDiv bounds env hparse ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, trivial⟩
    hreq (mem5 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5) (hreq_15.trans hreq_9.symm)
    hmulDiv hframe hstack rfl run inv

/-- Successful opcode 7 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_request_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleRequestVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
  vault_amm_exit_request_impl bounds env run inv

private theorem vault_amm_exit_cancel_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleCancelVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  have room : 8 ≤ (serializeTxWithCpi c metas signers ix caller hCpi).stackSp.toNat := by
    change 8 ≤ STACK_MEM_HI.toNat
    decide
  unfold handleCancelVaultAmmExit at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup]
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  exact vault_amm_exit_5slots bounds env hparse ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, trivial⟩
    hreq (mem5 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5) (hreq_15.trans hreq_9.symm) (fun _ _ => rfl)
    (by decide : 337 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) run inv

/-- Successful opcode 8 reaches the shared external CPI commit bridge. -/
theorem vault_amm_exit_cancel_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (run : handleCancelVaultAmmExit ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
  vault_amm_exit_cancel_impl bounds env run inv

/-- Opcode 7 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_request_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 7)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_request_amm_exit_run
    fun _ run => vault_amm_exit_request_commit_preserves bounds env run inv

/-- Opcode 8 preserves the exact vault receipt enumeration and dead-share amount. -/
theorem vault_compiled_amm_exit_cancel_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 8)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_cancel_amm_exit_run
    fun _ run => vault_amm_exit_cancel_commit_preserves bounds env run inv

/-- Both queue opcodes and invalid instructions retain the exact keys and dead shares. -/
theorem vault_compiled_queue_or_invalid_preserves_share_ledger
    {progId vault : Pubkey} {c : Chain} {keys : List Pubkey} {dead : Nat}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    (opcode : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨
      10 ≤ (byteArrayRead ix 0).toNat)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead'
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) ∧
      (dead = 0 ∨ dead' = dead) := by
  rcases opcode with short | request | cancel | unsupported
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
  · by_cases short : ix.size = 0
    · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inl short) inv
    · exact ⟨keys, dead, vault_compiled_request_preserves bounds (by omega) request inv, Or.inr rfl⟩
  · exact vault_compiled_cancel_or_invalid_preserves_share_ledger bounds (Or.inr (Or.inl cancel)) inv
  · exact vault_compiled_invalid_preserves_share_ledger bounds (Or.inr unsupported) inv

open LeanSVM.CPI LeanSVM.Verify.DoStep

private def vault_matcher_cpi (percProg vaultPfl vaultAuthPda mc : AccountView)
    (vk : Ptr) (bump : UInt8) : SolanaM Unit := do
  let buf ← stackAlloc 336
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 264
  storeU8 data 0 IxOp.setPortfolioMatcher
  writeMeta metas        vaultPfl     1 0
  writeMeta (metas + 16) vaultAuthPda 0 1
  writeMeta (metas + 32) mc           0 0
  writeAccountInfo infos         vaultPfl
  writeAccountInfo (infos + 56)  vaultAuthPda
  writeAccountInfo (infos + 112) mc
  writeInstruction buf (AccountView.keyPtr percProg) metas 3 data 1
  let signersArr ← writePvPdaSeeds sbuf vk bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

theorem vault_matcher_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : vault_matcher_cpi matcher amm pfl auth vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run

theorem vault_matcher_only_writable {s u : SvmState} {call : CpiCallArgs}
    {matcher amm pfl auth : AccountView} {slice : LeanSVM.ByteSlice}
    (wire : CpiInvokeSpec s u call matcher slice
      [(amm, 1, 0), (pfl, 0, 1), (auth, 0, 0)] [amm, pfl, auth])
    (pflKey : accKey u pfl ≠ accKey u amm) (authKey : accKey u auth ≠ accKey u amm) :
    ∀ info ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) info = true →
      info = expectedCpiInfo s call.infosPtr amm :=
  vault_3acc_first_only_writable wire pflKey authKey

theorem vault_matcher_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 6)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {keys : List Pubkey} {dead : Nat}
    (nd : ∀ i, b.nonDup i = true) (prep : MemStackOr b.sPre s (fun _ => False))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (owned : accOwner s (b.slotPtr 2) = accKey s (b.slotPtr 4))
    (run : vault_matcher_cpi (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 5)
      vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_matcher_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 2)) (bundle_accWindow b (nd 3)) (bundle_accWindow b (nd 5))) run
  exact vault_3acc_first_commit_preserves b 4 2 3 5 (by decide) (by decide) nd prep env hi owned
    wire ok scratch inv

private theorem vault_subset_pure (vData markets : Ptr) (count i n : UInt64) :
    PureM (checkSubsetMarketsLoop vData markets count i n) := by
  induction i using checkSubsetMarketsLoop.induct (mcCount := n) with
  | case1 i hi ih =>
    rw [checkSubsetMarketsLoop, dite_eq_left hi]
    exact .bind (.loadU64 _ _) fun _ =>
      .bind (Percolator.Verify.TypedVaultAmmRewards.pure_checkPvMarketAllowedLoop _ _ _ _) fun _ => ih
  | case2 i hi =>
    rw [checkSubsetMarketsLoop, dite_eq_right hi]
    exact PureM.pure _

private theorem vault_no_custom_pure (d : Ptr) (i n : UInt64) :
    PureM (checkAmmNoCustomFeedLoop d i n) := by
  induction i using checkAmmNoCustomFeedLoop.induct d n with
  | case1 i hi ih =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_left hi]
    exact .bind (.loadU8 _ _) fun _ => .bind (.loadU64 _ _) fun _ =>
      .bind (.loadU64 _ _) fun _ => .bind (.require _ _) fun _ => ih
  | case2 i hi =>
    rw [checkAmmNoCustomFeedLoop, dite_eq_right hi]
    exact PureM.pure _

private theorem vault_set_matcher_impl {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead
      (executeChainTxnWithCpi c caller PercolatorVault.dispatch metas signers ix hCpi) := by
  refine vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_set_matcher_run ?_
  intro _ hrun
  unfold handleSetVaultMatcher at hrun
  svm_symexec hrun using [checkPvVault, PercolatorVault.requireNonDup, pvPubkeyIsZero]
  obtain ⟨⟨⟩, _, hrun⟩ := (do_bind_pure_ok_iff (vault_subset_pure _ _ _ _ _) ..).mp hrun
  obtain ⟨⟨⟩, _, hrun⟩ := (do_bind_pure_ok_iff (vault_no_custom_pure _ _ _) ..).mp hrun
  svm_peel_ext_all hrun
  change vault_matcher_cpi percProg vaultPfl vaultAuthPda mc vault.keyPtr
    ((serializeTxWithCpi c metas signers ix caller hCpi).readU8 (vault.dataPtr + PvOff.pdaBump))
    (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () _ at hrun
  let P := fun a => (serializeTxWithCpi c metas signers ix caller hCpi).readU8 a = ABI.nonDupMarker
  obtain ⟨b, nd, slots, _⟩ := bundle_of_cursors [vault, payer, vaultPfl, vaultAuthPda, percProg, mc]
    (by simp) bounds hparse rfl ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, trivial⟩
    (UInt64.le_iff_toNat_le.mp hreq) (mem6 P hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6)
  have h2 : vaultPfl = b.slotPtr 2 := slots 2
  have h3 : vaultAuthPda = b.slotPtr 3 := slots 3
  have h4 : percProg = b.slotPtr 4 := slots 4
  have h5 : mc = b.slotPtr 5 := slots 5
  rw [h2, h3, h4] at hreq_14
  rw [h2, h3, h4, h5] at hrun
  exact vault_matcher_commit_preserves b (s := serializeTxWithCpi c metas signers ix caller hCpi)
    nd (fun _ _ => rfl) env (by change 337 ≤ STACK_MEM_HI.toNat
                                decide) (Nat.le_refl _) hreq_14 hrun inv

/-- Opcode 1 retains the same receipt keys and exact dead shares through Core opcode 22. -/
theorem vault_compiled_set_matcher_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 1)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_set_matcher_impl bounds env nonempty opcode inv

private def vault_init_fill (vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg : AccountView)
    (pdaBump nAllowed8 : UInt8) (lockupSlots depositCap minDeposit withdrawDelaySlots : UInt64)
    (markets : Ptr) : SolanaM Unit := do
  let nAllowed := nAllowed8.toUInt64
  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (PvOff.size >>> 3)
  storeU32 vData PvOff.magic MAGIC_PVAULT
  storeU8  vData PvOff.pdaBump pdaBump
  storeU8  vData PvOff.allowedCount nAllowed8
  pubkeyCopy (vData + PvOff.percProg)           (AccountView.keyPtr percProg)
  pubkeyCopy (vData + PvOff.dex)                (AccountView.keyPtr dex)
  pubkeyCopy (vData + PvOff.vaultPortfolio)     (AccountView.keyPtr vaultPfl)
  pubkeyCopy (vData + PvOff.vaultFeeTok)        (AccountView.keyPtr vaultFeeTok)
  pubkeyCopy (vData + PvOff.allowedMatcherProg) (AccountView.keyPtr allowedMatcherProg)
  storeU64 vData PvOff.lockupSlots lockupSlots
  storeU64 vData PvOff.depositCap  depositCap
  storeU64 vData PvOff.minDeposit  minDeposit
  storeU64 vData PvOff.withdrawDelaySlots withdrawDelaySlots
  copyPvMarketsLoop (vData + PvOff.allowedMarkets) markets 0 nAllowed

theorem vault_init_wire {matcher amm pfl auth : AccountView}
    {vk : Ptr} {bump : UInt8} {s t : SvmState}
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [amm, pfl, auth], AccWindow a)
    (run : cpiInitPvPortfolio matcher amm pfl auth vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ matcher ⟨buf + 256, 1⟩
        [(amm, 1, 0), (pfl, 1, 0), (auth, 0, 1)] [amm, pfl, auth] ∧
      SignedCpiCallSpec ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u :=
  vault_3acc_pda_wire room hi windows run

private theorem vault_opt_pure (ix : LeanSVM.ByteSlice) (minLen off : UInt64) :
    PureM (OracleAmmMatcher.ammOptIxU64 ix minLen off) := by
  unfold OracleAmmMatcher.ammOptIxU64
  exact PureM.ite _ (fun _ => PureM.loadU64 _ _) (fun _ => PureM.pure _)

private theorem vault_init_split {input : Ptr} {s t : SvmState}
    (run : handleInitVault input s = .ok () t) :
    ∃ (vault payer dex pfl auth fee core matcher : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (delay : UInt64) (u : SvmState),
      Input.parseStrict8 input PErr.aliasedAccounts s =
        .ok (vault, payer, dex, pfl, auth, fee, core, matcher, ix, pid) s ∧
      s.readU8 (vault + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s vault = readPubkey s pid ∧
      s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
      s.readU32 vault.dataPtr = 0 ∧ (s.readU8 (ix.ptr + 2)).toUInt64 ≤ MAX_LEGS ∧
      vault_init_fill vault dex pfl fee core matcher (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2))
        (s.readU64 (ix.ptr + 4)) (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay
        (ix.ptr + 28) s = .ok () u ∧
      cpiInitPvPortfolio core dex pfl auth vault.keyPtr (s.readU8 (ix.ptr + 1)) u = .ok () t := by
  unfold handleInitVault at run
  svm_symexec run
  obtain ⟨delay, _, run⟩ := (do_bind_pure_ok_iff (vault_opt_pure _ _ _) ..).mp run
  unfold checkSplTokenOwnerPtr at run
  svm_peel_ext_all run
  have joined : (vault_init_fill vault dex vaultPfl vaultFeeTok percProg allowedMatcherProg
    (s.readU8 (ix.ptr + 1)) (s.readU8 (ix.ptr + 2)) (s.readU64 (ix.ptr + 4))
    (s.readU64 (ix.ptr + 12)) (s.readU64 (ix.ptr + 20)) delay (ix.ptr + 28) >>= fun _ =>
      cpiInitPvPortfolio percProg dex vaultPfl vaultAuthPda vault.keyPtr (s.readU8 (ix.ptr + 1))) s = .ok () t := by
    simpa only [vault_init_fill, bind_assoc] using run
  obtain ⟨⟨⟩, u, fill, cpi⟩ := (bind_ok_iff ..).mp joined
  exact ⟨vault, _payer, dex, vaultPfl, vaultAuthPda, vaultFeeTok, percProg, allowedMatcherProg,
    ix, progId, delay, u, hparse, hreq_2, hreq_3, hreq_4, by simpa only [u64_add_0] using hreq_5,
    hreq_6.1.2, fill, cpi⟩

private theorem vault_copy_frame (d src : Ptr) (i n : UInt64) (bound : n ≤ MAX_LEGS)
    (valid : SpanValid d 64) : ∀ s t,
    copyPvMarketsLoop d src i n s = .ok () t →
    MemStackOr s t (inSpan d 64) ∧ t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  induction i using copyPvMarketsLoop.induct (count := n) with
  | case1 i hi ih =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_left hi] at run
    svm_symexec run
    have index : i.toNat < 8 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hi) (UInt64.le_iff_toNat_le.mp bound)
    have mul : (i * 8).toNat = i.toNat * 8 := by
      rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have storeFrame : MemStackOr s s₁ (inSpan d 64) := by svm_pres_close
    obtain ⟨frame, stack, handler⟩ := ih _ _ run
    exact ⟨storeFrame.trans_same frame, stack.trans (hs₁ ▸ rfl), handler.trans (hs₁ ▸ rfl)⟩
  | case2 i hi =>
    intro s t run
    rw [copyPvMarketsLoop, dite_eq_right hi] at run
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    exact ⟨MemStackOr.refl _ _, rfl, rfl⟩

private theorem vault_copy_handler {dst src : Ptr} {s t : SvmState}
    (run : pubkeyCopy dst src s = .ok () t) : t.cpiHandler = s.cpiHandler := by
  unfold pubkeyCopy at run
  svm_symexec run
  rw [hs₄, hs₃, hs₂, hs₁]
  rfl

private theorem vault_init_fill_frame
    {vault dex pfl fee core matcher : AccountView} {bump count : UInt8}
    {lockup cap minimum delay : UInt64} {markets : Ptr} {s t : SvmState}
    (valid : SpanValid vault.dataPtr PvOff.size) (bound : count.toUInt64 ≤ MAX_LEGS)
    (run : vault_init_fill vault dex pfl fee core matcher bump count lockup cap minimum delay markets s = .ok () t) :
    MemStackOr s t (inSpan vault.dataPtr PvOff.size) ∧
      t.stackSp = s.stackSp ∧ t.cpiHandler = s.cpiHandler := by
  unfold vault_init_fill at run
  svm_symexec run
  obtain ⟨copyFrame, stack, handler⟩ := vault_copy_frame _ _ _ _ bound
    (valid.subspan (off := PvOff.allowedMarkets) (by decide)) _ _ run
  have fillFrame : MemStackOr s s₁₃ (inSpan vault.dataPtr PvOff.size) := by svm_pres_close
  refine ⟨fillFrame.trans_same (copyFrame.weaken fun _ h => valid.inSpan_sub (by decide) h),
    stack.trans (UInt64.toNat_inj.mp (by have := hstack.1
                                         have := hstack.2
                                         omega)), ?_⟩
  have z := (zeroWords_metaPres _ _ _).cpiHandler hzero
  have before : s₁₃.cpiHandler = s.cpiHandler := by
    simp only [hs₁₃, hs₁₂, hs₁₁, hs₁₀, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    rw [vault_copy_handler hcopy_4, vault_copy_handler hcopy_3, vault_copy_handler hcopy_2,
      vault_copy_handler hcopy_1, vault_copy_handler hcopy]
    simpa only [hs₄, hs₃, hs₂, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8] using z
  exact handler.trans before

private theorem vault_info_byte_in_slot {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (j : Fin n) {info : CpiAccountInfo}
    {mem : Ptr → UInt8} {inv : CpiInvocation} {x : Ptr}
    (nd : b.nonDup j = true) (high : STACK_MEM_HI.toNat ≤ x.toNat)
    (scratch : (info.infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat)
    (ownerPtr : info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val))
    (lamportsPtr : info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset)
    (dataPtr : info.dataPtr = b.dataPtr j.val)
    (dataLen : info.dataLen = UInt64.ofNat (b.acct j).data.size)
    (hit : cpiAccountWritableByte mem inv info x) :
    inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
  have sz := (b.slot_info nd).2.1
  have hdrEnd : (b.slotPtr j.val).toNat + 88 < 2 ^ 64 := by
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    omega
  have op : (AccountView.ownerPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 40 :=
    FrameAuto.ownerPtr_noWrap hdrEnd
  have lp : (b.slotPtr j.val + ABI.accLamportsOffset).toNat = (b.slotPtr j.val).toNat + 72 :=
    u64_add_toNat_noWrap (by
      change (b.slotPtr j.val).toNat + 72 < 2 ^ 64
      omega)
  have len : (b.slotPtr j.val + ABI.accLamportsOffset + 8).toNat = (b.slotPtr j.val).toNat + 80 := by
    rw [u64_add_assoc]
    exact FrameAuto.dataLenOffset_noWrap hdrEnd
  have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 := FrameAuto.dataPtr_noWrap hdrEnd
  have size : info.dataLen.toNat = (b.acct j).data.size :=
    dataLen ▸ UInt64.toNat_ofNat_of_lt' (by
      change (b.acct j).data.size < 2 ^ 64
      omega)
  dsimp only [cpiAccountWritableByte] at hit
  rw [lamportsPtr, dataPtr, ownerPtr] at hit
  have : (8 : UInt64).toNat = 8 := rfl
  have : (32 : UInt64).toNat = 32 := rfl
  have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hit with h | ⟨_, h | small | h | ⟨_, h⟩⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · have : (info.infoPtr + 16).toNat ≤ x.toNat ∧ x.toNat < (info.infoPtr + 16).toNat + 8 := small
    exact False.elim (by omega)
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩
  · exact ⟨Nat.le_trans (by omega) h.1, Nat.lt_of_lt_of_le h.2 (by omega)⟩

private theorem vault_cpi_mem_frame {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    {W : Ptr → Prop} (env : CpiAgaveStrict progId s.cpiHandler)
    (run : CpiStep call 0 s t) (short : (call.inv s).dataLen = 1)
    (safe : ∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨ W x) → ∀ info ∈ (call.inv s).infos,
      cpiMetaAllowsWrite s.mem (call.inv s) info = true → ¬ cpiAccountWritableByte s.mem (call.inv s) info x) :
    MemStackOr s t W := by
  obtain ⟨_, _, _, _, callback, _⟩ := sysInvokeSignedC_ok0_elim
    call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen s t run
  have canonical := vault_one_byte_cpi_external env short callback
  exact fun x hx => vault_cpi_mem_eq_of_safe env run canonical.2 canonical.1 (safe x hx)

private theorem vault_init_cpi_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 8) (nd : ∀ i, b.nonDup i = true)
    {s t : SvmState} {vk : Ptr} {bump : UInt8} {a : ChainAcct} {keys : List Pubkey} {dead : Nat}
    (old : c.accts (b.key 0) = some a) (size : a.data.size = PvOff.size.toNat)
    (zero : byteArrayReadU32 a.data 0 = 0) (writable : metaIsWritable metas (b.key 0) = true)
    (prep : MemStackOr b.sPre s (b.inDirtyDataSlots [0]))
    (env : CpiAgaveStrict progId s.cpiHandler)
    (room : 337 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : cpiInitPvPortfolio (b.slotPtr 6) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 4) vk bump s = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  have hdr (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots prep (nd i))
  obtain ⟨buf, u, wire, ok, scratch⟩ := vault_init_wire room hi
    (mem3 AccWindow (bundle_accWindow b (nd 2)) (bundle_accWindow b (nd 3)) (bundle_accWindow b (nd 4))) run
  let call : CpiCallArgs := ⟨buf, buf + 88, 3, buf + 264 + 56, 1⟩
  have fullPrep : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) :=
    (prep.trans (fun x out => wire.above x (Nat.le_trans hi (Nat.le_of_not_gt fun h => out (Or.inl h))))).weaken
      fun _ hit => hit.elim id False.elim
  have hdrU (i : Fin 8) := b.slot_hdr_info_of_unchanged (nd i)
    (b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd i))
  let info (j : Fin 8) := expectedCpiInfo s (if j = 2 then call.infosPtr else call.infosPtr + 56) (b.slotPtr j.val)
  have cover : ∀ other ∈ (call.inv u).infos, cpiMetaAllowsWrite u.mem (call.inv u) other = true →
      ∃ j : Fin 8, j ∈ [2, 3] ∧ other = info j := fun other member wr => by
    rw [wire.infos] at member
    simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact (vault_3acc_writable_absurd wire
        (Or.inr (by rw [(hdrU 2).1, (hdrU 4).1]
                    exact b.key_ne (by decide) (nd 2) (nd 4)))
        (Or.inr (by rw [(hdrU 3).1, (hdrU 4).1]
                    exact b.key_ne (by decide) (nd 3) (nd 4)))
        (Or.inl rfl) wr).elim
  have infoSmall (j : Fin 8) (member : j ∈ [2, 3]) : ((info j).infoPtr + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have endBound := wire.infosEnd
    have lim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h56 : (56 : UInt64).toNat = 56 := rfl
    change (buf + 88).toNat + 56 * 3 ≤ STACK_MEM_HI.toNat at endBound
    have second : (buf + 88 + 56).toNat = (buf + 88).toNat + 56 := by
      rw [u64_add_toNat_noWrap (by omega), h56]
    rcases (by simpa using member : j = 2 ∨ j = 3) with rfl | rfl
    · rw [show (info 2).infoPtr = buf + 88 from rfl, u64_add_toNat_noWrap (by omega), h16]
      omega
    · rw [show (info 3).infoPtr = buf + 88 + 56 from rfl, u64_add_toNat_noWrap (by omega), second, h16]
      omega
  have envU : CpiAgaveStrict progId u.cpiHandler := scratch.handler ▸ env
  let dirty : List (Fin 8) := [2, 3].filter fun j =>
    cpiMetaAllowsWrite u.mem (call.inv u) (info j) && memEq32 u.mem (info j).ownerPtr (call.inv u).progKeyPtr
  let D : Pubkey → Prop := fun k => k = b.key 0 ∨ ∃ j ∈ dirty, k = b.key j
  let W := fun x => b.inDirtySlots (0 :: dirty.map Fin.val) x ∨
    inSpan (b.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.slotPtr 3 + ABI.accLamportsOffset) 8 x
  have callFrame : MemStackOr u t W :=
    vault_cpi_mem_frame envU ok.run wire.dataLen fun x outside other member wr hit => by
      obtain ⟨j, memberJ, rfl⟩ := cover other member wr
      rcases hit with lam | ⟨owned, rest⟩
      · exact outside (Or.inr (Or.inr (by rcases (by simpa using memberJ : j = 2 ∨ j = 3) with rfl | rfl
                                          · exact Or.inl lam
                                          · exact Or.inr lam)))
      · have dj : j ∈ dirty := List.mem_filter.mpr ⟨memberJ, Bool.and_eq_true_iff.mpr ⟨wr, owned⟩⟩
        exact outside (Or.inr (Or.inl ⟨j, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, dj, rfl⟩), nd j,
          vault_info_byte_in_slot b j (nd j) (Nat.le_of_not_gt fun h => outside (Or.inl h))
            (infoSmall j memberJ) rfl rfl rfl (hdr j).2.2.1 (Or.inr ⟨owned, rest⟩)⟩))
  have allFrame : MemStackOr b.sPre t W := (fullPrep.trans callFrame).weaken fun _ hit => hit.elim
    (fun localWrite =>
      let ⟨j, m, nj, ins⟩ := b.inDirtyDataSlots_sub_inDirtySlots localWrite
      Or.inl ⟨j, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp m)), nj, ins⟩) id
  have accounts : AgaveAuto.AccountFrame c (commitTx c metas signers t) D :=
    AgaveAuto.accountFrame_of_avoid b.hB rfl allFrame
      ((AgaveAuto.SlotsAvoid.of_dirtySlots fun j member => by
        rcases List.mem_cons.mp member with eq | tail
        · exact Or.inl (congrArg b.key (Fin.ext eq))
        · obtain ⟨i, memberI, eq⟩ := List.mem_map.mp tail
          exact Or.inr ⟨i, memberI, congrArg b.key (Fin.ext eq.symm)⟩).union
        ((TypedSimpleWire.lamports_avoid b (nd 2)).union (TypedSimpleWire.lamports_avoid b (nd 3))))
  have foreign (j : Fin 8) (member : j ∈ dirty) : (b.acct j).owner ≠ progId := fun eq => by
    have ownEq := (memEq32_iff_memReadPubkey ..).mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp member).2).2
    change accOwner u (b.slotPtr j.val) = readPubkey u (call.inv u).progKeyPtr at ownEq
    rw [(hdrU j).2.1] at ownEq
    exact envU.noSelf _ _ _ ok.success (ownEq.symm.trans eq)
  have oldNotMagic {r : ChainAcct} (hr : c.accts (b.key 0) = some r) {m : UInt32} (hm : (0 : UInt32) ≠ m)
      (hmag : byteArrayReadU32 r.data 0 = m) : False := by
    cases Option.some.inj (old.symm.trans hr)
    exact hm (zero.symm.trans hmag)
  have notForeign {j : Fin 8} (member : j ∈ dirty) {r : ChainAcct} (hr : c.accts (b.key j) = some r)
      (ow : r.owner = progId) : False := foreign j member (by
    change (c.acctOrEmpty (b.key j)).owner = progId
    rwa [AgaveAuto.acctOrEmpty_eq_of_lookup hr])
  have ro0 := (cpi_readonly_readback b 0 wire ok hi ⟨nd 0, writable⟩
    (fun i hi => b.hdr_unchanged_of_inDirtyDataSlots prep hi)
    (mem3 (fun a => ∃ i : Fin 8, b.nonDup i = true ∧ a = b.slotPtr i.val)
      ⟨2, nd 2, rfl⟩ ⟨3, nd 3, rfl⟩ ⟨4, nd 4, rfl⟩)
    (fun p mem => by
      rw [wire.infos] at mem
      have slotNe (j : Fin 8) (ne : (0 : Fin 8) ≠ j) (q : Ptr)
          (eq : expectedCpiInfo s p (b.slotPtr 0) = expectedCpiInfo s q (b.slotPtr j.val)) : False := by
        have keyEq : AccountView.keyPtr (b.slotPtr 0) = AccountView.keyPtr (b.slotPtr j.val) :=
          congrArg CpiAccountInfo.keyPtr eq
        have h01 : readPubkey s (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 := (hdr 0).1
        rw [keyEq] at h01
        exact b.key_ne ne (nd 0) (nd j) (h01.symm.trans (hdr j).1)
      simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with eq | eq | eq
      · exact (slotNe 2 (by decide) _ eq).elim
      · exact (slotNe 3 (by decide) _ eq).elim
      · exact (slotNe 4 (by decide) _ eq).elim)).1
  refine vault_excluded_ledger accounts ?_ ?_ ?_ inv
  · rintro (eq | ⟨j, member, eq⟩)
    · obtain ⟨_, hr, _, _, magic⟩ := inv.vaultLive
      exact oldNotMagic (eq ▸ hr) (by decide) magic
    · obtain ⟨_, hr, owner, _, _⟩ := inv.vaultLive
      exact notForeign member (eq ▸ hr) owner
  · rintro k (rfl | ⟨j, member, rfl⟩)
    · exact fun ⟨_, hr, _, _, magic, _⟩ => oldNotMagic hr (by decide) magic
    · exact fun ⟨_, hr, owner, _, _, _⟩ => notForeign member hr owner
  · rintro k (rfl | ⟨j, member, rfl⟩)
    · rintro ⟨_, hr, _, rs, _, _⟩
      cases Option.some.inj (ro0.lookup.symm.trans hr)
      rw [ro0.data_eq, readByteArray_size, TypedSimpleWire.acct_eq b old, size] at rs
      exact (by decide : PvOff.size.toNat ≠ PvRecOff.size.toNat) rs
    · obtain ⟨memberJ, flags⟩ := List.mem_filter.mp member
      obtain ⟨wr, owned⟩ := Bool.and_eq_true_iff.mp flags
      have canonical := vault_one_byte_cpi_external envU wire.dataLen ok.success
      rintro ⟨_, hr, owner, _, magic, _⟩
      have assigned := external_cpi_commit_zero_shared b j envU ok canonical.2 canonical.1 (nd j)
        (by rw [wire.infos]
            rcases (by simpa using memberJ : j = 2 ∨ j = 3) with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self)
        wr owned rfl rfl rfl (hdr j).2.2.1 (b.hdr_unchanged_of_inDirtyDataSlots fullPrep (nd j))
        (foreign j member) hr owner
      rw [assigned] at magic
      exact (by decide : (0 : UInt32) ≠ MAGIC_PVREC) magic

private theorem vault_init_handler_commit_preserves {caller vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {t : SvmState} {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict caller hCpi)
    (run : handleInitVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix caller hCpi) = .ok () t)
    (inv : VaultShareLedgerInv caller vault keys dead c) :
    VaultShareLedgerInv caller vault keys dead (commitTx c metas signers t) := by
  obtain ⟨fresh, _, dex, pfl, auth, _, core, _, _, pid, _, u,
    parsed, writable, owner, length, zero, count, fill, cpi⟩ := vault_init_split run
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix caller hCpi bounds
  obtain ⟨_, scount, hfresh, _, hdex, hpfl, hauth, _, hcore, _, _, hpid, nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ :=
    valid.parseStrict8_ok parsed
  let b : TxSlotBundle c metas signers ix caller 8 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using scount
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => nd0 | ⟨1, _⟩ => nd1 | ⟨2, _⟩ => nd2 | ⟨3, _⟩ => nd3
      | ⟨4, _⟩ => nd4 | ⟨5, _⟩ => nd5 | ⟨6, _⟩ => nd6 | ⟨7, _⟩ => nd7
      | ⟨_ + 8, h⟩ => absurd h (by omega) }
  have h0 : fresh = b.slotPtr 0 := hfresh
  have h2 : dex = b.slotPtr 2 := hdex
  have h3 : pfl = b.slotPtr 3 := hpfl
  have h4 : auth = b.slotPtr 4 := hauth
  have h6 : core = b.slotPtr 6 := hcore
  have hpid' : pid = b.progIdPtr := hpid
  rw [h0] at writable owner length zero fill cpi
  rw [hpid'] at owner
  rw [h2, h3, h6] at fill cpi
  rw [h4] at cpi
  have own : accOwner b.sPre (b.slotPtr 0) = caller :=
    ((SlotFrameAuto.readCpi accOwner b (b.slotPtr 0)).symm.trans owner).trans
      ((SlotFrameAuto.readCpi readPubkey b b.progIdPtr).trans b.lift_progId)
  have len : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
    simpa only [serializeTxWithCpi_readU64, TxSlotBundle.sPre] using length
  have magic : b.sPre.readU32 (b.dataPtr 0) = 0 := by
    simpa only [serializeTxWithCpi_readU32, TxSlotBundle.sPre, TxSlotBundle.dataPtr, u64_add_0] using zero
  obtain ⟨a, old, _, size, initialZero, accValid⟩ :=
    b.unpack_owned_magic_slot (rfl : b.nonDup 0 = true) (by decide) own len magic
  obtain ⟨frame, stack, handler⟩ := vault_init_fill_frame accValid count fill
  have dataFrame : MemStackOr b.sPre u (b.inDirtyDataSlots [0]) :=
    frame.weaken fun _ => TypedSimpleWire.in_slot_dirty rfl (by simp) old size
  exact vault_init_cpi_commit_preserves b (fun _ => rfl) old size initialZero
    ((b.slot_info rfl).2.2.2.2.2.2.2.2.1.mp writable) dataFrame (handler ▸ env)
    (by rw [stack]
        change 337 ≤ STACK_MEM_HI.toNat
        decide) (stack ▸ Nat.le_refl _) cpi inv

/-- Opcode 0 frames every existing vault ledger with the same keys and exact dead shares. -/
theorem vault_compiled_init_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_handler_preserves bounds nonempty opcode inv vault_dispatch_init_run
    fun _ run => vault_init_handler_commit_preserves bounds env run inv

/-- All vault opcodes except deposit, withdraw and takeover preserve the exact ledger. -/
theorem vault_compiled_nontrading_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (env : CpiAgaveStrict progId hCpi)
    (opcode : ix.size = 0 ∨ (byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 4 ∧
      byteArrayRead ix 0 ≠ 9))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  by_cases short : ix.size = 0
  · rw [vault_compiled_invalid_eq bounds (Or.inl short)]
    exact inv
  have nonempty : 0 < ix.size := by omega
  have allowed := opcode.resolve_left short
  by_cases init : byteArrayRead ix 0 = 0
  · exact vault_compiled_init_preserves bounds env nonempty init inv
  by_cases matcher : byteArrayRead ix 0 = 1
  · exact vault_compiled_set_matcher_preserves bounds env nonempty matcher inv
  by_cases request : byteArrayRead ix 0 = 5
  · exact vault_compiled_request_preserves bounds nonempty request inv
  by_cases cancel : byteArrayRead ix 0 = 6
  · exact vault_compiled_cancel_preserves bounds nonempty cancel inv
  by_cases ammRequest : byteArrayRead ix 0 = 7
  · exact vault_compiled_amm_exit_request_preserves bounds env nonempty ammRequest inv
  by_cases ammCancel : byteArrayRead ix 0 = 8
  · exact vault_compiled_amm_exit_cancel_preserves bounds env nonempty ammCancel inv
  have hne (k : Nat) (hk : (UInt8.ofNat k).toNat = k) (h : byteArrayRead ix 0 ≠ UInt8.ofNat k) :
      (byteArrayRead ix 0).toNat ≠ k := fun eq => h (UInt8.toNat_inj.mp (eq.trans hk.symm))
  have := hne 0 rfl init
  have := hne 1 rfl matcher
  have := hne 2 rfl allowed.1
  have := hne 3 rfl allowed.2.1
  have := hne 4 rfl allowed.2.2.1
  have := hne 9 rfl allowed.2.2.2
  have := hne 5 rfl request
  have := hne 6 rfl cancel
  have := hne 7 rfl ammRequest
  have := hne 8 rfl ammCancel
  rw [vault_compiled_invalid_eq bounds (Or.inr (by omega))]
  exact inv

end Percolator.Verify.TypedShareLedgerVault

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVault."
