import Percolator.Verify.TypedShareLedgerVaultTakeover
import LeanSVM.Verify.DispatchFrameTactic
import LeanSVM.Verify.UInt64ArithAuto

/-!
Committed share-ledger preservation for the compiled vault takeover.
`CpiAgaveStrict` supplies the per-call policy. `CpiTxReallocBounded` separately
bounds every accepted proposal by the immutable transaction-entry capacities.

Accepted original-slot calls preserve caller-owned accounts and exclude receipt magic
on new owner assignments. Concrete marshaling, including all sixteen possible readonly
trail accounts, connects the compiled liquidation and optional fee sweep to those facts.
The counter suffix preserves every ledger field, and reverted execution rolls back.

The final dispatch theorem covers every vault opcode except deposit and withdrawal.
The repeated-growth calculation records why the transaction-wide capacity condition
is needed in addition to Agave's individual-call growth allowance.
-/

namespace Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover

/-- The transaction-entry geometry, shared by every CPI rather than rebuilt after each call. -/
def txSlotLayout (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    OriginalSlotLayout (OriginalSlotIndex (txAccSpecs c metas signers)) :=
  originalSlotLayoutOfValid
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)

/-- Agave's per-call owner policy together with its transaction-wide original-length cap. -/
def CpiAgaveTxStrict {ι : Type} (progId : Pubkey) (L : OriginalSlotLayout ι)
    (hCpi : VerifyCpiHandler) : Prop :=
  CpiAgaveStrict progId hCpi ∧ CpiTxReallocBounded L hCpi

/-- Serialization starts within every original slot's single realloc allowance. -/
theorem txSlotLayout_capacity (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler)
    (bounds : AgaveTxBounds c metas signers ix) :
    (txSlotLayout c metas signers ix progId hCpi bounds).Capacity
      (serializeTxWithCpi c metas signers ix progId hCpi) :=
  originalSlotLayoutOfValid_capacity _

/-- A bundle and the transaction layout have exactly the same immutable slot geometry. -/
theorem txSlotLayout_of_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {n : Nat}
    (b : TxSlotBundle c metas signers ix progId n) (hCpi : VerifyCpiHandler) :
    txSlotLayout c metas signers ix progId hCpi b.hB = originalSlotLayoutOfBundle b hCpi := rfl

/-- The original layout is independent of the callback and proof witnesses. -/
theorem txSlotLayout_eq {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix ix' : ByteArray} {progId progId' : Pubkey} {hCpi hCpi' : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) (bounds' : AgaveTxBounds c metas signers ix') :
    txSlotLayout c metas signers ix progId hCpi bounds =
      txSlotLayout c metas signers ix' progId' hCpi' bounds' := by
  unfold txSlotLayout originalSlotLayoutOfValid
  congr

private theorem slot_len_addr {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    L.slotPtr i + ABI.accDataLenOffset = L.lamportsPtr i + 8 := by
  change _ = L.slotPtr i + ABI.accLamportsOffset + 8
  rw [u64_add_assoc]
  rfl

private theorem not_inSpan_of {p q w m : Ptr} {pN qN : Nat}
    (hp : p.toNat = pN) (hq : q.toNat = qN)
    (disj : pN + w.toNat ≤ qN ∨ qN + m.toNat ≤ pN) {x : Ptr} (hx : inSpan p w x) :
    ¬ inSpan q m x := by
  unfold inSpan at hx ⊢
  omega

private theorem not_inSpan_pt_of {p q m : Ptr} {pN qN : Nat}
    (hp : p.toNat = pN) (hq : q.toNat = qN)
    (disj : pN < qN ∨ qN + m.toNat ≤ pN) : ¬ inSpan q m p := by
  unfold inSpan
  omega

private theorem slot_protected_bytes {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (exec : Bool) (cap : L.Capacity s)
    {Exc : Ptr → Prop}
    (frame : ∀ x, L.inWindow i x → ¬ Exc x → t.mem x = s.mem x)
    (noOwn : ∀ x, inSpan (L.ownerPtr i) 32 x → ¬ Exc x)
    (noLen : ∀ x, inSpan (L.lamportsPtr i + 8) 8 x → ¬ Exc x) :
    (readChainAcctFromSlot t key (L.slotPtr i) exec).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) exec).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) exec).data.size =
        (readChainAcctFromSlot s key (L.slotPtr i) exec).data.size ∧
      ∀ off, off < (readChainAcctFromSlot s key (L.slotPtr i) exec).data.size →
        ((L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off →
          ¬ Exc (L.dataPtr i + UInt64.ofNat off)) →
        byteArrayRead (readChainAcctFromSlot t key (L.slotPtr i) exec).data off =
          byteArrayRead (readChainAcctFromSlot s key (L.slotPtr i) exec).data off := by
  have fits := L.fits i
  have len := L.lengthPtr_toNat i
  have cpiCap := cap i
  rw [← slot_len_addr L i] at cpiCap
  have length : t.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
      s.readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
    rw [slot_len_addr L i]
    refine readU64_eq_of_memEqRange (by omega) fun x hit => frame x ?_ (noLen x hit)
    unfold inSpan at hit
    unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hit
    omega
  refine ⟨?_, ?_, ?_⟩
  · change readPubkey t (L.ownerPtr i) = readPubkey s (L.ownerPtr i)
    exact readPubkey_eq_of_memEqRange (by
      rw [L.ownerPtr_toNat]
      omega)
      (fun x hit => frame x (originalSlot_owner_region L i hit).1 (noOwn x hit))
  · simp only [readChainAcctFromSlot_size, length]
  · intro off fit clean
    simp only [readChainAcctFromSlot_size] at fit
    rw [readChainAcctFromSlot_byte _ _ _ _ _ (length ▸ fit),
      readChainAcctFromSlot_byte _ _ _ _ _ fit]
    change t.mem (L.dataPtr i + UInt64.ofNat off) = s.mem (L.dataPtr i + UInt64.ofNat off)
    have addr : (L.dataPtr i + UInt64.ofNat off).toNat = (L.slotPtr i).toNat + 88 + off := by
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [L.dataPtr_toNat]
        unfold OriginalSlotLayout.capacity at cpiCap
        omega), L.dataPtr_toNat]
    refine frame _ ?_ (clean addr)
    unfold OriginalSlotLayout.inWindow
    unfold OriginalSlotLayout.capacity at cpiCap ⊢
    rw [addr]
    omega

/-- A protected original window retains its owner, serialized length, and complete data. -/
theorem originalSlot_protected_readback {ι : Type} {L : OriginalSlotLayout ι}
    {s t : SvmState} (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s)
    (frame : ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  have lp := L.lamportsPtr_toNat i
  have len := L.lengthPtr_toNat i
  have h8 : (8 : Ptr).toNat = 8 := rfl
  obtain ⟨hOwn, hSz, hByte⟩ := slot_protected_bytes i key executable capacity frame
    (fun x hit => (originalSlot_owner_region L i hit).2)
    (fun x hit => not_inSpan_of len lp (Or.inr (by omega)) hit)
  exact ⟨hOwn, byteArray_ext_of_read_eq hSz fun off bound =>
    hByte off (hSz ▸ bound) (fun addr => not_inSpan_pt_of addr lp (Or.inr (by omega)))⟩

/-- A successful original-slot CPI preserves the complete data of every caller-owned slot. -/
theorem takeover_one_cpi_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data :=
  originalSlot_protected_readback i key executable capacity
    (takeover_one_cpi_owned_frame i env step capacity owner)

/-- Two successful original-slot CPIs retain caller-owned data using one entry capacity. -/
theorem takeover_two_cpis_owned_readback {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (owner : readPubkey s0 (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot s3 key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s0 key (L.slotPtr i) executable).data :=
  originalSlot_protected_readback i key executable capacity
    (takeover_two_cpis_owned_frame i env1 env2 call1 call2 scratch capacity owner)

private theorem commitTx_writable_slot_rel {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) {t : SvmState} {key : Pubkey} {b : ChainAcct}
    (writable : metaIsWritable metas key = true)
    (post : (commitTx c metas signers t).accts key = some b) :
    ∃ i : OriginalSlotIndex (txAccSpecs c metas signers),
      readChainAcctFromSlot t key
        ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
        (c.acctOrEmpty key).executable = b ∧
      ∀ s, (commitTx c metas signers s).accts key =
        some (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
          (c.acctOrEmpty key).executable) := by
  obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
  exact ⟨⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩,
    Option.some.inj (lookup.symm.trans post),
    fun s => commitTx_writable_at_slot c metas signers s writable hj keyEq nd⟩

private theorem commitTx_writable_owned_of_slot_rel {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix) {s t : SvmState}
    {R : ChainAcct → ChainAcct → Prop} (hRefl : ∀ a, R a a)
    (hSlot : ∀ (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool),
      readPubkey s ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId →
      R (readChainAcctFromSlot s key
          ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i) exec)
        (readChainAcctFromSlot t key
          ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i) exec))
    (key : Pubkey) (a : ChainAcct) (old : (commitTx c metas signers s).accts key = some a)
    (owner : a.owner = progId) :
    ∃ b, (commitTx c metas signers t).accts key = some b ∧ R a b := by
  by_cases writable : metaIsWritable metas key = true
  · obtain ⟨i, same, atS⟩ := commitTx_writable_slot_rel bounds writable old
    have initial : readPubkey s
        ((txSlotLayout c metas signers ix progId hCpi bounds).ownerPtr i) = progId := by
      change (readChainAcctFromSlot s key
        ((txSlotLayout c metas signers ix progId hCpi bounds).slotPtr i)
        (c.acctOrEmpty key).executable).owner = progId
      rw [same, owner]
    exact ⟨_, atS t, same ▸ hSlot i key (c.acctOrEmpty key).executable initial⟩
  · have readonly := Bool.eq_false_iff.mpr writable
    rw [commitTx_readOnly_eq c metas signers s readonly] at old
    exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old, hRefl a⟩

/-- Commit reads both CPI results through the original slots, retaining caller-owned account data. -/
theorem takeover_two_cpis_commit_owned {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas signers ix)
    {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) first s0 s1)
    (call2 : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False))
    (capacity : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s0)
    (key : Pubkey) (a : ChainAcct)
    (old : (commitTx c metas signers s0).accts key = some a) (owner : a.owner = progId) :
    ∃ b, (commitTx c metas signers s3).accts key = some b ∧ b.owner = a.owner ∧ b.data = a.data :=
  commitTx_writable_owned_of_slot_rel (R := fun x y => y.owner = x.owner ∧ y.data = x.data)
    bounds (fun _ => ⟨rfl, rfl⟩)
    (fun i key exec init => takeover_two_cpis_owned_readback i key exec env1 env2 call1 call2
      scratch capacity init) key a old owner

/-- External owner assignment retains zero magic after syscall writeback and length capping. -/
theorem takeover_external_cpi_assigned_zero {progId : Pubkey} {call : CpiCallArgs}
    {s t : SvmState} {info : CpiAccountInfo}
    (env : CpiAgaveStrict progId s.cpiHandler)
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t) (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (member : info ∈ (call.inv s).infos)
    (writable : cpiMetaAllowsWrite s.mem (call.inv s) info = true)
    (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true)
    (ownerFit : info.ownerPtr.toNat + 32 ≤ 2 ^ 64)
    (lengthFit : (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64)
    (before : readPubkey s info.ownerPtr ≠ progId) (after : readPubkey t info.ownerPtr = progId) :
    byteArrayReadU32
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) 0 = 0 := by
  have header := vault_cpi_owned_header ok member writable owned ownerFit lengthFit
  have canonical := vault_rejected_cpi_external env reject ok.success
  have zero := env.assignZero s.mem (call.inv s) (CpiInvokeAuto.proposal call s)
    canonical.1 canonical.2 ok.success (env.noSelf _ _ _ ok.success) info member before
    (header.1.symm.trans after)
  have lengths := List.all_eq_true.mp ok.dataLens info member
  simp only [writable, owned, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at lengths
  have oldMax := lengths.1.1.1.2
  have newLen := lengths.1.1.2
  have growth := lengths.1.2
  have maxLen := lengths.2
  have bound : memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8) ≤
      cpiWritebackDataLen info.dataLen
        (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
    rw [← newLen]
    have addBound : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) ≤
        info.dataLen + MAX_PERMITTED_DATA_INCREASE := by
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by
        have hOld := UInt64.le_iff_toNat_le.mp oldMax
        change info.dataLen.toNat ≤ 10485760 at hOld
        change info.dataLen.toNat + 10240 < 2 ^ 64
        omega)]
      exact growth
    by_cases grow : memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16) > info.dataLen
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_true, addBound, maxLen]
      exact UInt64.le_refl _
    · simp only [cpiWritebackDataLen, cpiCappedDataLen, grow, ite_false, oldMax, ite_true]
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at grow
      exact UInt64.le_iff_toNat_le.mpr (by omega)
  have readZero (j : Nat) : byteArrayRead
      (readByteArray t info.dataPtr (t.readU64 (info.lamportsPtr + 8)).toNat) j = 0 := by
    by_cases fit : j < (t.readU64 (info.lamportsPtr + 8)).toNat
    · rw [byteArrayRead_readByteArray _ _ _ _ fit]
      have jFit : j < (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat :=
        header.2 ▸ fit
      have j64 : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' (by
        have := (memReadU64 (CpiInvokeAuto.proposal call s) (info.lamportsPtr + 8)).toNat_lt
        change j < 2 ^ 64
        omega)
      have inside : info.dataPtr + UInt64.ofNat j - info.dataPtr <
          cpiWritebackDataLen info.dataLen
            (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16)) := by
        rw [UInt64.add_comm info.dataPtr, UInt64.add_sub_cancel, UInt64.lt_iff_toNat_lt, j64]
        exact Nat.lt_of_lt_of_le jFit (UInt64.le_iff_toNat_le.mp bound)
      have allow : cpiAddrWritable s.mem (CpiInvokeAuto.proposal call s) (call.inv s)
          (info.dataPtr + UInt64.ofNat j) = true := by
        refine List.any_eq_true.mpr ⟨info, member, ?_⟩
        simp only [cpiAccountWritable, cpiWriteWindowOf, writable, Bool.not_true,
          Bool.false_eq_true, ite_false, owned, Bool.true_or, CpiWriteWindow.contains,
          Bool.true_and, ite_true, inside, decide_true, Bool.or_true]
      rw [ok.writeback _, cpiAddrWritable_mono_mode _ _ _ _ _ allow]
      exact zero j jFit
    · simp [byteArrayRead, readByteArray_size, fit]
  simp only [byteArrayReadU32, readZero]
  rfl

/-- A slot without writable callee-owned infos retains its owner and data bytes. -/
theorem takeover_cpi_unowned_fields_frame {ι : Type} {L : OriginalSlotLayout ι}
    {call : CpiCallArgs} {s t : SvmState} {i : ι}
    (ok : CpiInvokeAuto.SignedCpiCallSpec call s t)
    (direct : cpiModeOf s (call.inv s) = .direct)
    (bounded : CpiTxReallocBounded L s.cpiHandler)
    (binding : ∀ info ∈ (call.inv s).infos, ∃ j, L.Binds info j)
    (before : L.Capacity s)
    (inactive : ∀ info ∈ (call.inv s).infos, L.Binds info i →
      cpiMetaAllowsWrite s.mem (call.inv s) info = true →
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr ≠ true) :
    ∀ x, L.inWindow i x → ¬ inSpan (L.lamportsPtr i) 8 x → t.mem x = s.mem x := by
  have after := bounded s.mem (call.inv s) (CpiInvokeAuto.proposal call s) ok.success binding before
  intro x inside noLamports
  have high : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans (L.above i) inside.1
  rw [ok.writeback x, direct]
  split
  · rename_i hit
    obtain ⟨info, member, writable⟩ := List.any_eq_true.mp hit
    obtain ⟨j, binds⟩ := binding info member
    have write : cpiMetaAllowsWrite s.mem (call.inv s) info = true := by
      cases flag : cpiMetaAllowsWrite s.mem (call.inv s) info
      · simp only [cpiAccountWritable, cpiWriteWindowOf, flag, Bool.not_false, ite_true] at writable
        cases writable
      · rfl
    have bound (owned : memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true) :
        (cpiWritebackDataLen info.dataLen
          (memReadU64 (CpiInvokeAuto.proposal call s) (info.infoPtr + 16))).toNat ≤ L.capacity j :=
      originalSlot_cpi_data_bound ok before binds member write owned (binds.2.2.1 ▸ after info member j binds)
    by_cases same : j = i
    · subst j
      rcases (originalSlot_cpi_write_fields binds bound writable).2 with lamports | ⟨owned, _⟩
      · exact False.elim (noLamports lamports)
      · exact False.elim (inactive info member binds write owned)
    · exact False.elim (L.window_disjoint same
        (originalSlot_cpi_write_in_window binds high bound writable) inside)
  · rfl

/-- A foreign original slot assigned to the caller has zero receipt magic after writeback. -/
theorem takeover_one_cpi_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {call : CpiCallArgs} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env : CpiAgaveStrict progId s.cpiHandler) (step : OriginalSlotCall L call s t)
    (capacity : L.Capacity s)
    (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem))
    (before : readPubkey s (L.ownerPtr i) ≠ progId)
    (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  by_cases active : ∃ info ∈ (call.inv s).infos, L.Binds info i ∧
      cpiMetaAllowsWrite s.mem (call.inv s) info = true ∧
      memEq32 s.mem info.ownerPtr (call.inv s).progKeyPtr = true
  · obtain ⟨info, member, binds, writable, owned⟩ := active
    have := L.fits i
    have zero := takeover_external_cpi_assigned_zero env step.ok reject member writable owned
      (by
        rw [binds.2.1, L.ownerPtr_toNat]
        omega)
      (by
        rw [binds.2.2.1, L.lengthPtr_toNat]
        omega)
      (binds.2.1 ▸ before) (binds.2.1 ▸ after)
    rwa [binds.2.2.1, binds.2.2.2.1, ← slot_len_addr L i] at zero
  · have frame := takeover_cpi_unowned_fields_frame step.ok step.direct step.bounded
      step.binding capacity (fun info member binds writable owned =>
        active ⟨info, member, binds, writable, owned⟩)
    exact False.elim (before ((originalSlot_protected_readback i key executable capacity frame).1.symm.trans after))

/-- A stack-only interval retains the original slot's complete account data and owner. -/
theorem takeover_stack_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (capacity : L.Capacity s) (scratch : MemStackOr s t (fun _ => False)) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data :=
  originalSlot_protected_readback i key executable capacity
    (fun x inside _ => originalSlot_stack_bytes scratch i x inside)

/-- Assignments in either CPI cannot introduce a receipt owned by the caller. -/
theorem takeover_two_cpis_assigned_zero {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {first second : CpiCallArgs} {s0 s1 s2 s3 : SvmState}
    (i : ι) (key : Pubkey) (executable : Bool)
    (env1 : CpiAgaveStrict progId s0.cpiHandler) (env2 : CpiAgaveStrict progId s2.cpiHandler)
    (call1 : OriginalSlotCall L first s0 s1) (call2 : OriginalSlotCall L second s2 s3)
    (scratch : MemStackOr s1 s2 (fun _ => False)) (capacity : L.Capacity s0)
    (reject1 : defaultCpiHandler s0.mem (first.inv s0) = (1, s0.mem))
    (reject2 : defaultCpiHandler s2.mem (second.inv s2) = (1, s2.mem))
    (before : readPubkey s0 (L.ownerPtr i) ≠ progId)
    (after : readPubkey s3 (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot s3 key (L.slotPtr i) executable).data 0 = 0 := by
  have cap1 := (originalSlot_cpi_preserves call1.ok call1.direct call1.bounded call1.binding capacity).1
  have cap2 := originalSlot_capacity_of_stack_frame scratch cap1
  by_cases owned : readPubkey s2 (L.ownerPtr i) = progId
  · have middle := takeover_stack_readback i key executable cap1 scratch
    have zero := takeover_one_cpi_assigned_zero i key executable env1 call1 capacity reject1
      before (middle.1.symm.trans owned)
    rw [(takeover_one_cpi_owned_readback i key executable env2 call2 cap2 owned).2, middle.2]
    exact zero
  · exact takeover_one_cpi_assigned_zero i key executable env2 call2 cap2 reject2 owned after

/-- Account fields observed by the vault ledger, allowing only the two takeover counters to vary. -/
structure TakeoverAccountEq (a b : ChainAcct) : Prop where
  owner : b.owner = a.owner
  size : b.data.size = a.data.size
  bytes : ∀ off, off < a.data.size → (off < 280 ∨ 296 ≤ off) →
    byteArrayRead b.data off = byteArrayRead a.data off

namespace TakeoverAccountEq

theorem of_data {a b : ChainAcct} (owner : b.owner = a.owner) (data : b.data = a.data) :
    TakeoverAccountEq a b :=
  ⟨owner, congrArg ByteArray.size data, fun _ _ _ => congrArg (fun d => byteArrayRead d _) data⟩

theorem trans {a b c : ChainAcct} (ab : TakeoverAccountEq a b) (bc : TakeoverAccountEq b c) :
    TakeoverAccountEq a c :=
  ⟨bc.owner.trans ab.owner, bc.size.trans ab.size,
    fun off fit out => (bc.bytes off (ab.size ▸ fit) out).trans (ab.bytes off fit out)⟩

theorem byte {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (outside : off < 280 ∨ 296 ≤ off) : byteArrayRead b.data off = byteArrayRead a.data off := by
  by_cases fit : off < a.data.size
  · exact eq.bytes off fit outside
  · simp only [byteArrayRead, eq.size, fit, dite_false]

theorem magic {a b : ChainAcct} (eq : TakeoverAccountEq a b) :
    byteArrayReadU32 b.data 0 = byteArrayReadU32 a.data 0 :=
  byteArrayReadU32_eq_of_bytes fun i hi => eq.byte (0 + i) (Or.inl (by omega))

theorem word {a b : ChainAcct} (eq : TakeoverAccountEq a b) (off : Nat)
    (fit : off + 8 ≤ a.data.size) (outside : off + 8 ≤ 280 ∨ 296 ≤ off) :
    byteArrayReadU64 b.data off = byteArrayReadU64 a.data off :=
  byteArrayReadU64_eq_of_bytes fun i hi => eq.bytes (off + i) (by omega) (by omega)

theorem receipt_data {a b : ChainAcct} (eq : TakeoverAccountEq a b)
    (size : a.data.size = PvRecOff.size.toNat) : b.data = a.data := by
  have h152 : PvRecOff.size.toNat = 152 := rfl
  rw [h152] at size
  exact byteArray_ext_of_read_eq eq.size fun off fit => by
    rw [eq.size] at fit
    exact eq.bytes off fit (Or.inl (by omega))

end TakeoverAccountEq

/-- The exact ledger follows from preserved owned fields and exclusion of new receipt magic. -/
theorem takeover_ledger_of_account_fields {progId vault : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (owned : ∀ k a, c.accts k = some a → a.owner = progId →
      ∃ b, post.accts k = some b ∧ TakeoverAccountEq a b)
    (assigned : ∀ k b, post.accts k = some b → b.owner = progId →
      (∃ a, c.accts k = some a ∧ a.owner = progId ∧ TakeoverAccountEq a b) ∨
        byteArrayReadU32 b.data 0 = 0)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead post := by
  have receipts (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    constructor
    · rintro ⟨b, hb, bo, bs, bm, bv⟩
      rcases assigned k b hb bo with ⟨a, ha, ao, eq⟩ | zero
      · have size : a.data.size = PvRecOff.size.toNat := eq.size.symm.trans bs
        have data := eq.receipt_data size
        exact ⟨a, ha, ao, size, data ▸ bm, data ▸ bv⟩
      · exact False.elim ((by decide : (0 : UInt32) ≠ MAGIC_PVREC) (zero ▸ bm))
    · rintro ⟨a, ha, ao, size, magic, binding⟩
      obtain ⟨b, hb, eq⟩ := owned k a ha ao
      have data := eq.receipt_data size
      exact ⟨b, hb, eq.owner.trans ao, eq.size.trans size, data ▸ magic, data ▸ binding⟩
  obtain ⟨a, ha, ao, size, magic⟩ := inv.vaultLive
  obtain ⟨b, hb, eq⟩ := owned vault a ha ao
  have receiptData (k : Pubkey) (hk : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨r, hr, ro, rs, _, _⟩ := inv.receipts.sound k hk
    obtain ⟨r', hr', req⟩ := owned k r hr ro
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hr, AgaveAuto.acctOrEmpty_eq_of_lookup hr']
    exact req.receipt_data rs
  apply vault_ledger_of_fields receipts ⟨b, hb, eq.owner.trans ao, eq.size.trans size,
    eq.magic.trans magic⟩
  · unfold vaultTotalShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalShares.toNat (size ▸ by decide) (by decide)]
  · unfold vaultTotalPendingShares
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup ha, AgaveAuto.acctOrEmpty_eq_of_lookup hb,
      eq.word PvOff.totalPendingShares.toNat (size ▸ by decide) (by decide)]
  · exact fun k hk => congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat)
      (receiptData k hk)
  · exact fun k hk => congrArg
      (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat) (receiptData k hk)
  · exact inv

private theorem counter_span_addr {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    (L.dataPtr i + PvOff.totalTakeoverFees).toNat = (L.slotPtr i).toNat + 368 := by
  have dp := L.dataPtr_toNat i
  have fits := L.fits i
  rw [u64_add_toNat_noWrap (by
    change (L.dataPtr i).toNat + 280 < 2 ^ 64
    omega), dp]
  rfl

/-- Every counter byte remains inside the vault's immutable original slot window. -/
theorem takeover_counter_in_window {ι : Type} (L : OriginalSlotLayout ι) (i : ι) {x : Ptr}
    (hit : inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : L.inWindow i x := by
  have fits := L.fits i
  unfold inSpan at hit
  rw [counter_span_addr L i] at hit
  change _ ≤ _ ∧ _ < _ + (16 : Nat) at hit
  unfold OriginalSlotLayout.inWindow OriginalSlotLayout.capacity
  omega

/-- Counter-only writes preserve a slot byte whenever it is outside that slot's counter offsets. -/
theorem takeover_counter_clean {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16))
    {x : Ptr} (inside : L.inWindow i x)
    (outside : ¬ inSpan (L.dataPtr i + PvOff.totalTakeoverFees) 16 x) : t.mem x = s.mem x := by
  apply frame x
  rintro (stack | counter)
  · exact Nat.not_lt_of_ge (Nat.le_trans (L.above i) inside.1) stack
  · by_cases same : vault = i
    · exact outside (same ▸ counter)
    · exact L.window_disjoint same (takeover_counter_in_window L vault counter) inside

/-- Readback of a counter-only suffix preserves all ledger-observed fields in every original slot. -/
theorem takeover_counter_readback {ι : Type} {L : OriginalSlotLayout ι} {s t : SvmState}
    (vault i : ι) (key : Pubkey) (executable : Bool) (capacity : L.Capacity s)
    (frame : MemStackOr s t (inSpan (L.dataPtr vault + PvOff.totalTakeoverFees) 16)) :
    TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) executable)
      (readChainAcctFromSlot t key (L.slotPtr i) executable) := by
  have op := L.ownerPtr_toNat i
  have lp := L.lengthPtr_toNat i
  have ca := counter_span_addr L i
  have h32 : (32 : Ptr).toNat = 32 := rfl
  have h8 : (8 : Ptr).toNat = 8 := rfl
  have h16 : (16 : Ptr).toNat = 16 := rfl
  obtain ⟨hOwn, hSz, hByte⟩ := slot_protected_bytes i key executable capacity
    (fun x inside out => takeover_counter_clean vault i frame inside out)
    (fun x hit => not_inSpan_of op ca (Or.inl (by omega)) hit)
    (fun x hit => not_inSpan_of lp ca (Or.inl (by omega)) hit)
  exact ⟨hOwn, hSz, fun off fit outside => hByte off fit
    (fun addr => not_inSpan_pt_of addr ca (by omega))⟩

/-- Stack intervals and accepted external original-slot calls, without ledger assumptions. -/
inductive TakeoverCalls {ι : Type} (L : OriginalSlotLayout ι) (progId : Pubkey) :
    SvmState → SvmState → Prop where
  | stack {s t} (frame : MemStackOr s t (fun _ => False)) : TakeoverCalls L progId s t
  | cpi {s t call} (env : CpiAgaveStrict progId s.cpiHandler)
      (step : OriginalSlotCall L call s t)
      (reject : defaultCpiHandler s.mem (call.inv s) = (1, s.mem)) : TakeoverCalls L progId s t
  | seq {s u t} (first : TakeoverCalls L progId s u) (second : TakeoverCalls L progId u t) :
      TakeoverCalls L progId s t

namespace TakeoverCalls

theorem capacity {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s) : L.Capacity t := by
  induction calls with
  | stack frame => exact originalSlot_capacity_of_stack_frame frame before
  | cpi env step reject =>
    exact (originalSlot_cpi_preserves step.ok step.direct step.bounded step.binding before).1
  | seq first second ih1 ih2 => exact ih2 (ih1 before)

theorem owned {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (before : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool) (owner : readPubkey s (L.ownerPtr i) = progId) :
    (readChainAcctFromSlot t key (L.slotPtr i) executable).owner =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).owner ∧
      (readChainAcctFromSlot t key (L.slotPtr i) executable).data =
        (readChainAcctFromSlot s key (L.slotPtr i) executable).data := by
  induction calls with
  | stack frame => exact takeover_stack_readback i key executable before frame
  | cpi env step reject => exact takeover_one_cpi_owned_readback i key executable env step before owner
  | seq first second ih1 ih2 =>
    have ab := ih1 before owner
    have bc := ih2 (first.capacity before) (ab.1.trans owner)
    exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem assigned_zero {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey} {s t : SvmState}
    (calls : TakeoverCalls L progId s t) (capacity : L.Capacity s)
    (i : ι) (key : Pubkey) (executable : Bool)
    (before : readPubkey s (L.ownerPtr i) ≠ progId) (after : readPubkey t (L.ownerPtr i) = progId) :
    byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) executable).data 0 = 0 := by
  induction calls with
  | stack frame =>
    exact False.elim (before ((takeover_stack_readback i key executable capacity frame).1.symm.trans after))
  | cpi env step reject =>
    exact takeover_one_cpi_assigned_zero i key executable env step capacity reject before after
  | @seq s u t first second ih1 ih2 =>
    by_cases owner : readPubkey u (L.ownerPtr i) = progId
    · rw [(second.owned (first.capacity capacity) i key executable owner).2]
      exact ih1 capacity before owner
    · exact ih2 (first.capacity capacity) owner after

end TakeoverCalls

/-- Committing the unchanged entry serialization preserves the exact receipt ledger. -/
theorem takeover_entry_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix) (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) := by
  have frame : AgaveAuto.AccountFrame c
      (commitTx c metas signers (serializeTxWithCpi c metas signers ix progId hCpi)) (fun _ => False) :=
    AgaveAuto.accountFrame_of_avoid (pid := progId)
      (s := serializeTxWithCpi c metas signers ix progId hCpi)
      (t := serializeTxWithCpi c metas signers ix progId hCpi)
      bounds rfl (W := fun _ => False) (fun _ _ => rfl) (fun _ _ _ _ _ _ => id)
  apply takeover_ledger_of_account_fields
  · intro k a old _
    obtain ⟨b, post, bo, bd, _⟩ := frame.present k a (by simp) old
    exact ⟨b, post, TakeoverAccountEq.of_data bo bd⟩
  · intro k b post owner
    cases old : c.accts k with
    | none =>
      right
      rw [ByteArray.size_eq_zero_iff.mp (frame.absent k (by simp) old b post).2]
      rfl
    | some a =>
      obtain ⟨d, hd, ho, data, _⟩ := frame.present k a (by simp) old
      obtain rfl := Option.some.inj (post.symm.trans hd)
      exact Or.inl ⟨a, rfl, ho ▸ owner, TakeoverAccountEq.of_data ho data⟩
  · exact inv

/-- Accepted original-slot CPIs and the counter suffix preserve the exact committed share ledger. -/
theorem takeover_cpi_counter_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (counterSlot : OriginalSlotIndex (txAccSpecs c metas signers))
    (calls : TakeoverCalls (txSlotLayout c metas signers ix progId hCpi bounds) progId
      (serializeTxWithCpi c metas signers ix progId hCpi) u)
    (counter : MemStackOr u t
      (inSpan ((txSlotLayout c metas signers ix progId hCpi bounds).dataPtr counterSlot +
        PvOff.totalTakeoverFees) 16))
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have capU := calls.capacity cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey pre (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot pre key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) :=
    let keep := calls.owned cap i key exec owner
    (TakeoverAccountEq.of_data keep.1 keep.2).trans
      (takeover_counter_readback counterSlot i key exec capU counter)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey pre (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 :=
    let eq := takeover_counter_readback counterSlot i key exec capU counter
    eq.magic.trans (calls.assigned_zero cap i key exec before (eq.owner.symm.trans after))
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers pre)
  · exact commitTx_writable_owned_of_slot_rel bounds (fun _ => TakeoverAccountEq.of_data rfl rfl)
      ownedSlot
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨i, same, atS⟩ := commitTx_writable_slot_rel bounds writable post
      by_cases initial : readPubkey pre (L.ownerPtr i) = progId
      · exact Or.inl ⟨_, atS pre, initial, same ▸ ownedSlot i key (c.acctOrEmpty key).executable initial⟩
      · have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        exact Or.inr (same ▸ assignedSlot i key (c.acctOrEmpty key).executable initial final)
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers pre readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact takeover_entry_commit_preserves bounds inv

private theorem slot_accWindow {ι : Type} (L : OriginalSlotLayout ι) (i : ι) :
    AccWindow (L.slotPtr i) := by
  have := L.fits i
  exact ⟨L.above i, by omega⟩

private theorem stack_readU64_dataLen {s v : SvmState} {cur : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur) :
    v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
  have hw := window.2
  have h1 := window.1
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      omega)
  refine readU64_eq_of_memEqRange (by
    rw [addr]
    omega) (fun x hit => frame x ?_)
  unfold inSpan at hit
  rw [addr] at hit
  exact fun h => h.elim (fun lt => by omega) False.elim

theorem takeover_cursor_stack {s v : SvmState} {cur next : Ptr}
    (frame : MemStackOr s v (fun _ => False)) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v :=
  LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree
    (frame cur (fun h => h.elim (fun lt => Nat.not_lt_of_ge window.1 lt) False.elim))
    (fun _ => stack_readU64_dataLen frame window) cursor

/-- Successful readonly-trail marshaling certifies nonduplicate original slots for every iteration. -/
theorem takeover_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 16) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 184) (buf + 944)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false := by
  have headers : ∀ j, j < specs.length → 0 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s =
        .ok (accPtr ACC_MEM_LO specs (j + 1)) s := by
    intro j hj _
    have above : STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := by
      rw [valid.accPtr_toNat (Nat.le_of_lt hj)]
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega
    have hMem : s.mem (accPtr ACC_MEM_LO specs j) = pre.mem (accPtr ACC_MEM_LO specs j) :=
      prep _ (fun h => h.elim (fun lt => Nat.not_lt_of_ge above lt) False.elim)
    refine ⟨hMem, LeanSVM.Verify.LinkedCpiAuto.nextCursor_of_hdr_agree hMem
      (fun hMarker => stack_readU64_dataLen prep
        (slot_accWindow (originalSlotLayoutOfValid valid) ⟨⟨j, hj⟩, nonDup_of_marker_on_validInput valid hj hMarker⟩))
      (valid.nextCursor_at hj)⟩
  exact vault_trail_nondup (budget := 1928) (mOff := 184) (iOff := 944) (maxTrail := 16)
    (lowBound := 0) valid headers bg sc (by decide) (by decide) (by decide)
    start remaining (Nat.zero_le _) length bound fit run

private def takeoverBaseViews (s : SvmState) (accs : Ptr) : List AccountView :=
  [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s.readU64 (accs + k))

private def takeoverBaseEntries (s : SvmState) (accs : Ptr) : List MetaEntry :=
  [(s.readU64 (accs + 0), 1, 0), (s.readU64 (accs + 8), 1, 0),
    (s.readU64 (accs + 16), 1, 0), (s.readU64 (accs + 24), 1, 0),
    (s.readU64 (accs + 32), 0, 0), (s.readU64 (accs + 40), 1, 0),
    (s.readU64 (accs + 48), 0, 0), (s.readU64 (accs + 56), 1, 0),
    (s.readU64 (accs + 64), 0, 1)]

/-- The compiled liquidation helper checks every trailing marker before its actual syscall. -/
theorem takeover_liquidate_trail_checked
    {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (prep : MemStackOr pre s (fun _ => False))
    (start : Nat) (fit : start + count.toNat ≤ specs.length)
    (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs start)
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    count.toNat ≤ 16 ∧ ∀ j, ∀ (_ : start ≤ j) (_ : j < start + count.toNat),
      (specs[j]'(by omega)).isDup = false := by
  obtain ⟨buf, s22, bound, bg, sc22, _, _, _, _, run⟩ :=
    takeover_liquidate_prefix room hi windows run
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact takeover_trail_nondup valid prep bg sc22 start count.toNat (by simp) bound fit trailRun
  · have zero := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
    change count.toNat ≤ 0 at zero
    intro j low high
    omega

private theorem sysInvokeSignedC_linked {p infos n seeds ns rc : Ptr} {s t : SvmState}
    (run : sysInvokeSignedC p infos n seeds ns s = .ok rc t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysInvokeSignedC at run
  repeat'
    first
    | cases run
    | rfl
    | split at run
    | dsimp only at run

/-- Successful syscalls retain callback, linked-program configuration and the caller stack pointer. -/
theorem takeover_call_config {call : CpiCallArgs} {s t : SvmState}
    (run : CpiStep call 0 s t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.stackSp = s.stackSp :=
  let m := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t 0 run
  ⟨m.2.2.2.2.2.2.2.2, sysInvokeSignedC_linked run, m.1⟩

/-- Callback and linked-program configuration, independent of account-memory writes. -/
def TakeoverConfig {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs

private theorem TakeoverConfig.of_swapCpiFree {α : Type} {m : SolanaM α}
    (hm : LinkedCpiAuto.SwapCpiFree m) : TakeoverConfig m :=
  fun _ _ _ h => hm.preserves_cfg h

namespace TakeoverConfig

theorem pureM {α : Type} {m : SolanaM α} (pure : PureM m) : TakeoverConfig m := by
  intro s a t run
  rw [pure s a t run]
  exact ⟨rfl, rfl⟩

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (first : TakeoverConfig m) (second : ∀ a, TakeoverConfig (f a)) : TakeoverConfig (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have ab := first s a u head
  have bc := second a u b t tail
  exact ⟨bc.1.trans ab.1, bc.2.trans ab.2⟩

theorem ite {α : Type} (p : Prop) [Decidable p] {m n : SolanaM α}
    (left : p → TakeoverConfig m) (right : ¬ p → TakeoverConfig n) :
    TakeoverConfig (if p then m else n) := by
  split
  · exact left ‹p›
  · exact right ‹¬ p›

theorem store8 (p off : Ptr) (value : UInt8) : TakeoverConfig (storeU8 p off value) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.storeU8 p off value)

theorem store64 (p off value : Ptr) : TakeoverConfig (storeU64 p off value) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.storeU64 p off value)

theorem alloc (size : Ptr) : TakeoverConfig (stackAlloc size) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.stackAlloc size)

local macro "takeover_cfg_cases" : tactic =>
  `(tactic| (intro _ _ _ r
             cases r
             exact ⟨rfl, rfl⟩))

theorem write_meta (p a : Ptr) (w sg : UInt8) : TakeoverConfig (writeMeta p a w sg) := by
  takeover_cfg_cases

theorem info (p a : Ptr) : TakeoverConfig (writeAccountInfo p a) := by
  takeover_cfg_cases

theorem instruction (p k m n d len : Ptr) : TakeoverConfig (writeInstruction p k m n d len) := by
  takeover_cfg_cases

theorem seeds (p k : Ptr) (bump : UInt8) : TakeoverConfig (writePvPdaSeeds p k bump) := by
  takeover_cfg_cases

theorem syscall (p infos n seeds ns : Ptr) : TakeoverConfig (sysInvokeSignedC p infos n seeds ns) :=
  fun s rc t run =>
    ⟨(sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ s t rc run).2.2.2.2.2.2.2.2,
      sysInvokeSignedC_linked run⟩

end TakeoverConfig

theorem TakeoverConfig.mulDiv (a b d : UInt64) : TakeoverConfig (Math.mulDiv64 a b d) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d)

theorem TakeoverConfig.mulDivCeil (a b d : UInt64) : TakeoverConfig (Math.mulDiv64Ceil a b d) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.mulDiv64Ceil a b d)

theorem TakeoverConfig.clock (p : Ptr) : TakeoverConfig (sysGetClock p) :=
  TakeoverConfig.of_swapCpiFree (LinkedCpiAuto.SwapCpiFree.sysGetClock p)

/-- The live-spot prefix consumes stack scratch and leaves all account memory unchanged. -/
theorem takeover_spot_config {ammData mData : Ptr} {feed : AccountView} {mid gap : UInt64}
    {s t : SvmState} (_room : 128 ≤ s.stackSp.toNat) (_hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvTakeoverSpotGap ammData mData feed mid s = .ok gap t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs :=
  takeover_spot_config_core _room _hi run

theorem takeover_handler_commit_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty vk count mid gap preFee preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t :=
  takeover_handler_commit_phases_core room hi run

private theorem cursor_step {s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (valid : ValidSerializedInput s ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    {cur next : AccountView} (hCur : cur = accPtr ACC_MEM_LO specs k)
    (hStep : AccountView.nextCursor cur s = .ok next s) :
    next = accPtr ACC_MEM_LO specs (k + 1) := by
  subst hCur
  rw [valid.nextCursor_at hk] at hStep
  exact (SvmStep.ok.inj hStep).1.symm

/-- Parsing and all twelve fixed cursors identify the thirteen nonduplicate entry slots. -/
theorem takeover_entry_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {vault pfl perc fee victim : AccountView}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi)
      vault pfl perc fee victim) :
    ∃ b : TxSlotBundle c metas signers ix progId 13,
      (∀ i, b.nonDup i = true) ∧
      [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map b.slotPtr ∧
      entry.count.toNat = metas.length := by
  have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans valid.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have e0 : vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 :=
    congrArg (fun p => p.2.1) fields
  have count : entry.count.toNat = metas.length := by
    dsimp only at countEq
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  have enough : 13 ≤ (txAccSpecs c metas signers).length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    rw [count, ← txAccSpecs_length] at le
    exact le
  have e1 := cursor_step valid (by omega) e0 entry.cursor0
  have e2 := cursor_step valid (by omega) e1 entry.cursor1
  have e3 := cursor_step valid (by omega) e2 entry.cursor2
  have e4 := cursor_step valid (by omega) e3 entry.cursor3
  have e5 := cursor_step valid (by omega) e4 entry.cursor4
  have e6 := cursor_step valid (by omega) e5 entry.cursor5
  have e7 := cursor_step valid (by omega) e6 entry.cursor6
  have e8 := cursor_step valid (by omega) e7 entry.cursor7
  have e9 := cursor_step valid (by omega) e8 entry.cursor8
  have e10 := cursor_step valid (by omega) e9 entry.cursor9
  have e11 := cursor_step valid (by omega) e10 entry.cursor10
  have e12 := cursor_step valid (by omega) e11 entry.cursor11
  have slotList : [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint,
      entry.dexVault, entry.token, pfl, entry.auth, perc, entry.feed] =
      (List.range 13).map (accPtr ACC_MEM_LO (txAccSpecs c metas signers)) := by
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
    rfl
  let b : TxSlotBundle c metas signers ix progId 13 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using enough
    hNonDup := fun i _ => nonDup_of_marker_on_validInput valid
      (Nat.lt_of_lt_of_le i.isLt enough)
      (entry.markers _ (slotList ▸ List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)) }
  exact ⟨b, fun _ => rfl, slotList, count⟩

/-- Stack intervals transport the canonical readonly cursor path unchanged. -/
theorem takeover_trail_path_stack {s t : SvmState} {cur : AccountView} {trail : List AccountView}
    (frame : MemStackOr s t (fun _ => False)) (path : TakeoverTrailPath s cur trail) :
    TakeoverTrailPath t cur trail := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | step window cursor tail ih => exact .step window (takeover_cursor_stack frame window cursor) ih

/-- Readonly trail marshaling retains callback and linked-program configuration. -/
theorem takeover_trail_config (cur : AccountView) (metas infos : Ptr) (i count : UInt64) :
    TakeoverConfig (appendTrailReadonlyLoop cur metas infos i count) := by
  induction cur, i using appendTrailReadonlyLoop.induct count with
  | case1 cur i small more ih =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_left more]
    exact TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) fun _ =>
      TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) fun _ =>
      TakeoverConfig.bind (TakeoverConfig.info _ _) fun _ =>
      TakeoverConfig.ite _ (fun _ => TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) ih)
        (fun _ => TakeoverConfig.pureM (PureM.pure ()))
  | case2 cur i small done =>
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())
  | case3 cur i done =>
    rw [appendTrailReadonlyLoop, dite_eq_right done]
    exact TakeoverConfig.pureM (PureM.pure ())

/-- The actual liquidation helper retains callback and linked-program configuration. -/
theorem takeover_liquidate_config (perc trail : AccountView) (accs qty vk count : Ptr) (bump : UInt8) :
    TakeoverConfig (cpiTakeoverLiquidateSigned perc accs qty vk bump trail count) := by
  unfold cpiTakeoverLiquidateSigned
  iterate 10
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 9
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

theorem takeover_append_trail_payload {s v z w : SvmState} {buf : Ptr} {trail : AccountView}
    {entries : List MetaEntry} {views : List AccountView} {n : Nat}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = n) (nv : views.length = n) (bound : n < 25) (window : AccWindow trail)
    (rM : writeMeta (buf + UInt64.ofNat (40 + 16 * n)) trail 0 0 v = .ok () z)
    (rI : writeAccountInfo (buf + UInt64.ofNat (440 + 56 * n)) trail z = .ok () w) :
    MetasReady w (buf + 40) (entries ++ [(trail, 0, 0)]) ∧
    InfosReady s w (buf + 440) (views ++ [trail]) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
  obtain ⟨m, i, sc', pay⟩ := vault_trail_append (budget := 1928) (infoBase := 440) (payOff := 1840)
    (maxTotal := 25) bg sc metas infos ne nv bound (by decide) (by decide) (by decide) window rM rI
  exact ⟨m, i, sc', pay (buf + 1840) (Nat.le_refl _)⟩

theorem takeover_liquidate_trail_loop_payload
    {s v w : SvmState} {buf cur : Ptr} {entries : List MetaEntry} {views trail : List AccountView}
    {i count : UInt64}
    (bg : CpiScratchBudget s 1928 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries) (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length = 9 + i.toNat) (nv : views.length = 9 + i.toNat)
    (countBound : count.toNat ≤ 16) (remaining : i.toNat + trail.length = count.toNat)
    (path : TakeoverTrailPath s cur trail)
    (run : appendTrailReadonlyLoop cur (buf + 184) (buf + 944) i count v = .ok () w) :
    MetasReady w (buf + 40) (entries ++ trail.map (fun a => (a, 0, 0))) ∧
    InfosReady s w (buf + 440) (views ++ trail) ∧ CpiScratchFrame buf s.stackSp s w ∧
      w.mem (buf + 1840) = v.mem (buf + 1840) := by
  obtain ⟨m, i', sc', pay⟩ := vault_trail_loop (budget := 1928) (infoBase := 440) (mOff := 184)
    (iOff := 944) (payOff := 1840) (nBase := 9) (maxTrail := 16)
    bg sc metas infos ne nv (by decide) countBound remaining rfl rfl (by decide) (by decide)
    (by decide) path run
  exact ⟨m, i', sc', pay (buf + 1840) (Nat.le_refl _)⟩

theorem takeover_liquidate_finish_payload
    {s v w u t : SvmState} {buf seed vk count : Ptr} {perc : AccountView} {bump : UInt8}
    {entries : List MetaEntry} {views : List AccountView}
    (bg : CpiScratchBudget s 1928 buf)
    (sc : CpiScratchFrame buf s.stackSp s v)
    (metas : MetasReady v (buf + 40) entries)
    (infos : InfosReady s v (buf + 440) views)
    (ne : entries.length ≤ 25) (nv : views.length ≤ 25)
    (ec : UInt64.ofNat entries.length = 9 + count)
    (vc : UInt64.ofNat views.length = 9 + count)
    (hdrRun : writeInstruction buf perc.keyPtr (buf + 40) (9 + count) (buf + 1840) 10 v = .ok () w)
    (seeds : writePvPdaSeeds (buf + 1856) vk bump w = .ok seed u)
    (payload : v.mem (buf + 1840) = IxOp.liquidate)
    (tail : (do
      let rc ← sysInvokeSignedC buf (buf + 440) (9 + count) seed 1
      SolanaM.require (rc == 0) rc) u = .ok () t) :
    CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
      entries views ∧
    SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate := by
  obtain ⟨wire, ok, scU, payU⟩ := vault_trail_finish (budget := 1928) (infoBase := 440)
    (payOff := 1840) (payLen := 10) (seedOff := 1856) (maxTotal := 25)
    bg sc metas infos ne nv (by decide) (by decide) (by decide) (by decide) ec vc hdrRun seeds tail
  exact ⟨wire, ok, scU, payU.trans payload⟩

theorem takeover_liquidate_payload_wire
    {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8} {s t : SvmState} {trails : List AccountView}
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ perc ⟨buf + 1840, 10⟩
        (takeoverBaseEntries s accs ++ trails.map (fun a => (a, 0, 0)))
        (takeoverBaseViews s accs ++ trails) ∧
      SignedCpiCallSpec ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1840) = IxOp.liquidate ∧ buf.toNat + 1928 = s.stackSp.toNat :=
  takeover_liquidate_payload_wire_core room hi windows trailing trailLength trailPath run

theorem takeover_deposit_tail_payload_wire
    {perc dex pfl auth fee mint dv tok : AccountView} {amount : UInt64} {vk : Ptr} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ a ∈ [dex, pfl, auth, fee, mint, dv, tok], AccWindow a)
    (run : Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        [(dex, 1, 0), (pfl, 1, 0), (auth, 0, 1), (fee, 1, 0),
          (mint, 0, 0), (dv, 1, 0), (tok, 0, 0)] [dex, pfl, auth, fee, mint, dv, tok] ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat :=
  takeover_deposit_tail_payload_wire_core room hi windows run

/-- The compiled fee-sweep helper has the same concrete seven-account wire. -/
theorem takeover_deposit_payload_wire {perc : AccountView} {accs vk : Ptr} {amount : UInt64} {bump : UInt8}
    {s t : SvmState}
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    ∃ buf u,
      CpiInvokeSpec s u ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ perc ⟨buf + 1120, 9⟩
        (Percolator.Verify.TypedVaultWithdrawCpi.vtEntries
          (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
          (s.readU64 (accs + 24)) (s.readU64 (accs + 32))
          (s.readU64 (accs + 40)) (s.readU64 (accs + 48)))
        ([0, 8, 16, 24, 32, 40, 48].map (fun k => s.readU64 (accs + k))) ∧
      SignedCpiCallSpec ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩ u t ∧
      CpiScratchFrame buf s.stackSp s u ∧ u.mem (buf + 1120) = IxOp.depositCollateral ∧
      buf.toNat + 1208 = s.stackSp.toNat := by
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at run
  refine takeover_deposit_tail_payload_wire room hi (fun a member => ?_) run
  have mapped : a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)) := member
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mapped
  exact windows k hk

private theorem accWindows_of_slots {ι : Type} {L : OriginalSlotLayout ι} {s : SvmState}
    {accs : Ptr} {ks : List UInt64}
    (slots : ∀ k ∈ ks, ∃ i, s.readU64 (accs + k) = L.slotPtr i) :
    ∀ k ∈ ks, AccWindow (s.readU64 (accs + k)) := by
  intro k member
  obtain ⟨i, eq⟩ := slots k member
  exact eq ▸ slot_accWindow L i

private theorem calls_of_wire {ι : Type} {L : OriginalSlotLayout ι} {progId : Pubkey}
    {s u t : SvmState} {buf : Ptr} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView} {budget : Nat}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (cfg : t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs)
    (wire : CpiInvokeSpec s u call program ix entries views)
    (ok : SignedCpiCallSpec call u t) (sc : CpiScratchFrame buf s.stackSp s u)
    (binding : ∀ a ∈ views, ∃ i, a = L.slotPtr i)
    (reject : defaultCpiHandler u.mem (call.inv u) = (1, u.mem))
    (bufEq : buf.toNat + budget = s.stackSp.toNat) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t budget ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have cfgCall := takeover_call_config ok.run
  have noLinked : u.linkedCalleeProgs = [] := cfgCall.2.1.symm.trans (cfg.2.trans unlinked)
  have direct : cpiModeOf u (call.inv u) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have step : OriginalSlotCall L call u t :=
    originalSlot_call_of_wire wire binding ok direct (sc.handler ▸ env.2)
  have scratch : MemStackOr s u (fun _ => False) := fun x outside =>
    sc.agreeAccMem hi x (Nat.le_of_not_gt fun lt => outside (Or.inl lt))
  have stack : MathSpecs.StackStep s t budget := by
    unfold MathSpecs.StackStep
    rw [cfgCall.2.2, sc.sp]
    exact ⟨by omega, by omega⟩
  exact ⟨.seq (.stack scratch) (.cpi (sc.handler ▸ env.1) step reject), stack, cfg⟩

/-- The compiled liquidation wire instantiates the accepted-call relation and its stack budget. -/
theorem takeover_liquidate_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s t : SvmState} {trails : List AccountView}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1929 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (marketLen : s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size)
    (dexNeMarket : accKey s (s.readU64 (accs + 0)) ≠ accKey s (s.readU64 (accs + 8)))
    (run : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1928 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ := takeover_liquidate_payload_wire room hi
    (accWindows_of_slots slots) trailing trailLength trailPath run
  have binding : ∀ a ∈ takeoverBaseViews s accs ++ trails, ∃ i, a = L.slotPtr i := by
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have infos : (CpiCallArgs.mk buf (buf + 440) (9 + count) (buf + 1856 + 56) 1 |>.inv u).infos =
      expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0)) ::
      expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8)) ::
      expectedCpiInfosList s (buf + 552)
        ([s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
          s.readU64 (accs + 40), s.readU64 (accs + 48), s.readU64 (accs + 56),
          s.readU64 (accs + 64)] ++ trails) := by
    rw [wire.infos]
    simp only [takeoverBaseViews, List.map_cons, List.map_nil, List.cons_append,
      expectedCpiInfosList, u64_add_assoc, UInt64.reduceAdd]
  have reject : defaultCpiHandler u.mem
      (CpiCallArgs.mk buf (buf + 440) (9 + count) (buf + 1856 + 56) 1 |>.inv u) = (1, u.mem) := by
    apply vault_takeover_cpi_default_rejects wire.dataLen (wire.dataPtr ▸ opcode)
    intro dex market rest' hRes
    have hA0 := accWindows_of_slots slots 0 (by simp)
    have hA8 := accWindows_of_slots slots 8 (by simp)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hKOff0 : (AccountView.keyPtr (s.readU64 (accs + 0))).toNat = (s.readU64 (accs + 0)).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hKOff8 : (AccountView.keyPtr (s.readU64 (accs + 8))).toNat = (s.readU64 (accs + 8)).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        omega), h8]
    have hK0 : readPubkey u (AccountView.keyPtr (s.readU64 (accs + 0))) = accKey s (s.readU64 (accs + 0)) :=
      readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (s.readU64 (accs + 0))) (by omega) fun x hx =>
        sc.agreeAccMem hi x (by
          unfold inSpan at hx
          omega)
    have hK8 : readPubkey u (AccountView.keyPtr (s.readU64 (accs + 8))) = accKey s (s.readU64 (accs + 8)) :=
      readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (s.readU64 (accs + 8))) (by omega) fun x hx =>
        sc.agreeAccMem hi x (by
          unfold inSpan at hx
          omega)
    have hNe : memEq32 u.mem (AccountView.keyPtr (s.readU64 (accs + 0)))
        (AccountView.keyPtr (s.readU64 (accs + 8))) = false := by
      rw [Bool.eq_false_iff]
      intro hEq
      exact dexNeMarket (hK0.symm.trans (((memEq32_iff_readPubkey u _ _).mp hEq).trans hK8))
    unfold resolveDefaultCpiInfos at hRes
    split at hRes
    · cases hRes
    · rw [wire.metas, infos] at hRes
      dsimp only [takeoverBaseEntries, List.cons_append] at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 0)) from rfl, memEq32_self] at hRes
      dsimp only at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 440) (s.readU64 (accs + 0))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 0)) from rfl, hNe] at hRes
      rw [List.find?_cons, show (expectedCpiInfo s (buf + 496) (s.readU64 (accs + 8))).keyPtr =
          AccountView.keyPtr (s.readU64 (accs + 8)) from rfl, memEq32_self] at hRes
      dsimp only at hRes
      generalize resolveCpiMetaInfos _ _ _ = resTl at hRes
      cases resTl with
      | none => cases hRes
      | some tl =>
        have hm := (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1
        intro eq82
        rw [← hm] at eq82
        change s.readU64 (s.readU64 (accs + 8) + ABI.accDataLenOffset) = 82 at eq82
        rw [marketLen] at eq82
        cases eq82
  exact calls_of_wire env unlinked hi (takeover_liquidate_config perc trail accs qty vk count bump s () t run)
    wire ok sc binding reject bufEq

/-- Fee checks preserve callback and linked-program configuration. -/
theorem takeover_fee_config (fee : AccountView) (victim mid gap preFee preRaw : Ptr) :
    TakeoverConfig (pvCheckTakeoverFee fee victim mid gap preFee preRaw) := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  unfold pvCheckTakeoverFee pvTakeoverFeeCovers
  repeat'
    first
    | exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
    | exact TakeoverConfig.mulDivCeil _ _ _
    | refine TakeoverConfig.bind ?_ (fun _ => ?_)
    | refine TakeoverConfig.ite _ (fun _ => ?_) (fun _ => ?_)

/-- Allocating the sweep pointer array preserves runtime configuration. -/
theorem takeover_sweep_config (dex pfl auth fee mint dv tok : AccountView) :
    TakeoverConfig (takeoverSweepAccounts dex pfl auth fee mint dv tok) := by
  unfold takeoverSweepAccounts
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The seven-account sweep tail preserves callback and linked-program configuration. -/
theorem takeover_deposit_tail_config (perc dex pfl auth fee mint dv tok : AccountView)
    (amount vk : Ptr) (bump : UInt8) :
    TakeoverConfig (Percolator.Verify.TypedVaultWithdrawCpi.vtTail
      perc dex pfl auth fee mint dv tok IxOp.depositCollateral amount vk bump) := by
  unfold Percolator.Verify.TypedVaultWithdrawCpi.vtTail
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
  exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- The optional compiled sweep instantiates the same original-slot accepted-call relation. -/
theorem takeover_deposit_calls {ι : Type} {L : OriginalSlotLayout ι}
    {progId : Pubkey} {perc : AccountView} {accs amount vk : Ptr} {bump : UInt8} {s t : SvmState}
    (env : CpiAgaveTxStrict progId L s.cpiHandler) (unlinked : s.linkedCalleeProgs = [])
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    TakeoverCalls L progId s t ∧ MathSpecs.StackStep s t 1208 ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ :=
    takeover_deposit_payload_wire room hi (accWindows_of_slots slots) run
  have tail := run
  rw [Percolator.Verify.TypedVaultWithdrawCpi.body_shape] at tail
  have binding : ∀ a ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => s.readU64 (accs + k)), ∃ i, a = L.slotPtr i := by
    intro a member
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp member
    exact slots k hk
  have reject : defaultCpiHandler u.mem
      (CpiCallArgs.mk buf (buf + 280) 7 (buf + 1136 + 56) 1 |>.inv u) = (1, u.mem) := by
    apply vault_deposit_cpi_default_rejects wire.dataLen
    rw [wire.dataPtr]
    exact opcode
  exact calls_of_wire env unlinked hi (takeover_deposit_tail_config _ _ _ _ _ _ _ _ _ _ _ s () t tail)
    wire ok sc binding reject bufEq

private theorem mem_slots_of_eqs {ι : Type} {L : OriginalSlotLayout ι} {s : SvmState}
    {accs : Ptr} {ks : List UInt64} {vs : List AccountView}
    (hMap : ks.map (fun k => s.readU64 (accs + k)) = vs)
    (hSlots : ∀ v ∈ vs, ∃ i, v = L.slotPtr i) :
    ∀ k ∈ ks, ∃ i, s.readU64 (accs + k) = L.slotPtr i :=
  fun k hk => hSlots _ (hMap ▸ List.mem_map.mpr ⟨k, hk, rfl⟩)

/-- The successful compiled handler refines to original-slot calls followed by its counter-only suffix. -/
theorem takeover_handler_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let pre := serializeTxWithCpi c metas signers ix progId hCpi
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have initSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
    bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
    handler0, linked0, marketSize, liquidate, feeRun, sweep, finish⟩ :=
    takeover_handler_commit_phases (by
      change 256 ≤ pre.stackSp.toNat
      rw [initSp]
      decide) (Nat.le_of_eq initSp) run
  obtain ⟨b, nd, fixed, countLength⟩ := takeover_entry_bundle bounds entry
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have inFixed : ∀ x ∈ [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint,
      entry.dexVault, entry.token, pfl, entry.auth, perc, entry.feed], ∃ i, x = L.slotPtr i := by
    intro x hx
    rw [fixed] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨idx ⟨j, List.mem_range.mp hj⟩, rfl⟩
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10, b.slotPtr 11, b.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, _, dexEq, marketEq, _, _, _, _, _, _, _, _, feedEq⟩ := fixed
  have slot (j : Fin 13) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have cap : L.Capacity pre := txSlotLayout_capacity c metas signers ix progId hCpi bounds
  have low0 := prefixStack.1
  have high0 := prefixStack.2
  change pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat at low0
  change s0.stackSp.toNat ≤ pre.stackSp.toNat at high0
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i :=
    mem_slots_of_eqs pointers fun x hx => inFixed x (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp)
  have countNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have countFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [countNat, txAccSpecs_length]
    have := b.hLen
    omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have current := takeover_cursor_stack prep (slot_accWindow L (idx 12))
        (b.nextCursor_at_cpi hCpi (i := 12) (by
          have := b.hLen
          omega))
      change AccountView.nextCursor (b.slotPtr 12) s0 = .ok (b.slotPtr 13) s0 at current
      rw [feedEq, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds)
    prep 13 countFit trailEq room0 hi0 (accWindows_of_slots slots) liquidate
  let full := mkCanonBundle (progId := progId) bounds (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (low : 13 ≤ j.val) (high : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact checked.2 j.val low high
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have trailLength : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
  have trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat (by simpa only [txAccSpecs_length] using countFit) trailNd
  have path : TakeoverTrailPath s0 trail trails := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep
        (takeover_bundle_trail_path full hCpi 13 count.toNat
          (by simpa only [txAccSpecs_length] using countFit) trailNd)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  have lengthEq := congrArg ByteArray.size (takeover_stack_readback (idx 3) Pubkey.zero false cap prep).2
  simp only [readChainAcctFromSlot_size] at lengthEq
  have lengthWord := UInt64.toNat_inj.mp lengthEq
  change s0.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) =
    pre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) at lengthWord
  have marketLen : s0.readU64 (s0.readU64 (accs + 8) + ABI.accDataLenOffset) = MktOff.size := by
    rw [fields.2.1, marketEq, lengthWord]
    simpa only [marketEq] using marketSize
  have hKeySlot (j : Fin 13) : accKey s0 (b.slotPtr j.val) = b.key j := by
    have fit := L.fits (idx j)
    have abv := L.above (idx j)
    have h8 : ABI.accKeyOffset.toNat = 8 := rfl
    have kOff : (AccountView.keyPtr (b.slotPtr j.val)).toNat = (b.slotPtr j.val).toNat + 8 := by
      rw [slot, AccountView.keyPtr, u64_add_toNat_noWrap (by
        rw [h8]
        change (L.slotPtr (idx j)).toNat + 8 < 2 ^ 64
        omega), h8]
    have rd := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr j.val))
      (s1 := s0) (s2 := pre) (by
        rw [kOff, slot]
        omega) fun x hx =>
      prep x (by
        unfold inSpan at hx
        simp only [stackOrRegion, or_false]
        change x.toNat < STACK_MEM_HI.toNat → False
        rw [kOff, slot] at hx
        omega)
    exact rd.trans ((b.sPreCpi_readPubkey hCpi _).trans (b.slot_info (nd j)).2.2.2.1)
  have dexNeMarket : accKey s0 (s0.readU64 (accs + 0)) ≠ accKey s0 (s0.readU64 (accs + 8)) := by
    rw [fields.1, fields.2.1, dexEq, marketEq]
    change accKey s0 (b.slotPtr (2 : Fin 13).val) ≠ accKey s0 (b.slotPtr (3 : Fin 13).val)
    rw [hKeySlot 2, hKeySlot 3]
    exact b.key_ne (by decide : (2 : Fin 13) ≠ 3) (nd 2) (nd 3)
  have env0 : CpiAgaveTxStrict progId L s0.cpiHandler := handler0 ▸ env
  have unlinked0 : s0.linkedCalleeProgs = [] := linked0.trans rfl
  obtain ⟨calls1, stack1, handler1, linked1⟩ := takeover_liquidate_calls env0 unlinked0 room0 hi0
    slots checked.1 trailLength path trailSlots marketLen dexNeMarket liquidate
  have low1 := stack1.1
  have high1 := stack1.2
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeRun
  have low2 := feeStack.1
  have high2 := feeStack.2
  have vaultSpan : SpanValid v.dataPtr PvOff.size := by
    rw [vEq]
    apply b.slot_dataSpanValid_of_eq (nd 0)
    have len : (b.sPreCpi hCpi).readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = PvOff.size := by
      simpa only [TxSlotBundle.sPreCpi, vEq] using entry.size
    simpa using (b.sPreCpi_readU64 hCpi (b.slotPtr 0 + ABI.accDataLenOffset)).symm.trans len
  have vaultData : v.dataPtr = L.dataPtr (idx 0) := by
    rw [vEq]
    simpa only [OriginalSlotLayout.dataPtr, Fin.val_zero] using congrArg AccountView.dataPtr (slot 0)
  have finish_of (calls : TakeoverCalls L progId pre s3) (hi3 : s3.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
      VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) :=
    takeover_cpi_counter_commit_preserves bounds (idx 0) calls
      (by simpa only [vaultData] using takeover_finish_frame vaultSpan hi3 finish) inv
  rcases sweep with ⟨gained, accs7, u, sweepPrep, deposit⟩ | ⟨_, same⟩
  · obtain ⟨sweepFrame, sweepStack, sweepPointers⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config entry.dex pfl entry.auth fee entry.mint entry.dexVault
      entry.token s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have envU : CpiAgaveTxStrict progId L u.cpiHandler := by
      rw [sweepCfg.1, feeCfg.1, handler1]
      exact env0
    have unlinkedU : u.linkedCalleeProgs = [] := by
      rw [sweepCfg.2, feeCfg.2, linked1]
      exact unlinked0
    have sweepSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
        ∃ i, u.readU64 (accs7 + k) = L.slotPtr i :=
      mem_slots_of_eqs sweepPointers fun x hx => inFixed x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp)
    obtain ⟨calls2, stack2, _, _⟩ := takeover_deposit_calls envU unlinkedU (by omega) (by omega)
      sweepSlots deposit
    have high3 := stack2.2
    exact finish_of
      (.seq (.stack prep) (.seq calls1 (.seq (.stack feeFrame) (.seq (.stack sweepFrame) calls2))))
      (by omega)
  · subst s3
    exact finish_of (.seq (.stack prep) (.seq calls1 (.stack feeFrame))) (by omega)

/-- Opcode four preserves the exact receipt enumeration and dead shares, including CPI rollback. -/
theorem vault_compiled_takeover_liq_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 4)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  have parsed :=
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi bounds).parseIxOnly_valid
  have read := ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 0 nonempty
  simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at read
  unfold executeChainTxnWithCpi
  dsimp only
  cases run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) with
  | err error post => exact inv
  | ok result t =>
    cases result
    exact takeover_handler_commit_preserves bounds env (vault_dispatch_takeover_run parsed read run) inv

/-- Every vault opcode other than deposit, withdrawal and the Op 9 permissionless settle (a withdrawal,
    Issue #194) preserves the exact committed share ledger. -/
theorem vault_compiled_nonliquidity_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (opcode : byteArrayRead ix 0 ≠ 2 ∧ byteArrayRead ix 0 ≠ 3 ∧ byteArrayRead ix 0 ≠ 9)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    VaultShareLedgerInv progId vault keys dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) :=
  vault_compiled_nonliquidity_preserves_of_takeover bounds env.1
    (fun _ run => takeover_handler_commit_preserves bounds env run inv) opcode inv

/-- Two per-call growth allowances can exceed the portfolio's original slot capacity. -/
theorem takeover_portfolio_repeated_growth_exceeds_original_capacity :
    cpiWritebackDataLen PflOff.size (PflOff.size + MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + MAX_PERMITTED_DATA_INCREASE ∧
    cpiWritebackDataLen (PflOff.size + MAX_PERMITTED_DATA_INCREASE)
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE) =
      PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE ∧
    PflOff.size.toNat + ABI.maxPermittedDataIncrease.toNat <
      (PflOff.size + 2 * MAX_PERMITTED_DATA_INCREASE).toNat := by
  decide

end Percolator.Verify.TypedShareLedgerVaultTakeoverCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTakeoverCommit."
