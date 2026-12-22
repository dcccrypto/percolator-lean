import Percolator.Matchers.Impl.Common
import LeanSVM.Verify.TxCommitFrame
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.UInt64ArithAuto
import LeanSVM.Verify.WitnessAuto

/-!
# Percolator.Matchers.Proofs.Common

Shared `AgaveTxBounds` -> `serializeTx` -> `commitTx` bridge lemmas for all three companion
matcher programs (`Matcher`, `LimitMatcher`, `OracleAmmMatcher`).

Because every companion matcher is zero-CPI and only mutates slot 0 (`ctx`) data bytes,
one shared `slot0_commit_readback` lemma handles post-state byte/word/pubkey readback AND
full chain non-interference (`∀ k ≠ ctx.key, accts' k = c.accts k`) across all 13 opcodes.
-/
namespace Percolator.Matchers.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SymExec
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.TxBuilderAuto
open Percolator Percolator.Matchers.Impl

/-! ### 1. Basic `UInt64` / `ByteArray` Helpers -/

theorem u64_ofNat_small_toNat {n : Nat} (hn : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem ixLen_toNat_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) :
    (UInt64.ofNat ix.size).toNat = ix.size :=
  u64_ofNat_small_toNat (by
    have := hB.2.2
    omega)

theorem msLen_toNat_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) :
    (UInt64.ofNat ms.length).toNat = ms.length :=
  u64_ofNat_small_toNat (by
    have := hB.1
    omega)

theorem exec_ok_iff_dispatch {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {prog : Ptr → SolanaM Unit} :
    Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = true ↔
      ∃ post, prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post := by
  unfold Contract.succeeded
  cases prog ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ post => simp
  | err _ _ => simp

theorem exec_err_result {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {prog : Ptr → SolanaM Unit}
    {e : UInt64} {t : SvmState}
    (hErr : prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .err e t) :
    Contract.succeeded (prog ACC_MEM_LO (serializeTx c ms sg ix pid)) = false ∧
      (executeChainTxn c pid prog ms sg ix).accts = c.accts := by
  simp [Contract.succeeded, executeChainTxn, hErr]

theorem exec_ok_chain {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {prog : Ptr → SolanaM Unit} {post : SvmState}
    (hOk : prog ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post) :
    executeChainTxn c pid prog ms sg ix = commitTx c ms sg post := by
  simp [executeChainTxn, hOk]

theorem some_of_data_size_pos {c : Chain} {k : Pubkey} {n : Nat}
    (hPos : 0 < n) (hSz : (c.acctOrEmpty k).data.size = n) :
    ∃ a, c.accts k = some a := by
  cases h : c.accts k with
  | none =>
    simp [Chain.acctOrEmpty, h] at hSz
    omega
  | some a => exact ⟨a, rfl⟩

/-! ### 2. `parseIxOnly` / `parseStrict{2,3,4}` Extraction under `AgaveTxBounds` -/

theorem parseIxOnly_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) :
    let specs := txAccSpecs c ms sg
    let ixPtr := afterAccsPtr ACC_MEM_LO specs + 8
    let progPtr := afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size
    Input.parseIxOnly ACC_MEM_LO (serializeTx c ms sg ix pid) =
      .ok (UInt64.ofNat ms.length, accPtr ACC_MEM_LO specs 0, ⟨ixPtr, UInt64.ofNat ix.size⟩, progPtr)
        (serializeTx c ms sg ix pid) := by
  have hv := hB.valid_input pid
  simpa [txAccSpecs_length] using hv.parseIxOnly_valid

theorem ixPtr_span_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) :
    let ixPtr := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8
    ACC_MEM_LO.toNat ≤ ixPtr.toNat ∧ ixPtr.toNat + ix.size < 2 ^ 64 := by
  have hTot := hB.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 :=
    u64_add_toNat_noWrap (by
      rw [h8]
      omega)
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c ms sg))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [hLo8]
      omega), hLo8]
  have hIx : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    rw [u64_add_toNat_noWrap (by
      rw [hAfter, h8]
      omega), hAfter, h8]
  dsimp only
  rw [hIx]
  omega

theorem ixByte_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hOff : off < ix.size) :
    (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayRead ix off :=
  serializeTx_ix_byte c ms sg ix pid hB.2.2 hOff

theorem ptr_add_ofNat_add {p : Ptr} {a b : Nat} (h : p.toNat + a + b < 2 ^ 64) :
    p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega),
      u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]
  omega

theorem ixU16_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hOff : off + 2 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU16
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU16 ix off := by
  have hIxEnd := (ixPtr_span_of_bounds hB).2
  have hAdd1 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 1 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add (b := 1) (by omega)
  have hb0 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) = byteArrayRead ix off :=
    ixByte_of_bounds hB (by omega)
  have hb1 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1)) = byteArrayRead ix (off + 1) :=
    ixByte_of_bounds hB (by omega)
  unfold SvmState.readU16 byteArrayReadU16
  dsimp only
  rw [hAdd1, hb0, hb1]

theorem ixU32_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hOff : off + 4 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU32
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU32 ix off := by
  have hIxEnd := (ixPtr_span_of_bounds hB).2
  have h1 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 1 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add (b := 1) (by omega)
  have h2 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 2 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 2) :=
    ptr_add_ofNat_add (b := 2) (by omega)
  have h3 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 3 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 3) :=
    ptr_add_ofNat_add (b := 3) (by omega)
  have hb0 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) = byteArrayRead ix off :=
    ixByte_of_bounds hB (by omega)
  have hb1 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 1)) = byteArrayRead ix (off + 1) :=
    ixByte_of_bounds hB (by omega)
  have hb2 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 2)) = byteArrayRead ix (off + 2) :=
    ixByte_of_bounds hB (by omega)
  have hb3 : (serializeTx c ms sg ix pid).mem
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 3)) = byteArrayRead ix (off + 3) :=
    ixByte_of_bounds hB (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  dsimp only
  rw [h1, h2, h3, hb0, hb1, hb2, hb3]

theorem ixU64_of_bounds {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : Nat} (hOff : off + 8 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hIxEnd := (ixPtr_span_of_bounds hB).2
  have h4 : afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off + 4 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat (off + 4) :=
    ptr_add_ofNat_add (b := 4) (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  dsimp only
  rw [h4, ixU32_of_bounds hB (by omega), ixU32_of_bounds hB (by omega)]

/-! ### 3. Slot-0 Data Readback & Full Account Frame Theorem -/

theorem commitTx_eq_of_slot0_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid n) (hn : 0 < n)
    (hLive : Live c ms)
    (hNd0 : b.nonDup ⟨0, hn⟩ = true)
    (hFrame : MemStackOr b.sPre sPost (inSpanNat (b.dataPtr 0) (b.acct ⟨0, hn⟩).data.size))
    {key : Pubkey} (hNe : key ≠ b.key ⟨0, hn⟩) :
    (commitTx c ms sg sPost).accts key = c.accts key := by
  have hDirty : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0]) :=
    hFrame.weaken (fun x hx => ⟨⟨0, hn⟩, List.mem_cons_self .., hNd0, by
      change inSpanNat (b.dataPtr 0) ((b.acct ⟨0, hn⟩).data.size + ABI.maxPermittedDataIncrease.toNat) x
      unfold inSpanNat at hx ⊢
      exact ⟨hx.1, by omega⟩⟩)
  cases hC : c.accts key with
  | some a =>
    refine (b.commitTx_untouched_of_memStackOr rfl
      (hDirty.weaken (fun _ => b.inDirtyDataSlots_sub_inDirtySlots))
      (fun i _ hKey => ?_) (fun h => nomatch hC.symm.trans h) (hLive key)).trans hC
    simp only [List.mem_singleton]
    intro h0
    have hEq : i = ⟨0, hn⟩ := Fin.ext h0
    exact hNe (hKey.symm.trans (congrArg b.key hEq))
  | none =>
    cases hw : metaIsWritable ms key with
    | false =>
      rw [commitTx_readOnly_eq c ms sg sPost hw, hC]
    | true =>
      have hEx : ∃ m ∈ ms, m.key = key := by
        rcases List.any_eq_true.mp hw with ⟨m, hm, hc⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨m, hm, hc.1⟩
      obtain ⟨j, hj, hkj, hnd⟩ := txAccSpecs_exists_nonDup_of_mem c ms sg hEx
      refine commitTx_slot_reaped_of_mem_agree c ms sg ix pid sPost b.hB hC hw hj hkj hnd ?_
      intro x hxLo hxHi
      have hInfoJ := serializeTx_slot_info c ms sg ix pid b.hB hj hnd
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      apply hFrame x
      rintro (hLt | hInData)
      · omega
      · have h0Lt : 0 < ms.length := Nat.lt_of_lt_of_le hn b.hLen
        have hSp0 : ((txAccSpecs c ms sg)[0]'(by
            rw [txAccSpecs_length]
            exact h0Lt)).isDup = false := b.hNonDup ⟨0, hn⟩ hNd0
        have hInfo0 := serializeTx_slot_info c ms sg ix pid b.hB h0Lt hSp0
        have hPtr0 : b.slotPtr 0 = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := rfl
        have hData0 : b.dataPtr 0 = b.slotPtr 0 + 88 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hP88 : (b.slotPtr 0 + 88).toNat = (b.slotPtr 0).toNat + 88 := by
          rw [UInt64.toNat_add, h88, Nat.mod_eq_of_lt (by
            have := hInfo0.2.1
            rw [hPtr0]
            change _ < 2 ^ 64
            omega)]
        by_cases h0J : 0 = j
        · subst h0J
          exact False.elim (hNe hkj.symm)
        · have hDisj := inSlotFull_disjoint_of_ne c ms sg ix pid b.hB h0Lt hj h0J hSp0 hnd (x := x)
          have hIn0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
              (c.acctOrEmpty (ms[0]'h0Lt).key).data.size x := by
            have hEqSz : (b.acct ⟨0, hn⟩).data.size = (c.acctOrEmpty (ms[0]'h0Lt).key).data.size := rfl
            unfold inSpanNat at hInData
            unfold inSlotFull inSpanNat
            rw [hData0, hP88, hPtr0, hEqSz] at hInData
            exact ⟨by omega, by omega⟩
          have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
              (c.acctOrEmpty (ms[j]'hj).key).data.size x := by
            unfold inSlotFull inSpanNat
            exact ⟨by omega, by omega⟩
          exact hDisj hInJ hIn0

theorem slot0_readback_of_frame {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    (b : TxSlotBundle c ms sg ix pid n) (hn : 0 < n)
    (hLive : Live c ms)
    (hNd0 : b.nonDup ⟨0, hn⟩ = true)
    (hWr0 : metaIsWritable ms (b.key ⟨0, hn⟩) = true)
    (hSzPos : 0 < (b.acct ⟨0, hn⟩).data.size)
    (hFrame : MemStackOr b.sPre sPost (inSpanNat (b.dataPtr 0) (b.acct ⟨0, hn⟩).data.size)) :
    SlotReadback b sPost ⟨0, hn⟩ := by
  have hEx : ∃ a, c.accts (b.key ⟨0, hn⟩) = some a :=
    some_of_data_size_pos hSzPos rfl
  obtain ⟨a, ha⟩ := hEx
  have hLam : (b.acct ⟨0, hn⟩).lamports ≠ 0 := by
    have hOld : b.acct ⟨0, hn⟩ = a := by
      unfold TxSlotBundle.acct Chain.acctOrEmpty
      rw [ha]
    rw [hOld]
    exact hLive (b.key ⟨0, hn⟩) hWr0 a ha
  have hInfo0 := b.slot_info hNd0
  dsimp only at hInfo0
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHeader : AccMemUnchanged b.sPre sPost (b.slotPtr 0) 88 := by
    intro x hx
    unfold inSpan at hx
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hD88 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := by
      change (b.slotPtr 0 + 88).toNat = _
      exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hEq := hFrame x (by
      rintro (hLt | hIn)
      · omega
      · unfold inSpanNat at hIn
        rw [hD88] at hIn
        omega)
    exact hEq.symm
  exact (readback_of_header (b := b) (i := ⟨0, hn⟩) ⟨hNd0, hWr0⟩ hLam hHeader).1

/-! ### 4. Byte / Word / Pubkey Readback Lemmas from `SlotReadback` -/

theorem slotReadback_readU8 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : Nat} (hOff : off < (b.acct i).data.size) :
    byteArrayRead ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU8 (b.dataPtr i.val + UInt64.ofNat off) := by
  rw [rb.data_eq, byteArrayRead_readByteArray _ _ _ _ hOff]
  rfl

theorem slotReadback_readU16 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : Nat} (hOff : off + 2 ≤ (b.acct i).data.size) :
    byteArrayReadU16 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU16 (b.dataPtr i.val + UInt64.ofNat off) := by
  have hEnd := rb.span_valid.2
  have h1 : b.dataPtr i.val + UInt64.ofNat off + 1 = b.dataPtr i.val + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add (b := 1) (by omega)
  unfold byteArrayReadU16 SvmState.readU16
  dsimp only
  rw [h1, slotReadback_readU8 rb (by omega), slotReadback_readU8 rb (by omega)]
  rfl

theorem slotReadback_readU32 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : Nat} (hOff : off + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU32 (b.dataPtr i.val + UInt64.ofNat off) := by
  have hEnd := rb.span_valid.2
  have h1 : b.dataPtr i.val + UInt64.ofNat off + 1 = b.dataPtr i.val + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add (b := 1) (by omega)
  have h2 : b.dataPtr i.val + UInt64.ofNat off + 2 = b.dataPtr i.val + UInt64.ofNat (off + 2) :=
    ptr_add_ofNat_add (b := 2) (by omega)
  have h3 : b.dataPtr i.val + UInt64.ofNat off + 3 = b.dataPtr i.val + UInt64.ofNat (off + 3) :=
    ptr_add_ofNat_add (b := 3) (by omega)
  unfold byteArrayReadU32 SvmState.readU32
  dsimp only
  rw [h1, h2, h3, slotReadback_readU8 rb (by omega), slotReadback_readU8 rb (by omega),
      slotReadback_readU8 rb (by omega), slotReadback_readU8 rb (by omega)]
  rfl

theorem slotReadback_readU64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : Nat} (hOff : off + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off =
      sPost.readU64 (b.dataPtr i.val + UInt64.ofNat off) := by
  have hEnd := rb.span_valid.2
  have h4 : b.dataPtr i.val + UInt64.ofNat off + 4 = b.dataPtr i.val + UInt64.ofNat (off + 4) :=
    ptr_add_ofNat_add (b := 4) (by omega)
  unfold byteArrayReadU64 SvmState.readU64
  dsimp only
  rw [h4, slotReadback_readU32 rb (by omega), slotReadback_readU32 rb (by omega)]

theorem slotReadback_readPubkey {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : Nat} (hOff : off + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off =
      readPubkey sPost (b.dataPtr i.val + UInt64.ofNat off) := by
  have hEnd := rb.span_valid.2
  have h8 : b.dataPtr i.val + UInt64.ofNat off + 8 = b.dataPtr i.val + UInt64.ofNat (off + 8) :=
    ptr_add_ofNat_add (b := 8) (by omega)
  have h16 : b.dataPtr i.val + UInt64.ofNat off + 16 = b.dataPtr i.val + UInt64.ofNat (off + 16) :=
    ptr_add_ofNat_add (b := 16) (by omega)
  have h24 : b.dataPtr i.val + UInt64.ofNat off + 24 = b.dataPtr i.val + UInt64.ofNat (off + 24) :=
    ptr_add_ofNat_add (b := 24) (by omega)
  unfold byteArrayReadPubkey readPubkey
  rw [h8, h16, h24, slotReadback_readU64 rb (by omega), slotReadback_readU64 rb (by omega),
      slotReadback_readU64 rb (by omega), slotReadback_readU64 rb (by omega)]

/-! ### 5. Pre-State Slot Readback Helpers -/

theorem sPre_readU8_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : Nat} (hOff : off < (b.acct i).data.size) :
    b.sPre.readU8 (b.dataPtr i.val + UInt64.ofNat off) =
      byteArrayRead (b.acct i).data off :=
  (b.slot_info hnd).2.2.2.2.2.2.2.2.2 off hOff

theorem sPre_readU32_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : Nat} (hOff : off + 4 ≤ (b.acct i).data.size) :
    b.sPre.readU32 (b.dataPtr i.val + UInt64.ofNat off) =
      byteArrayReadU32 (b.acct i).data off := by
  have hInfo := b.slot_info hnd
  have hD88 : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    change (b.slotPtr i.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h1 : b.dataPtr i.val + UInt64.ofNat off + 1 = b.dataPtr i.val + UInt64.ofNat (off + 1) :=
    ptr_add_ofNat_add (b := 1) (by omega)
  have h2 : b.dataPtr i.val + UInt64.ofNat off + 2 = b.dataPtr i.val + UInt64.ofNat (off + 2) :=
    ptr_add_ofNat_add (b := 2) (by omega)
  have h3 : b.dataPtr i.val + UInt64.ofNat off + 3 = b.dataPtr i.val + UInt64.ofNat (off + 3) :=
    ptr_add_ofNat_add (b := 3) (by omega)
  have hb0 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) = byteArrayRead (b.acct i).data off :=
    sPre_readU8_data b hnd (by omega)
  have hb1 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (off + 1)) = byteArrayRead (b.acct i).data (off + 1) :=
    sPre_readU8_data b hnd (by omega)
  have hb2 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (off + 2)) = byteArrayRead (b.acct i).data (off + 2) :=
    sPre_readU8_data b hnd (by omega)
  have hb3 : b.sPre.mem (b.dataPtr i.val + UInt64.ofNat (off + 3)) = byteArrayRead (b.acct i).data (off + 3) :=
    sPre_readU8_data b hnd (by omega)
  unfold SvmState.readU32 byteArrayReadU32
  dsimp only
  rw [h1, h2, h3, hb0, hb1, hb2, hb3]

theorem sPre_readU64_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : Nat} (hOff : off + 8 ≤ (b.acct i).data.size) :
    b.sPre.readU64 (b.dataPtr i.val + UInt64.ofNat off) =
      byteArrayReadU64 (b.acct i).data off := by
  have hInfo := b.slot_info hnd
  have hD88 : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    change (b.slotPtr i.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h4 : b.dataPtr i.val + UInt64.ofNat off + 4 = b.dataPtr i.val + UInt64.ofNat (off + 4) :=
    ptr_add_ofNat_add (b := 4) (by omega)
  unfold SvmState.readU64 byteArrayReadU64
  dsimp only
  rw [h4, sPre_readU32_data b hnd (by omega), sPre_readU32_data b hnd (by omega)]

theorem sPre_readPubkey_data {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : Nat} (hOff : off + 32 ≤ (b.acct i).data.size) :
    readPubkey b.sPre (b.dataPtr i.val + UInt64.ofNat off) =
      byteArrayReadPubkey (b.acct i).data off := by
  have hInfo := b.slot_info hnd
  have hD88 : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    change (b.slotPtr i.val + 88).toNat = _
    exact u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h8 : b.dataPtr i.val + UInt64.ofNat off + 8 = b.dataPtr i.val + UInt64.ofNat (off + 8) :=
    ptr_add_ofNat_add (b := 8) (by omega)
  have h16 : b.dataPtr i.val + UInt64.ofNat off + 16 = b.dataPtr i.val + UInt64.ofNat (off + 16) :=
    ptr_add_ofNat_add (b := 16) (by omega)
  have h24 : b.dataPtr i.val + UInt64.ofNat off + 24 = b.dataPtr i.val + UInt64.ofNat (off + 24) :=
    ptr_add_ofNat_add (b := 24) (by omega)
  unfold readPubkey byteArrayReadPubkey
  rw [h8, h16, h24, sPre_readU64_data b hnd (by omega), sPre_readU64_data b hnd (by omega),
      sPre_readU64_data b hnd (by omega), sPre_readU64_data b hnd (by omega)]

/-! ### 6. Witness Helper (`AgaveTxBounds` & `Live` for Concrete `mkChain` Fixtures) -/

theorem live_of_lamports_pos {accts : List ChainAcct} {slot : UInt64}
    {ms : List TxAccMeta}
    (hPos : ∀ a ∈ accts, a.lamports ≠ 0) :
    Live (WitnessAuto.mkChain slot accts) ms := by
  intro k _ a ha
  exact hPos a (List.mem_of_find?_eq_some ha)

def mkBundle1 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 1 ≤ ms.length)
    (h0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false) :
    TxSlotBundle c ms sg ix pid 1 :=
  { hB := hB
    hLen := hLen
    nonDup := fun _ => true
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => h0 }

def mkBundle2 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 2 ≤ ms.length)
    (h0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h1 : ((txAccSpecs c ms sg)[1]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false) :
    TxSlotBundle c ms sg ix pid 2 :=
  { hB := hB
    hLen := hLen
    nonDup := fun _ => true
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1 }

def mkBundle3 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 3 ≤ ms.length)
    (h0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h1 : ((txAccSpecs c ms sg)[1]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h2 : ((txAccSpecs c ms sg)[2]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false) :
    TxSlotBundle c ms sg ix pid 3 :=
  { hB := hB
    hLen := hLen
    nonDup := fun _ => true
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2 }

def mkBundle4 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) (hLen : 4 ≤ ms.length)
    (h0 : ((txAccSpecs c ms sg)[0]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h1 : ((txAccSpecs c ms sg)[1]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h2 : ((txAccSpecs c ms sg)[2]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false)
    (h3 : ((txAccSpecs c ms sg)[3]'(by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le (by decide) hLen)).isDup = false) :
    TxSlotBundle c ms sg ix pid 4 :=
  { hB := hB
    hLen := hLen
    nonDup := fun _ => true
    hNonDup := fun i _ => match i with
      | ⟨0, _⟩ => h0
      | ⟨1, _⟩ => h1
      | ⟨2, _⟩ => h2
      | ⟨3, _⟩ => h3 }

theorem slot0_end_le_ixPtr {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) (hn : 0 < n) (hNd0 : b.nonDup ⟨0, hn⟩ = true) :
    (b.dataPtr 0).toNat + (b.acct ⟨0, hn⟩).data.size ≤
      (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat := by
  have hInfo0 := b.slot_info hNd0
  dsimp only at hInfo0
  have h0Lt : 0 < ms.length := Nat.lt_of_lt_of_le hn b.hLen
  have hSp0 := b.hNonDup ⟨0, hn⟩ hNd0
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 :=
    u64_add_toNat_noWrap (by
      rw [h8]
      have := b.hB.2.2
      omega)
  have hOff0 : accOffsetNat b.specs 0 = 0 := by
    cases b.specs with
    | nil => rfl
    | cons _ _ => rfl
  have hP0 : (b.slotPtr 0).toNat = ACC_MEM_LO.toNat + 8 := by
    change (accPtr ACC_MEM_LO b.specs 0).toNat = _
    unfold accPtr
    rw [hOff0, u64_add_ofNat_toNat_noWrap (by
      rw [hLo8]
      have := b.hB.2.2
      omega), hLo8, Nat.add_zero]
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hD88 : (b.dataPtr 0).toNat = ACC_MEM_LO.toNat + 96 := by
    change (b.slotPtr 0 + 88).toNat = _
    rw [u64_add_toNat_noWrap (by
      rw [hP0, h88]
      have := b.hB.2.2
      omega), hP0, h88]
  have hTotB : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hAfter : (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    have hA : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := by
      unfold afterAccsPtr accPtr
      change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes b.specs)).toNat = _
      rw [u64_add_ofNat_toNat_noWrap (by
        rw [hLo8]
        omega), hLo8]
    rw [u64_add_toNat_noWrap (by
      rw [hA, h8]
      omega), hA, h8]
  have hStrLe : 88 + (b.acct ⟨0, hn⟩).data.size ≤ totalAccsBytes b.specs := by
    have hLenS : 0 < b.specs.length := by
      rw [TxSlotBundle.specs, txAccSpecs_length]
      exact h0Lt
    have hLe := accOffsetNat_add_stride_le_total hLenS
    have hS0 : (b.specs[0]'hLenS).isDup = false := hSp0
    have hData0 : (b.specs[0]'hLenS).dataLen = UInt64.ofNat (b.acct ⟨0, hn⟩).data.size :=
      (txAccSpecs_nonDup_fields c ms sg h0Lt hSp0).2.2.2.2.2.2
    have hSzLt : (b.acct ⟨0, hn⟩).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
      b.hB.2.1 (ms[0]'h0Lt) (List.getElem_mem h0Lt)
    have hDataNat : (b.specs[0]'hLenS).dataLen.toNat = (b.acct ⟨0, hn⟩).data.size := by
      rw [hData0]
      exact u64_ofNat_small_toNat (by
        unfold ABI.accStrideRoundAdd at hSzLt
        omega)
    have hStride : (b.specs[0]'hLenS).stride.toNat ≥ 88 + (b.acct ⟨0, hn⟩).data.size := by
      unfold SerializedAccSpec.stride
      simp only [hS0, Bool.false_eq_true, ↓reduceIte]
      rw [align8Mask_toNat, u64_add_toNat_noWrap (by
        rw [hDataNat]
        exact hSzLt), hDataNat]
      have hRound : ABI.accStrideRoundAdd.toNat = 10343 := rfl
      rw [hRound]
      omega
    rw [hOff0, Nat.zero_add] at hLe
    omega
  rw [hD88, hAfter]
  omega

theorem ixByte_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : UInt64} (hOff : off.toNat < ix.size) :
    (serializeTx c ms sg ix pid).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayRead ix off.toNat := by
  simpa [UInt64.ofNat_toNat] using ixByte_of_bounds hB (pid := pid) (off := off.toNat) hOff

theorem ixU16_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : UInt64} (hOff : off.toNat + 2 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU16
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayReadU16 ix off.toNat := by
  simpa [UInt64.ofNat_toNat] using ixU16_of_bounds hB (pid := pid) (off := off.toNat) hOff

theorem ixU64_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {off : UInt64} (hOff : off.toNat + 8 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + off) =
      byteArrayReadU64 ix off.toNat := by
  simpa [UInt64.ofNat_toNat] using ixU64_of_bounds hB (pid := pid) (off := off.toNat) hOff

theorem sPre_readU8_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : UInt64} (hOff : off.toNat < (b.acct i).data.size) :
    b.sPre.readU8 (b.dataPtr i.val + off) = byteArrayRead (b.acct i).data off.toNat := by
  simpa [UInt64.ofNat_toNat] using sPre_readU8_data b hnd (off := off.toNat) hOff

theorem sPre_readU32_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : UInt64} (hOff : off.toNat + 4 ≤ (b.acct i).data.size) :
    b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
  simpa [UInt64.ofNat_toNat] using sPre_readU32_data b hnd (off := off.toNat) hOff

theorem sPre_readU64_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : UInt64} (hOff : off.toNat + 8 ≤ (b.acct i).data.size) :
    b.sPre.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
  simpa [UInt64.ofNat_toNat] using sPre_readU64_data b hnd (off := off.toNat) hOff

theorem sPre_readPubkey_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat}
    (b : TxSlotBundle c ms sg ix pid n) {i : Fin n} (hnd : b.nonDup i = true)
    {off : UInt64} (hOff : off.toNat + 32 ≤ (b.acct i).data.size) :
    readPubkey b.sPre (b.dataPtr i.val + off) = byteArrayReadPubkey (b.acct i).data off.toNat := by
  simpa [UInt64.ofNat_toNat] using sPre_readPubkey_data b hnd (off := off.toNat) hOff

theorem slotReadback_readU8_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hOff : off.toNat < (b.acct i).data.size) :
    byteArrayRead ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU8 (b.dataPtr i.val + off) := by
  simpa [UInt64.ofNat_toNat] using slotReadback_readU8 rb (off := off.toNat) hOff

theorem slotReadback_readU32_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hOff : off.toNat + 4 ≤ (b.acct i).data.size) :
    byteArrayReadU32 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU32 (b.dataPtr i.val + off) := by
  simpa [UInt64.ofNat_toNat] using slotReadback_readU32 rb (off := off.toNat) hOff

theorem slotReadback_readU64_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hOff : off.toNat + 8 ≤ (b.acct i).data.size) :
    byteArrayReadU64 ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      sPost.readU64 (b.dataPtr i.val + off) := by
  simpa [UInt64.ofNat_toNat] using slotReadback_readU64 rb (off := off.toNat) hOff

theorem slotReadback_readPubkey_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {sPost : SvmState}
    {b : TxSlotBundle c ms sg ix pid n} {i : Fin n}
    (rb : SlotReadback b sPost i) {off : UInt64} (hOff : off.toNat + 32 ≤ (b.acct i).data.size) :
    byteArrayReadPubkey ((commitTx c ms sg sPost).acctOrEmpty (b.key i)).data off.toNat =
      readPubkey sPost (b.dataPtr i.val + off) := by
  simpa [UInt64.ofNat_toNat] using slotReadback_readPubkey rb (off := off.toNat) hOff

end Percolator.Matchers.Proofs
