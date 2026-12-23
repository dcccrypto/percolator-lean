import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Abi.AdminAndOracle
import Percolator.Core.Proofs.SimpleOpsDsl
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.PromiseCoreWaveHandlersSimple
import Percolator.Verify.PromiseCoreWindDownFwd

/-!
# Percolator.Core.Proofs.AdminAndOracle

Kernel-pure proofs directly over REAL compiled `Percolator.Core.dispatch` for
the SimpleOps lifecycle and oracle opcodes (`Op 0 InitDex`, `Op 5 InitPortfolio`,
`Op 4 UpdateOracle`, `Op 2 CreateMarket`, `Op 19 CloseAccount`), reusing
`Percolator.Verify.AbstractSimpleSpecs`, `PromiseCoreWaveHandlersSimple`, and
`PromiseCoreWindDownFwd`.
-/
namespace Percolator.Core.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.PeelFrameAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.SimpleOps Percolator.Core.Kernels Percolator.Core.Abi
open Percolator.Verify
open Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.PromiseCoreWaveHandlersSimple
open Percolator.Verify.PromiseCoreWindDownCranksFwd

/-! ### 1. Shared Dispatch, Byte-Array & Commit-Frame Helpers -/

private theorem req_ok {b : Bool} {e : UInt64} {s : SvmState} (hb : b = true) :
    SolanaM.require b e s = .ok () s := by
  unfold SolanaM.require
  rw [ite_eq_left hb]
  rfl

private theorem mulDiv64Ceil_small (a b d q : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNz : a ≠ 0 ∧ b ≠ 0) (hSmall : a ||| b ≤ 4294967295)
    (hMul : a.toNat * b.toNat = q.toNat * d.toNat) (hRem : a * b % d = 0) :
    LeanSVM.Math.mulDiv64Ceil a b d s = .ok q s := by
  unfold LeanSVM.Math.mulDiv64Ceil
  rw [bind_ok (req_ok (bne_iff_ne.mpr hd))]
  have hZ : (a == 0 || b == 0) = false := by
    simp [beq_false_of_ne hNz.1, beq_false_of_ne hNz.2]
  rw [ite_eq_right (by simp [hZ])]
  have hdPos : 0 < d.toNat := Nat.pos_of_ne_zero fun hz => hd (UInt64.toNat_inj.mp hz)
  have hDiv : a.toNat * b.toNat / d.toNat = q.toNat := by
    rw [hMul, Nat.mul_div_cancel _ hdPos]
  have hMd : LeanSVM.Math.mulDiv64 a b d s = .ok q s :=
    (LeanSVM.Math.mulDiv64_ok_iff ..).mpr ⟨hdPos, hDiv.symm, rfl⟩
  rw [bind_ok hMd, ite_eq_left hSmall, ite_eq_left (beq_iff_eq.mpr hRem)]
  rfl

private theorem coreOk_true_iff {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    coreOk c pid ms sg ix = true ↔
      ∃ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
  unfold coreOk Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u t =>
    cases u
    simp
  | err e s =>
    simp

private theorem runCore_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {t : SvmState}
    (h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t) :
    runCore c pid ms sg ix = commitTx c ms sg t := by
  unfold runCore executeChainTxn
  simp [h]

private theorem reject_of_no_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hNo : ∀ t, Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) ≠ .ok () t) :
    coreOk c pid ms sg ix = false ∧ (runCore c pid ms sg ix).accts = c.accts := by
  unfold coreOk runCore executeChainTxn Contract.succeeded
  cases h : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok u t =>
    cases u
    exact absurd h (hNo t)
  | err e s =>
    exact ⟨rfl, by simp [h]⟩

private theorem byteArrayRead_replicate_zero (n off : Nat) :
    byteArrayRead ⟨Array.replicate n 0⟩ off = 0 := by
  unfold byteArrayRead
  split
  · rename_i h
    change (Array.replicate n (0 : UInt8))[off]'(by simpa [ByteArray.size] using h) = 0
    simp
  · rfl

private theorem byteArrayReadU32_replicate_zero (n off : Nat) :
    byteArrayReadU32 ⟨Array.replicate n 0⟩ off = 0 := by
  unfold byteArrayReadU32
  simp only [byteArrayRead_replicate_zero]
  rfl

private theorem frameCommit1_local {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (hLive : Live c m)
    (b : TxSlotBundle c m sg ix p k) (i : Fin k) (nd : b.nonDup i = true)
    {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧
    ∀ key, key ≠ b.key i → (c.accts key = none → metaIsWritable m key = false) →
      (commitTx c m sg t).accts key = c.accts key := by
  have frame : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) :=
    fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  refine ⟨frame, fun key hne hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun _ _ he hm => hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm)))))
    hnew (hLive key)⟩

private theorem frameCommit2_local {c : Chain} {m : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {k : Nat} (hLive : Live c m)
    (b : TxSlotBundle c m sg ix p k) (i j : Fin k)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    {szi szj : UInt64} (hszi : szi.toNat ≤ (b.acct i).data.size)
    (hszj : szj.toNat ≤ (b.acct j).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (fun x => inSpan (b.dataPtr i.val) szi x ∨
      inSpan (b.dataPtr j.val) szj x)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) ∧
    ∀ key, key ≠ b.key i → key ≠ b.key j →
      (c.accts key = none → metaIsWritable m key = false) →
      (commitTx c m sg t).accts key = c.accts key := by
  have frame : MemStackOr b.sPre t (b.inDirtyDataSlots [i.val, j.val]) :=
    fr.weaken fun _ hx => hx.elim
      (fun h => slotDirty b ni (by simp) hszi h)
      (fun h => slotDirty b nj (by simp) hszj h)
  refine ⟨frame, fun key hni hnj hnew => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots)
    (fun idx _ he hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h0 | h1
      · exact hni (he.symm.trans (congrArg b.key (Fin.ext h0)))
      · exact hnj (he.symm.trans (congrArg b.key (Fin.ext h1))))
    hnew (hLive key)⟩

private theorem lamports_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have h72 : (b.slotPtr i.val + ABI.accLamportsOffset).toNat = (b.slotPtr i.val).toNat + 72 :=
    u64_add_toNat_noWrap (by
      have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
  unfold inSlotFull inSpan inSpanNat at *
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

/-! ### 2a. Op 0 (`IxOp.initDex`) Promises & Non-Vacuity Witnesses -/

private theorem owner213_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {x : Ptr}
    (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 213 x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have hOwn := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  unfold inSlotFull inSpan inSpanNat at *
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem dataSpan_inSlotFull {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix p n}
    {i : Fin n} (nd : b.nonDup i = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size)
    {x : Ptr} (hx : inSpan (b.dataPtr i.val) sz x) :
    inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
  have hInfo := b.slot_info nd
  have hD := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change inSpan (AccountView.dataPtr (b.slotPtr i.val)) sz x at hx
  unfold inSlotFull inSpan inSpanNat at *
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

private theorem initDex_tokProg_and_splAmount {c metas signers ix p t}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p) :
    b.tokProgKey = splTokenProgId ∧
    (b.mintKey ≠ nativeMintPubkey → splBalance t (b.tx.slotPtr 3) = 0) := by
  rw [Percolator.Verify.InitDexDslSpec.handleInitDex_eq] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound bounds unpack
  have hTokEq : b'.tokProgKey = b.tokProgKey := rfl
  have hMintEq : b'.mintKey = b.mintKey := rfl
  have hSlot3Eq : b'.tx.slotPtr 3 = b.tx.slotPtr 3 := rfl
  rw [← hTokEq, ← hMintEq, ← hSlot3Eq]
  have nd := b'.allNonDup
  obtain ⟨⟨⟩, sChk, hChk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hSChk, _, _, hDexOwn, hDexSz, hDexMag, _, _, _, hTokId, hSysId, _, _⟩ :=
    Percolator.Verify.InitDexDslSpec.initDexCheck_spec _ _ _ _ _ _ _ _ _ _ hChk
  rw [hSChk] at run
  rw [u64_add_0] at hDexMag
  obtain ⟨old, hOld, _, size, _, hv⟩ := b'.tx.unpack_owned_magic_slot_of_agree
    (s := b'.tx.sPre) (nd 0) (by decide) (fun _ _ => rfl) (hDexOwn.trans b'.tx.lift_progId) hDexSz hDexMag
  obtain ⟨vb, _, hVb, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hVb
  rw [← hVb.1, ← hVb.2] at run
  obtain ⟨dec, _, hDec, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hDec
  rw [← hDec.1, ← hDec.2] at run
  obtain ⟨frz, _, hFrz, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hFrz
  rw [← hFrz.1, ← hFrz.2] at run
  obtain ⟨rent, _, hRent, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hRent
  rw [← hRent.1, ← hRent.2] at run
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨_, _, ⟨_, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave p
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) :=
    FrameAuto.slot_subspan (b := b'.tx) (nd i)
      (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b'.tx.slot_info (nd ⟨0, by decide⟩), b'.tx.slot_info (nd ⟨1, by decide⟩),
     b'.tx.slot_info (nd ⟨2, by decide⟩), b'.tx.slot_info (nd ⟨3, by decide⟩),
     b'.tx.slot_info (nd ⟨4, by decide⟩), b'.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n165 : (165 : UInt64).toNat = 165 := rfl
  have n200 : (200 : UInt64).toNat = 200 := rfl
  have n224 : (224 : UInt64).toNat = 224 := rfl
  have k0 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 0) (by omega)
  have k3 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  have k4 := keyPtr_toNat_of_lt (a := b'.tx.slotPtr 4) (by omega)
  have own3 := ownerPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  have data3 := dataPtr_toNat_of_lt (a := b'.tx.slotPtr 3) (by omega)
  let W (x : Ptr) := inSpan (b'.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b'.tx.slotPtr 3)) 213 x
  have keyOf {i : Fin 6} {k} (h : accKey b'.tx.sPre (b'.tx.slotPtr i.val) = k) :
      b'.tx.key i = k := (b'.tx.lift_read_keyPtr (nd i)).symm.trans h
  have ⟨W1, hH1, hSpLo1, hSpHi1⟩ :
      MemStackOr b'.tx.sPre sTop W ∧ sTop.cpiHandler = defaultCpiHandler ∧
      1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hK13 : accKey b'.tx.sPre (b'.tx.slotPtr 1) ≠ accKey b'.tx.sPre (b'.tx.slotPtr 3) :=
        fun he => b'.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, hC, _, _, _, _, _, _, _, _, _, hFr, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by omega) hSysId
        i1.1 (by omega) i3.1 (by omega)
        (FrameAuto.slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨hFr.weaken fun _ hx => hx.elim Or.inl fun h => Or.inr (by
        change inSpan (b'.tx.slotPtr 3 + ABI.accLamportsOffset) 8 _ at h
        have h72 : (b'.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b'.tx.slotPtr 3).toNat + 72 :=
          u64_add_toNat_noWrap (by
            have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
            omega)
        unfold inSpan at h ⊢
        have h8 : (8 : UInt64).toNat = 8 := rfl
        have h213 : (213 : UInt64).toNat = 213 := rfl
        omega), hC, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  have hVault := FrameAuto.slot_subspan (b := b'.tx) (nd 3)
    (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have head (i : Fin 6) :=
    FrameAuto.slot_base_span (i := i) (b := b'.tx) (w := 88) (by simp [FrameAuto.slotSize, pad])
  have hdr {s} (fr : MemStackOr b'.tx.sPre s W) (i : Fin 6) (hm : i.val ∉ [1, 3]) :=
    fr.accMemUnchanged (FrameAuto.slot_spanValid (head i) (nd i)) fun x hx hW => hW.elim
      (fun h1 => not_inSpan_of_spansDisjoint
        (FrameAuto.slots_disjoint (head i) (fits 1) (fun eq => hm (eq ▸ by decide)) (nd i) (nd 1)) h1 hx)
      (fun h3 => not_inSpan_of_spansDisjoint
        (FrameAuto.slots_disjoint (head i) hVault (fun eq => hm (eq ▸ by decide)) (nd i) (nd 3)) h3 hx)
  have keyAt {s} fr (i : Fin 6) h := (b'.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have h80 : (b'.tx.slotPtr 3 + 80).toNat = (b'.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have sysKey : b'.tx.key 5 = systemProgId := keyOf hSysId
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hSpHi1 i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b'.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b'.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b'.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have W3 : MemStackOr b'.tx.sPre sAssign W := W2.trans_same (assignFr.weaken fun _ hx => Or.inr (by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega))
  have sp3' : sAssign.stackSp.toNat = sAlloc.stackSp.toNat - 224 := by
    rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  have hH3Def : sAssign.cpiHandler = defaultCpiHandler := h3.trans (h2.trans hH1)
  have hTokSpl : b'.tx.key 4 = splTokenProgId := by
    have hk4 : accKey sAssign (b'.tx.slotPtr 4) = b'.tx.key 4 := keyAt W3 ⟨4, by decide⟩ (by decide)
    rcases hTokId with h1 | h22
    · exact keyOf (i := ⟨4, by decide⟩) h1
    · exact absurd (hk4.trans (keyOf (i := ⟨4, by decide⟩) h22))
        (TypedToken2022Guard.defaultCpiHandler_tokenInitializeAccount3_not_2022 hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b'.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, _, _, _, _, _, hBal, _, _, _, _⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have fit : Dex.size.toNat ≤ (b'.tx.acct 0).data.size := by
    rw [acct_of_lookup hOld, size]
    exact Nat.le_refl _
  obtain ⟨_, hTail⟩ := Percolator.Verify.InitDexDslSpec.initDexWrite_spec _ _ _ _ _ _ _ _ _ _ hv run
  have hDexSp := FrameAuto.slot_data_span (b := b'.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVSp := FrameAuto.slot_subspan (b := b'.tx) (i := 3) (off := ABI.accOwnerOffset) (w := 213) (nd 3)
    (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad])
  have hVUnch : AccMemUnchanged sGen t (AccountView.ownerPtr (b'.tx.slotPtr 3)) 213 :=
    hTail.accMemUnchanged (FrameAuto.slot_spanValid hVSp (nd 3)) fun x hx hd =>
      not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hVSp hDexSp (by decide) (nd 3) (nd 0)) hd hx
  refine ⟨hTokSpl, fun hNotNative => ?_⟩
  have hNotNatBool : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2)) = false := by
    cases h : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2))
    · rfl
    · exfalso
      have hEq : readPubkey sAssign (AccountView.keyPtr (b'.tx.slotPtr 2)) = nativeMintPubkey :=
        (isNativeMintKey_iff_readPubkey sAssign _).mp h
      exact hNotNative ((keyAt W3 ⟨2, by decide⟩ (by decide)).symm.trans hEq)
  simp only [hNotNatBool, Bool.false_eq_true, ↓reduceIte] at hBal
  unfold splBalance SPL_TOKEN_AMOUNT_OFF at hBal ⊢
  have h64 : (AccountView.dataPtr (b'.tx.slotPtr 3) + 64).toNat =
      (AccountView.dataPtr (b'.tx.slotPtr 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
  have hBalEq : t.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 64) =
      sGen.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 64) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => (hVUnch x (by
      unfold inSpan at hx ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h213 : (213 : UInt64).toNat = 213 := rfl
      omega)).symm
  exact hBalEq.trans hBal

theorem initDexGenesisAndVault_proved : InitDexGenesisAndVault := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, old, hOld, hOldOwn, hOldSz, hOldMag, hWrtDex, hWrtV, _, ⟨bump, dec, frz, hDexRead⟩,
    hVOwn, hVLen, hVLam, hVMint, hVSplOwn, _, hVSt, hVDel, hVClose, hFrame, hHdr0⟩ :=
    initDex_genesis_effect S.bounds hRun
  obtain ⟨bS, hSig, _, _, _, _, _, _, _⟩ := handleInitDex_spec S.bounds hRun
  have hAdminSig : b.adminKey ∈ sg := hSig
  obtain ⟨hTokSpl, hBalZero⟩ := initDex_tokProg_and_splAmount S.bounds hRun b
  have nd := b.allNonDup
  have hLen : 6 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨admin, _ | ⟨mint, _ | ⟨vault, _ | ⟨tokProg, _ | ⟨sysProg, rest⟩⟩⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · let ms6 := dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest
    have hRc : runCore c pid ms6 sg ix = commitTx c ms6 sg t := runCore_of_ok hDisp
    have hDexLive : (b.tx.acct 0).lamports ≠ 0 := by
      change (c.acctOrEmpty b.dexKey).lamports ≠ 0
      rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld]
      exact hLive b.dexKey hWrtDex old hOld
    have read : TxCommitFrame.SlotReadback b.tx t 0 :=
      (TxCommitFrame.readback_of_header ⟨nd 0, hWrtDex⟩ hDexLive hHdr0).1
    let d' : ChainAcct := (commitTx c ms6 sg t).acctOrEmpty b.dexKey
    have hDexPost : (commitTx c ms6 sg t).accts dex.key = some d' := read.lookup
    have hDexOwn : d'.owner = pid :=
      read.owner_eq.trans ((congrArg ChainAcct.owner (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldOwn)
    have hDexSz : d'.data.size = Dex.size.toNat :=
      read.data_size_eq.trans ((congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hOld)).trans hOldSz)
    have hDexStruct : Dex.readBytes d'.data = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := dec, allowFreeze := frz, nextMarketId := 1,
        quoteMint := mint.key, vaultPda := vault.key } :=
      (read.readStruct (svm_codec Dex) (by
        change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
        rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
        exact Nat.le_refl _)).trans hDexRead
    let v' := readChainAcctFromSlot t b.vaultPdaKey (b.tx.slotPtr 3) (c.acctOrEmpty b.vaultPdaKey).executable
    have hVCommit := commitTx_writable_at_slot c ms6 sg t hWrtV (by simp [ms6]) rfl
      (b.tx.hNonDup ⟨3, by decide⟩ (nd 3))
    dsimp only at hVCommit
    have hVLamNz : v'.lamports ≠ 0 := by
      intro hz
      have h0 := congrArg UInt64.toNat hz
      rw [readChainAcctFromSlot_lamports] at h0
      change (t.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat = 0 at h0
      omega
    have hVPost : (commitTx c ms6 sg t).accts vault.key = some v' := by
      change (commitTx c ms6 sg t).accts b.vaultPdaKey = some v'
      rw [hVCommit]
      change (if (v'.lamports == 0) = true then none else some v') = some v'
      simp only [beq_false_of_ne hVLamNz, Bool.false_eq_true, ↓reduceIte]
    have hVInfo := b.tx.slot_info (nd ⟨3, by decide⟩)
    dsimp only at hVInfo
    have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hVD := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
    have hVLenN : (t.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 :=
      congrArg UInt64.toNat hVLen
    have hVPostSz : v'.data.size = 165 := (readChainAcctFromSlot_size ..).trans hVLenN
    have hVPostOwn : v'.owner = splTokenProgId := (readChainAcctFromSlot_owner ..).trans hVOwn
    have hVPostLam : 2_039_280 ≤ v'.lamports.toNat := by
      rw [readChainAcctFromSlot_lamports]
      exact hVLam
    have hVPostMint : v'.splMint = mint.key := by
      unfold ChainAcct.splMint
      rw [readChainAcctFromSlot_readPubkey t _ _ _ 0 (by omega) (by omega),
        show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      unfold splMint SPL_TOKEN_MINT_OFF at hVMint
      rw [u64_add_0] at hVMint
      exact hVMint
    have hVPostSplOwn : v'.splOwner = vault.key := by
      unfold ChainAcct.splOwner
      rw [readChainAcctFromSlot_readPubkey t _ _ _ 32 (by omega) (by omega)]
      exact hVSplOwn
    have hVPostSt : v'.splState = 1 := by
      unfold ChainAcct.splState
      rw [readChainAcctFromSlot_byte t _ _ _ 108 (by omega)]
      exact hVSt
    have hVPostDel : v'.splDelegateOpt = 0 := by
      unfold ChainAcct.splDelegateOpt
      rw [readChainAcctFromSlot_readU32 t _ _ _ 72 (by omega) (by omega)]
      exact hVDel
    have hVPostClose : v'.splCloseAuthOpt = 0 := by
      unfold ChainAcct.splCloseAuthOpt
      rw [readChainAcctFromSlot_readU32 t _ _ _ 129 (by omega) (by omega)]
      exact hVClose
    have hVPostAmt : mint.key ≠ nativeMintPubkey → v'.splAmount = 0 := by
      intro hNN
      unfold ChainAcct.splAmount
      rw [readChainAcctFromSlot_readU64 t _ _ _ 64 (by omega) (by omega)]
      exact hBalZero hNN
    have hDirty : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, 1, 3]) :=
      hFrame.weaken fun _ hx => by
        rcases hx with (⟨_, h1⟩ | h3) | h0
        · exact ⟨⟨1, by decide⟩, by simp, nd ⟨1, by decide⟩,
            lamports_inSlotFull (i := ⟨1, by decide⟩) (nd ⟨1, by decide⟩) h1⟩
        · exact ⟨⟨3, by decide⟩, by simp, nd ⟨3, by decide⟩,
            owner213_inSlotFull (i := ⟨3, by decide⟩) (nd ⟨3, by decide⟩) h3⟩
        · exact ⟨⟨0, by decide⟩, by simp, nd ⟨0, by decide⟩,
            dataSpan_inSlotFull (i := ⟨0, by decide⟩) (nd ⟨0, by decide⟩) (by
              change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
              rw [AgaveAuto.acctOrEmpty_eq_of_lookup hOld, hOldSz]
              exact Nat.le_refl _) h0⟩
    have hUntouched : ∀ k, k ≠ dex.key → k ≠ admin.key → k ≠ vault.key →
        (c.accts k = none → metaIsWritable ms6 k = false) →
        (commitTx c ms6 sg t).accts k = c.accts k := fun k hnd hna hnv hnew =>
      b.tx.commitTx_untouched_of_memStackOr rfl hDirty
        (fun idx _ he hm => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h0 | h1 | h3
          · exact hnd (he.symm.trans (congrArg b.tx.key (Fin.ext h0 : idx = ⟨0, by decide⟩)))
          · exact hna (he.symm.trans (congrArg b.tx.key (Fin.ext h1 : idx = ⟨1, by decide⟩)))
          · exact hnv (he.symm.trans (congrArg b.tx.key (Fin.ext h3 : idx = ⟨3, by decide⟩))))
        hnew (hLive k)
    rw [hRc]
    refine ⟨dex, admin, mint, vault, tokProg, sysProg, rest, old, d', v',
      rfl, hAdminSig, hWrtDex, hWrtV, hOld, hOldOwn, hOldSz, hOldMag,
      hDexPost, hDexOwn, hDexSz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hTokSpl, hVPost, hVPostOwn, hVPostSz, hVPostLam, hVPostMint, hVPostSplOwn,
      hVPostSt, hVPostDel, hVPostClose, hVPostAmt, hUntouched⟩
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      rfl
    · rw [hDexStruct]
      unfold dexSolvent
      dsimp only
      decide

theorem initDexRejectsAlreadyInitOrUnsigned_proved : InitDexRejectsAlreadyInitOrUnsigned := by
  intro c pid dex admin mint vault tokProg sysProg rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleInitDex ACC_MEM_LO
      (serializeTx c (dex :: admin :: mint :: vault :: tokProg :: sysProg :: rest) sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  rcases hBad with hMagNz | hNotSg
  · obtain ⟨b, old, hOld, _, _, hMag0, _⟩ := initDex_genesis_effect S.bounds hRun
    have hEq : c.acctOrEmpty dex.key = old := AgaveAuto.acctOrEmpty_eq_of_lookup hOld
    exact hMagNz (hEq ▸ hMag0)
  · obtain ⟨_, hSig, _⟩ := handleInitDex_spec S.bounds hRun
    exact hNotSg hSig

private abbrev initDexAccts : List ChainAcct := [freshDexAcct, initAdminAcct, abiMintAcct]
private abbrev initDexChain : Chain := WitnessAuto.mkChain 1 initDexAccts
private abbrev initDexInitAccts : List ChainAcct := [openDexAcct, initAdminAcct, abiMintAcct]
private abbrev initDexInitChain : Chain := WitnessAuto.mkChain 1 initDexInitAccts
private abbrev initDexMs : List TxAccMeta :=
  initDexMetas abiDexKey abiWOwnerKey abiWMintKey abiVaultKey splTokenProgId systemProgId

private theorem initDex_setup (sg : List Pubkey) :
    LocalTxSetup initDexChain initDexMs sg validInitDexIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initDexInit_setup :
    LocalTxSetup initDexInitChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initDex_live : Live initDexChain initDexMs := by
  intro k _ a hA
  unfold initDexChain WitnessAuto.mkChain at hA
  simp only [initDexAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · split at hA
      · cases hA
        decide
      · cases hA

private theorem dispatch_initDex_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.initDex) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

private theorem initDex_handle_ok :
    Contract.succeeded (handleInitDex ACC_MEM_LO
      (serializeTx initDexChain initDexMs [abiWOwnerKey] validInitDexIx abiVaultPid)) = true := by
  decide +kernel

private theorem initDex_dispatch_ok :
    coreOk initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx = true := by
  have hEq := dispatch_initDex_eq (initDex_setup [abiWOwnerKey]) (by decide) (by decide)
  unfold coreOk
  rw [hEq]
  exact initDex_handle_ok

theorem initDexGenesisAndVaultNV_proved : InitDexGenesisAndVaultNV := by
  have hOk := initDex_dispatch_ok
  obtain ⟨dex, admin, mint, vault, tokProg, sysProg, rest, d0, d', v', hMs,
    _, _, _, hd0, _, _, hd0Mag, hd', _, _, hMag, hMint, hVp, hMid, _, _, _, _, _, _, _, hSolv,
    _, hv', hvOwn, _, _, hvMint, hvSplOwn, _, hvDel, _, hvAmt, _⟩ :=
    initDexGenesisAndVault_proved initDexChain abiVaultPid initDexMs [abiWOwnerKey] validInitDexIx
      (initDex_setup [abiWOwnerKey]) initDex_live (by decide) (by decide) hOk
  simp only [initDexMs, initDexMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs
  have hNotNative : abiWMintKey ≠ nativeMintPubkey := by decide
  exact ⟨initDexChain, abiVaultPid, abiDexKey, abiWOwnerKey, abiWMintKey, abiVaultKey,
    d0, d', v', validInitDexIx,
    initDex_setup [abiWOwnerKey], initDex_live, by decide, by decide, hNotNative,
    hd0, hd0Mag, hOk, hd', hv', hMag, hMint, hVp, hMid, hSolv,
    hvOwn, hvMint, hvSplOwn, hvAmt hNotNative, hvDel⟩

theorem initDexRejectsAlreadyInitOrUnsignedNV_proved : InitDexRejectsAlreadyInitOrUnsignedNV := by
  have hS := initDex_setup []
  have hSI := initDexInit_setup
  obtain ⟨hFailU, hKeepU⟩ := initDexRejectsAlreadyInitOrUnsigned_proved initDexChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWOwnerKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨systemProgId, false⟩ [] [] validInitDexIx
    hS (by decide) (by decide) (Or.inr (by simp))
  obtain ⟨hFailI, hKeepI⟩ := initDexRejectsAlreadyInitOrUnsigned_proved initDexInitChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWOwnerKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiVaultKey, true⟩
    ⟨splTokenProgId, false⟩ ⟨systemProgId, false⟩ [] [abiWOwnerKey] validInitDexIx
    hSI (by decide) (by decide) (Or.inl (by decide +kernel))
  exact ⟨initDexChain, initDexInitChain, abiVaultPid, abiDexKey, abiWOwnerKey, abiWMintKey,
    abiVaultKey, freshDexAcct, openDexAcct, validInitDexIx,
    hS, hSI, by decide, by decide, rfl, byteArrayReadU32_replicate_zero Dex.size.toNat 0,
    rfl, by decide +kernel, hFailU, hKeepU, hFailI, hKeepI, initDex_dispatch_ok⟩

/-! ### 2. Op 5 (`IxOp.initPortfolio`): the effect on whole records, and one successful call -/

/-- The effect in terms of accounts and legs, for proofs about later calls. The promises are in
    `Audit/InitPortfolio.lean`. -/
theorem initPortfolio_records (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) :
    LocalTxSetup c ms sg ix pid → Live c ms →
    0 < ix.size → byteArrayRead ix 0 = IxOp.initPortfolio → coreOk c pid ms sg ix = true →
    ∃ dex pfl owner rest p0 p', ms = dex :: pfl :: owner :: rest ∧
      owner.key ∈ sg ∧ c.accts pfl.key = some p0 ∧ p0.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 p0.data 0 = 0 ∧ (runCore c pid ms sg ix).accts pfl.key = some p' ∧
      p'.owner = pid ∧ p'.data.size = PflOff.size.toNat ∧
      let z := ByteArray.empty
      PortfolioHeader.readBytes p'.data =
        { PortfolioHeader.readBytes z with magic := MAGIC_PORTFOLIO, dex := dex.key, owner := owner.key } ∧
      (∀ j : Nat, j < MAX_LEGS.toNat → legAt p'.data j = Leg.readBytes z) ∧
      (∀ k, k ≠ pfl.key → (c.accts k = none → metaIsWritable ms k = false) →
        (runCore c pid ms sg ix).accts k = c.accts k) := by
  intro S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, hSig, ⟨p', hp', hOwn, hSz, hHdr, hSlots⟩, hFrame⟩, hPre⟩ :=
    initPortfolio_effect S.bounds hLive hRun
  obtain ⟨p0, hp0, hp0Sz, hp0Mag, _⟩ := hPre b
  have hLen : 3 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨pfl, _ | ⟨owner, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (dex :: pfl :: owner :: rest) sg ix =
        commitTx c (dex :: pfl :: owner :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    exact ⟨dex, pfl, owner, rest, p0, p', rfl, hSig, hp0, hp0Sz, hp0Mag,
      hp', hOwn, hSz, hHdr, hSlots, hFrame⟩

private theorem op5_initPortfolio_fwd {c : Chain} {dex pfl owner pid : Pubkey} {ix : ByteArray}
    {d p : ChainAcct}
    (S : LocalTxSetup c (initPortfolioMetas dex pfl owner) [owner] ix pid)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio)
    (hd : c.accts dex = some d) (hdo : d.owner = pid) (hds : d.data.size = Dex.size.toNat)
    (hdm : byteArrayReadU32 d.data 0 = MAGIC_DEX) (hdl : d.lamports ≠ 0) (hpl : p.lamports ≠ 0)
    (hp : c.accts pfl = some p) (hpo : p.owner = pid) (hps : p.data.size = PflOff.size.toNat)
    (hpm : byteArrayReadU32 p.data 0 = 0) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (initPortfolioMetas dex pfl owner) [owner] ix pid) = .ok () t := by
  have hRef := initPortfolio_refines_dispatch c pid (initPortfolioMetas dex pfl owner) [owner] ix
    (by simp [initPortfolioMetas]) (by simp [initPortfolioMetas]) S hTag.1 hTag.2
  apply coreOk_true_iff.mp
  apply hRef.1.mpr
  let idx : Fin 3 → Fin (initPortfolioMetas dex pfl owner).length :=
    VerifiedHandler.prefixIndex 3 (by simp [initPortfolioMetas])
  let x := Query.inputs c (initPortfolioMetas dex pfl owner) [owner] ix pid idx
  have hDexData : (x.acct 0).data = d.data := by
    simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hd]
  have hPflData : (x.acct 1).data = p.data := by
    simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hp]
  have hRd : initPortfolioHandler.toUpdateEv.read.eval x = .ok (x.key 0, x.key 2) := by
    refine (VerifiedHandler.guardedRead_eval_ok_iff _ _ _ _ x _).mpr ⟨?_, ?_, ?_⟩
    · intro sp hSp
      simp only [initPortfolioHandler, List.mem_cons, List.not_mem_nil, or_false] at hSp
      rcases hSp with rfl | rfl | rfl
      · refine ⟨(fun h => by cases h), (fun h => by cases h), ?_, ?_, (fun _ _ h => by cases h), ?_, fun _ => ?_,
          fun _ h => nomatch h⟩
        · dsimp only [simpleDexSpec]
          simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hd, hdo]
        · intro _
          rw [hDexData, hds]
          decide
        · intro _ _ hEq
          cases hEq
          rw [hDexData]
          exact hdm
        · simpa [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hd] using hdl
      · refine ⟨(fun _ => S.metaWritable ⟨1, by simp [initPortfolioMetas]⟩ rfl), (fun h => by cases h),
          ?_, ?_, (fun _ _ h => by cases h), ?_, fun _ => ?_, fun _ h => nomatch h⟩
        · dsimp only [freshPflSpec]
          simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hp, hpo]
        · intro _
          rw [hPflData, hps]
          decide
        · intro _ _ hEq
          cases hEq
          rw [hPflData]
          exact hpm
        · simpa [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas, Chain.acctOrEmpty, hp] using hpl
      · exact ⟨(fun h => by cases h),
          (fun _ => by simp [x, Query.inputs, idx, VerifiedHandler.prefixIndex, initPortfolioMetas]),
          trivial, (fun h => absurd h (by decide)), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
          (fun h => by cases h), fun _ h => nomatch h⟩
    · intro pair hPair
      simp [initPortfolioHandler] at hPair
    · have hSz0 : UInt64.ofNat (x.acct 0).data.size = Dex.size := by
        rw [hDexData, hds]
        rfl
      have hSz1 : UInt64.ofNat (x.acct 1).data.size = PflOff.size := by
        rw [hPflData, hps]
        rfl
      unfold initPortfolioHandler
      simp only [Bind.bind, Query.bind, Query.size, Query.check, readKey, Pure.pure, Query.pure,
        Except.bind, hSz0, hSz1, BEq.rfl, ↓reduceIte]
  have hEv : initPortfolioHandler.toUpdateEv.eval x 0 =
      .ok ((initPortfolioHandler.fields (x.key 0, x.key 2) 0 (x.key 0, x.key 2)).words,
        DslEvent.DeclEvent.silent) :=
    (initPortfolioHandler.toUpdateEv.eval_ok_iff x 0 _ _).mpr ⟨hTag.1, (x.key 0, x.key 2), hRd,
      (x.key 0, x.key 2), rfl, rfl, rfl⟩
  obtain ⟨hWr, hOwn, hFit⟩ := initPortfolio_safe x 0 _ _ hEv
  show (Query.Update.contract (x.key 1) (initPortfolioHandler.toUpdateEv.evalWords x 0)).Enabled _ _ _
  rw [DslEvent.UpdateEv.evalWords, hEv]
  exact Contract.words_enabled hWr hOwn hFit

private abbrev initPflAccts : List ChainAcct := [openDexAcct, freshPflAcct]
private abbrev initPflChain : Chain := WitnessAuto.mkChain 1 initPflAccts
private abbrev initPflMs : List TxAccMeta := initPortfolioMetas abiDexKey abiWPflKey abiWOwnerKey

private theorem initPfl_setup (sg : List Pubkey) :
    LocalTxSetup initPflChain initPflMs sg initPortfolioIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem initPfl_live : Live initPflChain initPflMs := by
  intro k _ a hA
  have hL : a = openDexAcct ∨ a = freshPflAcct := by
    unfold initPflChain WitnessAuto.mkChain at hA
    simp only [initPflAccts, List.find?_cons] at hA
    split at hA
    · cases hA
      exact Or.inl rfl
    · split at hA
      · cases hA
        exact Or.inr rfl
      · cases hA
  rcases hL with rfl | rfl
  · decide
  · decide

private theorem freshPfl_size : freshPflAcct.data.size = PflOff.size.toNat := by
  simp [freshPflAcct, ByteArray.size, Array.size_replicate]

private theorem freshPfl_magic0 : byteArrayReadU32 freshPflAcct.data 0 = 0 :=
  byteArrayReadU32_replicate_zero PflOff.size.toNat 0

private theorem initPfl_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx initPflChain initPflMs [abiWOwnerKey] initPortfolioIx abiVaultPid) = .ok () t :=
  op5_initPortfolio_fwd (initPfl_setup [abiWOwnerKey]) ⟨by decide, by decide⟩
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl freshPfl_size freshPfl_magic0

theorem initPortfolio_example : ∃ c pid dex pfl owner p0 p',
    let ms := initPortfolioMetas dex pfl owner
    let ix := initPortfolioIx
    LocalTxSetup c ms [owner] ix pid ∧ Live c ms ∧ 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.initPortfolio ∧
    c.accts pfl = some p0 ∧ byteArrayReadU32 p0.data 0 = 0 ∧ coreOk c pid ms [owner] ix = true ∧
    (runCore c pid ms [owner] ix).accts pfl = some p' ∧
    (PortfolioHeader.readBytes p'.data).magic = MAGIC_PORTFOLIO ∧ (PortfolioHeader.readBytes p'.data).dex = dex ∧
    (PortfolioHeader.readBytes p'.data).owner = owner ∧ (PortfolioHeader.readBytes p'.data).capital = 0 ∧
    LocalTxSetup c ms [] ix pid := by
  obtain ⟨t, hDisp⟩ := initPfl_dispatch_ok
  have hOk : coreOk initPflChain abiVaultPid initPflMs [abiWOwnerKey] initPortfolioIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨dex, pfl, owner, rest, p0, p', hMs, _, hp0, _, hp0Mag, hp', _, _, hHdr, _, _⟩ :=
    initPortfolio_records initPflChain abiVaultPid initPflMs [abiWOwnerKey]
      initPortfolioIx (initPfl_setup [abiWOwnerKey]) initPfl_live (by decide) (by decide) hOk
  simp only [initPflMs, initPortfolioMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hMs
  exact ⟨initPflChain, abiVaultPid, abiDexKey, abiWPflKey, abiWOwnerKey, p0, p',
    initPfl_setup [abiWOwnerKey], initPfl_live, by decide, by decide,
    hp0, hp0Mag, hOk, hp', hHdr ▸ rfl, hHdr ▸ rfl, hHdr ▸ rfl, hHdr ▸ rfl, initPfl_setup []⟩

/-! ### 3. Op 4 (`IxOp.updateOracle`) Promises & Non-Vacuity Witnesses -/

private theorem updateOracle_verified_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 2 ≤ ms.length) (nd : ∀ i : Fin ms.length, i.val < 2 → b.nonDup i = true)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle) :
    let idx := VerifiedHandler.prefixIndex 2 hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (updateOracleHandler.model x c.slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c b.sPre
      (Core.dispatch ACC_MEM_LO) (dirtyData b [⟨0, Nat.lt_of_lt_of_le (by decide) hLen⟩])
      (updateOracleHandler.toUpdateEv.WrittenEv x c.slot (b.dataPtr 0)
        (SvmStep.state (Core.Kernels.getClockSlot b.sPre))) := by
  have room : ∀ k, k ≤ STACK_MEM_HI.toNat → LeanSVM.Verify.MathSpecs.StackRoom b.sPre k := fun _ h => ⟨h, Nat.le_refl _⟩
  have hClk := ((fwd_clock_of Core.Kernels.getClockSlot) b.sPre (room _ (by decide))
    (show STACK_MEM_HI.toNat % 8 = 0 by decide)).1
  refine updateOracleHandler.toUpdateEv.verifySlots updateOracle_safe updateOracle_bounded b
    (VerifiedHandler.prefixIndex 2 hLen) (fun j => nd _ j.isLt) STACK_MEM_HI c.slot hClk ?_
  have hUnp := (TxForward.fwd_unpack2 b PErr.aliasedAccounts hLen nd).run
  have hDisp : Core.dispatch ACC_MEM_LO b.sPre = handleUpdateOracle ACC_MEM_LO b.sPre := by
    change Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleUpdateOracle ACC_MEM_LO (serializeTx c ms sg ix pid)
    erw [dispatch_route_slots b hTag.1, hTag.2]
    rfl
  have hDef : handleUpdateOracle ACC_MEM_LO b.sPre =
      (do
        let (mkt, oracleAuth, ixSlice, pidPtr) ← LeanSVM.Verify.unpack2 ACC_MEM_LO PErr.aliasedAccounts
        updateOracleHandler.run Core.Kernels.getClockSlot
          (Query.Cursor.fixed (DslEvent.slot2 mkt oracleAuth) ixSlice pidPtr)) b.sPre := rfl
  change Core.dispatch ACC_MEM_LO b.sPre =
    updateOracleHandler.toUpdateEv.run Core.Kernels.getClockSlot
      (Query.slotCursor b (VerifiedHandler.prefixIndex 2 hLen)) b.sPre
  rw [hDisp, hDef, bind_ok hUnp]
  have hCurEq : (
      (Query.Cursor.fixed (DslEvent.slot2 (b.slotPtr 0) (b.slotPtr 1))
        (TxBuilderAuto.ixSlice b) b.progIdPtr) : Query.Cursor (Fin 2)) =
      Query.slotCursor b (VerifiedHandler.prefixIndex 2 hLen) := by
    congr 1
    funext i
    rcases i with ⟨iv, hiv⟩
    have hcases : iv = 0 ∨ iv = 1 := by omega
    rcases hcases with rfl | rfl
    all_goals rfl
  dsimp only
  rw [hCurEq]
  rfl

theorem updateOracle_refines_slots {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c ms sg ix pid ms.length)
    (hLen : 2 ≤ ms.length) (nd : ∀ i : Fin ms.length, i.val < 2 → b.nonDup i = true)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.updateOracle) :
    (updateOracleHandler.model (Query.inputs c ms sg ix pid (VerifiedHandler.prefixIndex 2 hLen))
      c.slot).Outcome (fun _ _ => False) ⟨pid, ms, sg⟩ c
      (Contract.succeeded (Core.dispatch ACC_MEM_LO b.sPre))
      (executeChainTxn c pid Core.dispatch ms sg ix).accts :=
  Contract.refines (prog := Core.dispatch) (ix := ix)
    (updateOracle_verified_slots b hLen nd ⟨hIx, hOp⟩).valid

private theorem updateOracle_verified {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) (hLen : 2 ≤ ms.length)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle) :
    let idx := VerifiedHandler.prefixIndex 2 hLen
    let x := Query.inputs c ms sg ix pid idx
    Verified (updateOracleHandler.model x c.slot) (fun _ _ => False) ⟨pid, ms, sg⟩ c S.slots.sPre
      (Core.dispatch ACC_MEM_LO) (dirtyData S.slots [⟨0, Nat.lt_of_lt_of_le (by decide) hLen⟩])
      (updateOracleHandler.toUpdateEv.WrittenEv x c.slot (S.slots.dataPtr 0)
        (SvmStep.state (Core.Kernels.getClockSlot S.slots.sPre))) :=
  updateOracle_verified_slots S.slots hLen (fun i _ => S.nonDup i) hTag

/-- **Direct Refinement:** `updateOracleHandler.model` refines REAL compiled `Percolator.Core.dispatch`
    on any valid serialized Op 4 transaction (`LocalTxSetup`). -/
theorem updateOracle_refines_dispatch :
    RefinesEv IxOp.updateOracle updateOracleHandler Chain.slot := by
  intro c pid ms sg ix hLen _ S hIx hOp
  exact Contract.refines (prog := Core.dispatch) (ix := ix)
    (updateOracle_verified S hLen ⟨hIx, hOp⟩).valid

open LeanSVM.Verify.Query in
private theorem oracle_tail_readback {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p)
    (hv : SpanValid b.mktData Market.size)
    {old : ChainAcct} (hOld : c.accts b.mktKey = some old) :
    (Market.read t b.mktData).markPrice = byteArrayReadU64 ix 1 ∧
    (Market.read t b.mktData).lastOracleSlot = c.slot ∧
    (((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
      (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) →
      (Market.read t b.mktData).premiumEwma = PREM_ZERO) ∧
    (((Market.readBytes old.data).oiLong = 0 ∧ (Market.readBytes old.data).oiShort = 0 ∧
      (Market.readBytes old.data).rawBasisLong = 0 ∧ (Market.readBytes old.data).rawBasisShort = 0) →
      byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) ∧
    ((Market.readBytes old.data).fundingCfg = 0 →
      byteArrayRead ix 9 = 0 ∧ byteArrayReadU64 ix 10 = 0) := by
  obtain ⟨b', hNd', w, _, _, hPost, _⟩ := updateOracle_backward bounds run
  obtain ⟨_, _, _, hRest⟩ := hPost
  cases hRd : updateOracleHandler.read.eval
      (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)) with
  | error _ => simp [hRd] at hRest
  | ok r =>
    rw [hRd] at hRest
    dsimp only at hRest
    cases hCmp : (oracleCompute r c.slot).eval with
    | error e =>
      have hCmp' : (updateOracleHandler.compute r c.slot).eval = .error e := hCmp
      rw [hCmp'] at hRest
      exact hRest.elim
    | ok out =>
      rcases out with ⟨kL', kS', prem'⟩
      have hCmp' : (updateOracleHandler.compute r c.slot).eval = .ok (kL', kS', prem') := hCmp
      rw [hCmp'] at hRest
      have hMem : t.mem = (Contract.writeWords (b'.dataPtr 0) w
          (updateOracleHandler.fields r c.slot (kL', kS', prem')).words).mem := hRest.1
      have hAcctEq : (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).acct 0 = old := by
        have hKey0 : b'.key 0 = b.mktKey := rfl
        change c.acctOrEmpty (b'.key 0) = old
        rw [hKey0]
        simp [Chain.acctOrEmpty, hOld]
      have hDP : b'.dataPtr 0 = b.mktData := rfl
      rw [hDP] at hMem
      have hReadEq : Market.read t b.mktData =
          Market.read (Contract.writeWords b.mktData w
            (updateOracleHandler.fields r c.slot (kL', kS', prem')).words) b.mktData := by
        simp [Market.read, SvmState.readU8, SvmState.readU16, SvmState.readU32, SvmState.readU64,
          readPubkey, hMem]
      svm_query_ok [updateOracleHandler, Query.pure] at hRd
      obtain ⟨_, _, _, hRDef⟩ := hRd
      subst hRDef
      have hIxEq : (Query.inputs c metas signers ix p (VerifiedHandler.prefixIndex 2 b'.hLen)).ix = ix := rfl
      have hFSign : ((byteArrayReadU64 ix 9 &&& 0xFF).toUInt8) = byteArrayRead ix 9 :=
        byteArrayReadU64_and_ff ix 9
      have hWUnfold : Contract.writeWords b.mktData w
          (updateOracleHandler.fields
            ((byteArrayReadU64 ix 1, byteArrayRead ix 9, byteArrayReadU64 ix 10),
              (byteArrayReadU64 old.data Market.lastOracleSlotOff.toNat,
                byteArrayReadU64 old.data Market.markPriceOff.toNat,
                byteArrayReadU64 old.data Market.maxMoveBpsOff.toNat,
                byteArrayReadU64 old.data Market.fundingCfgOff.toNat),
              (byteArrayReadU64 old.data Market.oiLongOff.toNat,
                byteArrayReadU64 old.data Market.oiShortOff.toNat,
                byteArrayReadU64 old.data Market.rawBasisLongOff.toNat,
                byteArrayReadU64 old.data Market.rawBasisShortOff.toNat),
              (byteArrayReadU64 old.data Market.kLongOff.toNat,
                byteArrayReadU64 old.data Market.kShortOff.toNat,
                byteArrayReadU64 old.data Market.premiumEwmaOff.toNat))
            c.slot (kL', kS', prem')).words =
          ((((w.writeU64 (b.mktData + Market.lastOracleSlotOff) c.slot).writeU64
            (b.mktData + Market.markPriceOff) (byteArrayReadU64 ix 1)).writeU64
            (b.mktData + Market.premiumEwmaOff) prem').writeU64
            (b.mktData + Market.kShortOff) kS').writeU64
            (b.mktData + Market.kLongOff) kL' := by
        simp only [updateOracleHandler, LeanSVM.Writes.put, LeanSVM.Writes.nil, Contract.writeWords]
      rw [hAcctEq, hIxEq] at hReadEq
      simp only [show (1 : UInt64).toNat = 1 from rfl, show (9 : UInt64).toNat = 9 from rfl,
        show (10 : UInt64).toNat = 10 from rfl, hFSign] at hReadEq
      let w1 := w.writeU64 (b.mktData + Market.lastOracleSlotOff) c.slot
      let w2 := w1.writeU64 (b.mktData + Market.markPriceOff) (byteArrayReadU64 ix 1)
      let w3 := w2.writeU64 (b.mktData + Market.premiumEwmaOff) prem'
      let w4 := w3.writeU64 (b.mktData + Market.kShortOff) kS'
      let w5 := w4.writeU64 (b.mktData + Market.kLongOff) kL'
      have rKL := (Market.read_after_set_kLong b.mktData kL' w4 w5 hv rfl).1
      have rKS := (Market.read_after_set_kShort b.mktData kS' w3 w4 hv rfl).1
      have rPrem := (Market.read_after_set_premiumEwma b.mktData prem' w2 w3 hv rfl).1
      have rPrice := (Market.read_after_set_markPrice b.mktData (byteArrayReadU64 ix 1) w1 w2 hv rfl).1
      have rSlot := (Market.read_after_set_lastOracleSlot b.mktData c.slot w w1 hv rfl).1
      unfold oracleCompute at hCmp
      rw [hAcctEq, hIxEq] at hCmp
      simp only [show (1 : UInt64).toNat = 1 from rfl, show (9 : UInt64).toNat = 9 from rfl,
        show (10 : UInt64).toNat = 10 from rfl, hFSign] at hCmp
      have hBind : ∀ {α β : Type} {a : Query.Scalar α} {f : α → Query.Scalar β} {res : β},
          (a >>= f).eval = .ok res → ∃ v, a.eval = .ok v ∧ (f v).eval = .ok res := by
        intro α β a f res h
        rw [Query.Scalar.eval_bind] at h
        cases ha : a.eval with
        | error e =>
          rw [ha] at h
          cases h
        | ok v =>
          rw [ha] at h
          exact ⟨v, rfl, h⟩
      have hReq : ∀ {q : Bool} {e : UInt64} {u : Unit},
          (Query.Scalar.require q e).eval = .ok u → q = true := by
        intro q e u h
        change (if q = true then Except.ok () else Except.error e) = Except.ok u at h
        cases hq : q with
        | false => simp [hq] at h
        | true => rfl
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, hS3, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      obtain ⟨_, _, hCmp⟩ := hBind hCmp
      have hPremEq : prem' = oraclePremiumPure
          (byteArrayReadU64 old.data Market.oiLongOff.toNat == 0 &&
            byteArrayReadU64 old.data Market.oiShortOff.toNat == 0 &&
            byteArrayReadU64 old.data Market.rawBasisLongOff.toNat == 0 &&
            byteArrayReadU64 old.data Market.rawBasisShortOff.toNat == 0)
          (byteArrayReadU64 old.data Market.fundingCfgOff.toNat)
          (c.slot - byteArrayReadU64 old.data Market.lastOracleSlotOff.toNat)
          (byteArrayReadU64 old.data Market.premiumEwmaOff.toNat) :=
        ((Prod.mk.inj (Prod.mk.inj (Except.ok.inj hCmp)).2).2).symm
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hReadEq, hWUnfold, rKL, rKS, rPrem, rPrice]
      · rw [hReadEq, hWUnfold, rKL, rKS, rPrem, rPrice, rSlot]
      · intro hEmp
        rw [hReadEq, hWUnfold, rKL, rKS, rPrem, hPremEq]
        simp only [Market.readBytes] at hEmp
        simp [oraclePremiumPure, hEmp.1, hEmp.2.1, hEmp.2.2.1, hEmp.2.2.2]
      · intro hEmp
        simp only [Market.readBytes] at hEmp
        simp only [DslBranch.condScalar, hEmp.1, hEmp.2.1, hEmp.2.2.1, hEmp.2.2.2,
          beq_self_eq_true, Bool.and_true, ↓reduceIte] at hS3
        have hZF := hReq hS3
        simp only [Bool.and_eq_true, beq_iff_eq] at hZF
        exact hZF
      · intro hCfg
        simp only [Market.readBytes] at hCfg
        simp only [DslBranch.condScalar] at hS3
        split at hS3
        · have hZF := hReq hS3
          simp only [Bool.and_eq_true, beq_iff_eq] at hZF
          exact hZF
        · obtain ⟨_, _, hS3⟩ := hBind hS3
          obtain ⟨_, _, hS3⟩ := hBind hS3
          simp only [hCfg, beq_self_eq_true, ↓reduceIte] at hS3
          have hZF := hReq hS3
          simp only [Bool.and_eq_true, beq_iff_eq] at hZF
          exact hZF

theorem updateOracleAuthAndBudget_proved : UpdateOracleAuthAndBudget := by
  refine ⟨updateOracle_refines_dispatch, ?_⟩
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, m0, hm0, hAuth, hSig, hAct, hSlotLt, clkS, _, hPPos, hPMax, hPEq, hBudget⟩, hExtra⟩ :=
    oracle_effect S.bounds hRun
  obtain ⟨hOwn, hSz, hMag, hWrt, hv, hWrites⟩ := hExtra b m0 hm0
  obtain ⟨hMark, hSlot, hPrem, hZeroEmp, hZeroCfg⟩ := oracle_tail_readback S.bounds hRun b hv hm0
  have hExactBudget : oracleUpdateBudget (Market.readBytes m0.data) c.slot ix := by
    unfold oracleUpdateBudget
    dsimp only
    by_cases hEmp :
        (Market.readBytes m0.data).oiLong = 0 ∧ (Market.readBytes m0.data).oiShort = 0 ∧
        (Market.readBytes m0.data).rawBasisLong = 0 ∧ (Market.readBytes m0.data).rawBasisShort = 0
    · exact Or.inl ⟨hEmp, hZeroEmp hEmp⟩
    · rcases hBudget with ⟨hE, _⟩ | ⟨hSignLe, hDistFund, hFundCap⟩
      · exact absurd hE hEmp
      · by_cases hCfg : (Market.readBytes m0.data).fundingCfg = 0
        · exact Or.inr ⟨hEmp, hDistFund, Or.inl ⟨hCfg, hZeroCfg hCfg⟩⟩
        · exact Or.inr ⟨hEmp, hDistFund, Or.inr ⟨hCfg, hSignLe, hFundCap⟩⟩
  have hFit : Market.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := acctFit b.tx hm0 hSz
  have hFrSpan : MemStackOr b.tx.sPre t (inSpan (b.tx.dataPtr 0) Market.size) :=
    hWrites.to_memStackOr.weaken fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv (by decide)
  obtain ⟨hFrame, hUntouched⟩ := frameCommit1_local hLive b.tx ⟨0, by decide⟩ (b.allNonDup 0) hFit hFrSpan
  obtain ⟨m', hm', _, _, _, hRead⟩ := Market.readBytes_commitTx b.tx rfl hFrame (b.allNonDup 0) hm0
    (Nat.le_of_eq hSz.symm) hWrt (hLive _ hWrt _ hm0)
  have hPre : Market.read b.tx.sPre b.mktData = Market.readBytes m0.data :=
    (accountEq b.tx hm0 ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) hFit).symm
  have fitSp : ∀ g ∈ oracleSpans, g.off.toNat + g.size.toNat ≤ Market.size.toNat := by decide
  have r8 := fun off h d => StructMemWrites.readU8_of_disj (off := off) hWrites hv h fitSp d
  have r32 := fun off h d => StructMemWrites.readU32_of_disj (off := off) hWrites hv h fitSp d
  have r64 := fun off h d => StructMemWrites.readU64_of_disj (off := off) hWrites hv h fitSp d
  have rPk := fun off h d => StructMemWrites.readPubkey_of_disj (off := off) hWrites hv h fitSp d
  have hLen : 2 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨mkt, _ | ⟨oracleAuth, rest⟩⟩
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (mkt :: oracleAuth :: rest) sg ix =
        commitTx c (mkt :: oracleAuth :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    have hKeep :
        (Market.read t b.mktData).magic = (Market.read b.tx.sPre b.mktData).magic ∧
        (Market.read t b.mktData).status = (Market.read b.tx.sPre b.mktData).status ∧
        (Market.read t b.mktData).dex = (Market.read b.tx.sPre b.mktData).dex ∧
        (Market.read t b.mktData).oracleAuth = (Market.read b.tx.sPre b.mktData).oracleAuth ∧
        (Market.read t b.mktData).maxStaleness = (Market.read b.tx.sPre b.mktData).maxStaleness ∧
        (Market.read t b.mktData).imBps = (Market.read b.tx.sPre b.mktData).imBps ∧
        (Market.read t b.mktData).mmBps = (Market.read b.tx.sPre b.mktData).mmBps ∧
        (Market.read t b.mktData).liqFeeBps = (Market.read b.tx.sPre b.mktData).liqFeeBps ∧
        (Market.read t b.mktData).tradeFeeBps = (Market.read b.tx.sPre b.mktData).tradeFeeBps ∧
        (Market.read t b.mktData).maxMoveBps = (Market.read b.tx.sPre b.mktData).maxMoveBps ∧
        (Market.read t b.mktData).maxOi = (Market.read b.tx.sPre b.mktData).maxOi ∧
        (Market.read t b.mktData).oiLong = (Market.read b.tx.sPre b.mktData).oiLong ∧
        (Market.read t b.mktData).oiShort = (Market.read b.tx.sPre b.mktData).oiShort ∧
        (Market.read t b.mktData).rawBasisLong = (Market.read b.tx.sPre b.mktData).rawBasisLong ∧
        (Market.read t b.mktData).rawBasisShort = (Market.read b.tx.sPre b.mktData).rawBasisShort ∧
        (Market.read t b.mktData).insurance = (Market.read b.tx.sPre b.mktData).insurance ∧
        (Market.read t b.mktData).buffer = (Market.read b.tx.sPre b.mktData).buffer ∧
        (Market.read t b.mktData).realizedPool = (Market.read b.tx.sPre b.mktData).realizedPool ∧
        (Market.read t b.mktData).activeLegs = (Market.read b.tx.sPre b.mktData).activeLegs ∧
        (Market.read t b.mktData).fundingCfg = (Market.read b.tx.sPre b.mktData).fundingCfg := by
      simp (discharger := decide) only [Market.read, r8, r32, r64, rPk, and_self]
    rw [hPre] at hKeep
    refine ⟨mkt, oracleAuth, rest, m0, m', rfl, hm0, hAuth, hSig, hAct, hSlotLt,
      hPEq ▸ hPPos, hPEq ▸ hPMax, hExactBudget, hm', hRead.symm ▸ hMark, hRead.symm ▸ hSlot,
      fun hE => hRead.symm ▸ hPrem hE,
      hRead.symm ▸ hKeep.1, hRead.symm ▸ hKeep.2.1, hRead.symm ▸ hKeep.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.1, hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRead.symm ▸ hKeep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hUntouched⟩

theorem updateOracleRejectsUnauthorizedOrSameSlot_proved : UpdateOracleRejectsUnauthorizedOrSameSlot := by
  intro c pid mkt oracleAuth rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleUpdateOracle ACC_MEM_LO
      (serializeTx c (mkt :: oracleAuth :: rest) sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨⟨b, m0, hm0, hAuth, hSig, hAct, hSlotLt, _⟩, _⟩ := oracle_effect S.bounds hRun
  have hAcc : c.acctOrEmpty mkt.key = m0 := AgaveAuto.acctOrEmpty_eq_of_lookup hm0
  rw [hAcc] at hBad
  rcases hBad with hNoSg | hBadAuth | hBadSlot | hBadSt
  · exact hNoSg hSig
  · exact hBadAuth hAuth
  · exact Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp hBadSlot) (UInt64.lt_iff_toNat_lt.mp hSlotLt)
  · exact hBadSt hAct

private abbrev oracleChain : Chain := WitnessAuto.mkChain 2 [emptyOracleMktAcct]
private abbrev oracleMs : List TxAccMeta := updateOracleMetas abiWMktKey abiWOwnerKey
private abbrev oracleIx : ByteArray := updateOracleIx 5_000_000 0 0

private theorem oracle_setup (sg : List Pubkey) :
    LocalTxSetup oracleChain oracleMs sg oracleIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem oracle_live : Live oracleChain oracleMs := by
  intro k _ a hA
  unfold oracleChain WitnessAuto.mkChain at hA
  simp only [List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · cases hA

private theorem emptyOracleMkt_props :
    emptyOracleMktAcct.data.size = Market.size.toNat ∧
    (Market.readBytes emptyOracleMktAcct.data).magic = MAGIC_MARKET ∧
    (Market.readBytes emptyOracleMktAcct.data).status = STATUS_ACTIVE ∧
    (Market.readBytes emptyOracleMktAcct.data).oracleAuth = abiWOwnerKey ∧
    (Market.readBytes emptyOracleMktAcct.data).markPrice = 1_000_000 ∧
    (Market.readBytes emptyOracleMktAcct.data).lastOracleSlot = 1 ∧
    (Market.readBytes emptyOracleMktAcct.data).oiLong = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).oiShort = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).rawBasisLong = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).rawBasisShort = 0 ∧
    (Market.readBytes emptyOracleMktAcct.data).kLong = K_ZERO ∧
    (Market.readBytes emptyOracleMktAcct.data).kShort = K_ZERO := by
  decide +kernel

private theorem oracleCompute_empty_ok (a b c : UInt64) :
    (oracleCompute ((5_000_000, 0, 0), (1, 1_000_000, a, b), (0, 0, 0, 0), (K_ZERO, K_ZERO, c)) 2).eval =
      .ok (K_ZERO + 4_000_000 * K_SCALE, K_ZERO - 4_000_000 * K_SCALE, PREM_ZERO) := by
  simp only [oracleCompute, oraclePremiumPure, Query.Scalar.eval_bind, Query.Scalar.require,
    Query.Scalar.add, Query.Scalar.sub, Query.Scalar.pure, DslBranch.condScalar,
    DslArith.checkedMul, DslArith.mulDivCeil, Pure.pure]
  rfl

private theorem op4_updateOracle_empty_fwd {c : Chain} {mkt oracleAuth pid : Pubkey} {ix : ByteArray}
    {m : ChainAcct}
    (S : LocalTxSetup c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid)
    (hTag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.updateOracle)
    (hIxLen : 18 ≤ ix.size) (hP1 : byteArrayReadU64 ix 1 = 5_000_000)
    (hP9 : byteArrayReadU64 ix 9 = 0) (hP10 : byteArrayReadU64 ix 10 = 0)
    (hSlotC : c.slot = 2) (hAcc0 : c.acctOrEmpty mkt = m) (hOwn : m.owner = pid)
    (hLamM : m.lamports ≠ 0) (hSzM : m.data.size = Market.size.toNat)
    (hMagM : (Market.readBytes m.data).magic = MAGIC_MARKET)
    (hStM : (Market.readBytes m.data).status = STATUS_ACTIVE)
    (hAuthM : (Market.readBytes m.data).oracleAuth = oracleAuth)
    (hMarkM : (Market.readBytes m.data).markPrice = 1_000_000)
    (hSlotM : (Market.readBytes m.data).lastOracleSlot = 1)
    (hOiLM : (Market.readBytes m.data).oiLong = 0)
    (hOiSM : (Market.readBytes m.data).oiShort = 0)
    (hRLM : (Market.readBytes m.data).rawBasisLong = 0)
    (hRSM : (Market.readBytes m.data).rawBasisShort = 0)
    (hKLM : (Market.readBytes m.data).kLong = K_ZERO)
    (hKSM : (Market.readBytes m.data).kShort = K_ZERO) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid) = .ok () t := by
  have hLen : 2 ≤ (updateOracleMetas mkt oracleAuth).length := by simp [updateOracleMetas]
  have hRef := updateOracle_refines_dispatch c pid (updateOracleMetas mkt oracleAuth) [oracleAuth] ix
    hLen hLen S hTag.1 hTag.2
  have hEn : (updateOracleHandler.model
      (Query.inputs c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid
        (VerifiedHandler.prefixIndex 2 hLen)) c.slot).Enabled
      (fun _ _ => False) ⟨pid, updateOracleMetas mkt oracleAuth, [oracleAuth]⟩ c.acctOrEmpty := by
    refine (Percolator.Verify.WindDown.updateEv_enabled updateOracle_safe
      (VerifiedHandler.prefixIndex 2 hLen) c.slot).mpr ?_
    have hSzU : UInt64.ofNat m.data.size = Market.size := by
      rw [hSzM]
      rfl
    have hRead : updateOracleHandler.read.eval
        (Query.inputs c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid
          (VerifiedHandler.prefixIndex 2 hLen)) =
        .ok ((5_000_000, 0, 0),
          (1, 1_000_000, byteArrayReadU64 m.data Market.maxMoveBpsOff.toNat,
            byteArrayReadU64 m.data Market.fundingCfgOff.toNat),
          (0, 0, 0, 0),
          (K_ZERO, K_ZERO, byteArrayReadU64 m.data Market.premiumEwmaOff.toNat)) := by
      dsimp only [updateOracleHandler, Bind.bind, Query.bind, Pure.pure, Query.pure,
        Query.check, Query.size, Query.byte, Query.same, Query.arg, Query.word,
        Query.Key.get, Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas, Except.bind]
      simp only [show (1 : UInt64).toNat = 1 from rfl, show (9 : UInt64).toNat = 9 from rfl,
        show (10 : UInt64).toNat = 10 from rfl, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ, hAcc0, hSzU]
      simp only [Market.readBytes] at hStM hAuthM hMarkM hSlotM hOiLM hOiSM hRLM hRSM hKLM hKSM
      simp only [hStM, hAuthM, hMarkM, hSlotM, hOiLM, hOiSM, hRLM, hRSM, hKLM, hKSM,
        hP1, hP9, hP10, beq_self_eq_true, decide_true, ↓reduceIte]
      rfl
    have hCmp : (oracleCompute ((5_000_000, 0, 0),
          (1, 1_000_000, byteArrayReadU64 m.data Market.maxMoveBpsOff.toNat,
            byteArrayReadU64 m.data Market.fundingCfgOff.toNat),
          (0, 0, 0, 0),
          (K_ZERO, K_ZERO, byteArrayReadU64 m.data Market.premiumEwmaOff.toNat)) c.slot).eval =
        .ok (K_ZERO + 4_000_000 * K_SCALE, K_ZERO - 4_000_000 * K_SCALE, PREM_ZERO) := by
      rw [hSlotC]
      exact oracleCompute_empty_ok _ _ _
    have hGuarded : updateOracleHandler.toUpdateEv.read.eval
        (Query.inputs c (updateOracleMetas mkt oracleAuth) [oracleAuth] ix pid
          (VerifiedHandler.prefixIndex 2 hLen)) =
        .ok ((5_000_000, 0, 0),
          (1, 1_000_000, byteArrayReadU64 m.data Market.maxMoveBpsOff.toNat,
            byteArrayReadU64 m.data Market.fundingCfgOff.toNat),
          (0, 0, 0, 0),
          (K_ZERO, K_ZERO, byteArrayReadU64 m.data Market.premiumEwmaOff.toNat)) := by
      refine (VerifiedHandler.guardedRead_eval_ok_iff ..).mpr ⟨?_, ?_, hRead⟩
      · intro q hq
        simp only [updateOracleHandler, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
          · intro _
            simp [Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas, metaIsWritable]
          · intro hF
            simp [marketSpec] at hF
          · simpa [marketSpec, Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas,
              hAcc0] using hOwn
          · intro _
            simp [marketSpec, Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas,
              hAcc0, hSzU]
          · intro _ _ hM
            simp [marketSpec] at hM
          · intro off val hT
            simp only [marketSpec, Option.some.injEq, Prod.mk.injEq] at hT
            rcases hT with ⟨rfl, rfl⟩
            simpa [Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas, hAcc0,
              Market.readBytes] using hMagM
          · intro _
            simpa [Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas, hAcc0] using hLamM
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
          · intro hF
            simp [signerSpec] at hF
          · intro _
            simp [Query.inputs, VerifiedHandler.prefixIndex, updateOracleMetas]
          · trivial
          · intro hGt
            simp [signerSpec] at hGt
          · intro _ _ hM
            simp [signerSpec] at hM
          · intro _ _ hT
            simp [signerSpec] at hT
          · intro hL
            simp [signerSpec, VerifiedHandler.OwnerReq.needsLamports] at hL
      · intro q hq
        simp [updateOracleHandler] at hq
    exact ⟨_, _, (updateOracleHandler.toUpdateEv.eval_ok_iff ..).mpr
      ⟨hIxLen, _, hGuarded, _, hCmp, rfl, rfl⟩⟩
  exact coreOk_true_iff.mp (hRef.1.mpr hEn)

private theorem oracle_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx oracleChain oracleMs [abiWOwnerKey] oracleIx abiVaultPid) = .ok () t := by
  obtain ⟨hSzM, hMagM, hStM, hAuthM, hMarkM, hSlotM, hOiLM, hOiSM, hRLM, hRSM, hKLM, hKSM⟩ :=
    emptyOracleMkt_props
  exact op4_updateOracle_empty_fwd (oracle_setup [abiWOwnerKey]) ⟨by decide, by decide⟩
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    rfl (by decide +kernel) (by decide +kernel)
    hSzM hMagM hStM hAuthM hMarkM hSlotM hOiLM hOiSM hRLM hRSM hKLM hKSM

theorem updateOracleAuthAndBudgetNV_proved : UpdateOracleAuthAndBudgetNV := by
  obtain ⟨t, hDisp⟩ := oracle_dispatch_ok
  have hOk : coreOk oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨mkt, auth, rest, m0, m', hMs, hm0, _, _, _, _, _, _, _, hm',
    hMark, hSlot, hPrem, _⟩ :=
    updateOracleAuthAndBudget_proved.2 oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx
      (oracle_setup [abiWOwnerKey]) oracle_live (by decide) (by decide) hOk
  simp only [oracleMs, updateOracleMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl⟩ := hMs
  have hM0Eq : m0 = emptyOracleMktAcct := Option.some.inj (hm0.symm.trans rfl)
  subst hM0Eq
  have hPRead : byteArrayReadU64 oracleIx 1 = 5_000_000 := by decide +kernel
  obtain ⟨_, _, _, _, hMarkM, _, hOiLM, hOiSM, hRLM, hRSM, _, _⟩ := emptyOracleMkt_props
  exact ⟨oracleChain, abiVaultPid, abiWMktKey, abiWOwnerKey, emptyOracleMktAcct, m', 5_000_000,
    oracle_setup [abiWOwnerKey], oracle_live, by decide, by decide, hm0,
    hOiLM, hOiSM, hMarkM ▸ (by decide), hOk, hm', hPRead ▸ hMark, hSlot,
    hPrem ⟨hOiLM, hOiSM, hRLM, hRSM⟩⟩

theorem updateOracleRejectsUnauthorizedOrSameSlotNV_proved :
    UpdateOracleRejectsUnauthorizedOrSameSlotNV := by
  have hS := oracle_setup []
  obtain ⟨hFail, hKeep⟩ := updateOracleRejectsUnauthorizedOrSameSlot_proved oracleChain abiVaultPid
    ⟨abiWMktKey, true⟩ ⟨abiWOwnerKey, false⟩ [] [] oracleIx hS (by decide) (by decide)
    (Or.inl (by simp))
  obtain ⟨t, hDisp⟩ := oracle_dispatch_ok
  have hOk : coreOk oracleChain abiVaultPid oracleMs [abiWOwnerKey] oracleIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨oracleChain, abiVaultPid, abiWMktKey, abiWOwnerKey, emptyOracleMktAcct, 5_000_000,
    hS, by decide, by decide, rfl, emptyOracleMkt_props.2.2.2.1, hFail, hKeep, hOk⟩

/-! ### 4. Op 2 (`IxOp.createMarket`) Promises & Non-Vacuity Witnesses -/

theorem createMarketInitAndDexId_proved : CreateMarketInitAndDexId := by
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleCreateMarket ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, d0, m0, hd0, hm0, isDex, szM, uninit, wd, wm, frame, dexR, nextInc, vm, mktF⟩ :=
    createMarket_effect S.bounds hRun
  obtain ⟨_, _, _, _, _, _, hParse, hRules⟩ :=
    createMarket_birth _ _ _ (by decide : 400 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) hRun
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound S.bounds hParse
  obtain ⟨hAdlShort, hFronted, _⟩ := hRules vm
  simp only [mktFields, Prod.mk.injEq] at mktF
  have hdFit : Dex.size.toNat ≤ (b.tx.acct ⟨0, by decide⟩).data.size := acctFit b.tx hd0 isDex.2.1
  have hmFit : Market.size.toNat ≤ (b.tx.acct ⟨1, by decide⟩).data.size := acctFit b.tx hm0 szM
  obtain ⟨hDirty, hUntouched⟩ := frameCommit2_local hLive b.tx ⟨0, by decide⟩ ⟨1, by decide⟩
    (b.allNonDup 0) (b.allNonDup 1) hdFit hmFit frame
  obtain ⟨d', hd', _, _, _, hdRead⟩ := Dex.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 0) hd0
    (Nat.le_of_eq isDex.2.1.symm) wd (hLive _ wd _ hd0)
  obtain ⟨m', hm', hmOwn, hmSz, _, hmRead⟩ := Market.readBytes_commitTx b.tx rfl hDirty (b.allNonDup 1) hm0
    (Nat.le_of_eq szM.symm) wm (hLive _ wm _ hm0)
  have hDexEq : Dex.readBytes d'.data =
      { Dex.readBytes d0.data with nextMarketId := (Dex.readBytes d0.data).nextMarketId + 1 } :=
    hdRead.trans dexR
  have hMOwnPid : m0.owner = pid := by
    rw [Percolator.Verify.CreateMarketDslSpec.handleCreateMarket_eq] at hRun
    obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b2, rfl, rfl, rfl, rfl, rfl, rfl⟩, hRun2⟩ :=
      via hRun (Lifecycle.CreateMarketAccs.unpack_sound S.bounds)
    dsimp only at hRun2
    obtain ⟨⟨⟩, _, hVal, _⟩ := (bind_ok_iff ..).mp hRun2
    have hSpPre : b2.tx.sPre.stackSp = STACK_MEM_HI := rfl
    obtain ⟨_, _, _, _, _, _, hMktOwn, hMktSz, hMktMag, _⟩ :=
      Percolator.Verify.CreateMarketDslSpec.createMarketValidate_spec (b2.tx.slotPtr 0) (b2.tx.slotPtr 1)
        (b2.tx.slotPtr 2) (b2.tx.slotPtr 3) b2.tx.ixSlice b2.tx.progIdPtr b2.tx.sPre _
        (hSpPre.symm ▸ by decide : 8 ≤ b2.tx.sPre.stackSp.toNat)
        (hSpPre.symm ▸ Nat.le_refl _ : b2.tx.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) hVal
    rw [u64_add_0] at hMktMag
    obtain ⟨aM', hM', hMOwn, _, _, _⟩ := b2.tx.unpack_owned_magic_slot_of_agree
      (s := b2.tx.sPre) (b2.allNonDup 1) (by decide) (fun _ _ => rfl)
      (hMktOwn.trans b2.tx.lift_progId) hMktSz hMktMag
    cases Option.some.inj (hm0.symm.trans hM')
    exact hMOwn
  have hLen : 4 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨dex, _ | ⟨mkt, _ | ⟨mint, _ | ⟨oracleAuth, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (dex :: mkt :: mint :: oracleAuth :: rest) sg ix =
        commitTx c (dex :: mkt :: mint :: oracleAuth :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    refine ⟨dex, mkt, mint, oracleAuth, rest, d0, m0, d', m', rfl, hd0, hm0, szM, uninit,
      hd', hDexEq, hdRead ▸ nextInc, ?_, hm', hmOwn.trans hMOwnPid,
      hmSz.trans szM, hmRead ▸ mktF.1, hmRead ▸ mktF.2.1, hmRead ▸ mktF.2.2.1,
      hmRead ▸ hAdlShort, hmRead ▸ mktF.2.2.2, hmRead ▸ hFronted, hUntouched⟩
    intro hSol
    rw [hDexEq]
    exact hSol

theorem createMarketRejectsBadParams_proved : CreateMarketRejectsBadParams := by
  intro c pid dex mkt mint oracleAuth rest sg ix
  dsimp only
  intro S hPos hOp hBad
  apply reject_of_no_ok
  intro t hDisp
  have hRun : handleCreateMarket ACC_MEM_LO
      (serializeTx c (dex :: mkt :: mint :: oracleAuth :: rest) sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  rcases hBad with hShort | hInit
  · rw [Percolator.Verify.CreateMarketDslSpec.handleCreateMarket_eq] at hRun
    obtain ⟨⟨_, _, _, _, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩, hRun⟩ :=
      via hRun (Lifecycle.CreateMarketAccs.unpack_sound S.bounds)
    dsimp only at hRun
    obtain ⟨⟨⟩, _, hVal, _⟩ := (bind_ok_iff ..).mp hRun
    have hSpPre : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
    obtain ⟨hLen, _⟩ :=
      Percolator.Verify.CreateMarketDslSpec.createMarketValidate_spec (b.tx.slotPtr 0) (b.tx.slotPtr 1)
        (b.tx.slotPtr 2) (b.tx.slotPtr 3) b.tx.ixSlice b.tx.progIdPtr b.tx.sPre _
        (hSpPre.symm ▸ by decide : 8 ≤ b.tx.sPre.stackSp.toNat)
        (hSpPre.symm ▸ Nat.le_refl _ : b.tx.sPre.stackSp.toNat ≤ STACK_MEM_HI.toNat) hVal
    have hGe : 81 ≤ ix.size := Nat.le_trans (UInt64.le_iff_toNat_le.mp hLen) (Nat.mod_le ..)
    omega
  · obtain ⟨b, _, m0, _, hm0, _, _, hUninit, _⟩ := createMarket_effect S.bounds hRun
    have hAcc : c.acctOrEmpty mkt.key = m0 := AgaveAuto.acctOrEmpty_eq_of_lookup hm0
    rw [hAcc] at hInit
    exact hInit hUninit

private abbrev cmAccts : List ChainAcct := [openDexAcct, freshMktAcct, abiMintAcct]
private abbrev cmChain : Chain := WitnessAuto.mkChain 10 cmAccts
private abbrev cmMs : List TxAccMeta := createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey

private theorem cm_setup (ix : ByteArray) (hIx : ix.size ≤ PACKET_DATA_SIZE) :
    LocalTxSetup cmChain cmMs [] ix abiVaultPid :=
  ⟨by decide +kernel, by decide, hIx, by decide +kernel⟩

private theorem cm_live : Live cmChain cmMs := by
  intro k _ a hA
  unfold cmChain WitnessAuto.mkChain at hA
  simp only [cmAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · split at hA
      · cases hA
        decide
      · cases hA

private theorem freshMkt_magic0 : byteArrayReadU32 freshMktAcct.data 0 = 0 :=
  byteArrayReadU32_replicate_zero Market.size.toNat 0

private theorem dispatch_createMarket_eq {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.createMarket) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) =
      handleCreateMarket ACC_MEM_LO (serializeTx c ms sg ix pid) := by
  erw [dispatch_route S hPos, hOp]
  rfl

private theorem cm_handle_ok :
    Contract.succeeded (handleCreateMarket ACC_MEM_LO
      (serializeTx cmChain cmMs [] validCreateMarketIx abiVaultPid)) = true := by
  decide +kernel

private theorem cm_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx cmChain cmMs [] validCreateMarketIx abiVaultPid) = .ok () t := by
  have hOk : coreOk cmChain abiVaultPid cmMs [] validCreateMarketIx = true := by
    have hEq := dispatch_createMarket_eq (cm_setup validCreateMarketIx (by decide)) (by decide) (by decide)
    unfold coreOk
    rw [hEq]
    exact cm_handle_ok
  exact coreOk_true_iff.mp hOk

theorem createMarketInitAndDexIdNV_proved : CreateMarketInitAndDexIdNV := by
  obtain ⟨t, hDisp⟩ := cm_dispatch_ok
  have hOk : coreOk cmChain abiVaultPid cmMs [] validCreateMarketIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  obtain ⟨dex, mkt, mint, auth, rest, d0, m0, d', m', hMs, hd0, hm0, _, hUninit,
    hd', hdRead, _, _, hm', _, _, hMag, hSt, _⟩ :=
    createMarketInitAndDexId_proved cmChain abiVaultPid cmMs [] validCreateMarketIx
      (cm_setup validCreateMarketIx (by decide)) cm_live (by decide) (by decide) hOk
  simp only [cmMs, createMarketMetas, List.cons.injEq] at hMs
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hMs
  exact ⟨cmChain, abiVaultPid, abiDexKey, abiWMktKey, abiWMintKey, abiWOwnerKey,
    d0, m0, d', m', validCreateMarketIx,
    cm_setup validCreateMarketIx (by decide), cm_live, by decide, by decide,
    hd0, hm0, hUninit, hOk, hd', hm', by rw [hdRead], hMag, hSt⟩

theorem createMarketRejectsBadParamsNV_proved : CreateMarketRejectsBadParamsNV := by
  have hS := cm_setup ⟨#[IxOp.createMarket]⟩ (by decide)
  obtain ⟨hFail, hKeep⟩ := createMarketRejectsBadParams_proved cmChain abiVaultPid
    ⟨abiDexKey, true⟩ ⟨abiWMktKey, true⟩ ⟨abiWMintKey, false⟩ ⟨abiWOwnerKey, false⟩ [] []
    ⟨#[IxOp.createMarket]⟩ hS (by decide) (by decide) (Or.inl (by decide))
  obtain ⟨t, hDisp⟩ := cm_dispatch_ok
  have hOk : coreOk cmChain abiVaultPid cmMs [] validCreateMarketIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨cmChain, abiVaultPid, abiDexKey, abiWMktKey, abiWMintKey, abiWOwnerKey,
    openDexAcct, freshMktAcct, validCreateMarketIx,
    hS, by decide, by decide, rfl, rfl, freshMkt_magic0, hFail, hKeep, hOk⟩

/-! ### 5. Op 19 (`IxOp.closeAccount`) Promises & Non-Vacuity Witnesses -/

private theorem closeAccount_full_guards {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {p : Pubkey} {t : SvmState} (S : LocalTxSetup c metas signers ix p)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = IxOp.closeAccount)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t)
    (b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p) :
    let oldData := (c.acctOrEmpty b.accKey).data
    let p0 := PortfolioHeader.readBytes oldData
    let m0 := Market.readBytes oldData
    ((p0.magic = MAGIC_PORTFOLIO ∧ p0.owner = b.authorityKey ∧
        p0.capital = 0 ∧ p0.totalLockedMm = 0 ∧ p0.totalMm = 0 ∧ p0.totalIm = 0 ∧
        ∀ j : Nat, j < MAX_LEGS.toNat →
          (legAt oldData j).active = 0 ∧ (legAt oldData j).side = SIDE_FLAT) ∨
      (m0.magic = MAGIC_MARKET ∧ m0.status = STATUS_RESOLVED ∧
        m0.oiLong = 0 ∧ m0.oiShort = 0 ∧ m0.rawBasisLong = 0 ∧ m0.rawBasisShort = 0 ∧
        m0.insurance = 0 ∧ m0.insFronted = 0 ∧ m0.buffer = 0 ∧ m0.realizedPool = 0 ∧
        m0.rewardAccrued = 0 ∧ m0.activeLegs = 0 ∧ m0.totalPosPnl = 0)) := by
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t := by
    erw [dispatch_route S hPos, hOp]
    exact run
  exact closeAccount_dispatch_guards S b.tx.hLen hPos hOp hDisp

theorem closeAccountAuthAndRentReturn_proved : CloseAccountAuthAndRentReturn := by
  refine ⟨closeAccount_refines_dispatch, ?_⟩
  intro c pid ms sg ix S hLive hPos hOp hOk
  obtain ⟨t, hDisp⟩ := coreOk_true_iff.mp hOk
  have hRun : handleCloseAccount ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () t := by
    erw [dispatch_route S hPos, hOp] at hDisp
    exact hDisp
  obtain ⟨b, hSig, hNe, _, wi, wj, _, _, _, _, _, tail⟩ := closeAccount_effect S.bounds hRun
  have hGuards := closeAccount_full_guards S hPos hOp hRun b
  obtain ⟨hClosed, hFr⟩ := closeTail b.tx b.acc_nonDup b.dest_canon_nonDup
    (fun eq => hNe ((congrArg b.tx.key eq).trans b.dest_canon_key)) wi wj b.dest_canon_key tail
  have hFrame : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, b.destCanon.val]) := by
    refine hFr.weaken ?_
    rintro x (⟨i, hMem, nd, hHit⟩ | hHit)
    · exact ⟨i, by simp [List.mem_singleton.mp hMem], nd, hHit⟩
    · exact ⟨b.destCanon, by simp, b.dest_canon_nonDup, lamports_inSlotFull b.dest_canon_nonDup hHit⟩
  have hUntouched : ∀ key, key ≠ b.accKey → key ≠ b.destKey →
      (c.accts key = none → metaIsWritable ms key = false) →
      (commitTx c ms sg t).accts key = c.accts key := by
    intro key hni hnj hnew
    exact b.tx.commitTx_untouched_of_memStackOr rfl hFrame
      (fun i _ he hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h0 | h1
        · exact hni (he.symm.trans (congrArg b.tx.key (Fin.ext h0)))
        · exact hnj (he.symm.trans ((congrArg b.tx.key (Fin.ext h1)).trans b.dest_canon_key)))
      hnew (hLive key)
  have hLen : 3 ≤ ms.length := b.tx.hLen
  rcases ms with _ | ⟨acc, _ | ⟨authority, _ | ⟨dest, rest⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · have hRc : runCore c pid (acc :: authority :: dest :: rest) sg ix =
        commitTx c (acc :: authority :: dest :: rest) sg t := runCore_of_ok hDisp
    rw [hRc]
    exact ⟨acc, authority, dest, rest, rfl, hSig, hNe, hGuards, hClosed.1, hClosed.2, hUntouched⟩

theorem closeAccountRejectsUnauthorizedOrNonEmpty_proved : CloseAccountRejectsUnauthorizedOrNonEmpty := by
  refine ⟨?_, ?_⟩
  · intro c pid acc authority dest rest sg ix
    dsimp only
    intro S hPos hOp hBad
    apply reject_of_no_ok
    intro t hDisp
    have hRun : handleCloseAccount ACC_MEM_LO
        (serializeTx c (acc :: authority :: dest :: rest) sg ix pid) = .ok () t := by
      erw [dispatch_route S hPos, hOp] at hDisp
      exact hDisp
    obtain ⟨b, hSig, _, _⟩ := closeAccount_effect S.bounds hRun
    have hGuards := closeAccount_full_guards S hPos hOp hRun b
    have hEqMag : (PortfolioHeader.readBytes (c.acctOrEmpty acc.key).data).magic =
        (Market.readBytes (c.acctOrEmpty acc.key).data).magic := rfl
    rcases hBad with hNoSg | ⟨hPMag, hPBad⟩ | ⟨hMMag, hMBad⟩
    · exact hNoSg hSig
    · rcases hGuards with ⟨_, hOwn, hCap, _⟩ | ⟨hM, _⟩
      · rcases hPBad with hOwnNe | hCapNe
        · exact hOwnNe hOwn
        · exact hCapNe hCap
      · exact absurd (hPMag.symm.trans (hEqMag.trans hM)) (by decide)
    · rcases hGuards with ⟨hP, _⟩ | ⟨_, hSt, _⟩
      · exact absurd (hMMag.symm.trans (hEqMag.symm.trans hP)) (by decide)
      · exact hMBad hSt
  · intro c pid acc authority dest rest sg ix
    dsimp only
    intro hBounds _ hOp hEq
    apply reject_of_no_ok
    intro t hDisp
    obtain ⟨o, hCode, hH⟩ := Percolator.Verify.TypedChainComposition.routeOK hBounds hDisp
    have hEqO : o = .closeAccount := by
      cases o
      all_goals try rfl
      all_goals exact absurd (hCode.symm.trans hOp) (by decide)
    subst hEqO
    have hRun : handleCloseAccount ACC_MEM_LO
        (serializeTx c (acc :: authority :: dest :: rest) sg ix pid) = .ok () t := hH
    obtain ⟨_, _, hNe, _⟩ := closeAccount_effect hBounds hRun
    exact hNe hEq

private abbrev closeAccts : List ChainAcct := [emptyClosePflAcct, closeDestAcct]
private abbrev closeChain : Chain := WitnessAuto.mkChain 1 closeAccts
private abbrev closeMs : List TxAccMeta := closeAccountMetas abiWPflKey abiWOwnerKey abiWDestKey

private theorem close_setup (sg : List Pubkey) :
    LocalTxSetup closeChain closeMs sg closeAccountIx abiVaultPid :=
  ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩

private theorem close_live : Live closeChain closeMs := by
  intro k _ a hA
  unfold closeChain WitnessAuto.mkChain at hA
  simp only [closeAccts, List.find?_cons, List.find?_nil] at hA
  split at hA
  · cases hA
    decide
  · split at hA
    · cases hA
      decide
    · cases hA

private theorem closePfl_props :
    emptyClosePflAcct.data.size = PflOff.size.toNat ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).owner = abiWOwnerKey ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).capital = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalLockedMm = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalMm = 0 ∧
    (PortfolioHeader.readBytes emptyClosePflAcct.data).totalIm = 0 ∧
    ∀ j < 8, (portfolioLayout.readSlotBytes emptyClosePflAcct.data j).active = 0 ∧
      (portfolioLayout.readSlotBytes emptyClosePflAcct.data j).side = SIDE_FLAT := by
  decide +kernel

private theorem close_dispatch_ok :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx closeChain closeMs [abiWOwnerKey] closeAccountIx abiVaultPid) = .ok () t ∧
      CloseCommit closeChain (commitTx closeChain closeMs [abiWOwnerKey] t) abiWPflKey abiWDestKey := by
  obtain ⟨sz, mag, own, cap, lock, mm, im, flat⟩ := closePfl_props
  obtain ⟨t, hRun, _, hCommit⟩ := op19_closeAccount_constructive (P := witPolicy)
    (c := closeChain) (pfl := abiWPflKey) (owner := abiWOwnerKey) (dest := abiWDestKey)
    (ix := closeAccountIx) (pid := abiVaultPid) (a := emptyClosePflAcct)
    (close_setup [abiWOwnerKey]) (fun _ _ => ⟨trivial, id⟩) ⟨by decide, by decide⟩
    rfl rfl (by decide +kernel) sz mag own cap lock mm im flat (by decide +kernel)
  exact ⟨t, hRun, hCommit⟩

theorem closeAccountAuthAndRentReturnNV_proved : CloseAccountAuthAndRentReturnNV := by
  obtain ⟨t, hDisp, hCommit⟩ := close_dispatch_ok
  have hOk : coreOk closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  have hRc : runCore closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx =
      commitTx closeChain closeMs [abiWOwnerKey] t := runCore_of_ok hDisp
  have hp0 : closeChain.accts abiWPflKey = some emptyClosePflAcct := rfl
  have hd0 : closeChain.accts abiWDestKey = some closeDestAcct := rfl
  have hPos : 0 < (closeChain.acctOrEmpty abiWPflKey).lamports.toNat +
      (closeChain.acctOrEmpty abiWDestKey).lamports.toNat := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hp0, AgaveAuto.acctOrEmpty_eq_of_lookup hd0]
    decide
  obtain ⟨d', hd', hdLam⟩ := hCommit.dest hPos
  rw [AgaveAuto.acctOrEmpty_eq_of_lookup hp0, AgaveAuto.acctOrEmpty_eq_of_lookup hd0] at hdLam
  exact ⟨closeChain, abiVaultPid, abiWPflKey, abiWOwnerKey, abiWDestKey,
    emptyClosePflAcct, closeDestAcct, d',
    close_setup [abiWOwnerKey], close_live, by decide, by decide,
    hp0, hd0, by decide, hOk, hRc ▸ hCommit.1, hRc ▸ hd', hdLam⟩

private theorem closeAlias_bounds :
    AgaveTxBounds closeChain (closeAccountMetas abiWPflKey abiWOwnerKey abiWPflKey)
      [abiWOwnerKey] closeAccountIx := by
  unfold AgaveTxBounds
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro m hm
  simp only [closeAccountMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals decide +kernel

theorem closeAccountRejectsUnauthorizedOrNonEmptyNV_proved :
    CloseAccountRejectsUnauthorizedOrNonEmptyNV := by
  have hS := close_setup []
  obtain ⟨hFail, hKeep⟩ := closeAccountRejectsUnauthorizedOrNonEmpty_proved.1 closeChain abiVaultPid
    ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWDestKey, true⟩ [] [] closeAccountIx
    hS (by decide) (by decide) (Or.inl (by simp))
  obtain ⟨hFailA, hKeepA⟩ := closeAccountRejectsUnauthorizedOrNonEmpty_proved.2 closeChain abiVaultPid
    ⟨abiWPflKey, true⟩ ⟨abiWOwnerKey, false⟩ ⟨abiWPflKey, true⟩ [] [abiWOwnerKey] closeAccountIx
    closeAlias_bounds (by decide) (by decide) rfl
  obtain ⟨t, hDisp, _⟩ := close_dispatch_ok
  have hOk : coreOk closeChain abiVaultPid closeMs [abiWOwnerKey] closeAccountIx = true :=
    coreOk_true_iff.mpr ⟨t, hDisp⟩
  exact ⟨closeChain, abiVaultPid, abiWPflKey, abiWOwnerKey, abiWDestKey, emptyClosePflAcct,
    hS, closeAlias_bounds, by decide, by decide, rfl, closePfl_props.2.2.1,
    hFail, hKeep, hFailA, hKeepA, hOk⟩

/-! ### 6. Master Slice-1 Bundle -/

theorem adminAndOracle_complete : AdminAndOraclePromises :=
  ⟨initDexGenesisAndVault_proved, initDexRejectsAlreadyInitOrUnsigned_proved,
   updateOracleAuthAndBudget_proved, updateOracleRejectsUnauthorizedOrSameSlot_proved,
   createMarketInitAndDexId_proved, createMarketRejectsBadParams_proved,
   closeAccountAuthAndRentReturn_proved, closeAccountRejectsUnauthorizedOrNonEmpty_proved,
   initDexGenesisAndVaultNV_proved, initDexRejectsAlreadyInitOrUnsignedNV_proved,
   updateOracleAuthAndBudgetNV_proved, updateOracleRejectsUnauthorizedOrSameSlotNV_proved,
   createMarketInitAndDexIdNV_proved, createMarketRejectsBadParamsNV_proved,
   closeAccountAuthAndRentReturnNV_proved, closeAccountRejectsUnauthorizedOrNonEmptyNV_proved⟩

end Percolator.Core.Proofs
