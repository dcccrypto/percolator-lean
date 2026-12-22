import Percolator.Verify.PromiseCoreCompiledBridge

/-!
# Op 0 (`InitDex`) native accounting discharge (`percolator-lean#229`)

Discharges `NativeAccounting c (commitTx c ms sg post)` for passing classic-SPL Op 0 (`InitDex`)
runs under `defaultCpiHandler`:
* `initDex_accounting_default`: holds unconditionally for non-native collateral mints
  (`slotKey ms 2 ≠ nativeMintPubkey`, where `splIsNative = 0`), and for wrapped-SOL native mints
  whenever `0 < rentExemptMinBalance c.rent 165 < 2 ^ 64` (via the `.inr` native-reserve branch).
* `initDex_accounting_nonNative`: clean specialization for non-native collateral mints (zero rent
  premise).
-/

set_option autoImplicit false

namespace Percolator.Verify.LedgerTraceInitDexAccounting

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.ExitViewAuto
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.PeelFrameAuto
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedToken2022Guard Percolator.Verify.AbstractSimpleSpecs
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey slotKey_eq)

private def RentPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r s', m s = .ok r s' → s'.rent = s.rent

private theorem sysInvokeSignedC_rent (a b c d e : UInt64) :
    RentPres (sysInvokeSignedC a b c d e) := by
  intro s rc s' h
  unfold sysInvokeSignedC at h
  by_cases h0 : (a == 0 || (c != 0 && b == 0) || c > 255) = true
  · simp -zeta only [h0, ↓reduceIte] at h
    cases h
  · simp -zeta only [h0, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                rfl

private theorem RentPres.of_pm {α : Type} {m : SolanaM α} (hp : SvmMetaPres m) : RentPres m :=
  fun s r s' h => (hp s r s' h).2.2.2.2.2.1

private theorem RentPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : RentPres m) (hf : ∀ a, RentPres (f a)) : RentPres (m >>= f) := by
  intro s r s' h
  obtain ⟨a, sm, h1, h2⟩ := (bind_ok_iff ..).mp h
  exact (hf a sm r s' h2).trans (hm s a sm h1)

private theorem rent_writeMeta (p a : UInt64) (w s : UInt8) :
    RentPres (CPI.writeMeta p a w s) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)) fun _ =>
      RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)

private theorem rent_writeAccountInfo (p a : UInt64) :
    RentPres (CPI.writeAccountInfo p a) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.dlen _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU8 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU8 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU8 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)) fun _ =>
      RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)

private theorem rent_writeInstruction (p a b c d e : UInt64) :
    RentPres (CPI.writeInstruction p a b c d e) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
      RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)

private theorem rent_writePdaSigner3 (sbuf : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    RentPres (CPI.writePdaSigner3 sbuf tagU32 keySeedPtr bump) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU32 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU8 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
      RentPres.of_pm (SvmMetaPres.pure _)

private theorem rent_pubkeyCopy (dst src : Ptr) : RentPres (pubkeyCopy dst src) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU64 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawStoreU64 _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU64 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawStoreU64 _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU64 _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawStoreU64 _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.rawLoadU64 _)) fun _ =>
      RentPres.of_pm (SvmMetaPres.rawStoreU64 _ _)

private theorem rent_systemTransfer (a b c d : UInt64) :
    RentPres (CPI.systemTransfer a b c d) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.stackAlloc _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU32 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (rent_writeMeta _ _ _ _) fun _ =>
    RentPres.bind (rent_writeMeta _ _ _ _) fun _ =>
    RentPres.bind (rent_writeAccountInfo _ _) fun _ =>
    RentPres.bind (rent_writeAccountInfo _ _) fun _ =>
    RentPres.bind (rent_writeInstruction _ _ _ _ _ _) fun _ =>
    RentPres.bind (sysInvokeSignedC_rent _ _ _ _ _) fun _ =>
      RentPres.of_pm (SvmMetaPres.require _ _)

private theorem rent_systemAllocateSigned (a b c : UInt64) (d : UInt32) (e : UInt64) (f : UInt8) :
    RentPres (CPI.systemAllocateSigned a b c d e f) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.stackAlloc _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU32 _ _ _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU64 _ _ _)) fun _ =>
    RentPres.bind (rent_writeMeta _ _ _ _) fun _ =>
    RentPres.bind (rent_writeAccountInfo _ _) fun _ =>
    RentPres.bind (rent_writeInstruction _ _ _ _ _ _) fun _ =>
    RentPres.bind (rent_writePdaSigner3 _ _ _ _) fun _ =>
    RentPres.bind (sysInvokeSignedC_rent _ _ _ _ _) fun _ =>
      RentPres.of_pm (SvmMetaPres.require _ _)

private theorem rent_systemAssignSigned (a b c : UInt64) (d : UInt32) (e : UInt64) (f : UInt8) :
    RentPres (CPI.systemAssignSigned a b c d e f) :=
  RentPres.bind (RentPres.of_pm (SvmMetaPres.stackAlloc _)) fun _ =>
    RentPres.bind (RentPres.of_pm (SvmMetaPres.storeU32 _ _ _)) fun _ =>
    RentPres.bind (rent_pubkeyCopy _ _) fun _ =>
    RentPres.bind (rent_writeMeta _ _ _ _) fun _ =>
    RentPres.bind (rent_writeAccountInfo _ _) fun _ =>
    RentPres.bind (rent_writeInstruction _ _ _ _ _ _) fun _ =>
    RentPres.bind (rent_writePdaSigner3 _ _ _ _) fun _ =>
    RentPres.bind (sysInvokeSignedC_rent _ _ _ _ _) fun _ =>
      RentPres.of_pm (SvmMetaPres.require _ _)

private theorem initDex_vault_native_fields {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post)
    (b : Lifecycle.InitDexAccs.Bundle c ms sg ix pid) :
    (b.mintKey ≠ nativeMintPubkey → post.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) = 0) ∧
    (b.mintKey = nativeMintPubkey →
      rentExemptMinBalance c.rent 165 ≤ (post.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset)).toNat ∧
      post.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) = 1 ∧
      post.readU64 (AccountView.dataPtr (b.tx.slotPtr 3) + 113) =
        UInt64.ofNat (rentExemptMinBalance c.rent 165) ∧
      splBalance post (b.tx.slotPtr 3) =
        post.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) -
          UInt64.ofNat (rentExemptMinBalance c.rent 165)) := by
  rw [InitDexDslSpec.handleInitDex_eq] at run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound bounds unpack
  change (b'.mintKey ≠ nativeMintPubkey → _) ∧ (b'.mintKey = nativeMintPubkey → _)
  have nd := b'.allNonDup
  obtain ⟨⟨⟩, sChk, hChk, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hSChk, _, _, hDexOwn, hDexSz, hDexMag, _, _, _, hTokId, hSysId, _, _⟩ :=
    InitDexDslSpec.initDexCheck_spec _ _ _ _ _ _ _ _ _ _ hChk
  rw [hSChk] at run
  rw [u64_add_0] at hDexMag
  obtain ⟨old, hOld, _, size, _, hv⟩ := b'.tx.unpack_owned_magic_slot_of_agree
    (s := b'.tx.sPre) (nd 0) (by decide) (fun _ _ => rfl) (hDexOwn.trans b'.tx.lift_progId) hDexSz hDexMag
  obtain ⟨vb, s1, hVb, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hVb
  rw [← hVb.1, ← hVb.2] at run
  obtain ⟨dec, s2, hDec, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hDec
  rw [← hDec.1, ← hDec.2] at run
  obtain ⟨frz, s3, hFrz, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU8, rawLoadU8, SvmStep.ok.injEq] at hFrz
  rw [← hFrz.1, ← hFrz.2] at run
  obtain ⟨rent, s4, hRent, run⟩ := (bind_ok_iff ..).mp run
  simp only [loadU64, rawLoadU64, SvmStep.ok.injEq] at hRent
  rw [← hRent.1, ← hRent.2] at run
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨_, _, ⟨_, rfl⟩, run⟩ := via run (rawLoadU64_ok_iff ..).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  have policy := defaultCpiHandler_satisfies_cpiPolicyAgave pid
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) := FrameAuto.slot_subspan (b := b'.tx) (nd i)
    (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have i0 := b'.tx.slot_info (nd ⟨0, by decide⟩)
  have i1 := b'.tx.slot_info (nd ⟨1, by decide⟩)
  have i2 := b'.tx.slot_info (nd ⟨2, by decide⟩)
  have i3 := b'.tx.slot_info (nd ⟨3, by decide⟩)
  have i4 := b'.tx.slot_info (nd ⟨4, by decide⟩)
  have i5 := b'.tx.slot_info (nd ⟨5, by decide⟩)
  dsimp only at i0 i1 i2 i3 i4 i5
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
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
  have ⟨W1, hH1, hSpLo1, hSpHi1, hRent1⟩ :
      MemStackOr b'.tx.sPre sTop W ∧ sTop.cpiHandler = defaultCpiHandler ∧
      1024 ≤ sTop.stackSp.toNat ∧ sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ sTop.rent = c.rent := by
    split at topup
    · have hK13 : accKey b'.tx.sPre (b'.tx.slotPtr 1) ≠ accKey b'.tx.sPre (b'.tx.slotPtr 3) :=
        fun he => b'.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩) (nd 1) (nd 3)
          (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      have hRentPre : b'.tx.sPre.rent = c.rent := rfl
      have hRentTop : sTop.rent = b'.tx.sPre.rent := rent_systemTransfer _ _ _ _ _ _ _ topup
      obtain ⟨sp, hC, _, _, _, _, _, _, _, _, _, hFr, _⟩ := systemTransfer_ok policy rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by omega) hSysId
        i1.1 (by omega) i3.1 (by omega)
        (FrameAuto.slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hK13 topup
      have hTop : sTop.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨hFr.weaken fun _ hx => hx.elim Or.inl fun h => Or.inr (by
        change inSpan (b'.tx.slotPtr 3 + ABI.accLamportsOffset) 8 _ at h
        have h72p : (b'.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b'.tx.slotPtr 3).toNat + 72 :=
          u64_add_toNat_noWrap (by
            have hOff : ABI.accLamportsOffset.toNat = 72 := rfl
            omega)
        unfold inSpan at h ⊢
        have h213 : (213 : UInt64).toNat = 213 := rfl
        omega), hC, hTop ▸ by decide, hTop ▸ by decide, hRentTop.trans hRentPre⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _, rfl⟩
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
  have h80p : (b'.tx.slotPtr 3 + 80).toNat = (b'.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have sysKey : b'.tx.key 5 = systemProgId := keyOf hSysId
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFr⟩ := systemAllocateSigned_memStackOr policy hH1
    (by omega) hSpHi1 i5.1 (by omega) ((keyAt W1 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have hRent2 : sAlloc.rent = c.rent :=
    (rent_systemAllocateSigned _ _ _ _ _ _ _ _ _ hAlloc).trans hRent1
  have W2 : MemStackOr b'.tx.sPre sAlloc W := W1.trans_same (allocFr.weaken fun _ hx => Or.inr (by
    change inSpanNat (b'.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b'.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80p, data3] at hx ⊢
    omega))
  have sp2' : sAlloc.stackSp.toNat = sTop.stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, _, _, assignFr⟩ := systemAssignSigned_memStackOr policy (h2.trans hH1) (by omega)
    (by omega) i5.1 (by omega) ((keyAt W2 5 (by decide)).trans sysKey) i3.1 (by omega) (by omega) (by omega)
    (by omega) (by omega) hAssign
  have hRent3 : sAssign.rent = c.rent :=
    (rent_systemAssignSigned _ _ _ _ _ _ _ _ _ hAssign).trans hRent2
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
        (defaultCpiHandler_tokenInitializeAccount3_not_2022 hH3Def (by omega) (by omega)
          i4.1 (by omega) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3)
  have hk4Spl : accKey sAssign (b'.tx.slotPtr 4) = splTokenProgId :=
    (keyAt W3 ⟨4, by decide⟩ (by decide)).trans hTokSpl
  obtain ⟨_, _, _, _, _, _, _, _, _, hBal, _, _, ⟨hNatFalse, hNatTrue⟩, hInitFr⟩ :=
    tokenInitializeAccount3_memStackOr policy hH3Def (by omega) (by omega)
      i4.1 (by omega) hk4Spl i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit3
  have fit : Dex.size.toNat ≤ (b'.tx.acct 0).data.size := by
    change Dex.size.toNat ≤ (c.acctOrEmpty (b'.tx.key 0)).data.size
    rw [acctOrEmpty_eq_of_lookup hOld, size]
    exact Nat.le_refl _
  obtain ⟨_, hTail⟩ := InitDexDslSpec.initDexWrite_spec _ _ _ _ _ _ _ _ _ _ hv run
  have hDexSp := FrameAuto.slot_data_span (b := b'.tx) (i := 0) (nd 0) (Nat.le_add_right_of_le fit)
  have hVUnch : AccMemUnchanged sGen post (AccountView.ownerPtr (b'.tx.slotPtr 3)) 213 :=
    hTail.accMemUnchanged (FrameAuto.slot_spanValid hVault (nd 3)) fun x hx hd =>
      not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hVault hDexSp (by decide) (nd 3) (nd 0)) hd hx
  have h213 : (213 : UInt64).toNat = 213 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h109 : (109 : UInt64).toNat = 109 := rfl
  have h113 : (113 : UInt64).toNat = 113 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have hLamP : (b'.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b'.tx.slotPtr 3).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have hD64 : (AccountView.dataPtr (b'.tx.slotPtr 3) + 64).toNat =
      (AccountView.dataPtr (b'.tx.slotPtr 3)).toNat + 64 := u64_add_toNat_noWrap (by omega)
  have hD109 : (AccountView.dataPtr (b'.tx.slotPtr 3) + 109).toNat =
      (AccountView.dataPtr (b'.tx.slotPtr 3)).toNat + 109 := u64_add_toNat_noWrap (by omega)
  have hD113 : (AccountView.dataPtr (b'.tx.slotPtr 3) + 113).toNat =
      (AccountView.dataPtr (b'.tx.slotPtr 3)).toNat + 113 := u64_add_toNat_noWrap (by omega)
  have hSub (p : Ptr) (w : UInt64) (hLo : (AccountView.ownerPtr (b'.tx.slotPtr 3)).toNat ≤ p.toNat)
      (hHi : p.toNat + w.toNat ≤ (AccountView.ownerPtr (b'.tx.slotPtr 3)).toNat + 213) :
      memEqRange post.mem sGen.mem p w := fun x hx => by
    unfold inSpan at hx
    exact (hVUnch x (by
      unfold inSpan
      omega)).symm
  have hNatEq : post.readU32 (AccountView.dataPtr (b'.tx.slotPtr 3) + 109) =
      sGen.readU32 (AccountView.dataPtr (b'.tx.slotPtr 3) + 109) :=
    readU32_eq_of_memEqRange (by omega) (hSub _ 4 (by omega) (by omega))
  have hResEq : post.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 113) =
      sGen.readU64 (AccountView.dataPtr (b'.tx.slotPtr 3) + 113) :=
    readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hBalEq : splBalance post (b'.tx.slotPtr 3) = splBalance sGen (b'.tx.slotPtr 3) := by
    unfold splBalance SPL_TOKEN_AMOUNT_OFF
    exact readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hLamTail : post.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sGen.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    readU64_eq_of_memEqRange (by omega) (hSub _ 8 (by omega) (by omega))
  have hLamInit : sGen.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAssign.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) :=
    hInitFr.readU64_disjoint (FrameAuto.slot_spanValid (fits 3) (nd 3)) fun x hx hin => by
      change inSpan (b'.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x at hx
      change inSpanNat (AccountView.dataPtr (b'.tx.slotPtr 3)) 165 x at hin
      unfold inSpan at hx
      unfold inSpanNat at hin
      omega
  have hLamEq : post.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) =
      sAssign.readU64 (b'.tx.slotPtr 3 + ABI.accLamportsOffset) := hLamTail.trans hLamInit
  constructor
  · intro hNotNat
    have hF : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2)) = false := by
      cases h : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2))
      · rfl
      · exfalso
        exact hNotNat ((keyAt W3 ⟨2, by decide⟩ (by decide)).symm.trans
          ((isNativeMintKey_iff_readPubkey sAssign _).mp h))
    exact hNatEq.trans (hNatFalse hF)
  · intro hIsNat
    have hT : isNativeMintKey sAssign.mem (AccountView.keyPtr (b'.tx.slotPtr 2)) = true :=
      (isNativeMintKey_iff_readPubkey sAssign _).mpr ((keyAt W3 ⟨2, by decide⟩ (by decide)).trans hIsNat)
    obtain ⟨hLe, hNat1, hRes⟩ := hNatTrue hT
    simp only [hT, ↓reduceIte, hRent3] at hBal
    rw [hRent3] at hLe hRes
    exact ⟨hLamEq ▸ hLe, hNatEq.trans hNat1, hResEq.trans hRes, hBalEq.trans (hLamEq ▸ hBal)⟩

/-- **Op 0 (`InitDex`) native accounting under `defaultCpiHandler`.**
    For any passing `handleInitDex` under `defaultCpiHandler` (`serializeTx`), discharges
    `NativeAccounting c (commitTx c ms sg post)` for non-native collateral mints unconditionally
    (`slotKey ms 2 ≠ nativeMintPubkey`), and for native wSOL mints whenever
    `0 < rentExemptMinBalance c.rent 165 < 2 ^ 64`. -/
theorem initDex_accounting_default {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (funded : ExistingFunded c ms)
    (run : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post)
    (hMintOrRent : slotKey ms 2 ≠ nativeMintPubkey ∨
      (0 < rentExemptMinBalance c.rent 165 ∧ rentExemptMinBalance c.rent 165 < 2 ^ 64)) :
    NativeAccounting c (commitTx c ms sg post) := by
  obtain ⟨b, old, hOld, _, hOldSz, _, hWrtDex, hWrtV, _, _, _, hVLen, _, _, _, _, _, _, _,
    hFrame, hHdr0⟩ := initDex_genesis_effect bounds run
  obtain ⟨hNotNatMem, hIsNatMem⟩ := initDex_vault_native_fields bounds run b
  have nd := b.allNonDup
  have hMintSlot : b.mintKey = slotKey ms 2 := (slotKey_eq b.tx (i := 2)).symm
  have hDexLive : (b.tx.acct 0).lamports ≠ 0 := funded.slot hWrtDex hOld
  have readDex := (TxCommitFrame.readback_of_header ⟨nd 0, hWrtDex⟩ hDexLive hHdr0).1
  have hDexPostSz : ((commitTx c ms sg post).acctOrEmpty b.dexKey).data.size = Dex.size.toNat :=
    readDex.data_size_eq.trans ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hOld)).trans hOldSz)
  let dirty : Pubkey → Prop := fun k =>
    k = b.dexKey ∨ k = b.vaultPdaKey ∨ (k = b.adminKey ∧ (b.tx.acct 1).data.size = 0)
  have fitDex : Dex.size.toNat ≤ (b.tx.acct 0).data.size := by
    change Dex.size.toNat ≤ (c.acctOrEmpty b.dexKey).data.size
    rw [acctOrEmpty_eq_of_lookup hOld, hOldSz]
    exact Nat.le_refl _
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hVSub := FrameAuto.slot_subspan (b := b.tx) (nd 3)
    (by simp [FrameAuto.slotSize, ABI.accOwnerOffset, pad]) (off := ABI.accOwnerOffset) (w := 213)
  have hL1Sub := FrameAuto.slot_subspan (b := b.tx) (nd 1)
    (by simp [FrameAuto.slotSize, ABI.accLamportsOffset, pad]) (off := ABI.accLamportsOffset) (w := 8)
  have hD0Sub := FrameAuto.slot_data_span (b := b.tx) (nd 0) (Nat.le_add_right_of_le fitDex)
  have inFull {i : Fin 6} {p w : UInt64} (sub : FrameAuto.WithinSlot b.tx i p w) {x : Ptr}
      (hx : inSpan p w x) : inSpanNat (b.tx.slotPtr i.val)
        (88 + (b.tx.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) x := by
    have hSz : FrameAuto.slotSize b.tx i = 88 + (b.tx.acct i).data.size + ABI.maxPermittedDataIncrease.toNat := by
      unfold FrameAuto.slotSize
      omega
    have h2 : p.toNat + w.toNat ≤ (b.tx.slotPtr i.val).toNat +
        (88 + (b.tx.acct i).data.size + ABI.maxPermittedDataIncrease.toNat) := by
      rw [← hSz]
      exact sub.2
    exact ⟨Nat.le_trans sub.1 hx.1, Nat.lt_of_lt_of_le hx.2 h2⟩
  have hClean : CreditFrame c (commitTx c ms sg post) dirty := by
    let slots := 0 :: 3 :: (if (b.tx.acct 1).data.size = 0 then [1] else [])
    refine funded.slotCreditFrame (b := b.tx) (slots := slots) (hFrame.weaken ?_) ?_
    · rintro x ((⟨hEmpty1, hHit1⟩ | hHit3) | hHit0)
      · refine ⟨1, ?_, nd 1, inFull hL1Sub hHit1⟩
        simp only [slots, hEmpty1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr (Or.inr rfl)
      · refine ⟨3, ?_, nd 3, inFull hVSub hHit3⟩
        simp only [slots, List.mem_cons]
        exact Or.inr (Or.inl rfl)
      · refine ⟨0, ?_, nd 0, inFull hD0Sub hHit0⟩
        simp only [slots, List.mem_cons]
        exact Or.inl rfl
    · intro i mem
      simp only [slots, List.mem_cons] at mem
      rcases mem with eq | eq | last
      · exact Or.inl (congrArg b.tx.key (Fin.ext eq))
      · exact Or.inr (Or.inl (congrArg b.tx.key (Fin.ext eq)))
      · split at last
        · rename_i hEmpty1
          have hi : i = 1 := Fin.ext (List.mem_singleton.mp last)
          exact Or.inr (Or.inr ⟨congrArg b.tx.key hi, hEmpty1⟩)
        · cases last
  intro k z hz hNat
  by_cases hDirty : dirty k
  · rcases hDirty with rfl | rfl | ⟨rfl, hEmpty1⟩
    · cases Option.some.inj (readDex.lookup.symm.trans hz)
      exact absurd (hDexPostSz.symm.trans hNat.2.1) (by decide)
    · obtain ⟨_, rfl⟩ := commitTx_writable_at_slot_some c ms sg post hWrtV
        (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) rfl (b.tx.hNonDup 3 (nd 3)) hz
      have hInfo3 := b.tx.slot_info (nd 3)
      dsimp only at hInfo3
      have hInfo3_2 : (b.tx.slotPtr 3).toNat + 88 + (b.tx.acct 3).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
      have hLen165 : (post.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 :=
        congrArg UInt64.toNat hVLen
      have hD3 := dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)
      let v3 := readChainAcctFromSlot post b.vaultPdaKey (b.tx.slotPtr 3)
        (c.acctOrEmpty b.vaultPdaKey).executable
      change NativeAccount v3 at hNat
      have hNatRead : v3.splIsNative = post.readU32 (AccountView.dataPtr (b.tx.slotPtr 3) + 109) := by
        unfold v3 ChainAcct.splIsNative
        exact readChainAcctFromSlot_readU32 post _ _ _ 109 (by omega) (by omega)
      by_cases hMint : b.mintKey = nativeMintPubkey
      · rcases hMintOrRent with hNeMint | ⟨hRentPos, hRentLt⟩
        · exact absurd (hMintSlot.symm.trans hMint) hNeMint
        · obtain ⟨hLe, _, hRes, hBal⟩ := hIsNatMem hMint
          have hResRead : v3.splNativeReserve = UInt64.ofNat (rentExemptMinBalance c.rent 165) := by
            unfold v3 ChainAcct.splNativeReserve
            exact (readChainAcctFromSlot_readU64 post _ _ _ 113 (by omega) (by omega)).trans hRes
          have hBalRead : v3.splAmount =
              post.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) -
                UInt64.ofNat (rentExemptMinBalance c.rent 165) := by
            unfold v3 ChainAcct.splAmount
            exact (readChainAcctFromSlot_readU64 post _ _ _ 64 (by omega) (by omega)).trans hBal
          have hLamRead : v3.lamports = post.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset) :=
            readChainAcctFromSlot_lamports ..
          refine Or.inr ⟨?_, ?_⟩
          · change v3.splNativeReserve ≠ 0
            rw [hResRead]
            intro hzR
            have h0 := congrArg UInt64.toNat hzR
            rw [UInt64.toNat_ofNat_of_lt' hRentLt] at h0
            change rentExemptMinBalance c.rent 165 = 0 at h0
            omega
          · change v3.splAmount.toNat + v3.splNativeReserve.toNat = v3.lamports.toNat
            rw [hBalRead, hResRead, hLamRead]
            have hSub := u64_sub_toNat_noWrap (a := post.readU64 (b.tx.slotPtr 3 + ABI.accLamportsOffset))
              (b := UInt64.ofNat (rentExemptMinBalance c.rent 165))
              (by
                rw [UInt64.toNat_ofNat_of_lt' hRentLt]
                exact hLe)
            rw [hSub, UInt64.toNat_ofNat_of_lt' hRentLt]
            omega
      · exact absurd (hNatRead.trans (hNotNatMem hMint)) hNat.2.2
    · have hSz0 : z.data.size = 0 := by
        cases hw1 : metaIsWritable ms b.adminKey with
        | false =>
          have hOld1 := (commitTx_not_writable_eq c ms sg post hw1).symm.trans hz
          exact (congrArg (·.data.size) (acctOrEmpty_eq_of_lookup hOld1)).symm.trans hEmpty1
        | true =>
          obtain ⟨_, rfl⟩ := commitTx_writable_at_slot_some c ms sg post hw1
            (Nat.lt_of_lt_of_le (by decide : 1 < 6) b.tx.hLen) rfl (b.tx.hNonDup 1 (nd 1)) hz
          rw [readChainAcctFromSlot_size]
          have hInfo1 := b.tx.slot_info (nd 1)
          dsimp only at hInfo1
          have hLen1Sp := FrameAuto.slot_subspan (b := b.tx) (nd 1)
            (by simp [FrameAuto.slotSize, ABI.accDataLenOffset, pad])
            (off := ABI.accDataLenOffset) (w := 8)
          have hLen1Eq : post.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) =
              b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) := by
            refine hFrame.readU64_disjoint (FrameAuto.slot_spanValid hLen1Sp (nd 1)) fun x hx hW => ?_
            rcases hW with (⟨_, hHit1⟩ | hHit3) | hHit0
            · exact not_inSpan_of_spansDisjoint (FrameAuto.fields_disjoint
                (FrameAuto.slot_spanValid (FrameAuto.slot_base_span (i := 1) (b := b.tx) (w := 88)
                  (by simp [FrameAuto.slotSize, pad])) (nd 1))
                (by decide) (by decide) (by decide)) hHit1 hx
            · exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hLen1Sp hVSub (by decide) (nd 1) (nd 3))
                hHit3 hx
            · exact not_inSpan_of_spansDisjoint (FrameAuto.slots_disjoint hLen1Sp hD0Sub (by decide) (nd 1) (nd 0))
                hHit0 hx
          change (post.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset)).toNat = 0
          have hPreLen1 : b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) =
              UInt64.ofNat (b.tx.acct 1).data.size := hInfo1.2.2.2.2.2.2.1
          rw [hLen1Eq, hPreLen1, hEmpty1]
          rfl
      exact absurd (hSz0.symm.trans hNat.2.1) (by decide)
  · cases oldK : c.accts k with
    | none => exact absurd ((hClean.absent k hDirty oldK z hz).2.symm.trans hNat.2.1) (by decide)
    | some a =>
      obtain ⟨z', hz', hOwn, hData, _⟩ := hClean.present k a hDirty oldK
      cases Option.some.inj (hz'.symm.trans hz)
      have hLe := hClean.credit k a z hDirty oldK hz
      unfold NativeAccount ChainAcct.splIsNative at hNat
      rw [hOwn, hData] at hNat
      exact Or.inl ⟨a, rfl, hNat, by
        unfold ChainAcct.splAmount
        rw [hData]
        exact Nat.add_le_add_left hLe _⟩

/-- Non-native specialization of `initDex_accounting_default` (zero rent premise). -/
theorem initDex_accounting_nonNative {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState}
    (bounds : AgaveTxBounds c ms sg ix) (funded : ExistingFunded c ms)
    (run : handleInitDex ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () post)
    (hNonNatMint : slotKey ms 2 ≠ nativeMintPubkey) :
    NativeAccounting c (commitTx c ms sg post) :=
  initDex_accounting_default bounds funded run (Or.inl hNonNatMint)

end Percolator.Verify.LedgerTraceInitDexAccounting

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.LedgerTraceInitDexAccounting."
