/-
  Percolator.Verify.ChainLift
  **Unified Generic `serializeTx` → `commitTx` Lifting Toolkit for All 24 Opcodes**:

  Consolidates ALL shared slot-index, memory-agreement, CPI-swap, SPL/PDA-separation,
  slot-disjointness, `ChainDexConserved`, `ChainIdleUserOk`, `ChainMktInsOk`,
  `ChainInsReceiptOk`, and `ChainDexMktRewBpsLe` lifting lemmas into ONE module imported
  independently by `ChainTargetPure`, `ChainTargetSpl`, `ChainTargetSpl2`, and `ChainTargetOp12`.

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.ChainCommit
import Percolator.Verify.T3NonSigner
import Percolator.Verify.T2OutflowAuth

namespace Percolator.Verify.ChainLift

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input
open LeanSVM.Verify
open Percolator
open Percolator.Verify
open Percolator.Verify.ChainCpi
open Percolator.Verify.ChainDispatch
open Percolator.Verify.ChainSplCpi
open Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOpSplSwaps
open Percolator.Verify.ChainCommit

/-! ===========================================================================
    SECTION 1: CORE MONAD, PUBKEY, POINTER & CPI-SWAP PRIMITIVES
    =========================================================================== -/

theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | err e => rw [hm] at h; cases h
  | ok a s1 => rw [hm] at h; exact ⟨a, s1, rfl, h⟩

theorem perc_requireNonDup_ok {a : AccountView} {s s' : SvmState}
    (h : Program.requireNonDup a s = .ok () s') :
    s.mem a = ABI.nonDupMarker ∧ s' = s := by
  rw [prog_requireNonDup_ok_iff] at h; exact h

theorem requireWritable_mem_ne_zero {acc : AccountView} {s s' : SvmState}
    (h : Program.requireWritable acc s = .ok () s') :
    s.mem (acc + ABI.accIsWritableOffset) ≠ 0 ∧ s' = s := by
  have hs' := UserSecurity.requireWritable_ok_pure h
  refine ⟨?_, hs'⟩
  unfold Program.requireWritable AccountView.isWritable SolanaM.require at h
  obtain ⟨b, sa, ha, kb⟩ := bind_ok_elim h
  obtain ⟨b1, sb, hb, kc⟩ := bind_ok_elim ha
  have ⟨hb1, _⟩ := UserSecurity.loadU8_ok_pure hb; subst sb; cases kc; subst hb1
  unfold SvmState.readU8 at kb
  by_cases hne : (s.mem (acc + ABI.accIsWritableOffset) != 0) = true
  · exact bne_iff_ne.mp hne
  · have hf : (s.mem (acc + ABI.accIsWritableOffset) != 0) = false := Bool.eq_false_iff.mpr hne
    rw [hf] at kb; cases kb

theorem readPubkey_eq_of_user {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h : UserSecurity.readPubkey s1 p1 = UserSecurity.readPubkey s2 p2) :
    LeanSVM.Verify.readPubkey s1 p1 = LeanSVM.Verify.readPubkey s2 p2 :=
  congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) h

theorem readPubkey_ne_of_user {s1 s2 : SvmState} {p1 p2 : Ptr}
    (h : UserSecurity.readPubkey s1 p1 ≠ UserSecurity.readPubkey s2 p2) :
    LeanSVM.Verify.readPubkey s1 p1 ≠ LeanSVM.Verify.readPubkey s2 p2 := fun heq => by
  apply h
  have h0 := congrArg Pubkey.w0 heq; have h1 := congrArg Pubkey.w1 heq
  have h2 := congrArg Pubkey.w2 heq; have h3 := congrArg Pubkey.w3 heq
  unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3; rw [h0, h1, h2, h3]

theorem dataPtr_toNat {a : AccountView} (h : a.toNat + 88 < 2 ^ 64) :
    (AccountView.dataPtr a).toNat = a.toNat + 88 := by
  unfold AccountView.dataPtr; exact u64_add_toNat_noWrap (by have : ABI.accDataOffset.toNat = 88 := rfl; omega)

theorem keyPtr_toNat {a : AccountView} (h : a.toNat + 8 < 2 ^ 64) :
    (AccountView.keyPtr a).toNat = a.toNat + 8 := by
  unfold AccountView.keyPtr; exact u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)

theorem ownerPtr_toNat {a : AccountView} (h : a.toNat + 40 < 2 ^ 64) :
    (AccountView.ownerPtr a).toNat = a.toNat + 40 := by
  unfold AccountView.ownerPtr; exact u64_add_toNat_noWrap (by have : ABI.accOwnerOffset.toNat = 40 := rfl; omega)

theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 32 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 32 x → s1.mem x = s2.mem x) :
    LeanSVM.Verify.readPubkey s1 p = LeanSVM.Verify.readPubkey s2 p := by
  have hU64 : ∀ (off : UInt64), off.toNat + 8 ≤ 32 → s1.readU64 (p + off) = s2.readU64 (p + off) := fun off hoff => by
    have hpo := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by rw [hpo]; omega) fun x hx =>
      hEq x (by unfold inSpan at hx; rw [hpo] at hx; omega)
        (by unfold inSpan at hx; unfold inSpanNat; rw [hpo] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  unfold LeanSVM.Verify.readPubkey
  have h0 : s1.readU64 p = s2.readU64 p := by
    have h := hU64 0 (by decide); rwa [u64_add_0] at h
  rw [h0, hU64 8 (by decide), hU64 16 (by decide), hU64 24 (by decide)]

theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : Ptr}
    (hLo : ACC_MEM_LO.toNat ≤ p.toNat) (hHi : p.toNat + 4 < 2 ^ 64)
    (hEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p := by
  have hB : ∀ (i : UInt64), i.toNat < 4 → s1.mem (p + i) = s2.mem (p + i) := fun i hi => by
    have hpi := u64_add_toNat_noWrap (a := p) (b := i) (by omega)
    exact hEq (p + i) (by rw [hpi]; omega) (by unfold inSpanNat; rw [hpi]; omega)
  unfold SvmState.readU32
  have h0 : s1.mem p = s2.mem p := by have h := hB 0 (by decide); rwa [u64_add_0] at h
  rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

theorem mem_writeU64_of_not_inSpan' (s : SvmState) (p v x : UInt64)
    (hp : p.toNat + 8 < 2 ^ 64) (hNot : ¬ UserSecurity.inSpan p 8 x) :
    (s.writeU64 p v).mem x = s.mem x :=
  UserSecurity.mem_writeU64_outside_pure s p x v hp
    (fun h => hNot (by unfold UserSecurity.inSpan; have : (8 : UInt64).toNat = 8 := rfl; exact h))

theorem cursorReachableN_det {a : AccountView} {s : SvmState} :
    ∀ {k : Nat} {b1 b2 : AccountView},
      UserSecurity.CursorReachableN a s k b1 →
      UserSecurity.CursorReachableN a s k b2 → b1 = b2
  | 0, _, _, .zero, .zero => rfl
  | _ + 1, _, _, .next r1 h1, .next r2 h2 => by
    have hEq := cursorReachableN_det r1 r2; subst hEq; rw [h1] at h2; cases h2; rfl

theorem with_cpi_default {s : SvmState} (h : s.cpiHandler = defaultCpiHandler) :
    { s with cpiHandler := defaultCpiHandler } = s := by
  cases s; dsimp only at h; subst h; rfl

theorem readU8_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU8 p = s.readU8 p := rfl
theorem readU16_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU16 p = s.readU16 p := rfl
theorem readU32_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU32 p = s.readU32 p := rfl
theorem readU64_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl
theorem user_readPubkey_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.readPubkey { s with cpiHandler := h } p = UserSecurity.readPubkey s p := rfl
theorem user_splBalance_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {a : AccountView} :
    UserSecurity.splBalance { s with cpiHandler := h } a = UserSecurity.splBalance s a := rfl
theorem dexFiveSum_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.dexFiveSum { s with cpiHandler := h } p = UserSecurity.dexFiveSum s p := rfl
theorem pflCap_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.pflCap { s with cpiHandler := h } p = UserSecurity.pflCap s p := rfl
theorem mktIns_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} {p : Ptr} :
    UserSecurity.mktIns { s with cpiHandler := h } p = UserSecurity.mktIns s p := rfl
theorem mem_with_cpi {s : SvmState} {h : (UInt64 → UInt8) → CpiInvocation → UInt64 × (UInt64 → UInt8)} :
    ({ s with cpiHandler := h }).mem = s.mem := rfl

theorem safeSplLaw (dexKey vaultPdaKey : Pubkey) :
    UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO (safeSplCpiHandler dexKey vaultPdaKey) :=
  safeSplCpiHandler_splLaw dexKey vaultPdaKey

/-! ===========================================================================
    SECTION 2: SLOT INFO, DISJOINTNESS & PARSE NON-DUP HELPERS
    =========================================================================== -/

theorem slotInfo
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ∧
    (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 < 2 ^ 64 ∧
    (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = ABI.nonDupMarker ∧
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = (metas[j]'hj).key ∧
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = (c.acctOrEmpty (metas[j]'hj).key).owner ∧
    (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[j]'hj).key).lamports ∧
    (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size ∧
    ((serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsSignerOffset) ≠ 0 ↔ (metas[j]'hj).key ∈ signers) ∧
    (∀ i : Nat, i < (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
        byteArrayRead (c.acctOrEmpty (metas[j]'hj).key).data i) :=
  let h := serializeTx_slot_info c metas signers ix progId hB hj hnd
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem slot_size_eq_of_readU64
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64}
    (hLen : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hEq : UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size = sz := hI.2.2.2.2.2.2.1.symm.trans hLen
  rw [← hEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]

theorem parseIxOnly_progId_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId)) :
    LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) progPtr = progId := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP := ValidSerializedInput.parseIxOnly_valid hv
  have hEq := hP.symm.trans h0; injection hEq with hTup
  have hPid : progPtr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size := (congrArg (fun t => t.2.2.2) hTup).symm
  rw [hPid]; exact serializeTx_progId_eq c metas signers ix progId hB

theorem parseIxOnly_progPtr_info
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {n : UInt64} {acc0 : AccountView} {ixS : LeanSVM.ByteSlice} {progPtr : Ptr}
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, acc0, ixS, progPtr) (serializeTx c metas signers ix progId)) :
    ACC_MEM_LO.toNat ≤ progPtr.toNat ∧ progPtr.toNat + 32 < 2 ^ 64 ∧
    (∀ j (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ progPtr.toNat) := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hP := ValidSerializedInput.parseIxOnly_valid hv
  have hEq := hP.symm.trans h0; injection hEq with hTup
  have hPid : progPtr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size := (congrArg (fun t => t.2.2.2) hTup).symm
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr; exact hv.accPtr_toNat (Nat.le_refl _)
  have hNo : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size + 32 < 2 ^ 64 := hB.2.2
  have hP1 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAft]; have : (8 : UInt64).toNat = 8 := rfl; omega), hAft]; rfl
  have hPT : progPtr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + ix.size := by
    rw [hPid, u64_add_toNat_noWrap (by rw [hP1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega), hP1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega, fun j hj hnd => ?_⟩
  have hj' : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have hp := hv.accPtr_toNat (Nat.le_of_lt hj')
  have hslot := hv.slotsValid j hj'; unfold ValidAccSlot at hslot; simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hslot
  have hFlds := txAccSpecs_nonDup_fields c metas signers hj hnd
  have hTot := accOffsetNat_add_stride_le_total hj'
  have hStr : ((txAccSpecs c metas signers)[j]'hj').stride = (((txAccSpecs c metas signers)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    unfold SerializedAccSpec.stride; simp [hnd]
  have hBnd := accStride_bounds ((txAccSpecs c metas signers)[j]'hj').dataLen hslot.2.2.2.2.2.2.2.2
  rw [← hStr] at hBnd
  have hSizeLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hDlen : ((txAccSpecs c metas signers)[j]'hj').dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hFlds.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  omega

theorem slot_hdrDisj_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.HdrDisj (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold UserSecurity.HdrDisj UserSecurity.spansDisjoint
  rw [hPDj]; have : (88 : UInt64).toNat = 88 := rfl
  by_cases hne : i = j
  · subst hne; left; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndI hndJ
    rcases hD with d | d
    · left; omega
    · right; omega

theorem slot_keyDisj_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) 32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sz := by
  have hIi := slotInfo c metas signers ix progId hB hi hndI
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hKi := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by omega)
  have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  unfold UserSecurity.spansDisjoint; rw [hKi, hPDj]; have : (32 : UInt64).toNat = 32 := rfl
  by_cases hne : i = j
  · subst hne; left; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hi hj hne hndI hndJ
    rcases hD with d | d
    · left; omega
    · right; omega

theorem slot_dataDisj_key_any
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hsz : sz.toNat ≤ (c.acctOrEmpty (metas[i]'hi).key).data.size) :
    UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz
      (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 32 := by
  have h := slot_keyDisj_any c metas signers ix progId hB hj hi hndJ hndI hsz
  unfold UserSecurity.spansDisjoint at h ⊢; exact h.symm

/-- Universal header-vs-field-span disjointness: any byte `x` inside slot `j`'s header (`+40..+72` or `+80..+88`)
    is NEVER inside ANY field `[dataPtr k + off, +len)` of ANY non-dup slot `k` (even when `j = k`)! -/
theorem slot_hdr_not_in_field_span
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {x : UInt64}
    (hxHdr : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
             inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x)
    (off len : UInt64) (hfit : off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := by
  intro hin
  have hb := (slot_nonLam_bounds c metas signers ix progId hB hj hndJ).1 x hxHdr
  have hIk := slotInfo c metas signers ix progId hB hk hndK
  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
  have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
  unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
  by_cases hjk : j = k
  · subst hjk; omega
  · have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hjk hndJ hndK
    rcases hD with d | d <;> omega

/-- Universal data-vs-other-slot-field-span disjointness: any byte `x` inside slot `j`'s data
    is NEVER inside ANY field `[dataPtr k + off, +len)` of ANY distinct non-dup slot `k ≠ j`! -/
theorem slot_data_not_in_other_field_span
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    {x : UInt64} (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
      (c.acctOrEmpty (metas[j]'hj).key).data.size x)
    (off len : UInt64) (hfit : off.toNat + len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) :
    ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) + off) len x := by
  intro hin
  have hIj := slotInfo c metas signers ix progId hB hj hndJ
  have hIk := slotInfo c metas signers ix progId hB hk hndK
  have hPDj := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have hPDk := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega)
  have hpo := u64_add_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) (b := off) (by rw [hPDk]; omega)
  have hD := serializeTx_nonDup_disj_slots c metas signers ix progId hB hj hk hne hndJ hndK
  unfold inSpanNat at hx; rw [hPDj] at hx
  unfold UserSecurity.inSpan at hin; rw [hpo, hPDk] at hin
  rcases hD with d | d <;> omega

theorem parseStrict1_nonDup {input err : UInt64} {a0 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict1 input err s = .ok (a0, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker := by
  unfold Input.parseStrict1 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h; obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0
  rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩; cases k1; exact d0

theorem parseStrict2_nonDup {input err : UInt64} {a0 a1 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict2 input err s = .ok (a0, a1, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker := by
  unfold Input.parseStrict2 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  cases k2; exact ⟨d0, d1⟩

theorem parseStrict3_nonDup {input err : UInt64} {a0 a1 a2 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict3 input err s = .ok (a0, a1, a2, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker := by
  unfold Input.parseStrict3 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨d2, rfl⟩
  cases k3; exact ⟨d0, d1, d2⟩

theorem parseStrict4_nonDup {input err : UInt64} {a0 a1 a2 a3 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict4 input err s = .ok (a0, a1, a2, a3, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧
    s.mem a2 = ABI.nonDupMarker ∧ s.mem a3 = ABI.nonDupMarker := by
  unfold Input.parseStrict4 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨d2, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨d3, rfl⟩
  cases k4; exact ⟨d0, d1, d2, d3⟩

theorem parseStrict6_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict6 input err s = .ok (a0, a1, a2, a3, a4, a5, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker := by
  unfold Input.parseStrict6 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨d2, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨d3, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨d4, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨d5, rfl⟩
  cases k6; exact ⟨d0, d1, d2, d3, d4, d5⟩

theorem parseStrict7_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict7 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker := by
  unfold Input.parseStrict7 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨d2, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨d3, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨d4, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨d5, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨d6, rfl⟩
  cases k7; exact ⟨d0, d1, d2, d3, d4, d5, d6⟩

theorem parseStrict8_nonDup {input err : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView}
    {ix : LeanSVM.ByteSlice} {pid : Ptr} {s : SvmState}
    (h : Input.parseStrict8 input err s = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ix, pid) s) :
    s.mem a0 = ABI.nonDupMarker ∧ s.mem a1 = ABI.nonDupMarker ∧ s.mem a2 = ABI.nonDupMarker ∧
    s.mem a3 = ABI.nonDupMarker ∧ s.mem a4 = ABI.nonDupMarker ∧ s.mem a5 = ABI.nonDupMarker ∧
    s.mem a6 = ABI.nonDupMarker ∧ s.mem a7 = ABI.nonDupMarker := by
  unfold Input.parseStrict8 at h
  obtain ⟨_, s0, _, k0⟩ := bind_ok_elim h
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [AccountView.requireNonDup_ok_iff] at h1; rcases h1 with ⟨d0, rfl⟩
  obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [AccountView.requireNonDup_ok_iff] at h2; rcases h2 with ⟨d1, rfl⟩
  obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; rw [AccountView.requireNonDup_ok_iff] at h3; rcases h3 with ⟨d2, rfl⟩
  obtain ⟨_, s4, h4, k4⟩ := bind_ok_elim k3; rw [AccountView.requireNonDup_ok_iff] at h4; rcases h4 with ⟨d3, rfl⟩
  obtain ⟨_, s5, h5, k5⟩ := bind_ok_elim k4; rw [AccountView.requireNonDup_ok_iff] at h5; rcases h5 with ⟨d4, rfl⟩
  obtain ⟨_, s6, h6, k6⟩ := bind_ok_elim k5; rw [AccountView.requireNonDup_ok_iff] at h6; rcases h6 with ⟨d5, rfl⟩
  obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; rw [AccountView.requireNonDup_ok_iff] at h7; rcases h7 with ⟨d6, rfl⟩
  obtain ⟨_, s8, h8, k8⟩ := bind_ok_elim k7; rw [AccountView.requireNonDup_ok_iff] at h8; rcases h8 with ⟨d7, rfl⟩
  cases k8; exact ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩

theorem resolveDup_nonDup {raw prev res : AccountView} {idx : UInt8} {err : UInt64} {s : SvmState}
    (_hPrev : s.mem prev = ABI.nonDupMarker)
    (h : AccountView.resolveDup raw idx prev err s = .ok res s) :
    (res = raw ∧ s.mem res = ABI.nonDupMarker) ∨ res = prev := by
  unfold AccountView.resolveDup at h
  obtain ⟨b, s1, hb, kb⟩ := bind_ok_elim h
  have ⟨hbv, hs1⟩ := UserSecurity.rawLoadU8_ok_pure hb; subst s1; rw [hbv] at kb
  by_cases hnd : (s.readU8 raw == ABI.nonDupMarker) = true
  · simp only [hnd, ↓reduceIte] at kb; cases kb; exact Or.inl ⟨rfl, beq_iff_eq.mp hnd⟩
  · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at kb
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim kb; have ⟨_, hs2⟩ := UserSecurity.require_ok_elim h2; subst s2
    cases k2; exact Or.inr rfl

/-! ===========================================================================
    SECTION 3: IDLE USER, VALID LAYOUT & SPL/PDA SEPARATION HELPERS
    =========================================================================== -/

theorem idle_pfl_no_active_leg
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) {u pKey : Pubkey}
    (hUsr : ChainIdleUserOk df u pKey c)
    {j : Nat} (hj : j < metas.length) (hEq : (metas[j]'hj).key = pKey)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (sl : UInt64) (hSlLt : sl.toNat < MAX_LEGS.toNat) :
    (serializeTx c metas signers ix df.percProgId).readU8
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sl + LegOff.active) = 0 := by
  obtain ⟨pA, hPEq, _, hPSz, _, _, _, _, hPLegs⟩ := hUsr
  have hI := slotInfo c metas signers ix df.percProgId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hEq, hPEq]
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by rw [hOr, hPSz] at hI; omega)
  have hMax8 : MAX_LEGS.toNat = 8 := rfl; have hHdr : PflOff.headerSize.toNat = 144 := rfl
  have hStr : PflOff.legStride.toNat = 104 := rfl; have hAct0 : LegOff.active.toNat = 0 := rfl
  have hOffNat : PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat < pA.data.size := by
    rw [hPSz, hHdr, hStr, hAct0]; have : PflOff.size.toNat = 976 := rfl; omega
  have hPtrEq : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) sl + LegOff.active =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) +
      UInt64.ofNat (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat) := by
    unfold Program.legPtrAt; apply UInt64.toNat_inj.mp
    have hMul : (sl * PflOff.legStride).toNat = sl.toNat * PflOff.legStride.toNat := by
      rw [UInt64.toNat_mul, hStr, Nat.mod_eq_of_lt (by omega)]
    rw [hOr, hPSz] at hI; have h976 : PflOff.size.toNat = 976 := rfl
    have hA1 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 := by
      rw [u64_add_toNat_noWrap (by rw [hPD, hHdr]; omega), hPD, hHdr]
    have hA2 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize + sl * PflOff.legStride).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 + sl.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [hA1, hMul, hStr]; omega), hA1, hMul, hStr]
    have hA3 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + PflOff.headerSize + sl * PflOff.legStride + LegOff.active).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 144 + sl.toNat * 104 := by
      rw [u64_add_toNat_noWrap (by rw [hA2, hAct0]; omega), hA2, hAct0]; omega
    rw [hA3, u64_add_ofNat_toNat_noWrap (by rw [hPD, hHdr, hStr, hAct0]; omega), hPD, hHdr, hStr, hAct0]; omega
  have hByte := hI.2.2.2.2.2.2.2.2 (PflOff.headerSize.toNat + sl.toNat * PflOff.legStride.toNat + LegOff.active.toNat) (by rw [hOr]; exact hOffNat)
  rw [hOr] at hByte; unfold SvmState.readU8; rw [hPtrEq, hByte]; exact hPLegs sl.toNat hSlLt

theorem vl1_of_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) :
    UserSecurity.ValidLayout1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) :=
  validLayout1_of_slots c metas signers ix progId hB hjd hjm hjp hndD hndM hndP
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hPSz; exact absurd hPSz (by decide))
    (fun h => by subst h; rw [hMSz] at hPSz; exact absurd hPSz (by decide))
    (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hPSz.symm)

theorem vl2_of_eq
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix)
    {jd jm jp1 jp2 : Nat} (hjd : jd < metas.length) (hjm : jm < metas.length)
    (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hP1Sz : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hP2Sz : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat)
    (hP12 : jp1 ≠ jp2) :
    UserSecurity.ValidLayout2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) :=
  validLayout2_of_slots c metas signers ix progId hB hjd hjm hjp1 hjp2 hndD hndM hndP1 hndP2
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide))
    (fun h => by subst h; rw [hDSz] at hP1Sz; exact absurd hP1Sz (by decide))
    (fun h => by subst h; rw [hDSz] at hP2Sz; exact absurd hP2Sz (by decide))
    (fun h => by subst h; rw [hMSz] at hP1Sz; exact absurd hP1Sz (by decide))
    (fun h => by subst h; rw [hMSz] at hP2Sz; exact absurd hP2Sz (by decide))
    hP12 (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hMSz.symm) (Nat.le_of_eq hP1Sz.symm) (Nat.le_of_eq hP2Sz.symm)

theorem spl_slot_info_of_chainDex
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey)
    (hVpLink : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda)) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let pV := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv
    (metas[jv]'hjv).key = df.vaultTokKey ∧
    (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 ∧
    sPre.readU32 (AccountView.dataPtr pV + 109) = 0 ∧
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr pV + 32) = df.vaultPdaKey ∧
    sPre.readU32 (AccountView.dataPtr pV + 72) = 0 := by
  dsimp only
  obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, hDVp, hVInit, hVOwn, hVDel, hVNat, _, _⟩ := hDex0
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hVpD := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpD
  have hVpKey : (metas[jv]'hjv).key = df.vaultTokKey := by rw [← hIv.2.2.2.1, hVpLink, hVpD]; exact hDVp
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
  have hVSz : (c.acctOrEmpty (metas[jv]'hjv).key).data.size = 165 := by rw [hOrV]; exact hVInit.2.1
  have hNat := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hVSz]; decide)
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hVSz]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hVSz]; decide)
  rw [hOrV, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  exact ⟨hVpKey, hVSz, hNat.trans hVNat, hOwn.trans hVOwn, hDel.trans hVDel⟩

theorem foreign_vault_not_pda_src
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexNe : (metas[jd]'hjd).key ≠ df.dexKey)
    (hTcbClause :
      (serializeTx c metas signers ix df.percProgId).callerProgramId = pubkeyToBytes df.percProgId →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 32) = df.vaultPdaKey →
      (serializeTx c metas signers ix df.percProgId).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 72) = 0 →
      (serializeTx c metas signers ix df.percProgId).mem
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 →
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = df.dexKey) :
    (metas[jv]'hjv).key ≠ df.vaultTokKey := by
  intro hEq
  obtain ⟨_, vA, hVpEq, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _, _, _⟩ := hDex0
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  have hId := slotInfo c metas signers ix df.percProgId hB hjd hndD
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  have hNotSig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + ABI.accIsSignerOffset) = 0 :=
    Classical.byContradiction fun hne => by
      have hIn : (metas[jv]'hjv).key ∈ signers := hIv.2.2.2.2.2.2.2.1.mp hne
      rw [hEq, hVpEq] at hIn; exact hVaultNotSig hIn
  have hDE := hTcbClause hRes.2.2.2.2 (hOwn.trans hVOwn) (hDel.trans hVDel) hNotSig
  exact hDexNe (hId.2.2.2.1.symm.trans hDE)

theorem foreign_vault_not_user_src
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hDex0 : ChainDexConserved df c)
    {jSrc jAuth : Nat} (hjSrc : jSrc < metas.length) (hjAuth : jAuth < metas.length)
    (hndSrc : ((txAccSpecs c metas signers)[jSrc]'(by rw [txAccSpecs_length]; exact hjSrc)).isDup = false)
    (hndAuth : ((txAccSpecs c metas signers)[jAuth]'(by rw [txAccSpecs_length]; exact hjAuth)).isDup = false)
    (hAuthSig : (serializeTx c metas signers ix df.percProgId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth + ABI.accIsSignerOffset) ≠ 0)
    (hAuthOrDel :
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 32) =
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix df.percProgId)
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jAuth)) ∨
      (serializeTx c metas signers ix df.percProgId).readU32
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jSrc) + 72) = 1) :
    (metas[jSrc]'hjSrc).key ≠ df.vaultTokKey := by
  intro hEq
  obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, hVOwn, hVDel, _, _, _⟩ := hDex0
  have hIa := slotInfo c metas signers ix df.percProgId hB hjAuth hndAuth
  have hOrV : c.acctOrEmpty (metas[jSrc]'hjSrc).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
  have hOwn := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjSrc hndSrc 32 (by rw [hOrV, hVInit.2.1]; decide)
  have hDel := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjSrc hndSrc 72 (by rw [hOrV, hVInit.2.1]; decide)
  rw [hOrV, show UInt64.ofNat 32 = (32 : UInt64) from rfl] at hOwn
  rw [hOrV, show UInt64.ofNat 72 = (72 : UInt64) from rfl] at hDel
  rcases hAuthOrDel with hO | hD
  · rw [hOwn, hIa.2.2.2.1] at hO
    have hSO : byteArrayReadPubkey vA.data 32 = df.vaultPdaKey := hVOwn
    rw [hSO] at hO
    exact hVaultNotSig (hO ▸ hIa.2.2.2.2.2.2.2.1.mp hAuthSig)
  · rw [hDel] at hD; exact absurd (hVDel.symm.trans hD) (by decide)

theorem defaultCpi_tokenTransferChecked_dst_writable
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokHi : tokProg.toNat + 88 < 2 ^ 64)
    (hSrcLo : ACC_MEM_LO.toNat ≤ src.toNat) (hSrcHi : src.toNat + 88 ≤ 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 ≤ 2 ^ 64)
    (hDstLo : ACC_MEM_LO.toNat ≤ dst.toNat) (hDstHi : dst.toNat + 88 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 ≤ 2 ^ 64)
    (hTokProg : LeanSVM.Verify.readPubkey s (AccountView.keyPtr tokProg) = LeanSVM.Verify.splTokenProgId)
    (hCall : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s.mem (dst + ABI.accIsWritableOffset) ≠ 0 := by
  obtain ⟨sMid, _, hCpiMid, _, _, _, hInvOk, _, hDec⟩ :=
    tokenTransferChecked_decode tokProg src mint dst auth amt dec s s' hCall
  have hSub376 : (s.stackSp - 376).toNat = s.stackSp.toNat - 376 :=
    u64_sub_toNat_noWrap (by have : (376 : UInt64).toNat = 376 := rfl; omega)
  have hStLtAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hBufHi : (s.stackSp - 376).toNat + 376 ≤ ACC_MEM_LO.toNat := by rw [hSub376]; omega
  obtain ⟨_, hMemEq, hProgPtr, _, _, _, hDL10, hOp12, _, _, _, _, _, _, _, hInfos⟩ := hDec hBufHi
  have hInfos' := hInfos hSrcLo hSrcHi hMintLo hMintHi hDstLo hDstHi hAuthLo hAuthHi
  have hTokK := keyPtr_toNat (a := tokProg) (by omega)
  have hTokMid : isSplTokenV1Inv sMid.mem
      (decodeCpiInvocation sMid.mem (s.stackSp - 376) ((s.stackSp - 376) + 104) 4 0 0 sMid.callerProgramId sMid.txDataAllocated) := by
    rw [isSplTokenV1Inv, hProgPtr]
    have hEq := readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := s) (p := AccountView.keyPtr tokProg)
      (by rw [hTokK]; omega) (by rw [hTokK]; omega) fun x hxLo _ => hMemEq x hxLo
    have hK := hEq.trans hTokProg
    have hw0 := congrArg Pubkey.w0 hK; have hw1 := congrArg Pubkey.w1 hK
    have hw2 := congrArg Pubkey.w2 hK; have hw3 := congrArg Pubkey.w3 hK
    unfold LeanSVM.Verify.readPubkey splTokenProgId at hw0 hw1 hw2 hw3; dsimp only at hw0 hw1 hw2 hw3
    exact ⟨by simpa [memReadU64_eq_readU64] using hw0, by simpa [memReadU64_eq_readU64] using hw1,
           by simpa [memReadU64_eq_readU64] using hw2, by simpa [memReadU64_eq_readU64] using hw3⟩
  obtain ⟨_, _, _, proposedMem, hCpiInv, _, _, _, _, _⟩ := sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hInvOk
  rw [hCpiMid, hCpi] at hCpiInv
  have hW2 := (defaultCpiHandler_splTransferChecked_ok sMid.mem proposedMem _ _ _ _ _ []
    hTokMid (by rw [hDL10]; decide) hOp12 hInfos' hCpiInv).2.1
  unfold cpiCalleeIsWritable at hW2; intro hZero; simp [hZero] at hW2

/-! ===========================================================================
    SECTION 4: GENERIC COMMIT-LIFTING COMBINATORS (`ChainWatchInv`, `RewBps`,
               `DexVaultPair`, `MktInsNav`, `PreDexBacked`)
    =========================================================================== -/

theorem spl_slot_not_perc_mkt
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (sPost : SvmState) {k : Pubkey} {j : Nat} (_hj : j < metas.length)
    (hOwnPost : LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = splTokenProgId)
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).owner = df.percProgId) :
    False := by
  unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
  exact df.percProgNeSpl (hOwn.symm.trans hOwnPost)

/-- Any slot `j` with unchanged dataLen whose pre-state `data.size ≠ MktOff.size` cannot satisfy
    post-state `data.size = MktOff.size`! Kills 4× duplicated size-exclusion blocks in `ChainDexMktRewBpsLe`! -/
theorem slot_size_ne_mkt_not_mkt
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    {k : Pubkey} {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hHdrL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    (hSzNe : (c.acctOrEmpty (metas[j]'hj).key).data.size ≠ MktOff.size.toNat)
    (hSzPost : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat) :
    False := by
  have hI := slotInfo c metas signers ix progId hB hj hnd
  have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hLenEq : sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [readU64_eq_of_memEqRange (by rw [hP80]; omega) fun x hx =>
      hHdrL x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨hx.1, hx.2⟩),
      hI.2.2.2.2.2.2.1]
  unfold readChainAcctFromSlot at hSzPost; dsimp only at hSzPost
  rw [readByteArray_size, hLenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hSzPost
  exact hSzNe hSzPost

theorem mkt_slot_rewBps_preserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c)
    {k : Pubkey} {jm : Nat} (hjm : jm < metas.length) (hkj : (metas[jm]'hjm).key = k)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hWrt : metaIsWritable metas k)
    (hMSz : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hHdrO : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 40) 32 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hHdrL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 80) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hPreMag : (serializeTx c metas signers ix df.percProgId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET)
    (hRewEq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps) =
      (serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.rewardBps))
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).owner = df.percProgId) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  cases hC : c.accts k with
  | none =>
    have hEmp : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hkj, hC]; rfl
    rw [hMSz] at hEmp; exact absurd hEmp (by decide)
  | some old =>
    have hOr : c.acctOrEmpty (metas[jm]'hjm).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hC]
    obtain ⟨a', hA', hAOwn, _, _, _, _, _, hAU64, _⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost k old hB hC jm hjm hkj hndM hWrt hHdrO hHdrL
    have hA'Eq : a' = readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (c.acctOrEmpty k).executable := by
      obtain ⟨j', hj', hkj', hnd', hc'⟩ := commitTx_writable_slot c metas signers sPost hWrt
      have hjj : j' = jm := if h : j' = jm then h else absurd (hkj'.trans hkj.symm) (txAccSpecs_nonDup_key_ne c metas signers hj' hjm h hnd' hndM)
      subst j'; rw [hc'] at hA'; cases hA'; rfl
    rw [← hA'Eq] at hOwn ⊢
    have hOldSz : old.data.size = MktOff.size.toNat := by rw [← hOr]; exact hMSz
    have hOldMag : byteArrayReadU32 old.data MktOff.magic.toNat = MAGIC_MARKET := by
      have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjm hndM 0 (by rw [hOr, hOldSz]; decide)
      rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h
      exact h.symm.trans hPreMag
    have hPreRew := hRew0 k old hC (hAOwn.symm.trans hOwn) hOldSz hOldMag
    rw [hAU64 MktOff.rewardBps.toNat (by rw [hOldSz]; decide), show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl, hRewEq]
    have h64 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.rewardBps.toNat (by rw [hOr, hOldSz]; decide)
    rw [hOr, show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl] at h64
    rw [h64]; exact hPreRew

/-- Read pre-state `dexFiveSum = vaultBalance ≤ splBalance vaultPda` directly from `ChainDexConserved`!
    Eliminates 20 lines of boilerplate in every real-DEX SPL branch! -/
theorem dex_pre_fiveSum_and_backed
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey) (hVpKey : (metas[jv]'hjv).key = df.vaultTokKey) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let pD := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd
    let pV := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv
    UserSecurity.dexFiveSum sPre (AccountView.dataPtr pD) =
      (sPre.readU64 (AccountView.dataPtr pD + DexOff.vaultBalance)).toNat ∧
    (sPre.readU64 (AccountView.dataPtr pD + DexOff.vaultBalance)).toNat ≤ UserSecurity.splBalance sPre pV := by
  dsimp only
  obtain ⟨dexA, vA, _, hDAcc, hVAcc, _, hDSz0, _, _, hVInit, _, _, _, hFive0, hBack0⟩ := hDex0
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpKey, hVAcc]
  have hRdD := fun (off : UInt64) (hf : off.toNat + 8 ≤ DexOff.size.toNat) => by
    have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd hndD off.toNat (by rw [hOrD, hDSz0]; exact hf)
    rw [hOrD, UInt64.ofNat_toNat] at h; exact h
  refine ⟨?_, ?_⟩
  · unfold UserSecurity.dexFiveSum
    rw [hRdD DexOff.totalCapital (by decide), hRdD DexOff.totalInsurance (by decide),
        hRdD DexOff.totalResidual (by decide), hRdD DexOff.totalSurplus (by decide),
        hRdD DexOff.totalRewards (by decide), hRdD DexOff.vaultBalance (by decide)]
    exact hFive0
  · rw [hRdD DexOff.vaultBalance (by decide)]
    have hSplPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjv hndV 64 (by rw [hOrV, hVInit.2.1]; decide)
    rw [hOrV, show UInt64.ofNat 64 = (64 : UInt64) from rfl] at hSplPre
    unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF; rw [hSplPre]; exact hBack0

/-- Preserve `ChainDexConserved`, `ChainIdleUserOk`, `ChainMktInsOk`, `ChainInsReceiptOk` whenever
    an account's `owner` and `data` are unchanged in `c'`! -/
theorem chainDex_of_unchanged {df : DeploymentFacts} {c c' : Chain}
    (h0 : ChainDexConserved df c)
    (hD : ∀ old, c.accts df.dexKey = some old → ∃ a', c'.accts df.dexKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data)
    (hV : ∀ old, c.accts df.vaultTokKey = some old → ∃ a', c'.accts df.vaultTokKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data) :
    ChainDexConserved df c' := by
  obtain ⟨dA, vA, hVp, hDA, hVA, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h0
  obtain ⟨dA', hd', hdo, hdd⟩ := hD dA hDA
  obtain ⟨vA', hv', hvo, hvd⟩ := hV vA hVA
  exact ⟨dA', vA', hVp, hd', hv', hdo.trans h1, by rw [hdd]; exact h2, by rw [hdd]; exact h3,
    by rw [hdd]; exact h4, ⟨hvo.trans h5.1, by rw [hvd]; exact h5.2.1, by unfold ChainAcct.splState; rw [hvd]; exact h5.2.2⟩,
    by unfold ChainAcct.splOwner; rw [hvd]; exact h6, by unfold ChainAcct.splDelegateOpt; rw [hvd]; exact h7,
    by unfold ChainAcct.splIsNative; rw [hvd]; exact h8, by rw [hdd]; exact h9,
    by unfold ChainAcct.splAmount; rw [hdd, hvd]; exact h10⟩

theorem chainIdleUser_of_unchanged {df : DeploymentFacts} {u pKey : Pubkey} {c c' : Chain}
    (h0 : ChainIdleUserOk df u pKey c)
    (hP : ∀ old, c.accts pKey = some old → ∃ a', c'.accts pKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data) :
    ChainIdleUserOk df u pKey c' ∧ chainPflCapital c pKey ≤ chainPflCapital c' pKey := by
  obtain ⟨pA, hPA, h1, h2, h3, h4, h5, h6, h7⟩ := h0
  obtain ⟨pA', hp', hpo, hpd⟩ := hP pA hPA
  exact ⟨⟨pA', hp', hpo.trans h1, by rw [hpd]; exact h2, by rw [hpd]; exact h3,
    by rw [hpd]; exact h4, by rw [hpd]; exact h5, by rw [hpd]; exact h6, by rw [hpd]; exact h7⟩,
    by unfold chainPflCapital Chain.acctOrEmpty; rw [hp', hPA, hpd]; exact Nat.le_refl _⟩

theorem chainMktIns_of_unchanged {df : DeploymentFacts} {mKey : Pubkey} {c c' : Chain}
    (h0 : ChainMktInsOk df mKey c)
    (hM : ∀ old, c.accts mKey = some old → ∃ a', c'.accts mKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data) :
    ChainMktInsOk df mKey c' ∧
    chainMktInsurance c mKey * chainMktTotalInsShares c' mKey ≤
      chainMktInsurance c' mKey * chainMktTotalInsShares c mKey := by
  obtain ⟨mA, hMA, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0
  obtain ⟨mA', hm', hmo, hmd⟩ := hM mA hMA
  exact ⟨⟨mA', hm', hmo.trans h1, by rw [hmd]; exact h2, by rw [hmd]; exact h3,
    by rw [hmd]; exact h4, by rw [hmd]; exact h5, by rw [hmd]; exact h6,
    by rw [hmd]; exact h7, by rw [hmd]; exact h8⟩,
    by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hm', hMA, hmd]; exact Nat.le_refl _⟩

theorem chainInsReceipt_of_unchanged {df : DeploymentFacts} {u mKey rKey : Pubkey} {c c' : Chain}
    (h0 : ChainInsReceiptOk df u mKey rKey c)
    (hR : ∀ old, c.accts rKey = some old → ∃ a', c'.accts rKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data) :
    ChainInsReceiptOk df u mKey rKey c' ∧ chainInsReceiptShares c' rKey = chainInsReceiptShares c rKey := by
  obtain ⟨rA, hRA, h1, h2, h3, h4, h5⟩ := h0
  obtain ⟨rA', hr', hro, hrd⟩ := hR rA hRA
  exact ⟨⟨rA', hr', hro.trans h1, by rw [hrd]; exact h2, by rw [hrd]; exact h3,
    by rw [hrd]; exact h4, by rw [hrd]; exact h5⟩,
    by unfold chainInsReceiptShares Chain.acctOrEmpty; rw [hr', hRA, hrd]⟩

/-- **MASTER REAL-DEX + VAULT-PDA CONSERVATION BRIDGE** (handles ALL 7 SPL-CPI opcodes on `dex.key = df.dexKey`!). -/
theorem commitTx_dex_vault_pair_conserved
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    {jd jv : Nat} (hjd : jd < metas.length) (hjv : jv < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndV : ((txAccSpecs c metas signers)[jv]'(by rw [txAccSpecs_length]; exact hjv)).isDup = false)
    (hDexEq : (metas[jd]'hjd).key = df.dexKey) (hVpEqK : (metas[jv]'hjv).key = df.vaultTokKey)
    (hWrtD : metaIsWritable metas df.dexKey)
    (hWrtVOrLe : metaIsWritable metas df.vaultTokKey ∨
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
      ((serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat)
    (hHdrD : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + 40) 32 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
             (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd + 80) 8 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hHdrV : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + 40) 32 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
             (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv + 80) 8 x →
                sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hVNonAmt : ∀ x : UInt64,
      inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64) 8 x →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) =
      (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic))
    (hDVp' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) =
      UserSecurity.readPubkey (serializeTx c metas signers ix df.percProgId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda))
    (hBalRel :
      (UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) =
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat) ∧
      ((sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤
        UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv))) :
    ChainDexConserved df (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  obtain ⟨dexA, vA, hVpEq, hDAcc, hVAcc, hDOwn, hDSz0, hDMag, hDVp, hVInit, hVOwn, hVDel, hVNat, hFive, hBacked⟩ := hDex0
  have hOrD : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
  have hOrV : c.acctOrEmpty (metas[jv]'hjv).key = vA := by unfold Chain.acctOrEmpty; rw [hVpEqK, hVAcc]
  have hIv := slotInfo c metas signers ix df.percProgId hB hjv hndV
  have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) (by omega)
  obtain ⟨dexA', hD', hDO', hDSz', _, _, _, hDU32, hDU64, hDPk⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.dexKey dexA hB hDAcc jd hjd hDexEq hndD hWrtD hHdrD.1 hHdrD.2
  have hMagPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjd hndD DexOff.magic.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.magic.toNat = DexOff.magic from rfl] at hMagPre
  have hVpPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjd hndD DexOff.vaultPda.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl] at hVpPre
  have hVbPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjd hndD DexOff.vaultBalance.toNat (by rw [hOrD, hDSz0]; decide)
  rw [hOrD, show UInt64.ofNat DexOff.vaultBalance.toNat = DexOff.vaultBalance from rfl] at hVbPre
  have h5' : (byteArrayReadU64 dexA'.data DexOff.totalCapital.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalInsurance.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalResidual.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalSurplus.toNat).toNat +
      (byteArrayReadU64 dexA'.data DexOff.totalRewards.toNat).toNat =
      (byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat).toNat := by
    rw [hDU64 DexOff.totalCapital.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalInsurance.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalResidual.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalSurplus.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.totalRewards.toNat (by rw [hDSz0]; decide),
        hDU64 DexOff.vaultBalance.toNat (by rw [hDSz0]; decide)]
    exact hBalRel.1
  have hDWB : (byteArrayReadU64 dexA'.data DexOff.vaultBalance.toNat).toNat =
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat := by
    rw [hDU64 DexOff.vaultBalance.toNat (by rw [hDSz0]; decide)]; rfl
  have hDMag'2 : byteArrayReadU32 dexA'.data DexOff.magic.toNat = MAGIC_DEX := by
    rw [hDU32 DexOff.magic.toNat (by rw [hDSz0]; decide), show UInt64.ofNat DexOff.magic.toNat = DexOff.magic from rfl, hDMag', hMagPre]; exact hDMag
  have hDVp'2 : byteArrayReadPubkey dexA'.data DexOff.vaultPda.toNat = df.vaultTokKey := by
    rw [hDPk DexOff.vaultPda.toNat (by rw [hDSz0]; decide), show UInt64.ofNat DexOff.vaultPda.toNat = DexOff.vaultPda from rfl, readPubkey_eq_of_user hDVp', hVpPre]; exact hDVp
  by_cases hWrtV : metaIsWritable metas df.vaultTokKey
  · obtain ⟨vA', hV', hVO, hVSz, _, hVByte, _, hVU32, hVU64, hVPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVAcc jv hjv hVpEqK hndV hWrtV hHdrV.1 hHdrV.2
    rw [hOrV, hVInit.2.1] at hIv
    have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
      rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
    have hVByteUnch : ∀ i : Nat, i < 165 → (i < 64 ∨ 72 ≤ i) → byteArrayRead vA'.data i = byteArrayRead vA.data i := fun i hi hOut => by
      rw [hVByte i (by rw [hVInit.2.1]; exact hi)]
      have hPtr := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) (k := i) (by rw [hPDv]; omega)
      have hEqM := hVNonAmt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat i)
        (by unfold inSpanNat; rw [hPtr, hPDv]; omega)
        (by intro hin; unfold inSpan at hin; rw [hPtr, h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
      rw [hEqM, hIv.2.2.2.2.2.2.2.2 i hi]
    have hSt : vA'.splState = 1 := by unfold ChainAcct.splState; rw [hVByteUnch 108 (by decide) (by decide)]; exact hVInit.2.2
    have hOwnV : vA'.splOwner = df.vaultPdaKey := by
      rw [show vA'.splOwner = byteArrayReadPubkey vA'.data 32 from rfl, hVPk 32 (by rw [hVInit.2.1]; decide)]
      have h32 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 32).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 32 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [h32]; omega) (by rw [h32]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h32] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjv hndV 32 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVOwn
    have hDelV : vA'.splDelegateOpt = 0 := by
      unfold ChainAcct.splDelegateOpt; rw [hVU32 72 (by rw [hVInit.2.1]; decide)]
      have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 72).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 72 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h72]; omega) (by rw [h72]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h72] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 72 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVDel
    have hNatV : vA'.splIsNative = 0 := by
      unfold ChainAcct.splIsNative; rw [hVU32 109 (by rw [hVInit.2.1]; decide)]
      have h109 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + UInt64.ofNat 109).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 109 := by
        rw [u64_add_ofNat_toNat_noWrap (by rw [hPDv]; omega), hPDv]
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h109]; omega) (by rw [h109]; omega) fun x _ hx => by
        unfold inSpanNat at hx; rw [h109] at hx
        exact hVNonAmt x (by unfold inSpanNat; rw [hPDv]; omega) (by intro hin; unfold inSpan at hin; rw [h64] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)]
      have hPre := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjv hndV 109 (by rw [hOrV, hVInit.2.1]; decide)
      rw [hOrV] at hPre; exact hPre.trans hVNat
    have hAmtV : vA'.splAmount.toNat = UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) := by
      unfold ChainAcct.splAmount UserSecurity.splBalance; rw [hVU64 64 (by rw [hVInit.2.1]; decide)]; rfl
    exact ⟨dexA', vA', hVpEq, hD', hV', hDO'.trans hDOwn, hDSz'.trans hDSz0, hDMag'2, hDVp'2,
      ⟨hVO.trans hVInit.1, hVSz.trans hVInit.2.1, hSt⟩, hOwnV, hDelV, hNatV, h5',
      by rw [hDWB, hAmtV]; exact hBalRel.2⟩
  · have hLe := hWrtVOrLe.resolve_left hWrtV
    exact ⟨dexA', vA, hVpEq, hD',
      by rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtV)]; exact hVAcc,
      hDO'.trans hDOwn, hDSz'.trans hDSz0, hDMag'2, hDVp'2, hVInit, hVOwn, hVDel, hVNat, h5',
      by rw [hDWB]; exact Nat.le_trans hLe (by rw [hVbPre]; exact hBacked)⟩

theorem commitTx_mkt_ins_of_nav
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (mKey : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) (hMkt0 : ChainMktInsOk df mKey c)
    {jm : Nat} (hjm : jm < metas.length) (hHitM : (metas[jm]'hjm).key = mKey)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hHdrM :
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 40) 32 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x) ∧
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm + 80) 8 x →
        sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x))
    (hMeta : UserSecurity.MktMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (serializeTx c metas signers ix df.percProgId) sPost)
    (hFbEq : sPost.readU16 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps) =
      (serializeTx c metas signers ix df.percProgId).readU16
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.maxFrontBps))
    (hNavM : UserSecurity.mktIns (serializeTx c metas signers ix df.percProgId)
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) *
      (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat ≤
      UserSecurity.mktIns sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) *
      ((serializeTx c metas signers ix df.percProgId).readU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat)
    (hShPosPost : metaIsWritable metas mKey = true →
      0 < (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.totalInsShares)).toNat) :
    ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧
    chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
      chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
  obtain ⟨mA, hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩ := hMkt0
  by_cases hWrtM : metaIsWritable metas mKey
  · obtain ⟨mA', hM', hMO, hMSzPost, _, hMByte, hMU16, hMU32, hMU64, hMPk⟩ :=
      commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm hjm hHitM hndM hWrtM hHdrM.1 hHdrM.2
    have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
    have hIm := slotInfo c metas signers ix df.percProgId hB hjm hndM
    rw [hOrM, hMSz0] at hIm
    have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hjm hndM MktOff.magic.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreDex := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hjm hndM MktOff.dex.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreFb := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hjm hndM MktOff.maxFrontBps.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreIns := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.insurance.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
    have hPreSt := hIm.2.2.2.2.2.2.2.2 MktOff.status.toNat (by decide)
    rw [hOrM, show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl] at hPreMag
    rw [hOrM, show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl] at hPreDex
    rw [hOrM, show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl] at hPreFb
    rw [hOrM, show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl] at hPreIns
    rw [hOrM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
    rw [show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl] at hPreSt
    have hShPos' := hShPosPost hWrtM
    have hInsPos' : 0 < (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.insurance)).toNat := by
      unfold UserSecurity.mktIns at hNavM; rw [hPreIns, hPreSh] at hNavM
      exact Nat.pos_of_ne_zero fun h0 => by
        rw [h0, Nat.zero_mul] at hNavM; have hPos := Nat.mul_pos hMInsPos hShPos'; omega
    have hNavOut : chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤
        chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
      unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty
      rw [hM', hMAcc, hMU64 MktOff.insurance.toNat (by rw [hMSz0]; decide),
          hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide),
          show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl,
          show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl]
      unfold UserSecurity.mktIns at hNavM; rw [hPreIns, hPreSh] at hNavM; exact hNavM
    refine ⟨⟨mA', hM', hMO.trans hMOwn, hMSzPost.trans hMSz0, ?_, ?_, ?_, ?_, ?_, ?_⟩, hNavOut⟩
    · rw [hMU32 MktOff.magic.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.magic.toNat = MktOff.magic from rfl, hMeta.1, hPreMag]; exact hMMag
    · rw [hMPk MktOff.dex.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.dex.toNat = MktOff.dex from rfl, readPubkey_eq_of_user hMeta.2.2.1, hPreDex]; exact hMDex
    · rw [hMByte MktOff.status.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.status.toNat = MktOff.status from rfl]
      have hStEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) =
          (serializeTx c metas signers ix df.percProgId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) + MktOff.status) := hMeta.2.1
      rw [hStEq, hPreSt]; exact hMSt
    · rw [hMU16 MktOff.maxFrontBps.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl, hFbEq, hPreFb]; exact hMFb
    · rw [hMU64 MktOff.insurance.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl]; exact hInsPos'
    · rw [hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide), show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl]; exact hShPos'
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrtM)
    exact ⟨⟨mA, by rw [hRO]; exact hMAcc, hMOwn, hMSz0, hMMag, hMDex, hMSt, hMFb, hMInsPos, hMShPos⟩,
      by unfold chainMktInsurance chainMktTotalInsShares Chain.acctOrEmpty; rw [hRO]; exact Nat.le_refl _⟩

/-- **UNIFIED FOREIGN-DEX `ChainDexConserved` BRIDGE**:
    When `df.dexKey` is unchanged and `df.vaultTokKey` is EITHER unchanged OR receives a non-decreasing
    SPL amount credit (`splBalance sPre jv ≤ splBalance sPost jv`) with unchanged header & non-amount bytes,
    `ChainDexConserved df (commitTx c metas signers sPost)` holds! -/
theorem commitTx_dex_of_unchanged_and_spl_credit
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hDex0 : ChainDexConserved df c)
    (hDexUnch : ∀ old, c.accts df.dexKey = some old →
      ∃ a', (commitTx c metas signers sPost).accts df.dexKey = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data)
    (hVaultOk :
      ∀ (j : Nat) (hj : j < metas.length),
        (metas[j]'hj).key = df.vaultTokKey →
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
        UserSecurity.splBalance (serializeTx c metas signers ix df.percProgId) p ≤ UserSecurity.splBalance sPost p ∧
        (∀ x : UInt64, inSpanNat p 253 x → ¬ inSpan (AccountView.dataPtr p + 64) 8 x →
          sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)) :
    ChainDexConserved df (commitTx c metas signers sPost) := by
  obtain ⟨dA, vA, hVp, hDA, hVA, h1, h2, h3, h4, hVInit, hVOwn, hVDel, hVNat, hFive, hBack⟩ := hDex0
  obtain ⟨dA', hd', hdo, hdd⟩ := hDexUnch dA hDA
  obtain ⟨vA', hv', hVInit', hVOwn', hVDel', hVNat', hAmtLe⟩ :=
    commitTx_spl_credit_preserves c metas signers ix df.percProgId sPost df.vaultTokKey vA hB hVA hVInit hVaultOk
  exact ⟨dA', vA', hVp, hd', hv', hdo.trans h1, by rw [hdd]; exact h2, by rw [hdd]; exact h3,
    by rw [hdd]; exact h4, hVInit', hVOwn'.trans hVOwn, hVDel'.trans hVDel, hVNat'.trans hVNat,
    by rw [hdd]; exact hFive, Nat.le_trans (by rw [hdd]; exact hBack) hAmtLe⟩

end Percolator.Verify.ChainLift
