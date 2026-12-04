/-
  Percolator.Verify.ChainCpi
  **Percolator-Specific `defaultCpiHandler` & Byte-Slice Bridges on top of `LeanSVM.Verify`**:

  All generic `AgaveTxBounds`, `txAccSpecs_nonDup_*`, `commitTx_writable_slot`,
  `readByteArray_size`, `byteArrayRead*_readByteArray`, `writeMeta/Instruction/AccountInfo_ok_spec`,
  `sysInvokeSignedC_{ok0_elim,swap_handler}`, `cpiMetaAllowsWrite_of_calleeWritable`,
  `cpiAddrWritable_of_owned_{data,dataLen}`, and `defaultCpiHandler_splTransferChecked_*_frame`
  now live directly in `LeanSVM.Verify.{CommitLift,InputCpiSpecs}`.

  This module retains ONLY:
    1. `defaultCpi_cpiCallMatcher_fails_of_op23`: proves `Percolator.Program.cpiCallMatcher`
       (Op 23 `TradeWithMatcher`) rejects under `defaultCpiHandler`.
    2. `memReadBytes_4_eq_u32ToLeBytes` & `memReadBytes_32_eq_pubkeyToBytes` (+ thin
       backwards-compatible aliases `memEq32_iff_readPubkey_eq`, `isSplTokenV1Inv_of_readPubkey`,
       `isSystemProgInv_of_zero`).

  STRICTLY PURE KERNEL LEAN: `[propext, Classical.choice, Quot.sound]` ONLY —
  ZERO `sorry`, ZERO `bv_decide`, ZERO `maxHeartbeats` bumps, ZERO warnings!
-/
import Percolator.Verify.Assumptions

namespace Percolator.Verify.ChainCpi

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open Percolator
open Percolator.Verify

/-! ===========================================================================
    SECTION 1: `Op 23` `cpiCallMatcher` REJECTION UNDER `defaultCpiHandler`
    =========================================================================== -/

private theorem bind_ok_elim {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (h : (m >>= f) s = .ok b s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok b s' :=
  (bind_ok_iff m f b s s').mp h

private theorem require_ok_elim {c : Bool} {e : UInt64} {s s' : SvmState}
    (h : SolanaM.require c e s = .ok () s') : c = true ∧ s' = s :=
  (require_ok_iff c e () s s').mp h

private theorem defaultCpiHandler_rejects_op23 (mem : UInt64 → UInt8) (inv : CpiInvocation)
    (hB0 : mem inv.dataPtr = 2) (hB1 : mem (inv.dataPtr + 1) ≠ 0) :
    (defaultCpiHandler mem inv).1 ≠ 0 := by
  have hU32Ne : ∀ v : UInt32, v.toNat < 256 → memReadU32 mem inv.dataPtr ≠ v := by
    intro v hv heq
    have hShift : ((memReadU32 mem inv.dataPtr) >>> 8).toUInt8 = mem (inv.dataPtr + 1) := by
      unfold memReadU32
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show 8 + i < 32 by omega, show 8 + i < 16 by omega,
        show ¬ (8 + i < 8) by omega, show ¬ (24 ≤ 8 + i) by omega]
    have hv8 : (v >>> 8).toUInt8 = 0 := by
      apply UInt8.toNat_inj.mp
      have hsh : (v >>> 8).toNat = v.toNat / 256 := by
        rw [UInt32.toNat_shiftRight, show (8 : UInt32).toNat % 32 = 8 by decide, Nat.shiftRight_eq_div_pow]
      rw [UInt32.toNat_toUInt8, hsh, Nat.div_eq_of_lt hv]; rfl
    rw [heq, hv8] at hShift
    exact hB1 hShift.symm
  have hNe1 : (memReadU32 mem inv.dataPtr == 1) = false := beq_false_of_ne (hU32Ne 1 (by decide))
  have hNe2 : (memReadU32 mem inv.dataPtr == 2) = false := beq_false_of_ne (hU32Ne 2 (by decide))
  have hNe8 : (memReadU32 mem inv.dataPtr == 8) = false := beq_false_of_ne (hU32Ne 8 (by decide))
  unfold defaultCpiHandler
  extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer opSys _ _ opSpl
  cases isSystem
  · simp -zeta only [Bool.false_eq_true, ↓reduceIte]
    cases isSplTokenV1
    · simp -zeta only [Bool.false_eq_true, ↓reduceIte]; decide
    · simp -zeta only [↓reduceIte]
      by_cases hLen : inv.dataLen < 1
      · simp -zeta only [hLen, ↓reduceIte]; decide
      · simp -zeta only [hLen, ↓reduceIte]
        have hop : opSpl = 2 := hB0
        rw [hop]
        simp -zeta only [show ((2 : UInt8) == 3) = false from rfl,
          show ((2 : UInt8) == 12) = false from rfl,
          show ((2 : UInt8) == 7) = false from rfl,
          show ((2 : UInt8) == 8) = false from rfl,
          show ((2 : UInt8) == 18) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        decide
  · simp -zeta only [↓reduceIte]
    by_cases hLen : inv.dataLen < 4
    · simp -zeta only [hLen, ↓reduceIte]; decide
    · simp -zeta only [hLen, ↓reduceIte]
      have h1 : (opSys == 1) = false := hNe1
      have h2 : (opSys == 2) = false := hNe2
      have h8 : (opSys == 8) = false := hNe8
      rw [h2, h8, h1]
      simp -zeta only [Bool.false_eq_true, ↓reduceIte]
      decide

/-- **OP 23 `cpiCallMatcher` UNDER `defaultCpiHandler` REJECTION (`defaultCpi_cpiCallMatcher_fails_of_op23`)**:
    In `Op 23 (TradeWithMatcher)`, `reqBuf` has byte 0 = `2` and byte 1 = `k ∈ [1..8]`.
    Under `defaultCpiHandler` (which only implements System ops 1/2/8 and SPL Token v1 ops 3/7/8/12/18),
    `memReadU32 reqBuf` has byte 1 = `k ≥ 1` (so `≥ 256 ∉ {1, 2, 8}`) and `mem reqBuf = 2 ∉ {3, 7, 8, 12, 18}`,
    so `defaultCpiHandler` ALWAYS returns `(1, mem)` and `cpiCallMatcher` rejects! -/
theorem defaultCpi_cpiCallMatcher_fails_of_op23
    (matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta : UInt64) (s s' : SvmState)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hReqDisj : ∀ x : UInt64, inSpanNat (s.stackSp - 256) 256 x → ¬ inSpanNat reqPtr 4 x)
    (hReqNW : reqPtr.toNat + 4 ≤ 2 ^ 64)
    (hB0 : s.mem reqPtr = 2)
    (hB1 : s.mem (reqPtr + 1) ≠ 0) :
    Program.cpiCallMatcher matcherProg matcherCtx extraAcc lpPfl reqPtr packedMeta s ≠ .ok () s' := by
  intro hCall
  unfold Program.cpiCallMatcher at hCall
  have hAlign256 : ((256 : UInt64) + 7) &&& (18446744073709551608 : UInt64) = 256 := by decide
  obtain ⟨buf, s1, hAlloc, hCall⟩ := bind_ok_elim hCall
  unfold stackAlloc rawStackAlloc at hAlloc; dsimp only at hAlloc; rw [hAlign256] at hAlloc
  injection hAlloc with hBufEq hs1Eq; subst hBufEq; subst hs1Eq
  have hSub256 : (s.stackSp - 256).toNat = s.stackSp.toNat - 256 :=
    u64_sub_toNat_noWrap (by have : (256 : UInt64).toNat = 256 := rfl; omega)
  have hNW256 : (s.stackSp - 256).toNat + 256 < 2 ^ 64 := by
    have : STACK_MEM_HI.toNat + 256 < 2 ^ 64 := by decide
    omega
  let Inv (st : SvmState) : Prop :=
    st.cpiHandler = defaultCpiHandler ∧
    st.mem reqPtr = 2 ∧
    st.mem (reqPtr + 1) = s.mem (reqPtr + 1)
  have hInvOf : ∀ (st1 st2 : SvmState) (off len : Nat),
      off + len ≤ 256 → Inv st1 → st2.cpiHandler = st1.cpiHandler →
      (∀ x, ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len x → st2.mem x = st1.mem x) →
      Inv st2 := by
    intro st1 st2 off len hle ⟨hc, h0, h1⟩ hc2 hfr
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hNot0 : ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len reqPtr := fun ⟨hi1, hi2⟩ =>
      hReqDisj reqPtr ⟨by omega, by omega⟩ ⟨Nat.le_refl _, by omega⟩
    have hNot1 : ¬ inSpanNat (s.stackSp - 256 + UInt64.ofNat off) len (reqPtr + 1) := fun ⟨hi1, hi2⟩ => by
      have hp1 : (reqPtr + 1).toNat = reqPtr.toNat + 1 := by
        rw [u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)]; rfl
      exact hReqDisj (reqPtr + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    exact ⟨hc2.trans hc, (hfr reqPtr hNot0).trans h0, (hfr (reqPtr + 1) hNot1).trans h1⟩
  have hInv1 : Inv { s with stackSp := s.stackSp - 256 } := ⟨hCpi, hB0, rfl⟩
  have hStepMeta : ∀ (st1 st2 : SvmState) (off : Nat) (acc : AccountView) (w sg : UInt8),
      off + 16 ≤ 256 → Inv st1 →
      CPI.writeMeta (s.stackSp - 256 + UInt64.ofNat off) acc w sg st1 = .ok () st2 → Inv st2 := by
    intro st1 st2 off acc w sg hle hI hw
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hSp := writeMeta_ok_spec _ acc w sg st1 st2 (by omega) hw
    exact hInvOf st1 st2 off 10 (by omega) hI hSp.2.1 hSp.2.2.2.2.2.2.2
  have hStepInfo : ∀ (st1 st2 : SvmState) (off : Nat) (acc : AccountView),
      off + 56 ≤ 256 → Inv st1 →
      CPI.writeAccountInfo (s.stackSp - 256 + UInt64.ofNat off) acc st1 = .ok () st2 → Inv st2 := by
    intro st1 st2 off acc hle hI hw
    have hOff : (s.stackSp - 256 + UInt64.ofNat off).toNat = (s.stackSp - 256).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have hSp := writeAccountInfo_ok_spec _ acc st1 st2 (by omega) hw
    exact hInvOf st1 st2 off 51 (by omega) hI hSp.2.1 hSp.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, s2, hwm0, hCall⟩ := bind_ok_elim hCall
  have hInv2 := hStepMeta _ s2 40 matcherCtx 1 0 (by decide) hInv1 hwm0
  obtain ⟨_, s3, hwi0, hCall⟩ := bind_ok_elim hCall
  have hInv3 := hStepInfo _ s3 88 matcherCtx (by decide) hInv2 hwi0
  have hPeel2 : ∀ (st : SvmState), Inv st →
      (do
        if (packedMeta &&& 3) ≥ 2 then
          CPI.writeMeta (s.stackSp - 256 + 40 + 16) extraAcc 0 0
          CPI.writeAccountInfo (s.stackSp - 256 + 88 + 56) extraAcc
        if (packedMeta &&& 3) == 3 then
          CPI.writeMeta (s.stackSp - 256 + 40 + 32) lpPfl 0 0
          CPI.writeAccountInfo (s.stackSp - 256 + 88 + 112) lpPfl
        CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
          (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
        let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
        SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
    have hFinal : ∀ (st : SvmState), Inv st →
        (do
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
            (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
          let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
          SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
      intro st hIst hF
      obtain ⟨_, sPre, hwix, hF⟩ := bind_ok_elim hF
      have hIxSp := writeInstruction_ok_spec _ _ _ _ _ _ st sPre (by omega) hwix
      have hInvPre := hInvOf st sPre 0 40 (by decide) hIst hIxSp.2.1 (by simpa [u64_add_0] using hIxSp.2.2.2.2.2.2.2.2.2)
      obtain ⟨rc, sPost, hCpiCall, hReq⟩ := bind_ok_elim hF
      have ⟨hRc0B, _⟩ := require_ok_elim hReq
      have hRc0 : rc = 0 := beq_iff_eq.mp hRc0B
      subst hRc0
      unfold sysInvokeSignedC at hCpiCall
      rw [hInvPre.1] at hCpiCall
      dsimp only at hCpiCall
      cases hDef : defaultCpiHandler sPre.mem
          (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated) with
      | mk r m =>
        rw [hDef] at hCpiCall
        have hr0 : r = 0 := by
          split at hCpiCall
          · cases hCpiCall
          · split at hCpiCall
            · cases hCpiCall
            · split at hCpiCall
              · injection hCpiCall
              · rename_i hne0
                by_cases hr : r = 0
                · exact hr
                · exfalso; exact hne0 (by simp [bne_iff_ne, hr])
        have hDataPtr : (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated).dataPtr = reqPtr := by
          unfold decodeCpiInvocation; dsimp only
          rw [memReadU64_eq_readU64]; exact hIxSp.2.2.2.2.2.2.2.1
        have hRej := defaultCpiHandler_rejects_op23 sPre.mem
          (decodeCpiInvocation sPre.mem (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
            sPre.callerProgramId sPre.txDataAllocated)
          (by rw [hDataPtr]; exact hInvPre.2.1)
          (by rw [hDataPtr, hInvPre.2.2]; exact hB1)
        rw [hDef] at hRej
        exact hRej hr0
    have hStep3 : ∀ (st : SvmState), Inv st →
        (do
          if (packedMeta &&& 3) == 3 then
            CPI.writeMeta (s.stackSp - 256 + 40 + 32) lpPfl 0 0
            CPI.writeAccountInfo (s.stackSp - 256 + 88 + 112) lpPfl
          CPI.writeInstruction (s.stackSp - 256) (AccountView.keyPtr matcherProg)
            (s.stackSp - 256 + 40) (packedMeta &&& 3) reqPtr (packedMeta >>> 8)
          let rc ← sysInvokeSignedC (s.stackSp - 256) (s.stackSp - 256 + 88) (packedMeta &&& 3) 0 0
          SolanaM.require (rc == 0) rc) st = .ok () s' → False := by
      intro st hIst h3
      by_cases hc3 : ((packedMeta &&& 3) == 3) = true
      · simp -zeta only [hc3, ↓reduceIte] at h3
        obtain ⟨_, sa, hwm2, h3⟩ := bind_ok_elim h3
        rw [show s.stackSp - 256 + 40 + 32 = s.stackSp - 256 + UInt64.ofNat 72 by rw [UInt64.add_assoc]; rfl] at hwm2
        have hIa := hStepMeta st sa 72 lpPfl 0 0 (by decide) hIst hwm2
        obtain ⟨_, sb, hwi2, h3⟩ := bind_ok_elim h3
        rw [show s.stackSp - 256 + 88 + 112 = s.stackSp - 256 + UInt64.ofNat 200 by rw [UInt64.add_assoc]; rfl] at hwi2
        exact hFinal sb (hStepInfo sa sb 200 lpPfl (by decide) hIa hwi2) h3
      · simp -zeta only [hc3, Bool.false_eq_true, ↓reduceIte] at h3
        exact hFinal st hIst h3
    intro st hIst h2
    by_cases hc2 : (packedMeta &&& 3) ≥ 2
    · simp -zeta only [hc2, ↓reduceIte] at h2
      obtain ⟨_, sa, hwm1, h2⟩ := bind_ok_elim h2
      rw [show s.stackSp - 256 + 40 + 16 = s.stackSp - 256 + UInt64.ofNat 56 by rw [UInt64.add_assoc]; rfl] at hwm1
      have hIa := hStepMeta st sa 56 extraAcc 0 0 (by decide) hIst hwm1
      obtain ⟨_, sb, hwi1, h2⟩ := bind_ok_elim h2
      rw [show s.stackSp - 256 + 88 + 56 = s.stackSp - 256 + UInt64.ofNat 144 by rw [UInt64.add_assoc]; rfl] at hwi1
      exact hStep3 sb (hStepInfo sa sb 144 extraAcc (by decide) hIa hwi1) h2
    · simp -zeta only [hc2, ↓reduceIte] at h2
      exact hStep3 st hIst h2
  exact hPeel2 s3 hInv3 hCall

/-! ===========================================================================
    SECTION 2: THIN ALIASES & `memReadBytes` LE-BYTE BRIDGES
    =========================================================================== -/

/-- Alias to `LeanSVM.Verify.memEq32_iff_readPubkey`. -/
theorem memEq32_iff_readPubkey_eq (s : SvmState) (p q : UInt64) :
    memEq32 s.mem p q = true ↔ LeanSVM.Verify.readPubkey s p = LeanSVM.Verify.readPubkey s q :=
  memEq32_iff_readPubkey s p q

/-- Alias to `LeanSVM.Verify.isSplTokenV1Inv_iff_readPubkey`. -/
theorem isSplTokenV1Inv_of_readPubkey (s : SvmState) (inv : CpiInvocation)
    (h : LeanSVM.Verify.readPubkey s inv.progKeyPtr = splTokenProgId) :
    isSplTokenV1Inv s.mem inv :=
  (isSplTokenV1Inv_iff_readPubkey s inv).mpr h

/-- Alias to `LeanSVM.Verify.isSystemProgInv_iff_readPubkey`. -/
theorem isSystemProgInv_of_zero (s : SvmState) (inv : CpiInvocation)
    (h : LeanSVM.Verify.readPubkey s inv.progKeyPtr = Pubkey.zero) :
    isSystemProgInv s.mem inv :=
  (isSystemProgInv_iff_readPubkey s inv).mpr h

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) (a b : Nat) :
    memReadBytes mem p (a + b) = memReadBytes mem p a ++ memReadBytes mem (p + UInt64.ofNat a) b := by
  induction a generalizing p with
  | zero => simp [memReadBytes]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    unfold memReadBytes
    simp only [List.cons_append, List.cons.injEq, true_and]
    rw [ih (p + 1), u64_add_assoc]
    have hEq : (1 : UInt64) + UInt64.ofNat a = UInt64.ofNat (a + 1) := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_comm]
    rw [hEq]; cases b <;> rfl

private theorem bv_getLsbD_of_ge {n : Nat} (v : BitVec n) (i : Nat) (hi : n ≤ i) :
    v.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem u32_byte1 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega, show 8 + k < 16 by omega,
    show ¬ (24 ≤ 8 + k) by omega]

private theorem u32_byte2 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 16).toUInt8 = b2 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 16 + k < 32 by omega, show ¬ (16 + k < 8) by omega, show ¬ (16 + k < 16) by omega,
    show 16 + k < 24 by omega,
    bv_getLsbD_of_ge b0.toBitVec (16 + k) (by omega),
    bv_getLsbD_of_ge b1.toBitVec (16 + k - 8) (by omega)]

private theorem u32_byte3 (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24) >>> 24).toUInt8 = b3 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk, show 24 + k < 32 by omega, show ¬ (24 + k < 8) by omega, show ¬ (24 + k < 16) by omega,
    show ¬ (24 + k < 24) by omega,
    bv_getLsbD_of_ge b0.toBitVec (24 + k) (by omega),
    bv_getLsbD_of_ge b1.toBitVec (24 + k - 8) (by omega),
    bv_getLsbD_of_ge b2.toBitVec (24 + k - 16) (by omega)]

private theorem u64_lo_byte (lo hi : UInt32) (sh : UInt64) (hsh : sh.toNat ≤ 24) :
    ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> sh).toUInt8 =
      (lo >>> sh.toUInt32).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsh64 : sh.toNat % 64 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  have hsh32 : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  simp [hk, hsh64, hsh32, show sh.toNat + k < 64 by omega, show sh.toNat + k < 32 by omega]

private theorem u64_hi_byte (lo hi : UInt32) (sh : UInt64) (hshLo : 32 ≤ sh.toNat) (hshHi : sh.toNat ≤ 56) :
    ((lo.toUInt64 ||| hi.toUInt64 <<< 32) >>> sh).toUInt8 =
      (hi >>> UInt32.ofNat (sh.toNat - 32)).toUInt8 := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hsh64 : sh.toNat % 64 = sh.toNat := Nat.mod_eq_of_lt (by omega)
  have hmod : (sh.toNat - 32) % 32 = sh.toNat - 32 := Nat.mod_eq_of_lt (by omega)
  simp [hk, hsh64, hmod, show sh.toNat + k < 64 by omega, show ¬ (sh.toNat + k < 32) by omega,
    show sh.toNat - 32 + k < 32 by omega, show sh.toNat + k - 32 = sh.toNat - 32 + k by omega,
    bv_getLsbD_of_ge lo.toBitVec (sh.toNat + k) (by omega)]

/-- Bridge: `memReadBytes mem p 4 = u32ToLeBytes (s.readU32 p)`. -/
theorem memReadBytes_4_eq_u32ToLeBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 4 = u32ToLeBytes (s.readU32 p) := by
  have h1 : p + 1 + 1 = p + 2 := u64_add_assoc p 1 1
  have h2 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  simp only [memReadBytes, u32ToLeBytes, SvmState.readU32, h1, h2, List.cons.injEq, and_true]
  exact ⟨(u32_byte0 _ _ _ _).symm, (u32_byte1 _ _ _ _).symm, (u32_byte2 _ _ _ _).symm, (u32_byte3 _ _ _ _).symm⟩

private theorem memReadBytes_8_eq_u64ToLeBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) := by
  have h1 : p + 1 + 1 = p + 2 := u64_add_assoc p 1 1
  have h2 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  have h3 : p + 3 + 1 = p + 4 := u64_add_assoc p 3 1
  have h4 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have h5 : p + 5 + 1 = p + 6 := u64_add_assoc p 5 1
  have h6 : p + 6 + 1 = p + 7 := u64_add_assoc p 6 1
  have h42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have h43 : p + 4 + 3 = p + 7 := u64_add_assoc p 4 3
  simp only [memReadBytes, u64ToLeBytes, h1, h2, h3, h4, h5, h6, List.cons.injEq, and_true]
  unfold SvmState.readU64
  have hb0 : ((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32).toUInt8 = s.mem p := by
    have := u64_lo_byte (s.readU32 p) (s.readU32 (p + 4)) 0 (by decide)
    simp only [UInt64.shiftRight_zero, show (0 : UInt64).toUInt32 = 0 from rfl, UInt32.shiftRight_zero] at this
    rw [this]; unfold SvmState.readU32; exact u32_byte0 _ _ _ _
  have hb1 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 8).toUInt8 = s.mem (p + 1) := by
    rw [u64_lo_byte _ _ 8 (by decide)]; unfold SvmState.readU32; exact u32_byte1 _ _ _ _
  have hb2 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 16).toUInt8 = s.mem (p + 2) := by
    rw [u64_lo_byte _ _ 16 (by decide)]; unfold SvmState.readU32; exact u32_byte2 _ _ _ _
  have hb3 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 24).toUInt8 = s.mem (p + 3) := by
    rw [u64_lo_byte _ _ 24 (by decide)]; unfold SvmState.readU32; exact u32_byte3 _ _ _ _
  have hb4 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 32).toUInt8 = s.mem (p + 4) := by
    rw [u64_hi_byte _ _ 32 (by decide) (by decide)]; unfold SvmState.readU32
    simp only [show (32 : UInt64).toNat - 32 = 0 from rfl, show UInt32.ofNat 0 = 0 from rfl, UInt32.shiftRight_zero]
    exact u32_byte0 _ _ _ _
  have hb5 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 40).toUInt8 = s.mem (p + 5) := by
    rw [u64_hi_byte _ _ 40 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte1 _ _ _ _
  have hb6 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 48).toUInt8 = s.mem (p + 6) := by
    rw [u64_hi_byte _ _ 48 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte2 _ _ _ _
  have hb7 : (((s.readU32 p).toUInt64 ||| (s.readU32 (p + 4)).toUInt64 <<< 32) >>> 56).toUInt8 = s.mem (p + 7) := by
    rw [u64_hi_byte _ _ 56 (by decide) (by decide)]; unfold SvmState.readU32
    rw [h4, h42, h43]; exact u32_byte3 _ _ _ _
  exact ⟨hb0.symm, hb1.symm, hb2.symm, hb3.symm, hb4.symm, hb5.symm, hb6.symm, hb7.symm⟩

/-- Bridge: `memReadBytes mem p 32 = pubkeyToBytes (LeanSVM.Verify.readPubkey s p)`. -/
theorem memReadBytes_32_eq_pubkeyToBytes (s : SvmState) (p : UInt64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (LeanSVM.Verify.readPubkey s p) := by
  have h32 : (32 : Nat) = 8 + (8 + (8 + 8)) := rfl
  rw [h32, memReadBytes_add, memReadBytes_add, memReadBytes_add,
      show p + UInt64.ofNat 8 = p + 8 from rfl,
      show p + 8 + UInt64.ofNat 8 = p + 16 by rw [u64_add_assoc]; rfl,
      show p + 16 + UInt64.ofNat 8 = p + 24 by rw [u64_add_assoc]; rfl,
      memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes,
      memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes]
  unfold pubkeyToBytes LeanSVM.Verify.readPubkey
  simp [List.append_assoc]

end Percolator.Verify.ChainCpi
