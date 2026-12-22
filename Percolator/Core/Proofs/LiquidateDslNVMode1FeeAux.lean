import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Core.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.SplTokenSpecs

/-- A successful PDA-signed SPL `TransferChecked` CPI decrements `stackSp` by 448 and preserves
    every caller stack byte at or above the pre-call stack pointer. -/
theorem tokenTransferCheckedSigned_stackAbove_and_sp
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave progId hCpi)
    {tokProg src mint dst pda : AccountView} {amt : UInt64} {dec : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = hCpi)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 ≤ 2 ^ 64)
    (hTokId : accKey s tokProg = splTokenProgId)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧
      src.toNat + 88 + (s.readU64 (src + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧
      dst.toNat + 88 + (s.readU64 (dst + ABI.accDataLenOffset)).toNat < 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s =
      .ok () s') :
    s'.stackSp = s.stackSp - 448 ∧
    ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → x.toNat < STACK_MEM_HI.toNat → s'.mem x = s.mem x := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 pda
        storeU32 (sbuf + 32) 0 tagU32
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        SplTokenSpecs.mirrorExecTransferChecked tokProg sbuf amt dec (sbuf + 88)) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, hW0, hOk⟩
  have hs2 := storeU64_ok_elim hW0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, hW1, hOk⟩
  have hs3 := storeU64_ok_elim hW1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, hW2, hOk⟩
  have hs4 := storeU64_ok_elim hW2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, sA0, hW3, hOk⟩
  have hsA0 := storeU64_ok_elim hW3
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  have h40eq : a + 40 = a + 32 + 8 := (u64_add_assoc a 32 8).symm
  have h88eq : a + 88 = a + 32 + 56 := (u64_add_assoc a 32 56).symm
  rw [h40eq, h88eq] at hOk
  obtain ⟨sA, hASp, hAH, _, _, _, _, _, hPdaOut, hExec⟩ := pda3_stores_bind_ok (by omega) hOk
  have hsA0Eq : sA0 = writePubkey s1 a ⟨src, mint, dst, pda⟩ := by
    rw [hsA0, hs4, hs3, hs2, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := src) (v1 := mint) (v2 := dst) (v3 := pda) (s := s1) (by omega)
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s.mem x := fun x hx => by
    rw [hPdaOut x (fun hin => hx ⟨by unfold inSpanNat at hin
                                     omega,
                                  by unfold inSpanNat at hin
                                     omega⟩),
        hsA0Eq, hS4.2.2.2.2 x (fun hin => hx ⟨hin.1, by unfold inSpanNat at hin
                                                        omega⟩), hs1]
  have hAbvA := stack_preserves_above_accLo (by omega) hAOut
  have hEq0 : ∀ p, p.toNat + 8 ≤ a.toNat + 32 → sA.readU64 p = sA0.readU64 p := fun p hp =>
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
        unfold inSpan at hx
        unfold inSpanNat at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have hASpEq : sA.stackSp = a := by
    rw [hASp, hsA0Eq, hs1]
    rfl
  have hACah : sA.cpiHandler = hCpi := by
    rw [hAH, hsA0Eq, hs1]
    exact hHand
  have hTokA : accKey sA tokProg = splTokenProgId := by
    have := keyPtr_toNat_of_lt (a := tokProg) (by omega)
    unfold accKey
    exact (pk_eq_abv _ (by omega) (by omega) hAbvA).trans hTokId
  have hA1 : sA.readU64 (a + 8) = mint := by
    have hp := ptr_add (b := a) 8 8 (by omega)
    rw [hEq0 (a + 8) (by rw [hp]
                         omega), hsA0Eq]
    exact hS4.2.1
  have hA2 : sA.readU64 (a + 16) = dst := by
    have hp := ptr_add (b := a) 16 16 (by omega)
    rw [hEq0 (a + 16) (by rw [hp]
                          omega), hsA0Eq]
    exact hS4.2.2.1
  have hA3 : sA.readU64 (a + 24) = pda := by
    have hp := ptr_add (b := a) 24 24 (by omega)
    rw [hEq0 (a + 24) (by rw [hp]
                          omega), hsA0Eq]
    exact hS4.2.2.2.1
  obtain ⟨sPrep, _, _, proposedMem, _, _, hPrepOut, _, _, _, _, _, hSpPost, _, _, _,
    _, hInvDP, hInvDL, hOp12, _, hInvInfos,
    ⟨hInvMPtr, hInvMLen, hMPtrNe0, hMR0, hMR1, hMR2, hMR3⟩, hProgSpl, _, hDefOk, hMemPost⟩ :=
    SplTokenSpecs.mirrorExecTransferChecked_base hPol hACah (by rw [hASpEq]
                                                                omega) (by rw [hASpEq]
                                                                           omega)
      (by rw [hEq0 a (by omega), hsA0Eq]
          exact hS4.1) hA1 hA2 hA3
      hTokLo hTokNW hTokA hSrcOk.1 (by have := hSrcOk.2
                                       omega) hDstOk.1 (by have := hDstOk.2
                                                           omega) hExec
  have hSgB : (a + 32 + 56 == 0) = false := beq_false_of_ne fun h => by
    have := congrArg UInt64.toNat h
    rw [ptr_add 56 56 (by omega), ha32] at this
    change a.toNat + 88 = 0 at this
    omega
  simp only [hSgB, Bool.false_eq_true, ↓reduceIte] at hInvMPtr hInvMLen hMPtrNe0 hInvDP hInvDL
  simp only [hSgB, Bool.false_eq_true, ↓reduceIte] at hInvInfos hProgSpl hDefOk hMemPost
  have hSrcLenEq : sA.readU64 (src + ABI.accDataLenOffset) = s.readU64 (src + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := src) ABI.accDataLenOffset 80 (by omega)
    exact u64_eq_abv _ (by omega) (by omega) hAbvA
  have hDstLenEq : sA.readU64 (dst + ABI.accDataLenOffset) = s.readU64 (dst + ABI.accDataLenOffset) := by
    have h80 := ptr_add (b := dst) ABI.accDataLenOffset 80 (by omega)
    exact u64_eq_abv _ (by omega) (by omega) hAbvA
  let inv := decodeCpiInvocation sPrep.mem (sA.stackSp - 344) (sA.stackSp - 344 + 104) 4 (a + 32 + 56) 1
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges sPrep.slot
    sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch sPrep.unixTimestamp
    sPrep.rent sPrep.callerSlotOrigDataLens
  obtain ⟨dst', auth', hDstOr, _, _, _, _, hInvRes⟩ :=
    SplTokenSpecs.resolveDefaultCpiInfos_splTransferChecked_of_metas4 sPrep.mem proposedMem inv _ _ _ _
      hProgSpl (by rw [hInvDL]
                   decide) (by rw [hInvDP]
                               exact hOp12) hInvInfos
      hInvMLen hMPtrNe0 (by rw [hInvMPtr]
                            exact hMR0) (by rw [hInvMPtr]
                                            exact hMR1)
      (by rw [hInvMPtr]
          exact hMR2) (by rw [hInvMPtr]
                          exact hMR3) hDefOk
  rcases defaultCpiHandler_splTransferChecked_ok sPrep.mem proposedMem inv _ _ dst' auth' []
      hProgSpl (by rw [hInvDL]
                   decide) (by rw [hInvDP]
                               exact hOp12) hInvRes hDefOk with
    ⟨_, _, _, _, _, _, hSrcSz, hDstSz, _, _, _, _, _, _, _, _, hSelfEq, _⟩
  dsimp only at hSrcSz
  rw [hSrcLenEq] at hSrcSz
  have hSrcD := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDstD := dataPtr_toNat_of_lt (a := dst) (by omega)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have hSrcNW165 : src.toNat + 88 + 165 < 2 ^ 64 := by
    have := hSrcOk.2
    rwa [hSrcSz, h165] at this
  have hSpEq : sA.stackSp - 344 = s.stackSp - 448 := by
    rw [hASpEq]
    apply UInt64.toNat_inj.mp
    have : (344 : UInt64).toNat = 344 := rfl
    have : (448 : UInt64).toNat = 448 := rfl
    rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
    omega
  refine ⟨hSpPost.trans hSpEq, fun x hLoX hHiX => ?_⟩
  have hPrepS : sPrep.mem x = s.mem x := by
    have hB : (sA.stackSp - 344).toNat + 344 = a.toNat := by
      have : (344 : UInt64).toNat = 344 := rfl
      rw [hASpEq, u64_sub_toNat_noWrap (by omega)]
      omega
    exact (hPrepOut x (fun hin => by unfold inSpanNat at hin
                                     omega)).trans
      (hAOut x (fun hin => by unfold inSpanNat at hin
                              omega))
  rw [hMemPost x]
  split
  · rcases hDstOr with rfl | rfl
    · rw [hSelfEq (memEq32_self sPrep.mem (AccountView.keyPtr src))]
      exact hPrepS
    · dsimp only at hDstSz
      rw [hDstLenEq] at hDstSz
      have hDstNW165 : dst.toNat + 88 + 165 < 2 ^ 64 := by
        have := hDstOk.2
        rwa [hDstSz, h165] at this
      have hGF := defaultCpiHandler_splTransferChecked_general_frame sPrep.mem proposedMem inv
        _ _ _ auth' [] hProgSpl (by rw [hInvDL]
                                    decide) (by rw [hInvDP]
                                                exact hOp12) hInvRes hDefOk
        (by dsimp only
            rw [ptr_add 64 64 (by omega), hSrcD]
            omega)
        (by dsimp only
            rw [ptr_add 64 64 (by omega), hDstD]
            omega)
        (by dsimp only
            rw [ptr_add ABI.accLamportsOffset 72 (by omega)]
            omega)
        (by dsimp only
            rw [ptr_add ABI.accLamportsOffset 72 (by omega)]
            omega)
      have hNot1 : ¬ inSpan (AccountView.dataPtr src + 64) 65 x := fun h => by
        unfold inSpan at h
        have := ptr_add (b := AccountView.dataPtr src) 64 64 (by omega)
        omega
      have hNot2 : ¬ inSpan (AccountView.dataPtr dst + 64) 8 x := fun h => by
        unfold inSpan at h
        have := ptr_add (b := AccountView.dataPtr dst) 64 64 (by omega)
        omega
      have hNot3 : ¬ inSpan (src + ABI.accLamportsOffset) 8 x := fun h => by
        unfold inSpan at h
        have := ptr_add (b := src) ABI.accLamportsOffset 72 (by omega)
        omega
      have hNot4 : ¬ inSpan (dst + ABI.accLamportsOffset) 8 x := fun h => by
        unfold inSpan at h
        have := ptr_add (b := dst) ABI.accLamportsOffset 72 (by omega)
        omega
      exact (hGF.2.2 x hNot1 hNot2 hNot3 hNot4).trans hPrepS
  · exact hPrepS

end Percolator.Core.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
