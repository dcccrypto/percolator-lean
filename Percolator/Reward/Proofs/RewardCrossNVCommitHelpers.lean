import Percolator.Reward.Proofs.RewardCrossNVCore

/-!
# Percolator.Reward.Proofs.RewardCrossNVCommitHelpers

Byte-level readback and header/read-only preservation lemmas for `commitCpiCalleeWritable`,
used by `RewardCrossNVCommit` to lift `cross_coreClaimRewardCpi_step` into `CoreClaimRewardCpi`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)

private theorem bv_getLsbD_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  simp [BitVec.getLsbD,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hi))]

private theorem u32_pack_byte (a0 a1 a2 a3 : UInt8) (k : Nat) (hk : k < 4) :
    let w : UInt32 :=
      a0.toUInt32 ||| a1.toUInt32 <<< 8 ||| a2.toUInt32 <<< 16 ||| a3.toUInt32 <<< 24
    (w >>> UInt32.ofNat (8 * k)).toUInt8 = [a0, a1, a2, a3][k]'(by omega) := by
  dsimp only
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rcases k with _ | _ | _ | _ | k
  · simp
  · simp [show 8 + i < 32 by omega, show ¬ (8 + i < 8) by omega,
      show 8 + i < 16 by omega, show 8 + i < 24 by omega, hi]
  · simp [show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega,
      show 16 + i < 24 by omega, bv_getLsbD_ge a0.toBitVec (i := 16 + i) (by omega),
      bv_getLsbD_ge a1.toBitVec (i := 16 + i - 8) (by omega), hi]
  · simp [show 24 + i < 32 by omega, show ¬ (24 + i < 16) by omega,
      show ¬ (24 + i < 24) by omega, bv_getLsbD_ge a0.toBitVec (i := 24 + i) (by omega),
      bv_getLsbD_ge a1.toBitVec (i := 24 + i - 8) (by omega),
      bv_getLsbD_ge a2.toBitVec (i := 24 + i - 16) (by omega), hi]
  · omega

private theorem u64_lo_hi_byte (lo hi : UInt32) (k : Nat) (hk : k < 8) :
    let w : UInt64 := lo.toUInt64 ||| hi.toUInt64 <<< 32
    u64Byte w k =
      if k < 4 then (lo >>> UInt32.ofNat (8 * k)).toUInt8
      else (hi >>> UInt32.ofNat (8 * (k - 4))).toUInt8 := by
  dsimp only
  unfold u64Byte
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi8
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [show i < 32 by omega]
  · simp [show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  · simp [show 16 + i < 32 by omega, show 16 + i < 64 by omega]
  · simp [show 24 + i < 32 by omega, show 24 + i < 64 by omega]
  · simp [show ¬ (32 + i < 32) by omega, show 32 + i < 64 by omega]
  · simp [show ¬ (40 + i < 32) by omega, show 40 + i < 64 by omega,
      show 40 + i - 32 = 8 + i by omega, bv_getLsbD_ge lo.toBitVec (i := 40 + i) (by omega)]
  · simp [show ¬ (48 + i < 32) by omega, show 48 + i < 64 by omega,
      show 48 + i - 32 = 16 + i by omega, bv_getLsbD_ge lo.toBitVec (i := 48 + i) (by omega)]
  · simp [show ¬ (56 + i < 32) by omega, show 56 + i < 64 by omega,
      show 56 + i - 32 = 24 + i by omega, bv_getLsbD_ge lo.toBitVec (i := 56 + i) (by omega)]
  · omega

private theorem u64_pack_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Nat) (hk : k < 8) :
    let lo : UInt32 :=
      b0.toUInt32 ||| b1.toUInt32 <<< 8 ||| b2.toUInt32 <<< 16 ||| b3.toUInt32 <<< 24
    let hi : UInt32 :=
      b4.toUInt32 ||| b5.toUInt32 <<< 8 ||| b6.toUInt32 <<< 16 ||| b7.toUInt32 <<< 24
    let w : UInt64 := lo.toUInt64 ||| hi.toUInt64 <<< 32
    u64Byte w k = [b0, b1, b2, b3, b4, b5, b6, b7][k]'(by omega) := by
  dsimp only
  rw [u64_lo_hi_byte _ _ k hk]
  split
  · rename_i hLt
    rw [u32_pack_byte b0 b1 b2 b3 k hLt]
    rcases k with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  · rename_i hGe
    rw [u32_pack_byte b4 b5 b6 b7 (k - 4) (by omega)]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

theorem u64Byte_memReadU64 (m : UInt64 → UInt8) (p : UInt64) (k : Nat) (hk : k < 8) :
    u64Byte (memReadU64 m p) k = m (p + UInt64.ofNat k) := by
  have h5 : p + 4 + 1 = p + 5 := by
    rw [UInt64.add_assoc]
    rfl
  have h6 : p + 4 + 2 = p + 6 := by
    rw [UInt64.add_assoc]
    rfl
  have h7 : p + 4 + 3 = p + 7 := by
    rw [UInt64.add_assoc]
    rfl
  unfold memReadU64 memReadU32
  have h := u64_pack_byte (m p) (m (p + 1)) (m (p + 2)) (m (p + 3))
    (m (p + 4)) (m (p + 4 + 1)) (m (p + 4 + 2)) (m (p + 4 + 3)) k hk
  rw [h]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [show (UInt64.ofNat 0 : UInt64) = 0 from rfl]
  · rfl
  · rfl
  · rfl
  · rfl
  · exact congrArg m h5
  · exact congrArg m h6
  · exact congrArg m h7
  · omega

theorem byte_of_memReadU64_eq {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hEq : memReadU64 m1 p = memReadU64 m2 p) {k : Nat} (hk : k < 8) :
    m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) := by
  rw [← u64Byte_memReadU64 m1 p k hk, ← u64Byte_memReadU64 m2 p k hk, hEq]

theorem byte_of_memReadPubkey_eq {m1 m2 : UInt64 → UInt8} {p : UInt64}
    (hEq : memReadPubkey m1 p = memReadPubkey m2 p) {k : Nat} (hk : k < 32) :
    m1 (p + UInt64.ofNat k) = m2 (p + UInt64.ofNat k) := by
  unfold memReadPubkey at hEq
  injection hEq with h0 h1 h2 h3
  have hAdd (a b : Nat) (hLt : a + b < 2 ^ 64) :
      p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [u64_add_ofNat_toNat_noWrap (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega), UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases c0 : k < 8
  · exact byte_of_memReadU64_eq h0 c0
  · by_cases c1 : k < 16
    · have h := byte_of_memReadU64_eq h1 (k := k - 8) (by omega)
      have hp : p + 8 + UInt64.ofNat (k - 8) = p + UInt64.ofNat k := by
        simpa [show 8 + (k - 8) = k by omega] using hAdd 8 (k - 8) (by omega)
      rwa [hp] at h
    · by_cases c2 : k < 24
      · have h := byte_of_memReadU64_eq h2 (k := k - 16) (by omega)
        have hp : p + 16 + UInt64.ofNat (k - 16) = p + UInt64.ofNat k := by
          simpa [show 16 + (k - 16) = k by omega] using hAdd 16 (k - 16) (by omega)
        rwa [hp] at h
      · have h := byte_of_memReadU64_eq h3 (k := k - 24) (by omega)
        have hp : p + 24 + UInt64.ofNat (k - 24) = p + UInt64.ofNat k := by
          simpa [show 24 + (k - 24) = k by omega] using hAdd 24 (k - 24) (by omega)
        rwa [hp] at h

theorem ptr_add_ofNat_eq' {base off : UInt64} {k : Nat}
    (h : off.toNat + k < 2 ^ 64) :
    base + off + UInt64.ofNat k = base + UInt64.ofNat (off.toNat + k) := by
  rw [UInt64.add_assoc]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem commitCpiCalleeWritable_ro_self {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs' : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length)
    (hRO : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = false)
    (x : UInt64)
    (hx : (x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
        (views[i]'(geom.lenEq ▸ hi)).toNat ≤ x.toNat) ∨
      ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) :
    commitCpiCalleeWritable origMem inv cs' x = origMem x := by
  unfold commitCpiCalleeWritable
  rw [hRes]
  dsimp only
  exact commitCpiCalleeWritableGo_skip geom hi hx 0 resolved
    (cpiCalleeAccSpecsOf origMem inv resolved) origMem
    (fun u hu => ⟨by omega, by simp, by
      by_cases hEq : u = i
      · subst hEq
        exact Or.inr (by simpa using hRO)
      · exact Or.inl (by omega)⟩)
    (fun u hu => specs_nonDup_of_nodup hNd u (by
      rw [cpiCalleeAccSpecsOf_length] at hu
      exact hu))

theorem commitCpiCalleeWritable_wr_header_unchanged {origMem : UInt64 → UInt8}
    {inv : CpiInvocation} {sCallee t : SvmState} {resolved : List CpiAccountInfo}
    {views : List AccountView}
    (hRes : resolveCpiInfos origMem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey origMem)).Nodup)
    (geom : CpiSlotsGeom resolved views)
    (hValid : ValidSerializedInput sCallee ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) 9)
    (hDataFr : MemStackOr sCallee t (DataByte ACC_MEM_LO (cpiCalleeAccSpecs origMem inv)))
    {i : Nat} (hi : i < resolved.length)
    (hW : cpiMetaAllowsWrite origMem inv (resolved[i]'hi) = true)
    (hInfoLen : memReadU64 origMem ((resolved[i]'hi).infoPtr + 16) = (resolved[i]'hi).dataLen)
    (hLamLen : (resolved[i]'hi).dataLen = memReadU64 origMem ((resolved[i]'hi).lamportsPtr + 8))
    (x : UInt64)
    (hx : (x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 88 ∧
        (views[i]'(geom.lenEq ▸ hi)).toNat ≤ x.toNat) ∨
      ((resolved[i]'hi).infoPtr.toNat + 16 ≤ x.toNat ∧ x.toNat < (resolved[i]'hi).infoPtr.toNat + 24)) :
    commitCpiCalleeWritable origMem inv t x = origMem x := by
  have hSpecLen : (cpiCalleeAccSpecs origMem inv).length = resolved.length :=
    cpiCalleeAccSpecs_length hRes
  have hSpecOf : cpiCalleeAccSpecs origMem inv = cpiCalleeAccSpecsOf origMem inv resolved := by
    simp [cpiCalleeAccSpecs, hRes]
  have hiS : i < (cpiCalleeAccSpecs origMem inv).length := hSpecLen ▸ hi
  have hFull' : ((cpiCalleeAccSpecsOf origMem inv resolved)[i]'(by
    rw [cpiCalleeAccSpecsOf_length]
    exact hi)).isDup = false := specs_nonDup_of_nodup hNd i hi
  have hFull : ((cpiCalleeAccSpecs origMem inv)[i]'hiS).isDup = false := by
    simpa [hSpecOf] using hFull'
  have hSpecEq : (cpiCalleeAccSpecs origMem inv)[i]'hiS = cpiCalleeAccSpec origMem inv (resolved[i]'hi) := by
    have hEq := cpiCalleeAccSpecsOf_nonDup_eq origMem inv resolved hi hFull'
    simpa [hSpecOf] using hEq
  have hVal := hValid.slotsValid i hiS
  unfold ValidAccSlot at hVal
  rw [hFull] at hVal
  simp only [Bool.false_eq_true, ↓reduceIte] at hVal
  have hHdr := data_headers hValid hDataFr hiS hFull
  have hRB := commitCpiCalleeWritable_slot_readback (cs' := t) hRes hNd geom hi hW
  have shI := geom.shape i hi
  obtain ⟨owNW, lmNW, lnNW, dtNW, ipNW⟩ := shI.ptrs
  have aNW := shI.accNW
  have aLo := shI.accLo
  have iHi := shI.infoHi
  have sLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hT_lam : t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accLamportsOffset) =
      memReadU64 origMem (resolved[i]'hi).lamportsPtr := by
    rw [hHdr.lamports, hVal.2.2.2.2.2.2.1, hSpecEq]
    rfl
  have hT_len : t.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accDataLenOffset) =
      (resolved[i]'hi).dataLen := by
    rw [hHdr.dataLen, hVal.2.2.2.2.2.2.2.1, hSpecEq]
    rfl
  have hT_own : readPubkey t (ownerPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)) =
      memReadPubkey origMem (resolved[i]'hi).ownerPtr := by
    change accOwner t (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) = _
    rw [hHdr.owner]
    change readPubkey sCallee (ownerPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)) = _
    rw [hVal.2.2.2.2.2.1, hSpecEq]
    rfl
  rcases hx with ⟨hxHi, hxLo⟩ | ⟨hxLo, hxHi⟩
  · by_cases c40 : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 40
    · have hCm := commitCpiCalleeWritableGo_at (origMem := origMem) (inv := inv) (cs' := t) geom
        0 resolved (cpiCalleeAccSpecsOf origMem inv resolved) origMem i hi
        (by
          rw [cpiCalleeAccSpecsOf_length]
          exact hi) (by omega) (by omega)
        (fun u hu => by simp) (fun u hu => specs_nonDup_of_nodup hNd u (by
          rw [cpiCalleeAccSpecsOf_length] at hu
          exact hu))
      have hSelf : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 88 + (resolved[i]'hi).dataLen.toNat ∧
          (views[i]'(geom.lenEq ▸ hi)).toNat ≤ x.toNat := ⟨by omega, hxLo⟩
      have hAt : commitCpiCalleeWritable origMem inv t x =
          commitOneCpiAccount origMem inv t (accPtr ACC_MEM_LO (cpiCalleeAccSpecsOf origMem inv resolved) i)
            (resolved[i]'hi)
            (commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) t 0
              (resolved.take i) ((cpiCalleeAccSpecsOf origMem inv resolved).take i) origMem) x := by
        unfold commitCpiCalleeWritable
        rw [hRes]
        dsimp only
        simpa [Nat.zero_add] using hCm x (by simpa [Nat.zero_add] using Or.inl hSelf)
      have hSkip : commitCpiCalleeWritableGo origMem inv (cpiCalleeAccSpecsOf origMem inv resolved) t 0
          (resolved.take i) ((cpiCalleeAccSpecsOf origMem inv resolved).take i) origMem x = origMem x := by
        refine commitCpiCalleeWritableGo_skip geom hi (Or.inl hSelf) 0 _ _ origMem (fun u hu => ?_) (fun u hu => ?_)
        · rw [List.length_take] at hu
          refine ⟨by omega, by simp [List.getElem_take], Or.inl (by omega)⟩
        · rw [List.length_take, cpiCalleeAccSpecsOf_length] at hu
          simpa [List.getElem_take] using specs_nonDup_of_nodup hNd u (by omega)
      rw [hAt]
      unfold commitOneCpiAccount
      rw [hW]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true (show (resolved[i]'hi).lamportsPtr.toNat + 8 ≤ 2 ^ 64 by omega)]
      have hOutL : ¬ inSpan (resolved[i]'hi).lamportsPtr 8 x := fun h => by
        unfold inSpan at h
        omega
      have hOutD : ¬ inSpanNat (resolved[i]'hi).dataPtr (resolved[i]'hi).dataLen.toNat x := fun h => by
        unfold inSpanNat at h
        omega
      have hOutLn : ¬ inSpanNat ((resolved[i]'hi).lamportsPtr + 8) 8 x := fun h => by
        unfold inSpanNat at h
        omega
      have hOutIn : ¬ inSpanNat ((resolved[i]'hi).infoPtr + 16) 8 x := fun h => by
        unfold inSpanNat at h
        omega
      have hOutOw : ¬ inSpanNat (resolved[i]'hi).ownerPtr 32 x := fun h => by
        unfold inSpanNat at h
        omega
      rw [memWriteU64_outside _ _ _ _ (by omega) hOutL, memPatchRange_outside _ _ _ _ _ _ hOutD,
        memPatchRange_outside _ _ _ _ _ _ hOutLn, memPatchRange_outside _ _ _ _ _ _ hOutIn,
        memPatchRange_outside _ _ _ _ _ _ hOutOw, hSkip]
    · by_cases c72 : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 72
      · let k := x.toNat - (resolved[i]'hi).ownerPtr.toNat
        have hxEq : x = (resolved[i]'hi).ownerPtr + UInt64.ofNat k := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        have hPropOwn : memReadPubkey (commitCpiCalleeWritable origMem inv t) (resolved[i]'hi).ownerPtr =
            memReadPubkey origMem (resolved[i]'hi).ownerPtr := by
          have h1 : memReadPubkey (commitCpiCalleeWritable origMem inv t) (resolved[i]'hi).ownerPtr =
              readPubkey t (ownerPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i)) := by
            unfold memReadPubkey readPubkey
            have hW8 (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
                memReadU64 (commitCpiCalleeWritable origMem inv t) ((resolved[i]'hi).ownerPtr + off) =
                  t.readU64 (ownerPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i) + off) := by
              have hEq8 : memReadU64 (commitCpiCalleeWritable origMem inv t) ((resolved[i]'hi).ownerPtr + off) =
                  memReadU64 t.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accOwnerOffset + off) :=
                memReadU64_eq_of_8bytes_ptrs fun j hj => by
                  have h1' : (resolved[i]'hi).ownerPtr + off + UInt64.ofNat j =
                      (resolved[i]'hi).ownerPtr + UInt64.ofNat (off.toNat + j) := ptr_add_ofNat_eq' (by omega)
                  have h2' : accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accOwnerOffset + off +
                        UInt64.ofNat j =
                      accPtr ACC_MEM_LO (cpiCalleeAccSpecs origMem inv) i + ABI.accOwnerOffset +
                        UInt64.ofNat (off.toNat + j) := by
                    rw [UInt64.add_assoc]
                    congr 1
                    apply UInt64.toNat_inj.mp
                    rw [u64_add_ofNat_toNat_noWrap (by omega), UInt64.toNat_ofNat',
                      Nat.mod_eq_of_lt (by omega)]
                  rw [h1', h2']
                  exact hRB.2.2.2.1 (off.toNat + j) (by omega)
              exact hEq8.trans (memReadU64_eq_readU64 t _)
            have h0 := hW8 0 (by decide)
            simp only [UInt64.add_zero] at h0
            rw [h0, hW8 8 (by decide), hW8 16 (by decide), hW8 24 (by decide)]
          exact h1.trans hT_own
        rw [hxEq]
        exact byte_of_memReadPubkey_eq hPropOwn (by omega)
      · by_cases c80 : x.toNat < (views[i]'(geom.lenEq ▸ hi)).toNat + 80
        · let k := x.toNat - (resolved[i]'hi).lamportsPtr.toNat
          have hxEq : x = (resolved[i]'hi).lamportsPtr + UInt64.ofNat k := by
            apply UInt64.toNat_inj.mp
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega
          rw [hxEq]
          exact byte_of_memReadU64_eq (hRB.1.trans hT_lam) (by omega)
        · let k := x.toNat - ((resolved[i]'hi).lamportsPtr + 8).toNat
          have hxEq : x = (resolved[i]'hi).lamportsPtr + 8 + UInt64.ofNat k := by
            apply UInt64.toNat_inj.mp
            rw [u64_add_ofNat_toNat_noWrap (by omega)]
            omega
          rw [hxEq]
          exact byte_of_memReadU64_eq (hRB.2.2.1.trans (hT_len.trans hLamLen)) (by omega)
  · let k := x.toNat - ((resolved[i]'hi).infoPtr + 16).toNat
    have hxEq : x = (resolved[i]'hi).infoPtr + 16 + UInt64.ofNat k := by
      apply UInt64.toNat_inj.mp
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega
    rw [hxEq]
    exact byte_of_memReadU64_eq (hRB.2.1.trans (hT_len.trans hInfoLen.symm)) (by omega)

end Percolator.Reward.Proofs
