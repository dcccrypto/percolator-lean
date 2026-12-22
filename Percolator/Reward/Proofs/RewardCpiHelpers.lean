import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import Percolator.Reward.Proofs.RewardHelpers

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem defaultCpi_op12_is_spl (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (hOp : mem inv.dataPtr = 12) (hOk : defaultCpiHandler mem inv = (0, mem')) :
    isSplTokenV1Inv mem inv := by
  have hNe : ∀ k : UInt32, k.toUInt8 ≠ 12 → memReadU32 mem inv.dataPtr ≠ k := by
    intro k hk hEq
    exact hk (by rw [← hEq, memReadU32_toUInt8, hOp])
  unfold defaultCpiHandler at hOk
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none =>
    rw [hRes] at hOk
    cases hOk
  | some resolved =>
    rw [hRes] at hOk
    dsimp only at hOk
    by_cases hSys : (memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
        memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24) == 0) = true
    · rw [ite_eq_left hSys] at hOk
      by_cases hLen : inv.dataLen < 4
      · rw [ite_eq_left hLen] at hOk
        cases hOk
      · rw [ite_eq_right hLen,
          ite_eq_right (fun h => hNe 2 (by decide) (beq_iff_eq.mp h)),
          ite_eq_right (fun h => hNe 8 (by decide) (beq_iff_eq.mp h)),
          ite_eq_right (fun h => hNe 1 (by decide) (beq_iff_eq.mp h))] at hOk
        cases hOk
    · rw [ite_eq_right hSys] at hOk
      by_cases hSpl : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hSpl
        exact ⟨hSpl.1.1.1, hSpl.1.1.2, hSpl.1.2, hSpl.2⟩
      · rw [ite_eq_right hSpl] at hOk
        cases hOk

theorem tcs_stack_prefix {tok src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag keySeedPtr bump s = .ok () s') :
    ∃ sbuf s15 sv0 mv0 dv0 av0,
      s15.cpiHandler = defaultCpiHandler ∧ s15.stackSp = sbuf ∧
      344 ≤ sbuf.toNat ∧ sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s15.mem x = s.mem x) ∧
      (do
        let buf ← stackAlloc 344
        storeU8 (buf + 328) 0 12
        storeU64 (buf + 328) 1 amt
        storeU8 (buf + 328) 9 dec
        CPI.writeMeta (buf + 40) sv0 1 0
        CPI.writeMeta (buf + 40 + 16) mv0 0 0
        CPI.writeMeta (buf + 40 + 32) dv0 1 0
        CPI.writeMeta (buf + 40 + 48) av0 0 1
        CPI.writeAccountInfo (buf + 104) sv0
        CPI.writeAccountInfo (buf + 104 + 56) mv0
        CPI.writeAccountInfo (buf + 104 + 112) dv0
        CPI.writeAccountInfo (buf + 104 + 168) av0
        CPI.writeInstruction buf (keyPtr tok) (buf + 40) 4 (buf + 328) 10
        let signersLen : UInt64 := if (sbuf + 88) == 0 then 0 else 1
        let rc ← sysInvokeSignedC buf (buf + 104) 4 (sbuf + 88) signersLen
        SolanaM.require (rc == 0) rc) s15 = .ok () s' := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hDef : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 src
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 auth
        storeU32 (sbuf + 32) 0 tag
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        let s0 ← loadU64 sbuf 0
        let m0 ← loadU64 sbuf 8
        let d0 ← loadU64 sbuf 16
        let a0 ← loadU64 sbuf 24
        let buf ← stackAlloc 344
        storeU8 (buf + 328) 0 12
        storeU64 (buf + 328) 1 amt
        storeU8 (buf + 328) 9 dec
        CPI.writeMeta (buf + 40) s0 1 0
        CPI.writeMeta (buf + 40 + 16) m0 0 0
        CPI.writeMeta (buf + 40 + 32) d0 1 0
        CPI.writeMeta (buf + 40 + 48) a0 0 1
        CPI.writeAccountInfo (buf + 104) s0
        CPI.writeAccountInfo (buf + 104 + 56) m0
        CPI.writeAccountInfo (buf + 104 + 112) d0
        CPI.writeAccountInfo (buf + 104 + 168) a0
        CPI.writeInstruction buf (keyPtr tok) (buf + 40) 4 (buf + 328) 10
        let signersLen : UInt64 := if (sbuf + 88) == 0 then 0 else 1
        let rc ← sysInvokeSignedC buf (buf + 104) 4 (sbuf + 88) signersLen
        SolanaM.require (rc == 0) rc) := rfl
  rw [hDef] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sbuf, s1, hAl1, hOk⟩
  have ⟨hSb, hSbHi, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAl1
  have hStepU64 {a off v : UInt64} {u w : SvmState} (hSt : storeU64 a off v u = .ok () w)
      (hOff : a.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat)
      (hPre : u.cpiHandler = defaultCpiHandler ∧ u.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      w.cpiHandler = defaultCpiHandler ∧ w.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = s.mem x := by
    have hs := storeU64_ok_elim hSt
    subst hs
    refine ⟨hPre.1, hPre.2.1, fun x hx => ?_⟩
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans (hPre.2.2 x hx)
  have hStepU32 {a off : UInt64} {v : UInt32} {u w : SvmState} (hSt : storeU32 a off v u = .ok () w)
      (hOff : a.toNat + off.toNat + 4 ≤ STACK_MEM_HI.toNat)
      (hPre : u.cpiHandler = defaultCpiHandler ∧ u.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      w.cpiHandler = defaultCpiHandler ∧ w.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = s.mem x := by
    have hs := storeU32_ok_elim hSt
    subst hs
    refine ⟨hPre.1, hPre.2.1, fun x hx => ?_⟩
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hA2 : (a + off + 2).toNat = (a + off).toNat + 2 := u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
    have hNe (p : UInt64) (hp : p.toNat < STACK_MEM_HI.toNat) : x ≠ p := fun he => by
      subst he
      omega
    have hA1 : (a + off + 1).toNat = (a + off).toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    have hA3 : (a + off + 2 + 1).toNat = (a + off + 2).toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
    unfold SvmState.writeU32 SvmState.writeU16
    rw [mem_writeU8_ne _ _ _ _ (hNe _ (by omega)), mem_writeU8_ne _ _ _ _ (hNe _ (by omega)),
      mem_writeU8_ne _ _ _ _ (hNe _ (by omega)), mem_writeU8_ne _ _ _ _ (hNe _ (by omega))]
    exact hPre.2.2 x hx
  have hStepU8 {a off : UInt64} {v : UInt8} {u w : SvmState} (hSt : storeU8 a off v u = .ok () w)
      (hOff : a.toNat + off.toNat + 1 ≤ STACK_MEM_HI.toNat)
      (hPre : u.cpiHandler = defaultCpiHandler ∧ u.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      w.cpiHandler = defaultCpiHandler ∧ w.stackSp = sbuf ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w.mem x = s.mem x := by
    have hs := storeU8_ok_elim hSt
    subst hs
    refine ⟨hPre.1, hPre.2.1, fun x hx => ?_⟩
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hNe : x ≠ a + off := fun he => by
      subst he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans (hPre.2.2 x hx)
  have hp1 : s1.cpiHandler = defaultCpiHandler ∧ s1.stackSp = sbuf ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x := by
    subst hs1
    exact ⟨hHand, rfl, fun _ _ => rfl⟩
  have hSb32 : (sbuf + 32).toNat = sbuf.toNat + 32 := u64_add_ofNat_toNat_noWrap (k := 32) (by omega)
  have hSb40 : (sbuf + 40).toNat = sbuf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hSb88 : (sbuf + 88).toNat = sbuf.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩
  have hp2 := hStepU64 h2 (by
    change sbuf.toNat + 0 + 8 ≤ _
    omega) hp1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩
  have hp3 := hStepU64 h3 (by
    change sbuf.toNat + 8 + 8 ≤ _
    omega) hp2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩
  have hp4 := hStepU64 h4 (by
    change sbuf.toNat + 16 + 8 ≤ _
    omega) hp3
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩
  have hp5 := hStepU64 h5 (by
    change sbuf.toNat + 24 + 8 ≤ _
    omega) hp4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩
  have hp6 := hStepU32 h6 (by
    change (sbuf + 32).toNat + 0 + 4 ≤ _
    omega) hp5
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩
  have hp7 := hStepU8 h7 (by
    change (sbuf + 32).toNat + 4 + 1 ≤ _
    omega) hp6
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩
  have hp8 := hStepU64 h8 (by
    change (sbuf + 40).toNat + 0 + 8 ≤ _
    omega) hp7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩
  have hp9 := hStepU64 h9 (by
    change (sbuf + 40).toNat + 8 + 8 ≤ _
    omega) hp8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hOk⟩
  have hp10 := hStepU64 h10 (by
    change (sbuf + 40).toNat + 16 + 8 ≤ _
    omega) hp9
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s11, h11, hOk⟩
  have hp11 := hStepU64 h11 (by
    change (sbuf + 40).toNat + 24 + 8 ≤ _
    omega) hp10
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s12, h12, hOk⟩
  have hp12 := hStepU64 h12 (by
    change (sbuf + 40).toNat + 32 + 8 ≤ _
    omega) hp11
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s13, h13, hOk⟩
  have hp13 := hStepU64 h13 (by
    change (sbuf + 40).toNat + 40 + 8 ≤ _
    omega) hp12
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s14, h14, hOk⟩
  have hp14 := hStepU64 h14 (by
    change (sbuf + 88).toNat + 0 + 8 ≤ _
    omega) hp13
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s15, h15, hOk⟩
  have hp15 := hStepU64 h15 (by
    change (sbuf + 88).toNat + 8 + 8 ≤ _
    omega) hp14
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sv0, _, hL0, hOk⟩
  cases hL0
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨mv0, _, hL1, hOk⟩
  cases hL1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨dv0, _, hL2, hOk⟩
  cases hL2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨av0, _, hL3, hOk⟩
  cases hL3
  exact ⟨sbuf, s15, _, _, _, _, hp15.1, hp15.2.1, by omega, by omega, hp15.2.2, hOk⟩

theorem tokenTransferCheckedSigned_default_spl
    {tok src mint dst auth : AccountView} {amt : UInt64} {dec : UInt8}
    {tag : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s s' : SvmState}
    (hHand : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tok.toNat) (hTokNW : tok.toNat + 88 ≤ 2 ^ 64)
    (hOk : CPI.tokenTransferCheckedSigned tok src mint dst auth amt dec tag keySeedPtr bump s = .ok () s') :
    accKey s tok = splTokenProgId := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨sbuf, s15, sv0, mv0, dv0, av0, hH15, hSp15, hSbLo, hSbHi, hM15, hOk⟩ :=
    tcs_stack_prefix hHand hSpLo hSpHi hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s16, hAl2, hOk⟩
  have ⟨hBuf, hBufHi, hs16⟩ := stackAlloc_ok (n := 344) (by decide) (by
    rw [hSp15]
    omega) hAl2
  have hBufN : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by
    rw [hSp15] at hBufHi
    omega
  have hD328 : (buf + 328).toNat = buf.toNat + 328 := u64_add_ofNat_toNat_noWrap (k := 328) (by omega)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hB104 : (buf + 104).toNat = buf.toNat + 104 := u64_add_ofNat_toNat_noWrap (k := 104) (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s17, h17, hOk⟩
  have hs17 := storeU8_ok_elim h17
  have hOp17 : s17.mem (buf + 328) = 12 := by
    rw [hs17, UInt64.add_zero]
    simp [SvmState.writeU8]
  have hM17 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s17.mem x = s.mem x := fun x hx => by
    rw [hs17, UInt64.add_zero]
    have hNe : x ≠ buf + 328 := fun he => by
      subst he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans (by
      rw [hs16]
      exact hM15 x hx)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s18, h18, hOk⟩
  have hs18 := storeU64_ok_elim h18
  have hD329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by
    have h := u64_add_toNat_noWrap (a := buf + 328) (b := 1) (by
      change _ + 1 < _
      omega)
    change (buf + 328 + 1).toNat = (buf + 328).toNat + 1 at h
    omega
  have hOp18 : s18.mem (buf + 328) = 12 := by
    rw [hs18]
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans hOp17
  have hM18 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s18.mem x = s.mem x := fun x hx => by
    rw [hs18]
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans (hM17 x hx)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s19, h19, hOk⟩
  have hs19 := storeU8_ok_elim h19
  have hD337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by
    have h := u64_add_toNat_noWrap (a := buf + 328) (b := 9) (by
      change _ + 9 < _
      omega)
    change (buf + 328 + 9).toNat = (buf + 328).toNat + 9 at h
    omega
  have hOp19 : s19.mem (buf + 328) = 12 := by
    rw [hs19]
    have hNe : buf + 328 ≠ buf + 328 + 9 := fun he => by
      have := congrArg UInt64.toNat he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans hOp18
  have hM19 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s19.mem x = s.mem x := fun x hx => by
    rw [hs19]
    have hNe : x ≠ buf + 328 + 9 := fun he => by
      subst he
      omega
    exact (mem_writeU8_ne _ _ _ _ hNe).trans (hM18 x hx)
  have hH19 : s19.cpiHandler = defaultCpiHandler := by
    rw [hs19, hs18, hs17, hs16]
    exact hH15
  have hWmStep {p : Ptr} {a : AccountView} {w1 w2 : UInt8} {u v : SvmState}
      (hp : p.toNat + 16 ≤ buf.toNat + 328) (h : CPI.writeMeta p a w1 w2 u = .ok () v)
      (hPre : u.mem (buf + 328) = 12 ∧ u.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      v.mem (buf + 328) = 12 ∧ v.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := by
    have hs := writeMeta_ok_spec p a w1 w2 u v (by omega) h
    refine ⟨(hs.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hPre.1,
      hs.2.1.trans hPre.2.1,
      fun x hx => (hs.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hPre.2.2 x hx)⟩
  have hWiStep {p : Ptr} {a : AccountView} {u v : SvmState}
      (hp : p.toNat + 56 ≤ buf.toNat + 328) (h : CPI.writeAccountInfo p a u = .ok () v)
      (hPre : u.mem (buf + 328) = 12 ∧ u.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) :
      v.mem (buf + 328) = 12 ∧ v.cpiHandler = defaultCpiHandler ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → v.mem x = s.mem x := by
    have hs := writeAccountInfo_ok_spec p a u v (by omega) h
    refine ⟨(hs.2.2.2.2.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hPre.1,
      hs.2.1.trans hPre.2.1,
      fun x hx => (hs.2.2.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hPre.2.2 x hx)⟩
  have hAddB (k m : UInt64) (hk : (buf + k).toNat = buf.toNat + k.toNat)
      (hkm : buf.toNat + k.toNat + m.toNat < 2 ^ 64) :
      (buf + k + m).toNat = buf.toNat + k.toNat + m.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + k) (b := m) (by
      rw [hk]
      exact hkm)
    rw [h, hk]
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s20, h20, hOk⟩
  have hp20 := hWmStep (by omega) h20 ⟨hOp19, hH19, hM19⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s21, h21, hOk⟩
  have hp21 := hWmStep (by
    rw [hAddB 40 16 hB40 (by
          change _ + 40 + 16 < _
          omega)]
    change buf.toNat + 40 + 16 + 16 ≤ _
    omega) h21 hp20
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s22, h22, hOk⟩
  have hp22 := hWmStep (by
    rw [hAddB 40 32 hB40 (by
          change _ + 40 + 32 < _
          omega)]
    change buf.toNat + 40 + 32 + 16 ≤ _
    omega) h22 hp21
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s23, h23, hOk⟩
  have hp23 := hWmStep (by
    rw [hAddB 40 48 hB40 (by
          change _ + 40 + 48 < _
          omega)]
    change buf.toNat + 40 + 48 + 16 ≤ _
    omega) h23 hp22
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s24, h24, hOk⟩
  have hp24 := hWiStep (by omega) h24 hp23
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s25, h25, hOk⟩
  have hp25 := hWiStep (by
    rw [hAddB 104 56 hB104 (by
          change _ + 104 + 56 < _
          omega)]
    change buf.toNat + 104 + 56 + 56 ≤ _
    omega) h25 hp24
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s26, h26, hOk⟩
  have hp26 := hWiStep (by
    rw [hAddB 104 112 hB104 (by
          change _ + 104 + 112 < _
          omega)]
    change buf.toNat + 104 + 112 + 56 ≤ _
    omega) h26 hp25
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s27, h27, hOk⟩
  have hp27 := hWiStep (by
    rw [hAddB 104 168 hB104 (by
          change _ + 104 + 168 < _
          omega)]
    change buf.toNat + 104 + 168 + 56 ≤ _
    omega) h27 hp26
  clear h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 hp20 hp21 hp22 hp23 hp24 hp25 hp26
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s28, h28, hOk⟩
  have hIxSpec := writeInstruction_ok_spec buf (keyPtr tok) (buf + 40) 4 (buf + 328) 10 s27 s28
    (by omega) h28
  have hOp28 : s28.mem (buf + 328) = 12 :=
    (hIxSpec.2.2.2.2.2.2.2.2.2 _ (by
      unfold inSpanNat
      omega)).trans hp27.1
  have hM28 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s28.mem x = s.mem x := fun x hx =>
    (hIxSpec.2.2.2.2.2.2.2.2.2 x (by
      unfold inSpanNat
      omega)).trans (hp27.2.2 x hx)
  have hH28 : s28.cpiHandler = defaultCpiHandler := hIxSpec.2.1.trans hp27.2.1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, s29, hSys, hReq⟩
  have hRc0 : rc = 0 := by
    have hR := require_ok_elim hReq
    exact beq_iff_eq.mp hR.1
  subst hRc0
  obtain ⟨_, _, _, mem', hCall, _⟩ := sysInvokeSignedC_ok0_elim buf (buf + 104) 4 (sbuf + 88)
    (if (sbuf + 88) == 0 then 0 else 1) s28 s29 hSys
  rw [hH28] at hCall
  have hPk : (decodeCpiInvocation s28.mem buf (buf + 104) 4 (sbuf + 88)
      (if (sbuf + 88) == 0 then 0 else 1) s28.callerProgramId s28.txDataAllocated
      s28.callerSlotPrivileges s28.slot s28.epochStartTimestamp s28.epoch
      s28.leaderScheduleEpoch s28.unixTimestamp s28.rent
      s28.callerSlotOrigDataLens).progKeyPtr = keyPtr tok :=
    (memReadU64_eq_readU64 s28 buf).trans hIxSpec.2.2.2.2.1
  have hDp : (decodeCpiInvocation s28.mem buf (buf + 104) 4 (sbuf + 88)
      (if (sbuf + 88) == 0 then 0 else 1) s28.callerProgramId s28.txDataAllocated
      s28.callerSlotPrivileges s28.slot s28.epochStartTimestamp s28.epoch
      s28.leaderScheduleEpoch s28.unixTimestamp s28.rent
      s28.callerSlotOrigDataLens).dataPtr = buf + 328 :=
    (memReadU64_eq_readU64 s28 (buf + 24)).trans hIxSpec.2.2.2.2.2.2.2.1
  have hSpl := defaultCpi_op12_is_spl s28.mem mem' _ (by
    rw [hDp]
    exact hOp28) hCall
  have hReadEq : readPubkey s28 (keyPtr tok) = splTokenProgId := by
    have hI := (isSplTokenV1Inv_iff_readPubkey s28 _).mp hSpl
    rw [hPk] at hI
    exact hI
  have hKeyMem : readPubkey s28 (keyPtr tok) = readPubkey s (keyPtr tok) := by
    have hK8 : (keyPtr tok).toNat = tok.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
        s28.readU64 (keyPtr tok + off) = s.readU64 (keyPtr tok + off) := by
      have hOff : (keyPtr tok + off).toNat = tok.toNat + 8 + off.toNat := by
        have h := u64_add_toNat_noWrap (a := keyPtr tok) (b := off) (by omega)
        omega
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hM28 x (by
        unfold inSpan at hx
        omega))
    have h0 : s28.readU64 (keyPtr tok) = s.readU64 (keyPtr tok) := by
      have h := hW 0 (by decide)
      rwa [UInt64.add_zero] at h
    have h1 := hW 8 (by decide)
    have h2 := hW 16 (by decide)
    have h3 := hW 24 (by decide)
    unfold readPubkey
    rw [h0, h1, h2, h3]
  exact hKeyMem.symm.trans hReadEq

theorem tokenBurn_write_prefix {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iTok iAcc iMint iAuth : Fin ms.length} {amt : UInt64} {cfgKeyPtr : Ptr} {bump : UInt8}
    {s s' : SvmState}
    (hPre : MemStackOr S.slots.sPre s (fun _ => False))
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : tokenBurnSigned (S.slots.slotPtr iTok.val) (S.slots.slotPtr iAcc.val)
      (S.slots.slotPtr iMint.val) (S.slots.slotPtr iAuth.val) amt cfgKeyPtr bump s = .ok () s') :
    ∃ buf sArr s11 rc,
      buf = s.stackSp - 344 ∧ buf.toNat + 344 ≤ STACK_MEM_HI.toNat ∧
      s11.stackSp = buf ∧ s11.slot = s.slot ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s11.mem x = s.mem x) ∧
      memReadU64 s11.mem (buf + 88 + 8) = S.slots.slotPtr iAcc.val + ABI.accLamportsOffset ∧
      memReadU64 s11.mem (buf + 88 + 16) = UInt64.ofNat (S.slots.acct iAcc).data.size ∧
      memReadU64 s11.mem (buf + 88 + 24) = S.slots.dataPtr iAcc.val ∧
      memReadU64 s11.mem (buf + 88 + 32) = ownerPtr (S.slots.slotPtr iAcc.val) ∧
      memReadU64 s11.mem (buf + 88 + 56 + 8) = S.slots.slotPtr iMint.val + ABI.accLamportsOffset ∧
      memReadU64 s11.mem (buf + 88 + 56 + 16) = UInt64.ofNat (S.slots.acct iMint).data.size ∧
      memReadU64 s11.mem (buf + 88 + 56 + 24) = S.slots.dataPtr iMint.val ∧
      memReadU64 s11.mem (buf + 88 + 56 + 32) = ownerPtr (S.slots.slotPtr iMint.val) ∧
      memReadU64 s11.mem (buf + 88 + 112 + 8) = S.slots.slotPtr iAuth.val + ABI.accLamportsOffset ∧
      memReadU64 s11.mem (buf + 88 + 112 + 16) = UInt64.ofNat (S.slots.acct iAuth).data.size ∧
      memReadU64 s11.mem (buf + 88 + 112 + 24) = S.slots.dataPtr iAuth.val ∧
      memReadU64 s11.mem (buf + 88 + 112 + 32) = ownerPtr (S.slots.slotPtr iAuth.val) ∧
      sysInvokeSignedC buf (buf + 88) 3 sArr 1 s11 = .ok rc s' := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h344 : (344 : UInt64).toNat = 344 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold tokenBurnSigned at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s1, hAl, hOk⟩
  have ⟨hBuf, hBufHi, hs1⟩ := stackAlloc_ok (n := 344) (by decide) (by omega) hAl
  have hBufN : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hB256 : (buf + 256).toNat = buf.toNat + 256 := u64_add_ofNat_toNat_noWrap (k := 256) (by omega)
  have hB272 : (buf + 272).toNat = buf.toNat + 272 := u64_add_ofNat_toNat_noWrap (k := 272) (by omega)
  have hAddB (k m : UInt64) (hk : (buf + k).toNat = buf.toNat + k.toNat)
      (hkm : buf.toNat + k.toNat + m.toNat < 2 ^ 64) :
      (buf + k + m).toNat = buf.toNat + k.toNat + m.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + k) (b := m) (by
      rw [hk]
      exact hkm)
    rw [h, hk]
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s2, h2, hOk⟩
  have hs2 := storeU8_ok_elim h2
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s3, h3, hOk⟩
  have hs3 := storeU64_ok_elim h3
  have hM3 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s3.mem x = s.mem x := fun x hx => by
    rw [hs3, hs2, hs1, UInt64.add_zero]
    have h257 : (buf + 256 + 1).toNat = buf.toNat + 257 := by
      have h := hAddB 256 1 hB256 (by
        change _ + 256 + 1 < _
        omega)
      change (buf + 256 + 1).toNat = buf.toNat + 256 + 1 at h
      omega
    have hNe : x ≠ buf + 256 := fun he => by
      subst he
      omega
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)).trans (mem_writeU8_ne _ _ _ _ hNe)
  have hSp3 : s3.stackSp = buf := by
    rw [hs3, hs2, hs1]
    rfl
  have hSl3 : s3.slot = s.slot := by
    rw [hs3, hs2, hs1]
    rfl
  have hWm {p : Ptr} {a : AccountView} {w1 w2 : UInt8} {u v : SvmState}
      (hp : p.toNat + 16 ≤ STACK_MEM_HI.toNat) (h : CPI.writeMeta p a w1 w2 u = .ok () v)
      (hP : u.stackSp = buf ∧ u.slot = s.slot ∧ ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → u.mem x = s.mem x) :
      v.stackSp = buf ∧ v.slot = s.slot ∧ ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → v.mem x = s.mem x := by
    have hs := writeMeta_ok_spec p a w1 w2 u v (by omega) h
    have hSl : v.slot = u.slot := by
      unfold CPI.writeMeta storeU64 rawStoreU64 storeU8 rawStoreU8 at h
      simp only [Bind.bind, SolanaM.bind] at h
      cases h
      rfl
    exact ⟨hs.1.trans hP.1, hSl.trans hP.2.1, fun x hx =>
      (hs.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hP.2.2 x hx)⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s4, h4, hOk⟩
  have hp4 := hWm (by omega) h4 ⟨hSp3, hSl3, hM3⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s5, h5, hOk⟩
  have hp5 := hWm (by
    rw [hAddB 40 16 hB40 (by
      change _ + 40 + 16 < _
      omega)]
    change buf.toNat + 40 + 16 + 16 ≤ _
    omega) h5 hp4
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s6, h6, hOk⟩
  have hp6 := hWm (by
    rw [hAddB 40 32 hB40 (by
      change _ + 40 + 32 < _
      omega)]
    change buf.toNat + 40 + 32 + 16 ≤ _
    omega) h6 hp5
  have hAccDlen (j : Fin ms.length) :
      s6.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (S.slots.acct j).data.size := by
    have hInfo := S.slots.slot_info (S.nonDup j)
    have hEqMem : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s6.mem x = S.slots.sPre.mem x := fun x hx =>
      (hp6.2.2 x hx).trans (hPre x (fun h => by
        rcases h with hLt | hF
        · omega
        · exact hF.elim))
    have hP80 : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j.val).toNat + 80 := by
      have h := u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr j.val) (k := 80) (by omega)
      exact h
    have hRd : s6.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        S.slots.sPre.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hEqMem x (by
        unfold inSpan at hx
        omega))
    exact hRd.trans (S.facts j.val j.isLt).dataLen
  have hWiSl {p : Ptr} {a : AccountView} {u v : SvmState} (h : CPI.writeAccountInfo p a u = .ok () v) :
      v.slot = u.slot := by
    unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at h
    simp only [Bind.bind, SolanaM.bind] at h
    cases h
    rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s7, h7, hOk⟩
  have hi7 := writeAccountInfo_ok_spec (buf + 88) (S.slots.slotPtr iAcc.val) s6 s7 (by omega) h7
  have hSl7 := (hWiSl h7).trans hp6.2.1
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s8, h8, hOk⟩
  have hI144 : (buf + 88 + 56).toNat = buf.toNat + 144 := by
    have h := hAddB 88 56 hB88 (by
      change _ + 88 + 56 < _
      omega)
    change (buf + 88 + 56).toNat = buf.toNat + 88 + 56 at h
    omega
  have hi8 := writeAccountInfo_ok_spec (buf + 88 + 56) (S.slots.slotPtr iMint.val) s7 s8 (by omega) h8
  have hSl8 := (hWiSl h8).trans hSl7
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s9, h9, hOk⟩
  have hI200 : (buf + 88 + 112).toNat = buf.toNat + 200 := by
    have h := hAddB 88 112 hB88 (by
      change _ + 88 + 112 < _
      omega)
    change (buf + 88 + 112).toNat = buf.toNat + 88 + 112 at h
    omega
  have hi9 := writeAccountInfo_ok_spec (buf + 88 + 112) (S.slots.slotPtr iAuth.val) s8 s9 (by omega) h9
  have hSl9 := (hWiSl h9).trans hSl8
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨_, s10, h10, hOk⟩
  have hIx10 := writeInstruction_ok_spec buf (keyPtr (S.slots.slotPtr iTok.val)) (buf + 40) 3 (buf + 256) 9
    s9 s10 (by omega) h10
  have hSl10 : s10.slot = s9.slot := by
    unfold CPI.writeInstruction storeU64 rawStoreU64 at h10
    simp only [Bind.bind, SolanaM.bind] at h10
    cases h10
    rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sArr, s11, h11, hOk⟩
  have hSp10 : s10.stackSp = buf := hIx10.1.trans (hi9.1.trans (hi8.1.trans (hi7.1.trans hp6.1)))
  have hSd11 := writeRewPdaSeeds_preserves (buf + 272) cfgKeyPtr bump h11 (by omega)
  have hSlSp11 : s11.slot = s10.slot ∧ s11.stackSp = s10.stackSp := by
    unfold writeRewPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at h11
    simp only [Bind.bind, SolanaM.bind] at h11
    cases h11
    exact ⟨rfl, rfl⟩
  have hSl11 : s11.slot = s.slot := hSlSp11.1.trans (hSl10.trans hSl9)
  have hSp11 : s11.stackSp = buf := hSlSp11.2.trans hSp10
  have hM11 : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s11.mem x = s.mem x := fun x hx =>
    (hSd11.2 x (by
      rw [hSp10]
      omega) (by
        unfold inSpanNat
        omega)).trans
      ((hIx10.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans
        ((hi9.2.2.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega)).trans
          ((hi8.2.2.2.2.2.2.2.2.2.2.2 x (by
            unfold inSpanNat
            omega)).trans
            ((hi7.2.2.2.2.2.2.2.2.2.2.2 x (by
              unfold inSpanNat
              omega)).trans (hp6.2.2 x hx)))))
  have hInfoPres (p : Ptr) (hp1 : buf.toNat + 88 ≤ p.toNat) (hp2 : p.toNat + 56 ≤ buf.toNat + 256)
      (u : SvmState) (hStep : ∀ x, inSpanNat p 56 x → s11.mem x = u.mem x) :
      memReadU64 s11.mem (p + 8) = u.readU64 (p + 8) ∧
      memReadU64 s11.mem (p + 16) = u.readU64 (p + 16) ∧
      memReadU64 s11.mem (p + 24) = u.readU64 (p + 24) ∧
      memReadU64 s11.mem (p + 32) = u.readU64 (p + 32) := by
    have hRdOff (off : UInt64) (ho : off.toNat + 8 ≤ 56) :
        memReadU64 s11.mem (p + off) = u.readU64 (p + off) := by
      rw [memReadU64_eq_readU64]
      have hP : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hStep x (by
        unfold inSpan at hx
        unfold inSpanNat
        omega))
    exact ⟨hRdOff 8 (by decide), hRdOff 16 (by decide), hRdOff 24 (by decide), hRdOff 32 (by decide)⟩
  have hInfo0 : ∀ x, inSpanNat (buf + 88) 56 x → s11.mem x = s7.mem x := fun x hx =>
    (hSd11.2 x (by
      rw [hSp10]
      unfold inSpanNat at hx
      omega) (by
        unfold inSpanNat at hx ⊢
        omega)).trans
      ((hIx10.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat at hx ⊢
        omega)).trans
        ((hi9.2.2.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat at hx ⊢
          omega)).trans
          (hi8.2.2.2.2.2.2.2.2.2.2.2 x (by
            unfold inSpanNat at hx ⊢
            omega))))
  have hInfo1 : ∀ x, inSpanNat (buf + 88 + 56) 56 x → s11.mem x = s8.mem x := fun x hx =>
    (hSd11.2 x (by
      rw [hSp10]
      unfold inSpanNat at hx
      omega) (by
        unfold inSpanNat at hx ⊢
        omega)).trans
      ((hIx10.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat at hx ⊢
        omega)).trans
        (hi9.2.2.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat at hx ⊢
          omega)))
  have hInfo2 : ∀ x, inSpanNat (buf + 88 + 112) 56 x → s11.mem x = s9.mem x := fun x hx =>
    (hSd11.2 x (by
      rw [hSp10]
      unfold inSpanNat at hx
      omega) (by
        unfold inSpanNat at hx ⊢
        omega)).trans
      (hIx10.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat at hx ⊢
        omega))
  have hRd0 := hInfoPres (buf + 88) (by omega) (by omega) s7 hInfo0
  have hRd1 := hInfoPres (buf + 88 + 56) (by omega) (by omega) s8 hInfo1
  have hRd2 := hInfoPres (buf + 88 + 112) (by omega) (by omega) s9 hInfo2
  have hDl7 : s6.readU64 (S.slots.slotPtr iAcc.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct iAcc).data.size := hAccDlen iAcc
  have hDl8 : s7.readU64 (S.slots.slotPtr iMint.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct iMint).data.size := by
    have hM : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s7.mem x = s6.mem x := fun x hx =>
      hi7.2.2.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)
    have hInfo := S.slots.slot_info (S.nonDup iMint)
    have hP80 : (S.slots.slotPtr iMint.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr iMint.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr iMint.val) (k := 80) (by omega)
    have hEq : s7.readU64 (S.slots.slotPtr iMint.val + ABI.accDataLenOffset) =
        s6.readU64 (S.slots.slotPtr iMint.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hM x (by
        unfold inSpan at hx
        omega))
    exact hEq.trans (hAccDlen iMint)
  have hDl9 : s8.readU64 (S.slots.slotPtr iAuth.val + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct iAuth).data.size := by
    have hM : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s8.mem x = s6.mem x := fun x hx =>
      (hi8.2.2.2.2.2.2.2.2.2.2.2 x (by
        unfold inSpanNat
        omega)).trans (hi7.2.2.2.2.2.2.2.2.2.2.2 x (by
          unfold inSpanNat
          omega))
    have hInfo := S.slots.slot_info (S.nonDup iAuth)
    have hP80 : (S.slots.slotPtr iAuth.val + ABI.accDataLenOffset).toNat = (S.slots.slotPtr iAuth.val).toNat + 80 :=
      u64_add_ofNat_toNat_noWrap (a := S.slots.slotPtr iAuth.val) (k := 80) (by omega)
    have hEq : s8.readU64 (S.slots.slotPtr iAuth.val + ABI.accDataLenOffset) =
        s6.readU64 (S.slots.slotPtr iAuth.val + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange (by omega) (fun x hx => hM x (by
        unfold inSpan at hx
        omega))
    exact hEq.trans (hAccDlen iAuth)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨rc, s12, hSys, hReq⟩
  have hEqPost : s' = s12 := (require_ok_elim hReq).2
  subst hEqPost
  exact ⟨buf, sArr, s11, rc, hBuf, hBufN, hSp11, hSl11, hM11,
    hRd0.1.trans hi7.2.2.2.2.2.1, hRd0.2.1.trans (hi7.2.2.2.2.2.2.1.trans hDl7),
    hRd0.2.2.1.trans hi7.2.2.2.2.2.2.2.1, hRd0.2.2.2.trans hi7.2.2.2.2.2.2.2.2.1,
    hRd1.1.trans hi8.2.2.2.2.2.1, hRd1.2.1.trans (hi8.2.2.2.2.2.2.1.trans hDl8),
    hRd1.2.2.1.trans hi8.2.2.2.2.2.2.2.1, hRd1.2.2.2.trans hi8.2.2.2.2.2.2.2.2.1,
    hRd2.1.trans hi9.2.2.2.2.2.1, hRd2.2.1.trans (hi9.2.2.2.2.2.2.1.trans hDl9),
    hRd2.2.2.1.trans hi9.2.2.2.2.2.2.2.1, hRd2.2.2.2.trans hi9.2.2.2.2.2.2.2.2.1, hSys⟩

theorem tokenBurnSigned_preserves_slots {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {iTok iAcc iMint iAuth : Fin ms.length} {amt : UInt64} {cfgKeyPtr : Ptr} {bump : UInt8}
    {s s' : SvmState}
    (hPre : MemStackOr S.slots.sPre s (fun _ => False))
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : tokenBurnSigned (S.slots.slotPtr iTok.val) (S.slots.slotPtr iAcc.val)
      (S.slots.slotPtr iMint.val) (S.slots.slotPtr iAuth.val) amt cfgKeyPtr bump s = .ok () s') :
    s'.stackSp = s.stackSp - 344 ∧ s'.slot = s.slot ∧
    MemStackOr s s' (S.slots.inDirtySlots [iAcc.val, iMint.val, iAuth.val]) := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨buf, sArr, s11, rc, hBuf, hBufN, hSp11, hSl11, hM11,
    h0L, h0Dlen, h0D, h0O, h1L, h1Dlen, h1D, h1O, h2L, h2Dlen, h2D, h2O, hSys⟩ :=
    tokenBurn_write_prefix S hPre hSpLo hSpHi hOk
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hB144 : (buf + 88 + 56).toNat = buf.toNat + 144 := by
    have h := u64_add_toNat_noWrap (a := buf + 88) (b := 56) (by
      change _ + 56 < _
      omega)
    change (buf + 88 + 56).toNat = (buf + 88).toNat + 56 at h
    omega
  have hB200 : (buf + 88 + 112).toNat = buf.toNat + 200 := by
    have h := u64_add_toNat_noWrap (a := buf + 88) (b := 112) (by
      change _ + 112 < _
      omega)
    change (buf + 88 + 112).toNat = (buf + 88).toNat + 112 at h
    omega
  have h16_0 : (buf + 88 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + 88) (b := 16) (by
      change _ + 16 < _
      omega)
    change (buf + 88 + 16).toNat = (buf + 88).toNat + 16 at h
    omega
  have h16_1 : (buf + 88 + 56 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + 88 + 56) (b := 16) (by
      change _ + 16 < _
      omega)
    change (buf + 88 + 56 + 16).toNat = (buf + 88 + 56).toNat + 16 at h
    omega
  have h16_2 : (buf + 88 + 112 + 16).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have h := u64_add_toNat_noWrap (a := buf + 88 + 112) (b := 16) (by
      change _ + 16 < _
      omega)
    change (buf + 88 + 112 + 16).toNat = (buf + 88 + 112).toNat + 16 at h
    omega
  have h56_56 : buf + 88 + 56 + 56 = buf + 88 + 112 := by
    rw [u64_add_assoc]
    rfl
  have hCpi := cpi_preserves_other_slots S.slots [iAcc.val, iMint.val, iAuth.val] hSys (by
    dsimp only
    intro info hIn _
    change info ∈ decodeCpiInfos s11.mem (buf + 88) 3 at hIn
    simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with rfl | rfl | rfl
    · exact ⟨iAcc, by simp, S.nonDup iAcc, h16_0, h0O, h0L, h0D, h0Dlen⟩
    · exact ⟨iMint, by simp, S.nonDup iMint, h16_1, h1O, h1L, h1D, h1Dlen⟩
    · rw [h56_56]
      exact ⟨iAuth, by simp, S.nonDup iAuth, h16_2, h2O, h2L, h2D, h2Dlen⟩)
  refine ⟨hCpi.1.trans (hSp11.trans hBuf), hCpi.2.1.trans hSl11, fun x hx => ?_⟩
  exact (hCpi.2.2.2.2.1 x hx).trans (hM11 x (Classical.byContradiction fun hLt =>
    hx (Or.inl (Nat.lt_of_not_ge hLt))))


end Percolator.Reward.Proofs
