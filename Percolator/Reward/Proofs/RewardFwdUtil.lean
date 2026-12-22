import Percolator.Reward.Audit.RewardLiveness
import LeanSVM.Verify.ConstructivePdaTransferAuto
import Percolator.Reward.Proofs.RewardHelpers

/-!
# Percolator.Reward.Proofs.RewardFwdUtil

Shared forward execution utilities for `SettleEpoch` and `ClaimQuote`:
`mulDiv64_plain`, `fwd_getSlot_plain`, `fwd_nextReserveRateU64`, `tokenTransferCheckedSigned_stackSp`,
account-check forward lemmas (`requireNonDup_fwd`, `pubkeyEq_fwd`, `isWritable_fwd`, `isSigner_fwd`,
`checkRewardCfg_fwd`, `checkEpochAcc_fwd`), stack-only readers, and commit readback helpers.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-! ### 1. Forward Math, Clock & CPI Stack Helpers -/

theorem mulDiv64_plain (a b d : UInt64) (s : SvmState)
    (hd : d ≠ 0) (hNoOv : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (hSp : StackRoom s 8) :
    ∃ q, LeanSVM.Math.mulDiv64 a b d s = .ok q s ∧
      q.toNat = floorMulDiv a.toNat b.toNat d.toNat := by
  obtain ⟨q, s', hOk, hEq, _, _, _, _⟩ := mulDiv64_succeeds_full a b d s hd hNoOv hSp
  have hS : s' = s := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hOk).2.2
  subst hS
  exact ⟨q, hOk, hEq⟩

private theorem plainStep_writeU64 (u : SvmState) (p v : UInt64) : PlainStep u (u.writeU64 p v) :=
  Keeps.storeU64 p 0 v u () (u.writeU64 p v) (by
    unfold storeU64
    rw [UInt64.add_zero]
    rfl)

theorem fwd_getSlot_plain (s : SvmState) (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ sSlot, getSlot s = .ok s.slot sSlot ∧
      PlainStep s sSlot ∧ MemStackOr s sSlot (fun _ => False) ∧
      sSlot.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
  let sAlloc : SvmState := { s with stackSp := s.stackSp - 40 }
  let sClk : SvmState :=
    (((sAlloc.writeU64 (s.stackSp - 40) s.slot).writeU64
      (s.stackSp - 40 + 8) s.epochStartTimestamp).writeU64
      (s.stackSp - 40 + 16) s.epoch).writeU64
      (s.stackSp - 40 + 24) s.leaderScheduleEpoch |>.writeU64
      (s.stackSp - 40 + 32) s.unixTimestamp
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hAccVal : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have hSubN : (s.stackSp - 40).toNat = STACK_MEM_HI.toNat - 40 := by
    rw [hSp, u64_sub_toNat_noWrap (by omega), h40]
  have hBufNe : ((s.stackSp - 40) == 0) = false := by
    apply beq_false_of_ne
    intro h0
    have hZ := congrArg UInt64.toNat h0
    have h0n : (0 : UInt64).toNat = 0 := rfl
    rw [hSubN, h0n] at hZ
    omega
  have hBufOk : (decide (UInt64.toNat (s.stackSp - 40) ≥ ACC_MEM_LO.toNat) ||
      UInt64.toNat (s.stackSp - 40) % 8 != 0) = false := by
    have h1 : decide (UInt64.toNat (s.stackSp - 40) ≥ ACC_MEM_LO.toNat) = false :=
      decide_eq_false (by omega)
    have hMod : UInt64.toNat (s.stackSp - 40) % 8 = 0 := by omega
    have h2 : (UInt64.toNat (s.stackSp - 40) % 8 != 0) = false := by
      rw [hMod]
      rfl
    rw [h1, h2]
    rfl
  have hGsEq : getSlot s = .ok (sClk.readU64 (s.stackSp - 40)) sClk := by
    unfold getSlot stackAlloc rawStackAlloc sysGetClock loadU64 rawLoadU64
    simp only [Bind.bind, SolanaM.bind, SolanaM.require,
      show (40 + 7 &&& (18446744073709551608 : UInt64)) = 40 by decide,
      hBufNe, hBufOk, Bool.false_eq_true, ↓reduceIte, UInt64.add_zero, sAlloc, sClk]
    rfl
  have hSpec := getSlot_full_spec (by
    rw [StackRoom, hSp]
    exact ⟨by omega, Nat.le_refl _⟩) hGsEq
  have hRun : getSlot s = .ok s.slot sClk := by
    rw [hSpec.2.1] at hGsEq
    exact hGsEq
  have hPl : PlainStep s sClk :=
    Trans.trans (r := PlainStep) (⟨s.mem, s.stackSp - 40, rfl⟩ : PlainStep s sAlloc)
      (Trans.trans (r := PlainStep) (plainStep_writeU64 _ _ _)
        (Trans.trans (r := PlainStep) (plainStep_writeU64 _ _ _)
          (Trans.trans (r := PlainStep) (plainStep_writeU64 _ _ _)
            (Trans.trans (r := PlainStep) (plainStep_writeU64 _ _ _) (plainStep_writeU64 _ _ _)))))
  exact ⟨sClk, hRun, hPl, hSpec.1, hSubN⟩

theorem fwd_nextReserveRateU64 (prevRate Q B Bvirt : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) :
    ∃ nextRate, RewardModule.nextReserveRateU64 prevRate Q B Bvirt s = .ok nextRate s := by
  unfold RewardModule.nextReserveRateU64
  dsimp only
  split
  · rename_i hCond
    split
    · exact ⟨_, rfl⟩
    · rename_i hNotHi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hQpos : 0 < Q.toNat := UInt64.lt_iff_toNat_lt.mp hCond.2
      have hQne : Q ≠ 0 := by
        intro h0
        rw [h0] at hQpos
        exact Nat.lt_irrefl 0 hQpos
      have hDivLt : B.toNat / Q.toNat < 1_000_000 := by
        have hN : ¬ ((1_000_000 : UInt64).toNat ≤ (B / Q).toNat) := fun hLe =>
          hNotHi (UInt64.le_iff_toNat_le.mpr hLe)
        rw [UInt64.toNat_div] at hN
        have hM : (1_000_000 : UInt64).toNat = 1_000_000 := rfl
        omega
      have hNoOv : floorMulDiv B.toNat POS_SCALE.toNat Q.toNat < 2 ^ 64 := by
        unfold floorMulDiv
        have hPs : POS_SCALE.toNat = 1_000_000 := rfl
        rw [hPs]
        have hB : B.toNat < 1_000_000 * Q.toNat := by
          have := (Nat.div_lt_iff_lt_mul hQpos).mp hDivLt
          omega
        have hMul : B.toNat * 1_000_000 < (1_000_000 * 1_000_000) * Q.toNat := by
          calc B.toNat * 1_000_000 < (1_000_000 * Q.toNat) * 1_000_000 :=
                Nat.mul_lt_mul_of_pos_right hB (by decide)
            _ = (1_000_000 * 1_000_000) * Q.toNat := by
                rw [Nat.mul_right_comm]
        have hQuot : (B.toNat * 1_000_000) / Q.toNat < 1_000_000 * 1_000_000 :=
          (Nat.div_lt_iff_lt_mul hQpos).mpr hMul
        omega
      obtain ⟨r, hMd, _⟩ := mulDiv64_plain B POS_SCALE Q s hQne hNoOv hSp
      let upCap := if prevRate >= (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else (prevRate <<< 1)
      let r1 := if r < MIN_RATE_E6 then MIN_RATE_E6 else r
      refine ⟨if r1 > upCap then upCap else r1, ?_⟩
      rw [bind_ok hMd]
      rfl
  · split
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private theorem writeMeta_stackSp {p : Ptr} {acc : AccountView} {w sg : UInt8} {s t : SvmState}
    (h : CPI.writeMeta p acc w sg s = .ok () t) : t.stackSp = s.stackSp := by
  unfold CPI.writeMeta at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h3⟩
  rw [storeU8_ok_elim h3, storeU8_ok_elim h2, storeU64_ok_elim h1]
  rfl

private theorem writeAccountInfo_stackSp {p : Ptr} {acc : AccountView} {s t : SvmState}
    (h : CPI.writeAccountInfo p acc s = .ok () t) : t.stackSp = s.stackSp := by
  have hS64 {a b : SvmState} {q o v : UInt64} (hw : storeU64 q o v a = .ok () b) : b.stackSp = a.stackSp := by
    rw [storeU64_ok_elim hw]
    rfl
  have hS8 {a b : SvmState} {q o : UInt64} {v : UInt8} (hw : storeU8 q o v a = .ok () b) : b.stackSp = a.stackSp := by
    rw [storeU8_ok_elim hw]
    rfl
  unfold CPI.writeAccountInfo at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s5, h5, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s6, h6, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s7, h7, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s8, h8, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s9, h9, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s10, h10, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s11, h11, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s12, h12, h13⟩
  have he1 : s1 = s := by
    cases h1
    rfl
  have he2 : s2 = s1 := by
    cases h2
    rfl
  have he3 : s3 = s2 := by
    cases h3
    rfl
  have he4 : s4 = s3 := by
    cases h4
    rfl
  rw [hS8 h13, hS8 h12, hS8 h11, hS64 h10, hS64 h9, hS64 h8, hS64 h7, hS64 h6, hS64 h5, he4, he3, he2, he1]

private theorem sysInvokeSignedC_stackSp {ixPtr infos n seeds seedsLen rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ixPtr infos n seeds seedsLen s = .ok rc t) : t.stackSp = s.stackSp := by
  unfold sysInvokeSignedC at h
  split at h
  · cases h
  · dsimp only at h
    repeat' split at h
    all_goals
      cases h
      try rfl

private theorem writeInstruction_stackSp {p pk mPtr mLen dPtr dLen : UInt64} {s t : SvmState}
    (h : CPI.writeInstruction p pk mPtr mLen dPtr dLen s = .ok () t) : t.stackSp = s.stackSp := by
  unfold CPI.writeInstruction at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h5⟩
  rw [storeU64_ok_elim h5, storeU64_ok_elim h4, storeU64_ok_elim h3, storeU64_ok_elim h2,
    storeU64_ok_elim h1]
  rfl

theorem tokenTransferCheckedSigned_stackSp
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 sPost : SvmState}
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
      tagU32 keySeedPtr bump s0 = .ok () sPost) :
    sPost.stackSp.toNat = s0.stackSp.toNat - 448 := by
  have hDef : CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
      tagU32 keySeedPtr bump =
      (do let sbuf ← stackAlloc 104
          storeU64 sbuf 0 source
          storeU64 sbuf 8 mint
          storeU64 sbuf 16 dest
          storeU64 sbuf 24 pdaAuthority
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
          mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
  rw [hDef] at hOk
  have hStVal : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h344 : (344 : UInt64).toNat = 344 := rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨a, s1, hAlloc, hOk⟩
  have ⟨haEq, _, hs1⟩ := stackAlloc_ok (n := 104) (by decide) (by omega) hAlloc
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, hW, hOk⟩
  have hs2 : s2.stackSp = s1.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, hW, hOk⟩
  have hs3 : s3.stackSp = s2.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, hW, hOk⟩
  have hs4 : s4.stackSp = s3.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, hW, hOk⟩
  have hs5 : s5.stackSp = s4.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, hW, hOk⟩
  have hs6 : s6.stackSp = s5.stackSp := by
    rw [storeU32_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, hW, hOk⟩
  have hs7 : s7.stackSp = s6.stackSp := by
    rw [storeU8_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, hW, hOk⟩
  have hs8 : s8.stackSp = s7.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, hW, hOk⟩
  have hs9 : s9.stackSp = s8.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, hW, hOk⟩
  have hs10 : s10.stackSp = s9.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, hW, hOk⟩
  have hs11 : s11.stackSp = s10.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, hW, hOk⟩
  have hs12 : s12.stackSp = s11.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, hW, hOk⟩
  have hs13 : s13.stackSp = s12.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s14, hW, hOk⟩
  have hs14 : s14.stackSp = s13.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s15, hW, hOk⟩
  have hs15 : s15.stackSp = s14.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  have hSp15 : s15.stackSp = s0.stackSp - 104 := by
    rw [hs15, hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, haEq]
  have hSp15N : s15.stackSp.toNat = s0.stackSp.toNat - 104 := by
    rw [hSp15, u64_sub_toNat_noWrap (by omega), h104]
  unfold mirrorExecTransferChecked at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t1, hL, hOk⟩
  have ht1 : t1 = s15 := ((loadU64_ok_iff ..).mp hL).2
  subst t1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t2, hL, hOk⟩
  have ht2 : t2 = s15 := ((loadU64_ok_iff ..).mp hL).2
  subst t2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t3, hL, hOk⟩
  have ht3 : t3 = s15 := ((loadU64_ok_iff ..).mp hL).2
  subst t3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t4, hL, hOk⟩
  have ht4 : t4 = s15 := ((loadU64_ok_iff ..).mp hL).2
  subst t4
  rcases (bind_ok_iff ..).mp hOk with ⟨b, t5, hA2, hOk⟩
  have ⟨hbEq, _, ht5⟩ := stackAlloc_ok (n := 344) (by decide) (by omega) hA2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t6, hW, hOk⟩
  have ht6 : t6.stackSp = t5.stackSp := by
    rw [storeU8_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t7, hW, hOk⟩
  have ht7 : t7.stackSp = t6.stackSp := by
    rw [storeU64_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t8, hW, hOk⟩
  have ht8 : t8.stackSp = t7.stackSp := by
    rw [storeU8_ok_elim hW]
    rfl
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t9, hW, hOk⟩
  have ht9 := writeMeta_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t10, hW, hOk⟩
  have ht10 := writeMeta_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t11, hW, hOk⟩
  have ht11 := writeMeta_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t12, hW, hOk⟩
  have ht12 := writeMeta_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t13, hW, hOk⟩
  have ht13 := writeAccountInfo_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t14, hW, hOk⟩
  have ht14 := writeAccountInfo_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t15, hW, hOk⟩
  have ht15 := writeAccountInfo_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t16, hW, hOk⟩
  have ht16 := writeAccountInfo_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨_, t17, hW, hOk⟩
  have ht17 := writeInstruction_stackSp hW
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, t18, hInv, hReq⟩
  have ht18 : t18.stackSp = t17.stackSp := sysInvokeSignedC_stackSp hInv
  have htPost : sPost = t18 := ((require_ok_iff ..).mp hReq).2
  rw [htPost, ht18, ht17, ht16, ht15, ht14, ht13, ht12, ht11, ht10, ht9, ht8, ht7, ht6, ht5]
  change b.toNat = s0.stackSp.toNat - 448
  rw [hbEq, u64_sub_toNat_noWrap (by omega), hSp15N, h344]
  omega

/-! ### 2. Shared Account-Check & Stack-Preservation Helpers -/

theorem requireNonDup_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (i : Fin ms.length) :
    RewardModule.requireNonDup (S.slots.slotPtr i.val) S.slots.sPre = .ok () S.slots.sPre :=
  (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.slots.slot_info (S.nonDup i)).2.2.1, rfl⟩

theorem pubkeyEq_fwd {s : SvmState} {p q : Ptr} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_true h).symm, rfl⟩

theorem pubkeyEq_fwd_false {s : SvmState} {p q : Ptr} (h : readPubkey s p ≠ readPubkey s q) :
    pubkeyEq p q s = .ok false s :=
  (pubkeyEq_ok_iff ..).mpr ⟨(decide_eq_false h).symm, rfl⟩

theorem isWritable_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (i : Fin ms.length)
    (hWr : metaIsWritable ms (S.slots.key i) = true) :
    AccountView.isWritable (S.slots.slotPtr i.val) S.slots.sPre = .ok true S.slots.sPre := by
  unfold AccountView.isWritable rawLoadU8
  have hI := (S.slots.slot_info (S.nonDup i)).2.2.2.2.2.2.2.2.1.mpr hWr
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  have hNe : (S.slots.sPre.readU8 (S.slots.slotPtr i.val + ABI.accIsWritableOffset) != 0) = true := by
    change (S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accIsWritableOffset) != 0) = true
    exact bne_iff_ne.mpr hI
  rw [hNe]

theorem isSigner_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (i : Fin ms.length)
    (hSg : S.slots.key i ∈ sg) :
    AccountView.isSigner (S.slots.slotPtr i.val) S.slots.sPre = .ok true S.slots.sPre := by
  unfold AccountView.isSigner rawLoadU8
  have hI := (S.slots.slot_info (S.nonDup i)).2.2.2.2.2.2.2.1.mpr hSg
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  have hNe : (S.slots.sPre.readU8 (S.slots.slotPtr i.val + ABI.accIsSignerOffset) != 0) = true := by
    change (S.slots.sPre.mem (S.slots.slotPtr i.val + ABI.accIsSignerOffset) != 0) = true
    exact bne_iff_ne.mpr hI
  rw [hNe]

theorem checkRewardCfg_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (iCfg : Fin ms.length)
    (hOwn : (S.slots.acct iCfg).owner = pid)
    (hSz : (S.slots.acct iCfg).data.size = RewOff.size.toNat)
    (hMag : rewMagic (S.slots.acct iCfg).data = MAGIC_REWARD) :
    checkRewardCfg (S.slots.slotPtr iCfg.val) S.slots.progIdPtr S.slots.sPre =
      .ok () S.slots.sPre := by
  unfold checkRewardCfg
  have hF := S.facts iCfg.val iCfg.isLt
  have hOwnEq : pubkeyEq (ownerPtr (S.slots.slotPtr iCfg.val)) S.slots.progIdPtr
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (hF.owner.trans (hOwn.trans (serializeTx_progId_eq c ms sg ix pid S.bounds).symm))
  have hLen : AccountView.dataLen (S.slots.slotPtr iCfg.val) S.slots.sPre =
      .ok RewOff.size S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 (S.slots.slotPtr iCfg.val + ABI.accDataLenOffset)) S.slots.sPre = _
    rw [hF.dataLen, hSz]
    rfl
  have hMagLd : loadU32 (dataPtr (S.slots.slotPtr iCfg.val)) RewOff.magic S.slots.sPre =
      .ok MAGIC_REWARD S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr iCfg.val) + 0)) S.slots.sPre = _
    rw [hF.readU32 0 (by
      rw [hSz]
      decide)]
    exact congrArg (SvmStep.ok · S.slots.sPre) hMag
  rw [bind_ok hOwnEq, bind_ok (require_succeeds _ _ _ rfl), bind_ok hLen,
    bind_ok (require_succeeds _ _ _ (beq_self_eq_true _)), bind_ok hMagLd]
  exact require_succeeds _ _ _ (beq_self_eq_true _)

theorem checkEpochAcc_fwd {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) (iEp iCfg : Fin ms.length)
    (hOwn : (S.slots.acct iEp).owner = pid)
    (hSz : (S.slots.acct iEp).data.size = EpochOff.size.toNat)
    (hMag : epMagic (S.slots.acct iEp).data = MAGIC_EPOCH)
    (hCfg : epCfg (S.slots.acct iEp).data = S.slots.key iCfg) :
    checkEpochAcc (S.slots.slotPtr iEp.val) (S.slots.slotPtr iCfg.val) S.slots.progIdPtr
      S.slots.sPre = .ok () S.slots.sPre := by
  unfold checkEpochAcc
  have hFE := S.facts iEp.val iEp.isLt
  have hFC := S.facts iCfg.val iCfg.isLt
  have hOwnEq : pubkeyEq (ownerPtr (S.slots.slotPtr iEp.val)) S.slots.progIdPtr
      S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd (hFE.owner.trans (hOwn.trans (serializeTx_progId_eq c ms sg ix pid S.bounds).symm))
  have hLen : AccountView.dataLen (S.slots.slotPtr iEp.val) S.slots.sPre =
      .ok EpochOff.size S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU64 (S.slots.slotPtr iEp.val + ABI.accDataLenOffset)) S.slots.sPre = _
    rw [hFE.dataLen, hSz]
    rfl
  have hMagLd : loadU32 (dataPtr (S.slots.slotPtr iEp.val)) EpochOff.magic S.slots.sPre =
      .ok MAGIC_EPOCH S.slots.sPre := by
    change SvmStep.ok (S.slots.sPre.readU32 (dataPtr (S.slots.slotPtr iEp.val) + 0)) S.slots.sPre = _
    rw [hFE.readU32 0 (by
      rw [hSz]
      decide)]
    exact congrArg (SvmStep.ok · S.slots.sPre) hMag
  have hCfgEq : pubkeyEq (dataPtr (S.slots.slotPtr iEp.val) + EpochOff.cfg)
      (keyPtr (S.slots.slotPtr iCfg.val)) S.slots.sPre = .ok true S.slots.sPre :=
    pubkeyEq_fwd ((hFE.readPubkey 8 (by
      rw [hSz]
      decide)).trans (hCfg.trans hFC.key.symm))
  rw [bind_ok hOwnEq, bind_ok (require_succeeds _ _ _ rfl), bind_ok hLen,
    bind_ok (require_succeeds _ _ _ (beq_self_eq_true _)), bind_ok hMagLd,
    bind_ok (require_succeeds _ _ _ (beq_self_eq_true _)), bind_ok hCfgEq]
  exact require_succeeds _ _ _ rfl

theorem stackOnly_readU64_data {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hMem : MemStackOr S.slots.sPre s (fun _ => False)) (i : Fin ms.length)
    (off : UInt64) (hFit : off.toNat + 8 ≤ (S.slots.acct i).data.size) :
    s.readU64 (dataPtr (S.slots.slotPtr i.val) + off) = byteArrayReadU64 (S.slots.acct i).data off.toNat := by
  have hI := S.slots.slot_info (S.nonDup i)
  dsimp only at hI
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDN : (dataPtr (S.slots.slotPtr i.val)).toNat = (S.slots.slotPtr i.val).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hON : (dataPtr (S.slots.slotPtr i.val) + off).toNat = (dataPtr (S.slots.slotPtr i.val)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hEq : s.readU64 (dataPtr (S.slots.slotPtr i.val) + off) =
      S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr i.val) + off) :=
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hMem x (by
        unfold inSpan at hx
        rintro (hLt | hF)
        · omega
        · exact hF)
  rw [hEq]
  exact (S.facts i.val i.isLt).readU64 off hFit

theorem stackOnly_readU8_data {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hMem : MemStackOr S.slots.sPre s (fun _ => False)) (i : Fin ms.length)
    (off : UInt64) (hFit : off.toNat < (S.slots.acct i).data.size) :
    s.readU8 (dataPtr (S.slots.slotPtr i.val) + off) = byteArrayRead (S.slots.acct i).data off.toNat := by
  have hI := S.slots.slot_info (S.nonDup i)
  dsimp only at hI
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDN : (dataPtr (S.slots.slotPtr i.val)).toNat = (S.slots.slotPtr i.val).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hON : (dataPtr (S.slots.slotPtr i.val) + off).toNat = (dataPtr (S.slots.slotPtr i.val)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hEq : s.readU8 (dataPtr (S.slots.slotPtr i.val) + off) =
      S.slots.sPre.readU8 (dataPtr (S.slots.slotPtr i.val) + off) :=
    hMem _ (by
      rintro (hLt | hF)
      · omega
      · exact hF)
  rw [hEq]
  exact (S.facts i.val i.isLt).readU8 off hFit

private theorem stackOnly_readPubkey_eq {s0 s : SvmState} (hMem : MemStackOr s0 s (fun _ => False))
    {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hhi : p.toNat + 32 < 2 ^ 64) :
    readPubkey s p = readPubkey s0 p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hW {q : Ptr} (hq : STACK_MEM_HI.toNat ≤ q.toNat) (hqhi : q.toNat + 8 ≤ 2 ^ 64) :
      s.readU64 q = s0.readU64 q :=
    readU64_eq_of_memEqRange hqhi fun x hx =>
      hMem x (by
        unfold inSpan at hx
        rintro (hLt | hF)
        · omega
        · exact hF)
  have h1 : (p + 8).toNat = p.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h2 : (p + 16).toNat = p.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
  have h3 : (p + 24).toNat = p.toNat + 24 := u64_add_ofNat_toNat_noWrap (k := 24) (by omega)
  unfold readPubkey
  rw [hW hp (by omega), hW (by omega) (by omega), hW (by omega) (by omega), hW (by omega) (by omega)]

theorem stackOnly_readPubkey_data {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hMem : MemStackOr S.slots.sPre s (fun _ => False)) (i : Fin ms.length)
    (off : UInt64) (hFit : off.toNat + 32 ≤ (S.slots.acct i).data.size) :
    readPubkey s (dataPtr (S.slots.slotPtr i.val) + off) = byteArrayReadPubkey (S.slots.acct i).data off.toNat := by
  have hI := S.slots.slot_info (S.nonDup i)
  dsimp only at hI
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hDN : (dataPtr (S.slots.slotPtr i.val)).toNat = (S.slots.slotPtr i.val).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hON : (dataPtr (S.slots.slotPtr i.val) + off).toNat = (dataPtr (S.slots.slotPtr i.val)).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  rw [stackOnly_readPubkey_eq hMem (by omega) (by omega)]
  exact (S.facts i.val i.isLt).readPubkey off hFit

theorem stackOnly_readPubkey_key {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid) {s : SvmState}
    (hMem : MemStackOr S.slots.sPre s (fun _ => False)) (i : Fin ms.length) :
    readPubkey s (keyPtr (S.slots.slotPtr i.val)) = S.slots.key i := by
  have hI := S.slots.slot_info (S.nonDup i)
  dsimp only at hI
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hKN : (keyPtr (S.slots.slotPtr i.val)).toNat = (S.slots.slotPtr i.val).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  rw [stackOnly_readPubkey_eq hMem (by omega) (by omega)]
  exact (S.facts i.val i.isLt).key

/-! ### 3. Commit Readback & Header Frame Utilities -/

theorem slot_readback_of_header {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {sPost : SvmState} {i : Fin ms.length}
    (hWr : metaIsWritable ms (S.slots.key i) = true)
    (hLamNz : (S.slots.acct i).lamports ≠ 0)
    (hHdr : AccMemUnchanged S.slots.sPre sPost (S.slots.slotPtr i.val) 88) :
    ∃ a', (commitTx c ms sg sPost).accts (S.slots.key i) = some a' ∧
      a' = (commitTx c ms sg sPost).acctOrEmpty (S.slots.key i) ∧
      SlotReadback S.slots sPost i := by
  obtain ⟨hRb, hLam⟩ := TxCommitFrame.readback_of_header (S.writableSlot hWr) hLamNz hHdr
  have hPostLam : ((commitTx c ms sg sPost).acctOrEmpty (S.slots.key i)).lamports ≠ 0 :=
    hLam.symm ▸ hLamNz
  cases hAc : (commitTx c ms sg sPost).accts (S.slots.key i) with
  | none =>
    exfalso
    rw [Chain.acctOrEmpty, hAc] at hPostLam
    exact hPostLam rfl
  | some a' =>
    refine ⟨a', rfl, ?_, hRb⟩
    rw [Chain.acctOrEmpty, hAc]

end Percolator.Reward.Proofs
