/-
  Percolator.Insurance.Proofs.InsuranceOp1Rec
  Op 1 (`Deposit`) helper proofs: `cpiDeposit_slot_post` and `op1_rec_branch_post`.
-/
import Percolator.Insurance.Proofs.InsuranceCpiClean
import Percolator.Insurance.Proofs.InsuranceDeposit

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### `cpiDepositInsurance` `SlotFrameInv` Stepping -/

theorem cpiDeposit_slot_post {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    {s s' : SvmState} {accs7 amount : UInt64} {op : UInt8}
    {j0 j1 j2 j3 j4 j5 j6 : Fin ms.length}
    (hNd : ([j0, j1, j2, j3, j4, j5, j6] : List (Fin ms.length)).Nodup)
    (hAccs : s.readU64 (accs7 + 0) = S.slots.slotPtr j0.val ∧
      s.readU64 (accs7 + 8) = S.slots.slotPtr j1.val ∧
      s.readU64 (accs7 + 16) = S.slots.slotPtr j2.val ∧
      s.readU64 (accs7 + 24) = S.slots.slotPtr j3.val ∧
      s.readU64 (accs7 + 32) = S.slots.slotPtr j4.val ∧
      s.readU64 (accs7 + 40) = S.slots.slotPtr j5.val ∧
      s.readU64 (accs7 + 48) = S.slots.slotPtr j6.val)
    (hOpLiq : op = IxOp.depositInsurance ∨ op = IxOp.withdrawInsurance ∨
      op = IxOp.depositBuffer ∨ op = IxOp.withdrawBuffer)
    (hSp : s.stackSp = STACK_MEM_HI - 96)
    (hCoreKey : memReadPubkey s.mem (AccountView.keyPtr (S.slots.slotPtr 9)) =
      (ms[9]'(by omega)).key)
    (hRun : cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount op s = .ok () s')
    {i : Fin ms.length} (hInv : SlotFrameInv (cpi := cpi) S (ms[9]'(by omega)).key i s) :
    SlotPostInv (cpi := cpi) S (ms[9]'(by omega)).key i s' := by
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSub656 : (STACK_MEM_HI - 96 - 560).toNat = 0x2FFFFFD70 := rfl
  have hBuf560 : 0x2FFFFFD70 + 560 ≤ STACK_MEM_HI.toNat := by omega
  unfold cpiDepositInsurance at hRun
  obtain ⟨a0, hL0, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a1, hL1, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a2, hL2, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a3, hL3, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a4, hL4, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a5, hL5, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨a6, hL6, hRun⟩ := ro_peel (ro_loadU64 _ _) hRun
  obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6⟩ := hAccs
  have ha0 : a0 = S.slots.slotPtr j0.val := ((SvmStep.ok.inj hL0).1.symm).trans hR0
  have ha1 : a1 = S.slots.slotPtr j1.val := ((SvmStep.ok.inj hL1).1.symm).trans hR1
  have ha2 : a2 = S.slots.slotPtr j2.val := ((SvmStep.ok.inj hL2).1.symm).trans hR2
  have ha3 : a3 = S.slots.slotPtr j3.val := ((SvmStep.ok.inj hL3).1.symm).trans hR3
  have ha4 : a4 = S.slots.slotPtr j4.val := ((SvmStep.ok.inj hL4).1.symm).trans hR4
  have ha5 : a5 = S.slots.slotPtr j5.val := ((SvmStep.ok.inj hL5).1.symm).trans hR5
  have ha6 : a6 = S.slots.slotPtr j6.val := ((SvmStep.ok.inj hL6).1.symm).trans hR6
  subst ha0 ha1 ha2 ha3 ha4 ha5 ha6
  obtain ⟨buf, sAl, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  have hAl560 : ((560 : UInt64) + 7 &&& 18446744073709551608) = 560 := by decide
  rw [hAl560] at hRun
  obtain ⟨_, sD0, hD0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sD1, hD1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM0, hM0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM1, hM1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM2, hM2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM3, hM3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM4, hM4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM5, hM5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sM6, hM6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI0, hI0, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI1, hI1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI2, hI2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI3, hI3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI4, hI4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI5, hI5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sI6, hI6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, sIx, hIx, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, sInv, hInvRun, hReq⟩ := (bind_ok_iff ..).mp hRun
  have hs' := ro_require _ _ _ _ _ hReq
  subst hs'
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  have hBufEq : s.stackSp - 560 = STACK_MEM_HI - 96 - 560 := by rw [hSp]
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 560) :
      ((s.stackSp - 560) + k).toNat = 0x2FFFFFD70 + k.toNat := by
    rw [hBufEq]
    have h1 := u64_add_toNat_noWrap (a := STACK_MEM_HI - 96 - 560) (b := k) (by omega)
    rw [hSub656] at h1
    exact h1
  have hMAl : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s
      { s with stackSp := s.stackSp - 560 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hMD0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) _ sD0 :=
    moi_storeU8 hD0 (by
      rw [UInt64.add_zero, hBufAdd 544 (by decide)]
      have : (544 : UInt64).toNat = 544 := rfl
      omega)
  have hMD1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) _ sD1 :=
    moi_storeU64_span hD1 (by
      rw [UInt64.add_assoc]
      have h545 : (544 : UInt64) + 1 = 545 := by decide
      rw [h545, hBufAdd 545 (by decide)]
      have : (545 : UInt64).toNat = 545 := rfl
      omega) (fun x _ hx2 => by
        rw [UInt64.add_assoc] at hx2
        have h545 : (544 : UInt64) + 1 = 545 := by decide
        rw [h545, hBufAdd 545 (by decide)] at hx2
        have : (545 : UInt64).toNat = 545 := rfl
        omega)
  have hMeta0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sD1 sM0 := by
    have hA := hBufAdd 40 (by decide)
    have : (40 : UInt64).toNat = 40 := rfl
    exact moi_stackWrite (by omega) (moi_writeMeta hM0 (by omega))
  have hMeta (o : UInt64) (ho : o.toNat + 56 ≤ 560) {u v : SvmState} {a : AccountView}
      {w sg0 : UInt8} (h : writeMeta (s.stackSp - 560 + 40 + o) a w sg0 u = .ok () v) :
      MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
    have hA40 := hBufAdd 40 (by decide)
    have : (40 : UInt64).toNat = 40 := rfl
    have hAo : (s.stackSp - 560 + 40 + o).toNat = 0x2FFFFFD70 + 40 + o.toNat := by
      have h1 := u64_add_toNat_noWrap (a := s.stackSp - 560 + 40) (b := o) (by omega)
      rw [hA40] at h1
      exact h1
    exact moi_stackWrite (by omega) (moi_writeMeta h (by omega))
  have hInfo0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI0 := by
    have hA := hBufAdd 152 (by decide)
    have : (152 : UInt64).toNat = 152 := rfl
    exact moi_stackWrite (by omega) (moi_writeAccountInfo hI0 (by omega))
  have hInfo (o : UInt64) (ho : o.toNat + 208 ≤ 560) {u v : SvmState} {a : AccountView}
      (h : writeAccountInfo (s.stackSp - 560 + 152 + o) a u = .ok () v) :
      MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
    have hA152 := hBufAdd 152 (by decide)
    have : (152 : UInt64).toNat = 152 := rfl
    have hAo : (s.stackSp - 560 + 152 + o).toNat = 0x2FFFFFD70 + 152 + o.toNat := by
      have h1 := u64_add_toNat_noWrap (a := s.stackSp - 560 + 152) (b := o) (by omega)
      rw [hA152] at h1
      exact h1
    exact moi_stackWrite (by omega) (moi_writeAccountInfo h (by omega))
  obtain ⟨hMIx, hBufPk⟩ := moi_writeInstruction hIx (by
    rw [hBufEq]
    omega)
  have hMStage : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s sIx := by
    refine moi_trans hMAl (moi_trans hMD0 (moi_trans hMD1
      (moi_trans hMeta0
      (moi_trans (hMeta 16 (by decide) hM1)
      (moi_trans (hMeta 32 (by decide) hM2)
      (moi_trans (hMeta 48 (by decide) hM3)
      (moi_trans (hMeta 64 (by decide) hM4)
      (moi_trans (hMeta 80 (by decide) hM5)
      (moi_trans (hMeta 96 (by decide) hM6)
      (moi_trans hInfo0
      (moi_trans (hInfo 56 (by decide) hI1)
      (moi_trans (hInfo 112 (by decide) hI2)
      (moi_trans (hInfo 168 (by decide) hI3)
      (moi_trans (hInfo 224 (by decide) hI4)
      (moi_trans (hInfo 280 (by decide) hI5)
      (moi_trans (hInfo 336 (by decide) hI6)
        (moi_stackWrite (by
          rw [hBufEq]
          omega) hMIx)))))))))))))))))
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hInvIx : SlotFrameInv (cpi := cpi) S (ms[9]'(by omega)).key i sIx := by
    refine slotFrameInv_of_memDisj hInv hMStage.direct hMStage.cpi hMStage.priv ?_ ?_
    · intro j x hx1 _
      have hLo := (S.slots.slot_info (S.nonDup j)).1
      exact hMStage.memOut x (by omega)
    · intro x hx1 _
      have hLo := (S.slots.slot_info (S.nonDup i)).1
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      have hInf := (S.slots.slot_info (S.nonDup i)).2.1
      have hD : (S.slots.dataPtr i.val).toNat = (S.slots.slotPtr i.val).toNat + 88 :=
        u64_add_toNat_noWrap (by omega)
      exact hMStage.memOut x (by omega)
  have hCallee : memReadPubkey sIx.mem (memReadU64 sIx.mem (s.stackSp - 560)) =
      (ms[9]'(by omega)).key := by
    rw [hBufPk]
    have hLo9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).1
    have hInf9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).2.1
    dsimp only at hLo9 hInf9
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW : (AccountView.keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hPkEq := memReadPubkey_eq_of_mem_bytes (s1 := sIx) (s2 := s)
      (p := AccountView.keyPtr (S.slots.slotPtr 9)) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 9))
          (b := UInt64.ofNat k) (by omega)
        exact hMStage.memOut _ (by omega)
    exact hPkEq.trans hCoreKey
  have hInfosStk : (s.stackSp - 560 + 152).toNat + 56 * (7 : UInt64).toNat ≤
      STACK_MEM_HI.toNat := by
    rw [hBufAdd 152 (by decide)]
    have : (152 : UInt64).toNat = 152 := rfl
    have : (7 : UInt64).toNat = 7 := rfl
    omega
  obtain ⟨hBufDp, hBufDl⟩ := moi_writeInstruction_dp_dl hIx (by
    rw [hBufEq]
    omega)
  have hBuf544Nat : (s.stackSp - 560 + 544).toNat = 0x2FFFFFD70 + 544 := by
    have h := hBufAdd 544 (by decide)
    have : (544 : UInt64).toNat = 544 := rfl
    omega
  have hOpD0 : sD0.mem (s.stackSp - 560 + 544) = op := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD0
    simp only [SvmState.writeU8, UInt64.add_zero, beq_self_eq_true, ↓reduceIte]
  have hNot544 : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) sD0 sIx := by
    have hD1Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) sD0 sD1 :=
      moi_storeU64_span hD1 (by
        rw [UInt64.add_assoc, show (544 : UInt64) + 1 = 545 from by decide, hBufAdd 545 (by decide)]
        have : (545 : UInt64).toNat = 545 := rfl
        omega) (fun x hx1 _ => by
        rw [UInt64.add_assoc, show (544 : UInt64) + 1 = 545 from by decide, hBufAdd 545 (by decide)] at hx1
        have : (545 : UInt64).toNat = 545 := rfl
        omega)
    have hMOut (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 16 ≤ 112)
        {u v : SvmState} {a : AccountView} {w sg0 : UInt8}
        (h : writeMeta (s.stackSp - 560 + 40 + o) a w sg0 u = .ok () v) :
        MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) u v := by
      have hA40 := hBufAdd 40 (by decide)
      have : (40 : UInt64).toNat = 40 := rfl
      have hAo : (s.stackSp - 560 + 40 + o).toNat = 0x2FFFFFD70 + 40 + on := by
        rw [u64_add_toNat_noWrap (by omega), hA40, hOn]
        omega
      exact moi_mono (moi_writeMeta h (by omega)) fun x hx => by omega
    have hIOut (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 56 ≤ 392)
        {u v : SvmState} {a : AccountView}
        (h : writeAccountInfo (s.stackSp - 560 + 152 + o) a u = .ok () v) :
        MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) u v := by
      have hA152 := hBufAdd 152 (by decide)
      have : (152 : UInt64).toNat = 152 := rfl
      have hAo : (s.stackSp - 560 + 152 + o).toNat = 0x2FFFFFD70 + 152 + on := by
        rw [u64_add_toNat_noWrap (by omega), hA152, hOn]
        omega
      exact moi_mono (moi_writeAccountInfo h (by omega)) fun x hx => by omega
    have hM0Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) sD1 sM0 := by
      have hA40 := hBufAdd 40 (by decide)
      have : (40 : UInt64).toNat = 40 := rfl
      exact moi_mono (moi_writeMeta hM0 (by omega)) fun x hx => by omega
    have hI0Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) sM6 sI0 := by
      have hA152 := hBufAdd 152 (by decide)
      have : (152 : UInt64).toNat = 152 := rfl
      exact moi_mono (moi_writeAccountInfo hI0 (by omega)) fun x hx => by omega
    have hIxOut : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFD70 + 544) sI6 sIx :=
      moi_mono hMIx fun x hx => by
        rw [hBufEq, hSub656] at hx
        omega
    exact moi_trans hD1Out (moi_trans hM0Out
      (moi_trans (hMOut 16 16 rfl (by omega) hM1)
      (moi_trans (hMOut 32 32 rfl (by omega) hM2)
      (moi_trans (hMOut 48 48 rfl (by omega) hM3)
      (moi_trans (hMOut 64 64 rfl (by omega) hM4)
      (moi_trans (hMOut 80 80 rfl (by omega) hM5)
      (moi_trans (hMOut 96 96 rfl (by omega) hM6)
      (moi_trans hI0Out
      (moi_trans (hIOut 56 56 rfl (by omega) hI1)
      (moi_trans (hIOut 112 112 rfl (by omega) hI2)
      (moi_trans (hIOut 168 168 rfl (by omega) hI3)
      (moi_trans (hIOut 224 224 rfl (by omega) hI4)
      (moi_trans (hIOut 280 280 rfl (by omega) hI5)
      (moi_trans (hIOut 336 336 rfl (by omega) hI6) hIxOut))))))))))))))
  have hOpByte : sIx.mem (memReadU64 sIx.mem (s.stackSp - 560 + 24)) = op := by
    rw [hBufDp]
    exact (hNot544.memOut _ (by omega)).trans hOpD0
  have hMPreI : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s sM6 :=
    moi_trans hMAl (moi_trans hMD0 (moi_trans hMD1
      (moi_trans hMeta0 (moi_trans (hMeta 16 (by decide) hM1)
      (moi_trans (hMeta 32 (by decide) hM2) (moi_trans (hMeta 48 (by decide) hM3)
      (moi_trans (hMeta 64 (by decide) hM4) (moi_trans (hMeta 80 (by decide) hM5)
        (hMeta 96 (by decide) hM6)))))))))
  have hLensM6 : ∀ j : Fin ms.length,
      sM6.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
    intro j
    rw [← hInv.dataLens j]
    have hLo := (S.slots.slot_info (S.nonDup j)).1
    have hInf := (S.slots.slot_info (S.nonDup j)).2.1
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
        (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
    refine readU64_eq_of_mem_eq fun m hm => ?_
    have hMNat : (UInt64.ofNat m).toNat = m := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
      (b := UInt64.ofNat m) (by omega)
    exact hMPreI.memOut _ (by omega)
  have hClean : CpiInfosClean sIx.mem (decodeCpiInfos sIx.mem (s.stackSp - 560 + 152) 7) :=
    (cpi7_infos_clean S (buf := s.stackSp - 560) (by
      rw [hBufEq, hSub656]
      omega) hNd hI0 hI1 hI2 hI3 hI4 hI5 hI6
      (fun x hx1 _ => hMIx.memOut x (by
        rw [hBufEq, hSub656] at hx1 ⊢
        omega))
      hLensM6 hInvIx.markers).1
  exact slotFrameInv_of_cpi hInvIx hInvRun hInfosStk hCallee hBufDl
    (by
      dsimp only
      rw [hOpByte]
      exact hOpLiq)
    hClean


/-! ### Op 1 Receipt Branch Frame & Post-State -/

theorem op1_rec_branch_post {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    {pool receipt : TxAccMeta}
    (hK0 : (ms[0]'(by omega)).key = pool.key)
    (hK1 : (ms[1]'(by omega)).key = receipt.key)
    (hRecSz : (c.acctOrEmpty receipt.key).data.size = InsRecOff.size.toNat)
    (hExistRec : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pool = pool.key ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).owner =
        (ms[2]'(by omega)).key)
    {rMagic : UInt32} {sRec : SvmState}
    (hRMEq : rMagic = (serializeTxWithCpi c ms sg ix pid cpi).readU32
      (S.slots.dataPtr 1 + InsRecOff.magic))
    (hRecBranch : (if (rMagic == 0) = true then
        (AccountView.isSigner (S.slots.slotPtr 1) >>= fun recSig =>
          SolanaM.require recSig Err.missingRequiredSignature >>= fun _ =>
          zeroWords (S.slots.dataPtr 1) 0 (InsRecOff.size >>> 3) >>= fun _ =>
          storeU32 (S.slots.dataPtr 1) InsRecOff.magic MAGIC_INS_RECPT >>= fun _ =>
          pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)) >>= fun _ =>
          pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)))
      else
        (SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic >>= fun _ =>
          pubkeyEq (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)) >>= fun recPoolOk =>
          SolanaM.require recPoolOk IErr.poolMismatch >>= fun _ =>
          pubkeyEq (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)) >>= fun recOwnOk =>
          SolanaM.require recOwnOk PErr.ownerMismatch))
        (serializeTxWithCpi c ms sg ix pid cpi) = .ok () sRec) :
    MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size)
        (serializeTxWithCpi c ms sg ix pid cpi) sRec ∧
      sRec.stackSp = STACK_MEM_HI ∧
      sRec.readU32 (S.slots.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      memReadPubkey sRec.mem (S.slots.dataPtr 1 + InsRecOff.pool) = pool.key ∧
      sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0 then 0
        else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares := by
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hS0Mem : s0.mem = S.slots.sPre.mem := rfl
  have hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
    have hA : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK1
    rw [hA]
    exact hRecSz
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hR0Mag : s0.readU32 (S.slots.dataPtr 1 + InsRecOff.magic) =
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic := by
    have hA : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK1
    have hR := (S.facts 1 (by omega)).readU32 InsRecOff.magic (by
      change (0 : UInt64).toNat + 4 ≤ (S.slots.acct ⟨1, by omega⟩).data.size
      rw [hA, hRecSz]
      decide)
    rw [hA] at hR
    exact hR
  by_cases hRm0 : (rMagic == 0) = true
  · rw [ite_eq_left hRm0] at hRecBranch
    have hMag0 : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0 := by
      rw [← hR0Mag]
      exact hRMEq.symm.trans (beq_iff_eq.mp hRm0)
    obtain ⟨_, _, hRecBranch⟩ := ro_peel (ro_isSigner _) hRecBranch
    obtain ⟨_, _, hRecBranch⟩ := ro_peel (ro_require _ _) hRecBranch
    obtain ⟨_, sZ, hZ, hRecBranch⟩ := (bind_ok_iff ..).mp hRecBranch
    obtain ⟨_, sM, hM, hRecBranch⟩ := (bind_ok_iff ..).mp hRecBranch
    obtain ⟨_, sP, hP, hO⟩ := (bind_ok_iff ..).mp hRecBranch
    change zeroWords (S.slots.dataPtr 1) 0 (InsRecOff.size >>> 3) s0 = .ok () sZ at hZ
    change storeU32 (S.slots.dataPtr 1) InsRecOff.magic MAGIC_INS_RECPT sZ = .ok () sM at hM
    change pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.pool) (AccountView.keyPtr (S.slots.slotPtr 0)) sM =
      .ok () sP at hP
    change pubkeyCopy (S.slots.dataPtr 1 + InsRecOff.owner) (AccountView.keyPtr (S.slots.slotPtr 2)) sP =
      .ok () sRec at hO
    have hSz136 : InsRecOff.size.toNat = 136 := rfl
    have hZero : (0 : UInt64).toNat = 0 := rfl
    have h17 : (InsRecOff.size >>> 3).toNat = 17 := by decide
    have hMZ : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size) s0 sZ :=
      moi_zeroWords 17 0 (InsRecOff.size >>> 3) h17 hZ (by omega) fun x hx1 hx2 =>
        ⟨by omega, by omega⟩
    have hMM : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size) sZ sM :=
      moi_storeU32_span hM (by
        change (S.slots.dataPtr 1 + 0).toNat + 4 ≤ 2 ^ 64
        rw [UInt64.add_zero]
        omega) fun x hx1 hx2 => by
          change (S.slots.dataPtr 1 + 0).toNat ≤ x.toNat at hx1
          change x.toNat < (S.slots.dataPtr 1 + 0).toNat + 4 at hx2
          rw [UInt64.add_zero] at hx1 hx2
          exact ⟨by omega, by omega⟩
    have hPoolOff : InsRecOff.pool.toNat = 16 := rfl
    have hOwnOff : InsRecOff.owner.toNat = 48 := rfl
    have hA16 : (S.slots.dataPtr 1 + InsRecOff.pool).toNat = (S.slots.dataPtr 1).toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    have hA48 : (S.slots.dataPtr 1 + InsRecOff.owner).toNat = (S.slots.dataPtr 1).toNat + 48 :=
      u64_add_toNat_noWrap (by omega)
    have hMP : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size) sM sP :=
      moi_pubkeyCopy hP (by omega) fun x hx1 hx2 => ⟨by omega, by omega⟩
    have hMO : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat ≤ x.toNat ∧
        x.toNat < (S.slots.dataPtr 1).toNat + (S.slots.acct ⟨1, by omega⟩).data.size) sP sRec :=
      moi_pubkeyCopy hO (by omega) fun x hx1 hx2 => ⟨by omega, by omega⟩
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW0 : (AccountView.keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hNe01 : (⟨0, by omega⟩ : Fin ms.length) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide)
    have hDisj01 := TxCommitFrame.slotDisjoint hNe01 (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
    have hSpRec' : sRec.stackSp = STACK_MEM_HI := by
      have hSpZ : sZ.stackSp = s0.stackSp := by
        have hGo : ∀ (n : Nat) (o w : UInt64) {u v : SvmState}, w.toNat = n →
            zeroWords (S.slots.dataPtr 1) o w u = .ok () v → v.stackSp = u.stackSp := by
          intro n
          induction n with
          | zero =>
            intro o w u v hw h
            have hw0 : (w == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hw)
            rw [zeroWords.eq_def] at h
            simp only [hw0, ↓reduceDIte] at h
            obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
            rfl
          | succ k ih =>
            intro o w u v hw h
            have hNe : ¬ (w == 0) = true := fun h0 => by
              have := beq_iff_eq.mp h0
              subst this
              cases hw
            rw [zeroWords.eq_def] at h
            simp only [hNe] at h
            obtain ⟨_, u1, hu1, hr⟩ := (bind_ok_iff ..).mp h
            have h1 : (1 : UInt64).toNat = 1 := rfl
            have hSub : (w - 1).toNat = k := by
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
              omega
            have hu1Sp : u1.stackSp = u.stackSp := by
              obtain ⟨_, rfl⟩ := SvmStep.ok.inj hu1
              rfl
            exact (ih _ _ hSub hr).trans hu1Sp
        exact hGo 17 0 _ h17 hZ
      have hSpM : sM.stackSp = sZ.stackSp := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hM
        rfl
      have hSpPk : ∀ {d s' : Ptr} {u v : SvmState}, pubkeyCopy d s' u = .ok () v → v.stackSp = u.stackSp := by
        intro d s' u v h
        unfold pubkeyCopy at h
        obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
        obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
        obtain ⟨_, _, h3, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
        obtain ⟨_, _, h4, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
        obtain ⟨_, _, h5, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
        obtain ⟨_, _, h6, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h6
        obtain ⟨_, _, h7, h8⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h7
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj h8
        rfl
      exact (hSpPk hO).trans ((hSpPk hP).trans (hSpM.trans hSpZ))
    have hShZero : sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = 0 := by
      have hZSh : sZ.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = 0 := by
        rw [zeroWords.eq_def] at hZ
        have hNe0 : ¬ ((InsRecOff.size >>> 3) == 0) = true := by decide
        simp only [hNe0] at hZ
        obtain ⟨_, sZ1, hZ1, hZRest⟩ := (bind_ok_iff ..).mp hZ
        rw [zeroWords.eq_def] at hZRest
        have hNe1 : ¬ (((InsRecOff.size >>> 3) - 1) == 0) = true := by decide
        simp only [hNe1] at hZRest
        obtain ⟨_, sZ2, hZ2, hZTail⟩ := (bind_ok_iff ..).mp hZRest
        have hVal2 : sZ2.readU64 (S.slots.dataPtr 1 + 8) = 0 := by
          obtain ⟨_, rfl⟩ := SvmStep.ok.inj hZ2
          exact readU64_writeU64_same' sZ1 (S.slots.dataPtr 1 + 8) 0
        have hMTail : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat + 16 ≤ x.toNat) sZ2 sZ := by
          have h15 : (((InsRecOff.size >>> 3) - 1) - 1).toNat = 15 := by decide
          have hA16' : (0 + 8 + 8 : UInt64).toNat = 16 := by decide
          exact moi_zeroWords 15 (0 + 8 + 8) _ h15 hZTail (by omega) (fun x hx1 _ => by omega)
        have hA8 : (S.slots.dataPtr 1 + InsRecOff.shares).toNat = (S.slots.dataPtr 1).toNat + 8 :=
          u64_add_toNat_noWrap (by
            have : InsRecOff.shares.toNat = 8 := rfl
            omega)
        have hEq := readU64_eq_of_mem_eq (s1 := sZ) (s2 := sZ2)
          (p := S.slots.dataPtr 1 + InsRecOff.shares) fun k hk => by
            have hKNat : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1 + InsRecOff.shares)
              (b := UInt64.ofNat k) (by omega)
            exact hMTail.memOut _ (by omega)
        exact hEq.trans hVal2
      have hMDisj : MemOnlyIn (fun x => x.toNat < (S.slots.dataPtr 1).toNat + 4 ∨
          (S.slots.dataPtr 1).toNat + 16 ≤ x.toNat) sZ sRec :=
        moi_trans (moi_storeU32_span hM (by
            change (S.slots.dataPtr 1 + 0).toNat + 4 ≤ 2 ^ 64
            rw [UInt64.add_zero]
            omega) (fun x _ hx2 => by
              change x.toNat < (S.slots.dataPtr 1 + 0).toNat + 4 at hx2
              rw [UInt64.add_zero] at hx2
              exact Or.inl hx2))
          (moi_trans (moi_pubkeyCopy hP (by omega) (fun x hx1 _ => Or.inr (by omega)))
            (moi_pubkeyCopy hO (by omega) (fun x hx1 _ => Or.inr (by omega))))
      have hA8 : (S.slots.dataPtr 1 + InsRecOff.shares).toNat = (S.slots.dataPtr 1).toNat + 8 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.shares.toNat = 8 := rfl
          omega)
      have hEq := readU64_eq_of_mem_eq (s1 := sRec) (s2 := sZ)
        (p := S.slots.dataPtr 1 + InsRecOff.shares) fun k hk => by
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1 + InsRecOff.shares)
            (b := UInt64.ofNat k) (by omega)
          exact hMDisj.memOut _ (by omega)
      exact hEq.trans hZSh
    have hMagEnd : sRec.readU32 (S.slots.dataPtr 1 + InsRecOff.magic) = MAGIC_INS_RECPT := by
      have hM1 : sM.readU32 (S.slots.dataPtr 1) = MAGIC_INS_RECPT := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hM
        simp only [InsRecOff.magic, UInt64.add_zero]
        exact readU32_writeU32_same sZ (S.slots.dataPtr 1) MAGIC_INS_RECPT
      have hMPDisj : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat + 16 ≤ x.toNat ∧
          x.toNat < (S.slots.dataPtr 1).toNat + 80) sM sRec :=
        moi_trans (moi_pubkeyCopy hP (by omega) (fun x hx1 hx2 => by omega))
          (moi_pubkeyCopy hO (by omega) (fun x hx1 hx2 => by omega))
      have hEq32 : sRec.readU32 (S.slots.dataPtr 1) = sM.readU32 (S.slots.dataPtr 1) := by
        refine readU32_eq_of_mem_eq fun k hk => ?_
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hA := u64_add_toNat_noWrap (a := S.slots.dataPtr 1) (b := UInt64.ofNat k) (by omega)
        exact hMPDisj.memOut _ (by omega)
      simpa only [InsRecOff.magic, UInt64.add_zero] using hEq32.trans hM1
    have hPoolEnd : memReadPubkey sRec.mem (S.slots.dataPtr 1 + InsRecOff.pool) = pool.key := by
      have hPk0 : memReadPubkey s0.mem (AccountView.keyPtr (S.slots.slotPtr 0)) = pool.key := by
        rw [hS0Mem]
        have hF := (S.facts 0 (by omega)).key
        have hK0' : S.slots.key ⟨0, by omega⟩ = pool.key := by
          unfold TxSlotBundle.key TxSlotBundle.accMeta
          exact hK0
        rw [hK0'] at hF
        exact hF
      have hPkM : memReadPubkey sM.mem (AccountView.keyPtr (S.slots.slotPtr 0)) = pool.key := by
        have hMZM := moi_trans hMZ hMM
        have hEq := memReadPubkey_eq_of_mem_bytes (s1 := sM) (s2 := s0)
          (p := AccountView.keyPtr (S.slots.slotPtr 0)) fun k hk => by
            have hKNat : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 0))
              (b := UInt64.ofNat k) (by omega)
            refine hMZM.memOut _ ?_
            rintro ⟨h11, h12⟩
            rcases hDisj01 with hL | hR
            · dsimp only at hL
              omega
            · dsimp only at hR
              omega
        exact hEq.trans hPk0
      have hDisjPK : spansDisjoint (S.slots.dataPtr 1 + InsRecOff.pool) 32
          (AccountView.keyPtr (S.slots.slotPtr 0)) 32 := by
        unfold spansDisjoint
        have h32 : (32 : UInt64).toNat = 32 := rfl
        rcases hDisj01 with hL | hR
        · dsimp only at hL
          right
          omega
        · dsimp only at hR
          left
          omega
      have hPCopy : memReadPubkey sP.mem (S.slots.dataPtr 1 + InsRecOff.pool) =
          memReadPubkey sM.mem (AccountView.keyPtr (S.slots.slotPtr 0)) := by
        rw [memReadPubkey_eq_readPubkey (s := sP), memReadPubkey_eq_readPubkey (s := sM)]
        exact SymExec.readPubkey_of_pubkeyCopy hDisjPK (by omega) (by omega) hP (fun _ _ => rfl)
      have hODisj : MemOnlyIn (fun x => (S.slots.dataPtr 1).toNat + 48 ≤ x.toNat ∧
          x.toNat < (S.slots.dataPtr 1).toNat + 80) sP sRec :=
        moi_pubkeyCopy hO (by omega) fun x hx1 hx2 => by omega
      have hPkEq := memReadPubkey_eq_of_mem_bytes (s1 := sRec) (s2 := sP)
        (p := S.slots.dataPtr 1 + InsRecOff.pool) fun k hk => by
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1 + InsRecOff.pool)
            (b := UInt64.ofNat k) (by omega)
          exact hODisj.memOut _ (by omega)
      exact (hPkEq.trans hPCopy).trans hPkM
    refine ⟨moi_trans hMZ (moi_trans hMM (moi_trans hMP hMO)), hSpRec', hMagEnd, hPoolEnd, ?_⟩
    simp only [hMag0, ↓reduceIte]
    exact hShZero
  · rw [ite_eq_right hRm0] at hRecBranch
    have hMagNe : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 := by
      intro h0
      rw [← hR0Mag] at h0
      exact hRm0 (beq_iff_eq.mpr (hRMEq.trans h0))
    have hsRec : sRec = s0 :=
      (ro_bind (ro_require _ _) fun _ =>
        ro_bind (ro_pubkeyEq _ _) fun _ => ro_bind (ro_require _ _) fun _ =>
        ro_bind (ro_pubkeyEq _ _) fun _ => ro_require _ _) s0 () sRec hRecBranch
    subst hsRec
    obtain ⟨hExMag, hExPool, _⟩ := hExistRec hMagNe
    have hA1 : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK1
    have hPool0 : memReadPubkey s0.mem (S.slots.dataPtr 1 + InsRecOff.pool) = pool.key := by
      have hR := (S.facts 1 (by omega)).readPubkey InsRecOff.pool (by
        change (16 : UInt64).toNat + 32 ≤ (S.slots.acct ⟨1, by omega⟩).data.size
        rw [hA1, hRecSz]
        decide)
      rw [hA1, show InsRecOff.pool.toNat = 16 from rfl] at hR
      rw [hS0Mem, memReadPubkey_eq_readPubkey (s := S.slots.sPre)]
      exact hR.trans hExPool
    have hSh0 : s0.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares := by
      have hR := (S.facts 1 (by omega)).readU64 InsRecOff.shares (by
        change (8 : UInt64).toNat + 8 ≤ (S.slots.acct ⟨1, by omega⟩).data.size
        rw [hA1, hRecSz]
        decide)
      rw [hA1] at hR
      have hEq : s0.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
          S.slots.sPre.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) := by
        show memReadU64 s0.mem _ = memReadU64 S.slots.sPre.mem _
        rw [hS0Mem]
      rw [hEq]
      exact hR
    refine ⟨moi_refl s0, rfl, hR0Mag.trans hExMag, hPool0, ?_⟩
    simp only [hMagNe, ↓reduceIte]
    exact hSh0

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
