/-
  Percolator.Insurance.Proofs.InsuranceOp2Frame
  Op 2 (`Withdraw`) direct-mode CPI slot-preservation frame (`op2_slot_frame`):
  preserves every non-`{pool, receipt}` account (live `pid`-owned bytes for ANY `cpi`, non-`pid`
  ownership under `CpiNoForgePid`) AND commits `pool`/`receipt` ownership and sizes when
  `pid ≠ core.key`.
-/
import Percolator.Insurance.Proofs.InsuranceCpiClean
import Percolator.Insurance.Proofs.InsuranceWithdraw

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

private theorem cpiWithdraw_slot_post {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    {s s' : SvmState} {accs7 amount mk cd dl tag : UInt64} {bump op : UInt8}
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
    (hRun : cpiWithdrawInsurance (S.slots.slotPtr 9) accs7 amount mk cd dl bump op tag s = .ok () s')
    {i : Fin ms.length} (hInv : SlotFrameInv (cpi := cpi) S (ms[9]'(by omega)).key i s) :
    SlotPostInv (cpi := cpi) S (ms[9]'(by omega)).key i s' := by
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSub832 : (STACK_MEM_HI - 96 - 736).toNat = 0x2FFFFFCC0 := rfl
  have hBuf736 : 0x2FFFFFCC0 + 736 ≤ STACK_MEM_HI.toNat := by omega
  unfold cpiWithdrawInsurance at hRun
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
  have hAl736 : ((736 : UInt64) + 7 &&& 18446744073709551608) = 736 := by decide
  rw [hAl736] at hRun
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
  obtain ⟨_, sSd, hSd, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, sInv, hInvRun, hReq⟩ := (bind_ok_iff ..).mp hRun
  have hs' := ro_require _ _ _ _ _ hReq
  rw [hs']
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  have hBufEq : s.stackSp - 736 = STACK_MEM_HI - 96 - 736 := by rw [hSp]
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 736) :
      ((s.stackSp - 736) + k).toNat = 0x2FFFFFCC0 + k.toNat := by
    rw [hBufEq]
    have h1 := u64_add_toNat_noWrap (a := STACK_MEM_HI - 96 - 736) (b := k) (by omega)
    rw [hSub832] at h1
    exact h1
  have hMAl : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s
      { s with stackSp := s.stackSp - 736 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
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
  have hMeta (o : UInt64) (ho : o.toNat + 56 ≤ 736) {u v : SvmState} {a : AccountView}
      {w sg0 : UInt8} (h : writeMeta (s.stackSp - 736 + 40 + o) a w sg0 u = .ok () v) :
      MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
    have hA40 := hBufAdd 40 (by decide)
    have : (40 : UInt64).toNat = 40 := rfl
    have hAo : (s.stackSp - 736 + 40 + o).toNat = 0x2FFFFFCC0 + 40 + o.toNat := by
      have h1 := u64_add_toNat_noWrap (a := s.stackSp - 736 + 40) (b := o) (by omega)
      rw [hA40] at h1
      exact h1
    exact moi_stackWrite (by omega) (moi_writeMeta h (by omega))
  have hInfo0 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sM6 sI0 := by
    have hA := hBufAdd 152 (by decide)
    have : (152 : UInt64).toNat = 152 := rfl
    exact moi_stackWrite (by omega) (moi_writeAccountInfo hI0 (by omega))
  have hInfo (o : UInt64) (ho : o.toNat + 208 ≤ 736) {u v : SvmState} {a : AccountView}
      (h : writeAccountInfo (s.stackSp - 736 + 152 + o) a u = .ok () v) :
      MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
    have hA152 := hBufAdd 152 (by decide)
    have : (152 : UInt64).toNat = 152 := rfl
    have hAo : (s.stackSp - 736 + 152 + o).toNat = 0x2FFFFFCC0 + 152 + o.toNat := by
      have h1 := u64_add_toNat_noWrap (a := s.stackSp - 736 + 152) (b := o) (by omega)
      rw [hA152] at h1
      exact h1
    exact moi_stackWrite (by omega) (moi_writeAccountInfo h (by omega))
  obtain ⟨hMIx, hBufPk⟩ := moi_writeInstruction hIx (by
    rw [hBufEq]
    omega)
  have h560n : (560 : UInt64).toNat = 560 := rfl
  have hBuf560 := hBufAdd 560 (by decide)
  have hMSd := moi_writeInsPoolPdaSeedsD hSd (by omega)
  have hMStage : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s sSd :=
    moi_trans hMAl (moi_trans hMD0 (moi_trans hMD1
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
      (moi_trans (moi_stackWrite (by
          rw [hBufEq]
          omega) hMIx)
        (moi_stackWrite (by omega) hMSd))))))))))))))))))
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hInvSd : SlotFrameInv (cpi := cpi) S (ms[9]'(by omega)).key i sSd := by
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
  have hBufPkSd : memReadU64 sSd.mem (s.stackSp - 736) = AccountView.keyPtr (S.slots.slotPtr 9) := by
    rw [← hBufPk, memReadU64_eq_readU64 (s := sSd), memReadU64_eq_readU64 (s := sIx)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA : (s.stackSp - 736 + UInt64.ofNat k).toNat = 0x2FFFFFCC0 + k := by
      have h1 := hBufAdd (UInt64.ofNat k) (by omega)
      rw [hKNat] at h1
      exact h1
    exact hMSd.memOut _ (by omega)
  have hCallee : memReadPubkey sSd.mem (memReadU64 sSd.mem (s.stackSp - 736)) =
      (ms[9]'(by omega)).key := by
    rw [hBufPkSd]
    have hLo9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).1
    have hInf9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).2.1
    dsimp only at hLo9 hInf9
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW : (AccountView.keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hPkEq := memReadPubkey_eq_of_mem_bytes (s1 := sSd) (s2 := s)
      (p := AccountView.keyPtr (S.slots.slotPtr 9)) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 9))
          (b := UInt64.ofNat k) (by omega)
        exact hMStage.memOut _ (by omega)
    exact hPkEq.trans hCoreKey
  have hInfosStk : (s.stackSp - 736 + 152).toNat + 56 * (7 : UInt64).toNat ≤
      STACK_MEM_HI.toNat := by
    rw [hBufAdd 152 (by decide)]
    have : (152 : UInt64).toNat = 152 := rfl
    have : (7 : UInt64).toNat = 7 := rfl
    omega
  obtain ⟨hBufDpIx, hBufDlIx⟩ := moi_writeInstruction_dp_dl hIx (by
    rw [hBufEq]
    omega)
  have hSdPres64 (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 8 ≤ 40) :
      memReadU64 sSd.mem (s.stackSp - 736 + o) = memReadU64 sIx.mem (s.stackSp - 736 + o) := by
    rw [memReadU64_eq_readU64 (s := sSd), memReadU64_eq_readU64 (s := sIx)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA1 : (s.stackSp - 736 + o).toNat = 0x2FFFFFCC0 + on := by
      rw [hBufAdd o (by omega), hOn]
    have hA2 := u64_add_toNat_noWrap (a := s.stackSp - 736 + o) (b := UInt64.ofNat k) (by omega)
    exact hMSd.memOut _ (by omega)
  have hBufDp : memReadU64 sSd.mem (s.stackSp - 736 + 24) = s.stackSp - 736 + 544 :=
    (hSdPres64 24 24 rfl (by omega)).trans hBufDpIx
  have hBufDl : memReadU64 sSd.mem (s.stackSp - 736 + 32) = 9 :=
    (hSdPres64 32 32 rfl (by omega)).trans hBufDlIx
  have hBuf544Nat : (s.stackSp - 736 + 544).toNat = 0x2FFFFFCC0 + 544 := by
    have h := hBufAdd 544 (by decide)
    have : (544 : UInt64).toNat = 544 := rfl
    omega
  have hOpD0 : sD0.mem (s.stackSp - 736 + 544) = op := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj hD0
    simp only [SvmState.writeU8, UInt64.add_zero, beq_self_eq_true, ↓reduceIte]
  have hNot544 : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sD0 sSd := by
    have hD1Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sD0 sD1 :=
      moi_storeU64_span hD1 (by
        rw [UInt64.add_assoc, show (544 : UInt64) + 1 = 545 from by decide, hBufAdd 545 (by decide)]
        have : (545 : UInt64).toNat = 545 := rfl
        omega) (fun x hx1 _ => by
        rw [UInt64.add_assoc, show (544 : UInt64) + 1 = 545 from by decide, hBufAdd 545 (by decide)] at hx1
        have : (545 : UInt64).toNat = 545 := rfl
        omega)
    have hMOut (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 16 ≤ 112)
        {u v : SvmState} {a : AccountView} {w sg0 : UInt8}
        (h : writeMeta (s.stackSp - 736 + 40 + o) a w sg0 u = .ok () v) :
        MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) u v := by
      have hA40 := hBufAdd 40 (by decide)
      have : (40 : UInt64).toNat = 40 := rfl
      have hAo : (s.stackSp - 736 + 40 + o).toNat = 0x2FFFFFCC0 + 40 + on := by
        rw [u64_add_toNat_noWrap (by omega), hA40, hOn]
        omega
      exact moi_mono (moi_writeMeta h (by omega)) fun x hx => by omega
    have hIOut (o : UInt64) (on : Nat) (hOn : o.toNat = on) (ho : on + 56 ≤ 392)
        {u v : SvmState} {a : AccountView}
        (h : writeAccountInfo (s.stackSp - 736 + 152 + o) a u = .ok () v) :
        MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) u v := by
      have hA152 := hBufAdd 152 (by decide)
      have : (152 : UInt64).toNat = 152 := rfl
      have hAo : (s.stackSp - 736 + 152 + o).toNat = 0x2FFFFFCC0 + 152 + on := by
        rw [u64_add_toNat_noWrap (by omega), hA152, hOn]
        omega
      exact moi_mono (moi_writeAccountInfo h (by omega)) fun x hx => by omega
    have hM0Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sD1 sM0 := by
      have hA40 := hBufAdd 40 (by decide)
      have : (40 : UInt64).toNat = 40 := rfl
      exact moi_mono (moi_writeMeta hM0 (by omega)) fun x hx => by omega
    have hI0Out : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sM6 sI0 := by
      have hA152 := hBufAdd 152 (by decide)
      have : (152 : UInt64).toNat = 152 := rfl
      exact moi_mono (moi_writeAccountInfo hI0 (by omega)) fun x hx => by omega
    have hIxOut : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sI6 sIx :=
      moi_mono hMIx fun x hx => by
        rw [hBufEq, hSub832] at hx
        omega
    have hSdOut : MemOnlyIn (fun x => x.toNat ≠ 0x2FFFFFCC0 + 544) sIx sSd :=
      moi_mono hMSd fun x hx => by omega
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
      (moi_trans (hIOut 336 336 rfl (by omega) hI6)
        (moi_trans hIxOut hSdOut)))))))))))))))
  have hOpByte : sSd.mem (memReadU64 sSd.mem (s.stackSp - 736 + 24)) = op := by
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
  have hClean : CpiInfosClean sSd.mem (decodeCpiInfos sSd.mem (s.stackSp - 736 + 152) 7) :=
    (cpi7_infos_clean S (buf := s.stackSp - 736) (by
      rw [hBufEq, hSub832]
      omega) hNd hI0 hI1 hI2 hI3 hI4 hI5 hI6
      (fun x hx1 hx2 => (hMSd.memOut x (by
        rw [hBufEq, hSub832] at hx1 hx2
        omega)).trans (hMIx.memOut x (by
        rw [hBufEq, hSub832] at hx1 ⊢
        omega)))
      hLensM6 hInvSd.markers).1
  exact slotFrameInv_of_cpi hInvSd hInvRun hInfosStk hCallee hBufDl
    (by
      dsimp only
      rw [hOpByte]
      exact hOpLiq)
    hClean

/-- For any passing `Op 2 Withdraw` (`runInsCpi`, `insCpiOk = true`, `pid ≠ core.key`):
    1. `pool` commits with `owner = pid` and unchanged `data.size`.
    2. `receipt` commits with `owner = pid` and `data.size = InsRecOff.size.toNat`.
    3. Every other account `k ∉ {pool.key, receipt.key}` preserves live `pid`-owned bytes (for ANY
       `cpi`) and preserves non-`pid` ownership (under `CpiNoForgePid pid cpi`). -/
theorem op2_slot_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hPidNz : pid ≠ Pubkey.zero)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : insCpiOk c pid ms sg ix cpi = true) :
    ∃ pool receipt owner dex mkt dest mint vault tok core rest p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest ∧
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      (pid ≠ core.key →
        p'.owner = pid ∧ p'.data.size = (c.acctOrEmpty pool.key).data.size ∧
        r'.owner = pid ∧ r'.data.size = InsRecOff.size.toNat ∧
        ∀ k, k ≠ pool.key → k ≠ receipt.key →
          (∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 →
            ∃ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' ∧
              a'.owner = pid ∧ a'.data = a.data) ∧
          (CpiNoForgePid pid cpi → (∀ a, c.accts k = some a → a.owner ≠ pid) →
            ∀ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' → a'.owner ≠ pid)) := by
  obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, p', r',
    hMsEq, _, _, hPoolB, hRecB, _, _, _, _, _, _, _, _, _, _, hP'Eq, hR'Eq, _, _, _⟩ :=
    withdraw_cash_only_and_bounds c pid ms sg ix cpi S hLive hIx hOp hOk
  have h10 : 10 ≤ ms.length := by
    rw [hMsEq]
    simp
  have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
  have hK1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
  have hK9 : (ms[9]'(by omega)).key = core.key := by simp [hMsEq]
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hStepEx : ∃ sPost, InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPost := by
    unfold insCpiOk Contract.succeeded at hOk
    cases hD : InsuranceModule.dispatch ACC_MEM_LO s0 with
    | err _ _ =>
      rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
        InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hD] at hOk
      cases hOk
    | ok u sPost =>
      cases u
      exact ⟨sPost, rfl⟩
  obtain ⟨sPost, hDisp⟩ := hStepEx
  have hRunEq : runInsCpi c pid ms sg ix cpi = commitTx c ms sg sPost := by
    unfold runInsCpi executeChainTxnWithCpi
    dsimp only
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
      .ok () sPost from hDisp]
  have hvC := S.bounds.valid_input_withCpi pid cpi
  have hOp2 : InsuranceModule.dispatch ACC_MEM_LO s0 = handleWithdraw ACC_MEM_LO s0 := by
    have hIxLt64 : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := by
      apply decide_eq_true
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    unfold InsuranceModule.dispatch
    rw [CheckedDispatch.bind_ok hvC.parseIxOnly_valid]
    dsimp only
    have hReq : SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s0 =
        .ok () s0 := by
      unfold SolanaM.require
      rw [hGe1]
      rfl
    rw [CheckedDispatch.bind_ok hReq]
    have hByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
      have hB := S.ixByte 0 hIx
      have h0 : (serializeTx c ms sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
        simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
          UInt64.toNat_zero] using hB
      exact h0.trans hOp
    have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 2 s0 := by
      show SvmStep.ok (s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s0 =
        .ok 2 s0
      rw [hByte]
    rw [CheckedDispatch.bind_ok hLd]
    rfl
  rw [hOp2] at hDisp
  unfold handleWithdraw at hDisp
  obtain ⟨kind, _, hWdK⟩ := ro_peel (ro_peekPoolKind _) hDisp
  unfold handleWithdrawK at hWdK
  rw [CheckedDispatch.bind_ok hvC.parseIxOnly_valid] at hWdK
  dsimp only at hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_require _ _) hWdK
  have hNext (j : Nat) (hj : j + 1 < ms.length) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) s0 :=
    hvC.nextCursor_at (by
      rw [txAccSpecs_length]
      omega)
  rw [CheckedDispatch.bind_ok (hNext 0 (by omega)),
    CheckedDispatch.bind_ok (hNext 1 (by omega)),
    CheckedDispatch.bind_ok (hNext 2 (by omega)),
    CheckedDispatch.bind_ok (hNext 3 (by omega)),
    CheckedDispatch.bind_ok (hNext 4 (by omega)),
    CheckedDispatch.bind_ok (hNext 5 (by omega)),
    CheckedDispatch.bind_ok (hNext 6 (by omega)),
    CheckedDispatch.bind_ok (hNext 7 (by omega)),
    CheckedDispatch.bind_ok (hNext 8 (by omega))] at hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_requireNonDup _ _) hWdK
  unfold Query.CpiUpdate2.run withdrawAction at hWdK
  dsimp only at hWdK
  obtain ⟨_, _, hWdK⟩ := ro_peel (ro_require _ _) hWdK
  obtain ⟨rd, _, hWdK⟩ := ro_peel (ro_withdrawQuery kind _) hWdK
  obtain ⟨curSlot, sClk, hClk, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨hMClk, hSpClk⟩ := moi_getClockSlot rfl hClk
  obtain ⟨plan, _, hWdK⟩ := ro_peel (ro_scalar (withdrawCompute rd curSlot)) hWdK
  rw [(withdrawPoolWrites rd curSlot plan).valid] at hWdK
  have hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    have hA : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key := congrArg c.acctOrEmpty hK0
    rw [hA]
    exact hPoolB.2.1
  have hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
    have hA : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK1
    rw [hA]
    exact hRecB.2.1
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hSz168 : InsPoolOff.size.toNat = 168 := rfl
  have hSz136 : InsRecOff.size.toNat = 136 := rfl
  unfold withdrawPoolWrites withdrawReceiptWrites Writes.put Writes.nil wordStores at hWdK
  dsimp only at hWdK
  obtain ⟨_, sP0, hP0St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sR0, hR0St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sR1, hR1St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sR2, hR2St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sR3, hR3St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sR4, hR4St, hWdK⟩ := (bind_ok_iff ..).mp hWdK
  obtain ⟨_, sMid, hR5St, hAfter⟩ := (bind_ok_iff ..).mp hWdK
  have hP0M : MemOnlyIn (StkOr01 S (by omega)) sClk sP0 := by
    change storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares plan.newTotSh sClk = .ok () sP0 at hP0St
    have hOff : InsPoolOff.totalShares.toNat = 16 := rfl
    have hA : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span hP0St (by omega) fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hRecU64 (off : UInt64) (ho : off.toNat + 8 ≤ 136) {u v : SvmState} {w : UInt64}
      (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
      MemOnlyIn (StkOr01 S (by omega)) u v := by
    have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hMMid : MemOnlyIn (StkOr01 S (by omega)) s0 sMid :=
    moi_trans (moi_mono hMClk fun _ hx => Or.inl hx)
      (moi_trans hP0M (moi_trans (hRecU64 InsRecOff.shares (by decide) hR0St)
        (moi_trans (hRecU64 InsRecOff.minShares (by decide) hR1St)
          (moi_trans (hRecU64 InsRecOff.pendingWithdrawShares (by decide) hR2St)
            (moi_trans (hRecU64 InsRecOff.withdrawRequestSlot (by decide) hR3St)
              (moi_trans (hRecU64 InsRecOff.withdrawUnlockSlot (by decide) hR4St)
                (hRecU64 InsRecOff.exitCapPayout (by decide) hR5St)))))))
  have hStSp : ∀ {p o w : UInt64} {u v : SvmState}, storeU64 p o w u = .ok () v → v.stackSp = u.stackSp := by
    intro p o w u v h
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
    rfl
  have hSpMid : sMid.stackSp = STACK_MEM_HI - 40 :=
    (hStSp hR5St).trans ((hStSp hR4St).trans ((hStSp hR3St).trans
      ((hStSp hR2St).trans ((hStSp hR1St).trans ((hStSp hR0St).trans ((hStSp hP0St).trans hSpClk))))))
  unfold withdrawAfter at hAfter
  dsimp only at hAfter
  have hS0Mem : s0.mem = S.slots.sPre.mem := rfl
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hAfterPost :
      (∀ i : Fin ms.length, 2 ≤ i.val →
        SlotPostInv (cpi := cpi) S (ms[9]'(by omega)).key i sPost) ∧
      (∀ j : Fin ms.length, j.val < 2 →
        AccMemUnchanged s0 sPost (S.slots.slotPtr j.val + ABI.accOwnerOffset) 32 ∧
        AccMemUnchanged s0 sPost (S.slots.slotPtr j.val + ABI.accDataLenOffset) 8) := by
    have hHdrMid : ∀ j : Fin ms.length, ∀ x : Ptr,
        (S.slots.slotPtr j.val).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr j.val).toNat + 88 → sMid.mem x = s0.mem x := by
      intro j x hx1 hx2
      have hLoJ := (S.slots.slot_info (S.nonDup j)).1
      refine hMMid.memOut x ?_
      rintro (hStk | ⟨h01, _⟩ | ⟨h11, _⟩)
      · omega
      · by_cases hj0 : j = ⟨0, by omega⟩
        · rw [hj0] at hx1 hx2
          dsimp only at hx1 hx2
          omega
        · rcases TxCommitFrame.slotDisjoint hj0 (S.nonDup j) (S.nonDup ⟨0, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · by_cases hj1 : j = ⟨1, by omega⟩
        · rw [hj1] at hx1 hx2
          dsimp only at hx1 hx2
          omega
        · rcases TxCommitFrame.slotDisjoint hj1 (S.nonDup j) (S.nonDup ⟨1, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
    by_cases hPos : plan.payout > 0
    · rw [ite_eq_left hPos] at hAfter
      obtain ⟨accs7, sA0, hA0, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA0
      have hAl56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
      rw [hAl56] at hAfter
      obtain ⟨_, sA1, hA1, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA2, hA2, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA3, hA3, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA4, hA4, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA5, hA5, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA6, hA6, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sA7, hA7, hAfter⟩ := (bind_ok_iff ..).mp hAfter
      obtain ⟨_, sAfterCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp hAfter
      unfold log64 sysLog64 at hLog
      obtain ⟨_, hPostEq⟩ := SvmStep.ok.inj hLog
      rw [← hPostEq]
      have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
      have hSub96 : (STACK_MEM_HI - 96).toNat = 0x300000000 - 96 := stackSub_toNat 96 (by decide)
      have hSp96 : sMid.stackSp - 56 = STACK_MEM_HI - 96 := by
        rw [hSpMid]
        decide
      have hSpA7 : sA7.stackSp = STACK_MEM_HI - 96 :=
        (hStSp hA7).trans ((hStSp hA6).trans ((hStSp hA5).trans ((hStSp hA4).trans
          ((hStSp hA3).trans ((hStSp hA2).trans ((hStSp hA1).trans hSp96))))))
      have hAccsU64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) {u v : SvmState} {w : UInt64}
          (h : storeU64 (sMid.stackSp - 56) o w u = .ok () v) :
          MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
        rw [hSp96] at h
        have hA : (STACK_MEM_HI - 96 + o).toNat = (STACK_MEM_HI - 96).toNat + o.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact moi_storeU64_span h (by omega) fun x _ hx2 => by omega
      have hMAl56 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sMid
          { sMid with stackSp := sMid.stackSp - 56 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
      have hMAccs : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sMid sA7 :=
        moi_trans hMAl56
          (moi_trans (hAccsU64 0 (by decide) hA1)
            (moi_trans (hAccsU64 8 (by decide) hA2)
              (moi_trans (hAccsU64 16 (by decide) hA3)
                (moi_trans (hAccsU64 24 (by decide) hA4)
                  (moi_trans (hAccsU64 32 (by decide) hA5)
                    (moi_trans (hAccsU64 40 (by decide) hA6)
                      (hAccsU64 48 (by decide) hA7)))))))
      have hMPre : MemOnlyIn (StkOr01 S (by omega)) s0 sA7 :=
        moi_trans hMMid (moi_mono hMAccs fun _ hx => Or.inl hx)
      have hCoreA7 : memReadPubkey sA7.mem (AccountView.keyPtr (S.slots.slotPtr 9)) =
          (ms[9]'(by omega)).key := by
        have hCore0 : memReadPubkey s0.mem (AccountView.keyPtr (S.slots.slotPtr 9)) =
            (ms[9]'(by omega)).key := by
          rw [hS0Mem]
          exact (S.facts 9 (by omega)).key
        have hLo9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).1
        have hInf9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).2.1
        dsimp only at hLo9 hInf9
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hKNW9 : (AccountView.keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
          u64_add_toNat_noWrap (by omega)
        have hHdr9 := hHdrMid ⟨9, by omega⟩
        dsimp only at hHdr9
        have hEq := memReadPubkey_eq_of_mem_bytes (s1 := sA7) (s2 := s0)
          (p := AccountView.keyPtr (S.slots.slotPtr 9)) fun k hk => by
            have hKNat : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 9))
              (b := UInt64.ofNat k) (by omega)
            exact (hMAccs.memOut _ (by omega)).trans (hHdr9 _ (by omega) (by omega))
        exact hEq.trans hCore0
      have hAccs7R := accs7_reads (p := sMid.stackSp - 56) (by
        rw [hSp96]
        omega) hA1 hA2 hA3 hA4 hA5 hA6 hA7
      have hNdWd : ([⟨3, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩,
          ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : List (Fin ms.length)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, Fin.mk.injEq]
        decide
      have hOpWd : (if (kind == 0) = true then IxOp.withdrawInsurance else IxOp.withdrawBuffer) =
          IxOp.depositInsurance ∨
          (if (kind == 0) = true then IxOp.withdrawInsurance else IxOp.withdrawBuffer) =
          IxOp.withdrawInsurance ∨
          (if (kind == 0) = true then IxOp.withdrawInsurance else IxOp.withdrawBuffer) =
          IxOp.depositBuffer ∨
          (if (kind == 0) = true then IxOp.withdrawInsurance else IxOp.withdrawBuffer) =
          IxOp.withdrawBuffer := by
        by_cases hk : (kind == 0) = true
        · rw [ite_eq_left hk]
          exact Or.inr (Or.inl rfl)
        · rw [ite_eq_right hk]
          exact Or.inr (Or.inr (Or.inr rfl))
      refine ⟨fun i hi2 =>
          slotPostInv_of_memEq (cpiWithdraw_slot_post S h10 hNdWd hAccs7R hOpWd hSpA7 hCoreA7 hCpi
            (slotFrameInv_of_stkOr01 (cpi := cpi) (calleeKey := (ms[9]'(by omega)).key)
              (by omega) hi2 (slotFrameInv_init S _ i) hMPre)) rfl, ?_⟩
      intro j hj2
      have hHdrA7 : ∀ k : Fin ms.length, ∀ x : Ptr,
          (S.slots.slotPtr k.val).toNat ≤ x.toNat →
          x.toNat < (S.slots.slotPtr k.val).toNat + 88 → sA7.mem x = s0.mem x := by
        intro k x hx1 hx2
        have hLoK := (S.slots.slot_info (S.nonDup k)).1
        exact (hMAccs.memOut x (by omega)).trans (hHdrMid k x hx1 hx2)
      have hDataLens : ∀ k : Fin ms.length, k.val < 9 →
          sA7.readU64 (S.slots.slotPtr k.val + ABI.accDataLenOffset) =
            UInt64.ofNat (S.slots.acct k).data.size := by
        intro k _
        rw [← (S.facts k.val k.isLt).dataLen]
        have hInfK := (S.slots.slot_info (S.nonDup k)).2.1
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        have hNW : (S.slots.slotPtr k.val + ABI.accDataLenOffset).toNat =
            (S.slots.slotPtr k.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
        refine readU64_eq_of_mem_eq fun m hm => ?_
        have hMNat : (UInt64.ofNat m).toNat = m := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr k.val + ABI.accDataLenOffset)
          (b := UInt64.ofNat m) (by omega)
        exact hHdrA7 k _ (by omega) (by omega)
      have hKeysA7 : ∀ k : Fin ms.length, k.val < 9 →
          accKey sA7 (S.slots.slotPtr k.val) = (ms[k.val]'k.isLt).key := by
        intro k _
        have hInfK := (S.slots.slot_info (S.nonDup k)).2.1
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hNW : (AccountView.keyPtr (S.slots.slotPtr k.val)).toNat =
            (S.slots.slotPtr k.val).toNat + 8 := u64_add_toNat_noWrap (by omega)
        unfold accKey
        rw [← memReadPubkey_eq_readPubkey (s := sA7)]
        have hEq := memReadPubkey_eq_of_mem_bytes (s1 := sA7) (s2 := S.slots.sPre)
          (p := AccountView.keyPtr (S.slots.slotPtr k.val)) fun m hm => by
            have hMNat : (UInt64.ofNat m).toNat = m := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr k.val))
              (b := UInt64.ofNat m) (by omega)
            exact hHdrA7 k _ (by omega) (by omega)
        rw [hEq]
        exact (S.facts k.val k.isLt).key
      obtain ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩ :=
        accs7_stage_reads (by simpa only [hSp96] using hA1) (by simpa only [hSp96] using hA2)
          (by simpa only [hSp96] using hA3) (by simpa only [hSp96] using hA4)
          (by simpa only [hSp96] using hA5) (by simpa only [hSp96] using hA6)
          (by simpa only [hSp96] using hA7)
      rw [← hSp96] at hT0 hT1 hT2 hT3 hT4 hT5 hT6
      have hMkIn : WireAuto.CpiBufAuto.inAccMem (AccountView.keyPtr (S.slots.slotPtr 4)) 32 := by
        have hLo4 := (S.slots.slot_info (S.nonDup ⟨4, by omega⟩)).1
        have hInf4 := (S.slots.slot_info (S.nonDup ⟨4, by omega⟩)).2.1
        dsimp only at hLo4 hInf4
        have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
        have hNW : (AccountView.keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
          u64_add_toNat_noWrap (by omega)
        exact ⟨by omega, by omega⟩
      have hCdIn : WireAuto.CpiBufAuto.inAccMem (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots) 8 := by
        have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
        dsimp only at hLo0
        have hOff : InsPoolOff.cooldownSlots.toNat = 8 := rfl
        have hNW : (S.slots.dataPtr 0 + InsPoolOff.cooldownSlots).toNat = (S.slots.dataPtr 0).toNat + 8 :=
          u64_add_toNat_noWrap (by omega)
        exact ⟨by omega, by omega⟩
      have hDlIn : WireAuto.CpiBufAuto.inAccMem (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots) 8 := by
        have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
        dsimp only at hLo0
        have hOff : InsPoolOff.withdrawDelaySlots.toNat = 152 := rfl
        have hNW : (S.slots.dataPtr 0 + InsPoolOff.withdrawDelaySlots).toNat =
            (S.slots.dataPtr 0).toNat + 152 := u64_add_toNat_noWrap (by omega)
        exact ⟨by omega, by omega⟩
      have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
      have hW88 : FrameAuto.WithinSlot S.slots j (S.slots.slotPtr j.val) 88 := by
        unfold FrameAuto.WithinSlot FrameAuto.slotSize
        refine ⟨Nat.le_refl _, ?_⟩
        have : (88 : UInt64).toNat = 88 := rfl
        omega
      have hCpi88 := wd_cpi_preserves_slot S h10 hSpA7 hT0 hT1 hT2 hT3 hT4 hT5 hT6
        hMkIn hCdIn hDlIn hDataLens hKeysA7 hCpi hj2 hW88
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h88n : (88 : UInt64).toNat = 88 := rfl
      have hOwnNW : (S.slots.slotPtr j.val + ABI.accOwnerOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
      have hLenNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · unfold inSpan at hx
        exact (hHdrA7 j x (by omega) (by omega)).symm.trans (hCpi88 x (by
          unfold inSpan
          omega))
      · unfold inSpan at hx
        exact (hHdrA7 j x (by omega) (by omega)).symm.trans (hCpi88 x (by
          unfold inSpan
          omega))
    · rw [ite_eq_right hPos] at hAfter
      unfold log64 sysLog64 at hAfter
      obtain ⟨_, hPostEq⟩ := SvmStep.ok.inj hAfter
      rw [← hPostEq]
      refine ⟨fun i hi2 => slotPostInv_of_memEq
          (slotFrameInv_of_stkOr01 (cpi := cpi) (calleeKey := (ms[9]'(by omega)).key)
            (by omega) hi2 (slotFrameInv_init S _ i) hMMid).post rfl, ?_⟩
      intro j _
      have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOwnNW : (S.slots.slotPtr j.val + ABI.accOwnerOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
      have hLenNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
      exact ⟨fun x hx => by
          unfold inSpan at hx
          exact (hHdrMid j x (by omega) (by omega)).symm,
        fun x hx => by
          unfold inSpan at hx
          exact (hHdrMid j x (by omega) (by omega)).symm⟩
  refine ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, p', r',
    hMsEq, hP'Eq, hR'Eq, ?_⟩
  intro hPidNeCore
  obtain ⟨hPostAll, hHdr01⟩ := hAfterPost
  have hMetaCommit {j : Fin ms.length} (hj2 : j.val < 2) {key : Pubkey}
      (hKj : (ms[j.val]'j.isLt).key = key) {a' : ChainAcct}
      (hA' : (runInsCpi c pid ms sg ix cpi).accts key = some a') :
      a'.owner = (c.acctOrEmpty key).owner ∧ a'.data.size = (c.acctOrEmpty key).data.size := by
    rw [hRunEq] at hA'
    obtain ⟨hOwnUnch, hLenUnch⟩ := hHdr01 j hj2
    have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
    have hSzLt : (S.slots.acct j).data.size < 2 ^ 64 := by omega
    have hSzNat : (UInt64.ofNat (S.slots.acct j).data.size).toNat = (S.slots.acct j).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    have hAcctEq : S.slots.acct j = c.acctOrEmpty key := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta
      rw [hKj]
    by_cases hWr : metaIsWritable ms key = true
    · have hWr' : metaIsWritable ms (ms[j.val]'j.isLt).key = true := by
        rw [hKj]
        exact hWr
      have hCom := commitTx_writable_slot S sPost j hWr'
      dsimp only at hCom
      rw [hKj, hA'] at hCom
      by_cases hLamZ : ((readChainAcctFromSlot sPost key (S.slots.slotPtr j.val)
          (c.acctOrEmpty key).executable).lamports == 0) = true
      · rw [ite_eq_left hLamZ] at hCom
        cases hCom
      · rw [ite_eq_right hLamZ] at hCom
        have hEqA := Option.some.inj hCom
        have hOwnEq : memReadPubkey sPost.mem (S.slots.slotPtr j.val + ABI.accOwnerOffset) =
            (S.slots.acct j).owner := by
          rw [← (S.facts j.val j.isLt).owner]
          have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
          have h32 : (32 : UInt64).toNat = 32 := rfl
          have hNW : (S.slots.slotPtr j.val + ABI.accOwnerOffset).toNat =
              (S.slots.slotPtr j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
          exact memReadPubkey_eq_of_mem_bytes (s1 := sPost) (s2 := S.slots.sPre)
            (p := S.slots.slotPtr j.val + ABI.accOwnerOffset) fun k hk => by
              have hKNat : (UInt64.ofNat k).toNat = k := by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accOwnerOffset)
                (b := UInt64.ofNat k) (by omega)
              exact (hOwnUnch _ (by
                unfold inSpan
                omega)).symm
        have hLenEq : sPost.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
            UInt64.ofNat (S.slots.acct j).data.size := by
          rw [← (S.facts j.val j.isLt).dataLen]
          have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
          have h8 : (8 : UInt64).toNat = 8 := rfl
          have hNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
              (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
          refine readU64_eq_of_mem_eq fun k hk => ?_
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
            (b := UInt64.ofNat k) (by omega)
          exact (hLenUnch _ (by
            unfold inSpan
            omega)).symm
        refine ⟨?_, ?_⟩
        · rw [hEqA]
          unfold readChainAcctFromSlot
          dsimp only
          change memReadPubkey sPost.mem (S.slots.slotPtr j.val + ABI.accOwnerOffset) =
            (c.acctOrEmpty key).owner
          rw [hOwnEq, hAcctEq]
        · rw [hEqA]
          unfold readChainAcctFromSlot
          dsimp only
          rw [readByteArray_size, hLenEq, hSzNat, hAcctEq]
    · have hRO : metaIsWritable ms key = false := Bool.eq_false_iff.mpr hWr
      have hEq := commitTx_readOnly_eq c ms sg sPost hRO
      rw [hEq] at hA'
      have hAe : c.acctOrEmpty key = a' := by
        unfold Chain.acctOrEmpty
        rw [hA']
      exact ⟨by rw [hAe], by rw [hAe]⟩
  obtain ⟨hP'Own, hP'Sz⟩ := hMetaCommit (j := ⟨0, by omega⟩) (show (0 : Nat) < 2 by decide) hK0 hP'Eq
  obtain ⟨hR'Own, hR'Sz⟩ := hMetaCommit (j := ⟨1, by omega⟩) (show (1 : Nat) < 2 by decide) hK1 hR'Eq
  refine ⟨hP'Own.trans hPoolB.1, hP'Sz, hR'Own.trans hRecB.1, hR'Sz.trans hRecB.2.1, ?_⟩
  intro k hk0 hk1
  obtain ⟨hLiveFr, hNF⟩ := lift_non01_frame S (by omega) hPostAll
    (by
      rw [hK0]
      exact hk0)
    (by
      rw [hK1]
      exact hk1)
  rw [hRunEq]
  refine ⟨fun a hLk hOwn hLam => hLiveFr a hLk hOwn hLam (by
      rw [hK9]
      exact hPidNeCore),
    fun hCpiNF hPre => hNF hCpiNF hPidNz hPre⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
