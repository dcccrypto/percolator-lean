import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Verify.AbstractInsuranceSpecs
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.WitnessExecTactic
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceDepositCommit

Post-CPI pool/receipt preservation and `commitTx` readback helpers for `Op 1 Deposit`
(`Percolator.Insurance.Proofs.InsuranceDeposit`), valid for ANY `cpi : VerifyCpiHandler`.
-/
set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem dep_readU64_writeU32_disj (s : SvmState) (p q : Ptr) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : spansDisjoint p 4 q 8) :
    (s.writeU32 p v).readU64 q = s.readU64 q := by
  apply readU64_eq_of_memEqRange hq
  intro x hx
  exact mem_writeU32_outside s p x v hp (fun hin => by
    unfold spansDisjoint at hd
    unfold inSpan at hin hx
    omega)

theorem dep_getClockSlot_frame {s s' : SvmState} {slot : UInt64}
    (hSp : s.stackSp = STACK_MEM_HI)
    (h : InsuranceModule.getClockSlot s = .ok slot s') :
    s'.stackSp = STACK_MEM_HI - 40 ∧
    (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  unfold InsuranceModule.getClockSlot at h
  obtain ⟨buf, s1, hAlloc, hRest⟩ := (bind_ok_iff ..).mp h
  unfold stackAlloc rawStackAlloc at hAlloc
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAlloc
  obtain ⟨rc, s2, hClk, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, hLoad⟩ := SvmPeel.bind_require_ok hRest
  obtain ⟨_, rfl⟩ := (loadU64_ok_iff ..).mp hLoad
  have h40 : (((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  rw [h40, hSp] at hClk
  unfold sysGetClock at hClk
  split at hClk
  · obtain ⟨rfl, _⟩ := SvmStep.ok.inj hClk
    exact absurd hRc0 (by decide)
  · split at hClk
    · cases hClk
    · obtain ⟨_, hs2⟩ := SvmStep.ok.inj hClk
      rw [← hs2]
      refine ⟨rfl, fun x hx => ?_⟩
      have hBuf : (STACK_MEM_HI - 40).toNat = STACK_MEM_HI.toNat - 40 := by decide
      have hHiGe : 40 ≤ STACK_MEM_HI.toNat := by decide
      have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hOut (off : UInt64) (hLe : off.toNat + 8 ≤ 40) :
          ¬ inSpan (STACK_MEM_HI - 40 + off) 8 x := by
        intro hIn
        unfold inSpan at hIn
        have hW : (STACK_MEM_HI - 40 + off).toNat = (STACK_MEM_HI - 40).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        omega
      have hNo (off : UInt64) (hLe : off.toNat + 8 ≤ 40) :
          (STACK_MEM_HI - 40 + off).toNat + 8 ≤ 2 ^ 64 := by
        have hW : (STACK_MEM_HI - 40 + off).toNat = (STACK_MEM_HI - 40).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        omega
      have hBuf0 : (STACK_MEM_HI - 40 + 0) = STACK_MEM_HI - 40 := u64_add_0 _
      rw [mem_writeU64_outside_span _ _ x _ (hNo 32 (by decide)) (hOut 32 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 24 (by decide)) (hOut 24 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 16 (by decide)) (hOut 16 (by decide)),
        mem_writeU64_outside_span _ _ x _ (hNo 8 (by decide)) (hOut 8 (by decide)),
        ← hBuf0, mem_writeU64_outside_span _ _ x _ (hNo 0 (by decide)) (hOut 0 (by decide))]

theorem dep_zeroWords_rec {rData : Ptr} {s s' : SvmState}
    (hSpan : SpanValid rData InsRecOff.size)
    (hZ : CPI.zeroWords rData 0 (InsRecOff.size >>> 3) s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    (∀ x, ¬ inSpan rData InsRecOff.size x → s'.mem x = s.mem x) ∧
    s'.readU64 (rData + InsRecOff.shares) = 0 := by
  have hN17 : (InsRecOff.size >>> 3 : UInt64) = 17 := by decide
  rw [hN17] at hZ
  have hStep0 : CPI.zeroWords rData 0 17 s =
      (storeU64 rData 0 0 >>= fun _ => CPI.zeroWords rData 8 16) s := by
    rw [CPI.zeroWords]
    simp only [show ((17 : UInt64) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte,
      show (0 : UInt64) + 8 = 8 by decide, show (17 : UInt64) - 1 = 16 by decide]
  rw [hStep0] at hZ
  obtain ⟨_, s1, hSt0, hZ16⟩ := (bind_ok_iff ..).mp hZ
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt0
  have hStep1 : CPI.zeroWords rData 8 16 (s.writeU64 (rData + 0) 0) =
      (storeU64 rData 8 0 >>= fun _ => CPI.zeroWords rData 16 15) (s.writeU64 (rData + 0) 0) := by
    rw [CPI.zeroWords]
    simp only [show ((16 : UInt64) == 0) = false by decide, Bool.false_eq_true, ↓reduceDIte,
      show (8 : UInt64) + 8 = 16 by decide, show (16 : UInt64) - 1 = 15 by decide]
  rw [hStep1] at hZ16
  obtain ⟨_, s2, hSt1, hZ15⟩ := (bind_ok_iff ..).mp hZ16
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hSt1
  have hR16 : (rData + 16).toNat = rData.toNat + 16 :=
    (hSpan.field_noWrap (off := 16) (w := 120) (by decide)).1
  have hNW15 : (rData + 16).toNat + (15 : UInt64).toNat * 8 ≤ 2 ^ 64 := by
    have := hSpan.2
    have : InsRecOff.size.toNat = 136 := rfl
    have : (15 : UInt64).toNat = 15 := rfl
    omega
  have hFr := HandlerAuto.zeroWords_belowBound (bound := 0) (W := inSpanNat (rData + 16) 120)
    hNW15 (by decide) (fun _ hx => Or.inr hx) hZ15
  have hShSpan := hSpan.field_noWrap (off := InsRecOff.shares) (w := 8) (by decide)
  have h0Span := hSpan.field_noWrap (off := 0) (w := 8) (by decide)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨hFr.2.1, fun x hx => ?_, ?_⟩
  · have hNot16 : ¬ inSpanNat (rData + 16) 120 x := fun hIn => hx (by
      unfold inSpanNat at hIn
      unfold inSpan
      have : InsRecOff.size.toNat = 136 := rfl
      omega)
    have hEq2 : s'.mem x = ((s.writeU64 (rData + 0) 0).writeU64 (rData + 8) 0).mem x :=
      hFr.1 x (fun h => h.elim (by omega) hNot16)
    have hSh8 : (rData + 8).toNat = rData.toNat + 8 := hShSpan.1
    have hSh8NW : (rData + 8).toNat + 8 ≤ 2 ^ 64 := hShSpan.2.1
    have h0NW : (rData + 0).toNat + 8 ≤ 2 ^ 64 := h0Span.2.1
    have h0To : (rData + 0).toNat = rData.toNat := by simp
    rw [hEq2,
      mem_writeU64_outside_span _ _ x 0 hSh8NW (fun hIn => hx (by
        unfold inSpan at hIn ⊢
        have : InsRecOff.size.toNat = 136 := rfl
        omega)),
      mem_writeU64_outside_span _ _ x 0 h0NW (fun hIn => hx (by
        unfold inSpan at hIn ⊢
        have : InsRecOff.size.toNat = 136 := rfl
        omega))]
  · have hEqSh : s'.readU64 (rData + InsRecOff.shares) =
        ((s.writeU64 (rData + 0) 0).writeU64 (rData + 8) 0).readU64 (rData + InsRecOff.shares) := by
      apply readU64_eq_of_memEqRange hShSpan.2.1
      intro x hx
      refine hFr.1 x (fun h => h.elim (by omega) fun hIn => ?_)
      unfold inSpan at hx
      unfold inSpanNat at hIn
      have : InsRecOff.shares.toNat = 8 := rfl
      have hShTo : (rData + InsRecOff.shares).toNat = rData.toNat + 8 := hShSpan.1
      omega
    rw [hEqSh]
    exact SvmState.readU64_writeU64_same _ (rData + 8) 0

theorem dep_freshRec_init_frame {rData poolKey ownerKey : Ptr} {s0 sEnd : SvmState}
    {k : SolanaM Unit}
    (hSpan : SpanValid rData InsRecOff.size)
    (hInit : (do
      CPI.zeroWords rData 0 (InsRecOff.size >>> 3)
      storeU32 rData InsRecOff.magic MAGIC_INS_RECPT
      pubkeyCopy (rData + InsRecOff.pool) poolKey
      pubkeyCopy (rData + InsRecOff.owner) ownerKey
      k) s0 = .ok () sEnd) :
    ∃ sRec,
      sRec.stackSp = s0.stackSp ∧
      (∀ x, ¬ inSpan rData InsRecOff.size x → sRec.mem x = s0.mem x) ∧
      sRec.readU64 (rData + InsRecOff.shares) = 0 ∧
      k sRec = .ok () sEnd := by
  obtain ⟨_, sZ, hZ, hRest⟩ := (bind_ok_iff ..).mp hInit
  obtain ⟨_, sM, hM, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hM
  obtain ⟨_, sP, hP, hRest⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨uO, sRec, hO, hK⟩ := (bind_ok_iff ..).mp hRest
  cases uO
  obtain ⟨hSpZ, hOutZ, hShZ⟩ := dep_zeroWords_rec hSpan hZ
  have hPSub := hSpan.field_noWrap (off := InsRecOff.pool) (w := 32) (by decide)
  have hOSub := hSpan.field_noWrap (off := InsRecOff.owner) (w := 32) (by decide)
  have hMSub := hSpan.field_noWrap (off := InsRecOff.magic) (w := 4) (by decide)
  have hShSub := hSpan.field_noWrap (off := InsRecOff.shares) (w := 8) (by decide)
  have hFrP := HandlerAuto.pubkeyCopy_belowBound (bound := 0) (W := inSpan (rData + InsRecOff.pool) 32)
    hPSub.2.1 (fun _ hx => Or.inr hx) hP
  have hFrO := HandlerAuto.pubkeyCopy_belowBound (bound := 0) (W := inSpan (rData + InsRecOff.owner) 32)
    hOSub.2.1 (fun _ hx => Or.inr hx) hO
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨sRec, hFrO.2.1.trans (hFrP.2.1.trans hSpZ), fun x hx => ?_, ?_, hK⟩
  · have hNotO : ¬ inSpan (rData + InsRecOff.owner) 32 x := fun hIn => hx (by
      unfold inSpan at hIn ⊢
      have : InsRecOff.owner.toNat = 48 := rfl
      have : InsRecOff.size.toNat = 136 := rfl
      have := hOSub.1
      omega)
    have hNotP : ¬ inSpan (rData + InsRecOff.pool) 32 x := fun hIn => hx (by
      unfold inSpan at hIn ⊢
      have : InsRecOff.pool.toNat = 16 := rfl
      have : InsRecOff.size.toNat = 136 := rfl
      have := hPSub.1
      omega)
    have hNotM : ¬ inSpan (rData + InsRecOff.magic) 4 x := fun hIn => hx (by
      unfold inSpan at hIn ⊢
      have : InsRecOff.magic.toNat = 0 := rfl
      have : InsRecOff.size.toNat = 136 := rfl
      have := hMSub.1
      omega)
    rw [hFrO.1 x (fun h => h.elim (by omega) hNotO),
      hFrP.1 x (fun h => h.elim (by omega) hNotP),
      mem_writeU32_outside _ _ x _ hMSub.2.1 hNotM,
      hOutZ x hx]
  · have hEqZ : sRec.readU64 (rData + InsRecOff.shares) = sZ.readU64 (rData + InsRecOff.shares) := by
      apply readU64_eq_of_memEqRange hShSub.2.1
      intro x hx
      have hNotO : ¬ inSpan (rData + InsRecOff.owner) 32 x := fun hIn => by
        unfold inSpan at hx hIn
        have : InsRecOff.shares.toNat = 8 := rfl
        have : InsRecOff.owner.toNat = 48 := rfl
        have := hShSub.1
        have := hOSub.1
        omega
      have hNotP : ¬ inSpan (rData + InsRecOff.pool) 32 x := fun hIn => by
        unfold inSpan at hx hIn
        have : InsRecOff.shares.toNat = 8 := rfl
        have : InsRecOff.pool.toNat = 16 := rfl
        have := hShSub.1
        have := hPSub.1
        omega
      have hNotM : ¬ inSpan (rData + InsRecOff.magic) 4 x := fun hIn => by
        unfold inSpan at hx hIn
        have : InsRecOff.shares.toNat = 8 := rfl
        have : InsRecOff.magic.toNat = 0 := rfl
        have := hShSub.1
        have := hMSub.1
        omega
      rw [hFrO.1 x (fun h => h.elim (by omega) hNotO),
        hFrP.1 x (fun h => h.elim (by omega) hNotP),
        mem_writeU32_outside _ _ x _ hMSub.2.1 hNotM]
    exact hEqZ.trans hShZ

theorem dep_cpi_preserves_slot {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    {s s' : SvmState} {accs7 amount : UInt64} {op : UInt8}
    (hSp : s.stackSp = STACK_MEM_HI - 96)
    (hT0 : s.readU64 (accs7 + 0) = S.slots.slotPtr 3)
    (hT1 : s.readU64 (accs7 + 8) = S.slots.slotPtr 4)
    (hT2 : s.readU64 (accs7 + 16) = S.slots.slotPtr 2)
    (hT3 : s.readU64 (accs7 + 24) = S.slots.slotPtr 5)
    (hT4 : s.readU64 (accs7 + 32) = S.slots.slotPtr 6)
    (hT5 : s.readU64 (accs7 + 40) = S.slots.slotPtr 7)
    (hT6 : s.readU64 (accs7 + 48) = S.slots.slotPtr 8)
    (hHdrs : ∀ j : Fin ms.length, j.val ≥ 2 → j.val < 9 →
      s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size)
    (hCpi : cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount op s = .ok () s')
    {i : Fin ms.length} (hi2 : i.val < 2) {p len : UInt64}
    (hWithin : FrameAuto.WithinSlot S.slots i p len) :
    AccMemUnchanged s s' p len := by
  have h560Le : 560 ≤ s.stackSp.toNat := by
    rw [hSp]
    decide
  unfold cpiDepositInsurance at hCpi
  svm_symexec hCpi 8
  rw [hT0, hT1, hT2, hT3, hT4, hT5, hT6] at hCpi
  subst hs₁
  let buf : Ptr := s.stackSp - 560
  let views : List AccountView :=
    [S.slots.slotPtr 3, S.slots.slotPtr 4, S.slots.slotPtr 2, S.slots.slotPtr 5,
     S.slots.slotPtr 6, S.slots.slotPtr 7, S.slots.slotPtr 8]
  have hW : (Percolator.Verify.AbstractInsuranceSpecs.Kit.writeCoreCall buf (S.slots.slotPtr 9)
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 2) (S.slots.slotPtr 5)
      (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) op amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    rw [hbuf] at hCpi
    dsimp only [Percolator.Verify.AbstractInsuranceSpecs.Kit.writeCoreCall,
      Percolator.Verify.AbstractInsuranceSpecs.Kit.coreMetas,
      writeMetasList, writeInfosList]
    simpa only [buf, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] using hCpi
  obtain ⟨⟨⟩, u, hWrite, hInvoke⟩ := (bind_ok_iff ..).mp hW
  have hSpLo : 560 < s.stackSp.toNat := by
    rw [hSp]
    decide
  have hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp]
    decide
  have hB : CpiInvokeAuto.CpiScratchBudget s 560 buf :=
    ⟨⟨Nat.le_of_lt hSpLo, hSpHi⟩, UInt64.lt_iff_toNat_lt.mpr hSpLo, rfl⟩
  let L := CpiInvokeAuto.metasFirstLayout buf
    (Percolator.Verify.AbstractInsuranceSpecs.Kit.coreMetas
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 2) (S.slots.slotPtr 5)
      (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8)) views 0 0
  have hViewIdx (a : AccountView) (ha : a ∈ views) :
      ∃ j : Fin ms.length, j.val ≥ 2 ∧ j.val < 9 ∧ a = S.slots.slotPtr j.val := by
    simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨4, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨2, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨5, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨6, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨7, by omega⟩, by simp, by simp, rfl⟩
    · exact ⟨⟨8, by omega⟩, by simp, by simp, rfl⟩
  have hMems : ∀ a ∈ views, inAccMem a 88 := by
    intro a ha
    obtain ⟨j, _, _, rfl⟩ := hViewIdx a ha
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
      (S.slots.slot_info (S.nonDup j)).1, FrameAuto.header_end_lt (S.nonDup j)⟩
  have hFits : L.Fits buf s.stackSp :=
    hB.fits_metasFirst
      (show 40 + 16 * 7 + 56 * 7 ≤ (560 : UInt64).toNat by decide)
      (show 7 ≤ 255 by decide)
      (show 7 ≤ 255 by decide)
  obtain ⟨_, _, _, u', hOp, hM, hV, hX, -, scU, -, mR, iR, hdr, -, -⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      (S.slots.slotPtr 9) op amount hB hFits
      hMems rfl rfl
      (by simp [L, CpiInvokeAuto.metasFirstLayout,
        Percolator.Verify.AbstractInsuranceSpecs.Kit.coreMetas])
      (by decide)
      (show (40 : UInt64).toNat + 16 * 7 ≤ (544 : UInt64).toNat by decide)
      (show (152 : UInt64).toNat + 56 * 7 ≤ (544 : UInt64).toNat by decide)
      (by decide)
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hOp
  obtain rfl := (SvmStep.ok.inj (hWrite.symm.trans ((bind_ok_iff ..).mpr ⟨_, _, h1,
    (bind_ok_iff ..).mpr ⟨_, _, h2, (bind_ok_iff ..).mpr ⟨_, _, hM,
    (bind_ok_iff ..).mpr ⟨_, _, hV, hX⟩⟩⟩⟩))).2
  have hfr : memEqOutside u.mem u.mem (fun _ => False) := fun _ _ => rfl
  have wire := CpiInvokeAuto.CpiInvokeSpec.of_slices (L := L) (program := S.slots.slotPtr 9)
    (ix := ⟨buf + 544, 9⟩) scU
    (mR.preserve hfr fun _ _ => False.elim)
    (iR.preserve hfr fun _ _ => False.elim)
    (hdr.preserve hfr fun _ _ => False.elim)
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call)
    (CpiInvokeAuto.signedCall_of_checked hInvoke).run
  have hBufEnd := (hB.fit0 (Nat.le_refl _)).2
  have sframe : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte L.call u) s.stackSp.toNat s s' :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp (fun h => Nat.lt_of_lt_of_le (scU.sp ▸ h)
      (Nat.le_trans (Nat.le_add_right _ _) hBufEnd)) id)).trans
      (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨Nat.sub_self _ ▸ Nat.zero_le _, Nat.le_trans signed.frame.stack.2
        (scU.sp ▸ Nat.le_trans (Nat.le_add_right _ _) hBufEnd)⟩,
      signed.frame.slotEq.trans scU.slot⟩
  have hSpanP := FrameAuto.slot_spanValid hWithin (S.nonDup i)
  refine wire.preserve_account_span sframe hSpHi (Nat.le_trans hSpHi hSpanP.1) hSpanP.1 hMems ?_
  intro a ha
  obtain ⟨j, hj2, hj9, rfl⟩ := hViewIdx a ha
  right
  have hDL : (s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat =
      (S.slots.acct j).data.size := by
    rw [hHdrs j hj2 hj9]
    have hLt : (S.slots.acct j).data.size < 2 ^ 64 := by
      have hB := S.sizes (ms[j.val]'j.isLt) (List.getElem_mem j.isLt)
      change (S.slots.acct j).data.size ≤ MAX_PERMITTED_DATA_LENGTH at hB
      have : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
      omega
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
  have hEndJ := (S.slots.slot_info (S.nonDup j)).2.1
  have hDataJ := FrameAuto.dataPtr_noWrap (FrameAuto.header_end_lt (S.nonDup j))
  have hLim : (AccountView.dataPtr (S.slots.slotPtr j.val)).toNat +
      (s.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset)).toNat +
      MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
    rw [hDL, hDataJ]
    have : ABI.accDataOffset.toNat = 88 := rfl
    have : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    omega
  refine ⟨hLim, ?_⟩
  have hNe : i ≠ j := fun h => by
    have := congrArg Fin.val h
    omega
  have hDisj := TxCommitFrame.slotDisjoint hNe (S.nonDup i) (S.nonDup j)
  rcases hDisj with hLt | hGt
  · left
    have hW2 := hWithin.2
    unfold FrameAuto.slotSize at hW2
    omega
  · right
    rw [hDL, hDataJ]
    have hW1 := hWithin.1
    have : ABI.accDataOffset.toNat = 88 := rfl
    have : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    omega

theorem dep_post_rec_books {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (h10 : 10 ≤ ms.length)
    (hPoolSz : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size)
    (hRecSz : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat)
    {sRec s' : SvmState} {amount minted newTotSh nav oldRecSh : UInt64} {kind : UInt8}
    (hSpRec : sRec.stackSp = STACK_MEM_HI)
    (hRecOut : ∀ x, ¬ inSpan (S.slots.dataPtr 1) InsRecOff.size x →
      sRec.mem x = (serializeTxWithCpi c ms sg ix pid cpi).mem x)
    (hOldSh : sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = oldRecSh)
    (hRun : (do
      let oldRecSh ← loadU64 (S.slots.dataPtr 1) InsRecOff.shares
      let oldMin ← loadU64 (S.slots.dataPtr 1) InsRecOff.minShares
      let newRecSh ← checkedAdd64 oldRecSh minted
      let curSlot ← InsuranceModule.getClockSlot
      let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
      storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares newTotSh
      storeU64 (S.slots.dataPtr 1) InsRecOff.shares newRecSh
      storeU32 (S.slots.dataPtr 1) InsRecOff.lastDepositBucket curBucket.toUInt32
      storeU64 (S.slots.dataPtr 1) InsRecOff.lastDepositSlot curSlot
      storeU64 (S.slots.dataPtr 1) InsRecOff.startSlot curSlot
      let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 (S.slots.dataPtr 1) InsRecOff.minShares newMin
      let accs7 ← stackAlloc 56
      storeU64 accs7 0 (S.slots.slotPtr 3)
      storeU64 accs7 8 (S.slots.slotPtr 4)
      storeU64 accs7 16 (S.slots.slotPtr 2)
      storeU64 accs7 24 (S.slots.slotPtr 5)
      storeU64 accs7 32 (S.slots.slotPtr 6)
      storeU64 accs7 40 (S.slots.slotPtr 7)
      storeU64 accs7 48 (S.slots.slotPtr 8)
      cpiDepositInsurance (S.slots.slotPtr 9) accs7 amount (poolDepositOp kind)
      log64 EVT_INS_DEPOSIT amount minted newTotSh nav) sRec = .ok () s') :
    s'.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) =
      (S.slots.acct ⟨0, by omega⟩).lamports ∧
    s'.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct ⟨0, by omega⟩).data.size ∧
    s'.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh ∧
    s'.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) =
      (S.slots.acct ⟨1, by omega⟩).lamports ∧
    s'.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) =
      UInt64.ofNat (S.slots.acct ⟨1, by omega⟩).data.size ∧
    s'.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = oldRecSh + minted := by
  obtain ⟨oSh, s1, hL1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hOSh, hS1⟩ := (loadU64_ok_iff ..).mp hL1
  rw [hS1, hOSh, hOldSh] at hRun
  obtain ⟨oMin, s2, hL2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hS2⟩ := (loadU64_ok_iff ..).mp hL2
  rw [hS2] at hRun
  obtain ⟨nSh, s3, hAdd, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hNSh, _, hS3⟩ := (checkedAdd64_ok_iff ..).mp hAdd
  rw [hS3, hNSh] at hRun
  obtain ⟨curSlot, sClk, hClk, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hSpClk, hClkMem⟩ := dep_getClockSlot_frame hSpRec hClk
  obtain ⟨_, sW1, h1, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h1
  obtain ⟨_, sW2, h2, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
  obtain ⟨_, sW3, h3, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
  obtain ⟨_, sW4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
  obtain ⟨_, sW5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h5
  obtain ⟨_, sMid, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  let newMinVal := if oldRecSh == 0 then oldRecSh + minted
    else if oMin ≤ oldRecSh + minted then oMin else oldRecSh + minted
  have hsMid : sMid =
      (((((sClk.writeU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) newTotSh).writeU64
        (S.slots.dataPtr 1 + InsRecOff.shares) (oldRecSh + minted)).writeU32
        (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket)
        ((curSlot >>> 4 &&& 4294967295).toUInt32)).writeU64
        (S.slots.dataPtr 1 + InsRecOff.lastDepositSlot) curSlot).writeU64
        (S.slots.dataPtr 1 + InsRecOff.startSlot) curSlot).writeU64
        (S.slots.dataPtr 1 + InsRecOff.minShares) newMinVal :=
    (SvmStep.ok.inj h6).2.symm
  obtain ⟨accs7, sA0, hAl, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hAl
  obtain ⟨_, sA1, h7, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h7
  obtain ⟨_, sA2, h8, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h8
  obtain ⟨_, sA3, h9, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h9
  obtain ⟨_, sA4, h10s, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h10s
  obtain ⟨_, sA5, h11, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h11
  obtain ⟨_, sA6, h12, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj h12
  obtain ⟨_, sA7, h13, hRun⟩ := (bind_ok_iff ..).mp hRun
  have hsA7 : sA7 =
      ((((((({ sMid with stackSp := sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) } :
        SvmState).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 0)
        (S.slots.slotPtr 3)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 8)
        (S.slots.slotPtr 4)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 16)
        (S.slots.slotPtr 2)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 24)
        (S.slots.slotPtr 5)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 32)
        (S.slots.slotPtr 6)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 40)
        (S.slots.slotPtr 7)).writeU64 (sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) + 48)
        (S.slots.slotPtr 8) :=
    (SvmStep.ok.inj h13).2.symm
  obtain ⟨_, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp hRun
  unfold log64 sysLog64 at hLog
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj hLog
  have h56 : (((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8) = 56 := by decide
  have hSpMid : sMid.stackSp = STACK_MEM_HI - 40 := by
    rw [hsMid]
    exact hSpClk
  have hAccs7Eq : sMid.stackSp - ((56 + 7) &&& 0xFFFFFFFFFFFFFFF8) = STACK_MEM_HI - 96 := by
    rw [h56, hSpMid]
    decide
  rw [hAccs7Eq] at hsA7 hCpi
  have hSpA7 : sA7.stackSp = STACK_MEM_HI - 96 := by
    rw [hsA7]
    rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hAccsFit (off : UInt64) (hLe : off.toNat + 8 ≤ 56) :
      (STACK_MEM_HI - 96 + off).toNat = (STACK_MEM_HI - 96).toNat + off.toNat ∧
      (STACK_MEM_HI - 96 + off).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    have hBase : (STACK_MEM_HI - 96).toNat = STACK_MEM_HI.toNat - 96 := by decide
    have hHiGe : 96 ≤ STACK_MEM_HI.toNat := by decide
    have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
    have hW := u64_add_toNat_noWrap (a := STACK_MEM_HI - 96) (b := off) (by omega)
    exact ⟨hW, by omega⟩
  have hStDisj (o1 o2 : UInt64) (h1 : o1.toNat + 8 ≤ 56) (h2 : o2.toNat + 8 ≤ 56)
      (hSep : o1.toNat + 8 ≤ o2.toNat ∨ o2.toNat + 8 ≤ o1.toNat) :
      spansDisjoint (STACK_MEM_HI - 96 + o1) 8 (STACK_MEM_HI - 96 + o2) 8 := by
    unfold spansDisjoint
    rw [(hAccsFit o1 h1).1, (hAccsFit o2 h2).1]
    omega
  have hStNW (o : UInt64) (ho : o.toNat + 8 ≤ 56) : (STACK_MEM_HI - 96 + o).toNat + 8 ≤ 2 ^ 64 :=
    Nat.le_trans (hAccsFit o ho).2 (Nat.le_of_lt STACK_MEM_HI.toNat_lt)
  have hT6 : sA7.readU64 (STACK_MEM_HI - 96 + 48) = S.slots.slotPtr 8 := by
    rw [hsA7]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT5 : sA7.readU64 (STACK_MEM_HI - 96 + 40) = S.slots.slotPtr 7 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 40 (by decide))
      (hStDisj 48 40 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT4 : sA7.readU64 (STACK_MEM_HI - 96 + 32) = S.slots.slotPtr 6 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 32 (by decide))
      (hStDisj 48 32 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 32 (by decide))
      (hStDisj 40 32 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT3 : sA7.readU64 (STACK_MEM_HI - 96 + 24) = S.slots.slotPtr 5 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 24 (by decide))
      (hStDisj 48 24 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 24 (by decide))
      (hStDisj 40 24 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 24 (by decide))
      (hStDisj 32 24 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT2 : sA7.readU64 (STACK_MEM_HI - 96 + 16) = S.slots.slotPtr 2 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 16 (by decide))
      (hStDisj 48 16 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 16 (by decide))
      (hStDisj 40 16 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 16 (by decide))
      (hStDisj 32 16 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 16 (by decide))
      (hStDisj 24 16 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT1 : sA7.readU64 (STACK_MEM_HI - 96 + 8) = S.slots.slotPtr 4 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 8 (by decide))
      (hStDisj 48 8 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 8 (by decide))
      (hStDisj 40 8 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 8 (by decide))
      (hStDisj 32 8 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 8 (by decide))
      (hStDisj 24 8 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 16 (by decide)) (hStNW 8 (by decide))
      (hStDisj 16 8 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hT0 : sA7.readU64 (STACK_MEM_HI - 96 + 0) = S.slots.slotPtr 3 := by
    rw [hsA7, readU64_writeU64_disjoint_span _ _ _ _ (hStNW 48 (by decide)) (hStNW 0 (by decide))
      (hStDisj 48 0 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 40 (by decide)) (hStNW 0 (by decide))
      (hStDisj 40 0 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 32 (by decide)) (hStNW 0 (by decide))
      (hStDisj 32 0 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 24 (by decide)) (hStNW 0 (by decide))
      (hStDisj 24 0 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 16 (by decide)) (hStNW 0 (by decide))
      (hStDisj 16 0 (by decide) (by decide) (.inr (by decide))),
      readU64_writeU64_disjoint_span _ _ _ _ (hStNW 8 (by decide)) (hStNW 0 (by decide))
      (hStDisj 8 0 (by decide) (by decide) (.inr (by decide)))]
    exact SvmState.readU64_writeU64_same _ _ _
  have hA7Above (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : sA7.mem x = sMid.mem x := by
    have hOut (o : UInt64) (ho : o.toNat + 8 ≤ 56) : ¬ inSpan (STACK_MEM_HI - 96 + o) 8 x := by
      intro hIn
      unfold inSpan at hIn
      have := (hAccsFit o ho).2
      omega
    rw [hsA7, mem_writeU64_outside_span _ _ x _ (hStNW 48 (by decide)) (hOut 48 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 40 (by decide)) (hOut 40 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 32 (by decide)) (hOut 32 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 24 (by decide)) (hOut 24 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 16 (by decide)) (hOut 16 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 8 (by decide)) (hOut 8 (by decide)),
      mem_writeU64_outside_span _ _ x _ (hStNW 0 (by decide)) (hOut 0 (by decide))]
  have hW0 := FrameAuto.slot_data_span (w := InsPoolOff.size) (S.nonDup ⟨0, by omega⟩)
    (Nat.le_trans hPoolSz (Nat.le_add_right _ _))
  have hW1 := FrameAuto.slot_data_span (w := InsRecOff.size) (S.nonDup ⟨1, by omega⟩) (by
    rw [hRecSz]
    exact Nat.le_add_right _ _)
  have hSpan0 : SpanValid (S.slots.dataPtr 0) InsPoolOff.size :=
    FrameAuto.slot_spanValid hW0 (S.nonDup ⟨0, by omega⟩)
  have hSpan1 : SpanValid (S.slots.dataPtr 1) InsRecOff.size :=
    FrameAuto.slot_spanValid hW1 (S.nonDup ⟨1, by omega⟩)
  have hSub0Tot := hSpan0.field_noWrap (off := InsPoolOff.totalShares) (w := 8) (by decide)
  have hSub1Sh := hSpan1.field_noWrap (off := InsRecOff.shares) (w := 8) (by decide)
  have hSub1Bk := hSpan1.field_noWrap (off := InsRecOff.lastDepositBucket) (w := 4) (by decide)
  have hSub1Ld := hSpan1.field_noWrap (off := InsRecOff.lastDepositSlot) (w := 8) (by decide)
  have hSub1St := hSpan1.field_noWrap (off := InsRecOff.startSlot) (w := 8) (by decide)
  have hSub1Mn := hSpan1.field_noWrap (off := InsRecOff.minShares) (w := 8) (by decide)
  have hMidOut (x : Ptr) (hxHi : STACK_MEM_HI.toNat ≤ x.toNat)
      (hNot0 : ¬ inSpan (S.slots.dataPtr 0) InsPoolOff.size x)
      (hNot1 : ¬ inSpan (S.slots.dataPtr 1) InsRecOff.size x) :
      sMid.mem x = (serializeTxWithCpi c ms sg ix pid cpi).mem x := by
    have hSubIn {base sz off w : UInt64} (hSp : SpanValid base sz) (hF : off.toNat + w.toNat ≤ sz.toNat)
        (hN : ¬ inSpan base sz x) : ¬ inSpan (base + off) w x := by
      intro hIn
      have hNW := hSp.field_noWrap hF
      apply hN
      unfold inSpan at hIn ⊢
      omega
    rw [hsMid,
      mem_writeU64_outside_span _ _ x _ hSub1Mn.2.1 (hSubIn hSpan1 (by decide) hNot1),
      mem_writeU64_outside_span _ _ x _ hSub1St.2.1 (hSubIn hSpan1 (by decide) hNot1),
      mem_writeU64_outside_span _ _ x _ hSub1Ld.2.1 (hSubIn hSpan1 (by decide) hNot1),
      mem_writeU32_outside _ _ x _ hSub1Bk.2.1 (hSubIn hSpan1 (by decide) hNot1),
      mem_writeU64_outside_span _ _ x _ hSub1Sh.2.1 (hSubIn hSpan1 (by decide) hNot1),
      mem_writeU64_outside_span _ _ x _ hSub0Tot.2.1 (hSubIn hSpan0 (by decide) hNot0),
      hClkMem x hxHi, hRecOut x hNot1]
  have hHdrWithin (j : Fin ms.length) (off : UInt64) (hOff : off.toNat + 8 ≤ 88) :
      FrameAuto.WithinSlot S.slots j (S.slots.slotPtr j.val + off) 8 :=
    FrameAuto.slot_subspan (S.nonDup j) (by
      unfold FrameAuto.slotSize
      omega)
  have hHdrEq (j : Fin ms.length) (off : UInt64) (hOff : off.toNat + 8 ≤ 88) :
      sA7.readU64 (S.slots.slotPtr j.val + off) = S.slots.sPre.readU64 (S.slots.slotPtr j.val + off) := by
    have hWH := hHdrWithin j off hOff
    have hSpH := FrameAuto.slot_spanValid hWH (S.nonDup j)
    apply readU64_eq_of_memEqRange (Nat.le_of_lt hSpH.2)
    intro x hx
    have hxHi : STACK_MEM_HI.toNat ≤ x.toNat := by
      unfold inSpan at hx
      exact Nat.le_trans hSpH.1 hx.1
    rw [hA7Above x hxHi, hMidOut x hxHi]
    · rfl
    · intro hIn
      have hDisj : spansDisjoint (S.slots.slotPtr j.val + off) 8 (S.slots.dataPtr 0) InsPoolOff.size := by
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0
          have hEnd := FrameAuto.header_end_lt (S.nonDup ⟨0, by omega⟩)
          have hD0 : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
            FrameAuto.dataPtr_noWrap hEnd
          have hOffNW : (S.slots.slotPtr 0 + off).toNat = (S.slots.slotPtr 0).toNat + off.toNat :=
            u64_add_toNat_noWrap (by
              have : ABI.accDataOffset.toNat = 88 := rfl
              omega)
          unfold spansDisjoint
          left
          change (S.slots.slotPtr 0 + off).toNat + (8 : UInt64).toNat ≤ (S.slots.dataPtr 0).toNat
          omega
        · exact FrameAuto.slots_disjoint hWH hW0 hj0 (S.nonDup j) (S.nonDup _)
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hIn
      omega
    · intro hIn
      have hDisj : spansDisjoint (S.slots.slotPtr j.val + off) 8 (S.slots.dataPtr 1) InsRecOff.size := by
        by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1
          have hEnd := FrameAuto.header_end_lt (S.nonDup ⟨1, by omega⟩)
          have hD1 : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
            FrameAuto.dataPtr_noWrap hEnd
          have hOffNW : (S.slots.slotPtr 1 + off).toNat = (S.slots.slotPtr 1).toNat + off.toNat :=
            u64_add_toNat_noWrap (by
              have : ABI.accDataOffset.toNat = 88 := rfl
              omega)
          unfold spansDisjoint
          left
          change (S.slots.slotPtr 1 + off).toNat + (8 : UInt64).toNat ≤ (S.slots.dataPtr 1).toNat
          omega
        · exact FrameAuto.slots_disjoint hWH hW1 hj1 (S.nonDup j) (S.nonDup _)
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hIn
      omega
  have hHdrs : ∀ j : Fin ms.length, j.val ≥ 2 → j.val < 9 →
      sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
    intro j _ _
    rw [hHdrEq j ABI.accDataLenOffset (by decide)]
    exact (S.facts j.val j.isLt).dataLen
  have hPres (i : Fin ms.length) (hi2 : i.val < 2) {p : UInt64}
      (hWithin : FrameAuto.WithinSlot S.slots i p 8) :
      sCpi.readU64 p = sA7.readU64 p := by
    have hU := dep_cpi_preserves_slot S h10 hSpA7 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hHdrs hCpi hi2 hWithin
    have hSpP := FrameAuto.slot_spanValid hWithin (S.nonDup i)
    exact readU64_eq_of_memEqRange (Nat.le_of_lt hSpP.2) fun x hx => (hU x hx).symm
  have hP0Tot : sA7.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = newTotSh := by
    have hEqM : sA7.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) =
        sMid.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) :=
      readU64_eq_of_memEqRange hSub0Tot.2.1 fun x hx =>
        hA7Above x (Nat.le_trans hSub0Tot.2.2 hx.1)
    have hDisj01 : spansDisjoint (S.slots.dataPtr 1) InsRecOff.size (S.slots.dataPtr 0) InsPoolOff.size :=
      FrameAuto.slots_disjoint hW1 hW0 (Fin.ne_of_val_ne (by simp)) (S.nonDup _) (S.nonDup _)
    have hDisj (off w : UInt64) (hFit : off.toNat + w.toNat ≤ InsRecOff.size.toNat) :
        spansDisjoint (S.slots.dataPtr 1 + off) w (S.slots.dataPtr 0 + InsPoolOff.totalShares) 8 := by
      have h1 := hSpan1.field_noWrap hFit
      have h0 := hSub0Tot.1
      unfold spansDisjoint at hDisj01 ⊢
      have : InsPoolOff.totalShares.toNat = 16 := rfl
      have : InsPoolOff.size.toNat = 168 := rfl
      omega
    have hD1 := hDisj InsRecOff.minShares 8 (by decide)
    have hD2 := hDisj InsRecOff.startSlot 8 (by decide)
    have hD3 := hDisj InsRecOff.lastDepositSlot 8 (by decide)
    have hD4 := hDisj InsRecOff.lastDepositBucket 4 (by decide)
    have hD5 := hDisj InsRecOff.shares 8 (by decide)
    let w1 := sClk.writeU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) newTotSh
    let w2 := w1.writeU64 (S.slots.dataPtr 1 + InsRecOff.shares) (oldRecSh + minted)
    let w3 := w2.writeU32 (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket)
      ((curSlot >>> 4 &&& 4294967295).toUInt32)
    let w4 := w3.writeU64 (S.slots.dataPtr 1 + InsRecOff.lastDepositSlot) curSlot
    let w5 := w4.writeU64 (S.slots.dataPtr 1 + InsRecOff.startSlot) curSlot
    have hsMid' : sMid = w5.writeU64 (S.slots.dataPtr 1 + InsRecOff.minShares) newMinVal := hsMid
    rw [hEqM, hsMid',
      readU64_writeU64_disjoint_span w5 _ _ newMinVal hSub1Mn.2.1 hSub0Tot.2.1 hD1,
      readU64_writeU64_disjoint_span w4 _ _ curSlot hSub1St.2.1 hSub0Tot.2.1 hD2,
      readU64_writeU64_disjoint_span w3 _ _ curSlot hSub1Ld.2.1 hSub0Tot.2.1 hD3,
      dep_readU64_writeU32_disj w2 _ _ _ hSub1Bk.2.1 hSub0Tot.2.1 hD4,
      readU64_writeU64_disjoint_span w1 _ _ (oldRecSh + minted) hSub1Sh.2.1 hSub0Tot.2.1 hD5]
    exact SvmState.readU64_writeU64_same sClk _ newTotSh
  have hR1Sh : sA7.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = oldRecSh + minted := by
    have hEqM : sA7.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) =
        sMid.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) :=
      readU64_eq_of_memEqRange hSub1Sh.2.1 fun x hx =>
        hA7Above x (Nat.le_trans hSub1Sh.2.2 hx.1)
    have hDisjR (off w : UInt64) (hFit : off.toNat + w.toNat ≤ InsRecOff.size.toNat)
        (hSep : off.toNat + w.toNat ≤ InsRecOff.shares.toNat ∨
          InsRecOff.shares.toNat + 8 ≤ off.toNat) :
        spansDisjoint (S.slots.dataPtr 1 + off) w (S.slots.dataPtr 1 + InsRecOff.shares) 8 :=
      FrameAuto.fields_disjoint hSpan1 hFit (by decide) hSep
    have hDR1 := hDisjR InsRecOff.minShares 8 (by decide) (.inr (by decide))
    have hDR2 := hDisjR InsRecOff.startSlot 8 (by decide) (.inr (by decide))
    have hDR3 := hDisjR InsRecOff.lastDepositSlot 8 (by decide) (.inr (by decide))
    have hDR4 := hDisjR InsRecOff.lastDepositBucket 4 (by decide) (.inl (by decide))
    let w1 := sClk.writeU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) newTotSh
    let w2 := w1.writeU64 (S.slots.dataPtr 1 + InsRecOff.shares) (oldRecSh + minted)
    let w3 := w2.writeU32 (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket)
      ((curSlot >>> 4 &&& 4294967295).toUInt32)
    let w4 := w3.writeU64 (S.slots.dataPtr 1 + InsRecOff.lastDepositSlot) curSlot
    let w5 := w4.writeU64 (S.slots.dataPtr 1 + InsRecOff.startSlot) curSlot
    have hsMid' : sMid = w5.writeU64 (S.slots.dataPtr 1 + InsRecOff.minShares) newMinVal := hsMid
    rw [hEqM, hsMid',
      readU64_writeU64_disjoint_span w5 _ _ newMinVal hSub1Mn.2.1 hSub1Sh.2.1 hDR1,
      readU64_writeU64_disjoint_span w4 _ _ curSlot hSub1St.2.1 hSub1Sh.2.1 hDR2,
      readU64_writeU64_disjoint_span w3 _ _ curSlot hSub1Ld.2.1 hSub1Sh.2.1 hDR3,
      dep_readU64_writeU32_disj w2 _ _ _ hSub1Bk.2.1 hSub1Sh.2.1 hDR4]
    exact SvmState.readU64_writeU64_same w1 _ (oldRecSh + minted)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change sCpi.readU64 (S.slots.slotPtr 0 + ABI.accLamportsOffset) = _
    rw [hPres ⟨0, by omega⟩ (by simp) (hHdrWithin ⟨0, by omega⟩ ABI.accLamportsOffset (by decide)),
      hHdrEq ⟨0, by omega⟩ ABI.accLamportsOffset (by decide)]
    exact (S.facts 0 (by omega)).lamports
  · change sCpi.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset) = _
    rw [hPres ⟨0, by omega⟩ (by simp) (hHdrWithin ⟨0, by omega⟩ ABI.accDataLenOffset (by decide)),
      hHdrEq ⟨0, by omega⟩ ABI.accDataLenOffset (by decide)]
    exact (S.facts 0 (by omega)).dataLen
  · change sCpi.readU64 (S.slots.dataPtr 0 + InsPoolOff.totalShares) = _
    rw [hPres ⟨0, by omega⟩ (by simp) (FrameAuto.slot_data_subspan (S.nonDup _)
      (Nat.le_trans (by decide) (Nat.le_trans hPoolSz (Nat.le_add_right _ _))))]
    exact hP0Tot
  · change sCpi.readU64 (S.slots.slotPtr 1 + ABI.accLamportsOffset) = _
    rw [hPres ⟨1, by omega⟩ (by simp) (hHdrWithin ⟨1, by omega⟩ ABI.accLamportsOffset (by decide)),
      hHdrEq ⟨1, by omega⟩ ABI.accLamportsOffset (by decide)]
    exact (S.facts 1 (by omega)).lamports
  · change sCpi.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = _
    rw [hPres ⟨1, by omega⟩ (by simp) (hHdrWithin ⟨1, by omega⟩ ABI.accDataLenOffset (by decide)),
      hHdrEq ⟨1, by omega⟩ ABI.accDataLenOffset (by decide)]
    exact (S.facts 1 (by omega)).dataLen
  · change sCpi.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = _
    rw [hPres ⟨1, by omega⟩ (by simp) (FrameAuto.slot_data_subspan (S.nonDup _)
      (by
        rw [hRecSz]
        exact Nat.le_trans (by decide) (Nat.le_add_right _ _)))]
    exact hR1Sh

theorem dep_commit_slot_u64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (j : Nat) (hj : j < ms.length)
    (hW : metaIsWritable ms (ms[j]'hj).key = true)
    (hLive : sPost.readU64 (S.slots.slotPtr j + ABI.accLamportsOffset) ≠ 0)
    (off : UInt64) (v : UInt64)
    (hFit : off.toNat + 8 ≤ (sPost.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)).toNat)
    (hVal : sPost.readU64 (S.slots.dataPtr j + off) = v) :
    ∃ a', (commitTx c ms sg sPost).accts (ms[j]'hj).key = some a' ∧
      byteArrayReadU64 a'.data off.toNat = v := by
  have hND : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isDup = false :=
    S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)
  have hLk := WitnessExecTactic.commitTx_slot_lookup c ms sg sPost S.keys j hj hW hND hLive
  refine ⟨_, hLk, ?_⟩
  have hFit' : off.toNat + 8 ≤
      (sPost.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset)).toNat :=
    hFit
  have hB (k : Nat) (hk : k < 8) :
      byteArrayRead (readChainAcctFromSlot sPost (ms[j]'hj).key
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data
        (off.toNat + k) =
      sPost.mem (S.slots.dataPtr j + off + UInt64.ofNat k) := by
    rw [readChainAcctFromSlot_byte sPost _ _ _ (off.toNat + k) (by omega)]
    have hAdd : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) +
        UInt64.ofNat (off.toNat + k) = S.slots.dataPtr j + off + UInt64.ofNat k := by
      change S.slots.dataPtr j + UInt64.ofNat (off.toNat + k) = _
      rw [show UInt64.ofNat (off.toNat + k) = off + UInt64.ofNat k from by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat']]
      exact (u64_add_assoc _ _ _).symm
    rw [hAdd]
  have hB0 : byteArrayRead (readChainAcctFromSlot sPost (ms[j]'hj).key
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
      (((txAccSpecs c ms sg)[j]'(txAccSpecs_length .. ▸ hj)).isExecutable != 0)).data off.toNat =
      sPost.mem (S.slots.dataPtr j + off) := by
    simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hB 0 (by decide)
  rw [← hVal]
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  simp only [Nat.add_assoc, hB0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide),
    u64_add_assoc, UInt64.reduceAdd]
  rfl

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
