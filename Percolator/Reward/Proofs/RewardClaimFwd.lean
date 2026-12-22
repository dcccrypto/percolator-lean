import Percolator.Reward.Audit.Reward
import Percolator.Reward.Abi.Reward
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.TypedCpi
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.CryptoPda
import LeanSVM.Verify.SplTransport
import Percolator.Reward.Proofs.RewardHelpers

namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit Percolator.Reward.Abi

theorem fwd_zeroWords_plain (base : Ptr) :
    ∀ (k : Nat) (off nWords : UInt64) (s : SvmState),
      nWords.toNat = k →
      base.toNat + off.toNat + k * 8 < 2 ^ 64 →
      ∃ m, CPI.zeroWords base off nWords s = .ok () { s with mem := m } ∧
        ∀ x, ¬ inSpanNat (base + off) (k * 8) x → m x = s.mem x := by
  intro k
  induction k with
  | zero =>
    intro off nWords s hk _
    have h0 : nWords = 0 := UInt64.toNat_inj.mp hk
    subst h0
    refine ⟨s.mem, ?_, fun _ _ => rfl⟩
    rw [CPI.zeroWords]
    rfl
  | succ k ih =>
    intro off nWords s hk hNW
    have hNe : (nWords == 0) = false := by
      cases h : (nWords == 0) with
      | false => rfl
      | true =>
        have h0 := beq_iff_eq.mp h
        rw [h0] at hk
        cases hk
    have hSub : (nWords - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le nWords 1 (UInt64.le_iff_toNat_le.mpr (by
            change 1 ≤ nWords.toNat
            omega))]
      change nWords.toNat - 1 = k
      omega
    have hOff8 : (off + 8).toNat = off.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hBaseOff : (base + off).toNat = base.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    have hBaseOff8 : (base + (off + 8)).toNat = (base + off).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), hOff8, hBaseOff]
      omega
    let s1 : SvmState := { s with mem := (s.writeU64 (base + off) 0).mem }
    obtain ⟨m, hRec, hFr⟩ := ih (off + 8) (nWords - 1) s1 hSub (by omega)
    refine ⟨m, ?_, ?_⟩
    · rw [CPI.zeroWords]
      simp only [hNe, Bind.bind, storeU64]
      exact hRec
    · intro x hx
      have hx2 : ¬ inSpanNat (base + (off + 8)) (k * 8) x := fun h => hx (by
        unfold inSpanNat at h ⊢
        omega)
      have hx1 : ¬ inSpanNat (base + off) 8 x := fun h => hx (by
        unfold inSpanNat at h ⊢
        omega)
      rw [hFr x hx2]
      exact mem_writeU64_outside_span s (base + off) x 0 (by omega) (fun h => by
        apply hx1
        unfold inSpan at h
        unfold inSpanNat
        exact h)

def setLamAt (l2 l3 : UInt64) (idx : Nat) (sp : SerializedAccSpec) : SerializedAccSpec :=
  if idx == 2 then { sp with lamports := l2 }
  else if idx == 3 then { sp with lamports := l3 }
  else sp

theorem setLamAt_fields (l2 l3 : UInt64) (idx : Nat) (sp : SerializedAccSpec) :
    (setLamAt l2 l3 idx sp).isDup = sp.isDup ∧
    (setLamAt l2 l3 idx sp).dupIdx = sp.dupIdx ∧
    (setLamAt l2 l3 idx sp).isSigner = sp.isSigner ∧
    (setLamAt l2 l3 idx sp).isWritable = sp.isWritable ∧
    (setLamAt l2 l3 idx sp).isExecutable = sp.isExecutable ∧
    (setLamAt l2 l3 idx sp).key = sp.key ∧
    (setLamAt l2 l3 idx sp).owner = sp.owner ∧
    (setLamAt l2 l3 idx sp).dataLen = sp.dataLen ∧
    (setLamAt l2 l3 idx sp).stride = sp.stride := by
  unfold setLamAt
  by_cases h2 : (idx == 2) = true
  · simp [h2, SerializedAccSpec.stride]
  · by_cases h3 : (idx == 3) = true
    · simp [h2, h3, SerializedAccSpec.stride]
    · simp [h2, h3]

theorem fwd_mulDiv64_100_30_40 (s : SvmState) :
    Math.mulDiv64 100 30 40 s = .ok 75 s := by
  unfold Math.mulDiv64
  rfl

theorem accOffsetNat_mapIdx_setLam (l2 l3 : UInt64) (accs : List SerializedAccSpec) :
    ∀ k, accOffsetNat (accs.mapIdx (setLamAt l2 l3)) k = accOffsetNat accs k := by
  have hGen : ∀ (f : Nat → SerializedAccSpec → SerializedAccSpec),
      (∀ i sp, (f i sp).stride = sp.stride) →
      ∀ (l : List SerializedAccSpec) (k : Nat),
        accOffsetNat (l.mapIdx f) k = accOffsetNat l k := by
    intro f hf l
    induction l generalizing f with
    | nil =>
      intro k
      simp [accOffsetNat]
    | cons a rest ih =>
      intro k
      cases k with
      | zero => simp [accOffsetNat]
      | succ k' =>
        simp only [List.mapIdx_cons, accOffsetNat, hf 0 a]
        rw [ih (fun i => f (i + 1)) (fun i sp => hf (i + 1) sp) k']
  exact hGen (setLamAt l2 l3) (fun i sp => (setLamAt_fields l2 l3 i sp).2.2.2.2.2.2.2.2) accs

theorem sEff_eq_with_mem {s : SvmState} {p1 p2 p3 p4 p5 p6 : UInt64} {v1 : UInt32}
    {v2 v3 v4 v5 v6 : UInt64} {m1 : UInt64 → UInt8} :
    let s1 : SvmState := { s with mem := m1 }
    let sEff : SvmState :=
      (((((s1.writeU32 p1 v1).writeU64 p2 v2).writeU64 p3 v3).writeU64 p4 v4).writeU64 p5 v5).writeU64 p6 v6
    sEff = { s with mem := sEff.mem } := rfl

theorem claim_eff_transfer_inputs {c : Chain} {pid : Pubkey}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLen : ms.length = 9)
    (hUniqKey : ∀ i j (hi : i < ms.length) (hj : j < ms.length), i ≠ j →
      (ms[i]'hi).key ≠ (ms[j]'hj).key)
    (hSz0 : (S.slots.acct ⟨0, by omega⟩).data.size = 408)
    (hSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = 112)
    (hSz2 : (S.slots.acct ⟨2, by omega⟩).data.size = 120)
    (hSz5 : (S.slots.acct ⟨5, by omega⟩).data.size = 165)
    (hSz6 : (S.slots.acct ⟨6, by omega⟩).data.size = 165)
    (hSz7 : (S.slots.acct ⟨7, by omega⟩).data.size = 82)
    {sEff : SvmState} {l2 l3 amt : UInt64} {dec : UInt8}
    (hEqFields : sEff = { S.slots.sPre with mem := sEff.mem })
    (hEffFr : ∀ x,
      ¬ (inSpan (dataPtr (S.slots.slotPtr 2)) 120 x ∨
         inSpan (S.slots.slotPtr 3 + ABI.accLamportsOffset) 8 x ∨
         inSpan (S.slots.slotPtr 2 + ABI.accLamportsOffset) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote) 8 x ∨
         inSpan (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims) 8 x) →
      sEff.mem x = S.slots.sPre.mem x)
    (hLam2_Eff : sEff.readU64 (S.slots.slotPtr 2 + ABI.accLamportsOffset) = l2)
    (hLam3_Eff : sEff.readU64 (S.slots.slotPtr 3 + ABI.accLamportsOffset) = l3)
    (hPreI : ConstructiveAuto.TransferInputsGeneral S.slots.sPre (S.slots.slotPtr 8) (S.slots.slotPtr 5)
      (S.slots.slotPtr 7) (S.slots.slotPtr 6) (S.slots.slotPtr 4) amt dec) :
    ConstructiveAuto.TransferInputsGeneral sEff (S.slots.slotPtr 8) (S.slots.slotPtr 5)
      (S.slots.slotPtr 7) (S.slots.slotPtr 6) (S.slots.slotPtr 4) amt dec ∧
    readPubkey sEff (keyPtr (S.slots.slotPtr 0)) = S.slots.key ⟨0, by omega⟩ ∧
    accKey sEff (S.slots.slotPtr 4) = S.slots.key ⟨4, by omega⟩ := by
  have hHandEff : sEff.cpiHandler = S.slots.sPre.cpiHandler := by rw [hEqFields]
  have hBudEff : sEff.txDataAllocated = S.slots.sPre.txDataAllocated := by rw [hEqFields]
  have hPrivEff : sEff.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := by rw [hEqFields]
  have hLinkEff : sEff.linkedCalleeProgs = S.slots.sPre.linkedCalleeProgs := by rw [hEqFields]
  have hBaseEff : sEff.cpiBaselineMem = none := by
    rw [hEqFields]
    rfl
  have hOrigFieldEff : sEff.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens := by rw [hEqFields]
  have hInfo0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hInfo1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  have hInfo2 := S.slots.slot_info (S.nonDup ⟨2, by omega⟩)
  have hInfo3 := S.slots.slot_info (S.nonDup ⟨3, by omega⟩)
  have hInfo4 := S.slots.slot_info (S.nonDup ⟨4, by omega⟩)
  dsimp only at hInfo0 hInfo1 hInfo2 hInfo3 hInfo4
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD2 : (dataPtr (S.slots.slotPtr 2)).toNat = (S.slots.slotPtr 2).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hL2 : (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 2).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hL3 : (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 3).toNat + 72 :=
    u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
  have hP0 : (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat =
      (dataPtr (S.slots.slotPtr 0)).toNat + 376 := u64_add_ofNat_toNat_noWrap (k := 376) (by omega)
  have hP1Q : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 96 := u64_add_ofNat_toNat_noWrap (k := 96) (by omega)
  have hP1B : (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat =
      (dataPtr (S.slots.slotPtr 1)).toNat + 104 := u64_add_ofNat_toNat_noWrap (k := 104) (by omega)
  have hInSlot {j : Nat} (hj : j < ms.length) {p : Ptr} {w : UInt64} {x : Ptr}
      (h1 : (S.slots.slotPtr j).toNat ≤ p.toNat)
      (h2 : p.toNat + w.toNat ≤ (S.slots.slotPtr j).toNat + 88 + (S.slots.acct ⟨j, hj⟩).data.size)
      (hx : inSpan p w x) : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size x := by
    unfold inSlotFull inSpanNat
    unfold inSpan at hx
    omega
  have hEffOutside03 {j : Nat} (hj4 : 4 ≤ j) (hjM : j < ms.length) :
      ∀ x, inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hjM⟩).data.size x →
        sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    apply hEffFr x
    rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 2) (by omega) (by omega) (by
              change _ + 120 ≤ _
              omega) h2)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 3) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) h3L)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 2) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) h2L)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 1) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) h1B)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 1) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) h1Q)
    · exact slot_inSlotFull_disjoint S hjM (by omega) (by omega) hx
        (hInSlot (j := 0) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) h0P)
  have hAccUnch {j : Nat} (hj4 : 4 ≤ j) (hjM : j < ms.length) (w : UInt64)
      (hw : w.toNat ≤ 88 + (S.slots.acct ⟨j, hjM⟩).data.size) :
      AccMemUnchanged sEff S.slots.sPre (S.slots.slotPtr j) w := by
    intro x hx
    exact hEffOutside03 hj4 hjM x (by
          unfold inSlotFull inSpanNat
          unfold inSpan at hx
          omega)
  let specs' := S.slots.specs.mapIdx (setLamAt l2 l3)
  have hSpecLen : specs'.length = S.slots.specs.length := List.length_mapIdx
  have hSpecsLenM : S.slots.specs.length = ms.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
  have hAccPtrEq : ∀ k, accPtr ACC_MEM_LO specs' k = accPtr ACC_MEM_LO S.slots.specs k := fun k => by
    unfold accPtr
    rw [accOffsetNat_mapIdx_setLam]
  have hTotEq : totalAccsBytes specs' = totalAccsBytes S.slots.specs := by
    unfold totalAccsBytes
    rw [hSpecLen, accOffsetNat_mapIdx_setLam]
  have hAfterEq : afterAccsPtr ACC_MEM_LO specs' = afterAccsPtr ACC_MEM_LO S.slots.specs := by
    unfold afterAccsPtr
    rw [hSpecLen, hAccPtrEq]
  have hHdrUnch (k : Nat) (hk : k < ms.length) (p : Ptr) (w : UInt64)
      (hp1 : (S.slots.slotPtr k).toNat ≤ p.toNat)
      (hp2 : p.toNat + w.toNat ≤ (S.slots.slotPtr k).toNat + 88)
      (hNotLam : k ≠ 2 ∧ k ≠ 3 ∨
        p.toNat + w.toNat ≤ (S.slots.slotPtr k).toNat + 72 ∨
        (S.slots.slotPtr k).toNat + 80 ≤ p.toNat) :
      ∀ x, inSpan p w x → sEff.mem x = S.slots.sPre.mem x := by
    intro x hx
    have hInfoK := S.slots.slot_info (S.nonDup ⟨k, hk⟩)
    dsimp only at hInfoK
    have hxK : inSlotFull (S.slots.slotPtr k) (S.slots.acct ⟨k, hk⟩).data.size x := by
      unfold inSlotFull inSpanNat
      unfold inSpan at hx
      omega
    apply hEffFr x
    rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
    · by_cases hk2 : k = 2
      · subst hk2
        unfold inSpan at hx h2
        change (dataPtr (S.slots.slotPtr 2)).toNat ≤ x.toNat ∧ x.toNat < (dataPtr (S.slots.slotPtr 2)).toNat + 120 at h2
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk2 hxK
          (hInSlot (j := 2) (by omega) (by omega) (by
                change _ + 120 ≤ _
                omega) h2)
    · by_cases hk3 : k = 3
      · subst hk3
        unfold inSpan at hx h3L
        change (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 3 + ABI.accLamportsOffset).toNat + 8 at h3L
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk3 hxK
          (hInSlot (j := 3) (by omega) (by omega) (by
                change _ + 8 ≤ _
                omega) h3L)
    · by_cases hk2 : k = 2
      · subst hk2
        unfold inSpan at hx h2L
        change (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat ≤ x.toNat ∧
          x.toNat < (S.slots.slotPtr 2 + ABI.accLamportsOffset).toNat + 8 at h2L
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk2 hxK
          (hInSlot (j := 2) (by omega) (by omega) (by
                change _ + 8 ≤ _
                omega) h2L)
    · by_cases hk1 : k = 1
      · subst hk1
        unfold inSpan at hx h1B
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedBids).toNat + 8 at h1B
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk1 hxK
          (hInSlot (j := 1) (by omega) (by omega) (by
                change _ + 8 ≤ _
                omega) h1B)
    · by_cases hk1 : k = 1
      · subst hk1
        unfold inSpan at hx h1Q
        change (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 1) + EpochOff.claimedQuote).toNat + 8 at h1Q
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk1 hxK
          (hInSlot (j := 1) (by omega) (by omega) (by
                change _ + 8 ≤ _
                omega) h1Q)
    · by_cases hk0 : k = 0
      · subst hk0
        unfold inSpan at hx h0P
        change (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat ≤ x.toNat ∧
          x.toNat < (dataPtr (S.slots.slotPtr 0) + RewOff.pendingClaims).toNat + 8 at h0P
        omega
      · exact slot_inSlotFull_disjoint S hk (by omega) hk0 hxK
          (hInSlot (j := 0) (by omega) (by omega) (by
                change _ + 8 ≤ _
                omega) h0P)
  have hvPre : ValidSerializedInput S.slots.sPre ACC_MEM_LO S.slots.specs (UInt64.ofNat ix.size) :=
    S.bounds.valid_input pid
  have hAfterToNat : (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes S.slots.specs := by
    unfold afterAccsPtr
    exact hvPre.accPtr_toNat (k := S.slots.specs.length) (Nat.le_refl _)
  have hOutAllSlots (x : Ptr) (hx : x.toNat < (S.slots.slotPtr 0).toNat ∨
      (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ x.toNat) :
      sEff.mem x = S.slots.sPre.mem x := by
    have hSlotLt (j : Nat) (hj : j < ms.length) (y : Ptr)
        (hy : inSlotFull (S.slots.slotPtr j) (S.slots.acct ⟨j, hj⟩).data.size y) :
        (S.slots.slotPtr 0).toNat ≤ y.toNat ∧ y.toNat < (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat := by
      have hjS : j < S.slots.specs.length := by
        rw [hSpecsLenM]
        exact hj
      have hp0 := hvPre.accPtr_toNat (k := 0) (by omega)
      have hpj := hvPre.accPtr_toNat (k := j) (by omega)
      have hMon0 := accOffsetNat_mono (accs := S.slots.specs) (Nat.zero_le j) (by omega)
      have hStep := accOffsetNat_add_stride_le_total (accs := S.slots.specs) hjS
      have hStr : 88 + (S.slots.acct ⟨j, hj⟩).data.size + ABI.maxPermittedDataIncrease.toNat ≤
          (S.slots.specs[j]'hjS).stride.toNat := by
        have hNd : (S.slots.specs[j]'hjS).isDup = false := S.slots.hNonDup ⟨j, hj⟩ (S.nonDup ⟨j, hj⟩)
        have hSlotJ := hvPre.slotsValid j hjS
        unfold ValidAccSlot at hSlotJ
        rw [hNd] at hSlotJ
        simp only [Bool.false_eq_true, ↓reduceIte] at hSlotJ
        have hDL : (S.slots.specs[j]'hjS).dataLen = UInt64.ofNat (S.slots.acct ⟨j, hj⟩).data.size :=
          hSlotJ.2.2.2.2.2.2.2.1.symm.trans (S.facts j hj).dataLen
        have hB := (accStride_bounds (S.slots.specs[j]'hjS).dataLen hSlotJ.2.2.2.2.2.2.2.2).1
        have hInfoJ := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
        dsimp only at hInfoJ
        have hDLNat : (S.slots.specs[j]'hjS).dataLen.toNat = (S.slots.acct ⟨j, hj⟩).data.size := by
          rw [hDL, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        unfold SerializedAccSpec.stride
        rw [hNd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      unfold inSlotFull inSpanNat at hy
      change (accPtr ACC_MEM_LO S.slots.specs j).toNat ≤ y.toNat ∧
        y.toNat < (accPtr ACC_MEM_LO S.slots.specs j).toNat +
          (88 + (S.slots.acct ⟨j, hj⟩).data.size + ABI.maxPermittedDataIncrease.toNat) at hy
      change (accPtr ACC_MEM_LO S.slots.specs 0).toNat ≤ y.toNat ∧ _
      omega
    apply hEffFr x
    rintro (h2 | h3L | h2L | h1B | h1Q | h0P)
    · have h := hSlotLt 2 (by omega) x (hInSlot (j := 2) (by omega) (by omega) (by
          change _ + 120 ≤ _
          omega) h2)
      omega
    · have h := hSlotLt 3 (by omega) x (hInSlot (j := 3) (by omega) (by omega) (by
          change _ + 8 ≤ _
          omega) h3L)
      omega
    · have h := hSlotLt 2 (by omega) x (hInSlot (j := 2) (by omega) (by omega) (by
          change _ + 8 ≤ _
          omega) h2L)
      omega
    · have h := hSlotLt 1 (by omega) x (hInSlot (j := 1) (by omega) (by omega) (by
          change _ + 8 ≤ _
          omega) h1B)
      omega
    · have h := hSlotLt 1 (by omega) x (hInSlot (j := 1) (by omega) (by omega) (by
          change _ + 8 ≤ _
          omega) h1Q)
      omega
    · have h := hSlotLt 0 (by omega) x (hInSlot (j := 0) (by omega) (by omega) (by
          change _ + 8 ≤ _
          omega) h0P)
      omega
  have hValidEff : ValidSerializedInput sEff ACC_MEM_LO specs' (UInt64.ofNat ix.size) := by
    refine ⟨hvPre.aboveAccLo, by
      rw [hTotEq]
      exact hvPre.noWrap, by
      rw [hSpecLen]
      exact hvPre.lenLt64, ?_, ?_, ?_⟩
    · have h0 := hvPre.accPtr_toNat (k := 0) (by omega)
      have hEq : sEff.readU64 ACC_MEM_LO = S.slots.sPre.readU64 ACC_MEM_LO :=
        readU64_eq_of_memEqRange (by
              have := hvPre.noWrap
              omega) (fun x hx => hOutAllSlots x (Or.inl (by
          unfold inSpan at hx
          change ACC_MEM_LO.toNat ≤ x.toNat ∧ x.toNat < ACC_MEM_LO.toNat + 8 at hx
          change x.toNat < (accPtr ACC_MEM_LO S.slots.specs 0).toNat
          omega)))
      rw [hEq, hSpecLen]
      exact hvPre.numAccsEq
    · intro k hk
      have hkS : k < S.slots.specs.length := hSpecLen ▸ hk
      have hkM : k < ms.length := hSpecsLenM ▸ hkS
      have hSlotPre := hvPre.slotsValid k hkS
      have hNd : (S.slots.specs[k]'hkS).isDup = false := S.slots.hNonDup ⟨k, hkM⟩ (S.nonDup ⟨k, hkM⟩)
      have hF := setLamAt_fields l2 l3 k (S.slots.specs[k]'hkS)
      have hGet : specs'[k]'hk = setLamAt l2 l3 k (S.slots.specs[k]'hkS) := List.getElem_mapIdx
      rw [hAccPtrEq k, hGet]
      unfold ValidAccSlot at hSlotPre ⊢
      rw [hNd] at hSlotPre
      rw [hF.1, hNd]
      simp only [Bool.false_eq_true, ↓reduceIte] at hSlotPre ⊢
      have hInfoK := S.slots.slot_info (S.nonDup ⟨k, hkM⟩)
      dsimp only at hInfoK
      have hU8 (off : UInt64) (ho : off.toNat < 72) :
          sEff.readU8 (S.slots.slotPtr k + off) = S.slots.sPre.readU8 (S.slots.slotPtr k + off) := by
        have hA : (S.slots.slotPtr k + off).toNat = (S.slots.slotPtr k).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact hHdrUnch k hkM (S.slots.slotPtr k + off) 1 (by omega) (by
              change _ + 1 ≤ _
              omega)
          (Or.inr (Or.inl (by
                change _ + 1 ≤ _
                omega)))
          (S.slots.slotPtr k + off) (by
                unfold inSpan
                change _ ≤ _ ∧ _ < _ + 1
                omega)
      have hPk (off : UInt64) (ho : off.toNat + 32 ≤ 72) :
          readPubkey sEff (S.slots.slotPtr k + off) = readPubkey S.slots.sPre (S.slots.slotPtr k + off) := by
        have hA : (S.slots.slotPtr k + off).toNat = (S.slots.slotPtr k).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        have hW (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
            sEff.readU64 (S.slots.slotPtr k + off + d) = S.slots.sPre.readU64 (S.slots.slotPtr k + off + d) := by
          have hB : (S.slots.slotPtr k + off + d).toNat = (S.slots.slotPtr k + off).toNat + d.toNat :=
            u64_add_toNat_noWrap (by omega)
          exact readU64_eq_of_memEqRange (by omega) (hHdrUnch k hkM _ 8 (by omega)
            (by
                  change _ + 8 ≤ _
                  omega) (Or.inr (Or.inl (by
                  change _ + 8 ≤ _
                  omega))))
        unfold readPubkey
        have h0 := hW 0 (by decide)
        rw [UInt64.add_zero] at h0
        rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
      have hDL : sEff.readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr k + ABI.accDataLenOffset) := by
        have h80 : (S.slots.slotPtr k + ABI.accDataLenOffset).toNat = (S.slots.slotPtr k).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        exact readU64_eq_of_memEqRange (by omega) (hHdrUnch k hkM _ 8 (by omega)
          (by
                change _ + 8 ≤ _
                omega) (Or.inr (Or.inr (by omega))))
      have hLam : sEff.readU64 (S.slots.slotPtr k + ABI.accLamportsOffset) =
          (setLamAt l2 l3 k (S.slots.specs[k]'hkS)).lamports := by
        unfold setLamAt
        by_cases hk2 : k = 2
        · subst hk2
          simp [hLam2_Eff]
        · by_cases hk3 : k = 3
          · subst hk3
            simp [hLam3_Eff]
          · simp only [show (k == 2) = false from beq_false_of_ne hk2,
              show (k == 3) = false from beq_false_of_ne hk3]
            have h72 : (S.slots.slotPtr k + ABI.accLamportsOffset).toNat = (S.slots.slotPtr k).toNat + 72 :=
              u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
            have hEq : sEff.readU64 (S.slots.slotPtr k + ABI.accLamportsOffset) =
                S.slots.sPre.readU64 (S.slots.slotPtr k + ABI.accLamportsOffset) :=
              readU64_eq_of_memEqRange (by omega)
                (hHdrUnch k hkM _ 8 (by omega) (by
                      change _ + 8 ≤ _
                      omega) (Or.inl ⟨hk2, hk3⟩))
            exact hEq.trans hSlotPre.2.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hLam, ?_, by
        rw [hF.2.2.2.2.2.2.2.1]
        exact hSlotPre.2.2.2.2.2.2.2.2⟩
      · have h0 := hU8 0 (by decide)
        rw [UInt64.add_zero] at h0
        exact h0.trans hSlotPre.1
      · rw [hF.2.2.1]
        exact (hU8 ABI.accIsSignerOffset (by decide)).trans hSlotPre.2.1
      · rw [hF.2.2.2.1]
        exact (hU8 ABI.accIsWritableOffset (by decide)).trans hSlotPre.2.2.1
      · rw [hF.2.2.2.2.1]
        exact (hU8 ABI.accIsExecutableOffset (by decide)).trans hSlotPre.2.2.2.1
      · rw [hF.2.2.2.2.2.1]
        exact (hPk ABI.accKeyOffset (by decide)).trans hSlotPre.2.2.2.2.1
      · rw [hF.2.2.2.2.2.2.1]
        exact (hPk ABI.accOwnerOffset (by decide)).trans hSlotPre.2.2.2.2.2.1
      · rw [hF.2.2.2.2.2.2.2.1]
        exact hDL.trans hSlotPre.2.2.2.2.2.2.2.1
    · rw [hAfterEq]
      have hEq : sEff.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs) =
          S.slots.sPre.readU64 (afterAccsPtr ACC_MEM_LO S.slots.specs) :=
        readU64_eq_of_memEqRange (by
              have := hvPre.noWrap
              omega) (fun x hx => hOutAllSlots x (Or.inr (by
          unfold inSpan at hx
          change (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat ≤ x.toNat ∧
            x.toNat < (afterAccsPtr ACC_MEM_LO S.slots.specs).toNat + 8 at hx
          omega)))
      exact hEq.trans hvPre.ixLenEq
  have hOrigPre : ∀ j (hj : j < S.slots.specs.length), (S.slots.specs[j]'hj).isDup = false →
      (S.slots.sPre.callerSlotOrigDataLens (accPtr ACC_MEM_LO S.slots.specs j)).getD
        (S.slots.specs[j]'hj).dataLen = (S.slots.specs[j]'hj).dataLen := by
    intro j hj hNd
    have hEq := hvPre.origDataLensOfSpecs_accPtr hj hNd
    change (origDataLensOfSpecs ACC_MEM_LO S.slots.specs (accPtr ACC_MEM_LO S.slots.specs j)).getD _ = _
    rw [hEq]
    rfl
  have hKeySpec (j : Nat) (hj : j < S.slots.specs.length) :
      (S.slots.specs[j]'hj).key = (ms[j]'(hSpecsLenM ▸ hj)).key := by
    have hjM : j < ms.length := hSpecsLenM ▸ hj
    have hSlotJ := hvPre.slotsValid j hj
    have hNd : (S.slots.specs[j]'hj).isDup = false := S.slots.hNonDup ⟨j, hjM⟩ (S.nonDup ⟨j, hjM⟩)
    unfold ValidAccSlot at hSlotJ
    rw [hNd] at hSlotJ
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlotJ
    exact hSlotJ.2.2.2.2.1.symm.trans (S.facts j hjM).key
  have hUniqPre (k : Nat) (hk : k < S.slots.specs.length) :
      ∀ j (hj : j < k), (S.slots.specs[j]'(by omega)).isDup = false →
        (S.slots.specs[j]'(by omega)).key ≠ (S.slots.specs[k]'hk).key := by
    intro j hj _
    rw [hKeySpec j (by omega), hKeySpec k hk]
    exact hUniqKey j k (by omega) (by omega) (by omega)
  have hSlotOk (k : Nat) (hk : k < ms.length) (hk4 : 4 ≤ k) (mustBeNonExec : Bool)
      (hPreOk : AgaveAuto.CallerSlotConsistent S.slots.sPre (S.slots.slotPtr k) mustBeNonExec) :
      AgaveAuto.CallerSlotConsistent sEff (S.slots.slotPtr k) mustBeNonExec := by
    have hkS : k < S.slots.specs.length := hSpecsLenM.symm ▸ hk
    have hNdK : (S.slots.specs[k]'hkS).isDup = false := S.slots.hNonDup ⟨k, hk⟩ (S.nonDup ⟨k, hk⟩)
    have hExPre : (!mustBeNonExec ||
        !(S.slots.sPre.mem (S.slots.slotPtr k + ABI.accIsExecutableOffset) != 0)) = true :=
      (AgaveAuto.CallerSlotConsistent.iff_exec hvPre (by omega) hkS hNdK (hUniqPre k hkS) hOrigPre).mp hPreOk
    change AgaveAuto.CallerSlotConsistent sEff (accPtr ACC_MEM_LO S.slots.specs k) mustBeNonExec
    rw [← hAccPtrEq k]
    apply AgaveAuto.CallerSlotConsistent.of_validInput hValidEff (by omega) (by omega)
    · rw [List.getElem_mapIdx, (setLamAt_fields l2 l3 k _).1]
      exact hNdK
    · intro j hj hNdJ
      rw [List.getElem_mapIdx, List.getElem_mapIdx, (setLamAt_fields l2 l3 j _).2.2.2.2.2.1,
        (setLamAt_fields l2 l3 k _).2.2.2.2.2.1]
      have hNdJS : (S.slots.specs[j]'(by omega)).isDup = false := by
        rw [List.getElem_mapIdx, (setLamAt_fields l2 l3 j _).1] at hNdJ
        exact hNdJ
      exact hUniqPre k hkS j hj hNdJS
    · rw [hAccPtrEq k]
      have hInfoK := S.slots.slot_info (S.nonDup ⟨k, hk⟩)
      dsimp only at hInfoK
      have h3 : (S.slots.slotPtr k + ABI.accIsExecutableOffset).toNat = (S.slots.slotPtr k).toNat + 3 :=
        u64_add_ofNat_toNat_noWrap (k := 3) (by omega)
      have hExecEq : sEff.mem (S.slots.slotPtr k + ABI.accIsExecutableOffset) =
          S.slots.sPre.mem (S.slots.slotPtr k + ABI.accIsExecutableOffset) :=
        hEffOutside03 hk4 hk _ (by
              unfold inSlotFull inSpanNat
              omega)
      change (!mustBeNonExec || !(sEff.mem (S.slots.slotPtr k + ABI.accIsExecutableOffset) != 0)) = true
      rw [hExecEq]
      exact hExPre
    · intro j hj hNd
      have hjS : j < S.slots.specs.length := hSpecLen ▸ hj
      rw [hOrigFieldEff, hAccPtrEq j, List.getElem_mapIdx, (setLamAt_fields l2 l3 j _).2.2.2.2.2.2.2.1]
      have hNdS : (S.slots.specs[j]'hjS).isDup = false := by
        rw [List.getElem_mapIdx, (setLamAt_fields l2 l3 j _).1] at hNd
        exact hNd
      exact hOrigPre j hjS hNdS
  have hEffI : ConstructiveAuto.TransferInputsGeneral sEff (S.slots.slotPtr 8) (S.slots.slotPtr 5)
      (S.slots.slotPtr 7) (S.slots.slotPtr 6) (S.slots.slotPtr 4) amt dec :=
    SplTransport.transfer_after_writes hPreI hHandEff hBudEff hPrivEff hLinkEff
      (fun h => absurd h (by simp [hBaseEff]))
      (hSlotOk 5 (by omega) (by decide) true hPreI.sourceSlotOk)
      (hSlotOk 7 (by omega) (by decide) false hPreI.mintSlotOk)
      (hSlotOk 6 (by omega) (by decide) true hPreI.destSlotOk)
      (hSlotOk 4 (by omega) (by decide) false hPreI.authSlotOk)
      (hAccUnch (j := 8) (by decide) (by omega) 88 (by
            change 88 ≤ _
            omega))
      (hAccUnch (j := 5) (by decide) (by omega) 253 (by
            change 253 ≤ _
            omega))
      (hAccUnch (j := 7) (by decide) (by omega) 170 (by
            change 170 ≤ _
            omega))
      (hAccUnch (j := 6) (by decide) (by omega) 253 (by
            change 253 ≤ _
            omega))
      (hAccUnch (j := 4) (by decide) (by omega) 88 (by
            change 88 ≤ _
            omega))
  have hSeedEff : readPubkey sEff (keyPtr (S.slots.slotPtr 0)) = S.slots.key ⟨0, by omega⟩ := by
    have hK0 : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hW (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
        sEff.readU64 (keyPtr (S.slots.slotPtr 0) + d) = S.slots.sPre.readU64 (keyPtr (S.slots.slotPtr 0) + d) := by
      have hB : (keyPtr (S.slots.slotPtr 0) + d).toNat = (keyPtr (S.slots.slotPtr 0)).toNat + d.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) (hHdrUnch 0 (by omega) _ 8 (by omega)
        (by
              change _ + 8 ≤ _
              omega) (Or.inl ⟨by decide, by decide⟩))
    have hEq : readPubkey sEff (keyPtr (S.slots.slotPtr 0)) = readPubkey S.slots.sPre (keyPtr (S.slots.slotPtr 0)) := by
      unfold readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    exact hEq.trans (S.facts 0 (by omega)).key
  have hAuthEff : accKey sEff (S.slots.slotPtr 4) = S.slots.key ⟨4, by omega⟩ := by
    have hK4 : (keyPtr (S.slots.slotPtr 4)).toNat = (S.slots.slotPtr 4).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hW (d : UInt64) (hd : d.toNat + 8 ≤ 32) :
        sEff.readU64 (keyPtr (S.slots.slotPtr 4) + d) = S.slots.sPre.readU64 (keyPtr (S.slots.slotPtr 4) + d) := by
      have hB : (keyPtr (S.slots.slotPtr 4) + d).toNat = (keyPtr (S.slots.slotPtr 4)).toNat + d.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact readU64_eq_of_memEqRange (by omega) (fun x hx => hEffOutside03 (j := 4) (by decide) (by omega) x
        (hInSlot (j := 4) (by omega) (by omega) (by
              change _ + 8 ≤ _
              omega) hx))
    have hEq : accKey sEff (S.slots.slotPtr 4) = accKey S.slots.sPre (S.slots.slotPtr 4) := by
      unfold accKey readPubkey
      have h0 := hW 0 (by decide)
      rw [UInt64.add_zero] at h0
      rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    exact hEq.trans (S.facts 4 (by omega)).key
  exact ⟨hEffI, hSeedEff, hAuthEff⟩

theorem fwd_handleClaimQuote_step {s0 s1 s2 s3 s4 s5 s6 sEff sCpi sPost : SvmState}
    {input p0 p1 p2 p3 p4 p5 p6 p7 p8 progId : Ptr} {ixSlice : LeanSVM.ByteSlice}
    (hP : Input.parseIxOnly input s0 = .ok (9, p0, ixSlice, progId) s0)
    (hN1 : AccountView.nextCursor p0 s0 = .ok p1 s0)
    (hN2 : AccountView.nextCursor p1 s0 = .ok p2 s0)
    (hN3 : AccountView.nextCursor p2 s0 = .ok p3 s0)
    (hN4 : AccountView.nextCursor p3 s0 = .ok p4 s0)
    (hN5 : AccountView.nextCursor p4 s0 = .ok p5 s0)
    (hN6 : AccountView.nextCursor p5 s0 = .ok p6 s0)
    (hN7 : AccountView.nextCursor p6 s0 = .ok p7 s0)
    (hN8 : AccountView.nextCursor p7 s0 = .ok p8 s0)
    (hNd0 : s0.mem p0 = ABI.nonDupMarker) (hNd1 : s0.mem p1 = ABI.nonDupMarker)
    (hNd2 : s0.mem p2 = ABI.nonDupMarker) (hNd3 : s0.mem p3 = ABI.nonDupMarker)
    (hNd4 : s0.mem p4 = ABI.nonDupMarker) (hNd5 : s0.mem p5 = ABI.nonDupMarker)
    (hNd6 : s0.mem p6 = ABI.nonDupMarker) (hNd7 : s0.mem p7 = ABI.nonDupMarker)
    (hNd8 : s0.mem p8 = ABI.nonDupMarker)
    (hSig3 : (s0.mem (p3 + ABI.accIsSignerOffset) != 0) = true)
    (hWr0 : (s0.mem (p0 + ABI.accIsWritableOffset) != 0) = true)
    (hWr1 : (s0.mem (p1 + ABI.accIsWritableOffset) != 0) = true)
    (hWr2 : (s0.mem (p2 + ABI.accIsWritableOffset) != 0) = true)
    (hWr3 : (s0.mem (p3 + ABI.accIsWritableOffset) != 0) = true)
    (hNe23 : pubkeyEq (keyPtr p2) (keyPtr p3) s0 = .ok false s0)
    (hOwn0 : pubkeyEq (ownerPtr p0) progId s0 = .ok true s0)
    (hOwn1 : pubkeyEq (ownerPtr p1) progId s0 = .ok true s0)
    (hOwn2 : pubkeyEq (ownerPtr p2) progId s0 = .ok true s0)
    (hEpCfg : pubkeyEq (dataPtr p1 + EpochOff.cfg) (keyPtr p0) s0 = .ok true s0)
    (hRecCfg : pubkeyEq (dataPtr p2 + BidOff.cfg) (keyPtr p0) s0 = .ok true s0)
    (hRecEp : pubkeyEq (dataPtr p2 + BidOff.epochAcc) (keyPtr p1) s0 = .ok true s0)
    (hRecBid : pubkeyEq (dataPtr p2 + BidOff.bidder) (keyPtr p3) s0 = .ok true s0)
    (hQV : pubkeyEq (keyPtr p5) (dataPtr p0 + RewOff.quoteVault) s0 = .ok true s0)
    (hQM : pubkeyEq (keyPtr p7) (dataPtr p0 + RewOff.quoteMint) s0 = .ok true s0)
    (hNe56 : pubkeyEq (keyPtr p5) (keyPtr p6) s0 = .ok false s0)
    (hTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr p8 PErr.invalidTokenProg s0 = .ok () s0)
    (hOwn7 : pubkeyEq (ownerPtr p7) (keyPtr p8) s0 = .ok true s0)
    (hOwn5 : pubkeyEq (ownerPtr p5) (keyPtr p8) s0 = .ok true s0)
    (hDL0 : s0.readU64 (p0 + ABI.accDataLenOffset) = 408)
    (hDL1 : s0.readU64 (p1 + ABI.accDataLenOffset) = 112)
    (hDL2 : s0.readU64 (p2 + ABI.accDataLenOffset) = 120)
    (hMag0 : s0.readU32 (dataPtr p0 + RewOff.magic) = MAGIC_REWARD)
    (hMag1 : s0.readU32 (dataPtr p1 + EpochOff.magic) = MAGIC_EPOCH)
    (hMag2 : s0.readU32 (dataPtr p2 + BidOff.magic) = MAGIC_BID)
    (hSet1 : s0.readU8 (dataPtr p1 + EpochOff.settled) = 1)
    (hEpId1 : s0.readU64 (dataPtr p1 + EpochOff.epochId) = 1)
    (hEpId2 : s0.readU64 (dataPtr p2 + BidOff.epochId) = 1)
    (hQPot : s0.readU64 (dataPtr p1 + EpochOff.quotePot) = 100)
    (hVirt : s0.readU64 (dataPtr p1 + EpochOff.virtBids) = 10)
    (hTot : s0.readU64 (dataPtr p1 + EpochOff.totalBids) = 30)
    (hBidAmt : s0.readU64 (dataPtr p2 + BidOff.amount) = 30)
    (hZW : CPI.zeroWords (dataPtr p2) 0 (BidOff.size >>> 3) s0 = .ok () s1)
    (hS2 : storeU32 (dataPtr p2) BidOff.magic MAGIC_CLOSED s1 = .ok () s2)
    (hLam2S2 : s2.readU64 (p2 + ABI.accLamportsOffset) = 5_000)
    (hLam3S2 : s2.readU64 (p3 + ABI.accLamportsOffset) = 10_000)
    (hS3 : AccountView.setLamports p3 15_000 s2 = .ok () s3)
    (hS4 : AccountView.setLamports p2 0 s3 = .ok () s4)
    (hCB_S4 : s4.readU64 (dataPtr p1 + EpochOff.claimedBids) = 0)
    (hS5 : storeU64 (dataPtr p1) EpochOff.claimedBids 30 s4 = .ok () s5)
    (hCQ_S5 : s5.readU64 (dataPtr p1 + EpochOff.claimedQuote) = 0)
    (hQP_S5 : s5.readU64 (dataPtr p1 + EpochOff.quotePaid) = 75)
    (hS6 : storeU64 (dataPtr p1) EpochOff.claimedQuote 75 s5 = .ok () s6)
    (hPend_S6 : s6.readU64 (dataPtr p0 + RewOff.pendingClaims) = 75)
    (hSEff : storeU64 (dataPtr p0) RewOff.pendingClaims 0 s6 = .ok () sEff)
    (hCQ_Eff : sEff.readU64 (dataPtr p1 + EpochOff.claimedQuote) = 75)
    (hQP_Eff : sEff.readU64 (dataPtr p1 + EpochOff.quotePaid) = 75)
    (hDec_Eff : sEff.readU8 (dataPtr p0 + RewOff.quoteDecimals) = 6)
    (hBump_Eff : sEff.readU8 (dataPtr p0 + RewOff.pdaBump) = rewBump)
    (hTcs : CPI.tokenTransferCheckedSigned p8 p5 p7 p6 p4 75 6 TAG_REW_AUTH (keyPtr p0) rewBump sEff =
      .ok () sCpi)
    (hLog : log64 EVT_CLAIM_QUOTE 1 30 75 (sCpi.readU64 (dataPtr p1 + EpochOff.claimedQuote)) sCpi =
      .ok () sPost) :
    handleClaimQuote input s0 = .ok () sPost := by
  have hMul75 : Math.mulDiv64 100 30 40 s0 = .ok 75 s0 := fwd_mulDiv64_100_30_40 s0
  have hReqB (b : Bool) (e : UInt64) (hb : b = true := by decide) :
      SolanaM.require b e s0 = .ok () s0 := by
    unfold SolanaM.require
    rw [hb]
    rfl
  have hCheckCfg : checkRewardCfg p0 progId s0 = .ok () s0 := by
    unfold checkRewardCfg
    have hD : AccountView.dataLen p0 s0 = .ok 408 s0 := by
      unfold AccountView.dataLen rawLoadU64
      exact congrArg (fun v => SvmStep.ok v s0) hDL0
    have hM : loadU32 (dataPtr p0) RewOff.magic s0 = .ok MAGIC_REWARD s0 := by
      unfold loadU32 rawLoadU32
      exact congrArg (fun v => SvmStep.ok v s0) hMag0
    rw [bind_ok hOwn0, bind_ok (hReqB _ _), bind_ok hD, bind_ok (hReqB _ _), bind_ok hM]
    exact hReqB _ _
  have hCheckEp : checkEpochAcc p1 p0 progId s0 = .ok () s0 := by
    unfold checkEpochAcc
    have hD : AccountView.dataLen p1 s0 = .ok 112 s0 := by
      unfold AccountView.dataLen rawLoadU64
      exact congrArg (fun v => SvmStep.ok v s0) hDL1
    have hM : loadU32 (dataPtr p1) EpochOff.magic s0 = .ok MAGIC_EPOCH s0 := by
      unfold loadU32 rawLoadU32
      exact congrArg (fun v => SvmStep.ok v s0) hMag1
    rw [bind_ok hOwn1, bind_ok (hReqB _ _), bind_ok hD, bind_ok (hReqB _ _), bind_ok hM,
      bind_ok (hReqB _ _), bind_ok hEpCfg]
    exact hReqB _ _
  have hL2 : AccountView.lamports p2 s2 = .ok 5_000 s2 := by
    unfold AccountView.lamports rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s2) hLam2S2
  have hL3 : AccountView.lamports p3 s2 = .ok 10_000 s2 := by
    unfold AccountView.lamports rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s2) hLam3S2
  have hAddLam : checkedAdd64 10_000 5_000 s2 = .ok 15_000 s2 := by
    unfold checkedAdd64
    rfl
  have hLdCB : loadU64 (dataPtr p1) EpochOff.claimedBids s4 = .ok 0 s4 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s4) hCB_S4
  have hAddCB : checkedAdd64 0 30 s4 = .ok 30 s4 := by
    unfold checkedAdd64
    rfl
  have hReqCB : SolanaM.require ((30 : UInt64) <= 30) Err.arithmeticOverflow s4 = .ok () s4 := by
    unfold SolanaM.require
    rfl
  have hLdCQ : loadU64 (dataPtr p1) EpochOff.claimedQuote s5 = .ok 0 s5 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s5) hCQ_S5
  have hAddCQ : checkedAdd64 0 75 s5 = .ok 75 s5 := by
    unfold checkedAdd64
    rfl
  have hLdQP : loadU64 (dataPtr p1) EpochOff.quotePaid s5 = .ok 75 s5 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s5) hQP_S5
  have hReqCQ : SolanaM.require ((75 : UInt64) <= 75) Err.arithmeticOverflow s5 = .ok () s5 := by
    unfold SolanaM.require
    rfl
  have hLdPend : loadU64 (dataPtr p0) RewOff.pendingClaims s6 = .ok 75 s6 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s6) hPend_S6
  have hSubPend : checkedSub64 75 75 Err.arithmeticOverflow s6 = .ok 0 s6 := by
    unfold checkedSub64
    rfl
  have hLdCQEff : loadU64 (dataPtr p1) EpochOff.claimedQuote sEff = .ok 75 sEff := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v sEff) hCQ_Eff
  have hLdQPEff : loadU64 (dataPtr p1) EpochOff.quotePaid sEff = .ok 75 sEff := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v sEff) hQP_Eff
  have hSubDust : checkedSub64 75 75 Err.arithmeticOverflow sEff = .ok 0 sEff := by
    unfold checkedSub64
    rfl
  have hLdDec : loadU8 (dataPtr p0) RewOff.quoteDecimals sEff = .ok 6 sEff := by
    unfold loadU8 rawLoadU8
    exact congrArg (fun v => SvmStep.ok v sEff) hDec_Eff
  have hLdBump : loadU8 (dataPtr p0) RewOff.pdaBump sEff = .ok rewBump sEff := by
    unfold loadU8 rawLoadU8
    exact congrArg (fun v => SvmStep.ok v sEff) hBump_Eff
  have hLdFin : loadU64 (dataPtr p1) EpochOff.claimedQuote sCpi =
      .ok (sCpi.readU64 (dataPtr p1 + EpochOff.claimedQuote)) sCpi := rfl
  unfold handleClaimQuote
  rw [bind_ok hP]
  dsimp only
  rw [bind_ok (hReqB _ _), bind_ok hN1, bind_ok hN2, bind_ok hN3, bind_ok hN4,
    bind_ok hN5, bind_ok hN6, bind_ok hN7, bind_ok hN8]
  have hRN (p : Ptr) (h : s0.mem p = ABI.nonDupMarker) :
      RewardModule.requireNonDup p s0 = .ok () s0 := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup rawLoadU8 SolanaM.require
    simp [Bind.bind, SolanaM.bind, SvmState.readU8, h]
    rfl
  rw [bind_ok (hRN p0 hNd0), bind_ok (hRN p1 hNd1), bind_ok (hRN p2 hNd2), bind_ok (hRN p3 hNd3),
    bind_ok (hRN p4 hNd4), bind_ok (hRN p5 hNd5), bind_ok (hRN p6 hNd6), bind_ok (hRN p7 hNd7),
    bind_ok (hRN p8 hNd8)]
  have hSigStep : AccountView.isSigner p3 s0 = .ok true s0 := by
    unfold AccountView.isSigner rawLoadU8
    exact congrArg (fun v => SvmStep.ok v s0) hSig3
  have hWrStep (p : Ptr) (h : (s0.mem (p + ABI.accIsWritableOffset) != 0) = true) :
      AccountView.isWritable p s0 = .ok true s0 := by
    unfold AccountView.isWritable rawLoadU8
    exact congrArg (fun v => SvmStep.ok v s0) h
  rw [bind_ok hSigStep, bind_ok (hReqB _ _),
    bind_ok (hWrStep p0 hWr0), bind_ok (hReqB _ _),
    bind_ok (hWrStep p1 hWr1), bind_ok (hReqB _ _),
    bind_ok (hWrStep p2 hWr2), bind_ok (hReqB _ _),
    bind_ok (hWrStep p3 hWr3), bind_ok (hReqB _ _),
    bind_ok hNe23, bind_ok (hReqB _ _),
    bind_ok hCheckCfg, bind_ok hCheckEp]
  have hLdSet : loadU8 (dataPtr p1) EpochOff.settled s0 = .ok 1 s0 := by
    unfold loadU8 rawLoadU8
    exact congrArg (fun v => SvmStep.ok v s0) hSet1
  have hLdDL2 : AccountView.dataLen p2 s0 = .ok 120 s0 := by
    unfold AccountView.dataLen rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hDL2
  have hLdMag2 : loadU32 (dataPtr p2) BidOff.magic s0 = .ok MAGIC_BID s0 := by
    unfold loadU32 rawLoadU32
    exact congrArg (fun v => SvmStep.ok v s0) hMag2
  have hLdEp1 : loadU64 (dataPtr p1) EpochOff.epochId s0 = .ok 1 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hEpId1
  have hLdEp2 : loadU64 (dataPtr p2) BidOff.epochId s0 = .ok 1 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hEpId2
  have hRk7 : requireKeyEq (ownerPtr p7) (keyPtr p8) PErr.invalidTokenProg s0 = .ok () s0 := by
    unfold requireKeyEq
    rw [bind_ok hOwn7]
    rfl
  have hRk5 : requireKeyEq (ownerPtr p5) (keyPtr p8) PErr.invalidTokenProg s0 = .ok () s0 := by
    unfold requireKeyEq
    rw [bind_ok hOwn5]
    rfl
  have hLdQP0 : loadU64 (dataPtr p1) EpochOff.quotePot s0 = .ok 100 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hQPot
  have hLdVB0 : loadU64 (dataPtr p1) EpochOff.virtBids s0 = .ok 10 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hVirt
  have hLdTB0 : loadU64 (dataPtr p1) EpochOff.totalBids s0 = .ok 30 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hTot
  have hLdBA0 : loadU64 (dataPtr p2) BidOff.amount s0 = .ok 30 s0 := by
    unfold loadU64 rawLoadU64
    exact congrArg (fun v => SvmStep.ok v s0) hBidAmt
  have hAddDen : checkedAdd64 30 10 s0 = .ok 40 s0 := by
    unfold checkedAdd64
    rfl
  rw [bind_ok hLdSet, bind_ok (hReqB _ _), bind_ok hOwn2, bind_ok (hReqB _ _),
    bind_ok hLdDL2, bind_ok (hReqB _ _), bind_ok hLdMag2, bind_ok (hReqB _ _),
    bind_ok hRecCfg, bind_ok (hReqB _ _), bind_ok hRecEp, bind_ok (hReqB _ _),
    bind_ok hRecBid, bind_ok (hReqB _ _), bind_ok hLdEp1, bind_ok hLdEp2, bind_ok (hReqB _ _),
    bind_ok hQV, bind_ok (hReqB _ _), bind_ok hQM, bind_ok (hReqB _ _),
    bind_ok hNe56, bind_ok (hReqB _ _), bind_ok hTok, bind_ok hRk7, bind_ok hRk5,
    bind_ok hLdQP0, bind_ok hLdVB0, bind_ok hLdTB0, bind_ok hLdBA0]
  rw [ite_eq_left (by decide), bind_ok hAddDen, bind_ok hMul75]
  rw [bind_ok hZW, bind_ok hS2, bind_ok hL2, bind_ok hL3, bind_ok hAddLam, bind_ok hS3, bind_ok hS4,
    bind_ok hLdCB, bind_ok hAddCB, bind_ok hReqCB, bind_ok hS5]
  rw [ite_eq_left (show (75 : UInt64) > 0 by decide),
    bind_ok hLdCQ, bind_ok hAddCQ, bind_ok hLdQP, bind_ok hReqCQ, bind_ok hS6,
    bind_ok hLdPend, bind_ok hSubPend, bind_ok hSEff]
  rw [ite_eq_left (by decide), bind_ok hLdCQEff, bind_ok hLdQPEff, bind_ok hSubDust,
    ite_eq_right (show ¬ ((0 : UInt64) > 0) by decide)]
  rw [ite_eq_left (show (75 : UInt64) > 0 by decide), bind_ok hLdDec, bind_ok hLdBump, bind_ok hTcs]
  rw [bind_ok hLdFin]
  exact hLog


end Percolator.Reward.Proofs
