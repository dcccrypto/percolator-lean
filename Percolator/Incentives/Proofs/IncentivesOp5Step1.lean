import Percolator.Incentives.Proofs.IncentivesOp5Step0

/-!
# Percolator.Incentives.Proofs.IncentivesOp5Step1

Constructive forward proof for Step 1 of `Op5AllocRecordNV`:
`Token2022.systemAllocateWithSeeds` via `CpiScratchBudget.marshal_metasFirst_within` +
`CpiMarshalForward.of_wire_forward` + `sysAlloc_handler_succeeds`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

theorem storeU64_eq (s : SvmState) (p o v : UInt64) :
    storeU64 p o v s = .ok () (s.writeU64 (p + o) v) := rfl

theorem storeU32_eq (s : SvmState) (p o : UInt64) (v : UInt32) :
    storeU32 p o v s = .ok () (s.writeU32 (p + o) v) := rfl

theorem marshal1_fields {p1 p2 p3 pk mp nm dp dl : Ptr} {acc : AccountView} {w sg : UInt8}
    {s sM sI u : SvmState}
    (hM : writeMetasList p1 [(acc, w, sg)] s = .ok () sM)
    (hI : writeInfosList p2 [acc] sM = .ok () sI)
    (hX : CPI.writeInstruction p3 pk mp nm dp dl sI = .ok () u) :
    u.cpiBaselineMem = s.cpiBaselineMem ∧ u.linkedCalleeProgs = s.linkedCalleeProgs := by
  simp only [writeMetasList, CPI.writeMeta, storeU64, storeU8, rawStoreU64, rawStoreU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hM
  cases hM
  simp only [writeInfosList, CPI.writeAccountInfo, storeU64, storeU8,
    rawStoreU64, rawLoadU8, rawStoreU8,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hI
  cases hI
  simp only [CPI.writeInstruction, storeU64, rawStoreU64, Bind.bind, SolanaM.bind] at hX
  cases hX
  exact ⟨rfl, rfl⟩

private theorem sc_step_pre1 {b1 sp buf : Ptr} {mid s1a : SvmState}
    (hSc : CpiScratchFrame b1 sp mid s1a)
    (h128 : b1.toNat ≤ (b1 + 128 + 0).toNat ∧ (b1 + 128 + 0).toNat + 8 ≤ sp.toNat)
    (h136 : b1.toNat ≤ (b1 + 128 + 8).toNat ∧ (b1 + 128 + 8).toNat + 8 ≤ sp.toNat)
    (h112 : b1.toNat ≤ (b1 + 112 + 0).toNat ∧ (b1 + 112 + 0).toNat + 4 ≤ sp.toNat)
    (h116 : b1.toNat ≤ (b1 + 112 + 4).toNat ∧ (b1 + 112 + 4).toNat + 8 ≤ sp.toNat) :
    CpiScratchFrame b1 sp mid
      ((((s1a.writeU64 (b1 + 128 + 0) (buf + 8)).writeU64 (b1 + 128 + 8) 4).writeU32
        (b1 + 112 + 0) 8).writeU64 (b1 + 112 + 4) AppliedProposal.size) :=
  CpiScratchFrame.step_storeU64
    (CpiScratchFrame.step_storeU32
      (CpiScratchFrame.step_storeU64
        (CpiScratchFrame.step_storeU64 hSc h128 (storeU64_eq _ _ _ _))
        h136 (storeU64_eq _ _ _ _))
      h112 (storeU32_eq _ _ _ _))
    h116 (storeU64_eq _ _ _ _)

private theorem op5_step1_post
    {payer record b1 buf : Ptr} {s0 mid t0 u1 t1 : SvmState} {pCond : Ptr → Bool}
    (hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104)
    (hT0Sp : t0.stackSp = buf - 200)
    (hb1Nat : b1.toNat = buf.toNat - 200 - 144)
    (hB1_72 : (b1 + 72).toNat = b1.toNat + 72)
    (hStackBig : 712 ≤ STACK_MEM_HI.toNat)
    (hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat)
    (hPayLo : ACC_MEM_LO.toNat ≤ payer.toNat)
    (hPayHi : payer.toNat + 88 < 2 ^ 64)
    (hRecLo : ACC_MEM_LO.toNat ≤ record.toNat)
    (hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80)
    (hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88)
    (hRecHi : record.toNat + 88 + 80 < 2 ^ 64)
    (hDisj01 : payer.toNat + 88 ≤ record.toNat ∨ record.toNat + 88 + 80 ≤ payer.toNat)
    (hAboveU : ∀ x, t0.stackSp.toNat ≤ x.toNat → u1.mem x = t0.mem x)
    (hT0Buf : ∀ x, inSpanNat buf 72 x → t0.mem x = mid.mem x)
    (hT0Above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accLamportsOffset) 8 x → t0.mem x = s0.mem x)
    (hRecLenS0 : s0.readU64 (record + ABI.accDataLenOffset) = 0)
    (hRecZeroS0 : ∀ k, k < 80 → s0.mem (AccountView.dataPtr record + UInt64.ofNat k) = 0)
    (hWB : ∀ x, t1.mem x = if pCond x then
        memZeroBytes
          (memWriteU64 (memWriteU64 u1.mem (b1 + 56 + 16) AppliedProposal.size)
            (record + ABI.accLamportsOffset + 8) AppliedProposal.size)
          (AccountView.dataPtr record) 80 x
      else u1.mem x) :
    (∀ x, inSpanNat buf 72 x → t1.mem x = mid.mem x) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accDataLenOffset) 8 x →
      ¬ inSpan (AccountView.dataPtr record) 80 x → t1.mem x = s0.mem x) ∧
    (t1.readU64 (record + ABI.accDataLenOffset)).toNat ≤ 80 ∧
    memAllZero t1.mem (AccountView.dataPtr record)
      (t1.readU64 (record + ABI.accDataLenOffset)).toNat = true := by
  have hlt := STACK_MEM_HI.toNat_lt
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have hT0SpNat : t0.stackSp.toNat = buf.toNat - 200 := by
    have hT0Sp' : t0.stackSp = buf - 200 := hT0Sp
    rw [hT0Sp', u64_sub_toNat_noWrap (by omega), h200]
  have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hR72 : (record + ABI.accLamportsOffset).toNat = record.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hNotLamOfRec (x : UInt64) (hx : record.toNat + 80 ≤ x.toNat) (hx2 : x.toNat < record.toNat + 168) :
      ¬ inSpan (payer + ABI.accLamportsOffset) 8 x ∧ ¬ inSpan (record + ABI.accLamportsOffset) 8 x := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · unfold inSpan at h
      rcases hDisj01 with hlt0 | hgt0
      · omega
      · omega
    · unfold inSpan at h
      omega
  have hRL8 : record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  have hI16Eq : b1 + 56 + 16 = b1 + 72 := by
    rw [u64_add_assoc]
    rfl
  have hDPNW : (AccountView.dataPtr record).toNat + 80 ≤ 2 ^ 64 := by omega
  have hL8NW : (record + ABI.accLamportsOffset + 8).toNat + 8 ≤ 2 ^ 64 := by
    rw [hRL8]
    omega
  have hI16NW : (b1 + 56 + 16).toNat + 8 ≤ 2 ^ 64 := by
    rw [hI16Eq]
    omega
  have hT1ZeroAt (k : Nat) (hk : k < 80) :
      t1.mem (AccountView.dataPtr record + UInt64.ofNat k) = 0 := by
    rw [hWB]
    split
    · exact memZeroBytes_at _ 80 (AccountView.dataPtr record) (by omega) hk
    · have hKVal : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hK : (AccountView.dataPtr record + UInt64.ofNat k).toNat =
          (AccountView.dataPtr record).toNat + k := by
        rw [u64_add_toNat_noWrap (by omega), hKVal]
      have hNL := hNotLamOfRec (AccountView.dataPtr record + UInt64.ofNat k) (by omega) (by omega)
      exact (hAboveU _ (by omega)).trans ((hT0Above _ (by omega) hNL.1 hNL.2).trans (hRecZeroS0 k hk))
  have hT1LenLe : (t1.readU64 (record + ABI.accDataLenOffset)).toNat ≤ 80 := by
    have hByte0 : t1.mem (record + ABI.accDataLenOffset) = 80 ∨
        t1.mem (record + ABI.accDataLenOffset) = 0 := by
      rw [hWB]
      split
      · left
        have hOutD : ¬ inSpanNat (AccountView.dataPtr record) 80 (record + ABI.accDataLenOffset) :=
          fun hIn => by
            unfold inSpanNat at hIn
            omega
        rw [memZeroBytes_outside _ _ _ 80 hDPNW hOutD]
        have hW := memWriteU64_at_k (memWriteU64 u1.mem (b1 + 56 + 16) AppliedProposal.size)
          (record + ABI.accLamportsOffset + 8) AppliedProposal.size hL8NW (k := 0) (by decide)
        rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hRL8] at hW
        rw [hRL8]
        exact hW.trans (by decide)
      · right
        have hNL := hNotLamOfRec (record + ABI.accDataLenOffset) (by omega) (by omega)
        have hEq0 : u1.mem (record + ABI.accDataLenOffset) = s0.mem (record + ABI.accDataLenOffset) :=
          (hAboveU _ (by omega)).trans (hT0Above _ (by omega) hNL.1 hNL.2)
        rw [hEq0]
        have hZ := memReadU64_eq_zero_byte s0.mem (record + ABI.accDataLenOffset) hRecLenS0 (k := 0)
          (by decide)
        simpa [u64_add_0] using hZ
    have hByteHi (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 8) :
        t1.mem (record + ABI.accDataLenOffset + UInt64.ofNat k) = 0 := by
      have hKVal : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hXk : (record + ABI.accDataLenOffset + UInt64.ofNat k).toNat = record.toNat + 80 + k := by
        rw [u64_add_toNat_noWrap (by omega), hR80, hKVal]
      rw [hWB]
      split
      · have hOutD : ¬ inSpanNat (AccountView.dataPtr record) 80
            (record + ABI.accDataLenOffset + UInt64.ofNat k) := fun hIn => by
          unfold inSpanNat at hIn
          omega
        rw [memZeroBytes_outside _ _ _ 80 hDPNW hOutD]
        have hW := memWriteU64_at_k (memWriteU64 u1.mem (b1 + 56 + 16) AppliedProposal.size)
          (record + ABI.accLamportsOffset + 8) AppliedProposal.size hL8NW hk2
        rw [hRL8] at hW
        rw [hRL8, hW]
        match k, hk1, hk2 with
        | 1, _, _ => decide
        | 2, _, _ => decide
        | 3, _, _ => decide
        | 4, _, _ => decide
        | 5, _, _ => decide
        | 6, _, _ => decide
        | 7, _, _ => decide
      · have hNL := hNotLamOfRec (record + ABI.accDataLenOffset + UInt64.ofNat k) (by omega) (by omega)
        have hEq0 : u1.mem (record + ABI.accDataLenOffset + UInt64.ofNat k) =
            s0.mem (record + ABI.accDataLenOffset + UInt64.ofNat k) :=
          (hAboveU _ (by omega)).trans (hT0Above _ (by omega) hNL.1 hNL.2)
        rw [hEq0]
        exact memReadU64_eq_zero_byte s0.mem (record + ABI.accDataLenOffset) hRecLenS0 hk2
    have hB1 : t1.mem (record + ABI.accDataLenOffset + 1) = 0 := hByteHi 1 (by decide) (by decide)
    have hB2 : t1.mem (record + ABI.accDataLenOffset + 2) = 0 := hByteHi 2 (by decide) (by decide)
    have hB3 : t1.mem (record + ABI.accDataLenOffset + 3) = 0 := hByteHi 3 (by decide) (by decide)
    have hB4 : t1.mem (record + ABI.accDataLenOffset + 4) = 0 := hByteHi 4 (by decide) (by decide)
    have hB5' : t1.mem (record + ABI.accDataLenOffset + 4 + 1) = 0 := by
      rw [u64_add_assoc]
      exact hByteHi 5 (by decide) (by decide)
    have hB6' : t1.mem (record + ABI.accDataLenOffset + 4 + 2) = 0 := by
      rw [u64_add_assoc]
      exact hByteHi 6 (by decide) (by decide)
    have hB7' : t1.mem (record + ABI.accDataLenOffset + 4 + 3) = 0 := by
      rw [u64_add_assoc]
      exact hByteHi 7 (by decide) (by decide)
    unfold SvmState.readU64 SvmState.readU32
    rcases hByte0 with h0 | h0
    · rw [h0, hB1, hB2, hB3, hB4, hB5', hB6', hB7']
      decide
    · rw [h0, hB1, hB2, hB3, hB4, hB5', hB6', hB7']
      decide
  refine ⟨fun x hx => ?_, fun x hx hNP hNR hNotL hNotD => ?_, hT1LenLe,
    memAllZero_of_zero t1.mem _ (AccountView.dataPtr record) fun k hk =>
      hT1ZeroAt k (Nat.lt_of_lt_of_le hk hT1LenLe)⟩
  · rw [hWB]
    have hGt : t0.stackSp.toNat ≤ x.toNat := by
      unfold inSpanNat at hx
      omega
    split
    · let m0 := memWriteU64 u1.mem (b1 + 56 + 16) AppliedProposal.size
      let m1 := memWriteU64 m0 (record + ABI.accLamportsOffset + 8) AppliedProposal.size
      have h1 := memZeroBytes_outside m1 (AccountView.dataPtr record) x 80 hDPNW (fun hIn => by
        unfold inSpanNat at hIn hx
        omega)
      have h2 := memWriteU64_outside m0 (record + ABI.accLamportsOffset + 8) x AppliedProposal.size
        hL8NW (fun hIn => by
          unfold inSpan at hIn
          unfold inSpanNat at hx
          rw [hRL8] at hIn
          omega)
      have h3 := memWriteU64_outside u1.mem (b1 + 56 + 16) x AppliedProposal.size hI16NW
        (fun hIn => by
          unfold inSpan at hIn
          unfold inSpanNat at hx
          rw [hI16Eq] at hIn
          omega)
      exact (h1.trans (h2.trans h3)).trans ((hAboveU x hGt).trans (hT0Buf x hx))
    · exact (hAboveU x hGt).trans (hT0Buf x hx)
  · rw [hWB]
    have hGt : t0.stackSp.toNat ≤ x.toNat := by omega
    split
    · let m0 := memWriteU64 u1.mem (b1 + 56 + 16) AppliedProposal.size
      let m1 := memWriteU64 m0 (record + ABI.accLamportsOffset + 8) AppliedProposal.size
      have h1 := memZeroBytes_outside m1 (AccountView.dataPtr record) x 80 hDPNW
        (fun hIn => hNotD (by
          unfold inSpanNat at hIn
          exact hIn))
      have h2 := memWriteU64_outside m0 (record + ABI.accLamportsOffset + 8) x AppliedProposal.size
        hL8NW (fun hIn => hNotL (by
          unfold inSpan at hIn ⊢
          rw [hRL8] at hIn
          exact hIn))
      have h3 := memWriteU64_outside u1.mem (b1 + 56 + 16) x AppliedProposal.size hI16NW
        (fun hIn => by
          unfold inSpan at hIn
          rw [hI16Eq] at hIn
          omega)
      exact (h1.trans (h2.trans h3)).trans ((hAboveU x hGt).trans (hT0Above x (by omega) hNP hNR))
    · exact (hAboveU x hGt).trans (hT0Above x (by omega) hNP hNR)

private theorem op5_step1_prop_reads {b1 record : Ptr} {u1 : SvmState} {info1 : CpiAccountInfo}
    (hIP : info1.infoPtr = b1 + 56) (hLP : info1.lamportsPtr = record + ABI.accLamportsOffset)
    (hDP : info1.dataPtr = AccountView.dataPtr record)
    (hb1Lo : b1.toNat + 144 ≤ STACK_MEM_HI.toNat)
    (hB1_72 : (b1 + 72).toNat = b1.toNat + 72)
    (hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat)
    (hRecLo : ACC_MEM_LO.toNat ≤ record.toNat)
    (hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80)
    (hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88)
    (hRecHi : record.toNat + 88 + 80 < 2 ^ 64) :
    let prop1 := memZeroBytes
      (memWriteU64 (memWriteU64 u1.mem (info1.infoPtr + 16) AppliedProposal.size)
        (info1.lamportsPtr + 8) AppliedProposal.size)
      info1.dataPtr AppliedProposal.size.toNat
    memReadU64 prop1 (info1.infoPtr + 16) = AppliedProposal.size ∧
    memReadU64 prop1 (info1.lamportsPtr + 8) = AppliedProposal.size := by
  have hlt := STACK_MEM_HI.toNat_lt
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have hRL8 : record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  have hI16Eq : b1 + 56 + 16 = b1 + 72 := by
    rw [u64_add_assoc]
    rfl
  have hDPNW : (AccountView.dataPtr record).toNat + 80 ≤ 2 ^ 64 := by omega
  have hL8NW : (record + ABI.accLamportsOffset + 8).toNat + 8 ≤ 2 ^ 64 := by
    rw [hRL8]
    omega
  let m0 := memWriteU64 u1.mem (info1.infoPtr + 16) AppliedProposal.size
  let m1 := memWriteU64 m0 (info1.lamportsPtr + 8) AppliedProposal.size
  constructor
  · have hEq := CpiCommitAuto.memReadU64_eq_of_8bytes (m1 := memZeroBytes m1 info1.dataPtr 80)
      (m2 := m0) (p := info1.infoPtr + 16) fun k hk => by
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hI16N : (info1.infoPtr + 16).toNat = b1.toNat + 72 := by
          rw [hIP, hI16Eq]
          exact hB1_72
        have hNWk : (info1.infoPtr + 16).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by omega
        have hXNat : (info1.infoPtr + 16 + UInt64.ofNat k).toNat = b1.toNat + 72 + k := by
          rw [u64_add_toNat_noWrap hNWk, hI16N, hKVal]
        have h1 := memZeroBytes_outside m1 info1.dataPtr (info1.infoPtr + 16 + UInt64.ofNat k) 80
          (by
            rw [hDP]
            exact hDPNW) (fun hIn => by
            unfold inSpanNat at hIn
            rw [hDP] at hIn
            omega)
        have h2 := memWriteU64_outside m0 (info1.lamportsPtr + 8)
          (info1.infoPtr + 16 + UInt64.ofNat k) AppliedProposal.size
          (by
            rw [hLP]
            exact hL8NW) (fun hIn => by
            unfold inSpan at hIn
            rw [hLP, hRL8] at hIn
            omega)
        exact h1.trans h2
    exact hEq.trans (memReadU64_writeU64_same u1.mem (info1.infoPtr + 16) AppliedProposal.size)
  · have hEq := CpiCommitAuto.memReadU64_eq_of_8bytes (m1 := memZeroBytes m1 info1.dataPtr 80)
      (m2 := m1) (p := info1.lamportsPtr + 8) fun k hk => by
        have hKVal : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hL8N : (info1.lamportsPtr + 8).toNat = record.toNat + 80 := by
          rw [hLP, hRL8]
          exact hR80
        have hNWk : (info1.lamportsPtr + 8).toNat + (UInt64.ofNat k).toNat < 2 ^ 64 := by omega
        have hXNat : (info1.lamportsPtr + 8 + UInt64.ofNat k).toNat = record.toNat + 80 + k := by
          rw [u64_add_toNat_noWrap hNWk, hL8N, hKVal]
        exact memZeroBytes_outside m1 info1.dataPtr (info1.lamportsPtr + 8 + UInt64.ofNat k) 80
          (by
            rw [hDP]
            exact hDPNW) (fun hIn => by
            unfold inSpanNat at hIn
            rw [hDP] at hIn
            omega)
    exact hEq.trans (memReadU64_writeU64_same m0 (info1.lamportsPtr + 8) AppliedProposal.size)

private theorem op5_step1_setup
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {t0 : SvmState}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hGSz : ixGood.size = 74)
    (hRecOwn : (c.acctOrEmpty recKey).owner = systemProgId)
    (hRecData : (c.acctOrEmpty recKey).data = ByteArray.empty)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hT0Priv : t0.callerSlotPrivileges =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotPrivileges)
    (hT0Orig : t0.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hT0Above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 0 +
        ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accLamportsOffset) 8 x →
      t0.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ixGood pid
    let payer := accPtr ACC_MEM_LO specs 0
    let record := accPtr ACC_MEM_LO specs 1
    let sysProg := accPtr ACC_MEM_LO specs 2
    ACC_MEM_LO.toNat ≤ payer.toNat ∧
    payer.toNat + 88 < 2 ^ 64 ∧
    (payer.toNat + 88 ≤ record.toNat ∨ record.toNat + 88 + 80 ≤ payer.toNat) ∧
    ACC_MEM_LO.toNat ≤ record.toNat ∧
    record.toNat + 88 + 80 < 2 ^ 64 ∧
    ACC_MEM_LO.toNat ≤ sysProg.toNat ∧
    (AccountView.keyPtr record).toNat = record.toNat + 8 ∧
    (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 ∧
    (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64 ∧
    (AccountView.dataPtr record).toNat = record.toNat + 88 ∧
    (record + ABI.accDataLenOffset).toNat = record.toNat + 80 ∧
    (record + ABI.accOwnerOffset).toNat = record.toNat + 40 ∧
    AccWindow record ∧
    readPubkey s0 (AccountView.ownerPtr record) = systemProgId ∧
    readPubkey s0 (AccountView.keyPtr sysProg) = systemProgId ∧
    s0.readU64 (record + ABI.accDataLenOffset) = 0 ∧
    (∀ k, k < 80 → s0.mem (AccountView.dataPtr record + UInt64.ofNat k) = 0) ∧
    SplTokenSpecs.accCallerWritable t0 record = true ∧
    AgaveAuto.CallerSlotConsistent t0 record true ∧
    CallerAccount t0 record ∧
    STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat ∧
    CPI.checkSystemProg sysProg t0 = .ok () t0 ∧
    (∀ x, inSpan (AccountView.keyPtr sysProg) 32 x → t0.mem x = s0.mem x) ∧
    (∀ x, inSpanNat (afterAccsPtr ACC_MEM_LO specs + 8 + 10) 64 x → t0.mem x = s0.mem x) ∧
    (∀ x, inSpan (AccountView.keyPtr record) 32 x → t0.mem x = s0.mem x) ∧
    (∀ x, inSpan (AccountView.ownerPtr record) 32 x → t0.mem x = s0.mem x) ∧
    (∀ x, inSpan (record + ABI.accDataLenOffset) 8 x → t0.mem x = s0.mem x) := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let payer := accPtr ACC_MEM_LO specs 0
  let record := accPtr ACC_MEM_LO specs 1
  let sysProg := accPtr ACC_MEM_LO specs 2
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hv0 := hS1.bounds.valid_input pid
  have h0Lt : 0 < ms.length := by simp [ms, op5Ms]
  have h1Lt : 1 < ms.length := by simp [ms, op5Ms]
  have h2Lt : 2 < ms.length := by simp [ms, op5Ms]
  have hI0 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 0) h0Lt
    (nonDup_of_local hS1 (j := 0) h0Lt)
  have hI1 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
    (nonDup_of_local hS1 (j := 1) h1Lt)
  have hI2 := serializeTx_slot_info c ms [payerKey] ixGood pid hS1.bounds (j := 2) h2Lt
    (nonDup_of_local hS1 (j := 2) h2Lt)
  have h0_1 : ACC_MEM_LO.toNat ≤ payer.toNat := hI0.1
  have h0_2 : payer.toNat + 88 + (c.acctOrEmpty payerKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI0.2.1
  have h1_1 : ACC_MEM_LO.toNat ≤ record.toNat := hI1.1
  have h2_1 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI1.2.1
  have h1_2 : ACC_MEM_LO.toNat ≤ sysProg.toNat := hI2.1
  have h2_2 : sysProg.toNat + 88 + (c.acctOrEmpty systemProgId).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hI2.2.1
  have hkp1 : (AccountView.keyPtr record).toNat = record.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hkp2 : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 :=
    keyPtr_toNat_eq pid hS1.bounds (j := 2) h2Lt (nonDup_of_local hS1 (j := 2) h2Lt)
  have hdp1 : (AccountView.dataPtr record).toNat = record.toNat + 88 :=
    dataPtr_toNat_eq pid hS1.bounds (j := 1) h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)
  have hP72 : (payer + ABI.accLamportsOffset).toNat = payer.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hR72 : (record + ABI.accLamportsOffset).toNat = record.toNat + 72 := by
    rw [u64_add_toNat_noWrap (by omega), h72Off]
  have hR80 : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80Off]
  have hR40 : (record + ABI.accOwnerOffset).toNat = record.toNat + 40 := by
    rw [u64_add_toNat_noWrap (by omega), h40Off]
  have hDisj01 : payer.toNat + 88 ≤ record.toNat ∨ record.toNat + 88 + 80 ≤ payer.toNat := by
    have hD := slot_disjoint_ne hS1 (i := 0) (j := 1) h0Lt h1Lt (by decide)
    dsimp only [payer, record, specs, ms] at hD ⊢
    rcases hD with hlt0 | hgt0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDisj02 : payer.toNat + 88 ≤ sysProg.toNat ∨ sysProg.toNat + 88 ≤ payer.toNat := by
    have hD := slot_disjoint_ne hS1 (i := 0) (j := 2) h0Lt h2Lt (by decide)
    dsimp only [payer, sysProg, specs, ms] at hD ⊢
    rcases hD with hlt0 | hgt0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hDisj12 : record.toNat + 88 ≤ sysProg.toNat ∨ sysProg.toNat + 88 ≤ record.toNat := by
    have hD := slot_disjoint_ne hS1 (i := 1) (j := 2) h1Lt h2Lt (by decide)
    dsimp only [record, sysProg, specs, ms] at hD ⊢
    rcases hD with hlt0 | hgt0
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hRecWin : AccWindow record := ⟨by omega, by omega⟩
  have hRecOwnS0 : readPubkey s0 (AccountView.ownerPtr record) = systemProgId := by
    have hO1 := hI1.2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hO1
    exact hO1.trans hRecOwn
  have hSysKeyS0 : readPubkey s0 (AccountView.keyPtr sysProg) = systemProgId := by
    have hK2 := hI2.2.2.2.1
    simp only [ms, op5Ms, List.getElem_cons_succ, List.getElem_cons_zero] at hK2
    exact hK2
  have hRecLenS0 : s0.readU64 (record + ABI.accDataLenOffset) = 0 := by
    have hL := slot_dataLen_toNat hS1 (j := 1) h1Lt
    have hZ : (c.acctOrEmpty (op5Ms payerKey recKey)[1].key).data.size = 0 := by
      simp only [op5Ms, List.getElem_cons_succ, List.getElem_cons_zero, hRecData]
      rfl
    rw [hZ] at hL
    exact UInt64.toNat_inj.mp hL
  have hRecZeroS0 := op5_step1_recZero hS1 hRecData hRecLenS0
  have hPrivT0 : SplTokenSpecs.accCallerWritable t0 record = true :=
    (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms [payerKey] ixGood pid
      hS1.bounds hT0Priv h1Lt (nonDup_of_local hS1 (j := 1) h1Lt)).mpr
      (hS1.metaWritable ⟨1, h1Lt⟩ rfl)
  have hT0Above' : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (record + ABI.accLamportsOffset) 8 x → t0.mem x = s0.mem x := hT0Above
  have hP0Ge : ACC_MEM_LO.toNat + 8 ≤ payer.toNat := by
    have hA := hv0.accPtr_toNat (k := 0) (Nat.zero_le _)
    change payer.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs 0 at hA
    omega
  have hRGe : ACC_MEM_LO.toNat + 8 ≤ record.toNat := by
    have hL := txAccSpecs_length c ms [payerKey]
    have hM : ms.length = 3 := rfl
    have hA := hv0.accPtr_toNat (k := 1) (by
      change 1 ≤ specs.length
      dsimp only [specs]
      omega)
    change record.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs 1 at hA
    omega
  have hConsT0 : AgaveAuto.CallerSlotConsistent t0 record true :=
    op5_rec_cons hS1 hRecExec hT0Orig
      (fun x hx1 hx2 => hT0Above' x (by omega)
        (fun h => by
          unfold inSpan at h
          omega)
        (fun h => by
          unfold inSpan at h
          omega))
      (fun x hx => by
        change inSpanNat payer 72 x at hx
        unfold inSpanNat at hx
        exact hT0Above' x (by omega)
          (fun h => by
            unfold inSpan at h
            omega)
          (fun h => by
            unfold inSpan at h
            rcases hDisj01 with hlt0 | hgt0
            · omega
            · omega))
      (fun x hx => by
        change inSpanNat record 72 x at hx
        unfold inSpanNat at hx
        exact hT0Above' x (by omega)
          (fun h => by
            unfold inSpan at h
            rcases hDisj01 with hlt0 | hgt0
            · omega
            · omega)
          (fun h => by
            unfold inSpan at h
            omega))
  have hCallerT0 : CallerAccount t0 record := by
    have h0 := hS1.callerAccount ⟨1, h1Lt⟩
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [hT0Priv]
    exact h0.2.2
  have hEnd : (afterAccsPtr ACC_MEM_LO specs).toNat =
      ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length := hv0.accPtr_toNat (Nat.le_refl _)
  have hFits : (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ixGood.size + 32 < 2 ^ 64 := by
    have hNW := hv0.noWrap
    have hLe := accOffsetNat_le_total (k := specs.length) (accs := specs) (Nat.le_refl _)
    have hIxN : (UInt64.ofNat ixGood.size).toNat = ixGood.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hIxN] at hNW
    dsimp only [specs, ms] at hLe hEnd ⊢
    omega
  have h18Off : (18 : UInt64).toNat = 18 := rfl
  have hIx18 : (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat =
      (afterAccsPtr ACC_MEM_LO specs).toNat + 18 := by
    rw [u64_add_assoc, show (8 : UInt64) + 10 = 18 from rfl, u64_add_toNat_noWrap (by omega), h18Off]
  have hAft0 : payer.toNat + 88 ≤ (afterAccsPtr ACC_MEM_LO specs).toNat := by
    have hD := serializeTx_nonDup_disj_progId c ms [payerKey] ixGood pid hS1.bounds (j := 0) h0Lt
      (nonDup_of_local hS1 (j := 0) h0Lt)
    have hIxN : (UInt64.ofNat ixGood.size).toNat = ixGood.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8Off]
    have hP : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size).toNat =
        (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ixGood.size := by
      rw [u64_add_toNat_noWrap (by omega), hA8, hIxN]
    have hD1 : payer.toNat + 88 + (c.acctOrEmpty payerKey).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤
        (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size).toNat := hD.1
    omega
  have hAft1 : record.toNat + 88 ≤ (afterAccsPtr ACC_MEM_LO specs).toNat := by
    have hD := serializeTx_nonDup_disj_progId c ms [payerKey] ixGood pid hS1.bounds (j := 1) h1Lt
      (nonDup_of_local hS1 (j := 1) h1Lt)
    have hIxN : (UInt64.ofNat ixGood.size).toNat = ixGood.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA8 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 := by
      rw [u64_add_toNat_noWrap (by omega), h8Off]
    have hP : (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size).toNat =
        (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + ixGood.size := by
      rw [u64_add_toNat_noWrap (by omega), hA8, hIxN]
    have hD1 : record.toNat + 88 + (c.acctOrEmpty recKey).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤
        (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ixGood.size).toNat := hD.1
    omega
  have hT0SysKey : ∀ x, inSpan (AccountView.keyPtr sysProg) 32 x → t0.mem x = s0.mem x := fun x hx => by
    unfold inSpan at hx
    refine hT0Above' x (by omega)
      (fun h => by
        unfold inSpan at h
        rcases hDisj02 with hlt0 | hgt0
        · omega
        · omega)
      (fun h => by
        unfold inSpan at h
        rcases hDisj12 with hlt0 | hgt0
        · omega
        · omega)
  have hT0Ix : ∀ x, inSpanNat (afterAccsPtr ACC_MEM_LO specs + 8 + 10) 64 x → t0.mem x = s0.mem x :=
    fun x hx => by
      unfold inSpanNat at hx
      refine hT0Above' x (by omega)
        (fun h => by
          unfold inSpan at h
          omega)
        (fun h => by
          unfold inSpan at h
          omega)
  have hT0RecKey : ∀ x, inSpan (AccountView.keyPtr record) 32 x → t0.mem x = s0.mem x := fun x hx => by
    unfold inSpan at hx
    refine hT0Above' x (by omega)
      (fun h => by
        unfold inSpan at h
        rcases hDisj01 with hlt0 | hgt0
        · omega
        · omega)
      (fun h => by
        unfold inSpan at h
        omega)
  have hT0RecOwn : ∀ x, inSpan (AccountView.ownerPtr record) 32 x → t0.mem x = s0.mem x := fun x hx => by
    unfold inSpan at hx
    have hOP1 : (AccountView.ownerPtr record).toNat = record.toNat + 40 := hR40
    refine hT0Above' x (by omega)
      (fun h => by
        unfold inSpan at h
        rcases hDisj01 with hlt0 | hgt0
        · omega
        · omega)
      (fun h => by
        unfold inSpan at h
        omega)
  have hT0RecLen : ∀ x, inSpan (record + ABI.accDataLenOffset) 8 x → t0.mem x = s0.mem x := fun x hx => by
    unfold inSpan at hx
    refine hT0Above' x (by omega)
      (fun h => by
        unfold inSpan at h
        rcases hDisj01 with hlt0 | hgt0
        · omega
        · omega)
      (fun h => by
        unfold inSpan at h
        omega)
  have hSysT0 : CPI.checkSystemProg sysProg t0 = .ok () t0 :=
    checkSystemProg_succeeds ((readPubkey_eq_of_memEqRange (by omega) hT0SysKey).trans hSysKeyS0)
  have hPayHi : payer.toNat + 88 < 2 ^ 64 := by omega
  have hRecHi : record.toNat + 88 + 80 < 2 ^ 64 := by omega
  have hSysKeyNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64 := by omega
  have hIx18Lo : STACK_MEM_HI.toNat ≤ (afterAccsPtr ACC_MEM_LO specs + 8 + 10).toNat := by omega
  exact ⟨h0_1, hPayHi, hDisj01, h1_1, hRecHi, h1_2, hkp1, hkp2, hSysKeyNW, hdp1, hR80, hR40,
    hRecWin, hRecOwnS0, hSysKeyS0, hRecLenS0, hRecZeroS0, hPrivT0, hConsT0, hCallerT0, hIx18Lo,
    hSysT0, hT0SysKey, hT0Ix, hT0RecKey, hT0RecOwn, hT0RecLen⟩

private theorem b1_bounds {buf : Ptr} {t0 : SvmState}
    (hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104) (hT0Sp : t0.stackSp = buf - 200)
    (hStackBig : 712 ≤ STACK_MEM_HI.toNat) :
    let b1 := buf - 200 - 144
    b1.toNat = buf.toNat - 200 - 144 ∧
    b1.toNat + 144 < 2 ^ 64 ∧
    b1.toNat + 144 ≤ STACK_MEM_HI.toNat ∧
    t0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ((4 : UInt64) ≠ 0 → buf + 8 ≠ 0) ∧
    CpiScratchBudget t0 144 b1 ∧
    (b1 + 40).toNat = b1.toNat + 40 ∧
    (b1 + 56).toNat = b1.toNat + 56 ∧
    (b1 + 72).toNat = b1.toNat + 72 ∧
    (b1 + 128).toNat = b1.toNat + 128 ∧
    (b1.toNat ≤ (b1 + 128 + 0).toNat ∧ (b1 + 128 + 0).toNat + 8 ≤ t0.stackSp.toNat) ∧
    (b1.toNat ≤ (b1 + 128 + 8).toNat ∧ (b1 + 128 + 8).toNat + 8 ≤ t0.stackSp.toNat) ∧
    (b1.toNat ≤ (b1 + 112 + 0).toNat ∧ (b1 + 112 + 0).toNat + 4 ≤ t0.stackSp.toNat) ∧
    (b1.toNat ≤ (b1 + 112 + 4).toNat ∧ (b1 + 112 + 4).toNat + 8 ≤ t0.stackSp.toNat) ∧
    b1.toNat + 40 + 16 * 1 + 56 * 1 ≤ t0.stackSp.toNat := by
  let b1 := buf - 200 - 144
  have hlt := STACK_MEM_HI.toNat_lt
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hB200Nat : (buf - 200).toNat = buf.toNat - 200 := by
    rw [u64_sub_toNat_noWrap (by omega), h200]
  have hb1Nat : b1.toNat = buf.toNat - 200 - 144 := by
    change (buf - 200 - 144).toNat = _
    rw [u64_sub_toNat_noWrap (by omega), hB200Nat, h144]
  have hT0SpNat : t0.stackSp.toNat = buf.toNat - 200 := by
    rw [hT0Sp, hB200Nat]
  have hBuf8NW : buf.toNat + (8 : UInt64).toNat < 2 ^ 64 := by omega
  have hBuf8Nz : (4 : UInt64) ≠ 0 → buf + 8 ≠ 0 := fun _ h => by
    have h0 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap hBuf8NW, h8Off, hZ0] at h0
    omega
  have hb1Hi : b1.toNat + 144 < 2 ^ 64 := by omega
  have hb1Le : b1.toNat + 144 ≤ STACK_MEM_HI.toNat := by omega
  have hSpLe : t0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hAdd (k : Nat) (hk : k ≤ 144) : (b1 + UInt64.ofNat k).toNat = b1.toNat + k :=
    u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) hb1Hi)
  have hB1_40 : (b1 + 40).toNat = b1.toNat + 40 := hAdd 40 (by decide)
  have hB1_56 : (b1 + 56).toNat = b1.toNat + 56 := hAdd 56 (by decide)
  have hB1_72 : (b1 + 72).toNat = b1.toNat + 72 := hAdd 72 (by decide)
  have hB1_112 : (b1 + 112).toNat = b1.toNat + 112 := hAdd 112 (by decide)
  have hB1_116 : (b1 + 116).toNat = b1.toNat + 116 := hAdd 116 (by decide)
  have hB1_128 : (b1 + 128).toNat = b1.toNat + 128 := hAdd 128 (by decide)
  have hB1_136 : (b1 + 136).toNat = b1.toNat + 136 := hAdd 136 (by decide)
  have hB1Eq : b1.toNat + 144 = t0.stackSp.toNat := by omega
  have h128 : b1.toNat ≤ (b1 + 128 + 0).toNat ∧ (b1 + 128 + 0).toNat + 8 ≤ t0.stackSp.toNat := by
    rw [u64_add_0, hB1_128, ← hB1Eq]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h136 : b1.toNat ≤ (b1 + 128 + 8).toNat ∧ (b1 + 128 + 8).toNat + 8 ≤ t0.stackSp.toNat := by
    rw [u64_add_assoc, show (128 : UInt64) + 8 = 136 from rfl, hB1_136, ← hB1Eq]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h112 : b1.toNat ≤ (b1 + 112 + 0).toNat ∧ (b1 + 112 + 0).toNat + 4 ≤ t0.stackSp.toNat := by
    rw [u64_add_0, hB1_112, ← hB1Eq]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have h116 : b1.toNat ≤ (b1 + 112 + 4).toNat ∧ (b1 + 112 + 4).toNat + 8 ≤ t0.stackSp.toNat := by
    rw [u64_add_assoc, show (112 : UInt64) + 4 = 116 from rfl, hB1_116, ← hB1Eq]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  have hFitHi : b1.toNat + 40 + 16 * 1 + 56 * 1 ≤ t0.stackSp.toNat := by omega
  have hBud1 : CpiScratchBudget t0 144 b1 :=
    ⟨⟨by omega, hSpLe⟩, UInt64.lt_iff_toNat_lt.mpr (by omega), by rw [hT0Sp]⟩
  exact ⟨hb1Nat, hb1Hi, hb1Le, hSpLe, hBuf8Nz, hBud1, hB1_40, hB1_56, hB1_72, hB1_128,
    h128, h136, h112, h116, hFitHi⟩

private theorem sysInvoke0_meta {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u t : SvmState}
    (hBase : u.cpiBaselineMem = none)
    (h : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 t) :
    t.stackSp = u.stackSp ∧ t.cpiHandler = u.cpiHandler ∧
    t.callerProgramId = u.callerProgramId ∧
    t.callerSlotPrivileges = u.callerSlotPrivileges ∧
    t.callerSlotOrigDataLens = u.callerSlotOrigDataLens ∧
    t.cpiBaselineMem = none ∧
    t.linkedCalleeProgs = u.linkedCalleeProgs ∧
    t.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i hBud
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBud
                cases h
                refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [hBase], rfl,
                  UInt64.le_iff_toNat_le.mpr ?_⟩
                have hGt : ¬ (MAX_TX_DATA_ALLOC.toNat < _) := fun hc =>
                  hBud.2 (UInt64.lt_iff_toNat_lt.mpr hc)
                exact Nat.not_lt.mp hGt

private theorem sysAlloc_compose {sysProg record : AccountView} {space seeds seedCount b1 : Ptr}
    {mid s1a s1M s1I u1 t1 : SvmState}
    (hSC : (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS)) = true)
    (hSys : CPI.checkSystemProg sysProg mid = .ok () mid)
    (hAlloc : stackAlloc 144 mid = .ok b1 s1a)
    (hM : writeMetasList (b1 + 40) [(record, 1, 1)]
      ((((s1a.writeU64 (b1 + 128 + 0) seeds).writeU64 (b1 + 128 + 8) seedCount).writeU32
        (b1 + 112 + 0) 8).writeU64 (b1 + 112 + 4) space) = .ok () s1M)
    (hI : writeInfosList (b1 + 56) [record] s1M = .ok () s1I)
    (hX : CPI.writeInstruction b1 (AccountView.keyPtr sysProg) (b1 + 40) 1 (b1 + 112) 12 s1I =
      .ok () u1)
    (hCall : (do let rc ← sysInvokeSignedC b1 (b1 + 56) 1 (b1 + 128) 1
                 SolanaM.require (rc == 0) rc) u1 = .ok () t1) :
    Token2022.systemAllocateWithSeeds sysProg record space seeds seedCount mid = .ok () t1 := by
  let s1b := (((s1a.writeU64 (b1 + 128 + 0) seeds).writeU64 (b1 + 128 + 8) seedCount).writeU32
    (b1 + 112 + 0) 8).writeU64 (b1 + 112 + 4) space
  unfold Token2022.systemAllocateWithSeeds Token2022.writeSignerGroup
  rw [bind_ok hSys, bind_ok hAlloc]
  have h1 := storeU64_eq s1a (b1 + 128) 0 seeds
  have h2 := storeU64_eq (s1a.writeU64 (b1 + 128 + 0) seeds) (b1 + 128) 8 seedCount
  have h3 := storeU32_eq ((s1a.writeU64 (b1 + 128 + 0) seeds).writeU64 (b1 + 128 + 8) seedCount)
    (b1 + 112) 0 8
  have h4 := storeU64_eq
    (((s1a.writeU64 (b1 + 128 + 0) seeds).writeU64 (b1 + 128 + 8) seedCount).writeU32
      (b1 + 112 + 0) 8) (b1 + 112) 4 space
  have hM' : CPI.writeMeta (b1 + 40) record 1 1 s1b = .ok () s1M := by
    rw [← writeMetasList_singleton (b1 + 40) record 1 1]
    exact hM
  have hI' : CPI.writeAccountInfo (b1 + 56) record s1M = .ok () s1I := by
    rw [← writeInfosList_singleton (b1 + 56) record]
    exact hI
  have hReq : SolanaM.require (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS))
      Err.invalidSeeds s1a = .ok () s1a := by
    simp [SolanaM.require, hSC, SolanaM.pure]
  have h12 : (do
      SolanaM.require (decide (0 < seedCount) && decide (seedCount ≤ MAX_PDA_SEEDS)) Err.invalidSeeds
      storeU64 (b1 + 128) 0 seeds
      storeU64 (b1 + 128) 8 seedCount) s1a =
      .ok () ((s1a.writeU64 (b1 + 128 + 0) seeds).writeU64 (b1 + 128 + 8) seedCount) := by
    rw [bind_ok hReq, bind_ok h1]
    exact h2
  rw [bind_ok h12, bind_ok h3, bind_ok h4, bind_ok hM', bind_ok hI', bind_ok hX]
  exact hCall

theorem op5_step_alloc
    {c : Chain} {pid payerKey recKey : Pubkey} {ixGood : ByteArray} {mid t0 : SvmState}
    {seeds : List UInt8}
    (hS1 : LocalTxSetup c (op5Ms payerKey recKey) [payerKey] ixGood pid)
    (hGSz : ixGood.size = 74)
    (hRecOwn : (c.acctOrEmpty recKey).owner = systemProgId)
    (hRecData : (c.acctOrEmpty recKey).data = ByteArray.empty)
    (hRecExec : (c.acctOrEmpty recKey).executable = false)
    (hT0Sp : t0.stackSp = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104 - 200)
    (hT0Base : t0.cpiBaselineMem = none)
    (hT0Link : t0.linkedCalleeProgs = [])
    (hT0Cpi : t0.cpiHandler = defaultCpiHandler)
    (hT0CP : t0.callerProgramId =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId)
    (hT0Tx : t0.txDataAllocated = 0)
    (hT0Priv : t0.callerSlotPrivileges =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotPrivileges)
    (hT0Orig : t0.callerSlotOrigDataLens =
      (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerSlotOrigDataLens)
    (hT0Buf : ∀ x, inSpanNat
      ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104) 72 x →
      t0.mem x = mid.mem x)
    (hT0Above : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 0 +
        ABI.accLamportsOffset) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1 +
        ABI.accLamportsOffset) 8 x →
      t0.mem x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x)
    (hPdaDig : pdaDerive seeds
        (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId =
      memReadBytes (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem
        (AccountView.keyPtr (accPtr ACC_MEM_LO
          (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) 1)) 32)
    (hPdaOff : Ed25519.isOffCurveBytes (pdaDerive seeds
        (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).callerProgramId) = true)
    (hSeedsDec : ∀ m,
      (∀ x, inSpanNat
          ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104) 72 x →
        m x = mid.mem x) →
      (∀ x, inSpanNat
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c (op5Ms payerKey recKey) [payerKey]) + 8 + 10) 64 x →
        m x = (serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).mem x) →
      decodeSignerSeedGroup m
        ((serializeTx c (op5Ms payerKey recKey) [payerKey] ixGood pid).stackSp - 104 + 8) 4 =
        some seeds) :
    let ms := op5Ms payerKey recKey
    let specs := txAccSpecs c ms [payerKey]
    let s0 := serializeTx c ms [payerKey] ixGood pid
    let payer := accPtr ACC_MEM_LO specs 0
    let record := accPtr ACC_MEM_LO specs 1
    let sysProg := accPtr ACC_MEM_LO specs 2
    let buf := s0.stackSp - 104
    ∃ t1, Token2022.systemAllocateWithSeeds sysProg record AppliedProposal.size
        (buf + 8) 4 t0 = .ok () t1 ∧
      t1.stackSp = buf - 200 - 144 ∧ t1.cpiHandler = defaultCpiHandler ∧
      t1.callerProgramId = s0.callerProgramId ∧
      t1.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      t1.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧
      t1.cpiBaselineMem = none ∧ t1.linkedCalleeProgs = [] ∧
      t1.txDataAllocated ≤ MAX_TX_DATA_ALLOC ∧
      (∀ x, inSpanNat buf 72 x → t1.mem x = mid.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (payer + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (record + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (record + ABI.accDataLenOffset) 8 x →
        ¬ inSpan (AccountView.dataPtr record) 80 x → t1.mem x = s0.mem x) ∧
      (t1.readU64 (record + ABI.accDataLenOffset)).toNat ≤ 80 ∧
      memAllZero t1.mem (AccountView.dataPtr record)
        (t1.readU64 (record + ABI.accDataLenOffset)).toNat = true := by
  let ms := op5Ms payerKey recKey
  let specs := txAccSpecs c ms [payerKey]
  let s0 := serializeTx c ms [payerKey] ixGood pid
  let payer := accPtr ACC_MEM_LO specs 0
  let record := accPtr ACC_MEM_LO specs 1
  let sysProg := accPtr ACC_MEM_LO specs 2
  let buf := s0.stackSp - 104
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hStackBig : 712 ≤ STACK_MEM_HI.toNat := by decide
  have hlt := STACK_MEM_HI.toNat_lt
  have hSp0 : s0.stackSp = STACK_MEM_HI := rfl
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h40Off : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8Off : (8 : UInt64).toNat = 8 := rfl
  have h4Off : (4 : UInt64).toNat = 4 := rfl
  have h32Off : (32 : UInt64).toNat = 32 := rfl
  have hBufNat : buf.toNat = STACK_MEM_HI.toNat - 104 := by
    dsimp only [buf]
    rw [hSp0]
    exact u64_sub_toNat_noWrap (by omega)
  obtain ⟨h0_1, hPayHi, hDisj01, h1_1, hRecHi, h1_2, hkp1, hkp2, hSysKeyNW, hdp1, hR80, hR40,
    hRecWin, hRecOwnS0, hSysKeyS0, hRecLenS0, hRecZeroS0, hPrivT0, hConsT0, hCallerT0, hIx18Lo,
    hSysT0, hT0SysKey, hT0Ix, hT0RecKey, hT0RecOwn, hT0RecLen⟩ :=
    op5_step1_setup hS1 hGSz hRecOwn hRecData hRecExec hT0Priv hT0Orig hT0Above
  have hRL8 : record + ABI.accLamportsOffset + 8 = record + ABI.accDataLenOffset := by
    rw [u64_add_assoc]
    rfl
  let b1 := buf - 200 - 144
  obtain ⟨hb1Nat, hb1Hi, hb1LeStack, hT0SpLeStack, hBuf8Nz, hBud1,
    hB1_40, hB1_56, hB1_72, hB1_128, hR128, hR136, hR112, hR116, hFitHi⟩ :=
    b1_bounds hBufNat hT0Sp hStackBig
  have hT0SpNat : t0.stackSp.toNat = buf.toNat - 200 := by
    have hT0Sp' : t0.stackSp = buf - 200 := hT0Sp
    rw [hT0Sp', u64_sub_toNat_noWrap (by omega), h200]
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hRecLo' : ACC_MEM_LO.toNat ≤ record.toNat := h1_1
  have hRecHi' : record.toNat + 88 + 80 < 2 ^ 64 := hRecHi
  have hSysLo' : ACC_MEM_LO.toNat ≤ sysProg.toNat := h1_2
  have hkp1' : (AccountView.keyPtr record).toNat = record.toNat + 8 := hkp1
  have hkp2' : (AccountView.keyPtr sysProg).toNat = sysProg.toNat + 8 := hkp2
  have hR80' : (record + ABI.accDataLenOffset).toNat = record.toNat + 80 := hR80
  have hR40' : (record + ABI.accOwnerOffset).toNat = record.toNat + 40 := hR40
  have hRecKeyLo : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr record).toNat := by omega
  have hRecKeyNW : (AccountView.keyPtr record).toNat + 32 < 2 ^ 64 := by omega
  have hSysKeyLo : STACK_MEM_HI.toNat ≤ (AccountView.keyPtr sysProg).toNat := by omega
  have hRecOwnLo : STACK_MEM_HI.toNat ≤ (record + ABI.accOwnerOffset).toNat := by omega
  have hRecOwnNW : (record + ABI.accOwnerOffset).toNat + 32 ≤ 2 ^ 64 := by omega
  have hRec80Lo : STACK_MEM_HI.toNat ≤ (record + ABI.accDataLenOffset).toNat := by omega
  have hRec80NW : (record + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by omega
  have hRec72NW : record.toNat + 72 < 2 ^ 64 := by omega
  have hAlloc1 := CpiScratchBudget.alloc_frame (s := t0) (reserve := 144) (by decide)
    hBud1.room hBud1.bufNz
  let s1a : SvmState := { t0 with stackSp := b1 }
  have hSc1a : CpiScratchFrame b1 t0.stackSp t0 s1a := by
    simpa [hT0Sp, b1] using hAlloc1.2.2
  let s1b := (((s1a.writeU64 (b1 + 128 + 0) (buf + 8)).writeU64 (b1 + 128 + 8) 4).writeU32
    (b1 + 112 + 0) 8).writeU64 (b1 + 112 + 4) AppliedProposal.size
  have hSc1b : CpiScratchFrame b1 t0.stackSp t0 s1b :=
    sc_step_pre1 hSc1a hR128 hR136 hR112 hR116
  let L1 := metasFirstLayout b1 [(record, 1, 1)] [record] (b1 + 128) 1
  have hFit1 : L1.Fits b1 t0.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) hFitHi hT0SpLeStack (by
        simp only [List.length_singleton]
        decide) (by
        simp only [List.length_singleton]
        decide)
  obtain ⟨s1M, hM1⟩ := writeMetasList_ok L1.entries L1.metasPtr s1b
  obtain ⟨s1I, hI1W⟩ := writeInfosList_ok L1.views L1.infosPtr s1M
  obtain ⟨u1, hX1⟩ := writeInstruction_ok L1.ixPtr (AccountView.keyPtr sysProg) L1.metasPtr
    (UInt64.ofNat L1.entries.length) (b1 + 112) 12 s1I
  have hU1Fields := marshal1_fields hM1 hI1W hX1
  have hBase1 : u1.cpiBaselineMem = none := hU1Fields.1.trans hT0Base
  have hLink1 : u1.linkedCalleeProgs = [] := hU1Fields.2.trans hT0Link
  obtain ⟨wire1, hMPtr1, hScU1, hOut1⟩ := hBud1.marshal_metasFirst_within (wAll := 112) (kM := 40)
    (kI := 56) (wM := 16) (wI := 56) sysProg ⟨b1 + 112, 12⟩ hFit1 hSc1b (fun a ha => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    hM1 hI1W hX1
  have hRunM1 : marshalLayout .metasFirst L1 sysProg ⟨b1 + 112, 12⟩ s1b = .ok () u1 :=
    bind_unit_ok hM1 (bind_unit_ok hI1W hX1)
  have hFlagsM1 := CpiMarshalForward.marshalLayout_metaFlags .metasFirst L1 sysProg ⟨b1 + 112, 12⟩ hFit1
    (fun a ha => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin) hSc1b
    (fun e he => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hRunM1
  have hMLen1 : (L1.call.inv u1).metasLen.toNat = L1.entries.length := by
    have hL := congrArg List.length wire1.metas
    rw [decodeCpiMetas_length] at hL
    simp only [L1, metasFirstLayout, expectedCpiMetasList, List.length_cons, List.length_nil] at hL ⊢
    exact hL
  have hFlags1 : cpiMetaFlagsValid u1.mem (L1.call.inv u1).metasPtr
      (L1.call.inv u1).metasLen.toNat = true := by
    rw [hMPtr1, hMLen1]
    exact hFlagsM1
  obtain ⟨hPtr128, hCnt136, hOp8Raw, hSp72Raw⟩ := op5_step1_reads hb1Hi hOut1
  have hSigU1 : cpiSignedBySeeds u1.mem u1.callerProgramId (AccountView.keyPtr record) (b1 + 128) 1 = true := by
    have hGrpNz : b1 + 128 ≠ 0 := fun h => by
      have h0 := congrArg UInt64.toNat h
      rw [hB1_128, hZ0] at h0
      exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
    have hPL : u1.callerProgramId.length = 32 := by
      rw [hScU1.caller, hT0CP]
      change (pubkeyToBytes pid).length = 32
      unfold pubkeyToBytes
      simp only [List.length_append, u64ToLeBytes, List.length_cons, List.length_nil]
    have hDecU : decodeSignerSeedGroup u1.mem (buf + 8) 4 = some seeds :=
      hSeedsDec u1.mem
        (fun x hx => (hScU1.agreeAbove x (by
          change inSpanNat buf 72 x at hx
          unfold inSpanNat at hx
          omega)).trans (hT0Buf x hx))
        (fun x hx =>
          have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hIx18Lo hx.1
          (hScU1.agreeAbove x (Nat.le_trans hT0SpLeStack hxS)).trans (hT0Ix x hx))
    have hKeyU : memReadBytes u1.mem (AccountView.keyPtr record) 32 =
        memReadBytes s0.mem (AccountView.keyPtr record) 32 :=
      memReadBytes_eq_of_span _ 32 hRecKeyNW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hRecKeyLo hx.1
        (hScU1.agreeAbove x (Nat.le_trans hT0SpLeStack hxS)).trans (hT0RecKey x hx)
    refine cpiSignedBySeeds_of_decoded hGrpNz (by decide) hBuf8Nz hPL hPtr128 hCnt136 hDecU ?_ ?_
    · rw [hScU1.caller, hT0CP, hKeyU]
      exact hPdaDig
    · rw [hScU1.caller, hT0CP]
      exact hPdaOff
  let info1 := expectedCpiInfo t0 (b1 + 56) record
  have hSysU : memReadPubkey u1.mem (L1.call.inv u1).progKeyPtr = systemProgId := by
    rw [wire1.programPtr]
    have hEq : readPubkey u1 (AccountView.keyPtr sysProg) =
        readPubkey s0 (AccountView.keyPtr sysProg) :=
      readPubkey_eq_of_memEqRange hSysKeyNW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hSysKeyLo hx.1
        (wire1.above x (Nat.le_trans hT0SpLeStack hxS)).trans (hT0SysKey x hx)
    exact hEq.trans hSysKeyS0
  have hOp8 : memReadU32 u1.mem (L1.call.inv u1).dataPtr = 8 := by
    rw [wire1.dataPtr]
    exact hOp8Raw
  have hSp72 : memReadU64 u1.mem ((L1.call.inv u1).dataPtr + 4) = AppliedProposal.size := by
    rw [wire1.dataPtr]
    exact hSp72Raw
  have hMNz : (L1.call.inv u1).metasPtr ≠ 0 := by
    rw [hMPtr1]
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b1 + 40).toNat = (0 : UInt64).toNat at h0
    rw [hB1_40, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hINz : L1.infosPtr ≠ 0 := by
    intro hz
    have h0 := congrArg UInt64.toNat hz
    change (b1 + 56).toNat = (0 : UInt64).toNat at h0
    rw [hB1_56, hZ0] at h0
    exact Nat.ne_of_gt (Nat.add_pos_right _ (by decide)) h0
  have hMLenEq1 : (L1.call.inv u1).metasLen = 1 := UInt64.toNat_inj.mp hMLen1
  have hMetas1 : decodeCpiMetas u1.mem (L1.call.inv u1).metasPtr
      (L1.call.inv u1).metasLen.toNat = [expectedCpiMeta record 1 1] := wire1.metas
  have hInfos1 : (L1.call.inv u1).infos = [info1] := wire1.infos
  have hRes1 : resolveDefaultCpiInfos u1.mem (L1.call.inv u1) = some [info1] := by
    unfold resolveDefaultCpiInfos
    rw [hMLenEq1]
    simp only [beq_eq_false_iff_ne.mpr hMNz, show decide ((1 : UInt64) > 255) = false by decide,
      hInfos1]
    have hMet1' : decodeCpiMetas u1.mem (L1.call.inv u1).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq1]
      exact hMetas1
    rw [hMet1']
    simp only [resolveCpiMetaInfos, List.find?, expectedCpiMeta, info1, expectedCpiInfo,
      memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  have hWrt0 : cpiCalleeIsWritable u1.mem (L1.call.inv u1) 0 info1 = true := by
    unfold cpiCalleeIsWritable
    have hCP : (cpiCallerPrivileges (L1.call.inv u1).callerSlotPrivileges u1.mem info1).2 = true := by
      have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (s0 := t0) (sPrep := u1)
        (acc := record) (info := info1) rfl rfl (Nat.le_trans (Nat.le_of_lt hStackLo) hRecLo') hRec72NW
        (fun x hx => wire1.above x (Nat.le_trans hT0SpLeStack hx))
      change (cpiCallerPrivileges u1.callerSlotPrivileges u1.mem info1).2 = true
      rw [wire1.privileges, hPin]
      exact hPrivT0
    rw [hMLenEq1, hCP]
    have hMet1' : decodeCpiMetas u1.mem (L1.call.inv u1).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq1]
      exact hMetas1
    rw [hMet1']
    simp only [Bool.not_true, beq_eq_false_iff_ne.mpr hMNz,
      show ((1 : UInt64) == 0) = false by decide, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      List.getElem?_cons_zero, List.any_cons, expectedCpiMeta, info1, expectedCpiInfo,
      memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or]
  have hSig0 : cpiCalleeIsSigner u1.mem (L1.call.inv u1) 0 info1 = true := by
    unfold cpiCalleeIsSigner
    have h1 := hSigU1
    change cpiSignedBySeeds u1.mem (L1.call.inv u1).callerProgramId (AccountView.keyPtr record)
      (L1.call.inv u1).seedsPtr (L1.call.inv u1).seedsLen = true at h1
    rw [hMLenEq1]
    have hMet1' : decodeCpiMetas u1.mem (L1.call.inv u1).metasPtr (1 : UInt64).toNat =
        [expectedCpiMeta record 1 1] := by
      rw [← hMLenEq1]
      exact hMetas1
    rw [hMet1']
    simp only [beq_eq_false_iff_ne.mpr hMNz, show ((1 : UInt64) == 0) = false by decide,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
      List.any_cons, expectedCpiMeta, info1, expectedCpiInfo, memEq32_self,
      show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or, h1, Bool.or_true]
  have hDL0 : info1.dataLen = 0 := by
    change t0.readU64 (record + ABI.accDataLenOffset) = 0
    have hEq : t0.readU64 (record + ABI.accDataLenOffset) =
        s0.readU64 (record + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange hRec80NW fun x hx => hT0RecLen x hx
    exact hEq.trans hRecLenS0
  have hOwn0 : memIsZero32 u1.mem info1.ownerPtr = true := by
    rw [memIsZero32_iff_readPubkey u1]
    have hEq : readPubkey u1 (AccountView.ownerPtr record) =
        readPubkey s0 (AccountView.ownerPtr record) :=
      readPubkey_eq_of_memEqRange hRecOwnNW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hRecOwnLo hx.1
        (wire1.above x (Nat.le_trans hT0SpLeStack hxS)).trans (hT0RecOwn x hx)
    exact hEq.trans hRecOwnS0
  have hInvTx0 : (L1.call.inv u1).txDataAllocated = 0 := by
    change u1.txDataAllocated = 0
    rw [hScU1.txAlloc]
    exact hT0Tx
  have hDLen12 : (L1.call.inv u1).dataLen ≥ 12 := by
    rw [wire1.dataLen]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  have hTxGe : (L1.call.inv u1).txDataAllocated ≤
      (L1.call.inv u1).txDataAllocated + AppliedProposal.size := by
    rw [hInvTx0]
    decide
  have hTxBud : (L1.call.inv u1).txDataAllocated + AppliedProposal.size ≤ MAX_TX_DATA_ALLOC := by
    rw [hInvTx0]
    decide
  have hCall1 := sysAlloc_handler_succeeds hSysU hDLen12 hOp8 hRes1 hSp72
    hSig0 hWrt0 hDL0 hOwn0 (by decide) hTxGe hTxBud
  let prop1 := memZeroBytes
    (memWriteU64 (memWriteU64 u1.mem (info1.infoPtr + 16) AppliedProposal.size)
      (info1.lamportsPtr + 8) AppliedProposal.size)
    info1.dataPtr AppliedProposal.size.toNat
  obtain ⟨hP1Info, hP1Slot⟩ := op5_step1_prop_reads (u1 := u1) (info1 := info1)
    rfl rfl rfl hb1LeStack hB1_72 hStackLo h1_1 hR80 hdp1 hRecHi
  have hUOrigL8 : memReadU64 u1.mem (info1.lamportsPtr + 8) = 0 := by
    change u1.readU64 (record + ABI.accLamportsOffset + 8) = 0
    rw [hRL8]
    have hEq : u1.readU64 (record + ABI.accDataLenOffset) =
        s0.readU64 (record + ABI.accDataLenOffset) :=
      readU64_eq_of_memEqRange hRec80NW fun x hx =>
        have hxS : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_trans hRec80Lo hx.1
        (wire1.above x (Nat.le_trans hT0SpLeStack hxS)).trans (hT0RecLen x hx)
    exact hEq.trans hRecLenS0
  have hDL1 : cpiDataLensValid u1.mem prop1 (L1.call.inv u1)
      (cpiActiveInfos u1.mem (L1.call.inv u1)) = true := by
    unfold cpiDataLensValid
    rw [List.all_eq_true]
    intro info hMem
    have hIn := cpiActiveInfos_mem hMem
    rw [hInfos1, List.mem_singleton] at hIn
    subst hIn
    split
    · rfl
    · dsimp only
      rw [hP1Info, hP1Slot, hUOrigL8, hDL0]
      decide
  have hIncLe : (cpiTotalDataIncrease u1.mem prop1 (L1.call.inv u1)
      (cpiActiveInfos u1.mem (L1.call.inv u1))).toNat ≤ 80 := by
    have hSub := cpiActiveInfos_sublist u1.mem (L1.call.inv u1)
    rw [hInfos1] at hSub
    cases hAct : cpiActiveInfos u1.mem (L1.call.inv u1) with
    | nil => simp [cpiTotalDataIncrease]
    | cons a rest =>
      rw [hAct] at hSub
      cases hSub with
      | cons _ hRest => cases hRest
      | cons_cons _ hRest =>
        cases hRest
        unfold cpiTotalDataIncrease
        dsimp only
        split
        · exact Nat.zero_le _
        · rw [hP1Info, hDL0]
          simp only [cpiTotalDataIncrease]
          decide
  obtain ⟨t1, hSys1, hSpec1⟩ := CpiMarshalForward.of_wire_forward (reserve := 144) (err := id)
    wire1 hBud1.room.2 hScU1.sp hScU1.slot hScU1.txAlloc hBud1.spBounds hBud1.nz0
    (fun _ hz => hMNz hz)
    (fun _ hz => hINz hz)
    (cpiSignerSeedsValid_of_signedOne u1.mem (L1.call.inv u1) (AccountView.keyPtr record) rfl hSigU1)
    hFlags1 hFit1.metasCount hFit1.viewsCount
    (fun e he => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact hRecWin)
    (fun a ha => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hRecWin)
    (by simp [L1, metasFirstLayout])
    (fun e he => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at he
      subst he
      exact ⟨record, by simp [L1, metasFirstLayout], rfl, hConsT0, fun _ => hPrivT0,
        fun _ => Or.inr hSigU1⟩)
    (fun hSome => by
      rw [hBase1] at hSome
      cases hSome)
    (fun _ => ⟨prop1, hDL1, by
      rw [hT0Cpi]
      exact hCall1,
      fun hMode => by
        simp [cpiModeOf, hLink1] at hMode
        exact absurd hMode (by decide),
      by
        rw [hT0Tx]
        exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _),
      by
        rw [hT0Tx]
        have h0 : (0 : UInt64) + cpiTotalDataIncrease u1.mem prop1 (L1.call.inv u1)
            (cpiActiveInfos u1.mem (L1.call.inv u1)) =
            cpiTotalDataIncrease u1.mem prop1 (L1.call.inv u1)
            (cpiActiveInfos u1.mem (L1.call.inv u1)) := UInt64.zero_add _
        rw [h0]
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans hIncLe (by decide))⟩)
    (fun a ha => by
      simp only [L1, metasFirstLayout, List.mem_singleton] at ha
      subst ha
      exact hCallerT0)
  have hAllocEq : stackAlloc 144 t0 = .ok b1 s1a := by
    have hA := hAlloc1.1
    have hEqB : t0.stackSp - 144 = b1 := congrArg (· - 144) hT0Sp
    rw [hEqB] at hA
    exact hA
  have hX1' : CPI.writeInstruction b1 (AccountView.keyPtr sysProg) (b1 + 40) 1 (b1 + 112) 12 s1I =
      .ok () u1 := hX1
  have hFull1 : Token2022.systemAllocateWithSeeds sysProg record AppliedProposal.size
      (buf + 8) 4 t0 = .ok () t1 :=
    sysAlloc_compose (by decide) hSysT0 hAllocEq hM1 hI1W hX1' hSys1
  have hMeta1 := sysInvoke0_meta hBase1 hSpec1.ok.run
  have hPropEq1 : proposal L1.call u1 = prop1 := by
    unfold proposal
    rw [hScU1.handler, hT0Cpi, hCall1]
  have hPost1 := op5_step1_post
    (pCond := fun x => cpiAddrWritable u1.mem (proposal L1.call u1) (L1.call.inv u1) x
      (cpiModeOf u1 (L1.call.inv u1)))
    hBufNat hT0Sp hb1Nat hB1_72 hStackBig hStackLo h0_1 hPayHi h1_1 hR80 hdp1
    hRecHi hDisj01 wire1.above hT0Buf hT0Above hRecLenS0 hRecZeroS0 (fun x => by
      rw [hSpec1.ok.writeback x, hPropEq1]
      rfl)
  exact ⟨t1, hFull1,
    hMeta1.1.trans hScU1.sp,
    hMeta1.2.1.trans (hScU1.handler.trans hT0Cpi),
    hMeta1.2.2.1.trans (hScU1.caller.trans hT0CP),
    hMeta1.2.2.2.1.trans (wire1.privileges.trans hT0Priv),
    hMeta1.2.2.2.2.1.trans (wire1.origDataLens.trans hT0Orig),
    hMeta1.2.2.2.2.2.1,
    hMeta1.2.2.2.2.2.2.1.trans hLink1,
    hMeta1.2.2.2.2.2.2.2,
    hPost1.1, hPost1.2.1, hPost1.2.2.1, hPost1.2.2.2⟩

end Percolator.Incentives.Proofs
