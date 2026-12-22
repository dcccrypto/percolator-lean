/-
  Percolator.Insurance.Proofs.RealCoreOp0 — Linked-vs-direct equivalence for `Op 0 InitPool`.

  Proves `op0_linked_eq_direct`: for any passing `Op 0 InitPool` under `runInsCpiL` with
  `realCoreCpi pid core` and `[pubkeyToBytes core]` (`core ≠ systemProgId`, `pid ≠ systemProgId`),
  every CPI targets `systemProgId`, so execution agrees identically with direct `runIns`!
-/
import Percolator.Insurance.Proofs.InsuranceOp0Frame
import Percolator.Insurance.Proofs.RealCoreLinkedBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.LinkedCpiAuto
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit Percolator.Insurance.CrossAudit

/-! ### Reusable `SwapCpiFree` Backward Transport & Helpers -/

theorem sw_ok_back {α : Type} {m : SolanaM α} (hSw : SwapCpiFree m)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {s tL : SvmState} {a : α}
    (hL : m (swapCpi cpi linked s) = .ok a tL) :
    ∃ tD, m s = .ok a tD ∧ tL = swapCpi cpi linked tD := by
  have h := hSw cpi linked s
  rw [hL] at h
  cases hD : m s with
  | err _ _ =>
    rw [hD] at h
    cases h
  | ok a' tD =>
    rw [hD] at h
    obtain ⟨hA, hEq⟩ := SvmStep.ok.inj h
    subst hA
    exact ⟨tD, rfl, hEq⟩

theorem sw_ro_peel {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hRO : ReadOnly m) (hSw : SwapCpiFree m)
    {cpi : VerifyCpiHandler} {linked : List (List UInt8)} {s tL : SvmState} {b : β}
    (hL : (m >>= k) (swapCpi cpi linked s) = .ok b tL) :
    ∃ a, m s = .ok a s ∧ k a (swapCpi cpi linked s) = .ok b tL := by
  obtain ⟨a, s1L, h1L, h2L⟩ := (bind_ok_iff ..).mp hL
  obtain ⟨s1D, h1D, hEq⟩ := sw_ok_back hSw h1L
  have hs1 := hRO s a s1D h1D
  subst hs1
  rw [hEq] at h2L
  exact ⟨a, h1D, h2L⟩

theorem sw_log64_pub (a b c d e : UInt64) : SwapCpiFree (log64 a b c d e) := by
  intro _ _ s
  cases s
  rfl

theorem sw_checkSystemProg (a : AccountView) : SwapCpiFree (checkSystemProg a) := by
  unfold checkSystemProg
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ => SwapCpiFree.require _ _

private theorem sw_parse7 (input : Ptr) : SwapCpiFree (Input.parse7 input) := by
  unfold Input.parse7
  exact SwapCpiFree.bind (SwapCpiFree.numAccounts input) fun _ => SwapCpiFree.bind (SwapCpiFree.require _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ => SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ => SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ => SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.nextCursor _) fun _ => SwapCpiFree.bind (SwapCpiFree.skipAccounts _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.rawLoadU64 _) fun _ => SwapCpiFree.pure _

private theorem sw_parseStrict7 (input err : UInt64) :
    SwapCpiFree (Input.parseStrict7 input err) := by
  unfold Input.parseStrict7
  exact SwapCpiFree.bind (sw_parse7 input) fun _ => SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.requireNonDup _ _) fun _ =>
    SwapCpiFree.pure _

private theorem sw_writeInsPoolPdaSeeds (sbuf mktKeyPtr cooldownPtr : Ptr) (bump : UInt8) (tag : UInt64) :
    SwapCpiFree (writeInsPoolPdaSeeds sbuf mktKeyPtr cooldownPtr bump tag) := by
  unfold writeInsPoolPdaSeeds
  exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.pure _

private theorem sw_writeInsPoolPdaSeeds5 (sbuf mktKeyPtr cooldownPtr delayPtr : Ptr) (bump : UInt8)
    (tag : UInt64) :
    SwapCpiFree (writeInsPoolPdaSeeds5 sbuf mktKeyPtr cooldownPtr delayPtr bump tag) := by
  unfold writeInsPoolPdaSeeds5
  exact SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.storeU64 _ _ _

private theorem sw_writeInsPoolPdaSeedsD (sbuf mktKeyPtr cooldownPtr delayPtr : Ptr) (bump : UInt8)
    (tag : UInt64) :
    SwapCpiFree (writeInsPoolPdaSeedsD sbuf mktKeyPtr cooldownPtr delayPtr bump tag) := by
  unfold writeInsPoolPdaSeedsD
  exact SwapCpiFree.bind (SwapCpiFree.loadU64 _ _) fun _ =>
    SwapCpiFree.cond _ (fun _ => SwapCpiFree.bind (sw_writeInsPoolPdaSeeds _ _ _ _ _) fun _ =>
      SwapCpiFree.pure _)
      (fun _ => sw_writeInsPoolPdaSeeds5 _ _ _ _ _ _)

private theorem checkSystemProg_key_eq {a : AccountView} {s : SvmState}
    (h : checkSystemProg a s = .ok () s) :
    memReadPubkey s.mem (AccountView.keyPtr a) = systemProgId := by
  unfold checkSystemProg at h
  obtain ⟨w0, h0, h⟩ := ro_peel (ro_loadU64 _ _) h
  obtain ⟨w1, h1, h⟩ := ro_peel (ro_loadU64 _ _) h
  obtain ⟨w2, h2, h⟩ := ro_peel (ro_loadU64 _ _) h
  obtain ⟨w3, h3, hReq⟩ := ro_peel (ro_loadU64 _ _) h
  have hw0 : w0 = memReadU64 s.mem (AccountView.keyPtr a) := by
    have := (SvmStep.ok.inj h0).1.symm
    rw [this, UInt64.add_zero, memReadU64_eq_readU64]
  have hw1 : w1 = memReadU64 s.mem (AccountView.keyPtr a + 8) := by
    rw [← (SvmStep.ok.inj h1).1, memReadU64_eq_readU64]
  have hw2 : w2 = memReadU64 s.mem (AccountView.keyPtr a + 16) := by
    rw [← (SvmStep.ok.inj h2).1, memReadU64_eq_readU64]
  have hw3 : w3 = memReadU64 s.mem (AccountView.keyPtr a + 24) := by
    rw [← (SvmStep.ok.inj h3).1, memReadU64_eq_readU64]
  have hOr0 : (w0 ||| w1 ||| w2 ||| w3) = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : ((w0 ||| w1 ||| w2 ||| w3) == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  have hZ : w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
    have hOr (x y : UInt64) (hxy : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
      have hBV : x.toBitVec ||| y.toBitVec = 0 := congrArg UInt64.toBitVec hxy
      constructor
      · apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i
        have hi := congrArg (fun b => b.getLsbD i) hBV
        simp at hi
        simp [hi.1]
      · apply UInt64.eq_of_toBitVec_eq
        apply BitVec.eq_of_getLsbD_eq
        intro i
        have hi := congrArg (fun b => b.getLsbD i) hBV
        simp at hi
        simp [hi.2]
    obtain ⟨h012, hz3⟩ := hOr _ _ hOr0
    obtain ⟨h01, hz2⟩ := hOr _ _ h012
    obtain ⟨hz0, hz1⟩ := hOr _ _ h01
    exact ⟨hz0, hz1, hz2, hz3⟩
  unfold memReadPubkey systemProgId Pubkey.zero
  rw [← hw0, ← hw1, ← hw2, ← hw3, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2]

private theorem sw_systemTransfer_back {pid core : Pubkey}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    {sysProg fromAcc toAcc : AccountView} {lamports : UInt64} {s tL : SvmState}
    (hDefCpi : s.cpiHandler = defaultCpiHandler) (hDefLink : s.linkedCalleeProgs = [])
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpLo : 200 ≤ s.stackSp.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hSysKey : memReadPubkey s.mem (AccountView.keyPtr sysProg) = systemProgId)
    (hRunL : systemTransfer sysProg fromAcc toAcc lamports
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s) = .ok () tL) :
    ∃ tD, systemTransfer sysProg fromAcc toAcc lamports s = .ok () tD ∧
      tL = swapCpi (realCoreCpi pid core) [pubkeyToBytes core] tD := by
  unfold systemTransfer at hRunL ⊢
  obtain ⟨buf, s1L, hAlL, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s1D, hAlD, hEq1⟩ := sw_ok_back (SwapCpiFree.stackAlloc 200) hAlL
  rw [hEq1] at hRunL
  obtain ⟨_, s2L, h2L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s2D, h2D, hEq2⟩ := sw_ok_back (SwapCpiFree.storeU32 _ _ _) h2L
  rw [hEq2] at hRunL
  obtain ⟨_, s3L, h3L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s3D, h3D, hEq3⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) h3L
  rw [hEq3] at hRunL
  obtain ⟨_, s4L, h4L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s4D, h4D, hEq4⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) h4L
  rw [hEq4] at hRunL
  obtain ⟨_, s5L, h5L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s5D, h5D, hEq5⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) h5L
  rw [hEq5] at hRunL
  obtain ⟨_, s6L, h6L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s6D, h6D, hEq6⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) h6L
  rw [hEq6] at hRunL
  obtain ⟨_, s7L, h7L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s7D, h7D, hEq7⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) h7L
  rw [hEq7] at hRunL
  obtain ⟨_, s8L, h8L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s8D, h8D, hEq8⟩ := sw_ok_back (SwapCpiFree.writeInstruction _ _ _ _ _ _) h8L
  rw [hEq8] at hRunL
  obtain ⟨rc, s9L, hInvL, hReqL⟩ := (bind_ok_iff ..).mp hRunL
  have hAl200 : ((200 : UInt64) + 7 &&& 18446744073709551608) = 200 := by decide
  obtain ⟨hBufEq, hs1Eq⟩ := SvmStep.ok.inj hAlD
  rw [hAl200] at hBufEq hs1Eq
  have hBufNat : buf.toNat = s.stackSp.toNat - 200 := by
    rw [← hBufEq]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (200 : UInt64).toNat = 200 := rfl
      omega))
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 200) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hA40 := hBufAdd 40 (by decide)
  have hA72 := hBufAdd 72 (by decide)
  have hA184 := hBufAdd 184 (by decide)
  have hA40_16 : (buf + 40 + 16).toNat = buf.toNat + 56 := by
    have : (40 : UInt64).toNat = 40 := rfl
    have : (16 : UInt64).toNat = 16 := rfl
    rw [u64_add_toNat_noWrap (by omega), hA40]
    omega
  have hA72_56 : (buf + 72 + 56).toNat = buf.toNat + 128 := by
    have : (72 : UInt64).toNat = 72 := rfl
    have : (56 : UInt64).toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), hA72]
    omega
  have hA184_4 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    have : (184 : UInt64).toNat = 184 := rfl
    have : (4 : UInt64).toNat = 4 := rfl
    rw [u64_add_toNat_noWrap (by omega), hA184]
    omega
  have hM1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s s1D := by
    rw [← hs1Eq]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s1D s2D := by
    have : (184 : UInt64).toNat = 184 := rfl
    exact moi_storeU32_span h2D (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s2D s3D :=
    moi_storeU64_span h3D (by omega) fun x _ hx2 => by omega
  have hM4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s3D s4D :=
    moi_stackWrite (by
      have : (40 : UInt64).toNat = 40 := rfl
      omega) (moi_writeMeta h4D (by
      have : (40 : UInt64).toNat = 40 := rfl
      omega))
  have hM5 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s4D s5D :=
    moi_stackWrite (by omega) (moi_writeMeta h5D (by omega))
  have hM6 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s5D s6D :=
    moi_stackWrite (by
      have : (72 : UInt64).toNat = 72 := rfl
      omega) (moi_writeAccountInfo h6D (by
      have : (72 : UInt64).toNat = 72 := rfl
      omega))
  have hM7 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s6D s7D :=
    moi_stackWrite (by omega) (moi_writeAccountInfo h7D (by omega))
  obtain ⟨hM8', hBufPk⟩ := moi_writeInstruction h8D (by omega)
  have hM08 := moi_trans hM1 (moi_trans hM2 (moi_trans hM3 (moi_trans hM4
    (moi_trans hM5 (moi_trans hM6 (moi_trans hM7 (moi_stackWrite (by omega) hM8')))))))
  have hSys8 : memReadPubkey s8D.mem (memReadU64 s8D.mem buf) = systemProgId := by
    rw [hBufPk]
    refine (memReadPubkey_eq_of_mem_bytes (s1 := s8D) (s2 := s) fun k hk => ?_).trans hSysKey
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA := u64_add_toNat_noWrap (a := AccountView.keyPtr sysProg) (b := UInt64.ofNat k) (by omega)
    exact hM08.memOut _ (by omega)
  have hInvEq := sysInvokeSignedC_realCore_sysProg hCoreSys hPidSys
    (hM08.cpi.trans hDefCpi) (hM08.direct.trans hDefLink) hSys8
      (infosPtr := buf + 72) (infosLen := 2) (seedsPtr := 0) (seedsLen := 0)
  rw [hInvL] at hInvEq
  cases hInvD : sysInvokeSignedC buf (buf + 72) 2 0 0 s8D with
  | err _ _ =>
    rw [hInvD] at hInvEq
    cases hInvEq
  | ok rc' s9D =>
    rw [hInvD] at hInvEq
    obtain ⟨hRcEq, hEq9⟩ := SvmStep.ok.inj hInvEq
    subst hRcEq
    rw [hEq9] at hReqL
    obtain ⟨tD, hReqD, hEqT⟩ := sw_ok_back (SwapCpiFree.require _ _) hReqL
    refine ⟨tD, ?_, hEqT⟩
    exact (bind_ok_iff ..).mpr ⟨buf, s1D, hAlD,
      (bind_ok_iff ..).mpr ⟨(), s2D, h2D,
      (bind_ok_iff ..).mpr ⟨(), s3D, h3D,
      (bind_ok_iff ..).mpr ⟨(), s4D, h4D,
      (bind_ok_iff ..).mpr ⟨(), s5D, h5D,
      (bind_ok_iff ..).mpr ⟨(), s6D, h6D,
      (bind_ok_iff ..).mpr ⟨(), s7D, h7D,
      (bind_ok_iff ..).mpr ⟨(), s8D, h8D,
      (bind_ok_iff ..).mpr ⟨rc, s9D, hInvD, hReqD⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem sw_allocAssign_suffix_back {pid core : Pubkey}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    {sysProg pool : AccountView} {buf seedsOff dataLen mkPtr cdPtr delayPtr tag : UInt64}
    {bump : UInt8} {sInit s4 tL : SvmState}
    (hBufHi : buf.toNat + seedsOff.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hSeedsGe : 112 ≤ seedsOff.toNat)
    (hDefCpi : sInit.cpiHandler = defaultCpiHandler) (hDefLink : sInit.linkedCalleeProgs = [])
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hSysKey : memReadPubkey sInit.mem (AccountView.keyPtr sysProg) = systemProgId)
    (hM04 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sInit s4)
    (hRunL : (do
        writeMeta (buf + 40) pool 1 1
        writeAccountInfo (buf + 56) pool
        writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 (buf + 112) dataLen
        writeInsPoolPdaSeedsD (buf + seedsOff) mkPtr cdPtr delayPtr bump tag
        let rc ← sysInvokeSignedC buf (buf + 56) 1 (buf + seedsOff + 80) 1
        SolanaM.require (rc == 0) rc)
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s4) = .ok () tL) :
    ∃ tD, (do
        writeMeta (buf + 40) pool 1 1
        writeAccountInfo (buf + 56) pool
        writeInstruction buf (AccountView.keyPtr sysProg) (buf + 40) 1 (buf + 112) dataLen
        writeInsPoolPdaSeedsD (buf + seedsOff) mkPtr cdPtr delayPtr bump tag
        let rc ← sysInvokeSignedC buf (buf + 56) 1 (buf + seedsOff + 80) 1
        SolanaM.require (rc == 0) rc) s4 = .ok () tD ∧
      tL = swapCpi (realCoreCpi pid core) [pubkeyToBytes core] tD := by
  obtain ⟨_, s5L, h5L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s5D, h5D, hEq5⟩ := sw_ok_back (SwapCpiFree.writeMeta _ _ _ _) h5L
  rw [hEq5] at hRunL
  obtain ⟨_, s6L, h6L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s6D, h6D, hEq6⟩ := sw_ok_back (SwapCpiFree.writeAccountInfo _ _) h6L
  rw [hEq6] at hRunL
  obtain ⟨_, s7L, h7L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s7D, h7D, hEq7⟩ := sw_ok_back (SwapCpiFree.writeInstruction _ _ _ _ _ _) h7L
  rw [hEq7] at hRunL
  obtain ⟨_, s8L, h8L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s8D, h8D, hEq8⟩ := sw_ok_back (sw_writeInsPoolPdaSeedsD _ _ _ _ _ _) h8L
  rw [hEq8] at hRunL
  obtain ⟨rc, s9L, hInvL, hReqL⟩ := (bind_ok_iff ..).mp hRunL
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h56n : (56 : UInt64).toNat = 56 := rfl
  have hA40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have hA56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by omega)
  have hASd : (buf + seedsOff).toNat = buf.toNat + seedsOff.toNat := u64_add_toNat_noWrap (by omega)
  have hM5' := moi_writeMeta h5D (by omega)
  have hM6' := moi_writeAccountInfo h6D (by omega)
  obtain ⟨hM7', hBufPk7⟩ := moi_writeInstruction h7D (by omega)
  have hM8' := moi_writeInsPoolPdaSeedsD h8D (by omega)
  have hM08 := moi_trans hM04 (moi_trans (moi_stackWrite (by omega) hM5')
    (moi_trans (moi_stackWrite (by omega) hM6')
      (moi_trans (moi_stackWrite (by omega) hM7') (moi_stackWrite (by omega) hM8'))))
  have hBufPk8 : memReadU64 s8D.mem buf = AccountView.keyPtr sysProg := by
    rw [← hBufPk7, memReadU64_eq_readU64 (s := s8D), memReadU64_eq_readU64 (s := s7D)]
    refine readU64_eq_of_mem_eq fun k hk => ?_
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA := u64_add_toNat_noWrap (a := buf) (b := UInt64.ofNat k) (by omega)
    exact hM8'.memOut _ (by omega)
  have hSys8 : memReadPubkey s8D.mem (memReadU64 s8D.mem buf) = systemProgId := by
    rw [hBufPk8]
    refine (memReadPubkey_eq_of_mem_bytes (s1 := s8D) (s2 := sInit) fun k hk => ?_).trans hSysKey
    have hKNat : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hA := u64_add_toNat_noWrap (a := AccountView.keyPtr sysProg) (b := UInt64.ofNat k) (by omega)
    exact hM08.memOut _ (by omega)
  have hInvEq := sysInvokeSignedC_realCore_sysProg hCoreSys hPidSys
    (hM08.cpi.trans hDefCpi) (hM08.direct.trans hDefLink) hSys8
      (infosPtr := buf + 56) (infosLen := 1) (seedsPtr := buf + seedsOff + 80) (seedsLen := 1)
  rw [hInvL] at hInvEq
  cases hInvD : sysInvokeSignedC buf (buf + 56) 1 (buf + seedsOff + 80) 1 s8D with
  | err _ _ =>
    rw [hInvD] at hInvEq
    cases hInvEq
  | ok rc' s9D =>
    rw [hInvD] at hInvEq
    obtain ⟨hRcEq, hEq9⟩ := SvmStep.ok.inj hInvEq
    subst hRcEq
    rw [hEq9] at hReqL
    obtain ⟨tD, hReqD, hEqT⟩ := sw_ok_back (SwapCpiFree.require _ _) hReqL
    refine ⟨tD, ?_, hEqT⟩
    exact (bind_ok_iff ..).mpr ⟨(), s5D, h5D,
      (bind_ok_iff ..).mpr ⟨(), s6D, h6D,
      (bind_ok_iff ..).mpr ⟨(), s7D, h7D,
      (bind_ok_iff ..).mpr ⟨(), s8D, h8D,
      (bind_ok_iff ..).mpr ⟨rc, s9D, hInvD, hReqD⟩⟩⟩⟩⟩

private theorem alloc_prefix_moi {s s1 s2 s3 s4 : SvmState} {buf delay space : UInt64}
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpLo : 312 ≤ s.stackSp.toNat)
    (hAl : stackAlloc 312 s = .ok buf s1)
    (h2 : storeU64 (buf + 304) 0 delay s1 = .ok () s2)
    (h3 : storeU32 (buf + 112) 0 8 s2 = .ok () s3)
    (h4 : storeU64 (buf + 112) 4 space s3 = .ok () s4) :
    buf.toNat = s.stackSp.toNat - 312 ∧ s4.stackSp = s.stackSp - 312 ∧
      MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s s4 := by
  have hAl312 : ((312 : UInt64) + 7 &&& 18446744073709551608) = 312 := by decide
  obtain ⟨hBufEq, hs1Eq⟩ := SvmStep.ok.inj hAl
  rw [hAl312] at hBufEq hs1Eq
  have hBufNat : buf.toNat = s.stackSp.toNat - 312 := by
    rw [← hBufEq]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (312 : UInt64).toNat = 312 := rfl
      omega))
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 312) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hM1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s s1 := by
    rw [← hs1Eq]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s1 s2 := by
    have hA := hBufAdd 304 (by decide)
    have : (304 : UInt64).toNat = 304 := rfl
    exact moi_storeU64_span h2 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s2 s3 := by
    have hA := hBufAdd 112 (by decide)
    have : (112 : UInt64).toNat = 112 := rfl
    exact moi_storeU32_span h3 (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s3 s4 := by
    have h116 : (112 : UInt64) + 4 = 116 := by decide
    have hA := hBufAdd 116 (by decide)
    have : (116 : UInt64).toNat = 116 := rfl
    exact moi_storeU64_span h4 (by
      rw [UInt64.add_assoc, h116]
      omega) fun x _ hx2 => by
      rw [UInt64.add_assoc, h116] at hx2
      omega
  have hSp4 : s4.stackSp = s.stackSp - 312 := by
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h2
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h3
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h4
    rw [← hs1Eq]
    rfl
  exact ⟨hBufNat, hSp4, moi_trans hM1 (moi_trans hM2 (moi_trans hM3 hM4))⟩

private theorem sw_alloc_back {pid core : Pubkey}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    {sysProg pool : AccountView} {space mkPtr cdPtr delay tag : UInt64} {bump : UInt8}
    {s tL : SvmState}
    (hDefCpi : s.cpiHandler = defaultCpiHandler) (hDefLink : s.linkedCalleeProgs = [])
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpLo : 312 ≤ s.stackSp.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hSysKey : memReadPubkey s.mem (AccountView.keyPtr sysProg) = systemProgId)
    (hRunL : systemAllocateInsPoolSigned sysProg pool space mkPtr cdPtr delay bump tag
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s) = .ok () tL) :
    ∃ tD, systemAllocateInsPoolSigned sysProg pool space mkPtr cdPtr delay bump tag s = .ok () tD ∧
      tL = swapCpi (realCoreCpi pid core) [pubkeyToBytes core] tD := by
  unfold systemAllocateInsPoolSigned at hRunL ⊢
  obtain ⟨buf, s1L, hAlL, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s1D, hAlD, hEq1⟩ := sw_ok_back (SwapCpiFree.stackAlloc 312) hAlL
  rw [hEq1] at hRunL
  obtain ⟨_, s2L, h2L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s2D, h2D, hEq2⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) h2L
  rw [hEq2] at hRunL
  obtain ⟨_, s3L, h3L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s3D, h3D, hEq3⟩ := sw_ok_back (SwapCpiFree.storeU32 _ _ _) h3L
  rw [hEq3] at hRunL
  obtain ⟨_, s4L, h4L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s4D, h4D, hEq4⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) h4L
  rw [hEq4] at hRunL
  obtain ⟨hBufNat, _, hM04⟩ := alloc_prefix_moi hSpHi hSpLo hAlD h2D h3D h4D
  obtain ⟨tD, hSufD, hEqT⟩ := sw_allocAssign_suffix_back hCoreSys hPidSys (seedsOff := 128)
    (by
      have : (128 : UInt64).toNat = 128 := rfl
      omega)
    (by decide) hDefCpi hDefLink hSysLo hSysNW hSysKey hM04 hRunL
  refine ⟨tD, ?_, hEqT⟩
  exact (bind_ok_iff ..).mpr ⟨buf, s1D, hAlD,
    (bind_ok_iff ..).mpr ⟨(), s2D, h2D,
    (bind_ok_iff ..).mpr ⟨(), s3D, h3D,
    (bind_ok_iff ..).mpr ⟨(), s4D, h4D, hSufD⟩⟩⟩⟩

private theorem sw_assign_back {pid core : Pubkey}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    {sysProg pool : AccountView} {newOwnPtr mkPtr cdPtr delay tag : UInt64} {bump : UInt8}
    {s tL : SvmState}
    (hDefCpi : s.cpiHandler = defaultCpiHandler) (hDefLink : s.linkedCalleeProgs = [])
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpLo : 336 ≤ s.stackSp.toNat)
    (hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sysProg).toNat)
    (hSysNW : (AccountView.keyPtr sysProg).toNat + 32 ≤ 2 ^ 64)
    (hSysKey : memReadPubkey s.mem (AccountView.keyPtr sysProg) = systemProgId)
    (hRunL : systemAssignInsPoolSigned sysProg pool newOwnPtr mkPtr cdPtr delay bump tag
      (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s) = .ok () tL) :
    ∃ tD, systemAssignInsPoolSigned sysProg pool newOwnPtr mkPtr cdPtr delay bump tag s = .ok () tD ∧
      tL = swapCpi (realCoreCpi pid core) [pubkeyToBytes core] tD := by
  unfold systemAssignInsPoolSigned at hRunL ⊢
  obtain ⟨buf, s1L, hAlL, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s1D, hAlD, hEq1⟩ := sw_ok_back (SwapCpiFree.stackAlloc 336) hAlL
  rw [hEq1] at hRunL
  obtain ⟨_, s2L, h2L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s2D, h2D, hEq2⟩ := sw_ok_back (SwapCpiFree.storeU64 _ _ _) h2L
  rw [hEq2] at hRunL
  obtain ⟨_, s3L, h3L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s3D, h3D, hEq3⟩ := sw_ok_back (SwapCpiFree.storeU32 _ _ _) h3L
  rw [hEq3] at hRunL
  obtain ⟨_, s4L, h4L, hRunL⟩ := (bind_ok_iff ..).mp hRunL
  obtain ⟨s4D, h4D, hEq4⟩ := sw_ok_back (SwapCpiFree.pubkeyCopy _ _) h4L
  rw [hEq4] at hRunL
  have hAl336 : ((336 : UInt64) + 7 &&& 18446744073709551608) = 336 := by decide
  obtain ⟨hBufEq, hs1Eq⟩ := SvmStep.ok.inj hAlD
  rw [hAl336] at hBufEq hs1Eq
  have hBufNat : buf.toNat = s.stackSp.toNat - 336 := by
    rw [← hBufEq]
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (336 : UInt64).toNat = 336 := rfl
      omega))
  have hLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hBufAdd (k : UInt64) (hk : k.toNat ≤ 336) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hM1 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s s1D := by
    rw [← hs1Eq]
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM2 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s1D s2D := by
    have hA := hBufAdd 328 (by decide)
    have : (328 : UInt64).toNat = 328 := rfl
    exact moi_storeU64_span h2D (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM3 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s2D s3D := by
    have hA := hBufAdd 112 (by decide)
    have : (112 : UInt64).toNat = 112 := rfl
    exact moi_storeU32_span h3D (by
      rw [UInt64.add_zero]
      omega) fun x _ hx2 => by
      rw [UInt64.add_zero] at hx2
      omega
  have hM4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) s3D s4D := by
    have h116 : (112 : UInt64) + 4 = 116 := by decide
    have hA := hBufAdd 116 (by decide)
    have : (116 : UInt64).toNat = 116 := rfl
    exact moi_pubkeyCopy h4D (by
      rw [UInt64.add_assoc, h116]
      omega) fun x _ hx2 => by
      rw [UInt64.add_assoc, h116] at hx2
      omega
  have hM04 := moi_trans hM1 (moi_trans hM2 (moi_trans hM3 hM4))
  obtain ⟨tD, hSufD, hEqT⟩ := sw_allocAssign_suffix_back hCoreSys hPidSys (seedsOff := 152)
    (by
      have : (152 : UInt64).toNat = 152 := rfl
      omega)
    (by decide) hDefCpi hDefLink hSysLo hSysNW hSysKey hM04 hRunL
  refine ⟨tD, ?_, hEqT⟩
  exact (bind_ok_iff ..).mpr ⟨buf, s1D, hAlD,
    (bind_ok_iff ..).mpr ⟨(), s2D, h2D,
    (bind_ok_iff ..).mpr ⟨(), s3D, h3D,
    (bind_ok_iff ..).mpr ⟨(), s4D, h4D, hSufD⟩⟩⟩⟩

private theorem op0_alloc_pres_sys {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (h7 : 7 ≤ ms.length)
    {sTop sAlloc : SvmState} {mkPtr cdPtr delay tag : UInt64} {bump : UInt8}
    (hDir : sTop.linkedCalleeProgs = []) (hCpi : sTop.cpiHandler = defaultCpiHandler)
    (hSpHi : sTop.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSpLo : STACK_MEM_HI.toNat - 200 ≤ sTop.stackSp.toNat)
    (hSys : memReadPubkey sTop.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero)
    (hAlloc : systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
      mkPtr cdPtr delay bump tag sTop = .ok () sAlloc) :
    sAlloc.linkedCalleeProgs = [] ∧ sAlloc.cpiHandler = defaultCpiHandler ∧
    sAlloc.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 600 ≤ sAlloc.stackSp.toNat ∧
    memReadPubkey sAlloc.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = Pubkey.zero := by
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  unfold systemAllocateInsPoolSigned at hAlloc
  obtain ⟨buf, s1, hAl, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s2, h2, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s3, h3, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s4, h4, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s5, h5, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s6, h6, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s7, h7s, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨_, s8, h8s, hAlloc⟩ := (bind_ok_iff ..).mp hAlloc
  obtain ⟨rc, sInv, hInv, hReq⟩ := (bind_ok_iff ..).mp hAlloc
  rw [ro_require _ _ _ _ _ hReq]
  have hRc0 : rc = 0 := by
    unfold SolanaM.require at hReq
    cases hEq : (rc == 0) with
    | false =>
      rw [hEq] at hReq
      cases hReq
    | true => exact beq_iff_eq.mp hEq
  subst hRc0
  obtain ⟨hBufNat, hSp4, hM04⟩ := alloc_prefix_moi hSpHi (by omega) hAl h2 h3 h4
  have hSuf := allocAssign_suffix_preserves S h7 (seedsOff := 128)
    (by
      have : (128 : UInt64).toNat = 128 := rfl
      omega)
    (by decide) hDir hCpi hSys hM04 h5 h6 h7s h8s hInv
  have hSub312 : (sTop.stackSp - 312).toNat = sTop.stackSp.toNat - 312 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (312 : UInt64).toNat = 312 := rfl
      omega))
  exact ⟨hSuf.1, hSuf.2.1,
    by
      rw [hSuf.2.2.1, hSp4, hSub312]
      omega,
    by
      rw [hSuf.2.2.1, hSp4, hSub312]
      omega,
    hSuf.2.2.2.1⟩

private theorem op0_tail_sw (pData percProgKey dexKey mktKey qmKey : Ptr) (bump poolKind : UInt8)
    (cooldownSlots withdrawDelaySlots marketId : UInt64) :
    SwapCpiFree (do
      zeroWords pData 0 (InsPoolOff.size >>> 3)
      storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
      storeU8 pData InsPoolOff.bump bump
      storeU8 pData InsPoolOff.poolKind poolKind
      storeU64 pData InsPoolOff.cooldownSlots cooldownSlots
      storeU64 pData InsPoolOff.totalShares 0
      storeU64 pData InsPoolOff.withdrawDelaySlots withdrawDelaySlots
      storeU64 pData InsPoolOff.marketId marketId
      pubkeyCopy (pData + InsPoolOff.percolatorProg) percProgKey
      pubkeyCopy (pData + InsPoolOff.dex) dexKey
      pubkeyCopy (pData + InsPoolOff.market) mktKey
      pubkeyCopy (pData + InsPoolOff.quoteMint) qmKey
      log64 EVT_INS_INIT cooldownSlots bump.toUInt64 withdrawDelaySlots 0) :=
  SwapCpiFree.bind (SwapCpiFree.zeroWords _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU32 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU8 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.storeU64 _ _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ =>
    SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ => SwapCpiFree.bind (SwapCpiFree.pubkeyCopy _ _) fun _ =>
    sw_log64_pub _ _ _ _ _

/-- Linked `Op 0 InitPool` under `realCoreCpi pid core` + `[pubkeyToBytes core]` agrees
    identically with direct `runIns` (`defaultCpiHandler`, `linked = []`). -/
theorem op0_linked_eq_direct {c : Chain} {pid core : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (hCoreSys : core ≠ systemProgId) (hPidSys : pid ≠ systemProgId)
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 0)
    (hOkL : insCpiOkL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core] = true) :
    insOk c pid ms sg ix = true ∧
      (runInsCpiL c pid ms sg ix (realCoreCpi pid core) [pubkeyToBytes core]).accts =
        (runIns c pid ms sg ix).accts := by
  let s0 := serializeTx c ms sg ix pid
  let sL := swapCpi (realCoreCpi pid core) [pubkeyToBytes core] s0
  have hsLDef : { serializeTxWithCpi c ms sg ix pid (realCoreCpi pid core) with
      linkedCalleeProgs := [pubkeyToBytes core] } = sL := rfl
  have hDispL : ∃ sPostL, InsuranceModule.dispatch ACC_MEM_LO sL = .ok () sPostL := by
    unfold insCpiOkL Contract.succeeded at hOkL
    rw [hsLDef] at hOkL
    cases hD : InsuranceModule.dispatch ACC_MEM_LO sL with
    | err _ _ =>
      rw [hD] at hOkL
      cases hOkL
    | ok _ sPostL => exact ⟨sPostL, rfl⟩
  obtain ⟨sPostL, hDispL⟩ := hDispL
  have hv := S.bounds.valid_input pid
  have hParseIx := hv.parseIxOnly_valid
  have hOp0Rd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 0 s0 := by
    have hByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
      have hB := S.ixByte 0 hIx
      have h0 : (serializeTx c ms sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
        simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
          UInt64.toNat_zero] using hB
      exact h0.trans hOp
    show SvmStep.ok (s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s0 =
      .ok 0 s0
    rw [hByte]
  have hInitL : handleInitPool ACC_MEM_LO sL = .ok () sPostL := by
    unfold InsuranceModule.dispatch at hDispL
    obtain ⟨ixRes, hIxD, hDispL⟩ := sw_ro_peel (ro_parseIxOnly _) (SwapCpiFree.parseIxOnly _) hDispL
    have hIxEq := (SvmStep.ok.inj (hIxD.symm.trans hParseIx)).1
    subst hIxEq
    obtain ⟨_, _, hDispL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hDispL
    obtain ⟨opV, hOpD, hDispL⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hDispL
    have hOpEq := (SvmStep.ok.inj (hOpD.symm.trans hOp0Rd)).1
    subst hOpEq
    exact hDispL
  -- Peel `parseStrict7` on `s0`
  unfold handleInitPool at hInitL
  obtain ⟨⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ixV, progId⟩, hP7, hBodyL⟩ :=
    sw_ro_peel (ro_parseStrict7 _ _) (sw_parseStrict7 _ _) hInitL
  have h7 : 7 ≤ ms.length := by
    unfold Input.parseStrict7 Input.parse7 Input.numAccounts at hP7
    obtain ⟨_, sP7, hP7a, _⟩ := (bind_ok_iff ..).mp hP7
    obtain ⟨n, hN, hP7a⟩ := ro_peel (ro_rawLoadU64 _) hP7a
    obtain ⟨_, hReq, _⟩ := ro_peel (ro_require _ _) hP7a
    have hNEq : n = UInt64.ofNat ms.length := by
      have h1 : n = s0.readU64 ACC_MEM_LO := (SvmStep.ok.inj hN).1.symm
      rw [h1, hv.numAccsEq, txAccSpecs_length]
    have hGe7 : (7 : UInt64) ≤ n := by
      unfold SolanaM.require at hReq
      by_cases hB : n ≥ 7
      · exact hB
      · have hDec : decide (n ≥ 7) = false := decide_eq_false hB
        rw [hDec] at hReq
        cases hReq
    rw [hNEq] at hGe7
    have hLenLt : ms.length < 2 ^ 64 := by
      have h1 := hv.lenLt64
      rw [txAccSpecs_length] at h1
      exact h1
    have h7N : (7 : UInt64).toNat = 7 := rfl
    have hToN := UInt64.le_iff_toNat_le.mp hGe7
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLenLt, h7N] at hToN
    exact hToN
  have hSlots7 : pool = S.slots.slotPtr 0 ∧ payer = S.slots.slotPtr 1 ∧ sysProg = S.slots.slotPtr 6 := by
    unfold Input.parseStrict7 Input.parse7 Input.numAccounts at hP7
    obtain ⟨_, sP7, hP7a, hP7b⟩ := (bind_ok_iff ..).mp hP7
    have hsP7a := ro_bind (ro_rawLoadU64 _) (fun _ => ro_bind (ro_require _ _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_nextCursor _) fun _ =>
      ro_bind (ro_nextCursor _) fun _ => ro_bind (ro_skipAccounts _ _) fun _ =>
      ro_bind (ro_rawLoadU64 _) fun _ => ro_pure _) _ _ _ hP7a
    rw [hsP7a] at hP7a hP7b
    have hNum : rawLoadU64 ACC_MEM_LO s0 = .ok (UInt64.ofNat (txAccSpecs c ms sg).length) s0 := by
      show SvmStep.ok (s0.readU64 ACC_MEM_LO) s0 = _
      rw [hv.numAccsEq]
    rw [CheckedDispatch.bind_ok hNum] at hP7a
    dsimp only at hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_require _ _) hP7a
    have hNext (j : Nat) (hj : j + 1 < ms.length) :
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) s0 =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) s0 :=
      hv.nextCursor_at (by
        rw [txAccSpecs_length]
        omega)
    have hFirst : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 := by
      unfold Input.firstAccount accPtr accOffsetNat
      cases txAccSpecs c ms sg with
      | nil => exact (UInt64.add_zero _).symm
      | cons _ _ => exact (UInt64.add_zero _).symm
    rw [hFirst] at hP7a
    rw [CheckedDispatch.bind_ok (hNext 0 (by omega)),
      CheckedDispatch.bind_ok (hNext 1 (by omega)),
      CheckedDispatch.bind_ok (hNext 2 (by omega)),
      CheckedDispatch.bind_ok (hNext 3 (by omega)),
      CheckedDispatch.bind_ok (hNext 4 (by omega)),
      CheckedDispatch.bind_ok (hNext 5 (by omega))] at hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_nextCursor _) hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_skipAccounts _ _) hP7a
    obtain ⟨_, _, hP7a⟩ := ro_peel (ro_rawLoadU64 _) hP7a
    obtain ⟨hTupA, _⟩ := SvmStep.ok.inj hP7a
    subst hTupA
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨_, _, hP7b⟩ := ro_peel (ro_requireNonDup _ _) hP7b
    obtain ⟨hTup, _⟩ := SvmStep.ok.inj hP7b
    exact ⟨(congrArg Prod.fst hTup).symm, (congrArg (fun x => x.2.1) hTup).symm,
      (congrArg (fun x => x.2.2.2.2.2.2.1) hTup).symm⟩
  obtain ⟨rfl, rfl, rfl⟩ := hSlots7
  -- Peel all read-only validation checks up to `curLam` (capturing `checkSystemProg`!)
  obtain ⟨_, hR1, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b2, hR2, hBodyL⟩ := sw_ro_peel (ro_isSigner _) (SwapCpiFree.isSigner _) hBodyL
  obtain ⟨_, hR3, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b4, hR4, hBodyL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hBodyL
  obtain ⟨_, hR5, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b6, hR6, hBodyL⟩ := sw_ro_peel (ro_isWritable _) (SwapCpiFree.isWritable _) hBodyL
  obtain ⟨_, hR7, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨_, hSysChk, hBodyL⟩ := sw_ro_peel (ro_checkSystemProg _) (sw_checkSystemProg _) hBodyL
  have hSys0 : memReadPubkey s0.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = systemProgId :=
    checkSystemProg_key_eq hSysChk
  obtain ⟨b9, hR9, hBodyL⟩ := sw_ro_peel (ro_isSigner _) (SwapCpiFree.isSigner _) hBodyL
  obtain ⟨_, hR10, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨bump, hR11, hBodyL⟩ := sw_ro_peel (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hBodyL
  obtain ⟨cooldownSlots, hR12, hBodyL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hBodyL
  obtain ⟨rentLamports, hR13, hBodyL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hBodyL
  have hPeelIf : ∀ {α : Type} {P : Prop} [Decidable P] {m : SolanaM α} {d : α} {k : α → SolanaM Unit},
      ReadOnly m → SwapCpiFree m →
      (if P then (m >>= k) else (pure d >>= k)) sL = .ok () sPostL →
      ∃ v : α, (if P then m else pure d) s0 = .ok v s0 ∧ k v sL = .ok () sPostL := by
    intro α P _ m d k hRO hSw h
    by_cases hp : P
    · rw [ite_eq_left hp] at h
      obtain ⟨v, hv1, hk⟩ := sw_ro_peel hRO hSw h
      refine ⟨v, ?_, hk⟩
      rw [ite_eq_left hp]
      exact hv1
    · rw [ite_eq_right hp] at h
      obtain ⟨v, hv1, hk⟩ := sw_ro_peel (ro_pure _) (SwapCpiFree.pure _) h
      refine ⟨v, ?_, hk⟩
      rw [ite_eq_right hp]
      exact hv1
  obtain ⟨withdrawDelaySlots, hR14, hBodyL⟩ := hPeelIf (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hBodyL
  obtain ⟨poolKind, hR15, hBodyL⟩ := hPeelIf (ro_loadU8 _ _) (SwapCpiFree.loadU8 _ _) hBodyL
  obtain ⟨_, hR16, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨_, hR17, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨_, hR18, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨_, hR19, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b20, hR20, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR21, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨v22, hR22, hBodyL⟩ := sw_ro_peel (ro_dataLen _) (SwapCpiFree.dataLen _) hBodyL
  obtain ⟨_, hR23, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b24, hR24, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR25, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨v26, hR26, hBodyL⟩ := sw_ro_peel (ro_dataLen _) (SwapCpiFree.dataLen _) hBodyL
  obtain ⟨_, hR27, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨v28, hR28, hBodyL⟩ := sw_ro_peel (ro_loadU32 _ _) (SwapCpiFree.loadU32 _ _) hBodyL
  obtain ⟨_, hR29, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨marketId, hR30, hBodyL⟩ := sw_ro_peel (ro_loadU64 _ _) (SwapCpiFree.loadU64 _ _) hBodyL
  obtain ⟨b31, hR31, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR32, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b33, hR33, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR34, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b35, hR35, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR36, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨v37, hR37, hBodyL⟩ := sw_ro_peel (ro_dataLen _) (SwapCpiFree.dataLen _) hBodyL
  obtain ⟨_, hR38, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨v39, hR39, hBodyL⟩ := sw_ro_peel (ro_loadU32 _ _) (SwapCpiFree.loadU32 _ _) hBodyL
  obtain ⟨_, hR40, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨b41, hR41, hBodyL⟩ := sw_ro_peel (ro_pubkeyEq _ _) (SwapCpiFree.pubkeyEq _ _) hBodyL
  obtain ⟨_, hR42, hBodyL⟩ := sw_ro_peel (ro_require _ _) (SwapCpiFree.require _ _) hBodyL
  obtain ⟨curLam, hR43, hBodyL⟩ := sw_ro_peel (ro_lamports _) (SwapCpiFree.lamports _) hBodyL
  -- Common slot geometry facts
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
  have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
  have hLo6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).1
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  have hInf6 := (S.slots.slot_info (S.nonDup ⟨6, by omega⟩)).2.1
  dsimp only at hLo0 hLo1 hLo6 hInf0 hInf1 hInf6
  have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hSysKNW : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat = (S.slots.slotPtr 6).toNat + 8 :=
    u64_add_toNat_noWrap (by omega)
  have hSysLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (S.slots.slotPtr 6)).toNat := by omega
  have hSysNW : (AccountView.keyPtr (S.slots.slotPtr 6)).toNat + 32 ≤ 2 ^ 64 := by omega
  -- Step 1: optional `systemTransfer`
  dsimp only at hBodyL
  let postTopM : SolanaM Unit := do
    systemAllocateInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) InsPoolOff.size
      (AccountView.keyPtr mkt) (ixV.ptr + 2) withdrawDelaySlots bump (poolTag poolKind)
    systemAssignInsPoolSigned (S.slots.slotPtr 6) (S.slots.slotPtr 0) progId
      (AccountView.keyPtr mkt) (ixV.ptr + 2) withdrawDelaySlots bump (poolTag poolKind)
    let pData := AccountView.dataPtr (S.slots.slotPtr 0)
    zeroWords pData 0 (InsPoolOff.size >>> 3)
    storeU32 pData InsPoolOff.magic MAGIC_INS_POOL
    storeU8 pData InsPoolOff.bump bump
    storeU8 pData InsPoolOff.poolKind poolKind
    storeU64 pData InsPoolOff.cooldownSlots cooldownSlots
    storeU64 pData InsPoolOff.totalShares 0
    storeU64 pData InsPoolOff.withdrawDelaySlots withdrawDelaySlots
    storeU64 pData InsPoolOff.marketId marketId
    pubkeyCopy (pData + InsPoolOff.percolatorProg) (AccountView.keyPtr percProg)
    pubkeyCopy (pData + InsPoolOff.dex) (AccountView.keyPtr dex)
    pubkeyCopy (pData + InsPoolOff.market) (AccountView.keyPtr mkt)
    pubkeyCopy (pData + InsPoolOff.quoteMint) (AccountView.keyPtr quoteMint)
    log64 EVT_INS_INIT cooldownSlots bump.toUInt64 withdrawDelaySlots 0
  have hStep1 : ∃ sTopD,
      (if curLam < rentLamports then
        systemTransfer (S.slots.slotPtr 6) (S.slots.slotPtr 1) (S.slots.slotPtr 0)
          (rentLamports - curLam) s0 = .ok () sTopD
      else sTopD = s0) ∧
      sTopD.linkedCalleeProgs = [] ∧ sTopD.cpiHandler = defaultCpiHandler ∧
      sTopD.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 200 ≤ sTopD.stackSp.toNat ∧
      memReadPubkey sTopD.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = systemProgId ∧
      postTopM (swapCpi (realCoreCpi pid core) [pubkeyToBytes core] sTopD) = .ok () sPostL := by
    by_cases hLt : curLam < rentLamports
    · rw [ite_eq_left hLt] at hBodyL
      obtain ⟨_, sTopL, hTrL, hRestL⟩ := (bind_ok_iff ..).mp hBodyL
      obtain ⟨sTopD, hTrD, hEqTop⟩ := sw_systemTransfer_back hCoreSys hPidSys rfl rfl
        (Nat.le_refl _) (by
          show 200 ≤ STACK_MEM_HI.toNat
          omega) hSysLo hSysNW hSys0 hTrL
      rw [hEqTop] at hRestL
      have hDisj01 := TxCommitFrame.slotDisjoint
        (Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide))
        (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hP0L : (S.slots.slotPtr 0 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 0).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hP1L : (S.slots.slotPtr 1 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 1).toNat + 72 :=
        u64_add_toNat_noWrap (by omega)
      have hDisjLam : spansDisjoint (S.slots.slotPtr 1 + ABI.accLamportsOffset) 8
          (S.slots.slotPtr 0 + ABI.accLamportsOffset) 8 := by
        unfold spansDisjoint
        rcases hDisj01 with hL | hR
        · dsimp only at hL
          right
          omega
        · dsimp only at hR
          left
          omega
      have hDist : accKey s0 (S.slots.slotPtr 1) ≠ accKey s0 (S.slots.slotPtr 0) := by
        have hk1 : accKey s0 (S.slots.slotPtr 1) = (ms[1]'(by omega)).key := (S.facts 1 (by omega)).key
        have hk0 : accKey s0 (S.slots.slotPtr 0) = (ms[0]'(by omega)).key := (S.facts 0 (by omega)).key
        rw [hk1, hk0]
        intro hEq
        have hNd := S.keys
        cases hMs : ms with
        | nil =>
          rw [hMs] at h7
          simp at h7
        | cons m0 ms1 =>
          cases hMs1 : ms1 with
          | nil =>
            rw [hMs, hMs1] at h7
            simp at h7
          | cons m1 ms2 =>
            subst hMs hMs1
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hEq
            simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hNd
            exact hNd.1 (Or.inl hEq.symm)
      have hSub200 : (STACK_MEM_HI - 200).toNat = 0x300000000 - 200 := stackSub_toNat 200 (by decide)
      obtain ⟨hSpT, hHandT, _, _, _, _, _, _, _, _, _, hMemT, _⟩ :=
        systemTransfer_ok (defaultCpiHandler_satisfies_cpiPolicyAgave pid) rfl
          (by
            show (200 : UInt64).toNat ≤ STACK_MEM_HI.toNat
            have : (200 : UInt64).toNat = 200 := rfl
            omega)
          (Nat.le_refl _) hLo6 (by omega) hSys0 hLo1 (by omega) hLo0 (by omega)
          hDisjLam hDist hTrD
      have hDirT : sTopD.linkedCalleeProgs = [] := by
        unfold systemTransfer at hTrD
        obtain ⟨buf, u1, hu1, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u2, hu2, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u3, hu3, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u4, hu4, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u5, hu5, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u6, hu6, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u7, hu7, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨_, u8, hu8, hTrD⟩ := (bind_ok_iff ..).mp hTrD
        obtain ⟨rc, u9, hInv, hReq⟩ := (bind_ok_iff ..).mp hTrD
        rw [ro_require _ _ _ _ _ hReq]
        have hRc0 : rc = 0 := by
          unfold SolanaM.require at hReq
          cases hEq : (rc == 0) with
          | false =>
            rw [hEq] at hReq
            cases hReq
          | true => exact beq_iff_eq.mp hEq
        subst hRc0
        have hD1 := (SwapCpiFree.preserves_cfg (SwapCpiFree.stackAlloc 200) hu1).2
        have hD2 := (SwapCpiFree.preserves_cfg (SwapCpiFree.storeU32 _ _ _) hu2).2
        have hD3 := (SwapCpiFree.preserves_cfg (SwapCpiFree.storeU64 _ _ _) hu3).2
        have hD4 := (SwapCpiFree.preserves_cfg (SwapCpiFree.writeMeta _ _ _ _) hu4).2
        have hD5 := (SwapCpiFree.preserves_cfg (SwapCpiFree.writeMeta _ _ _ _) hu5).2
        have hD6 := (SwapCpiFree.preserves_cfg (SwapCpiFree.writeAccountInfo _ _) hu6).2
        have hD7 := (SwapCpiFree.preserves_cfg (SwapCpiFree.writeAccountInfo _ _) hu7).2
        have hD8 := (SwapCpiFree.preserves_cfg (SwapCpiFree.writeInstruction _ _ _ _ _ _) hu8).2
        have hD : u8.linkedCalleeProgs = [] := by
          rw [hD8, hD7, hD6, hD5, hD4, hD3, hD2, hD1]
          rfl
        exact (sysInvoke_mem_eq_of_prop_eq hD hInv (fun _ => False)
          (fun _ _ _ _ _ _ _ _ _ _ h => False.elim h)).1
      have hSysTop : memReadPubkey sTopD.mem (AccountView.keyPtr (S.slots.slotPtr 6)) = systemProgId := by
        rw [← hSys0]
        have hDisj60 := TxCommitFrame.slotDisjoint
          (Fin.ne_of_val_ne (show (6 : Nat) ≠ 0 by decide))
          (S.nonDup ⟨6, by omega⟩) (S.nonDup ⟨0, by omega⟩)
        have hDisj61 := TxCommitFrame.slotDisjoint
          (Fin.ne_of_val_ne (show (6 : Nat) ≠ 1 by decide))
          (S.nonDup ⟨6, by omega⟩) (S.nonDup ⟨1, by omega⟩)
        exact memReadPubkey_eq_of_mem_bytes (s1 := sTopD) (s2 := s0)
          (p := AccountView.keyPtr (S.slots.slotPtr 6)) fun k hk => by
            have hKNat : (UInt64.ofNat k).toNat = k := by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
            have hA := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 6))
              (b := UInt64.ofNat k) (by omega)
            refine hMemT _ ?_
            rintro (hStk | h1 | h0)
            · omega
            · unfold inSpan at h1
              rcases hDisj61 with hL | hR
              · dsimp only at hL
                omega
              · dsimp only at hR
                omega
            · unfold inSpan at h0
              rcases hDisj60 with hL | hR
              · dsimp only at hL
                omega
              · dsimp only at hR
                omega
      refine ⟨sTopD, ?_, hDirT, hHandT,
        by
          rw [hSpT, show s0.stackSp = STACK_MEM_HI from rfl, hSub200, hHiNat]
          omega,
        by
          rw [hSpT, show s0.stackSp = STACK_MEM_HI from rfl, hSub200, hHiNat]
          omega,
        hSysTop, hRestL⟩
      rw [ite_eq_left hLt]
      exact hTrD
    · rw [ite_eq_right hLt] at hBodyL
      refine ⟨s0, ?_, rfl, rfl, Nat.le_refl _, by
        show STACK_MEM_HI.toNat - 200 ≤ STACK_MEM_HI.toNat
        omega, hSys0, hBodyL⟩
      rw [ite_eq_right hLt]
  obtain ⟨sTopD, hTopD, hDirTop, hCpiTop, hSpTopHi, hSpTopLo, hSysTop, hAfterTopL⟩ := hStep1
  -- Step 2: `systemAllocateInsPoolSigned`
  obtain ⟨_, sAllocL, hAllocL, hAfterAllocL⟩ := (bind_ok_iff ..).mp hAfterTopL
  obtain ⟨sAllocD, hAllocD, hEqAlloc⟩ := sw_alloc_back hCoreSys hPidSys hCpiTop hDirTop
    hSpTopHi (by omega) hSysLo hSysNW hSysTop hAllocL
  rw [hEqAlloc] at hAfterAllocL
  obtain ⟨hDirAl, hCpiAl, hSpAlHi, hSpAlLo, hSysAl⟩ :=
    op0_alloc_pres_sys S h7 hDirTop hCpiTop hSpTopHi hSpTopLo hSysTop hAllocD
  -- Step 3: `systemAssignInsPoolSigned`
  obtain ⟨_, sAssignL, hAssignL, hTailL⟩ := (bind_ok_iff ..).mp hAfterAllocL
  obtain ⟨sAssignD, hAssignD, hEqAssign⟩ := sw_assign_back hCoreSys hPidSys hCpiAl hDirAl
    hSpAlHi (by omega) hSysLo hSysNW hSysAl hAssignL
  rw [hEqAssign] at hTailL
  -- Step 4: tail (`zeroWords` + stores + `pubkeyCopy` + `log64`)
  obtain ⟨sPostD, hTailD, hEqPost⟩ := sw_ok_back (op0_tail_sw _ _ _ _ _ _ _ _ _ _) hTailL
  -- Reconstruct `handleInitPool ACC_MEM_LO s0 = .ok () sPostD`
  have hAfterTopD : postTopM sTopD = .ok () sPostD :=
    (bind_ok_iff ..).mpr ⟨(), sAllocD, hAllocD,
      (bind_ok_iff ..).mpr ⟨(), sAssignD, hAssignD, hTailD⟩⟩
  have hBodyD : (if curLam < rentLamports then
      systemTransfer (S.slots.slotPtr 6) (S.slots.slotPtr 1) (S.slots.slotPtr 0)
        (rentLamports - curLam) >>= fun _ => postTopM
    else postTopM) s0 = .ok () sPostD := by
    by_cases hLt : curLam < rentLamports
    · rw [ite_eq_left hLt] at hTopD ⊢
      exact (bind_ok_iff ..).mpr ⟨(), sTopD, hTopD, hAfterTopD⟩
    · rw [ite_eq_right hLt] at hTopD ⊢
      subst hTopD
      exact hAfterTopD
  have hBindIf : ∀ {α : Type} {P : Prop} [Decidable P] {m : SolanaM α} {d v : α} {k : α → SolanaM Unit},
      (if P then m else pure d) s0 = .ok v s0 → k v s0 = .ok () sPostD →
      (if P then (m >>= k) else (pure d >>= k)) s0 = .ok () sPostD := by
    intro α P _ m d v k h1 h2
    by_cases hp : P
    · rw [ite_eq_left hp] at h1 ⊢
      exact (bind_ok_iff ..).mpr ⟨v, s0, h1, h2⟩
    · rw [ite_eq_right hp] at h1 ⊢
      exact (bind_ok_iff ..).mpr ⟨v, s0, h1, h2⟩
  have hInitD : handleInitPool ACC_MEM_LO s0 = .ok () sPostD := by
    unfold handleInitPool
    exact (bind_ok_iff ..).mpr ⟨_, s0, hP7,
      (bind_ok_iff ..).mpr ⟨(), s0, hR1,
      (bind_ok_iff ..).mpr ⟨b2, s0, hR2,
      (bind_ok_iff ..).mpr ⟨(), s0, hR3,
      (bind_ok_iff ..).mpr ⟨b4, s0, hR4,
      (bind_ok_iff ..).mpr ⟨(), s0, hR5,
      (bind_ok_iff ..).mpr ⟨b6, s0, hR6,
      (bind_ok_iff ..).mpr ⟨(), s0, hR7,
      (bind_ok_iff ..).mpr ⟨(), s0, hSysChk,
      (bind_ok_iff ..).mpr ⟨b9, s0, hR9,
      (bind_ok_iff ..).mpr ⟨(), s0, hR10,
      (bind_ok_iff ..).mpr ⟨bump, s0, hR11,
      (bind_ok_iff ..).mpr ⟨cooldownSlots, s0, hR12,
      (bind_ok_iff ..).mpr ⟨rentLamports, s0, hR13,
      hBindIf hR14 (hBindIf hR15 (
      (bind_ok_iff ..).mpr ⟨(), s0, hR16,
      (bind_ok_iff ..).mpr ⟨(), s0, hR17,
      (bind_ok_iff ..).mpr ⟨(), s0, hR18,
      (bind_ok_iff ..).mpr ⟨(), s0, hR19,
      (bind_ok_iff ..).mpr ⟨b20, s0, hR20,
      (bind_ok_iff ..).mpr ⟨(), s0, hR21,
      (bind_ok_iff ..).mpr ⟨v22, s0, hR22,
      (bind_ok_iff ..).mpr ⟨(), s0, hR23,
      (bind_ok_iff ..).mpr ⟨b24, s0, hR24,
      (bind_ok_iff ..).mpr ⟨(), s0, hR25,
      (bind_ok_iff ..).mpr ⟨v26, s0, hR26,
      (bind_ok_iff ..).mpr ⟨(), s0, hR27,
      (bind_ok_iff ..).mpr ⟨v28, s0, hR28,
      (bind_ok_iff ..).mpr ⟨(), s0, hR29,
      (bind_ok_iff ..).mpr ⟨marketId, s0, hR30,
      (bind_ok_iff ..).mpr ⟨b31, s0, hR31,
      (bind_ok_iff ..).mpr ⟨(), s0, hR32,
      (bind_ok_iff ..).mpr ⟨b33, s0, hR33,
      (bind_ok_iff ..).mpr ⟨(), s0, hR34,
      (bind_ok_iff ..).mpr ⟨b35, s0, hR35,
      (bind_ok_iff ..).mpr ⟨(), s0, hR36,
      (bind_ok_iff ..).mpr ⟨v37, s0, hR37,
      (bind_ok_iff ..).mpr ⟨(), s0, hR38,
      (bind_ok_iff ..).mpr ⟨v39, s0, hR39,
      (bind_ok_iff ..).mpr ⟨(), s0, hR40,
      (bind_ok_iff ..).mpr ⟨b41, s0, hR41,
      (bind_ok_iff ..).mpr ⟨(), s0, hR42,
      (bind_ok_iff ..).mpr ⟨curLam, s0, hR43, hBodyD⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hDispD : InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPostD := by
    unfold InsuranceModule.dispatch
    have hIxLt : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := decide_eq_true (UInt64.le_iff_toNat_le.mpr (by
      have : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt]
      omega))
    exact (bind_ok_iff ..).mpr ⟨_, s0, hParseIx,
      (bind_ok_iff ..).mpr ⟨(), s0, by
        unfold SolanaM.require
        rw [hGe1]
        rfl,
      (bind_ok_iff ..).mpr ⟨0, s0, hOp0Rd, hInitD⟩⟩⟩
  have hMemEq : sPostL.mem = sPostD.mem := by
    rw [hEqPost]
    rfl
  constructor
  · unfold insOk Contract.succeeded
    change (match InsuranceModule.dispatch ACC_MEM_LO s0 with | .ok _ _ => true | .err _ _ => false) = true
    rw [hDispD]
  · unfold runInsCpiL runIns executeChainTxn
    rw [hsLDef, hDispL]
    dsimp only
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPostD from hDispD,
      commitTx_eq_of_mem_eq c ms sg hMemEq]

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
