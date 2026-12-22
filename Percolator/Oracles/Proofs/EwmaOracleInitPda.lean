import Percolator.Oracles.Audit.EwmaOracle
import Percolator.Oracles.Proofs.EwmaOracleCrank

/-!
# Percolator.Oracles.Proofs.EwmaOracleInitPda

Kernel-pure SHA-256 PDA derivation (`verifyEwoPda_ok_facts`) and clock-read
(`getClockSlotAndTs_ok_of_stack`) helpers for `EwmaOracle` Op 0 (`handleInitEwmaOracle`).
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle Percolator.Oracles.Audit

@[irreducible] private def StackOnly {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a u, s.stackSp.toNat < ACC_MEM_LO.toNat → m s = .ok a u →
    u.stackSp = s.stackSp ∧ u.slot = s.slot ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x

private theorem StackOnly.bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β}
    (hm : StackOnly m) (hk : ∀ a, StackOnly (k a)) : StackOnly (m >>= k) := by
  unfold StackOnly at hm hk ⊢
  intro s b u hSp h
  obtain ⟨a, s1, h1, h2⟩ := step_bind h
  obtain ⟨hSp1, hSl1, hM1⟩ := hm s a s1 hSp h1
  obtain ⟨hSp2, hSl2, hM2⟩ := hk a s1 b u (hSp1 ▸ hSp) h2
  exact ⟨hSp2.trans hSp1, hSl2.trans hSl1, fun x hx => (hM2 x hx).trans (hM1 x hx)⟩

private theorem StackOnly.storeU8 {p o : Ptr} (v : UInt8)
    (hLt : (p + o).toNat + 1 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU8 p o v) := by
  unfold StackOnly
  intro s _ u _ h
  unfold LeanSVM.storeU8 LeanSVM.rawStoreU8 at h
  cases h
  refine ⟨rfl, rfl, fun x hx => ?_⟩
  simp only [SvmState.writeU8, ite_eq_right_iff, beq_iff_eq]
  intro hEq
  subst hEq
  omega

private theorem StackOnly.storeU32 {p o : Ptr} (v : UInt32)
    (hLt : (p + o).toNat + 4 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU32 p o v) := by
  unfold StackOnly
  intro s _ u hSp h
  have hSl : u.slot = s.slot := by
    unfold LeanSVM.storeU32 LeanSVM.rawStoreU32 at h
    cases h
    rfl
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), hSl, fun x hx => hframe.1 x fun hW => ?_⟩
  rcases hW with h1 | h2
  · omega
  · unfold WSpan at h2
    have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
    omega

private theorem StackOnly.storeU64 {p o : Ptr} (v : UInt64)
    (hLt : (p + o).toNat + 8 ≤ ACC_MEM_LO.toNat) : StackOnly (LeanSVM.storeU64 p o v) := by
  unfold StackOnly
  intro s _ u hSp h
  have hSl : u.slot = s.slot := by
    unfold LeanSVM.storeU64 LeanSVM.rawStoreU64 at h
    cases h
    rfl
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), hSl, fun x hx => hframe.1 x fun hW => ?_⟩
  rcases hW with h1 | h2
  · omega
  · unfold WSpan at h2
    have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
    omega

private theorem readBytes_add (s : SvmState) (p : Ptr) (m n : Nat) :
    s.readBytes p (m + n) = s.readBytes p m ++ s.readBytes (p + UInt64.ofNat m) n := by
  induction m generalizing p with
  | zero =>
    simp [SvmState.readBytes, UInt64.add_zero]
  | succ k ih =>
    have hEq : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
      have h1 : UInt64.ofNat (k + 1) = 1 + UInt64.ofNat k := by
        rw [Nat.add_comm, UInt64.ofNat_add]
        rfl
      rw [h1, UInt64.add_assoc]
    rw [Nat.succ_add, SvmState.readBytes, SvmState.readBytes, List.cons_append, ih (p + 1), hEq]

private theorem readBytes_8_of_readU64 (s : SvmState) (p : Ptr) (v : UInt64)
    (h : s.readU64 p = v) : s.readBytes p 8 = u64ToLeBytes v := by
  rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_8_eq_u64ToLeBytes]
  exact congrArg u64ToLeBytes h

private theorem readBytes_4_of_readU32 (s : SvmState) (p : Ptr) (v : UInt32)
    (h : s.readU32 p = v) : s.readBytes p 4 = u32ToLeBytes v := by
  rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes]
  exact congrArg u32ToLeBytes h

private theorem pdaMarkerBytes_eq_words :
    u64ToLeBytes 0x446d6172676f7250 ++ u64ToLeBytes 0x6441646576697265 ++
      u32ToLeBytes 0x73657264 ++ [0x73] = pdaMarkerBytes := by decide

private theorem storeU64_lt_pres {p o : Ptr} (v : UInt64) {s u : SvmState}
    (h : LeanSVM.storeU64 p o v s = .ok () u) (hSp : s.stackSp.toNat < (p + o).toNat)
    (hNW : (p + o).toNat + 8 ≤ 2 ^ 64) :
    u.stackSp = s.stackSp ∧
    ∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < (p + o).toNat → u.mem x = s.mem x := by
  svm_symexec h
  refine ⟨UInt64.toNat_inj.mp (by
    have := hstack.1
    have := hstack.2
    omega), fun x hGe hx => hframe.1 x fun hW => ?_⟩
  rcases hW with h1 | h2
  · omega
  · unfold WSpan at h2
    have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
    omega

private theorem storeU64_5_reads {base : Ptr} {v0 v1 v2 v3 v4 : UInt64} {s u : SvmState}
    (hNW : base.toNat + 40 ≤ 2 ^ 64)
    (h : (do
      storeU64 base 0 v0
      storeU64 base 8 v1
      storeU64 base 16 v2
      storeU64 base 24 v3
      storeU64 base 32 v4) s = .ok () u) :
    u.readU64 (base + 0) = v0 ∧ u.readU64 (base + 8) = v1 ∧
    u.readU64 (base + 16) = v2 ∧ u.readU64 (base + 24) = v3 ∧
    u.readU64 (base + 32) = v4 := by
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, by svm_frame_close⟩

theorem verifyEwoPda_ok_facts {cfg ewoPda : AccountView} {pdaBump : UInt8}
    {progId : Ptr} {s u : SvmState} (hSp : s.stackSp = STACK_MEM_HI)
    (hCfgK : ACC_MEM_LO.toNat ≤ (keyPtr cfg).toNat ∧ (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hPidK : ACC_MEM_LO.toNat ≤ progId.toNat ∧ progId.toNat + 32 ≤ 2 ^ 64)
    (hPdaK : ACC_MEM_LO.toNat ≤ (keyPtr ewoPda).toNat ∧ (keyPtr ewoPda).toNat + 32 ≤ 2 ^ 64)
    (h : verifyEwoPda cfg ewoPda pdaBump progId s = .ok () u) :
    s.mem (ewoPda + ABI.accIsSignerOffset) = 0 ∧
    Sha256.hash ([0x65, 0x77, 0x6F] ++ pubkeyToBytes (readPubkey s (keyPtr cfg)) ++ [pdaBump] ++
      pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes) =
      pubkeyToBytes (readPubkey s (keyPtr ewoPda)) ∧
    u.stackSp = STACK_MEM_HI - 144 ∧
    u.slot = s.slot ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x) := by
  unfold verifyEwoPda at h
  obtain ⟨b, s1, hSg, h⟩ := step_bind h
  unfold AccountView.isSigner rawLoadU8 at hSg
  cases hSg
  obtain ⟨_, s2, hReqSg, h⟩ := step_bind h
  unfold SolanaM.require at hReqSg
  split at hReqSg
  · rename_i hNotSg
    cases hReqSg
    have hSg0 : s.mem (ewoPda + ABI.accIsSignerOffset) = 0 := by
      simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at hNotSg
      exact hNotSg
    obtain ⟨buf, s3, hAlloc, h⟩ := step_bind h
    have hAllocEq : buf = STACK_MEM_HI - 144 ∧ s3 = withStackSp s (STACK_MEM_HI - 144) := by
      unfold stackAlloc rawStackAlloc at hAlloc
      rw [hSp] at hAlloc
      cases hAlloc
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hAllocEq
    let b0 : Ptr := STACK_MEM_HI - 144
    let vec : Ptr := STACK_MEM_HI - 112
    let outPtr : Ptr := STACK_MEM_HI - 32
    have hVecEq : b0 + 32 = vec := by decide
    have hOutEq0 : b0 + 112 = outPtr := by decide
    have hAssoc : ∀ {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
        ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
      intro _ _ _ m f g
      funext st
      cases hM : m st with
      | ok a st1 => simp [Bind.bind, SolanaM.bind, hM]
      | err e st1 => simp [Bind.bind, SolanaM.bind, hM]
    let mData : SolanaM Unit := do
      storeU8  b0 0  0x65
      storeU8  b0 1  0x77
      storeU8  b0 2  0x6F
      storeU8  b0 4  pdaBump
      storeU64 b0 8  0x446d6172676f7250
      storeU64 b0 16 0x6441646576697265
      storeU32 b0 24 0x73657264
      storeU8  b0 28 0x73
    let mVec1 : SolanaM Unit := do
      storeU64 vec 0  b0
      storeU64 vec 8  3
      storeU64 vec 16 (AccountView.keyPtr cfg)
      storeU64 vec 24 32
      storeU64 vec 32 (b0 + 4)
    let mVec2 : SolanaM Unit := do
      storeU64 vec 40 1
      storeU64 vec 48 progId
      storeU64 vec 56 32
      storeU64 vec 64 (b0 + 8)
      storeU64 vec 72 21
    let mTail : SolanaM Unit := do
      let rc ← sysSha256 vec 5 outPtr
      SolanaM.require (rc == 0) Err.invalidAccountData
      SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr ewoPda)) EErr.badPda
    have hSplit : (((mData >>= fun _ => mVec1) >>= fun _ => mVec2) >>= fun _ => mTail)
        (withStackSp s b0) = .ok () u := by
      have hEq : (((mData >>= fun _ => mVec1) >>= fun _ => mVec2) >>= fun _ => mTail) =
          (do
            storeU8  b0 0  0x65
            storeU8  b0 1  0x77
            storeU8  b0 2  0x6F
            storeU8  b0 4  pdaBump
            storeU64 b0 8  0x446d6172676f7250
            storeU64 b0 16 0x6441646576697265
            storeU32 b0 24 0x73657264
            storeU8  b0 28 0x73
            storeU64 vec 0  b0
            storeU64 vec 8  3
            storeU64 vec 16 (AccountView.keyPtr cfg)
            storeU64 vec 24 32
            storeU64 vec 32 (b0 + 4)
            storeU64 vec 40 1
            storeU64 vec 48 progId
            storeU64 vec 56 32
            storeU64 vec 64 (b0 + 8)
            storeU64 vec 72 21
            let rc ← sysSha256 vec 5 outPtr
            SolanaM.require (rc == 0) Err.invalidAccountData
            SolanaM.require (← pubkeyEq outPtr (AccountView.keyPtr ewoPda)) EErr.badPda) := by
        dsimp only [mData, mVec1, mVec2, mTail]
        simp only [hAssoc]
      rw [hEq, ← hVecEq, ← hOutEq0]
      exact h
    obtain ⟨_, sB, hAB, hTail⟩ := step_bind hSplit
    obtain ⟨_, sV1, hAV1, hV2⟩ := step_bind hAB
    obtain ⟨_, sA, hA, hV1⟩ := step_bind hAV1
    have hDataSO : StackOnly mData :=
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU8 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU32 _ (by decide)) fun _ =>
      StackOnly.storeU8 _ (by decide)
    have hVec1SO : StackOnly mVec1 :=
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.storeU64 _ (by decide)
    have hVec2SO : StackOnly mVec2 :=
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.bind (StackOnly.storeU64 _ (by decide)) fun _ =>
      StackOnly.storeU64 _ (by decide)
    unfold StackOnly at hDataSO hVec1SO hVec2SO
    have hB0Lt : (withStackSp s b0).stackSp.toNat < ACC_MEM_LO.toNat := by
      simp only [withStackSp_stackSp]
      decide
    obtain ⟨hSpA, hSlA, hMemA⟩ := hDataSO (withStackSp s b0) () sA hB0Lt hA
    obtain ⟨hSpV1, hSlV1, hMemV1⟩ := hVec1SO sA () sV1 (hSpA ▸ hB0Lt) hV1
    obtain ⟨hSpB, hSlB, hMemB⟩ := hVec2SO sV1 () sB (hSpV1 ▸ hSpA ▸ hB0Lt) hV2
    have hSpAEq : sA.stackSp = b0 := hSpA.trans (withStackSp_stackSp s b0)
    have hSpV1Eq : sV1.stackSp = b0 := hSpV1.trans hSpAEq
    have hABytes : sA.readU8 (b0 + 0) = 0x65 ∧ sA.readU8 (b0 + 1) = 0x77 ∧ sA.readU8 (b0 + 2) = 0x6F ∧
        sA.readU8 (b0 + 4) = pdaBump ∧
        sA.readU64 (b0 + 8) = 0x446d6172676f7250 ∧
        sA.readU64 (b0 + 16) = 0x6441646576697265 ∧
        sA.readU32 (b0 + 24) = 0x73657264 ∧ sA.readU8 (b0 + 28) = 0x73 := by
      dsimp only [mData] at hA
      svm_symexec hA
      exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
        by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close⟩
    have hV1Pres : ∀ x : UInt64, b0.toNat ≤ x.toNat → x.toNat < vec.toNat → sV1.mem x = sA.mem x := by
      dsimp only [mVec1] at hV1
      obtain ⟨_, t1, ht1, hV1⟩ := step_bind hV1
      obtain ⟨_, t2, ht2, hV1⟩ := step_bind hV1
      obtain ⟨_, t3, ht3, hV1⟩ := step_bind hV1
      obtain ⟨_, t4, ht4, ht5⟩ := step_bind hV1
      obtain ⟨hs1, hm1⟩ := storeU64_lt_pres _ ht1 (by
        rw [hSpAEq]
        decide) (by decide)
      obtain ⟨hs2, hm2⟩ := storeU64_lt_pres _ ht2 (by
        rw [hs1, hSpAEq]
        decide) (by decide)
      obtain ⟨hs3, hm3⟩ := storeU64_lt_pres _ ht3 (by
        rw [hs2, hs1, hSpAEq]
        decide) (by decide)
      obtain ⟨hs4, hm4⟩ := storeU64_lt_pres _ ht4 (by
        rw [hs3, hs2, hs1, hSpAEq]
        decide) (by decide)
      obtain ⟨_, hm5⟩ := storeU64_lt_pres _ ht5 (by
        rw [hs4, hs3, hs2, hs1, hSpAEq]
        decide) (by decide)
      intro x hGe hx
      have h1 : x.toNat < (vec + 0).toNat := by
        have : (vec + 0).toNat = vec.toNat := by decide
        omega
      have h2 : x.toNat < (vec + 8).toNat := by
        have : (vec + 8).toNat = vec.toNat + 8 := by decide
        omega
      have h3 : x.toNat < (vec + 16).toNat := by
        have : (vec + 16).toNat = vec.toNat + 16 := by decide
        omega
      have h4 : x.toNat < (vec + 24).toNat := by
        have : (vec + 24).toNat = vec.toNat + 24 := by decide
        omega
      have h5 : x.toNat < (vec + 32).toNat := by
        have : (vec + 32).toNat = vec.toNat + 32 := by decide
        omega
      exact (hm5 x (by
          rw [hs4, hs3, hs2, hs1, hSpAEq]
          exact hGe) h5).trans
        ((hm4 x (by
            rw [hs3, hs2, hs1, hSpAEq]
            exact hGe) h4).trans
          ((hm3 x (by
              rw [hs2, hs1, hSpAEq]
              exact hGe) h3).trans
            ((hm2 x (by
                rw [hs1, hSpAEq]
                exact hGe) h2).trans
              (hm1 x (by
                rw [hSpAEq]
                exact hGe) h1))))
    have hV2Pres : ∀ x : UInt64, b0.toNat ≤ x.toNat → x.toNat < (vec + 40).toNat →
        sB.mem x = sV1.mem x := by
      dsimp only [mVec2] at hV2
      obtain ⟨_, t1, ht1, hV2⟩ := step_bind hV2
      obtain ⟨_, t2, ht2, hV2⟩ := step_bind hV2
      obtain ⟨_, t3, ht3, hV2⟩ := step_bind hV2
      obtain ⟨_, t4, ht4, ht5⟩ := step_bind hV2
      obtain ⟨hs1, hm1⟩ := storeU64_lt_pres _ ht1 (by
        rw [hSpV1Eq]
        decide) (by decide)
      obtain ⟨hs2, hm2⟩ := storeU64_lt_pres _ ht2 (by
        rw [hs1, hSpV1Eq]
        decide) (by decide)
      obtain ⟨hs3, hm3⟩ := storeU64_lt_pres _ ht3 (by
        rw [hs2, hs1, hSpV1Eq]
        decide) (by decide)
      obtain ⟨hs4, hm4⟩ := storeU64_lt_pres _ ht4 (by
        rw [hs3, hs2, hs1, hSpV1Eq]
        decide) (by decide)
      obtain ⟨_, hm5⟩ := storeU64_lt_pres _ ht5 (by
        rw [hs4, hs3, hs2, hs1, hSpV1Eq]
        decide) (by decide)
      intro x hGe hx
      have h2 : x.toNat < (vec + 48).toNat := by
        have : (vec + 40).toNat < (vec + 48).toNat := by decide
        omega
      have h3 : x.toNat < (vec + 56).toNat := by
        have : (vec + 40).toNat < (vec + 56).toNat := by decide
        omega
      have h4 : x.toNat < (vec + 64).toNat := by
        have : (vec + 40).toNat < (vec + 64).toNat := by decide
        omega
      have h5 : x.toNat < (vec + 72).toNat := by
        have : (vec + 40).toNat < (vec + 72).toNat := by decide
        omega
      exact (hm5 x (by
          rw [hs4, hs3, hs2, hs1, hSpV1Eq]
          exact hGe) h5).trans
        ((hm4 x (by
            rw [hs3, hs2, hs1, hSpV1Eq]
            exact hGe) h4).trans
          ((hm3 x (by
              rw [hs2, hs1, hSpV1Eq]
              exact hGe) h3).trans
            ((hm2 x (by
                rw [hs1, hSpV1Eq]
                exact hGe) h2).trans
              (hm1 x (by
                rw [hSpV1Eq]
                exact hGe) hx))))
    have hV1R : sV1.readU64 (vec + 0) = b0 ∧ sV1.readU64 (vec + 8) = 3 ∧
        sV1.readU64 (vec + 16) = keyPtr cfg ∧ sV1.readU64 (vec + 24) = 32 ∧
        sV1.readU64 (vec + 32) = b0 + 4 :=
      storeU64_5_reads (by decide) hV1
    have hV2R : sB.readU64 (vec + 40) = 1 ∧ sB.readU64 (vec + 48) = progId ∧
        sB.readU64 (vec + 56) = 32 ∧ sB.readU64 (vec + 64) = b0 + 8 ∧
        sB.readU64 (vec + 72) = 21 := by
      have hV2Shift : (do
          storeU64 (vec + 40) 0 1
          storeU64 (vec + 40) 8 progId
          storeU64 (vec + 40) 16 32
          storeU64 (vec + 40) 24 (b0 + 8)
          storeU64 (vec + 40) 32 21) sV1 = .ok () sB := by
        have hEq : (do
            storeU64 (vec + 40) 0 1
            storeU64 (vec + 40) 8 progId
            storeU64 (vec + 40) 16 32
            storeU64 (vec + 40) 24 (b0 + 8)
            storeU64 (vec + 40) 32 21) = mVec2 := by
          dsimp only [mVec2, storeU64]
          rw [show vec + 40 + 0 = vec + 40 from by decide,
            show vec + 40 + 8 = vec + 48 from by decide,
            show vec + 40 + 16 = vec + 56 from by decide,
            show vec + 40 + 24 = vec + 64 from by decide,
            show vec + 40 + 32 = vec + 72 from by decide]
        rw [hEq]
        exact hV2
      have hR := storeU64_5_reads (by decide) hV2Shift
      simpa [show vec + 40 + 0 = vec + 40 from by decide,
        show vec + 40 + 8 = vec + 48 from by decide,
        show vec + 40 + 16 = vec + 56 from by decide,
        show vec + 40 + 24 = vec + 64 from by decide,
        show vec + 40 + 32 = vec + 72 from by decide] using hR
    have hBPresA : ∀ x : UInt64, b0.toNat ≤ x.toNat → x.toNat < vec.toNat → sB.mem x = sA.mem x :=
      fun x hGe hx => (hV2Pres x hGe (by
        have : vec.toNat < (vec + 40).toNat := by decide
        omega)).trans (hV1Pres x hGe hx)
    have hBReadV1 : ∀ (k : UInt64), b0.toNat ≤ (vec + k).toNat →
        (vec + k).toNat + 8 ≤ (vec + 40).toNat →
        sB.readU64 (vec + k) = sV1.readU64 (vec + k) := fun k hGe hk =>
      readU64_eq_of_inSpanNat (by
        have : (vec + 40).toNat ≤ 2 ^ 64 := by decide
        omega) fun x hx => hV2Pres x (by unfold inSpanNat at hx
                                         omega) (by unfold inSpanNat at hx
                                                    omega)
    have hB0 : sB.readU64 vec = b0 := by
      have h1 := (hBReadV1 0 (by decide) (by decide)).trans hV1R.1
      simpa [UInt64.add_zero] using h1
    have hB8 : sB.readU64 (vec + 8) = 3 := (hBReadV1 8 (by decide) (by decide)).trans hV1R.2.1
    have hB16 : sB.readU64 (vec + 16) = keyPtr cfg := (hBReadV1 16 (by decide) (by decide)).trans hV1R.2.2.1
    have hB24 : sB.readU64 (vec + 24) = 32 := (hBReadV1 24 (by decide) (by decide)).trans hV1R.2.2.2.1
    have hB32 : sB.readU64 (vec + 32) = b0 + 4 := (hBReadV1 32 (by decide) (by decide)).trans hV1R.2.2.2.2
    have hBM0 : sB.mem b0 = 0x65 := by
      have h0 : sA.mem b0 = 0x65 := by simpa [SvmState.readU8, UInt64.add_zero] using hABytes.1
      exact (hBPresA b0 (by decide) (by decide)).trans h0
    have hBM1 : sB.mem (b0 + 1) = 0x77 := (hBPresA (b0 + 1) (by decide) (by decide)).trans hABytes.2.1
    have hBM2 : sB.mem (b0 + 2) = 0x6F := (hBPresA (b0 + 2) (by decide) (by decide)).trans hABytes.2.2.1
    have hBM4 : sB.mem (b0 + 4) = pdaBump := (hBPresA (b0 + 4) (by decide) (by decide)).trans hABytes.2.2.2.1
    have hBMarker : sB.readBytes (b0 + 8) 21 = pdaMarkerBytes := by
      have h8 : sB.readU64 (b0 + 8) = 0x446d6172676f7250 :=
        (readU64_eq_of_inSpanNat (by decide) fun x hx =>
          hBPresA x (by unfold inSpanNat at hx
                        have h0 : b0.toNat ≤ (b0 + 8).toNat := by decide
                        omega)
            (by unfold inSpanNat at hx
                have h1 : (b0 + 8).toNat + 8 ≤ vec.toNat := by decide
                omega)).trans hABytes.2.2.2.2.1
      have h16 : sB.readU64 (b0 + 16) = 0x6441646576697265 :=
        (readU64_eq_of_inSpanNat (by decide) fun x hx =>
          hBPresA x (by unfold inSpanNat at hx
                        have h0 : b0.toNat ≤ (b0 + 16).toNat := by decide
                        omega)
            (by unfold inSpanNat at hx
                have h1 : (b0 + 16).toNat + 8 ≤ vec.toNat := by decide
                omega)).trans hABytes.2.2.2.2.2.1
      have h24 : sB.readU32 (b0 + 24) = 0x73657264 :=
        (readU32_eq_of_inSpanNat (by decide) fun x hx =>
          hBPresA x (by unfold inSpanNat at hx
                        have h0 : b0.toNat ≤ (b0 + 24).toNat := by decide
                        omega)
            (by unfold inSpanNat at hx
                have h1 : (b0 + 24).toNat + 4 ≤ vec.toNat := by decide
                omega)).trans hABytes.2.2.2.2.2.2.1
      have h28 : sB.mem (b0 + 28) = 0x73 :=
        (hBPresA (b0 + 28) (by decide) (by decide)).trans hABytes.2.2.2.2.2.2.2
      rw [show (21 : Nat) = 8 + (8 + (4 + 1)) from rfl,
        readBytes_add, readBytes_add, readBytes_add,
        show b0 + 8 + UInt64.ofNat 8 = b0 + 16 from by decide,
        show b0 + 16 + UInt64.ofNat 8 = b0 + 24 from by decide,
        show b0 + 24 + UInt64.ofNat 4 = b0 + 28 from by decide,
        readBytes_8_of_readU64 sB _ _ h8,
        readBytes_8_of_readU64 sB _ _ h16,
        readBytes_4_of_readU32 sB _ _ h24,
        show sB.readBytes (b0 + 28) 1 = [0x73] from by
          show sB.mem (b0 + 28) :: [] = [0x73]
          rw [h28],
        ← List.append_assoc, ← List.append_assoc]
      exact pdaMarkerBytes_eq_words
    have hBMAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sB.mem x = s.mem x := fun x hx =>
      (hMemB x hx).trans ((hMemV1 x hx).trans (hMemA x hx))
    have hBCfg : sB.readBytes (keyPtr cfg) 32 = pubkeyToBytes (readPubkey s (keyPtr cfg)) := by
      rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes]
      exact congrArg pubkeyToBytes (readPubkey_eq_of_inSpanNat hCfgK.2 fun x hx =>
        hBMAcc x (by unfold inSpanNat at hx
                     omega))
    have hBPid : sB.readBytes progId 32 = pubkeyToBytes (readPubkey s progId) := by
      rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes]
      exact congrArg pubkeyToBytes (readPubkey_eq_of_inSpanNat hPidK.2 fun x hx =>
        hBMAcc x (by unfold inSpanNat at hx
                     omega))
    have hB3 : sB.readBytes b0 3 = [0x65, 0x77, 0x6F] := by
      show sB.mem b0 :: sB.mem (b0 + 1) :: sB.mem (b0 + 1 + 1) :: [] = [0x65, 0x77, 0x6F]
      rw [show b0 + 1 + 1 = b0 + 2 from by decide, hBM0, hBM1, hBM2]
    have hB1 : sB.readBytes (b0 + 4) 1 = [pdaBump] := by
      show sB.mem (b0 + 4) :: [] = [pdaBump]
      rw [hBM4]
    have hSliceVec : sB.readSliceVec vec 5 =
        [0x65, 0x77, 0x6F] ++ pubkeyToBytes (readPubkey s (keyPtr cfg)) ++ [pdaBump] ++
          pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes := by
      simp only [SvmState.readSliceVec,
        show vec + 16 + 8 = vec + 24 from by decide,
        show vec + 16 + 16 = vec + 32 from by decide,
        show vec + 32 + 8 = vec + 40 from by decide,
        show vec + 32 + 16 = vec + 48 from by decide,
        show vec + 48 + 8 = vec + 56 from by decide,
        show vec + 48 + 16 = vec + 64 from by decide,
        show vec + 64 + 8 = vec + 72 from by decide,
        hB0, hB8, hB16, hB24, hB32, hV2R.1, hV2R.2.1, hV2R.2.2.1, hV2R.2.2.2.1, hV2R.2.2.2.2,
        show (3 : UInt64).toNat = 3 from rfl, show (32 : UInt64).toNat = 32 from rfl,
        show (1 : UInt64).toNat = 1 from rfl, show (21 : UInt64).toNat = 21 from rfl,
        hB3, hB1, hBCfg, hBPid, hBMarker, List.append_nil, List.append_assoc]
    dsimp only [mTail] at hTail
    obtain ⟨rc, sC, hSha, hTail⟩ := step_bind hTail
    obtain ⟨sC', hSha', hDig, hShaMem⟩ :=
      (sysSha256_spec vec 5 outPtr sB).2 (by decide) (Or.inr ⟨by decide, by decide⟩)
        (by decide) (by decide)
    rw [hSha'] at hSha
    cases hSha
    have hShaSpSl : sC.stackSp = sB.stackSp ∧ sC.slot = sB.slot := by
      unfold LeanSVM.sysSha256 at hSha'
      split at hSha'
      · cases hSha'
      · cases hSha'
        exact ⟨rfl, rfl⟩
    obtain ⟨_, sD, hReq0, hTail⟩ := step_bind hTail
    unfold SolanaM.require at hReq0
    cases hReq0
    obtain ⟨eqB, sE, hPkEq, hTail⟩ := step_bind hTail
    have hEqTrue : eqB = true := by
      cases eqB
      · unfold SolanaM.require at hTail
        cases hTail
      · rfl
    subst hEqTrue
    unfold SolanaM.require at hTail
    cases hTail
    obtain ⟨hOutEq, hEqState⟩ := (pubkeyEq_ok_iff outPtr (keyPtr ewoPda) true sC u).mp hPkEq
    subst hEqState
    have hOutPk : readPubkey u outPtr = readPubkey u (keyPtr ewoPda) := of_decide_eq_true hOutEq.symm
    have hCMAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = s.mem x := fun x hx =>
      (hShaMem x (Or.inr (by
        have hOutLt : outPtr.toNat + 32 ≤ ACC_MEM_LO.toNat := by decide
        omega))).trans (hBMAcc x hx)
    have hPdaEq : readPubkey u (keyPtr ewoPda) = readPubkey s (keyPtr ewoPda) :=
      readPubkey_eq_of_inSpanNat hPdaK.2 fun x hx =>
        hCMAcc x (by unfold inSpanNat at hx
                     omega)
    have hShaEq : Sha256.hash ([0x65, 0x77, 0x6F] ++ pubkeyToBytes (readPubkey s (keyPtr cfg)) ++
        [pdaBump] ++ pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes) =
        pubkeyToBytes (readPubkey s (keyPtr ewoPda)) := by
      rw [← hSliceVec, show (5 : Nat) = (5 : UInt64).toNat from rfl, ← hDig,
        SvmState.readBytes_eq_memReadBytes, memReadBytes_32_eq_pubkeyToBytes, hOutPk, hPdaEq]
    exact ⟨hSg0, hShaEq,
      hShaSpSl.1.trans (hSpB.trans hSpV1Eq),
      hShaSpSl.2.trans (hSlB.trans (hSlV1.trans (hSlA.trans (withStackSp_slot s b0)))),
      hCMAcc⟩
  · cases hReqSg

theorem getClockSlotAndTs_ok_of_stack {s s1 : SvmState} {sl ts : UInt64}
    (hSp : s.stackSp = STACK_MEM_HI - 144)
    (hClk : getClockSlotAndTs s = .ok (sl, ts) s1) :
    sl = s.slot ∧
    s1.stackSp.toNat < ACC_MEM_LO.toNat ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s1.mem x = s.mem x) := by
  have hSpLo : 40 ≤ s.stackSp.toNat := by
    rw [hSp]
    decide
  unfold getClockSlotAndTs at hClk
  svm_symexec hClk
  have hBufEq : buf = STACK_MEM_HI - 144 - 40 := by
    rw [← hSp]
    exact hbuf
  have hBufNe : buf ≠ 0 := by
    rw [hBufEq]
    decide
  rcases hclock_1 with ⟨h0, _⟩ | ⟨_, _, _, _, hSl, _⟩
  · exact False.elim (hBufNe h0)
  · refine ⟨?_, ?_, ?_⟩
    · have hSl0 : sl = s1.readU64 (buf + 0) := congrArg Prod.fst hret
      rw [hSl0, UInt64.add_zero, hSl, hs₁, withStackSp_slot]
    · have hHiLt : (STACK_MEM_HI - 144 : UInt64).toNat < ACC_MEM_LO.toNat := by decide
      have hLe := hstack.2
      rw [hSp] at hLe
      omega
    · intro x hx
      apply hframe.1 x
      intro hW
      have hHiLt : (STACK_MEM_HI - 144 : UInt64).toNat < ACC_MEM_LO.toNat := by decide
      have hBufLt : buf.toNat + 40 < ACC_MEM_LO.toNat := by
        rw [hBufEq]
        decide
      rcases hW with h1 | h2
      · rw [hSp] at h1
        omega
      · unfold WSpan at h2
        have hxLt : x.toNat < 2 ^ 64 := x.toNat_lt
        omega

end Percolator.Oracles.Proofs
