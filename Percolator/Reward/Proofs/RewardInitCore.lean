import Percolator.Reward.Audit.RewardInitBid
import Percolator.Reward.Proofs.RewardHelpers
import LeanSVM.Verify.Token2022Specs

/-!
# Percolator.Reward.Proofs.RewardInitCore

Core helper specifications for Op 0 (`InitReward`): pure read-only check specs, cryptographic
SHA-256 PDA verification (`verifyRewAuthPda_spec`), write-phase field preservation
(`initReward_writes_exact`), duplicate-slot resolution, and `serializeTx` ix U64 readback.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.Token2022Specs
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

theorem rew_req_elim {c : Bool} {err : UInt64} {s s' : SvmState}
    (h : SolanaM.require c err s = .ok () s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  by_cases hc : c = true
  · rw [ite_eq_left hc] at h
    cases h
    exact ⟨hc, rfl⟩
  · rw [ite_eq_right hc] at h
    cases h

theorem rew_st8_elim {p off : Ptr} {v : UInt8} {s s' : SvmState}
    (h : storeU8 p off v s = .ok () s') : s' = s.writeU8 (p + off) v := by
  cases h
  rfl

theorem rew_st32_elim {p off : Ptr} {v : UInt32} {s s' : SvmState}
    (h : storeU32 p off v s = .ok () s') : s' = s.writeU32 (p + off) v := by
  cases h
  rfl

theorem rew_st64_elim {p off : Ptr} {v : UInt64} {s s' : SvmState}
    (h : storeU64 p off v s = .ok () s') : s' = s.writeU64 (p + off) v := by
  cases h
  rfl

theorem rejectMintExt_pure {tmData mintLen : UInt64} {ty : UInt16} {s s' : SvmState}
    (h : rejectMintExt tmData mintLen ty s = .ok () s') : s' = s := by
  unfold rejectMintExt at h
  rcases (bind_ok_iff ..).mp h with ⟨off, s1, hFind, hReq⟩
  have hs1 := (LeanSVM.Verify.Token2022Specs.findExtensionOffset_ok_iff.mp hFind).1
  rw [(rew_req_elim hReq).2, hs1]

theorem checkToken2022MintTlv_pure {tmData mintLen : UInt64} {s s' : SvmState}
    (h : checkToken2022MintTlv tmData mintLen s = .ok () s') : s' = s := by
  unfold checkToken2022MintTlv at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s0, hR, h⟩
  rw [(rew_req_elim hR).2] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, h1, h⟩
  rw [rejectMintExt_pure h1] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s2, h2, h⟩
  rw [rejectMintExt_pure h2] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s3, h3, h⟩
  rw [rejectMintExt_pure h3] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s4, h4, h⟩
  rw [rejectMintExt_pure h4] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s5, h5, h⟩
  rw [rejectMintExt_pure h5] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s6, h6, h⟩
  rw [rejectMintExt_pure h6] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s7, h7, h⟩
  rw [rejectMintExt_pure h7] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s8, h8, h⟩
  rw [rejectMintExt_pure h8] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s9, h9, h⟩
  rw [rejectMintExt_pure h9] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s10, h10, h⟩
  rw [rejectMintExt_pure h10] at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s11, h11, h⟩
  rw [rejectMintExt_pure h11] at h
  exact rejectMintExt_pure h

theorem checkInitializedTokAcc_spec {tokAcc tokProg mint ownerKeyPtr : AccountView}
    {s s' : SvmState} (h : checkInitializedTokAcc tokAcc tokProg mint ownerKeyPtr s = .ok () s') :
    s' = s ∧
    165 ≤ s.readU64 (tokAcc + ABI.accDataLenOffset) ∧
    readPubkey s (dataPtr tokAcc) = readPubkey s (keyPtr mint) ∧
    readPubkey s (dataPtr tokAcc + 32) = readPubkey s (keyPtr ownerKeyPtr) := by
  unfold checkInitializedTokAcc at h
  have h1 : ∀ {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {u v : SvmState},
      (m >>= f) u = .ok () v → ∃ a w, m u = .ok a w ∧ f a w = .ok () v :=
    fun hm => (bind_ok_iff ..).mp hm
  have peelReqPk : ∀ {p q : Ptr} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState},
      (pubkeyEq p q >>= fun b => SolanaM.require b err >>= f) u = .ok () v →
      readPubkey u p = readPubkey u q ∧ f () u = .ok () v := by
    intro p q err f u v hm
    obtain ⟨b, w1, hPk, hRest⟩ := h1 hm
    obtain ⟨_, w, hR, hf⟩ := h1 hRest
    obtain ⟨hb, rfl⟩ := (pubkeyEq_ok_iff ..).mp hPk
    obtain ⟨hbt, rfl⟩ := rew_req_elim hR
    exact ⟨of_decide_eq_true (hb.symm.trans hbt), hf⟩
  have peelReqLd64 : ∀ {p : Ptr} {cnd : UInt64 → Bool} {err : UInt64} {f : Unit → SolanaM Unit} {u v : SvmState},
      (AccountView.dataLen p >>= fun x => SolanaM.require (cnd x) err >>= f) u = .ok () v →
      cnd (u.readU64 (p + ABI.accDataLenOffset)) = true ∧ f () u = .ok () v := by
    intro p cnd err f u v hm
    obtain ⟨x, w1, hL, hRest⟩ := h1 hm
    obtain ⟨_, w, hR, hf⟩ := h1 hRest
    cases hL
    obtain ⟨hct, rfl⟩ := rew_req_elim hR
    exact ⟨hct, hf⟩
  have peelReqAny : ∀ {α : Type} {m : SolanaM α} {err : UInt64} {cnd : α → Bool}
      {f : Unit → SolanaM Unit} {u v : SvmState},
      (∀ x w, m u = .ok x w → w = u) →
      (m >>= fun x => SolanaM.require (cnd x) err >>= f) u = .ok () v → f () u = .ok () v := by
    intro α m err cnd f u v hPure hm
    obtain ⟨x, w1, hM, hRest⟩ := h1 hm
    obtain ⟨_, w, hR, hf⟩ := h1 hRest
    rw [hPure x w1 hM] at hR
    rw [(rew_req_elim hR).2] at hf
    exact hf
  obtain ⟨_, h⟩ := peelReqPk h
  obtain ⟨hLenB, h⟩ := peelReqLd64 h
  have hLen : 165 ≤ s.readU64 (tokAcc + ABI.accDataLenOffset) := of_decide_eq_true hLenB
  obtain ⟨hMintEq, h⟩ := peelReqPk h
  obtain ⟨hOwnEq, h⟩ := peelReqPk h
  have h := peelReqAny (fun _ _ hm => by
    cases hm
    rfl) h
  have h := peelReqAny (fun _ _ hm => by
    cases hm
    rfl) h
  have h := peelReqAny (fun _ _ hm => by
    cases hm
    rfl) h
  obtain ⟨_, _, hLdL, h⟩ := h1 h
  cases hLdL
  obtain ⟨_, _, hR1, h⟩ := h1 h
  rw [(rew_req_elim hR1).2] at h
  obtain ⟨_, _, hLdT, h⟩ := h1 h
  cases hLdT
  obtain ⟨_, _, hR2, h⟩ := h1 h
  rw [(rew_req_elim hR2).2] at h
  obtain ⟨_, _, hE1, h⟩ := h1 h
  rw [rejectMintExt_pure hE1] at h
  obtain ⟨_, _, hE2, h⟩ := h1 h
  rw [rejectMintExt_pure hE2] at h
  obtain ⟨_, _, hE3, h⟩ := h1 h
  rw [rejectMintExt_pure hE3] at h
  obtain ⟨_, _, hE4, h⟩ := h1 h
  rw [rejectMintExt_pure hE4] at h
  obtain ⟨_, _, hE5, h⟩ := h1 h
  rw [rejectMintExt_pure hE5] at h
  obtain ⟨_, _, hE6, h⟩ := h1 h
  rw [rejectMintExt_pure hE6] at h
  exact ⟨rejectMintExt_pure h, hLen, hMintEq, hOwnEq⟩

theorem isNativeMint_pure {mint : AccountView} {b : Bool} {s s' : SvmState}
    (h : isNativeMint mint s = .ok b s') : s' = s := by
  unfold isNativeMint at h
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h1, h⟩
  cases h1
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h2, h⟩
  cases h2
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h3, h⟩
  cases h3
  rcases (bind_ok_iff ..).mp h with ⟨_, _, h4, h⟩
  cases h4
  cases h
  rfl

private theorem readBytes_eq_pubkeyToBytes {s : SvmState} {p : Ptr} :
    s.readBytes p 32 = pubkeyToBytes (readPubkey s p) := by
  have hSplit : ∀ (q : Ptr) (a b : Nat),
      s.readBytes q (a + b) = s.readBytes q a ++ s.readBytes (q + UInt64.ofNat a) b := by
    intro q a b
    induction a generalizing q with
    | zero =>
      rw [Nat.zero_add]
      change s.readBytes q b = [] ++ s.readBytes (q + 0) b
      rw [u64_add_0]
      rfl
    | succ a ih =>
      rw [Nat.succ_add, SvmState.readBytes, SvmState.readBytes, List.cons_append, ih (q + 1)]
      have hA : q + 1 + UInt64.ofNat a = q + UInt64.ofNat (a + 1) := by
        rw [u64_add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, Nat.add_comm]
      rw [hA]
  have h8 : ∀ (q : Ptr), s.readBytes q 8 = u64ToLeBytes (s.readU64 q) := fun q => by
    rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_8_eq_u64ToLeBytes, memReadU64_eq_readU64]
  have e1 : p + UInt64.ofNat 8 + UInt64.ofNat 8 = p + 16 := by
    rw [u64_add_assoc]
    rfl
  have e2 : p + 16 + UInt64.ofNat 8 = p + 24 := by
    rw [u64_add_assoc]
    rfl
  have h32 : s.readBytes p 32 =
      s.readBytes p 8 ++ s.readBytes (p + 8) 8 ++ s.readBytes (p + 16) 8 ++ s.readBytes (p + 24) 8 := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl, hSplit, hSplit, hSplit, e1, e2,
      List.append_assoc, List.append_assoc]
    rfl
  rw [h32, h8 p, h8 (p + 8), h8 (p + 16), h8 (p + 24)]
  rfl

private theorem bytesToPubkey_readBytes_eq {s : SvmState} {p : Ptr} :
    bytesToPubkey (s.readBytes p 32) = readPubkey s p := by
  rw [readBytes_eq_pubkeyToBytes]
  exact bytesToPubkey_pubkeyToBytes (readPubkey s p)

theorem verifyRewAuthPda_spec {cfg auth : AccountView} {bump : UInt8} {progId : Ptr}
    {s s' : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI)
    (hCfgLo : ACC_MEM_LO.toNat ≤ (keyPtr cfg).toNat) (hCfgHi : (keyPtr cfg).toNat + 32 ≤ 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ (keyPtr auth).toNat) (hAuthHi : (keyPtr auth).toNat + 32 ≤ 2 ^ 64)
    (hPidLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hPidHi : progId.toNat + 32 ≤ 2 ^ 64)
    (hOk : verifyRewAuthPda cfg auth bump progId s = .ok () s') :
    s.readU8 (auth + ABI.accIsSignerOffset) = 0 ∧
    readPubkey s (keyPtr auth) =
      expectedRewAuthPda (readPubkey s (keyPtr cfg)) bump (readPubkey s progId) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) := by
  have hStLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  unfold verifyRewAuthPda at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨isSg, _, hSg, hOk⟩
  cases hSg
  rcases (bind_ok_iff ..).mp hOk with ⟨_, _, hReqSg, hOk⟩
  have hSg0 : s.readU8 (auth + ABI.accIsSignerOffset) = 0 := by
    have h1 := (rew_req_elim hReqSg).1
    simp only [Bool.not_eq_true', bne_eq_false_iff_eq] at h1
    exact h1
  rw [(rew_req_elim hReqSg).2] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨buf, sA, hAlloc, hOk⟩
  unfold stackAlloc rawStackAlloc at hAlloc
  rw [hSp] at hAlloc
  have hBufEq : buf = STACK_MEM_HI - 144 ∧ sA = { s with stackSp := STACK_MEM_HI - 144 } := by
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hBufEq
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s1, h1, hOk⟩
  have hs1 := rew_st32_elim h1
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s2, h2, hOk⟩
  have hs2 := rew_st8_elim h2
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s3, h3, hOk⟩
  have hs3 := rew_st64_elim h3
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s4, h4, hOk⟩
  have hs4 := rew_st64_elim h4
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s5, h5, hOk⟩
  have hs5 := rew_st32_elim h5
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s6, h6, hOk⟩
  have hs6 := rew_st8_elim h6
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s7, h7, hOk⟩
  have hs7 := rew_st64_elim h7
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s8, h8, hOk⟩
  have hs8 := rew_st64_elim h8
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s9, h9, hOk⟩
  have hs9 := rew_st64_elim h9
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s10, h10, hOk⟩
  have hs10 := rew_st64_elim h10
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s11, h11, hOk⟩
  have hs11 := rew_st64_elim h11
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s12, h12, hOk⟩
  have hs12 := rew_st64_elim h12
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s13, h13, hOk⟩
  have hs13 := rew_st64_elim h13
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s14, h14, hOk⟩
  have hs14 := rew_st64_elim h14
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s15, h15, hOk⟩
  have hs15 := rew_st64_elim h15
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s16, h16, hOk⟩
  have hs16 := rew_st64_elim h16
  rcases (bind_ok_iff ..).mp hOk with ⟨rc, s17, hSha, hOk⟩
  have hShaSpec := (sysSha256_spec (STACK_MEM_HI - 144 + 32) 5 (STACK_MEM_HI - 144 + 112) s16).2
    (by decide) (Or.inr ⟨by decide, by decide⟩) (by decide) (by decide)
  obtain ⟨sSha, hShaRun, hDigest, hShaFr⟩ := hShaSpec
  have hS17Eq : rc = 0 ∧ s17 = sSha := by
    rw [hShaRun] at hSha
    cases hSha
    exact ⟨rfl, rfl⟩
  rw [hS17Eq.2] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨_, s18, hReq0, hOk⟩
  rw [(rew_req_elim hReq0).2] at hOk
  rcases (bind_ok_iff ..).mp hOk with ⟨eqB, s19, hPkEq, hReqPk⟩
  rcases (pubkeyEq_ok_iff ..).mp hPkEq with ⟨hEqB, hS19⟩
  rw [hS19] at hReqPk
  have hPkMatch : readPubkey sSha (STACK_MEM_HI - 144 + 112) = readPubkey sSha (keyPtr auth) :=
    of_decide_eq_true (hEqB.symm.trans (rew_req_elim hReqPk).1)
  have hs19 : s' = sSha := (rew_req_elim hReqPk).2
  have hAbove16 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s16.mem x = s.mem x := by
    intro x hx
    have hOut64 (st : SvmState) (p val : UInt64) (hp : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (st.writeU64 p val).mem x = st.mem x :=
      mem_writeU64_outside_span st p x val (by omega) (fun hin => by
        unfold inSpan at hin
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hin
        omega)
    have hOut32 (st : SvmState) (p : UInt64) (val : UInt32) (hp : p.toNat + 4 ≤ STACK_MEM_HI.toNat) :
        (st.writeU32 p val).mem x = st.mem x :=
      mem_writeU32_outside_span st p x val (by omega) (fun hin => by
        unfold inSpan at hin
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4 at hin
        omega)
    have hOut8 (st : SvmState) (p : UInt64) (val : UInt8) (hp : p.toNat < STACK_MEM_HI.toNat) :
        (st.writeU8 p val).mem x = st.mem x :=
      mem_writeU8_ne st p x val (fun he => by
        subst he
        omega)
    rw [hs16, hOut64 _ _ _ (by decide), hs15, hOut64 _ _ _ (by decide),
      hs14, hOut64 _ _ _ (by decide), hs13, hOut64 _ _ _ (by decide),
      hs12, hOut64 _ _ _ (by decide), hs11, hOut64 _ _ _ (by decide),
      hs10, hOut64 _ _ _ (by decide), hs9, hOut64 _ _ _ (by decide),
      hs8, hOut64 _ _ _ (by decide), hs7, hOut64 _ _ _ (by decide),
      hs6, hOut8 _ _ _ (by decide), hs5, hOut32 _ _ _ (by decide),
      hs4, hOut64 _ _ _ (by decide), hs3, hOut64 _ _ _ (by decide),
      hs2, hOut8 _ _ _ (by decide), hs1, hOut32 _ _ _ (by decide)]
  have hAbove17 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x := by
    intro x hx
    rw [hs19]
    have h1 := hShaFr x (Or.inr (by
      have : (STACK_MEM_HI - 144 + 112).toNat + 32 = STACK_MEM_HI.toNat := by decide
      omega))
    exact h1.trans (hAbove16 x hx)
  have hReadSlice : s16.readSliceVec (STACK_MEM_HI - 144 + 32) 5 =
      u32ToLeBytes TAG_REW_AUTH ++ pubkeyToBytes (readPubkey s (keyPtr cfg)) ++ [bump] ++
        pubkeyToBytes (readPubkey s progId) ++ pdaMarkerBytes := by
    have hRd64Out (st : SvmState) (p q val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
        (hq : q.toNat + 8 ≤ 2 ^ 64) (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
        (st.writeU64 p val).readU64 q = st.readU64 q :=
      readU64_eq_of_memEqRange hq (fun x hx => mem_writeU64_outside_span st p x val hp (fun hin => by
        unfold inSpan at hx hin
        change q.toNat ≤ x.toNat ∧ x.toNat < q.toNat + 8 at hx
        change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hin
        omega))
    have hRdBytesAgree (st : SvmState) (p : Ptr) (n : Nat)
        (hEq : ∀ k : Nat, k < n → st.mem (p + UInt64.ofNat k) = s.mem (p + UInt64.ofNat k)) :
        st.readBytes p n = s.readBytes p n := by
      induction n generalizing p with
      | zero => rfl
      | succ n ih =>
        simp only [SvmState.readBytes, List.cons.injEq]
        refine ⟨by
          have h0 := hEq 0 (Nat.zero_lt_succ n)
          change st.mem (p + 0) = s.mem (p + 0) at h0
          rwa [u64_add_0] at h0, ih (p + 1) (fun k hk => ?_)⟩
        have hA : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := by
          rw [u64_add_assoc]
          congr 1
          apply UInt64.toNat_inj.mp
          simp [UInt64.toNat_add, Nat.add_comm]
        rw [hA]
        exact hEq (k + 1) (Nat.succ_lt_succ hk)
    have hRd16_v0 : s16.readU64 (STACK_MEM_HI - 144 + 32) = STACK_MEM_HI - 144 := by
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs11, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs10, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs9, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs8, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs7, u64_add_0, readU64_writeU64_same']
    have hRd16_l0 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 8) = 4 := by
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs11, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs10, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs9, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs8, readU64_writeU64_same']
    have hRd16_v1 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16) = keyPtr cfg := by
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs11, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs10, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs9, readU64_writeU64_same']
    have hRd16_l1 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 8) = 32 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 8 = STACK_MEM_HI - 144 + 32 + 24 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs11, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs10, readU64_writeU64_same']
    have hRd16_v2 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16) = STACK_MEM_HI - 144 + 4 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 = STACK_MEM_HI - 144 + 32 + 32 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs11, readU64_writeU64_same']
    have hRd16_l2 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16 + 8) = 1 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 + 8 = STACK_MEM_HI - 144 + 32 + 40 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs12, readU64_writeU64_same']
    have hRd16_v3 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16 + 16) = progId := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 = STACK_MEM_HI - 144 + 32 + 48 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs13, readU64_writeU64_same']
    have hRd16_l3 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 8) = 32 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 8 = STACK_MEM_HI - 144 + 32 + 56 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs15, hRd64Out _ _ _ _ (by decide) (by decide) (by decide),
        hs14, readU64_writeU64_same']
    have hRd16_v4 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 16) = STACK_MEM_HI - 144 + 8 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 16 = STACK_MEM_HI - 144 + 32 + 64 by decide]
      rw [hs16, hRd64Out _ _ _ _ (by decide) (by decide) (by decide), hs15, readU64_writeU64_same']
    have hRd16_l4 : s16.readU64 (STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 16 + 8) = 21 := by
      rw [show STACK_MEM_HI - 144 + 32 + 16 + 16 + 16 + 16 + 8 = STACK_MEM_HI - 144 + 32 + 72 by decide]
      rw [hs16, readU64_writeU64_same']
    have hS16Low : ∀ x : UInt64, x.toNat < (STACK_MEM_HI - 144 + 32).toNat → s16.mem x = s6.mem x := by
      intro x hx
      have hOut (st : SvmState) (p val : UInt64) (hp : (STACK_MEM_HI - 144 + 32).toNat ≤ p.toNat)
          (hpHi : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p val).mem x = st.mem x :=
        mem_writeU64_outside_span st p x val hpHi (fun hin => by
          unfold inSpan at hin
          omega)
      rw [hs16, hOut _ _ _ (by decide) (by decide), hs15, hOut _ _ _ (by decide) (by decide),
        hs14, hOut _ _ _ (by decide) (by decide), hs13, hOut _ _ _ (by decide) (by decide),
        hs12, hOut _ _ _ (by decide) (by decide), hs11, hOut _ _ _ (by decide) (by decide),
        hs10, hOut _ _ _ (by decide) (by decide), hs9, hOut _ _ _ (by decide) (by decide),
        hs8, hOut _ _ _ (by decide) (by decide), hs7, hOut _ _ _ (by decide) (by decide)]
    have hSl0 : s16.readBytes (STACK_MEM_HI - 144) 4 = u32ToLeBytes TAG_REW_AUTH := by
      have hOut8 (st : SvmState) (p : UInt64) (val : UInt8)
          (hd : (STACK_MEM_HI - 144).toNat + 4 ≤ p.toNat) (x : UInt64)
          (hx : inSpan (STACK_MEM_HI - 144) 4 x) : (st.writeU8 p val).mem x = st.mem x :=
        mem_writeU8_ne st p x val (fun h => by
          have := congrArg UInt64.toNat h
          unfold inSpan at hx
          change (STACK_MEM_HI - 144).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144).toNat + 4 at hx
          omega)
      have hOut32 (st : SvmState) (p : UInt64) (val : UInt32) (hp : p.toNat + 4 ≤ 2 ^ 64)
          (hd : (STACK_MEM_HI - 144).toNat + 4 ≤ p.toNat) (x : UInt64)
          (hx : inSpan (STACK_MEM_HI - 144) 4 x) : (st.writeU32 p val).mem x = st.mem x :=
        mem_writeU32_outside_span st p x val hp (fun hin => by
          unfold inSpan at hx hin
          change (STACK_MEM_HI - 144).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144).toNat + 4 at hx
          change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 4 at hin
          omega)
      have hOut64 (st : SvmState) (p val : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64)
          (hd : (STACK_MEM_HI - 144).toNat + 4 ≤ p.toNat) (x : UInt64)
          (hx : inSpan (STACK_MEM_HI - 144) 4 x) : (st.writeU64 p val).mem x = st.mem x :=
        mem_writeU64_outside_span st p x val hp (fun hin => by
          unfold inSpan at hx hin
          change (STACK_MEM_HI - 144).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144).toNat + 4 at hx
          change p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + 8 at hin
          omega)
      have hEq1 : s16.readU32 (STACK_MEM_HI - 144) = TAG_REW_AUTH := by
        have hR := readU32_eq_of_memEqRange (s1 := s16) (s2 := s1) (a := STACK_MEM_HI - 144) (by decide)
          (fun x hx => by
            have hLo : x.toNat < (STACK_MEM_HI - 144 + 32).toNat := by
              unfold inSpan at hx
              change (STACK_MEM_HI - 144).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144).toNat + 4 at hx
              have : (STACK_MEM_HI - 144).toNat + 4 ≤ (STACK_MEM_HI - 144 + 32).toNat := by decide
              omega
            rw [hS16Low x hLo, hs6, hOut8 _ _ _ (by decide) x hx, hs5, hOut32 _ _ _ (by decide) (by decide) x hx,
              hs4, hOut64 _ _ _ (by decide) (by decide) x hx, hs3, hOut64 _ _ _ (by decide) (by decide) x hx,
              hs2, hOut8 _ _ _ (by decide) x hx])
        rw [hR, hs1, u64_add_0, readU32_writeU32_same]
      rw [SvmState.readBytes_eq_memReadBytes, memReadBytes_4_eq_u32ToLeBytes, memReadU32_eq_readU32, hEq1]
    have hSl2 : s16.readBytes (STACK_MEM_HI - 144 + 4) 1 = [bump] := by
      have hM : s16.mem (STACK_MEM_HI - 144 + 4) = bump := by
        rw [hS16Low _ (by decide), hs6, mem_writeU8_ne _ _ _ _ (by decide),
          hs5, mem_writeU32_outside_span _ _ _ _ (by decide) (fun hin => by
            unfold inSpan at hin
            have : (STACK_MEM_HI - 144 + 4).toNat < (STACK_MEM_HI - 144 + 24).toNat := by decide
            omega),
          hs4, mem_writeU64_outside_span _ _ _ _ (by decide) (fun hin => by
            unfold inSpan at hin
            have : (STACK_MEM_HI - 144 + 4).toNat < (STACK_MEM_HI - 144 + 16).toNat := by decide
            omega),
          hs3, mem_writeU64_outside_span _ _ _ _ (by decide) (fun hin => by
            unfold inSpan at hin
            have : (STACK_MEM_HI - 144 + 4).toNat < (STACK_MEM_HI - 144 + 8).toNat := by decide
            omega),
          hs2]
        simp [SvmState.writeU8]
      simp [SvmState.readBytes, SvmState.readU8, hM]
    have hSl4 : s16.readBytes (STACK_MEM_HI - 144 + 8) 21 = pdaMarkerBytes := by
      have hB1 : s16.readU64 (STACK_MEM_HI - 144 + 8) = 0x446d6172676f7250 := by
        have hR := readU64_eq_of_memEqRange (s1 := s16) (s2 := s3) (a := STACK_MEM_HI - 144 + 8) (by decide)
          (fun x hx => by
            unfold inSpan at hx
            change (STACK_MEM_HI - 144 + 8).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144 + 8).toNat + 8 at hx
            have hLo : x.toNat < (STACK_MEM_HI - 144 + 32).toNat := by
              have : (STACK_MEM_HI - 144 + 8).toNat + 8 ≤ (STACK_MEM_HI - 144 + 32).toNat := by decide
              omega
            have hLt16 : (STACK_MEM_HI - 144 + 8).toNat + 8 ≤ (STACK_MEM_HI - 144 + 16).toNat := by decide
            have hLt24 : (STACK_MEM_HI - 144 + 8).toNat + 8 ≤ (STACK_MEM_HI - 144 + 24).toNat := by decide
            have hLt28 : (STACK_MEM_HI - 144 + 8).toNat + 8 ≤ (STACK_MEM_HI - 144 + 28).toNat := by decide
            rw [hS16Low x hLo, hs6, mem_writeU8_ne _ _ _ _ (fun h => by
                have := congrArg UInt64.toNat h
                omega),
              hs5, mem_writeU32_outside_span _ _ _ _ (by decide) (fun hin => by
                unfold inSpan at hin
                omega),
              hs4, mem_writeU64_outside_span _ _ _ _ (by decide) (fun hin => by
                unfold inSpan at hin
                omega)])
        rw [hR, hs3, readU64_writeU64_same']
      have hB2 : s16.readU64 (STACK_MEM_HI - 144 + 16) = 0x6441646576697265 := by
        have hR := readU64_eq_of_memEqRange (s1 := s16) (s2 := s4) (a := STACK_MEM_HI - 144 + 16) (by decide)
          (fun x hx => by
            unfold inSpan at hx
            change (STACK_MEM_HI - 144 + 16).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144 + 16).toNat + 8 at hx
            have hLo : x.toNat < (STACK_MEM_HI - 144 + 32).toNat := by
              have : (STACK_MEM_HI - 144 + 16).toNat + 8 ≤ (STACK_MEM_HI - 144 + 32).toNat := by decide
              omega
            have hLt24 : (STACK_MEM_HI - 144 + 16).toNat + 8 ≤ (STACK_MEM_HI - 144 + 24).toNat := by decide
            have hLt28 : (STACK_MEM_HI - 144 + 16).toNat + 8 ≤ (STACK_MEM_HI - 144 + 28).toNat := by decide
            rw [hS16Low x hLo, hs6, mem_writeU8_ne _ _ _ _ (fun h => by
                have := congrArg UInt64.toNat h
                omega),
              hs5, mem_writeU32_outside_span _ _ _ _ (by decide) (fun hin => by
                unfold inSpan at hin
                omega)])
        rw [hR, hs4, readU64_writeU64_same']
      have hB3 : s16.readU32 (STACK_MEM_HI - 144 + 24) = 0x73657264 := by
        have hR := readU32_eq_of_memEqRange (s1 := s16) (s2 := s5) (a := STACK_MEM_HI - 144 + 24) (by decide)
          (fun x hx => by
            unfold inSpan at hx
            change (STACK_MEM_HI - 144 + 24).toNat ≤ x.toNat ∧ x.toNat < (STACK_MEM_HI - 144 + 24).toNat + 4 at hx
            have hLo : x.toNat < (STACK_MEM_HI - 144 + 32).toNat := by
              have : (STACK_MEM_HI - 144 + 24).toNat + 4 ≤ (STACK_MEM_HI - 144 + 32).toNat := by decide
              omega
            have hLt28 : (STACK_MEM_HI - 144 + 24).toNat + 4 ≤ (STACK_MEM_HI - 144 + 28).toNat := by decide
            rw [hS16Low x hLo, hs6, mem_writeU8_ne _ _ _ _ (fun h => by
              have := congrArg UInt64.toNat h
              omega)])
        rw [hR, hs5, readU32_writeU32_same]
      have hB4 : s16.mem (STACK_MEM_HI - 144 + 28) = 115 := by
        rw [hS16Low _ (by decide), hs6]
        simp [SvmState.writeU8]
      have hSplit : ∀ (p : UInt64) (a b : Nat),
          s16.readBytes p (a + b) = s16.readBytes p a ++ s16.readBytes (p + UInt64.ofNat a) b := by
        intro p a b
        induction a generalizing p with
        | zero =>
          simp [SvmState.readBytes]
        | succ k ih =>
          rw [Nat.succ_add, SvmState.readBytes, SvmState.readBytes, List.cons_append, ih (p + 1)]
          congr 2
          rw [show UInt64.ofNat (k + 1) = 1 + UInt64.ofNat k by
            apply UInt64.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            simp [Nat.add_comm]]
          rw [UInt64.add_assoc]
      have hS1 := hSplit (STACK_MEM_HI - 144 + 8) 8 13
      have hS2 := hSplit (STACK_MEM_HI - 144 + 16) 8 5
      have hS3 := hSplit (STACK_MEM_HI - 144 + 24) 4 1
      have hP16 : STACK_MEM_HI - 144 + 8 + UInt64.ofNat 8 = STACK_MEM_HI - 144 + 16 := by decide
      have hP24 : STACK_MEM_HI - 144 + 16 + UInt64.ofNat 8 = STACK_MEM_HI - 144 + 24 := by decide
      have hP28 : STACK_MEM_HI - 144 + 24 + UInt64.ofNat 4 = STACK_MEM_HI - 144 + 28 := by decide
      rw [show (21 : Nat) = 8 + 13 from rfl, hS1, hP16, show (13 : Nat) = 8 + 5 from rfl, hS2, hP24,
        show (5 : Nat) = 4 + 1 from rfl, hS3, hP28,
        SvmState.readBytes_eq_memReadBytes, SvmState.readBytes_eq_memReadBytes,
        SvmState.readBytes_eq_memReadBytes,
        memReadBytes_8_eq_u64ToLeBytes, memReadBytes_8_eq_u64ToLeBytes, memReadBytes_4_eq_u32ToLeBytes,
        memReadU64_eq_readU64, memReadU64_eq_readU64, memReadU32_eq_readU32,
        hB1, hB2, hB3]
      simp only [SvmState.readBytes, SvmState.readU8, hB4]
      decide
    have hSl1 : s16.readBytes (keyPtr cfg) 32 = pubkeyToBytes (readPubkey s (keyPtr cfg)) := by
      rw [hRdBytesAgree s16 (keyPtr cfg) 32 (fun k hk =>
        hAbove16 _ (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega))]
      exact readBytes_eq_pubkeyToBytes
    have hSl3 : s16.readBytes progId 32 = pubkeyToBytes (readPubkey s progId) := by
      rw [hRdBytesAgree s16 progId 32 (fun k hk =>
        hAbove16 _ (by
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega))]
      exact readBytes_eq_pubkeyToBytes
    have hN4 : (4 : UInt64).toNat = 4 := rfl
    have hN32 : (32 : UInt64).toNat = 32 := rfl
    have hN1 : (1 : UInt64).toNat = 1 := rfl
    have hN21 : (21 : UInt64).toNat = 21 := rfl
    simp only [SvmState.readSliceVec, hRd16_v0, hRd16_l0, hRd16_v1, hRd16_l1,
      hRd16_v2, hRd16_l2, hRd16_v3, hRd16_l3, hRd16_v4, hRd16_l4,
      hN4, hN32, hN1, hN21,
      hSl0, hSl1, hSl2, hSl3, hSl4, List.append_nil, List.append_assoc]
  have hAuthRead : readPubkey sSha (keyPtr auth) = readPubkey s (keyPtr auth) :=
    readPubkey_eq_of_mem_agree (s1 := sSha) (s2 := s) (p := keyPtr auth)
      (by omega) (fun x hx => by
        rw [← hs19]
        exact hAbove17 x (by
          unfold inSpanNat at hx
          omega))
  have hDigestPk : readPubkey sSha (STACK_MEM_HI - 144 + 112) =
      expectedRewAuthPda (readPubkey s (keyPtr cfg)) bump (readPubkey s progId) := by
    rw [← bytesToPubkey_readBytes_eq, hDigest, show (5 : UInt64).toNat = 5 from rfl, hReadSlice]
  refine ⟨hSg0, ?_, hAbove17⟩
  rw [← hAuthRead, ← hPkMatch, hDigestPk]

theorem list_ge12 {α : Type} {l : List α} (h : 12 ≤ l.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 r,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r := by
  match l with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: r =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, r, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] =>
    simp at h

theorem nonDup_stride_ge {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) {j : Nat} (hj : j < ms.length)
    (hndj : ((txAccSpecs c ms sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup = false) :
    88 + (c.acctOrEmpty (ms[j]'hj).key).data.size ≤
      ((txAccSpecs c ms sg)[j]'(by
        rw [txAccSpecs_length]
        exact hj)).stride.toNat := by
  have hFj := txAccSpecs_nonDup_fields c ms sg hj hndj
  have hSzLt := hB.2.1 _ (List.getElem_mem hj)
  unfold SerializedAccSpec.stride
  simp only [hndj, Bool.false_eq_true, ↓reduceIte, align8Mask_toNat]
  rw [hFj.2.2.2.2.2.2]
  have hRound : 10300 ≤ ABI.accStrideRoundAdd.toNat := by decide
  have hAdd : (UInt64.ofNat (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.accStrideRoundAdd).toNat =
      (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.accStrideRoundAdd.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hAdd]
  omega

theorem anySlot_stride_pos {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (hB : AgaveTxBounds c ms sg ix) {j : Nat} (hj : j < ms.length) :
    1 ≤ ((txAccSpecs c ms sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).stride.toNat := by
  cases hD : ((txAccSpecs c ms sg)[j]'(by
      rw [txAccSpecs_length]
      exact hj)).isDup with
  | false =>
    have := nonDup_stride_ge hB hj hD
    omega
  | true =>
    unfold SerializedAccSpec.stride
    simp [hD]

theorem nextCursor_of_mem_agree_slot {a q : AccountView} {s0 s1 : SvmState}
    (hAgree : s1.mem a = s0.mem a ∧
      (s0.mem a = ABI.nonDupMarker →
        s1.readU64 (a + ABI.accDataLenOffset) = s0.readU64 (a + ABI.accDataLenOffset)))
    (h0 : nextCursor a s0 = .ok q s0) : nextCursor a s1 = .ok q s1 := by
  unfold AccountView.nextCursor rawLoadU8 at h0 ⊢
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h0 ⊢
  rw [show s1.readU8 a = s0.readU8 a from hAgree.1]
  by_cases hNd : (s0.readU8 a == ABI.nonDupMarker) = true
  · simp only [hNd, ↓reduceIte] at h0 ⊢
    unfold rawLoadU64 at h0 ⊢
    simp only [SolanaM.bind] at h0 ⊢
    rw [hAgree.2 (beq_iff_eq.mp hNd)]
    cases h0
    rfl
  · simp only [hNd, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    cases h0
    rfl

theorem resolveDup_slot_info {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix)
    {k prev : Nat} (hk : k < ms.length) (hprev : prev < ms.length)
    (hNdPrev : ((txAccSpecs c ms sg)[prev]'(by
      rw [txAccSpecs_length]
      exact hprev)).isDup = false)
    (hMark : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = ABI.nonDupMarker ∨
      (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) = UInt8.ofNat prev) :
    let effIdx := if (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) ==
        ABI.nonDupMarker then k else prev
    ∃ hEff : effIdx < ms.length,
      ((txAccSpecs c ms sg)[effIdx]'(by
        rw [txAccSpecs_length]
        exact hEff)).isDup = false ∧
      (ms[effIdx]'hEff).key = (ms[k]'hk).key ∧
      accPtr ACC_MEM_LO (txAccSpecs c ms sg) effIdx =
        (if (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) ==
            ABI.nonDupMarker then accPtr ACC_MEM_LO (txAccSpecs c ms sg) k
          else accPtr ACC_MEM_LO (txAccSpecs c ms sg) prev) := by
  have hv := hB.valid_input pid
  have hLenS : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  rcases hMark with hNd | hDupM
  · have hEq : ((serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) ==
        ABI.nonDupMarker) = true := beq_iff_eq.mpr hNd
    refine ⟨by simp [hEq, hk], ?_, ?_, ?_⟩
    · simp only [hEq, ↓reduceIte]
      exact nonDup_of_marker_on_validInput hv (by omega) hNd
    · simp [hEq]
    · simp [hEq]
  · have hPrevLt255 : prev < 255 := by
      have := hB.1
      omega
    have hNe : (UInt8.ofNat prev == ABI.nonDupMarker) = false := by
      apply beq_false_of_ne
      intro hEq
      have hN := congrArg UInt8.toNat hEq
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hN
      change prev = 255 at hN
      omega
    have hBeq : ((serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) ==
        ABI.nonDupMarker) = false := by
      rw [hDupM]
      exact hNe
    have hSpecK := hv.slotsValid k (by omega)
    have hIsDup : ((txAccSpecs c ms sg)[k]'(by omega)).isDup = true := by
      cases hD : ((txAccSpecs c ms sg)[k]'(by omega)).isDup with
      | true => rfl
      | false =>
        unfold ValidAccSlot at hSpecK
        simp only [hD, Bool.false_eq_true, ↓reduceIte] at hSpecK
        have hMk : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) =
            ABI.nonDupMarker := hSpecK.1
        rw [hDupM] at hMk
        exact absurd (beq_iff_eq.mpr hMk) (by
          rw [hNe]
          decide)
    have hIdxEq : ((txAccSpecs c ms sg)[k]'(by omega)).dupIdx = UInt8.ofNat prev := by
      unfold ValidAccSlot at hSpecK
      simp only [hIsDup, ↓reduceIte] at hSpecK
      have hMk : (serializeTx c ms sg ix pid).mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) =
          ((txAccSpecs c ms sg)[k]'(by omega)).dupIdx := hSpecK.1
      rw [hDupM] at hMk
      exact hMk.symm
    have hKeyEq := (txAccSpecs_dup_key_eq c ms sg hB.1 hk hprev hIsDup hIdxEq).2.1
    refine ⟨by simp [hBeq, hprev], ?_, ?_, ?_⟩
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact hNdPrev
    · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      exact hKeyEq.symm
    · simp [hBeq]

theorem serializeTx_ix_readU64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (hB : AgaveTxBounds c ms sg ix) {off : Nat}
    (hFit : off + 8 ≤ ix.size) :
    (serializeTx c ms sg ix pid).readU64
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat off) =
      byteArrayReadU64 ix off := by
  have hB2 := hB.2.2
  have hv := hB.valid_input pid
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := by
    unfold afterAccsPtr
    exact hv.accPtr_toNat (Nat.le_refl _)
  have hIx8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by
      rw [hAft, h8]
      omega), hAft, h8]
  let p := afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8
  have hAdd (k : Nat) (hk : k < 8) :
      p + UInt64.ofNat off + UInt64.ofNat k = p + UInt64.ofNat (off + k) := by
    rw [u64_add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hB_ (k : Nat) (hk : k < 8) :
      (serializeTx c ms sg ix pid).mem (p + UInt64.ofNat off + UInt64.ofNat k) =
        byteArrayRead ix (off + k) := by
    rw [hAdd k hk]
    exact serializeTx_ix_byte c ms sg ix pid hB2 (by omega)
  unfold SvmState.readU64 SvmState.readU32 byteArrayReadU64 byteArrayReadU32
  have e0 : p + UInt64.ofNat off = p + UInt64.ofNat off + UInt64.ofNat 0 := (u64_add_0 _).symm
  have e4 : p + UInt64.ofNat off + 4 = p + UInt64.ofNat off + UInt64.ofNat 4 := rfl
  have e5 : p + UInt64.ofNat off + 4 + 1 = p + UInt64.ofNat off + UInt64.ofNat 5 := by
    rw [u64_add_assoc]
    rfl
  have e6 : p + UInt64.ofNat off + 4 + 2 = p + UInt64.ofNat off + UInt64.ofNat 6 := by
    rw [u64_add_assoc]
    rfl
  have e7 : p + UInt64.ofNat off + 4 + 3 = p + UInt64.ofNat off + UInt64.ofNat 7 := by
    rw [u64_add_assoc]
    rfl
  rw [e5, e6, e7, e4, show p + UInt64.ofNat off + 1 = p + UInt64.ofNat off + UInt64.ofNat 1 from rfl,
    show p + UInt64.ofNat off + 2 = p + UInt64.ofNat off + UInt64.ofNat 2 from rfl,
    show p + UInt64.ofNat off + 3 = p + UInt64.ofNat off + UInt64.ofNat 3 from rfl]
  rw [hB_ 1 (by decide), hB_ 2 (by decide), hB_ 3 (by decide), hB_ 4 (by decide),
    hB_ 5 (by decide), hB_ 6 (by decide), hB_ 7 (by decide)]
  rw [e0, hB_ 0 (by decide), Nat.add_zero]

theorem initReward_writes_exact {cfg : AccountView} {s0 sPost : SvmState}
    {bump burnMode qDec tDec : UInt8}
    {kPerc kDex kMkt kQMint kQVault kTMint kTEscrow kTTok : Ptr}
    {mktId epSlots minBatch initRate : UInt64}
    {sinkStep : SolanaM Unit} {kSinkOpt : Option Ptr}
    (hCfgHi : (dataPtr cfg).toNat + 408 < 2 ^ 64)
    (hD : ∀ p, (p = kPerc ∨ p = kDex ∨ p = kMkt ∨ p = kQMint ∨ p = kQVault ∨
        p = kTMint ∨ p = kTEscrow ∨ p = kTTok) →
      spansDisjoint (dataPtr cfg) 408 p 32 ∧ p.toNat + 32 ≤ 2 ^ 64)
    (hSinkSpec : ∀ s14 s15,
      (∀ x, ¬ inSpan (dataPtr cfg) 408 x → s14.mem x = s0.mem x) →
      sinkStep s14 = .ok () s15 →
      (∀ x, ¬ inSpan (dataPtr cfg + RewOff.burnSinkTok) 32 x → s15.mem x = s14.mem x) ∧
      (∀ kSink, kSinkOpt = some kSink →
        readPubkey s15 (dataPtr cfg + RewOff.burnSinkTok) = readPubkey s0 kSink))
    (hRun : (do
      let cData := dataPtr cfg
      CPI.zeroWords cData 0 (RewOff.size >>> 3)
      storeU32 cData RewOff.magic MAGIC_REWARD
      storeU8 cData RewOff.pdaBump bump
      storeU8 cData RewOff.burnMode burnMode
      storeU8 cData RewOff.quoteDecimals qDec
      storeU8 cData RewOff.targetDecimals tDec
      pubkeyCopy (cData + RewOff.percProg) kPerc
      pubkeyCopy (cData + RewOff.dex) kDex
      pubkeyCopy (cData + RewOff.market) kMkt
      storeU64 cData RewOff.marketId mktId
      pubkeyCopy (cData + RewOff.quoteMint) kQMint
      pubkeyCopy (cData + RewOff.quoteVault) kQVault
      pubkeyCopy (cData + RewOff.targetMint) kTMint
      pubkeyCopy (cData + RewOff.targetEscrow) kTEscrow
      pubkeyCopy (cData + RewOff.targetTokProg) kTTok
      sinkStep
      storeU64 cData RewOff.epochSlots epSlots
      storeU64 cData RewOff.minBatchQuote minBatch
      storeU64 cData RewOff.reserveRateE6 initRate) s0 = .ok () sPost) :
    (∀ x : UInt64, ¬ inSpan (dataPtr cfg) 408 x → sPost.mem x = s0.mem x) ∧
    sPost.readU32 (dataPtr cfg + RewOff.magic) = MAGIC_REWARD ∧
    sPost.readU8 (dataPtr cfg + RewOff.pdaBump) = bump ∧
    sPost.readU8 (dataPtr cfg + RewOff.burnMode) = burnMode ∧
    readPubkey sPost (dataPtr cfg + RewOff.percProg) = readPubkey s0 kPerc ∧
    readPubkey sPost (dataPtr cfg + RewOff.dex) = readPubkey s0 kDex ∧
    readPubkey sPost (dataPtr cfg + RewOff.market) = readPubkey s0 kMkt ∧
    sPost.readU64 (dataPtr cfg + RewOff.marketId) = mktId ∧
    readPubkey sPost (dataPtr cfg + RewOff.quoteMint) = readPubkey s0 kQMint ∧
    readPubkey sPost (dataPtr cfg + RewOff.quoteVault) = readPubkey s0 kQVault ∧
    readPubkey sPost (dataPtr cfg + RewOff.targetMint) = readPubkey s0 kTMint ∧
    readPubkey sPost (dataPtr cfg + RewOff.targetEscrow) = readPubkey s0 kTEscrow ∧
    readPubkey sPost (dataPtr cfg + RewOff.targetTokProg) = readPubkey s0 kTTok ∧
    sPost.readU64 (dataPtr cfg + RewOff.epochSlots) = epSlots ∧
    sPost.readU64 (dataPtr cfg + RewOff.minBatchQuote) = minBatch ∧
    sPost.readU64 (dataPtr cfg + RewOff.reserveRateE6) = initRate ∧
    sPost.readU64 (dataPtr cfg + RewOff.activeEpochId) = 0 ∧
    sPost.readU64 (dataPtr cfg + RewOff.activeQuote) = 0 ∧
    sPost.readU64 (dataPtr cfg + RewOff.rolloverQuote) = 0 ∧
    sPost.readU64 (dataPtr cfg + RewOff.pendingClaims) = 0 ∧
    (∀ kSink, kSinkOpt = some kSink →
      readPubkey sPost (dataPtr cfg + RewOff.burnSinkTok) = readPubkey s0 kSink) := by
  have hOff (o : UInt64) (ho : o.toNat ≤ 408) : (dataPtr cfg + o).toNat = (dataPtr cfg).toNat + o.toNat :=
    u64_add_toNat_noWrap (by omega)
  have hStepW64 (st : SvmState) (off val : UInt64) (ho : off.toNat + 8 ≤ 408) :
      (∀ x, ¬ inSpan (dataPtr cfg + off) 8 x → (st.writeU64 (dataPtr cfg + off) val).mem x = st.mem x) ∧
      (st.writeU64 (dataPtr cfg + off) val).readU64 (dataPtr cfg + off) = val :=
    ⟨fun x hx => mem_writeU64_outside_span st _ x val (by
      have := hOff off (by omega)
      omega) hx, readU64_writeU64_same' _ _ _⟩
  have hPkCopy (st st' : SvmState) (off : UInt64) (src : Ptr) (ho : off.toNat + 32 ≤ 408)
      (hSrcD : spansDisjoint (dataPtr cfg) 408 src 32 ∧ src.toNat + 32 ≤ 2 ^ 64)
      (hMem0 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → st.mem x = s0.mem x)
      (hPc : pubkeyCopy (dataPtr cfg + off) src st = .ok () st') :
      (∀ x, ¬ inSpan (dataPtr cfg + off) 32 x → st'.mem x = st.mem x) ∧
      readPubkey st' (dataPtr cfg + off) = readPubkey s0 src := by
    have hO := hOff off (by omega)
    have hSubD : spansDisjoint (dataPtr cfg + off) 32 src 32 := by
      have hSD := hSrcD.1
      unfold spansDisjoint at hSD ⊢
      change (dataPtr cfg).toNat + 408 ≤ src.toNat ∨ src.toNat + 32 ≤ (dataPtr cfg).toNat at hSD
      change (dataPtr cfg + off).toNat + 32 ≤ src.toNat ∨ src.toNat + 32 ≤ (dataPtr cfg + off).toNat
      omega
    have hEq := (pubkeyCopy_ok_iff (dataPtr cfg + off) src st st' hSubD (by omega) hSrcD.2).mp hPc
    have hSrcEq : readPubkey st src = readPubkey s0 src :=
      readPubkey_eq_of_mem_agree (by omega) (fun x hx => hMem0 x (fun hin => by
        have hSD := hSrcD.1
        unfold spansDisjoint at hSD
        unfold inSpan at hin
        unfold inSpanNat at hx
        change (dataPtr cfg).toNat + 408 ≤ src.toNat ∨ src.toNat + 32 ≤ (dataPtr cfg).toNat at hSD
        change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408 at hin
        omega))
    have hNotOverlap : ∀ x, ¬ inSpan (dataPtr cfg + off) 32 x → st'.mem x = st.mem x := by
      intro x hx
      rw [hEq]
      exact mem_writePubkey_outside_span st (dataPtr cfg + off) x (readPubkey st src) (by omega) hx
    have hRd : readPubkey st' (dataPtr cfg + off) = readPubkey st src := by
      rw [hEq]
      exact readPubkey_writePubkey_same st (dataPtr cfg + off) (readPubkey st src) (by omega)
    exact ⟨hNotOverlap, hRd.trans hSrcEq⟩
  rcases (bind_ok_iff ..).mp hRun with ⟨_, sZ, hZw, hRun⟩
  have hzExact := CPI.zeroWords_exact (dataPtr cfg) 0 (RewOff.size >>> 3) s0 sZ
    (show (dataPtr cfg).toNat + (0 : UInt64).toNat + (RewOff.size >>> 3).toNat * 8 < 2 ^ 64 by
      change (dataPtr cfg).toNat + 0 + 51 * 8 < 2 ^ 64
      omega) hZw
  have hZOut : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → sZ.mem x = s0.mem x := by
    intro x hx
    apply hzExact.2.2 x
    unfold inSpan at hx
    change ¬ ((dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408) at hx
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have h51 : (RewOff.size >>> 3).toNat = 51 := rfl
    rw [h0n, h51]
    omega
  have hZZero : ∀ x, inSpan (dataPtr cfg) 408 x → sZ.mem x = 0 := by
    intro x hx
    unfold inSpan at hx
    change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408 at hx
    have h0n : (0 : UInt64).toNat = 0 := rfl
    have h51 : (RewOff.size >>> 3).toNat = 51 := rfl
    exact hzExact.2.1 x (by
      rw [h0n]
      omega) (by
      rw [h0n, h51]
      omega)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s1, h1, hRun⟩
  have hs1 := rew_st32_elim h1
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s2, h2, hRun⟩
  have hs2 := rew_st8_elim h2
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s3, h3, hRun⟩
  have hs3 := rew_st8_elim h3
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s4, h4, hRun⟩
  have hs4 := rew_st8_elim h4
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s5, h5, hRun⟩
  have hs5 := rew_st8_elim h5
  have hFr5 : ∀ x, ¬ inSpan (dataPtr cfg) 8 x → s5.mem x = sZ.mem x := by
    intro x hx
    unfold inSpan at hx
    change ¬ ((dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 8) at hx
    have h4 := hOff 4 (by decide)
    have h5o := hOff 5 (by decide)
    have h6 := hOff 6 (by decide)
    have h7 := hOff 7 (by decide)
    have h4n : (4 : UInt64).toNat = 4 := rfl
    have h5n : (5 : UInt64).toNat = 5 := rfl
    have h6n : (6 : UInt64).toNat = 6 := rfl
    have h7n : (7 : UInt64).toNat = 7 := rfl
    rw [hs5, mem_writeU8_ne _ _ _ _ (fun h => hx (by
        rw [h]
        change (dataPtr cfg).toNat ≤ (dataPtr cfg + 7).toNat ∧ (dataPtr cfg + 7).toNat < (dataPtr cfg).toNat + 8
        omega)),
      hs4, mem_writeU8_ne _ _ _ _ (fun h => hx (by
        rw [h]
        change (dataPtr cfg).toNat ≤ (dataPtr cfg + 6).toNat ∧ (dataPtr cfg + 6).toNat < (dataPtr cfg).toNat + 8
        omega)),
      hs3, mem_writeU8_ne _ _ _ _ (fun h => hx (by
        rw [h]
        change (dataPtr cfg).toNat ≤ (dataPtr cfg + 5).toNat ∧ (dataPtr cfg + 5).toNat < (dataPtr cfg).toNat + 8
        omega)),
      hs2, mem_writeU8_ne _ _ _ _ (fun h => hx (by
        rw [h]
        change (dataPtr cfg).toNat ≤ (dataPtr cfg + 4).toNat ∧ (dataPtr cfg + 4).toNat < (dataPtr cfg).toNat + 8
        omega)),
      hs1, show RewOff.magic = 0 from rfl, u64_add_0, mem_writeU32_outside_span _ _ _ _ (by omega) (fun hin => hx (by
        unfold inSpan at hin
        change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 4 at hin
        omega))]
  have hOut5 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s5.mem x = s0.mem x := fun x hx =>
    (hFr5 x (fun h => hx (by
      unfold inSpan at h ⊢
      change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 8 at h
      change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
      omega))).trans (hZOut x hx)
  have hIn408 (off len : UInt64) (ho : off.toNat + len.toNat ≤ 408) (x : UInt64)
      (h : inSpan (dataPtr cfg + off) len x) : inSpan (dataPtr cfg) 408 x := by
    have hO := hOff off (by omega)
    unfold inSpan at h ⊢
    change (dataPtr cfg).toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408
    omega
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s6, h6, hRun⟩
  obtain ⟨hFr6, hRd6⟩ := hPkCopy s5 s6 RewOff.percProg kPerc (by decide)
    (hD _ (Or.inl rfl)) hOut5 h6
  have hOut6 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s6.mem x = s0.mem x := fun x hx =>
    (hFr6 x (fun h => hx (hIn408 RewOff.percProg 32 (by decide) x h))).trans (hOut5 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s7, h7, hRun⟩
  obtain ⟨hFr7, hRd7⟩ := hPkCopy s6 s7 RewOff.dex kDex (by decide)
    (hD _ (Or.inr (Or.inl rfl))) hOut6 h7
  have hOut7 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s7.mem x = s0.mem x := fun x hx =>
    (hFr7 x (fun h => hx (hIn408 RewOff.dex 32 (by decide) x h))).trans (hOut6 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s8, h8, hRun⟩
  obtain ⟨hFr8, hRd8⟩ := hPkCopy s7 s8 RewOff.market kMkt (by decide)
    (hD _ (Or.inr (Or.inr (Or.inl rfl)))) hOut7 h8
  have hOut8 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s8.mem x = s0.mem x := fun x hx =>
    (hFr8 x (fun h => hx (hIn408 RewOff.market 32 (by decide) x h))).trans (hOut7 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s9, h9, hRun⟩
  have hs9 := rew_st64_elim h9
  have hFr9 : ∀ x, ¬ inSpan (dataPtr cfg + RewOff.marketId) 8 x → s9.mem x = s8.mem x := fun x hx =>
    hs9 ▸ (hStepW64 s8 RewOff.marketId mktId (by decide)).1 x hx
  have hOut9 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s9.mem x = s0.mem x := fun x hx =>
    (hFr9 x (fun h => hx (hIn408 RewOff.marketId 8 (by decide) x h))).trans (hOut8 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s10, h10, hRun⟩
  obtain ⟨hFr10, hRd10⟩ := hPkCopy s9 s10 RewOff.quoteMint kQMint (by decide)
    (hD _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hOut9 h10
  have hOut10 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s10.mem x = s0.mem x := fun x hx =>
    (hFr10 x (fun h => hx (hIn408 RewOff.quoteMint 32 (by decide) x h))).trans (hOut9 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s11, h11, hRun⟩
  obtain ⟨hFr11, hRd11⟩ := hPkCopy s10 s11 RewOff.quoteVault kQVault (by decide)
    (hD _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hOut10 h11
  have hOut11 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s11.mem x = s0.mem x := fun x hx =>
    (hFr11 x (fun h => hx (hIn408 RewOff.quoteVault 32 (by decide) x h))).trans (hOut10 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s12, h12, hRun⟩
  obtain ⟨hFr12, hRd12⟩ := hPkCopy s11 s12 RewOff.targetMint kTMint (by decide)
    (hD _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hOut11 h12
  have hOut12 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s12.mem x = s0.mem x := fun x hx =>
    (hFr12 x (fun h => hx (hIn408 RewOff.targetMint 32 (by decide) x h))).trans (hOut11 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s13, h13, hRun⟩
  obtain ⟨hFr13, hRd13⟩ := hPkCopy s12 s13 RewOff.targetEscrow kTEscrow (by decide)
    (hD _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hOut12 h13
  have hOut13 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s13.mem x = s0.mem x := fun x hx =>
    (hFr13 x (fun h => hx (hIn408 RewOff.targetEscrow 32 (by decide) x h))).trans (hOut12 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s14, h14, hRun⟩
  obtain ⟨hFr14, hRd14⟩ := hPkCopy s13 s14 RewOff.targetTokProg kTTok (by decide)
    (hD _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) hOut13 h14
  have hOut14 : ∀ x, ¬ inSpan (dataPtr cfg) 408 x → s14.mem x = s0.mem x := fun x hx =>
    (hFr14 x (fun h => hx (hIn408 RewOff.targetTokProg 32 (by decide) x h))).trans (hOut13 x hx)
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s15, h15, hRun⟩
  have hS15Spec := hSinkSpec s14 s15 hOut14 h15
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s16, h16, hRun⟩
  have hs16 := rew_st64_elim h16
  rcases (bind_ok_iff ..).mp hRun with ⟨_, s17, h17, h18⟩
  have hs17 := rew_st64_elim h17
  have hs18 := rew_st64_elim h18
  have hPostFr : ∀ (lo hi : Nat) (x : UInt64),
      lo ≤ hi → (dataPtr cfg).toNat + lo ≤ x.toNat → x.toNat < (dataPtr cfg).toNat + hi →
      (hi ≤ 328 ∨ 352 ≤ lo) → sPost.mem x = s15.mem x := by
    intro lo hi x hle hx1 hx2 hDis
    have h328 := hOff RewOff.epochSlots (by decide)
    have h336 := hOff RewOff.minBatchQuote (by decide)
    have h344 := hOff RewOff.reserveRateE6 (by decide)
    have h8n : (8 : UInt64).toNat = 8 := rfl
    have he1 : RewOff.epochSlots.toNat = 328 := rfl
    have he2 : RewOff.minBatchQuote.toNat = 336 := rfl
    have he3 : RewOff.reserveRateE6.toNat = 344 := rfl
    rw [hs18, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
        unfold inSpan at hin
        omega),
      hs17, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
        unfold inSpan at hin
        omega),
      hs16, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
        unfold inSpan at hin
        omega)]
  have hOutAll : ∀ x : UInt64, ¬ inSpan (dataPtr cfg) 408 x → sPost.mem x = s0.mem x := by
    intro x hx
    rw [hs18, (hStepW64 _ _ _ (by decide)).1 x (fun hin => hx (hIn408 RewOff.reserveRateE6 8 (by decide) x hin)),
      hs17, (hStepW64 _ _ _ (by decide)).1 x (fun hin => hx (hIn408 RewOff.minBatchQuote 8 (by decide) x hin)),
      hs16, (hStepW64 _ _ _ (by decide)).1 x (fun hin => hx (hIn408 RewOff.epochSlots 8 (by decide) x hin)),
      hS15Spec.1 x (fun hin => hx (hIn408 RewOff.burnSinkTok 32 (by decide) x hin))]
    exact hOut14 x hx
  have hNotBetween (x : UInt64) (a b : Nat) (hx : (dataPtr cfg).toNat + a ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + b)
      (c d : UInt64) (hcd : b ≤ c.toNat ∨ c.toNat + d.toNat ≤ a) (hc : c.toNat ≤ 408) :
      ¬ inSpan (dataPtr cfg + c) d x := by
    intro hin
    have hco := hOff c hc
    unfold inSpan at hin
    omega
  have hPostEqS (a b : Nat) (hab : a ≤ b) (hb : b ≤ 408)
      (h15_ : b ≤ 264 ∨ 296 ≤ a) (h14_ : b ≤ 232 ∨ 264 ≤ a) (h13_ : b ≤ 200 ∨ 232 ≤ a)
      (h12_ : b ≤ 168 ∨ 200 ≤ a) (h11_ : b ≤ 136 ∨ 168 ≤ a) (h10_ : b ≤ 104 ∨ 136 ≤ a)
      (h9_ : b ≤ 400 ∨ 408 ≤ a) (h8_ : b ≤ 72 ∨ 104 ≤ a) (h7_ : b ≤ 40 ∨ 72 ≤ a)
      (h6_ : b ≤ 8 ∨ 40 ≤ a) (hP : b ≤ 328 ∨ 352 ≤ a)
      (x : UInt64) (hx : (dataPtr cfg).toNat + a ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + b) :
      sPost.mem x = s5.mem x := by
    rw [hPostFr a b x hab hx.1 hx.2 hP,
      hS15Spec.1 x (hNotBetween x a b hx 264 32 h15_ (by decide)),
      hFr14 x (hNotBetween x a b hx 232 32 h14_ (by decide)),
      hFr13 x (hNotBetween x a b hx 200 32 h13_ (by decide)),
      hFr12 x (hNotBetween x a b hx 168 32 h12_ (by decide)),
      hFr11 x (hNotBetween x a b hx 136 32 h11_ (by decide)),
      hFr10 x (hNotBetween x a b hx 104 32 h10_ (by decide)),
      hFr9 x (hNotBetween x a b hx 400 8 h9_ (by decide)),
      hFr8 x (hNotBetween x a b hx 72 32 h8_ (by decide)),
      hFr7 x (hNotBetween x a b hx 40 32 h7_ (by decide)),
      hFr6 x (hNotBetween x a b hx 8 32 h6_ (by decide))]
  have hPostPk (off : UInt64) (ho : off.toNat + 32 ≤ 408) (st : SvmState)
      (hEq : ∀ x, (dataPtr cfg).toNat + off.toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + (off.toNat + 32) →
        sPost.mem x = st.mem x) :
      readPubkey sPost (dataPtr cfg + off) = readPubkey st (dataPtr cfg + off) := by
    have hO := hOff off (by omega)
    exact readPubkey_eq_of_mem_agree (by omega) (fun x hx => by
      unfold inSpanNat at hx
      exact hEq x (by omega))
  have hZero64 (off : UInt64) (ho1 : 352 ≤ off.toNat) (ho2 : off.toNat + 8 ≤ 400) :
      sPost.readU64 (dataPtr cfg + off) = 0 := by
    have hO := hOff off (by omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h408 : (408 : UInt64).toNat = 408 := rfl
    have hAll0 : ∀ x, inSpan (dataPtr cfg + off) 8 x → sPost.mem x = 0 := by
      intro x hx
      unfold inSpan at hx
      have hx' : (dataPtr cfg).toNat + off.toNat ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + (off.toNat + 8) := by
        omega
      rw [hPostEqS off.toNat (off.toNat + 8) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) x hx',
        hFr5 x (fun h => by
          unfold inSpan at h
          omega)]
      exact hZZero x (by
        unfold inSpan
        omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := { sPost with mem := fun _ => 0 })
      (a := dataPtr cfg + off) (by omega) (fun x hx => hAll0 x hx)
    rw [hEq]
    simp [SvmState.readU64, SvmState.readU32]
  refine ⟨hOutAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hZero64 RewOff.activeEpochId (by decide) (by decide),
    hZero64 RewOff.activeQuote (by decide) (by decide),
    hZero64 RewOff.rolloverQuote (by decide) (by decide),
    hZero64 RewOff.pendingClaims (by decide) (by decide), ?_⟩
  · have hEq : ∀ x, inSpan (dataPtr cfg) 4 x → sPost.mem x = s1.mem x := by
      intro x hx
      unfold inSpan at hx
      have h4n : (4 : UInt64).toNat = 4 := rfl
      have h4o : RewOff.pdaBump.toNat = 4 := rfl
      have h5o : RewOff.burnMode.toNat = 5 := rfl
      have h6o : RewOff.quoteDecimals.toNat = 6 := rfl
      have h7o : RewOff.targetDecimals.toNat = 7 := rfl
      have hx' : (dataPtr cfg).toNat + 0 ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 4 := by omega
      rw [hPostEqS 0 4 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
        (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
        (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
        (Or.inl (by decide)) x hx']
      have h4 := hOff RewOff.pdaBump (by decide)
      have h5 := hOff RewOff.burnMode (by decide)
      have h6 := hOff RewOff.quoteDecimals (by decide)
      have h7 := hOff RewOff.targetDecimals (by decide)
      rw [hs5, mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        hs4, mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        hs3, mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega),
        hs2, mem_writeU8_ne _ _ _ _ (fun h => by
          have := congrArg UInt64.toNat h
          omega)]
    rw [show RewOff.magic = 0 from rfl, u64_add_0]
    have hR := readU32_eq_of_memEqRange (a := dataPtr cfg) (by omega) hEq
    rw [hR, hs1, show RewOff.magic = 0 from rfl, u64_add_0, readU32_writeU32_same]
  · have h4o : RewOff.pdaBump.toNat = 4 := rfl
    have h5o : RewOff.burnMode.toNat = 5 := rfl
    have h6o : RewOff.quoteDecimals.toNat = 6 := rfl
    have h7o : RewOff.targetDecimals.toNat = 7 := rfl
    have h4 := hOff RewOff.pdaBump (by decide)
    have h5 := hOff RewOff.burnMode (by decide)
    have h6 := hOff RewOff.quoteDecimals (by decide)
    have h7 := hOff RewOff.targetDecimals (by decide)
    change sPost.mem (dataPtr cfg + RewOff.pdaBump) = bump
    rw [hPostEqS 4 5 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) _ (by omega),
      hs5, mem_writeU8_ne _ _ _ _ (fun h => by
        have := congrArg UInt64.toNat h
        omega),
      hs4, mem_writeU8_ne _ _ _ _ (fun h => by
        have := congrArg UInt64.toNat h
        omega),
      hs3, mem_writeU8_ne _ _ _ _ (fun h => by
        have := congrArg UInt64.toNat h
        omega),
      hs2]
    simp [SvmState.writeU8]
  · have h5o : RewOff.burnMode.toNat = 5 := rfl
    have h6o : RewOff.quoteDecimals.toNat = 6 := rfl
    have h7o : RewOff.targetDecimals.toNat = 7 := rfl
    have h5 := hOff RewOff.burnMode (by decide)
    have h6 := hOff RewOff.quoteDecimals (by decide)
    have h7 := hOff RewOff.targetDecimals (by decide)
    change sPost.mem (dataPtr cfg + RewOff.burnMode) = burnMode
    rw [hPostEqS 5 6 (by decide) (by decide) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl (by decide)) _ (by omega),
      hs5, mem_writeU8_ne _ _ _ _ (fun h => by
        have := congrArg UInt64.toNat h
        omega),
      hs4, mem_writeU8_ne _ _ _ _ (fun h => by
        have := congrArg UInt64.toNat h
        omega),
      hs3]
    simp [SvmState.writeU8]
  · rw [hPostPk RewOff.percProg (by decide) s6 (fun x hx => by
      rw [hPostFr 8 40 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 8 40 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 8 40 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 8 40 hx 200 32 (Or.inl (by decide)) (by decide)),
        hFr12 x (hNotBetween x 8 40 hx 168 32 (Or.inl (by decide)) (by decide)),
        hFr11 x (hNotBetween x 8 40 hx 136 32 (Or.inl (by decide)) (by decide)),
        hFr10 x (hNotBetween x 8 40 hx 104 32 (Or.inl (by decide)) (by decide)),
        hFr9 x (hNotBetween x 8 40 hx 400 8 (Or.inl (by decide)) (by decide)),
        hFr8 x (hNotBetween x 8 40 hx 72 32 (Or.inl (by decide)) (by decide)),
        hFr7 x (hNotBetween x 8 40 hx 40 32 (Or.inl (by decide)) (by decide))])]
    exact hRd6
  · rw [hPostPk RewOff.dex (by decide) s7 (fun x hx => by
      rw [hPostFr 40 72 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 40 72 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 40 72 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 40 72 hx 200 32 (Or.inl (by decide)) (by decide)),
        hFr12 x (hNotBetween x 40 72 hx 168 32 (Or.inl (by decide)) (by decide)),
        hFr11 x (hNotBetween x 40 72 hx 136 32 (Or.inl (by decide)) (by decide)),
        hFr10 x (hNotBetween x 40 72 hx 104 32 (Or.inl (by decide)) (by decide)),
        hFr9 x (hNotBetween x 40 72 hx 400 8 (Or.inl (by decide)) (by decide)),
        hFr8 x (hNotBetween x 40 72 hx 72 32 (Or.inl (by decide)) (by decide))])]
    exact hRd7
  · rw [hPostPk RewOff.market (by decide) s8 (fun x hx => by
      rw [hPostFr 72 104 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 72 104 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 72 104 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 72 104 hx 200 32 (Or.inl (by decide)) (by decide)),
        hFr12 x (hNotBetween x 72 104 hx 168 32 (Or.inl (by decide)) (by decide)),
        hFr11 x (hNotBetween x 72 104 hx 136 32 (Or.inl (by decide)) (by decide)),
        hFr10 x (hNotBetween x 72 104 hx 104 32 (Or.inl (by decide)) (by decide)),
        hFr9 x (hNotBetween x 72 104 hx 400 8 (Or.inl (by decide)) (by decide))])]
    exact hRd8
  · have h8n : (8 : UInt64).toNat = 8 := rfl
    have h400n : RewOff.marketId.toNat = 400 := rfl
    have h400 := hOff RewOff.marketId (by decide)
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s9) (a := dataPtr cfg + RewOff.marketId)
      (by omega) (fun x hx => by
        unfold inSpan at hx
        have hx' : (dataPtr cfg).toNat + 400 ≤ x.toNat ∧ x.toNat < (dataPtr cfg).toNat + 408 := by omega
        rw [hPostFr 400 408 x (by decide) hx'.1 hx'.2 (Or.inr (by decide)),
          hS15Spec.1 x (hNotBetween x 400 408 hx' 264 32 (Or.inr (by decide)) (by decide)),
          hFr14 x (hNotBetween x 400 408 hx' 232 32 (Or.inr (by decide)) (by decide)),
          hFr13 x (hNotBetween x 400 408 hx' 200 32 (Or.inr (by decide)) (by decide)),
          hFr12 x (hNotBetween x 400 408 hx' 168 32 (Or.inr (by decide)) (by decide)),
          hFr11 x (hNotBetween x 400 408 hx' 136 32 (Or.inr (by decide)) (by decide)),
          hFr10 x (hNotBetween x 400 408 hx' 104 32 (Or.inr (by decide)) (by decide))])
    rw [hEq, hs9, readU64_writeU64_same']
  · rw [hPostPk RewOff.quoteMint (by decide) s10 (fun x hx => by
      rw [hPostFr 104 136 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 104 136 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 104 136 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 104 136 hx 200 32 (Or.inl (by decide)) (by decide)),
        hFr12 x (hNotBetween x 104 136 hx 168 32 (Or.inl (by decide)) (by decide)),
        hFr11 x (hNotBetween x 104 136 hx 136 32 (Or.inl (by decide)) (by decide))])]
    exact hRd10
  · rw [hPostPk RewOff.quoteVault (by decide) s11 (fun x hx => by
      rw [hPostFr 136 168 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 136 168 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 136 168 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 136 168 hx 200 32 (Or.inl (by decide)) (by decide)),
        hFr12 x (hNotBetween x 136 168 hx 168 32 (Or.inl (by decide)) (by decide))])]
    exact hRd11
  · rw [hPostPk RewOff.targetMint (by decide) s12 (fun x hx => by
      rw [hPostFr 168 200 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 168 200 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 168 200 hx 232 32 (Or.inl (by decide)) (by decide)),
        hFr13 x (hNotBetween x 168 200 hx 200 32 (Or.inl (by decide)) (by decide))])]
    exact hRd12
  · rw [hPostPk RewOff.targetEscrow (by decide) s13 (fun x hx => by
      rw [hPostFr 200 232 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 200 232 hx 264 32 (Or.inl (by decide)) (by decide)),
        hFr14 x (hNotBetween x 200 232 hx 232 32 (Or.inl (by decide)) (by decide))])]
    exact hRd13
  · rw [hPostPk RewOff.targetTokProg (by decide) s14 (fun x hx => by
      rw [hPostFr 232 264 x (by decide) hx.1 hx.2 (Or.inl (by decide)),
        hS15Spec.1 x (hNotBetween x 232 264 hx 264 32 (Or.inl (by decide)) (by decide))])]
    exact hRd14
  · have h8n : (8 : UInt64).toNat = 8 := rfl
    have h328n : RewOff.epochSlots.toNat = 328 := rfl
    have h336n : RewOff.minBatchQuote.toNat = 336 := rfl
    have h344n : RewOff.reserveRateE6.toNat = 344 := rfl
    have h328 := hOff RewOff.epochSlots (by decide)
    have h336 := hOff RewOff.minBatchQuote (by decide)
    have h344 := hOff RewOff.reserveRateE6 (by decide)
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s16) (a := dataPtr cfg + RewOff.epochSlots)
      (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [hs18, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
            unfold inSpan at hin
            omega),
          hs17, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
            unfold inSpan at hin
            omega)])
    rw [hEq, hs16, readU64_writeU64_same']
  · have h8n : (8 : UInt64).toNat = 8 := rfl
    have h336n : RewOff.minBatchQuote.toNat = 336 := rfl
    have h344n : RewOff.reserveRateE6.toNat = 344 := rfl
    have h336 := hOff RewOff.minBatchQuote (by decide)
    have h344 := hOff RewOff.reserveRateE6 (by decide)
    have hEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := s17) (a := dataPtr cfg + RewOff.minBatchQuote)
      (by omega) (fun x hx => by
        unfold inSpan at hx
        rw [hs18, (hStepW64 _ _ _ (by decide)).1 x (fun hin => by
            unfold inSpan at hin
            omega)])
    rw [hEq, hs17, readU64_writeU64_same']
  · rw [hs18, readU64_writeU64_same']
  · intro kSink hSO
    rw [hPostPk RewOff.burnSinkTok (by decide) s15 (fun x hx =>
      hPostFr 264 296 x (by decide) hx.1 hx.2 (Or.inl (by decide)))]
    exact hS15Spec.2 kSink hSO

end Percolator.Reward.Proofs
