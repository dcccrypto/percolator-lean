/-
  Companions.LauncherVerify: theorems about the code lowered to the Launcher ELF (council lean-checklist-launcher-r1 veto A6).
  Invariant: every PDA LaunchMarket fixes for a later `invoke_signed` (the split PDA this program signs Distribute with, and the
  OracleAdapter / FeedRelay oracleAuth) is the CANONICAL program address of its seeds: the address and bump
  `sol_try_find_program_address` returns, so its hash is OFF the ed25519 curve and the runtime accepts the seeds when signing.
  Style of `Companions/BufferTrancheVerify.lean`; the stack-buffer lemmas are Toly's (a653dcf Percolator/Verify/TypedGovPdaBuf.lean),
  which apply because `derivePdaL` makes the same writes as Core's `GovernanceModule.derivePda`.
  Not part of the ELF (the entrypoint is `Companions.Launcher.entrypoint`).
-/
import Companions.Launcher
import Percolator.Verify.TypedGovPdaBuf

namespace Companions.Launcher.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto Percolator
open Percolator.Verify.TypedGovUnlockLayout Percolator.Verify.TypedGovUnlockPrims
open Percolator.Verify.TypedGovPdaBuf
open Companions.Launcher

/-- A deterministic first step: the rest of the bind chain runs from its state. -/
theorem bind_ok_of_step {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {b : β} {s s1 t : SvmState}
    (hm : m s = .ok a s1) (h : (m >>= f) s = .ok b t) : f a s1 = .ok b t := by
  simpa [Bind.bind, SolanaM.bind, hm] using h

private theorem stackAlloc104 (s : SvmState) :
    stackAlloc 104 s = .ok (s.stackSp - 104) { s with stackSp := s.stackSp - 104 } := by
  have hAlign : ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 := by decide
  unfold stackAlloc rawStackAlloc
  simp only [hAlign]

/-- Lemma `derivePdaL_ok_inv`: when `derivePdaL` returns, the canonical PDA search over `[tag, k1[0..32], k2[0..k2Len]]` (seeds and
    program id read in the state BEFORE the call) found the address now at `buf + 72` and the bump now at `buf + 4`, and no byte at or
    above the stack top changed. -/
theorem derivePdaL_ok_inv {s sD : SvmState} {tag : UInt32} {k1 k2 k2Len progId err buf : UInt64}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpAl : s.stackSp.toNat % 8 = 0)
    (hk1Lo : ACC_MEM_LO.toNat ≤ k1.toNat) (hk1Hi : k1.toNat + 32 < 2 ^ 64)
    (hk2Lo : k2Len = 0 ∨ ACC_MEM_LO.toNat ≤ k2.toNat) (hk2Hi : k2.toNat + k2Len.toNat < 2 ^ 64)
    (hk2Le : k2Len.toNat ≤ 32)
    (hpLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hpHi : progId.toNat + 32 < 2 ^ 64)
    (h : derivePdaL tag k1 k2 k2Len progId err s = .ok buf sD) :
    buf = s.stackSp - 104 ∧
    tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
        (memReadBytes s.mem progId 32) = some (sD.readBytes (buf + 72) 32, sD.readU8 (buf + 4)) ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → sD.mem x = s.mem x) := by
  have hSMLo : 0 < STACK_MEM_LO.toNat := by decide
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  let b := s.stackSp - 104
  have hBufN : b.toNat = s.stackSp.toNat - 104 := by
    change (s.stackSp - 104).toNat = s.stackSp.toNat - 104
    rw [UInt64.toNat_sub_of_le s.stackSp 104 (UInt64.le_iff_toNat_le.mpr (by omega)), h104]
  have hBufFit : b.toNat + 104 < 2 ^ 64 := by omega
  have hBufNe0 : b ≠ 0 := u64_ne_zero_of_pos (by omega)
  let s1 := { s with stackSp := b }
  let s10 := ((((((((s1.writeU32 b tag).writeU64 (b + 8) b).writeU64 (b + 16) 4).writeU64
    (b + 24) k1).writeU64 (b + 32) 32).writeU64 (b + 40) k2).writeU64
    (b + 48) k2Len).writeU64 (b + 56) (b + 4)).writeU64 (b + 64) 1
  -- run the deterministic prefix (stack allocation and the nine stores)
  have hSt32 : storeU32 b 0 tag s1 = .ok () (s1.writeU32 b tag) := by
    unfold storeU32 rawStoreU32
    rw [UInt64.add_zero]
  unfold derivePdaL at h
  have h1 := bind_ok_of_step (stackAlloc104 s) h
  have h2 := bind_ok_of_step hSt32 h1
  have h3 := bind_ok_of_step (rfl : storeU64 b 8 b _ = .ok () _) h2
  have h4' := bind_ok_of_step (rfl : storeU64 b 16 4 _ = .ok () _) h3
  have h5 := bind_ok_of_step (rfl : storeU64 b 24 k1 _ = .ok () _) h4'
  have h6 := bind_ok_of_step (rfl : storeU64 b 32 32 _ = .ok () _) h5
  have h7 := bind_ok_of_step (rfl : storeU64 b 40 k2 _ = .ok () _) h6
  have h8' := bind_ok_of_step (rfl : storeU64 b 48 k2Len _ = .ok () _) h7
  have h9 := bind_ok_of_step (rfl : storeU64 b 56 (b + 4) _ = .ok () _) h8'
  have h10 := bind_ok_of_step (rfl : storeU64 b 64 1 _ = .ok () _) h9
  obtain ⟨rc, sT, hTry, hRest⟩ := (bind_ok_iff _ _ _ _ _).mp h10
  obtain ⟨u, sR, hReq, hRet⟩ := (bind_ok_iff _ _ _ _ _).mp hRest
  obtain ⟨hrc, hsR⟩ := (require_ok_iff _ _ _ _ _).mp hReq
  rw [hsR] at hRet
  have hRet' : buf = b ∧ sD = sT := by
    simp only [Pure.pure, SolanaM.pure] at hRet
    cases hRet
    exact ⟨rfl, rfl⟩
  obtain ⟨hbuf, hsD⟩ := hRet'
  rw [hbuf, hsD]
  have hrc0 : rc = 0 := by simpa using hrc
  rw [hrc0] at hTry
  -- the seed table decodes to [tag, k1, k2]  (Toly's derivePda_ok, a653dcf TypedGovPdaExec.lean)
  have hRds := buf_chain_reads (s := s1) (b := b) (k1 := k1) (k2 := k2) (k2Len := k2Len) (tag := tag) hBufFit
  have hOutAcc : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s10.mem x = s.mem x := fun x hx =>
    buf_chain_outside hBufFit (Or.inr (by omega))
  have hReadAcc : ∀ (p : UInt64) (n : Nat), ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + n < 2 ^ 64 →
      memReadBytes s10.mem p n = memReadBytes s.mem p n := fun p n hp hfit =>
    memReadBytes_eq_of_eq fun i hi => hOutAcc _ (by
      have hiN : (UInt64.ofNat i).toNat = i := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega)]
      omega)
  have hK2Read : memReadBytes s10.mem k2 k2Len.toNat = memReadBytes s.mem k2 k2Len.toNat := by
    rcases hk2Lo with rfl | hLo
    · rfl
    · exact hReadAcc k2 k2Len.toNat hLo hk2Hi
  have hDec : decodeSignerSeedGroup s10.mem (b + 8) 3 =
      some (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat) := by
    have hk1Ne0 : k1 ≠ 0 := u64_ne_zero_of_pos (by omega)
    have h4C : ((4 : UInt64) > MAX_PDA_SEED_LEN || ((4 : UInt64) != 0 && b == 0)) = false := by
      simp [hBufNe0, MAX_PDA_SEED_LEN]
    have h32C : ((32 : UInt64) > MAX_PDA_SEED_LEN || ((32 : UInt64) != 0 && k1 == 0)) = false := by
      simp [hk1Ne0, MAX_PDA_SEED_LEN]
    have hk2C : (k2Len > MAX_PDA_SEED_LEN || (k2Len != 0 && k2 == 0)) = false := by
      have hLe : ¬ (MAX_PDA_SEED_LEN < k2Len) :=
        UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr hk2Le)
      rcases hk2Lo with rfl | hLo
      · simp [hLe]
      · have hk2Ne0 : k2 ≠ 0 := u64_ne_zero_of_pos (by omega)
        simp [hLe, hk2Ne0]
    have ha1 : b + 8 + 8 = b + 16 := (UInt64.add_assoc b 8 8).trans rfl
    have ha2 : b + 8 + 16 = b + 24 := (UInt64.add_assoc b 8 16).trans rfl
    have ha3 : b + 24 + 8 = b + 32 := (UInt64.add_assoc b 24 8).trans rfl
    have ha4 : b + 24 + 16 = b + 40 := (UInt64.add_assoc b 24 16).trans rfl
    have ha5 : b + 40 + 8 = b + 48 := (UInt64.add_assoc b 40 8).trans rfl
    have hM : ∀ p, memReadU64 s10.mem p = s10.readU64 p := fun _ => rfl
    unfold decodeSignerSeedGroup
    rw [hM, ha1, hM, hRds.2.1, hRds.2.2.1, ha2]
    dsimp only
    rw [h4C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    rw [hM, ha3, hM, hRds.2.2.2.1, hRds.2.2.2.2.1, ha4]
    dsimp only
    rw [h32C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    rw [hM, ha5, hM, hRds.2.2.2.2.2.1, hRds.2.2.2.2.2.2]
    dsimp only
    rw [hk2C]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold decodeSignerSeedGroup
    change some (memReadBytes s10.mem b 4 ++
      (memReadBytes s10.mem k1 32 ++ (memReadBytes s10.mem k2 k2Len.toNat ++ []))) = _
    rw [hRds.1, hReadAcc k1 32 hk1Lo hk1Hi, hK2Read, List.append_nil, List.append_assoc]
  have hb8N : (b + 8).toNat = b.toNat + 8 := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hb4N : (b + 4).toNat = b.toNat + 4 := by rw [u64_add_toNat_noWrap (by omega), h4]
  have hb72N : (b + 72).toNat = b.toNat + 72 := by rw [u64_add_toNat_noWrap (by omega), h72]
  have hSpec := (sysTryFindProgramAddress_spec (b + 8) 3 progId (b + 72) (b + 4) s10).2
    (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
    (u64_ne_zero_of_pos (by omega)) (by decide)
    (Or.inr ⟨u64_ne_zero_of_pos (by rw [hb8N]; omega), by rw [hb8N]; omega⟩) hDec
  have hProg10 : s10.readBytes progId 32 = memReadBytes s.mem progId 32 := by
    rw [s_readBytes_eq, hReadAcc progId 32 hpLo hpHi]
  have hTry' : sysTryFindProgramAddress (b + 8) 3 progId (b + 72) (b + 4) s10 = .ok 0 sT := hTry
  cases hFind : tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem k1 32 ++ memReadBytes s.mem k2 k2Len.toNat)
      (memReadBytes s.mem progId 32) with
  | none =>
    have h1' := hSpec.1 (Or.inr (by rw [hProg10]; exact hFind))
    rw [h1'] at hTry'
    cases hTry'
  | some r =>
    obtain ⟨dig, bmp⟩ := r
    obtain ⟨sPost, hTryOk, hDig, hBmp, -, hFrTry⟩ := hSpec.2 dig bmp (by decide)
      (u64_ne_zero_of_pos (by omega)) (u64_ne_zero_of_pos (by omega)) (Or.inl (by omega))
      (by rw [hProg10]; exact hFind) (by omega)
    rw [hTryOk] at hTry'
    cases hTry'
    refine ⟨rfl, ?_, fun x hx => ?_⟩
    · rw [hDig, hBmp]
    · exact (hFrTry x (Or.inr (by omega)) (fun e => by
        have := congrArg UInt64.toNat e
        omega)).trans (hOutAcc x hx)

/-- THEOREM LV1 `verifyCanonicalPda2_ok` (veto A6 invariant, function level): when `verifyCanonicalPda2 tag key bump prog expect`
    returns, the 32 bytes at `expect` are the canonical program address of seeds `[tag, key]` under `prog` and `bump` is its bump:
    `tryFindPda` (the model of `sol_try_find_program_address`) returns exactly that pair, read in the state before the call. -/
theorem verifyCanonicalPda2_ok {tag : UInt32} {keyPtr progPtr expectPtr err : UInt64} {bump : UInt8} {s t : SvmState}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpAl : s.stackSp.toNat % 8 = 0)
    (hkLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hkHi : keyPtr.toNat + 32 < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ progPtr.toNat) (hpHi : progPtr.toNat + 32 < 2 ^ 64)
    (heLo : ACC_MEM_LO.toNat ≤ expectPtr.toNat) (heHi : expectPtr.toNat + 32 < 2 ^ 64)
    (h : verifyCanonicalPda2 tag keyPtr bump progPtr expectPtr err s = .ok () t) :
    tryFindPda (u32ToLeBytes tag ++ memReadBytes s.mem keyPtr 32) (memReadBytes s.mem progPtr 32) =
      some (pubkeyToBytes (readPubkey s expectPtr), bump) := by
  unfold verifyCanonicalPda2 at h
  obtain ⟨buf, sD, hD, hR⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hbuf, hFind, hFr⟩ := derivePdaL_ok_inv hSpLo hSpHi hSpAl hkLo hkHi (Or.inl rfl) (by rw [show (0 : UInt64).toNat = 0 from rfl]; omega) (by decide) hpLo hpHi hD
  -- pubkeyEq (buf + 72) expect, then the bump byte at buf + 4
  obtain ⟨c1, s2, hEq, h2⟩ := (bind_ok_iff _ _ _ _ _).mp hR
  obtain ⟨hc1, hs2⟩ := (pubkeyEq_ok_iff _ _ _ _ _).mp hEq
  rw [hs2] at h2
  obtain ⟨u1, s3, hRq1, h3⟩ := (bind_ok_iff _ _ _ _ _).mp h2
  obtain ⟨hc1t, hs3⟩ := (require_ok_iff _ _ _ _ _).mp hRq1
  rw [hs3] at h3
  obtain ⟨v, s4, hLd, h4⟩ := (bind_ok_iff _ _ _ _ _).mp h3
  have hv : v = sD.readU8 (buf + 4) := by
    unfold loadU8 rawLoadU8 at hLd
    cases hLd
    rfl
  obtain ⟨hc2, -⟩ := (require_ok_iff _ _ _ _ _).mp h4
  have hbump : sD.readU8 (buf + 4) = bump := by rw [← hv]; simpa using hc2
  have hkey : readPubkey sD (buf + 72) = readPubkey sD expectPtr := by
    have := hc1t; rw [hc1] at this; simpa using this
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hExp : readPubkey sD expectPtr = readPubkey s expectPtr :=
    readPubkey_eq_of_mem_agree (by omega) fun x hx => hFr x (by unfold inSpanNat at hx; omega)
  have hDigest : sD.readBytes (buf + 72) 32 = pubkeyToBytes (readPubkey s expectPtr) := by
    rw [s_readBytes_eq, memReadBytes_32_eq_pubkeyToBytes, hkey, hExp]
  rw [show memReadBytes s.mem keyPtr (0 : UInt64).toNat = [] from rfl, List.append_nil] at hFind
  rw [hFind, hDigest, hbump]

/-- THEOREM LV2 `verifyCanonicalPda2_offCurve` (veto A6 invariant): the address is the SHA-256 PDA hash of `[tag, key, bump]`,
    it is OFF the ed25519 curve (so `create_program_address` / `invoke_signed` with these seeds is accepted: the runtime's only
    condition beyond the hash), and every larger bump gives an on-curve hash (canonical: no second address per key). -/
theorem verifyCanonicalPda2_offCurve {tag : UInt32} {keyPtr progPtr expectPtr err : UInt64} {bump : UInt8} {s t : SvmState}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpAl : s.stackSp.toNat % 8 = 0)
    (hkLo : ACC_MEM_LO.toNat ≤ keyPtr.toNat) (hkHi : keyPtr.toNat + 32 < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ progPtr.toNat) (hpHi : progPtr.toNat + 32 < 2 ^ 64)
    (heLo : ACC_MEM_LO.toNat ≤ expectPtr.toNat) (heHi : expectPtr.toNat + 32 < 2 ^ 64)
    (h : verifyCanonicalPda2 tag keyPtr bump progPtr expectPtr err s = .ok () t) :
    let seeds := u32ToLeBytes tag ++ memReadBytes s.mem keyPtr 32
    let prog := memReadBytes s.mem progPtr 32
    pubkeyToBytes (readPubkey s expectPtr) = Sha256.hash (seeds ++ [bump] ++ prog ++ pdaMarkerBytes) ∧
    LeanSVM.Ed25519.isOffCurveBytes (pubkeyToBytes (readPubkey s expectPtr)) = true ∧
    1 ≤ bump.toNat ∧
    (∀ b : Nat, bump.toNat < b → b ≤ 255 →
      LeanSVM.Ed25519.isOffCurveBytes (Sha256.hash (seeds ++ [UInt8.ofNat b] ++ prog ++ pdaMarkerBytes)) = false) := by
  intro seeds prog
  obtain ⟨h1, -, hd, -, hoff, hcan⟩ :=
    tryFindPda_some_spec _ _ (verifyCanonicalPda2_ok hSpLo hSpHi hSpAl hkLo hkHi hpLo hpHi heLo heHi h)
  exact ⟨hd, hoff, h1, hcan⟩

/-- THEOREM LV3 `verifySplitPda_ok` (veto A6, the split PDA): when `verifySplitPda record split bump prog` returns (LaunchMarket
    :2009, before Core CreateMarket stores `rewardRecipient = split`), `split` is not a signer and its key is the canonical PDA
    `["lspl", record]` of this program with bump `bump`, the byte LaunchMarket stores in `RecOff.splitBump` and `Distribute` signs
    with (`writeSplitSeeds`). -/
theorem verifySplitPda_ok {mrec splitPda : AccountView} {bump : UInt8} {progId : Ptr} {s t : SvmState}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpAl : s.stackSp.toNat % 8 = 0)
    (hkLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mrec).toNat) (hkHi : (AccountView.keyPtr mrec).toNat + 32 < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ progId.toNat) (hpHi : progId.toNat + 32 < 2 ^ 64)
    (heLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr splitPda).toNat)
    (heHi : (AccountView.keyPtr splitPda).toNat + 32 < 2 ^ 64)
    (h : verifySplitPda mrec splitPda bump progId s = .ok () t) :
    tryFindPda (u32ToLeBytes TAG_SPLIT ++ memReadBytes s.mem (AccountView.keyPtr mrec) 32) (memReadBytes s.mem progId 32) =
      some (pubkeyToBytes (readPubkey s (AccountView.keyPtr splitPda)), bump) := by
  unfold verifySplitPda at h
  obtain ⟨c, s1, hSig, h1⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have hs1 : s1 = s := PureM.eq_state (PureM.isSigner _) hSig
  rw [hs1] at h1
  obtain ⟨u, s2, hRq, h2⟩ := (bind_ok_iff _ _ _ _ _).mp h1
  obtain ⟨-, hs2⟩ := (require_ok_iff _ _ _ _ _).mp hRq
  rw [hs2] at h2
  exact verifyCanonicalPda2_ok hSpLo hSpHi hSpAl hkLo hkHi hpLo hpHi heLo heHi h2

end Companions.Launcher.Verify
