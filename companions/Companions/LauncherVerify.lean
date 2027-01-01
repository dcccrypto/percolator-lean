/-
  Companions.LauncherVerify: theorems about the code lowered to the Launcher ELF (council lean-checklist-launcher-r1 veto A6).
  Invariant: every PDA LaunchMarket fixes for a later `invoke_signed` (the split PDA this program signs Distribute with, and the
  OracleAdapter / FeedRelay oracleAuth) is the CANONICAL program address of its seeds: the address and bump
  `sol_try_find_program_address` returns, so its hash is OFF the ed25519 curve and the runtime accepts the seeds when signing.
  Style of `Companions/BufferTrancheVerify.lean`; the stack-buffer lemmas are Toly's (vendored in Companions/Vendor/PdaBuf.lean),
  which apply because `derivePdaL` makes the same writes as Core's `GovernanceModule.derivePda`.
  Not part of the ELF (the entrypoint is `Companions.Launcher.entrypoint`).
-/
import Companions.Launcher
import Companions.RiskController
import Companions.Vendor.PdaBuf

namespace Companions.Launcher.Verify

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.FrameAuto Percolator
open Companions.Vendor.PdaBuf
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
    :2026, before Core CreateMarket stores `rewardRecipient = split`), `split` is not a signer and its key is the canonical PDA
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


/-! ## The split of the fee, and whose pool gets it -/

/-- Without a liquidity part (every record from before) the split is the older plan: the buffer's part to the protocol while the buffer
    cannot take it, nothing to the liquidity. -/
theorem split_old (a pb bb : UInt64) (bufOk poolOk : Bool) (h : pb.toNat + bb.toNat ≤ 10000) :
    splitProtocol a pb bb 0 bufOk = planProtocol a pb bb bufOk ∧ splitLiquidity a pb bb 0 bufOk poolOk = 0 ∧
    splitCreator a pb bb 0 bufOk poolOk = planCreator a pb bb := by
  refine ⟨rfl, rfl, UInt64.toNat_inj.mp ?_⟩
  have hp : (bpsShare a pb).toNat = _ := bpsShare_toNat a pb (by omega)
  have hb : (bpsShare a bb).toNat = _ := bpsShare_toNat a bb (by omega)
  have ⟨hc, hs⟩ := planCreator_toNat a pb bb h
  have ha := a.toNat_lt
  unfold protocolShareNat bufferShareNat at hs
  cases bufOk <;>
    simp only [splitCreator, splitProtocol, splitLiquidity, planProtocol, planBuffer, planCreator, beq_self_eq_true, Bool.true_or, ite_true,
      Bool.false_eq_true, ite_false, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_zero, hp, hb] <;> omega

/-- THEOREM LV4 `split_new`: the split with a liquidity part. The protocol gets its part, rounded down, whatever the buffer and the pool
    are; the buffer gets its part or nothing. With a pool the creator gets his part, rounded down, and the rest is the liquidity's: never less than
    its part, nor than its and the buffer's part together while the buffer cannot take it. Without a pool the creator gets that rest. -/
theorem split_new (a pb bb lb : UInt64) (bufOk poolOk : Bool) (h0 : lb ≠ 0) (h : pb.toNat + bb.toNat + lb.toNat ≤ 10000) :
    let buf := if bufOk then a.toNat * bb.toNat / 10000 else 0
    let own := a.toNat * (10000 - pb.toNat - bb.toNat - lb.toNat) / 10000
    let rest := a.toNat - a.toNat * pb.toNat / 10000 - buf
    (splitProtocol a pb bb lb bufOk).toNat = a.toNat * pb.toNat / 10000 ∧
    (planBuffer a bb bufOk).toNat = buf ∧
    (splitLiquidity a pb bb lb bufOk poolOk).toNat = (if poolOk then rest - own else 0) ∧
    (splitCreator a pb bb lb bufOk poolOk).toNat = (if poolOk then own else rest) ∧
    a.toNat * (lb.toNat + if bufOk then 0 else bb.toNat) / 10000 ≤ rest - own ∧
    a.toNat * pb.toNat / 10000 + buf + own ≤ a.toNat := by
  have hD : (BPS_DEN - pb - bb - lb).toNat = 10000 - pb.toNat - bb.toNat - lb.toNat := by
    have : BPS_DEN.toNat = 10000 := rfl
    simp only [UInt64.toNat_sub, this]; omega
  have hp : (bpsShare a pb).toNat = _ := bpsShare_toNat a pb (by omega)
  have hb : (bpsShare a bb).toNat = _ := bpsShare_toNat a bb (by omega)
  have ho : (bpsShare a (BPS_DEN - pb - bb - lb)).toNat = _ := bpsShare_toNat a _ (by omega)
  rw [hD] at ho
  have ha := a.toNat_lt
  have hall : a.toNat * pb.toNat + a.toNat * bb.toNat + a.toNat * lb.toNat + a.toNat * (10000 - pb.toNat - bb.toNat - lb.toNat) =
      a.toNat * 10000 := by rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, show pb.toNat + bb.toNat + lb.toNat + (10000 - pb.toNat - bb.toNat - lb.toNat) = 10000 by omega]
  have hlb : (lb == 0) = false := by simpa using h0
  have e1 : a.toNat * (lb.toNat + bb.toNat) = a.toNat * lb.toNat + a.toNat * bb.toNat := Nat.mul_add ..
  simp only [splitCreator, splitProtocol, splitLiquidity, hlb]
  generalize a.toNat * (10000 - pb.toNat - bb.toNat - lb.toNat) = o at *
  generalize a.toNat * pb.toNat = p at *
  generalize a.toNat * bb.toNat = b at *
  cases bufOk <;> cases poolOk <;>
    simp only [planBuffer, Bool.false_or, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, UInt64.toNat_sub, UInt64.toNat_zero,
      hp, hb, ho, Nat.add_zero, e1] <;>
    generalize a.toNat * lb.toNat = l at * <;> (repeat' constructor) <;> omega

/-- THEOREM LV5 `split_conserves`: the four payments of one `Distribute` are the whole of what the market accrued, for every split. -/
theorem split_conserves (a pb bb lb : UInt64) (bufOk poolOk : Bool) (h : pb.toNat + bb.toNat + lb.toNat ≤ 10000) :
    (splitProtocol a pb bb lb bufOk).toNat + (planBuffer a bb bufOk).toNat + (splitLiquidity a pb bb lb bufOk poolOk).toNat +
      (splitCreator a pb bb lb bufOk poolOk).toNat = a.toNat := by
  by_cases h0 : lb = 0
  · subst h0
    obtain ⟨e1, e2, e3⟩ := split_old a pb bb bufOk poolOk (by omega)
    have := plan_conserves a pb bb bufOk (by omega)
    rw [e1, e2, e3, UInt64.toNat_zero]; omega
  · obtain ⟨e1, e2, e3, e4, -, e6⟩ := split_new a pb bb lb bufOk poolOk h0 h
    rw [e1, e2, e3, e4]
    cases poolOk <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

/-- The launcher reads a pool's config where the RiskController keeps it, and looks for it at the address the RiskController gives it. -/
theorem rcfg_layout :
    RcfgOff.size = RiskController.CfgOff.size ∧ RcfgOff.percProg = RiskController.CfgOff.percProg ∧ RcfgOff.dex = RiskController.CfgOff.dex ∧
    RcfgOff.lpPfl = RiskController.CfgOff.lpPfl ∧ RcfgOff.marketId = RiskController.CfgOff.marketId ∧
    MAGIC_RCFG = RiskController.MAGIC_RCFG ∧ TAG_RCFG = RiskController.TAG_CFG := by decide

private theorem not_zero {c : Bool} {m : SolanaM UInt64} {s t : SvmState} (h : (if c = true then pure 0 else m) s = .ok 1 t) :
    c = false ∧ m s = .ok 1 t := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

/-- THEOREM LV6 `bufOurs_ok`: `Activate` takes, and `Distribute` pays, only a buffer pool of our InsuranceModule for exactly this market: its
    key and its number, our Core, our dex, our coin. -/
theorem bufOurs_ok {pool mkt : AccountView} {cData mData : Ptr} {s t : SvmState} (h : bufOurs pool mkt cData mData s = .ok 1 t) :
    t = s ∧ readPubkey s (AccountView.ownerPtr pool) = readPubkey s (cData + CfgOff.insModuleProg) ∧
    s.readU32 (AccountView.dataPtr pool + PoolOff.magic) = MAGIC_POOL ∧ s.readU8 (AccountView.dataPtr pool + PoolOff.poolKind) = 1 ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.market) = readPubkey s (AccountView.keyPtr mkt) ∧
    s.readU64 (AccountView.dataPtr pool + PoolOff.marketId) = s.readU64 (mData + MktOff.marketId) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.percProg) = readPubkey s (cData + CfgOff.percProg) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.dex) = readPubkey s (cData + CfgOff.dex) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.mint) = readPubkey s (cData + CfgOff.quoteMint) := by
  unfold bufOurs at h
  obtain ⟨h1, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  replace h := SvmPeel.bind_dataLen_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h2, h⟩ := not_zero (SvmPeel.bind_loadU32_ok h)
  obtain ⟨h3, h⟩ := not_zero (SvmPeel.bind_loadU8_ok h)
  obtain ⟨h4, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨h5, h⟩ := not_zero (SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok h))
  obtain ⟨h6, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨h7, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨h8, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  cases h
  simp only [Bool.not_eq_false', decide_eq_true_eq, bne_eq_false_iff_eq] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- THEOREM LV7 `lpOurs_ok`: `Distribute` finds a liquidity pool only at the one address that the RiskController of our config gives this
    market's key and the record's creator, and only in a config for this market's number on our Core and our dex. The account memory is as it was. -/
theorem lpOurs_ok {rcfg mkt : AccountView} {cData rData : Ptr} {s t : SvmState}
    (hSpLo : STACK_MEM_LO.toNat + 104 ≤ s.stackSp.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hSpAl : s.stackSp.toNat % 8 = 0)
    (hkLo : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr mkt).toNat) (hkHi : (AccountView.keyPtr mkt).toNat + 32 < 2 ^ 64)
    (hcLo : ACC_MEM_LO.toNat ≤ (rData + RecOff.creator).toNat) (hcHi : (rData + RecOff.creator).toNat + 32 < 2 ^ 64)
    (hpLo : ACC_MEM_LO.toNat ≤ (cData + CfgOff.riskProg).toNat) (hpHi : (cData + CfgOff.riskProg).toNat + 32 < 2 ^ 64)
    (h : lpOurs rcfg mkt cData rData s = .ok 1 t) :
    (∃ bump, tryFindPda (u32ToLeBytes TAG_RCFG ++ memReadBytes s.mem (AccountView.keyPtr mkt) 32 ++ memReadBytes s.mem (rData + RecOff.creator) 32)
      (memReadBytes s.mem (cData + CfgOff.riskProg) 32) = some (pubkeyToBytes (readPubkey t (AccountView.keyPtr rcfg)), bump)) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) ∧
    readPubkey t (AccountView.ownerPtr rcfg) = readPubkey t (cData + CfgOff.riskProg) ∧ t.readU32 (AccountView.dataPtr rcfg + 0) = MAGIC_RCFG ∧
    t.readU64 (AccountView.dataPtr rcfg + RcfgOff.marketId) = t.readU64 (rData + RecOff.marketId) ∧
    readPubkey t (AccountView.dataPtr rcfg + RcfgOff.percProg) = readPubkey t (cData + CfgOff.percProg) ∧
    readPubkey t (AccountView.dataPtr rcfg + RcfgOff.dex) = readPubkey t (cData + CfgOff.dex) := by
  unfold lpOurs at h
  obtain ⟨buf, sD, hD, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨hbuf, hFind, hFr⟩ := derivePdaL_ok_inv hSpLo hSpHi hSpAl hkLo hkHi (Or.inr hcLo) (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega) (by decide) hpLo hpHi hD
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h0, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨h1, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨-, h⟩ := not_zero (SvmPeel.bind_dataLen_ok h)
  obtain ⟨h2, h⟩ := not_zero (SvmPeel.bind_loadU32_ok h)
  obtain ⟨h3, h⟩ := not_zero (SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok h))
  obtain ⟨h4, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  obtain ⟨h5, h⟩ := not_zero (SvmPeel.bind_pubkeyEq_ok h)
  cases h
  simp only [Bool.not_eq_false', decide_eq_true_eq, bne_eq_false_iff_eq] at h0 h1 h2 h3 h4 h5
  have hSMHiLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  refine ⟨⟨t.readU8 (buf + 4), ?_⟩, fun x hx => hFr x (by omega), h1, h2, h3, h4, h5⟩
  rw [← h0, ← memReadBytes_32_eq_pubkeyToBytes, ← s_readBytes_eq t]
  exact hFind

/-- THEOREM LV8 `bufHeld_ok`: `bufHeld` runs only on the account that is the market's buffer key, and it answers "pay the buffer" (not 0) exactly when that account is our pool for this market
    (`bufOurs`, LV6) and 2,000 shares are out. It asks for nothing else, so not for the market's status. -/
theorem bufHeld_ok {pool mkt : AccountView} {cData mData : Ptr} {r : UInt64} {s t : SvmState} (h : bufHeld pool mkt cData mData s = .ok r t) :
    readPubkey s (AccountView.keyPtr pool) = readPubkey s (mData + MktOff.bufferAuth) ∧
    ∃ ours, bufOurs pool mkt cData mData s = .ok ours t ∧
      (r ≠ 0 ↔ ours ≠ 0 ∧ 2000 ≤ (t.readU64 (AccountView.dataPtr pool + PoolOff.totalShares)).toNat) := by
  have m : MIN_POOL_SHARES.toNat = 2000 := by decide
  unfold bufHeld at h
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold requireKeyEq at h1
  replace h1 := SvmPeel.bind_pubkeyEq_ok h1
  obtain ⟨e, es⟩ := (require_ok_iff _ _ _ _ _).mp h1
  rw [es] at h
  obtain ⟨ours, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  refine ⟨by simpa using e, ours, ?_⟩
  split at h <;> rename_i z
  · have z' : ours = 0 := by simpa using z
    cases h
    exact ⟨h2, fun x => absurd rfl x, fun x => absurd z' x.1⟩
  · have z' : ours ≠ 0 := by simpa using z
    replace h := SvmPeel.bind_loadU64_ok h
    split at h <;> rename_i b
    · cases h
      have q := UInt64.le_iff_toNat_le.mp b
      rw [m] at q
      refine ⟨h2, fun _ => ⟨z', q⟩, fun _ e0 => ?_⟩
      rw [e0] at q
      exact absurd q (by decide)
    · cases h
      refine ⟨h2, fun x => absurd rfl x, fun x => absurd (UInt64.le_iff_toNat_le.mpr (by rw [m]; exact x.2)) b⟩

instance (a : AccountView) : SvmPeel.PureOp (Companions.Launcher.requireNonDup a) := by unfold Companions.Launcher.requireNonDup; infer_instance
instance (a : AccountView) (p : Ptr) : SvmPeel.PureOp (Companions.Launcher.checkCfg a p) := by unfold Companions.Launcher.checkCfg; infer_instance
instance (a b : AccountView) (p : Ptr) : SvmPeel.PureOp (Companions.Launcher.checkRec a b p) := by unfold Companions.Launcher.checkRec; infer_instance
instance (a b : AccountView) : SvmPeel.PureOp (checkCoreMarket a b) := by unfold checkCoreMarket; infer_instance
instance (a : AccountView) : SvmPeel.PureOp (checkTokProg a) := by unfold checkTokProg; infer_instance
instance (a b c : AccountView) (p : Ptr) : SvmPeel.PureOp (checkDestTok a b c p) := by unfold checkDestTok; infer_instance

/-- `bufHeld` only reads. -/
theorem bufHeld_reads {pool mkt : AccountView} {cData mData : Ptr} {r : UInt64} {s t : SvmState} (h : bufHeld pool mkt cData mData s = .ok r t) : t = s := by
  have o : SvmPeel.PureOp (bufOurs pool mkt cData mData) := by
    unfold bufOurs
    refine ⟨?_⟩
    repeat first
      | exact PureM.pure _
      | (refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_; try dsimp only)
      | split
  have p : SvmPeel.PureOp (bufHeld pool mkt cData mData) := by unfold bufHeld; infer_instance
  exact p.pureM _ _ _ h

/-- The two ways of an `if` that ran. -/
private theorem ite_run {α : Type} {c : Prop} [Decidable c] {x y : SolanaM α} {s t : SvmState} {r : α} (h : (if c then x else y) s = .ok r t) :
    (c ∧ x s = .ok r t) ∨ (¬ c ∧ y s = .ok r t) := by
  by_cases k : c
  · exact .inl ⟨k, by rwa [ite_eq_left k] at h⟩
  · exact .inr ⟨k, by rwa [ite_eq_right k] at h⟩

/-- An `if` without an `else` is a step of its own. -/
private theorem join_if {α : Type} {c : Prop} [Decidable c] {x : SolanaM Unit} {k : SolanaM α} :
    ((if c then x else pure ()) >>= fun _ => k) = (if c then (x >>= fun _ => k) else k) := by
  by_cases q : c
  · rw [ite_eq_left q, ite_eq_left q]
  · rw [ite_eq_right q, ite_eq_right q]; rfl

/-- THEOREM LV9 `keptNow_ok`: `keptNow` only reads, and it keeps the buffer's part back exactly in a config with the byte set and a resolved
    market. In every other case, so in a running market and in a config that did not ask for it, it keeps nothing: `Distribute` pays as before. -/
theorem keptNow_ok {cData mData : Ptr} {b r : UInt64} {s t : SvmState} (h : keptNow cData mData b s = .ok r t) :
    t = s ∧ r = if s.readU8 (cData + CfgOff.keepsAtEnd) ≠ 0 ∧ s.readU8 (mData + MktOff.status) = STATUS_RESOLVED then b else 0 := by
  unfold keptNow at h
  replace h := SvmPeel.bind_loadU8_ok h
  rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
  · cases h
    have z' : s.readU8 (cData + CfgOff.keepsAtEnd) = 0 := by simpa using z
    exact ⟨rfl, (if_neg (fun c => c.1 z')).symm⟩
  · have z' : s.readU8 (cData + CfgOff.keepsAtEnd) ≠ 0 := by simpa using z
    replace h := SvmPeel.bind_loadU8_ok h
    rcases ite_run h with ⟨w, h⟩ | ⟨w, h⟩
    · cases h
      have w' : s.readU8 (mData + MktOff.status) ≠ STATUS_RESOLVED := by simpa using w
      exact ⟨rfl, (if_neg (fun c => w' c.2)).symm⟩
    · cases h
      have w' : s.readU8 (mData + MktOff.status) = STATUS_RESOLVED := by simpa using w
      exact ⟨rfl, (if_pos ⟨z', w'⟩).symm⟩

/-- THEOREM `keepAsked_ok`: something is kept only on data whose second byte is 1. -/
theorem keepAsked_ok {ixPtr : Ptr} {len k : UInt64} {s t : SvmState} (h : keepAsked ixPtr len k s = .ok () t) :
    t = s ∧ (k = 0 ∨ (2 ≤ len ∧ s.readU8 (ixPtr + 1) = 1)) := by
  unfold keepAsked at h
  rcases ite_run h with ⟨z, h⟩ | ⟨-, h⟩
  · cases h
    exact ⟨rfl, .inl (by simpa using z)⟩
  · obtain ⟨l, h⟩ := SvmPeel.bind_require_ok h
    replace h := SvmPeel.bind_loadU8_ok h
    obtain ⟨e, et⟩ := (require_ok_iff _ _ _ _ _).mp h
    exact ⟨et, .inr ⟨of_decide_eq_true l, by simpa using e⟩⟩

/-- THEOREM `keepsAsked_ok`: `InitLauncher` sets the byte only for its longest form with the last word 1. -/
theorem keepsAsked_ok {ixPtr : Ptr} {len : UInt64} {r : UInt8} {s t : SvmState} (h : keepsAsked ixPtr len s = .ok r t) :
    t = s ∧ ((len = InitIx.sizeKeeps ∧ r = 1 ∧ s.readU64 (ixPtr + InitIx.keepsAtEnd) = 1) ∨ (len ≠ InitIx.sizeKeeps ∧ r = 0)) := by
  unfold keepsAsked at h
  rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
  · cases h
    exact ⟨rfl, .inr ⟨by simpa using z, rfl⟩⟩
  · replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨e, h⟩ := SvmPeel.bind_require_ok h
    cases h
    exact ⟨rfl, .inl ⟨by simpa using z, rfl, by simpa using e⟩⟩

/-- Account `b` is the one after `a` in the accounts of the instruction, as they stand in `s`. -/
def Next (s : SvmState) (a b : AccountView) : Prop := AccountView.nextCursor a s = .ok b s

/-- What `Distribute` does after the buffer's deposit: the pool's part, the creator's part, nothing may be left of what was owed, and the
    sums in the record. The text of `handleDistribute`. -/
def afterBuffer (percProg dex mkt splitPda mint dexVault creatorTok tokProg bufTok mrec lp : AccountView) (pAmt bAmt lAmt cAmt lb kept tAmt : UInt64) (bump : UInt8) : SolanaM Unit := do
  let mData := AccountView.dataPtr mkt
  let rData := AccountView.dataPtr mrec
  if lAmt > 0 then
    cpiDeposit IxOp.depositCollateral percProg dex lp splitPda bufTok mint dexVault tokProg mrec lAmt
  if cAmt > 0 then
    cpiClaimReward percProg dex mkt splitPda mint dexVault creatorTok tokProg cAmt
      (AccountView.keyPtr mrec) bump
  SolanaM.require ((← loadU64 mData MktOff.rewardAccrued) == 0) LErr.birthMismatch

  countKept rData (AccountView.keyPtr bufTok) kept tAmt
  storeU64 rData RecOff.cumProtocol (← checkedAdd64 (← loadU64 rData RecOff.cumProtocol) pAmt)
  storeU64 rData RecOff.cumBuffer   (← checkedAdd64 (← loadU64 rData RecOff.cumBuffer) bAmt)
  storeU64 rData RecOff.cumCreator  (← checkedAdd64 (← loadU64 rData RecOff.cumCreator) cAmt)
  storeU64 rData RecOff.cumLiquidity (← checkedAdd64 (← loadU64 rData RecOff.cumLiquidity) lAmt)
  let nd ← checkedAdd64 (← loadU64 rData RecOff.distributions) 1
  storeU64 rData RecOff.distributions nd
  log64 EVT_DISTRIBUTE pAmt bAmt cAmt nd
  if lb != 0 then log64 EVT_LP_SHARE lAmt 0 0 nd

set_option maxHeartbeats 2000000 in
/-- THEOREM LV10 `distribute_pays_the_buffer`: every run of `Distribute` that succeeds, from its first state `s` to its last state `t`, step by step. The accounts are those of the instruction, in order.
    What the market accrued, `a`, above 0, is split by the parts `pb`, `bb`, `lb` of the record, all read in `s`. `bufHeld` (LV8) answers in
    `s` for account 12, the buffer. Then the only steps up to `t` are: the search for the liquidity pool (`u0`), `keptNow` (LV9: `kAmt` of the
    buffer's part is kept), `keepAsked` (data `[2, 1]` if `kAmt` is not 0), the claim of the protocol's part (`u1`), the claim into `bufTok` of
    what the buffer, the pool and the stakers get (`u2`), **Core's DepositBuffer on this market with exactly the buffer's part less `kAmt`**
    (`planBuffer`, one of the four parts of LV5), whenever that is above 0 (`u3`), and `afterBuffer`, which counts what is kept (`countKept`,
    LV17). -/
theorem distribute_pays_the_buffer {input : Ptr} {s t : SvmState} (h : handleDistribute input s = .ok () t) :
    ∃ n ix progId mrec percProg dex mkt splitPda mint dexVault protocolTok creatorTok tokProg bufTok bufPool,
      Input.parseIxOnly input s = .ok (n, Input.firstAccount input, ix, progId) s ∧
      (Next s (Input.firstAccount input) mrec ∧ Next s mrec percProg ∧ Next s percProg dex ∧ Next s dex mkt ∧ Next s mkt splitPda ∧ Next s splitPda mint ∧ Next s mint dexVault ∧
        Next s dexVault protocolTok ∧ Next s protocolTok creatorTok ∧ Next s creatorTok tokProg ∧ Next s tokProg bufTok ∧ Next s bufTok bufPool) ∧
      ∃ a kept pb bb lb held, a = s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) ∧
        kept = s.readU64 (AccountView.dataPtr mrec + RecOff.kept) ∧ 0 < a ∧
        pb = s.readU64 (AccountView.dataPtr mrec + RecOff.protocolBps) ∧
        bb = s.readU64 (AccountView.dataPtr mrec + RecOff.bufferBps) ∧ lb = s.readU64 (AccountView.dataPtr mrec + RecOff.liquidityBps) ∧
        bufHeld bufPool mkt (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mkt) s = .ok held s ∧
      ∃ lp kAmt bump u0 u1 u2 u3,
        (if lb == 0 then pure mkt else lpOf n bufPool mkt (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mrec)) s = .ok lp u0 ∧
        keptNow (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mkt) (planBuffer a bb (held != 0)) u0 = .ok kAmt u0 ∧
        keepAsked ix.ptr ix.len kAmt u0 = .ok () u0 ∧
        (if splitProtocol a pb bb lb (held != 0) > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg (splitProtocol a pb bb lb (held != 0)) (AccountView.keyPtr mrec) bump else pure ()) u0 = .ok () u1 ∧
        (if planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg (planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt) (AccountView.keyPtr mrec) bump
          else pure ()) u1 = .ok () u2 ∧
        (if planBuffer a bb (held != 0) - kAmt > 0 then
          cpiDeposit IxOp.depositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg mrec (planBuffer a bb (held != 0) - kAmt) else pure ()) u2 = .ok () u3 ∧
        afterBuffer percProg dex mkt splitPda mint dexVault creatorTok tokProg bufTok mrec lp (splitProtocol a pb bb lb (held != 0)) (planBuffer a bb (held != 0))
          (splitLiquidity a pb bb lb (held != 0) (lp != mkt)) (splitCreator a pb bb lb (held != 0) (lp != mkt)) lb kept kAmt bump u3 = .ok () t := by
  unfold handleDistribute at h
  obtain ⟨⟨n, cfg, ix, progId⟩, h0, h⟩ := SvmPeel.bind_pureM_ok h
  have er : cfg = Input.firstAccount input := by
    unfold Input.parseIxOnly at h0
    obtain ⟨n', -, h0⟩ := SvmPeel.bind_pureM_ok h0
    obtain ⟨a', -, h0⟩ := SvmPeel.bind_pureM_ok h0
    replace h0 := SvmPeel.bind_rawLoadU64_ok h0
    cases h0
    rfl
  try dsimp only at h
  subst er
  replace h := (SvmPeel.bind_require_ok h).2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mrec, c1, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨percProg, c2, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dex, c3, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mkt, c4, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨splitPda, c5, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mint, c6, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dexVault, c7, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨protocolTok, c8, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨creatorTok, c9, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨tokProg, c10, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨bufTok, c11, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨bufPool, c12, h⟩ := h2
  refine ⟨n, ix, progId, mrec, percProg, dex, mkt, splitPda, mint, dexVault, protocolTok, creatorTok, tokProg, bufTok, bufPool, h0, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩, ?_⟩
  clear h0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  svm_peel_all h
  have h2 := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨held, s1, hh, h⟩ := h2
  have es := bufHeld_reads hh
  subst es
  try dsimp only at h
  generalize ea : s1.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = a at h
  generalize ek : s1.readU64 (AccountView.dataPtr mrec + RecOff.kept) = kept at h
  generalize ep : s1.readU64 (AccountView.dataPtr mrec + RecOff.protocolBps) = pb at h
  generalize eb : s1.readU64 (AccountView.dataPtr mrec + RecOff.bufferBps) = bb at h
  generalize el : s1.readU64 (AccountView.dataPtr mrec + RecOff.liquidityBps) = lb at h
  have key : ∃ lp u0, (if lb == 0 then pure mkt else lpOf n bufPool mkt (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mrec)) s1 = .ok lp u0 ∧ 0 < a ∧ ∃ kAmt bump u1 u2 u3,
        keptNow (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mkt) (planBuffer a bb (held != 0)) u0 = .ok kAmt u0 ∧
        keepAsked ix.ptr ix.len kAmt u0 = .ok () u0 ∧
        (if splitProtocol a pb bb lb (held != 0) > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg (splitProtocol a pb bb lb (held != 0)) (AccountView.keyPtr mrec) bump else pure ()) u0 = .ok () u1 ∧
        (if planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg (planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt) (AccountView.keyPtr mrec) bump
          else pure ()) u1 = .ok () u2 ∧
        (if planBuffer a bb (held != 0) - kAmt > 0 then
          cpiDeposit IxOp.depositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg mrec (planBuffer a bb (held != 0) - kAmt) else pure ()) u2 = .ok () u3 ∧
        afterBuffer percProg dex mkt splitPda mint dexVault creatorTok tokProg bufTok mrec lp (splitProtocol a pb bb lb (held != 0)) (planBuffer a bb (held != 0))
          (splitLiquidity a pb bb lb (held != 0) (lp != mkt)) (splitCreator a pb bb lb (held != 0) (lp != mkt)) lb kept kAmt bump u3 = .ok () t := by
    have fin (lp : AccountView) (u0 : SvmState) (h : (keptNow (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mkt) (planBuffer a bb (held != 0)) >>= fun kAmt =>
        keepAsked ix.ptr ix.len kAmt >>= fun _ => SolanaM.require (a > 0) LErr.nothingAccrued >>= fun _ => loadU8 (AccountView.dataPtr mrec) RecOff.splitBump >>= fun bump =>
        (if splitProtocol a pb bb lb (held != 0) > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg (splitProtocol a pb bb lb (held != 0)) (AccountView.keyPtr mrec) bump else pure ()) >>= fun _ =>
        (if planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg (planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt) (AccountView.keyPtr mrec) bump
          else pure ()) >>= fun _ =>
        (if planBuffer a bb (held != 0) - kAmt > 0 then
          cpiDeposit IxOp.depositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg mrec (planBuffer a bb (held != 0) - kAmt) else pure ()) >>= fun _ =>
        afterBuffer percProg dex mkt splitPda mint dexVault creatorTok tokProg bufTok mrec lp (splitProtocol a pb bb lb (held != 0)) (planBuffer a bb (held != 0))
          (splitLiquidity a pb bb lb (held != 0) (lp != mkt)) (splitCreator a pb bb lb (held != 0) (lp != mkt)) lb kept kAmt bump) u0 = .ok () t) : 0 < a ∧ ∃ kAmt bump u1 u2 u3,
        keptNow (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mkt) (planBuffer a bb (held != 0)) u0 = .ok kAmt u0 ∧
        keepAsked ix.ptr ix.len kAmt u0 = .ok () u0 ∧
        (if splitProtocol a pb bb lb (held != 0) > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault protocolTok tokProg (splitProtocol a pb bb lb (held != 0)) (AccountView.keyPtr mrec) bump else pure ()) u0 = .ok () u1 ∧
        (if planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt > 0 then
          cpiClaimReward percProg dex mkt splitPda mint dexVault bufTok tokProg (planBuffer a bb (held != 0) - kAmt + splitLiquidity a pb bb lb (held != 0) (lp != mkt) + kAmt) (AccountView.keyPtr mrec) bump
          else pure ()) u1 = .ok () u2 ∧
        (if planBuffer a bb (held != 0) - kAmt > 0 then
          cpiDeposit IxOp.depositBuffer percProg dex mkt splitPda bufTok mint dexVault tokProg mrec (planBuffer a bb (held != 0) - kAmt) else pure ()) u2 = .ok () u3 ∧
        afterBuffer percProg dex mkt splitPda mint dexVault creatorTok tokProg bufTok mrec lp (splitProtocol a pb bb lb (held != 0)) (planBuffer a bb (held != 0))
          (splitLiquidity a pb bb lb (held != 0) (lp != mkt)) (splitCreator a pb bb lb (held != 0) (lp != mkt)) lb kept kAmt bump u3 = .ok () t := by
      have h0 := (bind_ok_iff _ _ _ _ _).mp h
      clear h
      obtain ⟨kAmt, uk, hk, h⟩ := h0
      have ek' := (keptNow_ok hk).1
      subst ek'
      try dsimp only at h
      obtain ⟨⟨⟩, uk', hk2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      have ek2 := (keepAsked_ok hk2).1
      rw [ek2] at hk2 h
      try dsimp only at h
      obtain ⟨pos, h⟩ := SvmPeel.bind_require_ok h
      replace h := SvmPeel.bind_loadU8_ok h
      obtain ⟨⟨⟩, u1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨⟨⟩, u2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      obtain ⟨⟨⟩, u3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      exact ⟨of_decide_eq_true pos, kAmt, _, u1, u2, u3, hk, hk2, h1, h2, h3, h⟩
    rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
    · rw [ite_eq_left z]
      refine ⟨mkt, s1, rfl, fin mkt s1 ?_⟩
      first
        | exact h
        | (simp only [join_if]; exact h)
    · rw [ite_eq_right z]
      obtain ⟨lp, u0, hl, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
      refine ⟨lp, u0, hl, fin lp u0 ?_⟩
      first
        | exact h
        | (simp only [join_if]; exact h)
  obtain ⟨lp, u0, hl, pos, kAmt, bump, u1, u2, u3, hk, hk2, h1, h2, h3, h4⟩ := key
  exact ⟨a, kept, pb, bb, lb, held, by first | rfl | exact ea.symm, by first | rfl | exact ek.symm, pos,
    by first | rfl | exact ep.symm, by first | rfl | exact eb.symm, by first | rfl | exact el.symm, hh, lp, kAmt, bump, u0, u1, u2, u3, hl, hk, hk2, h1, h2, h3, h4⟩

/-! ## `Leave` -/

/-- THEOREM LV11 `leaveAmt_ok`: the part of the counted fees is `floor (kept * burned / total)`, and computing it changes nothing. -/
theorem leaveAmt_ok {kept burned total r : UInt64} {s t : SvmState} (h : leaveAmt kept burned total s = .ok r t) :
    t = s ∧ r.toNat = kept.toNat * burned.toNat / total.toNat := by
  unfold leaveAmt at h
  rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
  · cases h
    have e : kept = 0 ∨ burned = 0 := by simpa using z
    refine ⟨rfl, ?_⟩
    rcases e with e | e <;> simp [e]
  · obtain ⟨-, hq, ht⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h
    exact ⟨ht, hq⟩

/-- THEOREM LV12 `leave_share_never_falls`, MODEL-LEVEL: it names no function a handler reaches. Whoever leaves with `a` of `total` shares
    takes `floor (kept * a / total)`; what is counted for each share that stays is then at least what it was. So it does not matter who goes first. -/
theorem leave_share_never_falls (kept a total : Nat) :
    kept * (total - a) ≤ (kept - kept * a / total) * total := by
  rw [Nat.sub_mul, Nat.mul_sub]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

/-- THEOREM LV13 `leave_steps_no_more`, MODEL-LEVEL: it names no function a handler reaches. Leaving with `a` shares and then with `b` more gives
    no more than leaving with `a + b` at once. -/
theorem leave_steps_no_more (kept a b total : Nat) (h : a + b ≤ total) :
    kept * a / total + (kept - kept * a / total) * b / (total - a) ≤ kept * (a + b) / total := by
  rcases Nat.eq_zero_or_pos total with ht | ht
  · subst ht; simp
  rw [Nat.le_div_iff_mul_le ht]
  have hp : kept * a / total * total ≤ kept * a := Nat.div_mul_le_self _ _
  have hpk : kept * a / total ≤ kept := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm total]
    exact Nat.mul_le_mul_left kept (by omega)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show a + b + c - a = b + c by omega]
  generalize kept * a / (a + b + c) = p at hp hpk ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hpk
  rw [show p + m - p = m by omega]
  rcases Nat.eq_zero_or_pos (b + c) with hr | hr
  · have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst hb; subst hc; simpa using hp
  have hq : m * b / (b + c) * (b + c) ≤ m * b := Nat.div_mul_le_self _ _
  generalize m * b / (b + c) = q at hq ⊢
  have h1 : p * (b + c) ≤ m * a := by
    have e : p * (a + b + c) = p * a + p * (b + c) := by rw [Nat.add_assoc, Nat.mul_add]
    have f : (p + m) * a = p * a + m * a := Nat.add_mul _ _ _
    omega
  apply Nat.le_of_mul_le_mul_right (c := b + c) _ hr
  have e1 : (p + q) * (a + b + c) * (b + c) = p * (a + b) * (b + c) + p * (b + c) * c + q * (b + c) * (a + b + c) := by
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  have e2 : (p + m) * (a + b) * (b + c) = p * (a + b) * (b + c) + (m * a * c + m * b * (a + b + c)) := by
    simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  have i1 : p * (b + c) * c ≤ m * a * c := Nat.mul_le_mul_right c h1
  have i2 : q * (b + c) * (a + b + c) ≤ m * b * (a + b + c) := Nat.mul_le_mul_right _ hq
  rw [e1, e2]
  omega

/-- THEOREM LV14 `checkBufPool_ok`: what `Leave` takes as the buffer pool is the market's buffer key and our pool of this market (LV6). -/
theorem checkBufPool_ok {pool mkt : AccountView} {cData mData : Ptr} {s t : SvmState} (h : checkBufPool pool mkt cData mData s = .ok () t) :
    t = s ∧ readPubkey s (AccountView.keyPtr pool) = readPubkey s (mData + MktOff.bufferAuth) ∧ bufOurs pool mkt cData mData s = .ok 1 s := by
  unfold checkBufPool at h
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold requireKeyEq at h1
  replace h1 := SvmPeel.bind_pubkeyEq_ok h1
  obtain ⟨e, es⟩ := (require_ok_iff _ _ _ _ _).mp h1
  rw [es] at h
  obtain ⟨ours, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have o : SvmPeel.PureOp (bufOurs pool mkt cData mData) := by
    unfold bufOurs
    refine ⟨?_⟩
    repeat first
      | exact PureM.pure _
      | (refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_; try dsimp only)
      | split
  have es2 : s2 = s := o.pureM _ _ _ h2
  obtain ⟨e1, et⟩ := (require_ok_iff _ _ _ _ _).mp h
  have e1' : ours = 1 := by simpa using e1
  subst e1'; subst es2
  exact ⟨et, by simpa using e, h2⟩

instance (a b : AccountView) (p q : Ptr) : SvmPeel.PureOp (marketThere a b p q) := by
  unfold marketThere
  refine ⟨?_⟩
  repeat first
    | exact PureM.pure _
    | (refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_; try dsimp only)
    | split

/-- THEOREM LV20 `checkEnded_ok`: either the market is there (`marketThere`), it has ended, nothing is left to split and account 11 is its
    buffer pool (LV14), or it is gone, no shares are named and `checkGonePool` (LV21) took account 11. -/
theorem checkEnded_ok {pool mkt percProg splitPda : AccountView} {cData rData : Ptr} {shares : UInt64} {s t : SvmState}
    (h : checkEnded pool mkt percProg splitPda cData rData shares s = .ok () t) :
    ∃ there, marketThere mkt percProg cData rData s = .ok there s ∧
      ((there = 1 ∧ t = s ∧ s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED ∧
          s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) = 0 ∧
          readPubkey s (AccountView.keyPtr pool) = readPubkey s (AccountView.dataPtr mkt + MktOff.bufferAuth) ∧
          bufOurs pool mkt cData (AccountView.dataPtr mkt) s = .ok 1 s) ∨
        (there ≠ 1 ∧ shares = 0 ∧ checkGonePool pool cData rData s = .ok () t)) := by
  unfold checkEnded at h
  obtain ⟨there, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have es : s1 = s := (inferInstance : SvmPeel.PureOp (marketThere mkt percProg cData rData)).pureM _ _ _ h1
  rw [es] at h1 h
  refine ⟨there, h1, ?_⟩
  rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
  · try dsimp only at h
    obtain ⟨⟨⟩, s2, h2, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    unfold requireKeyEq at h2
    replace h2 := SvmPeel.bind_pubkeyEq_ok h2
    obtain ⟨-, e2⟩ := (require_ok_iff _ _ _ _ _).mp h2
    rw [e2] at h
    replace h := SvmPeel.bind_loadU8_ok h
    obtain ⟨st, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨⟨⟩, s3, h3, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    obtain ⟨e3, hkey, hours⟩ := checkBufPool_ok h3
    rw [e3] at h
    replace h := SvmPeel.bind_loadU64_ok h
    obtain ⟨acc, et⟩ := (require_ok_iff _ _ _ _ _).mp h
    exact .inl ⟨by simpa using z, et, by simpa using st, by simpa using acc, hkey, hours⟩
  · obtain ⟨z0, h⟩ := SvmPeel.bind_require_ok h
    exact .inr ⟨by simpa using z, by simpa using z0, h⟩

/-- THEOREM LV21 `checkGonePool_ok`: the pool taken once the market is gone is our InsuranceModule's buffer pool of the record's market and
    number, for our Core, dex and coin, and `verifyBufPoolPda` took its address for the config's two waits. -/
theorem checkGonePool_ok {pool : AccountView} {cData rData : Ptr} {s t : SvmState} (h : checkGonePool pool cData rData s = .ok () t) :
    readPubkey s (AccountView.ownerPtr pool) = readPubkey s (cData + CfgOff.insModuleProg) ∧
    s.readU32 (AccountView.dataPtr pool + PoolOff.magic) = MAGIC_POOL ∧ s.readU8 (AccountView.dataPtr pool + PoolOff.poolKind) = 1 ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.market) = readPubkey s (rData + RecOff.market) ∧
    s.readU64 (AccountView.dataPtr pool + PoolOff.marketId) = s.readU64 (rData + RecOff.marketId) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.percProg) = readPubkey s (cData + CfgOff.percProg) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.dex) = readPubkey s (cData + CfgOff.dex) ∧
    readPubkey s (AccountView.dataPtr pool + PoolOff.mint) = readPubkey s (cData + CfgOff.quoteMint) ∧
    verifyBufPoolPda (rData + RecOff.market) (s.readU64 (cData + CfgOff.bufCooldown)) (s.readU64 (cData + CfgOff.bufDelay))
      (s.readU8 (AccountView.dataPtr pool + PoolOff.bump)) (cData + CfgOff.insModuleProg) (AccountView.keyPtr pool) s = .ok () t := by
  unfold checkGonePool at h
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h1, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_dataLen_ok h
  obtain ⟨-, h⟩ := SvmPeel.bind_require_ok h
  try dsimp only at h
  replace h := SvmPeel.bind_loadU32_ok h
  obtain ⟨h2, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  obtain ⟨h3, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h4, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok (SvmPeel.bind_loadU64_ok h)
  obtain ⟨h5, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h6, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h7, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_pubkeyEq_ok h
  obtain ⟨h8, h⟩ := SvmPeel.bind_require_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU64_ok h
  replace h := SvmPeel.bind_loadU8_ok h
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, by simpa using h6,
    by simpa using h7, by simpa using h8, h⟩

/-- What `Leave` does after the pool's call: the shares that are gone are read off the pool, their part of what is kept goes to `dest`, and the
    rest stays counted. The text of `handleLeave`. -/
def afterExit (tokProg splitPda dest keptTok pool mrec : AccountView) (held total : UInt64) : SolanaM Unit := do
  let rData := AccountView.dataPtr mrec
  let left ← loadU64 (AccountView.dataPtr pool) PoolOff.totalShares
  SolanaM.require (left <= total) LErr.badBufferAuth
  let burned := total - left
  let amt ← leaveAmt held burned total
  if amt > 0 then
    payKept tokProg keptTok dest splitPda mrec amt
  storeU64 rData RecOff.kept (held - amt)
  log64 EVT_LEAVE amt burned (held - amt) 0

set_option maxHeartbeats 2000000 in
/-- THEOREM LV15 `leave_pays_its_part`: every run of `Leave` that succeeds. `checkEnded` (LV20) took the market and the pool (`v`). Then the
    only steps are the pool's call, `Forfeit` for `shares = 0` and `Withdraw` otherwise (`u`), and `afterExit` with `held`, what the record
    counts, and the pool's shares from before the call. -/
theorem leave_pays_its_part {input : Ptr} {s t : SvmState} (h : handleLeave input s = .ok () t) :
    ∃ n ix progId mrec percProg dex mkt splitPda mint dexVault tokProg imProg pool receipt owner dest keptTok,
      Input.parseIxOnly input s = .ok (n, Input.firstAccount input, ix, progId) s ∧
      (Next s (Input.firstAccount input) mrec ∧ Next s mrec percProg ∧ Next s percProg dex ∧ Next s dex mkt ∧ Next s mkt splitPda ∧ Next s splitPda mint ∧ Next s mint dexVault ∧
        Next s dexVault tokProg ∧ Next s tokProg imProg ∧ Next s imProg pool ∧ Next s pool receipt ∧ Next s receipt owner ∧ Next s owner dest ∧ Next s dest keptTok) ∧
      ∃ held total v u, held = s.readU64 (AccountView.dataPtr mrec + RecOff.kept) ∧
        checkEnded pool mkt percProg splitPda (AccountView.dataPtr (Input.firstAccount input)) (AccountView.dataPtr mrec) (s.readU64 (ix.ptr + 1)) s = .ok () v ∧
        total = v.readU64 (AccountView.dataPtr pool + PoolOff.totalShares) ∧
        ((s.readU64 (ix.ptr + 1) = 0 ∧ cpiPoolForfeit imProg pool receipt owner mkt v = .ok () u) ∨
          (s.readU64 (ix.ptr + 1) ≠ 0 ∧ cpiPoolWithdraw imProg pool receipt owner dex mkt dest mint dexVault tokProg percProg
            (s.readU64 (ix.ptr + 1)) (s.readU64 (ix.ptr + 9)) v = .ok () u)) ∧
        afterExit tokProg splitPda dest keptTok pool mrec held total u = .ok () t := by
  unfold handleLeave at h
  obtain ⟨⟨n, cfg, ix, progId⟩, h0, h⟩ := SvmPeel.bind_pureM_ok h
  have er : cfg = Input.firstAccount input := by
    unfold Input.parseIxOnly at h0
    obtain ⟨n', -, h0⟩ := SvmPeel.bind_pureM_ok h0
    obtain ⟨a', -, h0⟩ := SvmPeel.bind_pureM_ok h0
    replace h0 := SvmPeel.bind_rawLoadU64_ok h0
    cases h0
    rfl
  try dsimp only at h
  subst er
  replace h := (SvmPeel.bind_require_ok h).2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mrec, c1, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨percProg, c2, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dex, c3, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mkt, c4, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨splitPda, c5, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨mint, c6, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dexVault, c7, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨tokProg, c8, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨imProg, c9, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨pool, c10, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨receipt, c11, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨owner, c12, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨dest, c13, h⟩ := h2
  have h2 := SvmPeel.bind_pureM_ok h; clear h; obtain ⟨keptTok, c14, h⟩ := h2
  refine ⟨n, ix, progId, mrec, percProg, dex, mkt, splitPda, mint, dexVault, tokProg, imProg, pool, receipt, owner, dest, keptTok, h0,
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, ?_⟩
  clear h0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  svm_peel_all h
  have h2 := (bind_ok_iff _ _ _ _ _).mp h; clear h; obtain ⟨⟨⟩, v, hp, hr⟩ := h2
  try dsimp only at hr
  replace hr := SvmPeel.bind_loadU64_ok hr
  try dsimp only at hr
  refine ⟨s.readU64 (AccountView.dataPtr mrec + RecOff.kept), v.readU64 (AccountView.dataPtr pool + PoolOff.totalShares), v, ?_⟩
  rcases ite_run hr with ⟨z, hb⟩ | ⟨z, hb⟩
  · obtain ⟨⟨⟩, u, hc, ha⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    exact ⟨u, rfl, hp, rfl, .inl ⟨by simpa using z, hc⟩, ha⟩
  · obtain ⟨⟨⟩, u, hc, ha⟩ := (bind_ok_iff _ _ _ _ _).mp hb
    exact ⟨u, rfl, hp, rfl, .inr ⟨by simpa using z, hc⟩, ha⟩

/-- THEOREM LV16 `afterExit_pays`: `Leave` then pays, by `payKept`, `floor (held * (total - left) / total)`, `left` being what the pool has after
    its call, and counts `held` less that. -/
theorem afterExit_pays {tokProg splitPda dest keptTok pool mrec : AccountView} {held total : UInt64} {s t : SvmState}
    (h : afterExit tokProg splitPda dest keptTok pool mrec held total s = .ok () t) :
    s.readU64 (AccountView.dataPtr pool + PoolOff.totalShares) ≤ total ∧
    ∃ amt u, amt.toNat = held.toNat * (total - s.readU64 (AccountView.dataPtr pool + PoolOff.totalShares)).toNat / total.toNat ∧
      (if amt > 0 then payKept tokProg keptTok dest splitPda mrec amt else pure ()) s = .ok () u ∧
      (storeU64 (AccountView.dataPtr mrec) RecOff.kept (held - amt) >>= fun _ =>
        log64 EVT_LEAVE amt (total - s.readU64 (AccountView.dataPtr pool + PoolOff.totalShares)) (held - amt) 0) u = .ok () t := by
  unfold afterExit at h
  replace h := SvmPeel.bind_loadU64_ok h
  obtain ⟨hl, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨amt, s1, ha, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨es, hq⟩ := leaveAmt_ok ha
  subst es
  refine ⟨of_decide_eq_true hl, amt, ?_⟩
  try dsimp only at h
  rcases ite_run h with ⟨z, h⟩ | ⟨z, h⟩
  · obtain ⟨⟨⟩, u, hc, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
    exact ⟨u, hq, by rw [ite_eq_left z]; exact hc, h⟩
  · exact ⟨_, hq, by rw [ite_eq_right z]; rfl, h⟩

/-- THEOREM LV17 `countKept_named`: once something is kept, more is counted only for the account that the record names. -/
theorem countKept_named {rData keyPtr : Ptr} {kept tAmt : UInt64} {s t : SvmState} (h : countKept rData keyPtr kept tAmt s = .ok () t)
    (more : tAmt > 0) (nz : kept ≠ 0) : readPubkey s keyPtr = readPubkey s (rData + RecOff.keptAt) := by
  unfold countKept at h
  rcases ite_run h with ⟨-, h⟩ | ⟨z, -⟩
  · rcases ite_run h with ⟨w, -⟩ | ⟨-, h⟩
    · exact absurd (by simpa using w) nz
    · obtain ⟨⟨⟩, s1, h1, -⟩ := (bind_ok_iff _ _ _ _ _).mp h
      unfold requireKeyEq at h1
      replace h1 := SvmPeel.bind_pubkeyEq_ok h1
      obtain ⟨e, -⟩ := (require_ok_iff _ _ _ _ _).mp h1
      simpa using e
  · exact absurd more z

/-- THEOREM LV18 `payKept_ok`: what is kept is paid out of the account that the record names and of no other. -/
theorem payKept_ok {tokProg keptTok destTok splitPda mrec : AccountView} {amount : UInt64} {s t : SvmState}
    (h : payKept tokProg keptTok destTok splitPda mrec amount s = .ok () t) :
    readPubkey s (AccountView.keyPtr keptTok) = readPubkey s (AccountView.dataPtr mrec + RecOff.keptAt) ∧
    cpiPayKept tokProg keptTok destTok splitPda amount (AccountView.keyPtr mrec)
      (s.readU8 (AccountView.dataPtr mrec + RecOff.splitBump)) s = .ok () t := by
  unfold payKept at h
  obtain ⟨⟨⟩, s1, h1, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  unfold requireKeyEq at h1
  replace h1 := SvmPeel.bind_pubkeyEq_ok h1
  obtain ⟨e, es⟩ := (require_ok_iff _ _ _ _ _).mp h1
  rw [es] at h
  replace h := SvmPeel.bind_loadU8_ok h
  exact ⟨by simpa using e, h⟩

/-- THEOREM LV19 `leave_never_empties`, MODEL-LEVEL: it names no function a handler reaches. While some of the `total` shares never leave, what
    is kept never gets to 0, so the account that holds it always holds something and cannot be closed. -/
theorem leave_never_empties (kept a total : Nat) (k : 0 < kept) (h : a < total) : 0 < kept - kept * a / total := by
  have : kept * a / total < kept := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.mul_lt_mul_of_pos_left h k
  omega

end Companions.Launcher.Verify
