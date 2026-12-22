import Percolator.Reward.Audit.RewardLiveness
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.ConstructiveCpiFwd
import Percolator.Reward.Proofs.RewardHelpers
import LeanSVM.Verify.AgaveAuto

/-!
# Percolator.Reward.Proofs.RewardBurnPrep

Stack buffer preparation forward lemmas for `RewardModule.writeRewPdaSeeds` and
`RewardModule.tokenBurnSigned` up to `sysInvokeSignedC`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-- Reading a `UInt32` at `p` is preserved by writing a `UInt64` at a disjoint span `q`. -/
private theorem readU32_writeU64_disjoint (st : SvmState) (q p : UInt64) (v : UInt64)
    (hq : q.toNat + 8 ≤ 2 ^ 64) (hp : p.toNat + 4 ≤ 2 ^ 64)
    (hDisj : spansDisjoint q 8 p 4) :
    (st.writeU64 q v).readU32 p = st.readU32 p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  apply readU32_eq_of_memEqRange (by omega)
  intro x hx
  unfold inSpan at hx
  exact mem_writeU64_outside_span st q x v hq (fun hs => by
    unfold inSpan at hs
    unfold spansDisjoint at hDisj
    omega)

/-- Forward spec for `writeRewPdaSeeds`: writes the 3-seed PDA buffer `[TAG_REW_AUTH, cfgKey, bump]`
    inside `[sbuf, sbuf + 72)` and returns `sbuf + 56`, preserving all memory outside `[sbuf, sbuf + 72)`
    and all non-mem/stackSp metadata. -/
theorem writeRewPdaSeeds_fwd (sbuf cfgKeyPtr : Ptr) (bump : UInt8) (s : SvmState)
    (hHi : sbuf.toNat + 72 ≤ STACK_MEM_HI.toNat) :
    ∃ t,
      writeRewPdaSeeds sbuf cfgKeyPtr bump s = .ok (sbuf + 56) t ∧
      PlainStep s t ∧ t.stackSp = s.stackSp ∧
      (∀ x, ¬ inSpanNat sbuf 72 x → t.mem x = s.mem x) ∧
      t.readU32 sbuf = TAG_REW_AUTH ∧
      t.mem (sbuf + 4) = bump ∧
      t.readU64 (sbuf + 8 + 0) = sbuf ∧
      t.readU64 (sbuf + 8 + 8) = 4 ∧
      t.readU64 (sbuf + 8 + 16) = cfgKeyPtr ∧
      t.readU64 (sbuf + 8 + 24) = 32 ∧
      t.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧
      t.readU64 (sbuf + 8 + 40) = 1 ∧
      t.readU64 (sbuf + 56 + 0) = sbuf + 8 ∧
      t.readU64 (sbuf + 56 + 8) = 3 := by
  have hSt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4n : (4 : UInt64).toNat = 4 := rfl
  obtain ⟨t, ht⟩ : ∃ t, writeRewPdaSeeds sbuf cfgKeyPtr bump s = .ok (sbuf + 56) t := ⟨_, rfl⟩
  have hPlain : PlainStep s t ∧ t.stackSp = s.stackSp := by
    unfold writeRewPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at ht
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at ht
    cases ht
    exact ⟨⟨_, _, rfl⟩, rfl⟩
  have hA (a b : UInt64) (hab : a.toNat + b.toNat ≤ 72) :
      (sbuf + a + b).toNat = sbuf.toNat + a.toNat + b.toNat := by
    have ha : (sbuf + a).toNat = sbuf.toNat + a.toNat := u64_add_toNat_noWrap (by omega)
    have h2 : (sbuf + a).toNat + b.toNat < 2 ^ 64 := by omega
    rw [u64_add_toNat_noWrap h2, ha]
  have h4 : (sbuf + 4).toNat = sbuf.toNat + 4 := u64_add_ofNat_toNat_noWrap (k := 4) (by omega)
  have hMemEq : ∀ x, ¬ inSpanNat sbuf 72 x → t.mem x = s.mem x := by
    intro x hx
    unfold writeRewPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at ht
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at ht
    cases ht
    have hO2 (a b : UInt64) (hab : a.toNat + b.toNat + 8 ≤ 72) :
        (sbuf + a + b).toNat + 8 ≤ 2 ^ 64 ∧ ¬ inSpan (sbuf + a + b) 8 x := by
      have hb := hA a b (by omega)
      refine ⟨by omega, fun hs => hx ?_⟩
      unfold inSpan at hs
      exact ⟨by omega, by omega⟩
    rw [mem_writeU64_outside_span _ _ _ _ (hO2 56 8 (by decide)).1 (hO2 56 8 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 56 0 (by decide)).1 (hO2 56 0 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 40 (by decide)).1 (hO2 8 40 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 32 (by decide)).1 (hO2 8 32 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 24 (by decide)).1 (hO2 8 24 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 16 (by decide)).1 (hO2 8 16 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 8 (by decide)).1 (hO2 8 8 (by decide)).2,
        mem_writeU64_outside_span _ _ _ _ (hO2 8 0 (by decide)).1 (hO2 8 0 (by decide)).2]
    have hNe4 : x ≠ sbuf + 4 := fun h => hx (by
      subst h
      exact ⟨by omega, by omega⟩)
    rw [mem_writeU8_ne _ _ _ _ hNe4, UInt64.add_zero]
    exact mem_writeU32_outside_span _ _ _ _ (by omega) (fun hs => hx (by
      unfold inSpan at hs
      exact ⟨hs.1, by omega⟩))
  have hReads :
      t.readU32 sbuf = TAG_REW_AUTH ∧ t.mem (sbuf + 4) = bump ∧
      t.readU64 (sbuf + 8 + 0) = sbuf ∧ t.readU64 (sbuf + 8 + 8) = 4 ∧
      t.readU64 (sbuf + 8 + 16) = cfgKeyPtr ∧ t.readU64 (sbuf + 8 + 24) = 32 ∧
      t.readU64 (sbuf + 8 + 32) = sbuf + 4 ∧ t.readU64 (sbuf + 8 + 40) = 1 ∧
      t.readU64 (sbuf + 56 + 0) = sbuf + 8 ∧ t.readU64 (sbuf + 56 + 8) = 3 := by
    unfold writeRewPdaSeeds storeU32 rawStoreU32 storeU8 rawStoreU8 storeU64 rawStoreU64 at ht
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at ht
    cases ht
    have h64_8 (a b : UInt64) (hab : a.toNat + b.toNat + 8 ≤ 72) :
        (sbuf + a + b).toNat + 8 ≤ 2 ^ 64 := by
      have := hA a b (by omega)
      omega
    have hD64 (a1 b1 a2 b2 : UInt64) (h1 : a1.toNat + b1.toNat + 8 ≤ 72)
        (h2 : a2.toNat + b2.toNat + 8 ≤ 72)
        (hSep : a1.toNat + b1.toNat + 8 ≤ a2.toNat + b2.toNat ∨
          a2.toNat + b2.toNat + 8 ≤ a1.toNat + b1.toNat) (st : SvmState) (v : UInt64) :
        (st.writeU64 (sbuf + a2 + b2) v).readU64 (sbuf + a1 + b1) = st.readU64 (sbuf + a1 + b1) :=
      readU64_writeU64_disjoint_span st (sbuf + a2 + b2) (sbuf + a1 + b1) v
        (h64_8 a2 b2 h2) (h64_8 a1 b1 h1) (by
          have p1 := hA a1 b1 (by omega)
          have p2 := hA a2 b2 (by omega)
          unfold spansDisjoint
          omega)
    have hD32 (a b : UInt64) (h1 : a.toNat + b.toNat + 8 ≤ 72) (h2 : 4 ≤ a.toNat + b.toNat)
        (st : SvmState) (v : UInt64) :
        (st.writeU64 (sbuf + a + b) v).readU32 sbuf = st.readU32 sbuf :=
      readU32_writeU64_disjoint st (sbuf + a + b) sbuf v (h64_8 a b h1) (by omega) (by
        have p := hA a b (by omega)
        unfold spansDisjoint
        omega)
    have hD8 (a b : UInt64) (h1 : a.toNat + b.toNat + 8 ≤ 72) (h2 : 8 ≤ a.toNat + b.toNat)
        (st : SvmState) (v : UInt64) :
        (st.writeU64 (sbuf + a + b) v).mem (sbuf + 4) = st.mem (sbuf + 4) :=
      mem_writeU64_outside_span st (sbuf + a + b) (sbuf + 4) v (h64_8 a b h1) (by
        have p := hA a b (by omega)
        unfold inSpan
        omega)
    have hSame (a b : UInt64) (st : SvmState) (v : UInt64) :
        (st.writeU64 (sbuf + a + b) v).readU64 (sbuf + a + b) = v :=
      SvmState.readU64_writeU64_same st (sbuf + a + b) v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hD32 56 8 (by decide) (by decide), hD32 56 0 (by decide) (by decide),
          hD32 8 40 (by decide) (by decide), hD32 8 32 (by decide) (by decide),
          hD32 8 24 (by decide) (by decide), hD32 8 16 (by decide) (by decide),
          hD32 8 8 (by decide) (by decide), hD32 8 0 (by decide) (by decide)]
      have hW8 : ∀ st : SvmState, (st.writeU8 (sbuf + 4) bump).readU32 sbuf = st.readU32 sbuf :=
        fun st => readU32_eq_of_memEqRange (by omega) fun x hx =>
          mem_writeU8_ne st (sbuf + 4) x bump (fun h => by
            unfold inSpan at hx
            subst h
            omega)
      rw [hW8, UInt64.add_zero]
      exact readU32_writeU32_same _ _ _
    · rw [hD8 56 8 (by decide) (by decide), hD8 56 0 (by decide) (by decide),
          hD8 8 40 (by decide) (by decide), hD8 8 32 (by decide) (by decide),
          hD8 8 24 (by decide) (by decide), hD8 8 16 (by decide) (by decide),
          hD8 8 8 (by decide) (by decide), hD8 8 0 (by decide) (by decide)]
      simp [SvmState.writeU8]
    · rw [hD64 8 0 56 8 (by decide) (by decide) (by decide),
          hD64 8 0 56 0 (by decide) (by decide) (by decide),
          hD64 8 0 8 40 (by decide) (by decide) (by decide),
          hD64 8 0 8 32 (by decide) (by decide) (by decide),
          hD64 8 0 8 24 (by decide) (by decide) (by decide),
          hD64 8 0 8 16 (by decide) (by decide) (by decide),
          hD64 8 0 8 8 (by decide) (by decide) (by decide)]
      exact hSame 8 0 _ _
    · rw [hD64 8 8 56 8 (by decide) (by decide) (by decide),
          hD64 8 8 56 0 (by decide) (by decide) (by decide),
          hD64 8 8 8 40 (by decide) (by decide) (by decide),
          hD64 8 8 8 32 (by decide) (by decide) (by decide),
          hD64 8 8 8 24 (by decide) (by decide) (by decide),
          hD64 8 8 8 16 (by decide) (by decide) (by decide)]
      exact hSame 8 8 _ _
    · rw [hD64 8 16 56 8 (by decide) (by decide) (by decide),
          hD64 8 16 56 0 (by decide) (by decide) (by decide),
          hD64 8 16 8 40 (by decide) (by decide) (by decide),
          hD64 8 16 8 32 (by decide) (by decide) (by decide),
          hD64 8 16 8 24 (by decide) (by decide) (by decide)]
      exact hSame 8 16 _ _
    · rw [hD64 8 24 56 8 (by decide) (by decide) (by decide),
          hD64 8 24 56 0 (by decide) (by decide) (by decide),
          hD64 8 24 8 40 (by decide) (by decide) (by decide),
          hD64 8 24 8 32 (by decide) (by decide) (by decide)]
      exact hSame 8 24 _ _
    · rw [hD64 8 32 56 8 (by decide) (by decide) (by decide),
          hD64 8 32 56 0 (by decide) (by decide) (by decide),
          hD64 8 32 8 40 (by decide) (by decide) (by decide)]
      exact hSame 8 32 _ _
    · rw [hD64 8 40 56 8 (by decide) (by decide) (by decide),
          hD64 8 40 56 0 (by decide) (by decide) (by decide)]
      exact hSame 8 40 _ _
    · rw [hD64 56 0 56 8 (by decide) (by decide) (by decide)]
      exact hSame 56 0 _ _
    · exact hSame 56 8 _ _
  exact ⟨t, ht, hPlain.1, hPlain.2, hMemEq, hReads⟩

private theorem writeMeta_fwd (p : Ptr) (acc : AccountView) (w sg : UInt8) (a : SvmState) :
    ∃ b, CPI.writeMeta p acc w sg a = .ok () b ∧ PlainStep a b :=
  ⟨_, rfl, _, _, rfl⟩

private theorem writeAccountInfo_fwd (p : Ptr) (acc : AccountView) (a : SvmState) :
    ∃ b, CPI.writeAccountInfo p acc a = .ok () b ∧ PlainStep a b :=
  ⟨_, rfl, _, _, rfl⟩

private theorem writeInstruction_fwd (ix pk mp nm dp dl : UInt64) (a : SvmState) :
    ∃ b, CPI.writeInstruction ix pk mp nm dp dl a = .ok () b ∧ PlainStep a b :=
  ⟨_, rfl, _, _, rfl⟩

private theorem add_k_lt {p : Ptr} (a : Nat) (h : p.toNat + 344 < 2 ^ 64) (ha : a ≤ 344) :
    (p + UInt64.ofNat a).toNat = p.toNat + a :=
  u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left ha _) h)

private theorem add_ab_lt {p : Ptr} (a b : Nat) (h : p.toNat + 344 < 2 ^ 64) (hab : a + b ≤ 344) :
    (p + UInt64.ofNat a + UInt64.ofNat b).toNat = p.toNat + (a + b) := by
  have ha : (p + UInt64.ofNat a).toNat = p.toNat + a :=
    add_k_lt a h (Nat.le_trans (Nat.le_add_right a b) hab)
  have hb : (p + UInt64.ofNat a + UInt64.ofNat b).toNat = (p + UInt64.ofNat a).toNat + b :=
    u64_add_ofNat_toNat_noWrap (by
      rw [ha, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hab _) h)
  rw [hb, ha, Nat.add_assoc]

private theorem add_abc_lt {p : Ptr} (a b c : Nat) (h : p.toNat + 344 < 2 ^ 64) (habc : a + b + c ≤ 344) :
    (p + UInt64.ofNat a + UInt64.ofNat b + UInt64.ofNat c).toNat = p.toNat + (a + b + c) := by
  have hab : (p + UInt64.ofNat a + UInt64.ofNat b).toNat = p.toNat + (a + b) :=
    add_ab_lt a b h (Nat.le_trans (Nat.le_add_right (a + b) c) habc)
  have hc : (p + UInt64.ofNat a + UInt64.ofNat b + UInt64.ofNat c).toNat =
      (p + UInt64.ofNat a + UInt64.ofNat b).toNat + c :=
    u64_add_ofNat_toNat_noWrap (by
      rw [hab, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left habc _) h)
  rw [hc, hab, Nat.add_assoc]

private theorem plain_trans {a b d : SvmState} (h1 : PlainStep a b) (h2 : PlainStep b d) :
    PlainStep a d := by
  obtain ⟨_, _, rfl⟩ := h1
  obtain ⟨_, _, rfl⟩ := h2
  exact ⟨_, _, rfl⟩

/-- Compact specification of the prepared stack state right before `sysInvokeSignedC`
    in `RewardModule.tokenBurnSigned`. -/
structure BurnPrepState (tok esc mint auth cfg : AccountView) (amt : UInt64) (bump : UInt8)
    (s s11 : SvmState) (buf : Ptr) : Prop where
  run : ∀ (k : SvmState → SvmStep Unit),
    k s11 =
    (do
      let rc ← sysInvokeSignedC buf (buf + 88) 3 (buf + 272 + 56) 1
      SolanaM.require (rc == 0) rc) s11 →
    tokenBurnSigned tok esc mint auth amt (keyPtr cfg) bump s = k s11
  plain : PlainStep s s11
  sp : s11.stackSp = buf
  outside : ∀ x, ¬ inSpanNat buf 344 x → s11.mem x = s.mem x
  ixProg : s11.readU64 buf = keyPtr tok
  ixMp : s11.readU64 (buf + 8) = buf + 40
  ixMl : s11.readU64 (buf + 16) = 3
  ixDp : s11.readU64 (buf + 24) = buf + 256
  ixDl : s11.readU64 (buf + 32) = 9
  m0K : s11.readU64 (buf + 40) = keyPtr esc
  m0W : s11.mem (buf + 40 + 8) = 1
  m0S : s11.mem (buf + 40 + 9) = 0
  m1K : s11.readU64 (buf + 40 + 16) = keyPtr mint
  m1W : s11.mem (buf + 40 + 16 + 8) = 1
  m1S : s11.mem (buf + 40 + 16 + 9) = 0
  m2K : s11.readU64 (buf + 40 + 32) = keyPtr auth
  m2W : s11.mem (buf + 40 + 32 + 8) = 0
  m2S : s11.mem (buf + 40 + 32 + 9) = 1
  d0 : s11.mem (buf + 256) = 8
  d1 : s11.readU64 (buf + 256 + 1) = amt
  infos : decodeCpiInfos s11.mem (buf + 88) 3 =
    [{ infoPtr := buf + 88, keyPtr := keyPtr esc, lamportsPtr := esc + ABI.accLamportsOffset,
       dataLen := s.readU64 (esc + ABI.accDataLenOffset), dataPtr := dataPtr esc,
       ownerPtr := ownerPtr esc,
       isSigner := s.mem (esc + ABI.accIsSignerOffset) != 0,
       isWritable := s.mem (esc + ABI.accIsWritableOffset) != 0 },
     { infoPtr := buf + 88 + 56, keyPtr := keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
       dataLen := s.readU64 (mint + ABI.accDataLenOffset), dataPtr := dataPtr mint,
       ownerPtr := ownerPtr mint,
       isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0,
       isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 },
     { infoPtr := buf + 88 + 112, keyPtr := keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
       dataLen := s.readU64 (auth + ABI.accDataLenOffset), dataPtr := dataPtr auth,
       ownerPtr := ownerPtr auth,
       isSigner := s.mem (auth + ABI.accIsSignerOffset) != 0,
       isWritable := s.mem (auth + ABI.accIsWritableOffset) != 0 }]
  tag : s11.readU32 (buf + 272) = TAG_REW_AUTH
  bumpB : s11.mem (buf + 272 + 4) = bump
  se0 : s11.readU64 (buf + 272 + 8 + 0) = buf + 272
  se1 : s11.readU64 (buf + 272 + 8 + 8) = 4
  se2 : s11.readU64 (buf + 272 + 8 + 16) = keyPtr cfg
  se3 : s11.readU64 (buf + 272 + 8 + 24) = 32
  se4 : s11.readU64 (buf + 272 + 8 + 32) = buf + 272 + 4
  se5 : s11.readU64 (buf + 272 + 8 + 40) = 1
  sg0 : s11.readU64 (buf + 272 + 56 + 0) = buf + 272 + 8
  sg1 : s11.readU64 (buf + 272 + 56 + 8) = 3

private theorem read64_of_eq {a b : SvmState} {p : Ptr}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (heq : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → b.mem x = a.mem x) :
    b.readU64 p = a.readU64 p :=
  readU64_eq_of_memEqRange hp (fun x hx => by
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    exact heq x hx.1 (by omega))

private theorem accHdr_preserved {s st : SvmState} {buf acc : Ptr}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hAccLo : ACC_MEM_LO.toNat ≤ acc.toNat) (hAccHi : acc.toNat + 88 < 2 ^ 64)
    (hOut : ∀ x, ¬ inSpanNat buf 344 x → st.mem x = s.mem x) :
    st.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) ∧
    st.mem (acc + ABI.accIsSignerOffset) = s.mem (acc + ABI.accIsSignerOffset) ∧
    st.mem (acc + ABI.accIsWritableOffset) = s.mem (acc + ABI.accIsWritableOffset) := by
  have hStLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hAbv (p : Ptr) (hp : ACC_MEM_LO.toNat ≤ p.toNat) : st.mem p = s.mem p :=
    hOut p (fun h => by
      unfold inSpanNat at h
      omega)
  have hDlN : (acc + ABI.accDataLenOffset).toNat = acc.toNat + 80 := u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
  have hSigN : (acc + ABI.accIsSignerOffset).toNat = acc.toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  have hWrN : (acc + ABI.accIsWritableOffset).toNat = acc.toNat + 2 := u64_add_ofNat_toNat_noWrap (k := 2) (by omega)
  exact ⟨read64_of_eq (by omega) (fun x hx1 _ => hAbv x (by omega)),
    hAbv _ (by omega), hAbv _ (by omega)⟩

private theorem oneInfo_eq {s st s11 : SvmState} {p : Ptr} {acc : AccountView}
    (hpN : p.toNat + 56 < 2 ^ 64)
    (hMem : ∀ x, p.toNat ≤ x.toNat → x.toNat < p.toNat + 56 → s11.mem x = st.mem x)
    (hK : st.readU64 p = keyPtr acc)
    (hL : st.readU64 (p + 8) = acc + ABI.accLamportsOffset)
    (hDL : st.readU64 (p + 16) = s.readU64 (acc + ABI.accDataLenOffset))
    (hDP : st.readU64 (p + 24) = dataPtr acc)
    (hOP : st.readU64 (p + 32) = ownerPtr acc)
    (hSg : st.mem (p + 48) = s.mem (acc + ABI.accIsSignerOffset))
    (hWr : st.mem (p + 49) = s.mem (acc + ABI.accIsWritableOffset)) :
    ({ infoPtr := p, keyPtr := memReadU64 s11.mem p, lamportsPtr := memReadU64 s11.mem (p + 8),
       dataLen := memReadU64 s11.mem (p + 16), dataPtr := memReadU64 s11.mem (p + 24),
       ownerPtr := memReadU64 s11.mem (p + 32),
       isSigner := s11.mem (p + 48) != 0, isWritable := s11.mem (p + 49) != 0 } : CpiAccountInfo) =
    { infoPtr := p, keyPtr := keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
      dataLen := s.readU64 (acc + ABI.accDataLenOffset), dataPtr := dataPtr acc,
      ownerPtr := ownerPtr acc,
      isSigner := s.mem (acc + ABI.accIsSignerOffset) != 0,
      isWritable := s.mem (acc + ABI.accIsWritableOffset) != 0 } := by
  have hR64 (off : UInt64) (ho : off.toNat + 8 ≤ 56) :
      memReadU64 s11.mem (p + off) = st.readU64 (p + off) := by
    have hpk : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    rw [memReadU64_eq_readU64]
    exact read64_of_eq (by omega) (fun x hx1 hx2 => hMem x (by omega) (by omega))
  have hR8 (off : UInt64) (ho : off.toNat < 56) : s11.mem (p + off) = st.mem (p + off) := by
    have hpk : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact hMem (p + off) (by omega) (by omega)
  have h0 : memReadU64 s11.mem p = st.readU64 p := by
    rw [memReadU64_eq_readU64]
    exact read64_of_eq (by omega) (fun x hx1 hx2 => hMem x hx1 (by omega))
  rw [h0, hR64 8 (by decide), hR64 16 (by decide), hR64 24 (by decide), hR64 32 (by decide),
      hR8 48 (by decide), hR8 49 (by decide), hK, hL, hDL, hDP, hOP, hSg, hWr]

private theorem burn_data_fwd (buf amt : UInt64) (s : SvmState)
    (hBuf : buf = s.stackSp - 344) (hHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat) :
    ∃ s3,
      (do
        let b ← stackAlloc 344
        storeU8 (b + 256) 0 8
        storeU64 (b + 256) 1 amt
        return b) s = .ok buf s3 ∧
      PlainStep s s3 ∧ s3.stackSp = buf ∧
      (∀ x, ¬ inSpanNat (buf + 256) 9 x → s3.mem x = s.mem x) ∧
      s3.mem (buf + 256) = 8 ∧ s3.readU64 (buf + 256 + 1) = amt := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hHi hStLt64
  have hB256 : (buf + 256).toNat = buf.toNat + 256 := add_k_lt 256 hBufLim (by decide)
  have hB256_1 : (buf + 256 + 1).toNat = buf.toNat + 257 := add_ab_lt 256 1 hBufLim (by decide)
  have hAlloc : stackAlloc 344 s = .ok buf { s with stackSp := buf } := by
    unfold stackAlloc rawStackAlloc
    rw [hBuf]
    rfl
  let s1 : SvmState := { s with stackSp := buf }
  let s2 : SvmState := s1.writeU8 (buf + 256) 8
  let s3 : SvmState := s2.writeU64 (buf + 256 + 1) amt
  have h2 : storeU8 (buf + 256) 0 8 s1 = .ok () s2 := by
    unfold storeU8 rawStoreU8
    rw [UInt64.add_zero]
  have h3 : storeU64 (buf + 256) 1 amt s2 = .ok () s3 := rfl
  refine ⟨s3, ?_, ⟨_, _, rfl⟩, rfl, ?_, ?_, SvmState.readU64_writeU64_same _ _ _⟩
  · rw [bind_ok hAlloc, bind_ok h2, bind_ok h3]
    rfl
  · intro x hx
    have hOut64 : ¬ inSpan (buf + 256 + 1) 8 x := fun hs => hx (by
      unfold inSpan at hs
      exact ⟨by omega, by omega⟩)
    have hNe0 : x ≠ buf + 256 := fun he => hx (by
      subst he
      exact ⟨by omega, by omega⟩)
    exact (mem_writeU64_outside_span _ _ _ _ (by omega) hOut64).trans
      (mem_writeU8_ne _ _ _ _ hNe0)
  · have hOut64 : ¬ inSpan (buf + 256 + 1) 8 (buf + 256) := by
      unfold inSpan
      omega
    rw [mem_writeU64_outside_span _ _ _ _ (by omega) hOut64]
    simp [s2, SvmState.writeU8]

private theorem read64_sub {a b : SvmState} {p : Ptr} {lo hi : Nat}
    (h1 : lo ≤ p.toNat) (h2 : p.toNat + 8 ≤ hi) (hLim : hi ≤ 2 ^ 64)
    (heq : ∀ x, lo ≤ x.toNat → x.toNat < hi → b.mem x = a.mem x) :
    b.readU64 p = a.readU64 p :=
  read64_of_eq (Nat.le_trans h2 hLim) (fun x hx1 hx2 =>
    heq x (Nat.le_trans h1 hx1) (Nat.lt_of_lt_of_le hx2 h2))

private theorem burnPrep_mem_layers {tok esc mint auth : AccountView}
    {s s3 s4 s5 s6 s7 s8 s9 s10 s11 : SvmState} {buf : Ptr}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hOut3 : ∀ x, ¬ inSpanNat (buf + 256) 9 x → s3.mem x = s.mem x)
    (h4 : CPI.writeMeta (buf + 40) esc 1 0 s3 = .ok () s4)
    (h5 : CPI.writeMeta (buf + 40 + 16) mint 1 0 s4 = .ok () s5)
    (h6 : CPI.writeMeta (buf + 40 + 32) auth 0 1 s5 = .ok () s6)
    (h7 : CPI.writeAccountInfo (buf + 88) esc s6 = .ok () s7)
    (h8 : CPI.writeAccountInfo (buf + 88 + 56) mint s7 = .ok () s8)
    (h9 : CPI.writeAccountInfo (buf + 88 + 112) auth s8 = .ok () s9)
    (h10 : CPI.writeInstruction buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9 = .ok () s10)
    (hOut11 : ∀ x, ¬ inSpanNat (buf + 272) 72 x → s11.mem x = s10.mem x) :
    (∀ x, ¬ inSpanNat buf 344 x → s6.mem x = s.mem x) ∧
    (∀ x, ¬ inSpanNat buf 344 x → s7.mem x = s.mem x) ∧
    (∀ x, ¬ inSpanNat buf 344 x → s8.mem x = s.mem x) ∧
    (∀ x, ¬ inSpanNat buf 344 x → s11.mem x = s.mem x) ∧
    (∀ x, x.toNat < buf.toNat + 272 → s11.mem x = s10.mem x) ∧
    (∀ x, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 56 → s11.mem x = s4.mem x) ∧
    (∀ x, buf.toNat + 56 ≤ x.toNat → x.toNat < buf.toNat + 72 → s11.mem x = s5.mem x) ∧
    (∀ x, buf.toNat + 40 ≤ x.toNat → x.toNat < buf.toNat + 88 → s11.mem x = s6.mem x) ∧
    (∀ x, buf.toNat + 88 ≤ x.toNat → x.toNat < buf.toNat + 144 → s11.mem x = s7.mem x) ∧
    (∀ x, buf.toNat + 144 ≤ x.toNat → x.toNat < buf.toNat + 200 → s11.mem x = s8.mem x) ∧
    (∀ x, buf.toNat + 200 ≤ x.toNat → x.toNat < buf.toNat + 256 → s11.mem x = s9.mem x) ∧
    (∀ x, buf.toNat + 256 ≤ x.toNat → x.toNat < buf.toNat + 272 → s11.mem x = s3.mem x) := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := add_k_lt 40 hBufLim (by decide)
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := add_k_lt 88 hBufLim (by decide)
  have hB256 : (buf + 256).toNat = buf.toNat + 256 := add_k_lt 256 hBufLim (by decide)
  have hB272 : (buf + 272).toNat = buf.toNat + 272 := add_k_lt 272 hBufLim (by decide)
  have hB40_16 : (buf + 40 + 16).toNat = buf.toNat + 56 := add_ab_lt 40 16 hBufLim (by decide)
  have hB40_32 : (buf + 40 + 32).toNat = buf.toNat + 72 := add_ab_lt 40 32 hBufLim (by decide)
  have hB88_56 : (buf + 88 + 56).toNat = buf.toNat + 144 := add_ab_lt 88 56 hBufLim (by decide)
  have hB88_112 : (buf + 88 + 112).toNat = buf.toNat + 200 := add_ab_lt 88 112 hBufLim (by decide)
  have hW4 := (writeMeta_ok_spec (buf + 40) esc 1 0 s3 s4 (by omega) h4).2.2.2.2.2.2.2
  have hW5 := (writeMeta_ok_spec (buf + 40 + 16) mint 1 0 s4 s5 (by omega) h5).2.2.2.2.2.2.2
  have hW6 := (writeMeta_ok_spec (buf + 40 + 32) auth 0 1 s5 s6 (by omega) h6).2.2.2.2.2.2.2
  have hW7 := (writeAccountInfo_ok_spec (buf + 88) esc s6 s7 (by omega) h7).2.2.2.2.2.2.2.2.2.2.2
  have hW8 := (writeAccountInfo_ok_spec (buf + 88 + 56) mint s7 s8 (by omega) h8).2.2.2.2.2.2.2.2.2.2.2
  have hW9 := (writeAccountInfo_ok_spec (buf + 88 + 112) auth s8 s9 (by omega) h9).2.2.2.2.2.2.2.2.2.2.2
  have hW10 :=
    (writeInstruction_ok_spec buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9 s10 (by omega) h10).2.2.2.2.2.2.2.2.2
  have hNotSpan (base : Ptr) (a w : Nat) (hBase : base.toNat = buf.toNat + a) (x : UInt64)
      (hOut : x.toNat < buf.toNat + a ∨ buf.toNat + a + w ≤ x.toNat) :
      ¬ inSpanNat base w x := fun h => by
    unfold inSpanNat at h
    omega
  have hOutSub (a w : Nat) (base : Ptr) (hBase : base.toNat = buf.toNat + a)
      (hw : a + w ≤ 344) (x : UInt64) (hx : ¬ inSpanNat buf 344 x) :
      ¬ inSpanNat base w x := fun h => by
    unfold inSpanNat at h
    exact hx ⟨by omega, by omega⟩
  have hOutS6 (x : UInt64) (hx : ¬ inSpanNat buf 344 x) : s6.mem x = s.mem x := by
    rw [hW6 x (hOutSub 72 10 _ hB40_32 (by decide) x hx),
        hW5 x (hOutSub 56 10 _ hB40_16 (by decide) x hx),
        hW4 x (hOutSub 40 10 _ hB40 (by decide) x hx),
        hOut3 x (hOutSub 256 9 _ hB256 (by decide) x hx)]
  have hOutS7 (x : UInt64) (hx : ¬ inSpanNat buf 344 x) : s7.mem x = s.mem x := by
    rw [hW7 x (hOutSub 88 51 _ hB88 (by decide) x hx), hOutS6 x hx]
  have hOutS8 (x : UInt64) (hx : ¬ inSpanNat buf 344 x) : s8.mem x = s.mem x := by
    rw [hW8 x (hOutSub 144 51 _ hB88_56 (by decide) x hx), hOutS7 x hx]
  have hOutS11 (x : UInt64) (hx : ¬ inSpanNat buf 344 x) : s11.mem x = s.mem x := by
    rw [hOut11 x (hOutSub 272 72 _ hB272 (by decide) x hx),
        hW10 x (hOutSub 0 40 _ rfl (by decide) x hx),
        hW9 x (hOutSub 200 51 _ hB88_112 (by decide) x hx), hOutS8 x hx]
  have hS11_S10 (x : UInt64) (hx : x.toNat < buf.toNat + 272) : s11.mem x = s10.mem x :=
    hOut11 x (hNotSpan _ 272 72 hB272 x (.inl hx))
  have hS10_S9 (x : UInt64) (hx : buf.toNat + 40 ≤ x.toNat) : s10.mem x = s9.mem x :=
    hW10 x (hNotSpan _ 0 40 rfl x (.inr (by omega)))
  have hS11_S6 (x : UInt64) (h1 : buf.toNat + 40 ≤ x.toNat) (h2 : x.toNat < buf.toNat + 88) :
      s11.mem x = s6.mem x := by
    rw [hS11_S10 x (Nat.lt_trans h2 (by omega)), hS10_S9 x h1,
        hW9 x (hNotSpan _ 200 51 hB88_112 x (.inl (Nat.lt_trans h2 (by omega)))),
        hW8 x (hNotSpan _ 144 51 hB88_56 x (.inl (Nat.lt_trans h2 (by omega)))),
        hW7 x (hNotSpan _ 88 51 hB88 x (.inl h2))]
  refine ⟨hOutS6, hOutS7, hOutS8, hOutS11, hS11_S10, ?_, ?_, hS11_S6, ?_, ?_, ?_, ?_⟩
  · intro x h1 h2
    rw [hS11_S6 x h1 (Nat.lt_trans h2 (by omega)),
        hW6 x (hNotSpan _ 72 10 hB40_32 x (.inl (Nat.lt_trans h2 (by omega)))),
        hW5 x (hNotSpan _ 56 10 hB40_16 x (.inl h2))]
  · intro x h1 h2
    rw [hS11_S6 x (Nat.le_trans (by omega) h1) (Nat.lt_trans h2 (by omega)),
        hW6 x (hNotSpan _ 72 10 hB40_32 x (.inl h2))]
  · intro x h1 h2
    rw [hS11_S10 x (Nat.lt_trans h2 (by omega)), hS10_S9 x (Nat.le_trans (by omega) h1),
        hW9 x (hNotSpan _ 200 51 hB88_112 x (.inl (Nat.lt_trans h2 (by omega)))),
        hW8 x (hNotSpan _ 144 51 hB88_56 x (.inl h2))]
  · intro x h1 h2
    rw [hS11_S10 x (Nat.lt_trans h2 (by omega)), hS10_S9 x (Nat.le_trans (by omega) h1),
        hW9 x (hNotSpan _ 200 51 hB88_112 x (.inl h2))]
  · intro x h1 h2
    rw [hS11_S10 x (Nat.lt_trans h2 (by omega)), hS10_S9 x (Nat.le_trans (by omega) h1)]
  · intro x h1 h2
    rw [hS11_S10 x h2, hS10_S9 x (Nat.le_trans (by omega) h1),
        hW9 x (hNotSpan _ 200 51 hB88_112 x (.inr (Nat.le_trans (by omega) h1))),
        hW8 x (hNotSpan _ 144 51 hB88_56 x (.inr (Nat.le_trans (by omega) h1))),
        hW7 x (hNotSpan _ 88 51 hB88 x (.inr (Nat.le_trans (by omega) h1))),
        hW6 x (hNotSpan _ 72 10 hB40_32 x (.inr (Nat.le_trans (by omega) h1))),
        hW5 x (hNotSpan _ 56 10 hB40_16 x (.inr (Nat.le_trans (by omega) h1))),
        hW4 x (hNotSpan _ 40 10 hB40 x (.inr (Nat.le_trans (by omega) h1)))]

private theorem burnPrep_infos {esc mint auth : AccountView}
    {s s6 s7 s8 s9 s11 : SvmState} {buf : Ptr}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscHi : esc.toNat + 88 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 < 2 ^ 64)
    (hOutS6 : ∀ x, ¬ inSpanNat buf 344 x → s6.mem x = s.mem x)
    (hOutS7 : ∀ x, ¬ inSpanNat buf 344 x → s7.mem x = s.mem x)
    (hOutS8 : ∀ x, ¬ inSpanNat buf 344 x → s8.mem x = s.mem x)
    (hS11_S7 : ∀ x, buf.toNat + 88 ≤ x.toNat → x.toNat < buf.toNat + 144 → s11.mem x = s7.mem x)
    (hS11_S8 : ∀ x, buf.toNat + 144 ≤ x.toNat → x.toNat < buf.toNat + 200 → s11.mem x = s8.mem x)
    (hS11_S9 : ∀ x, buf.toNat + 200 ≤ x.toNat → x.toNat < buf.toNat + 256 → s11.mem x = s9.mem x)
    (h7 : CPI.writeAccountInfo (buf + 88) esc s6 = .ok () s7)
    (h8 : CPI.writeAccountInfo (buf + 88 + 56) mint s7 = .ok () s8)
    (h9 : CPI.writeAccountInfo (buf + 88 + 112) auth s8 = .ok () s9) :
    decodeCpiInfos s11.mem (buf + 88) 3 =
      [{ infoPtr := buf + 88, keyPtr := keyPtr esc, lamportsPtr := esc + ABI.accLamportsOffset,
         dataLen := s.readU64 (esc + ABI.accDataLenOffset), dataPtr := dataPtr esc,
         ownerPtr := ownerPtr esc,
         isSigner := s.mem (esc + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (esc + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 88 + 56, keyPtr := keyPtr mint, lamportsPtr := mint + ABI.accLamportsOffset,
         dataLen := s.readU64 (mint + ABI.accDataLenOffset), dataPtr := dataPtr mint,
         ownerPtr := ownerPtr mint,
         isSigner := s.mem (mint + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (mint + ABI.accIsWritableOffset) != 0 },
       { infoPtr := buf + 88 + 112, keyPtr := keyPtr auth, lamportsPtr := auth + ABI.accLamportsOffset,
         dataLen := s.readU64 (auth + ABI.accDataLenOffset), dataPtr := dataPtr auth,
         ownerPtr := ownerPtr auth,
         isSigner := s.mem (auth + ABI.accIsSignerOffset) != 0,
         isWritable := s.mem (auth + ABI.accIsWritableOffset) != 0 }] := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hB88 : (buf + 88).toNat = buf.toNat + 88 := add_k_lt 88 hBufLim (by decide)
  have hB88_56 : (buf + 88 + 56).toNat = buf.toNat + 144 := add_ab_lt 88 56 hBufLim (by decide)
  have hB88_112 : (buf + 88 + 112).toNat = buf.toNat + 200 := add_ab_lt 88 112 hBufLim (by decide)
  have hW7 := writeAccountInfo_ok_spec (buf + 88) esc s6 s7 (by omega) h7
  have hW8 := writeAccountInfo_ok_spec (buf + 88 + 56) mint s7 s8 (by omega) h8
  have hW9 := writeAccountInfo_ok_spec (buf + 88 + 112) auth s8 s9 (by omega) h9
  have hP6 := accHdr_preserved hBufHi hEscLo hEscHi hOutS6
  have hP7 := accHdr_preserved hBufHi hMintLo hMintHi hOutS7
  have hP8 := accHdr_preserved hBufHi hAuthLo hAuthHi hOutS8
  have hPtr2 : buf + 88 + 56 + 56 = buf + 88 + 112 := by
    apply UInt64.toNat_inj.mp
    have h : (buf + 88 + 56 + 56).toNat = buf.toNat + 200 := add_abc_lt 88 56 56 hBufLim (by decide)
    rw [h, hB88_112]
  simp only [decodeCpiInfos, hPtr2]
  have h0 := oneInfo_eq (s := s) (st := s7) (s11 := s11) (p := buf + 88) (acc := esc) (by omega)
    (fun x hx1 hx2 => hS11_S7 x (by omega) (by omega))
    hW7.2.2.2.2.1 hW7.2.2.2.2.2.1 (hW7.2.2.2.2.2.2.1.trans hP6.1) hW7.2.2.2.2.2.2.2.1
    hW7.2.2.2.2.2.2.2.2.1 (hW7.2.2.2.2.2.2.2.2.2.1.trans hP6.2.1)
    (hW7.2.2.2.2.2.2.2.2.2.2.1.trans hP6.2.2)
  have h1 := oneInfo_eq (s := s) (st := s8) (s11 := s11) (p := buf + 88 + 56) (acc := mint) (by omega)
    (fun x hx1 hx2 => hS11_S8 x (by omega) (by omega))
    hW8.2.2.2.2.1 hW8.2.2.2.2.2.1 (hW8.2.2.2.2.2.2.1.trans hP7.1) hW8.2.2.2.2.2.2.2.1
    hW8.2.2.2.2.2.2.2.2.1 (hW8.2.2.2.2.2.2.2.2.2.1.trans hP7.2.1)
    (hW8.2.2.2.2.2.2.2.2.2.2.1.trans hP7.2.2)
  have h2 := oneInfo_eq (s := s) (st := s9) (s11 := s11) (p := buf + 88 + 112) (acc := auth) (by omega)
    (fun x hx1 hx2 => hS11_S9 x (by omega) (by omega))
    hW9.2.2.2.2.1 hW9.2.2.2.2.2.1 (hW9.2.2.2.2.2.2.1.trans hP8.1) hW9.2.2.2.2.2.2.2.1
    hW9.2.2.2.2.2.2.2.2.1 (hW9.2.2.2.2.2.2.2.2.2.1.trans hP8.2.1)
    (hW9.2.2.2.2.2.2.2.2.2.2.1.trans hP8.2.2)
  rw [h0, h1, h2]

private theorem burnPrep_finish {tok esc mint auth cfg : AccountView}
    {amt : UInt64} {bump : UInt8} {s s3 s4 s5 s6 s7 s8 s9 s10 s11 : SvmState} {buf : Ptr}
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscHi : esc.toNat + 88 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 < 2 ^ 64)
    (hRun : ∀ k : SvmState → SvmStep Unit,
      k s11 = (do
        let rc ← sysInvokeSignedC buf (buf + 88) 3 (buf + 272 + 56) 1
        SolanaM.require (rc == 0) rc) s11 →
      tokenBurnSigned tok esc mint auth amt (keyPtr cfg) bump s = k s11)
    (hPlAll : PlainStep s s11) (hSpAll : s11.stackSp = buf)
    (hOut3 : ∀ x, ¬ inSpanNat (buf + 256) 9 x → s3.mem x = s.mem x)
    (hD0_3 : s3.mem (buf + 256) = 8) (hD1_3 : s3.readU64 (buf + 256 + 1) = amt)
    (h4 : CPI.writeMeta (buf + 40) esc 1 0 s3 = .ok () s4)
    (h5 : CPI.writeMeta (buf + 40 + 16) mint 1 0 s4 = .ok () s5)
    (h6 : CPI.writeMeta (buf + 40 + 32) auth 0 1 s5 = .ok () s6)
    (h7 : CPI.writeAccountInfo (buf + 88) esc s6 = .ok () s7)
    (h8 : CPI.writeAccountInfo (buf + 88 + 56) mint s7 = .ok () s8)
    (h9 : CPI.writeAccountInfo (buf + 88 + 112) auth s8 = .ok () s9)
    (h10 : CPI.writeInstruction buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9 = .ok () s10)
    (hOut11 : ∀ x, ¬ inSpanNat (buf + 272) 72 x → s11.mem x = s10.mem x)
    (hTag11 : s11.readU32 (buf + 272) = TAG_REW_AUTH)
    (hBump11 : s11.mem (buf + 272 + 4) = bump)
    (hSe0_11 : s11.readU64 (buf + 272 + 8 + 0) = buf + 272)
    (hSe1_11 : s11.readU64 (buf + 272 + 8 + 8) = 4)
    (hSe2_11 : s11.readU64 (buf + 272 + 8 + 16) = keyPtr cfg)
    (hSe3_11 : s11.readU64 (buf + 272 + 8 + 24) = 32)
    (hSe4_11 : s11.readU64 (buf + 272 + 8 + 32) = buf + 272 + 4)
    (hSe5_11 : s11.readU64 (buf + 272 + 8 + 40) = 1)
    (hSg0_11 : s11.readU64 (buf + 272 + 56 + 0) = buf + 272 + 8)
    (hSg1_11 : s11.readU64 (buf + 272 + 56 + 8) = 3) :
    BurnPrepState tok esc mint auth cfg amt bump s s11 buf := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  obtain ⟨hOutS6, hOutS7, hOutS8, hOutS11, hS11_S10, hS11_S4, hS11_S5, hS11_S6,
    hS11_S7, hS11_S8, hS11_S9, hS11_S3⟩ :=
    burnPrep_mem_layers hBufHi hOut3 h4 h5 h6 h7 h8 h9 h10 hOut11
  have hInfos := burnPrep_infos hBufHi hEscLo hEscHi hMintLo hMintHi hAuthLo hAuthHi
    hOutS6 hOutS7 hOutS8 hS11_S7 hS11_S8 hS11_S9 h7 h8 h9
  clear hOutS6 hOutS7 hOutS8 hS11_S7 hS11_S8 hS11_S9 h7 h8 h9 hEscLo hEscHi hMintLo hMintHi hAuthLo hAuthHi
  have hB8 : (buf + 8).toNat = buf.toNat + 8 := add_k_lt 8 hBufLim (by decide)
  have hB16 : (buf + 16).toNat = buf.toNat + 16 := add_k_lt 16 hBufLim (by decide)
  have hB24 : (buf + 24).toNat = buf.toNat + 24 := add_k_lt 24 hBufLim (by decide)
  have hB32 : (buf + 32).toNat = buf.toNat + 32 := add_k_lt 32 hBufLim (by decide)
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := add_k_lt 40 hBufLim (by decide)
  have hB256 : (buf + 256).toNat = buf.toNat + 256 := add_k_lt 256 hBufLim (by decide)
  have hB40_8 : (buf + 40 + 8).toNat = buf.toNat + 48 := add_ab_lt 40 8 hBufLim (by decide)
  have hB40_9 : (buf + 40 + 9).toNat = buf.toNat + 49 := add_ab_lt 40 9 hBufLim (by decide)
  have hB40_16 : (buf + 40 + 16).toNat = buf.toNat + 56 := add_ab_lt 40 16 hBufLim (by decide)
  have hB40_32 : (buf + 40 + 32).toNat = buf.toNat + 72 := add_ab_lt 40 32 hBufLim (by decide)
  have hB256_1 : (buf + 256 + 1).toNat = buf.toNat + 257 := add_ab_lt 256 1 hBufLim (by decide)
  have hB40_16_8 : (buf + 40 + 16 + 8).toNat = buf.toNat + 64 := add_abc_lt 40 16 8 hBufLim (by decide)
  have hB40_16_9 : (buf + 40 + 16 + 9).toNat = buf.toNat + 65 := add_abc_lt 40 16 9 hBufLim (by decide)
  have hB40_32_8 : (buf + 40 + 32 + 8).toNat = buf.toNat + 80 := add_abc_lt 40 32 8 hBufLim (by decide)
  have hB40_32_9 : (buf + 40 + 32 + 9).toNat = buf.toNat + 81 := add_abc_lt 40 32 9 hBufLim (by decide)
  have hW4 := writeMeta_ok_spec (buf + 40) esc 1 0 s3 s4
    (hB40.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim) h4
  have hW5 := writeMeta_ok_spec (buf + 40 + 16) mint 1 0 s4 s5
    (hB40_16.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim) h5
  have hW6 := writeMeta_ok_spec (buf + 40 + 32) auth 0 1 s5 s6
    (hB40_32.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim) h6
  have hW10 := writeInstruction_ok_spec buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9 s10
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim) h10
  have hLim272 : buf.toNat + 272 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim)
  have hLim56 : buf.toNat + 56 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim)
  have hLim72 : buf.toNat + 72 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim)
  have hLim88 : buf.toNat + 88 ≤ 2 ^ 64 :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hBufLim)
  have hIx (p : Ptr) (k : Nat) (hp : p.toNat = buf.toNat + k) (hk : k + 8 ≤ 272) :
      s11.readU64 p = s10.readU64 p :=
    read64_sub (lo := 0) (hi := buf.toNat + 272) (Nat.zero_le _)
      (hp.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left hk _) hLim272 (fun x _ h2 => hS11_S10 x h2)
  exact {
    run := hRun, plain := hPlAll, sp := hSpAll, outside := hOutS11
    ixProg := (hIx buf 0 rfl (by decide)).trans hW10.2.2.2.2.1
    ixMp := (hIx (buf + 8) 8 hB8 (by decide)).trans hW10.2.2.2.2.2.1
    ixMl := (hIx (buf + 16) 16 hB16 (by decide)).trans hW10.2.2.2.2.2.2.1
    ixDp := (hIx (buf + 24) 24 hB24 (by decide)).trans hW10.2.2.2.2.2.2.2.1
    ixDl := (hIx (buf + 32) 32 hB32 (by decide)).trans hW10.2.2.2.2.2.2.2.2.1
    m0K := (read64_sub (hB40.symm ▸ Nat.le_refl _)
      (hB40.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (by decide) _) hLim56 hS11_S4).trans hW4.2.2.2.2.1
    m0W := (hS11_S4 _ (hB40_8.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_8.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW4.2.2.2.2.2.1
    m0S := (hS11_S4 _ (hB40_9.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_9.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW4.2.2.2.2.2.2.1
    m1K := (read64_sub (hB40_16.symm ▸ Nat.le_refl _)
      (hB40_16.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (by decide) _) hLim72 hS11_S5).trans hW5.2.2.2.2.1
    m1W := (hS11_S5 _ (hB40_16_8.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_16_8.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW5.2.2.2.2.2.1
    m1S := (hS11_S5 _ (hB40_16_9.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_16_9.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW5.2.2.2.2.2.2.1
    m2K := (read64_sub (hB40_32.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_32.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (by decide) _) hLim88 hS11_S6).trans hW6.2.2.2.2.1
    m2W := (hS11_S6 _ (hB40_32_8.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_32_8.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW6.2.2.2.2.2.1
    m2S := (hS11_S6 _ (hB40_32_9.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB40_32_9.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hW6.2.2.2.2.2.2.1
    d0 := (hS11_S3 _ (hB256.symm ▸ Nat.le_refl _)
      (hB256.symm ▸ Nat.add_lt_add_left (by decide) _)).trans hD0_3
    d1 := (read64_sub (hB256_1.symm ▸ Nat.add_le_add_left (by decide) _)
      (hB256_1.symm ▸ Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (by decide) _) hLim272 hS11_S3).trans hD1_3
    infos := hInfos
    tag := hTag11, bumpB := hBump11
    se0 := hSe0_11, se1 := hSe1_11, se2 := hSe2_11, se3 := hSe3_11
    se4 := hSe4_11, se5 := hSe5_11, sg0 := hSg0_11, sg1 := hSg1_11 }

/-- Build the 344B CPI stack frame for `tokenBurnSigned` up to `sysInvokeSignedC`. -/
theorem tokenBurnSigned_build_prefix {tok esc mint auth cfg : AccountView}
    {amt : UInt64} {bump : UInt8} {s : SvmState}
    (hEscLo : ACC_MEM_LO.toNat ≤ esc.toNat) (hEscHi : esc.toNat + 88 < 2 ^ 64)
    (hMintLo : ACC_MEM_LO.toNat ≤ mint.toNat) (hMintHi : mint.toNat + 88 < 2 ^ 64)
    (hAuthLo : ACC_MEM_LO.toNat ≤ auth.toNat) (hAuthHi : auth.toNat + 88 < 2 ^ 64)
    (hRoom : StackRoom s 345) :
    ∃ s11, BurnPrepState tok esc mint auth cfg amt bump s s11 (s.stackSp - 344) := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hSpLo := hRoom.1
  have hSpHi := hRoom.2
  have hBufN : (s.stackSp - 344).toNat = s.stackSp.toNat - 344 :=
    u64_sub_toNat_noWrap (by
      change 344 ≤ s.stackSp.toNat
      omega)
  generalize hBufDef : s.stackSp - 344 = buf at hBufN ⊢
  have hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hB272 : (buf + 272).toNat = buf.toNat + 272 := add_k_lt 272 hBufLim (by decide)
  obtain ⟨s3, hPre3, hPl3, hSp3, hOut3, hD0_3, hD1_3⟩ :=
    burn_data_fwd buf amt s hBufDef.symm hBufHi
  obtain ⟨s4, h4, hPl4⟩ := writeMeta_fwd (buf + 40) esc 1 0 s3
  obtain ⟨s5, h5, hPl5⟩ := writeMeta_fwd (buf + 40 + 16) mint 1 0 s4
  obtain ⟨s6, h6, hPl6⟩ := writeMeta_fwd (buf + 40 + 32) auth 0 1 s5
  obtain ⟨s7, h7, hPl7⟩ := writeAccountInfo_fwd (buf + 88) esc s6
  obtain ⟨s8, h8, hPl8⟩ := writeAccountInfo_fwd (buf + 88 + 56) mint s7
  obtain ⟨s9, h9, hPl9⟩ := writeAccountInfo_fwd (buf + 88 + 112) auth s8
  obtain ⟨s10, h10, hPl10⟩ := writeInstruction_fwd buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9
  obtain ⟨s11, h11, hPl11, hSp11, hOut11, hTag11, hBump11,
    hSe0_11, hSe1_11, hSe2_11, hSe3_11, hSe4_11, hSe5_11, hSg0_11, hSg1_11⟩ :=
    writeRewPdaSeeds_fwd (buf + 272) (keyPtr cfg) bump s10 (by omega)
  have hRun : ∀ k : SvmState → SvmStep Unit,
      k s11 = (do
        let rc ← sysInvokeSignedC buf (buf + 88) 3 (buf + 272 + 56) 1
        SolanaM.require (rc == 0) rc) s11 →
      tokenBurnSigned tok esc mint auth amt (keyPtr cfg) bump s = k s11 := fun k hk => by
    rcases (bind_ok_iff _ _ _ _ _).mp hPre3 with ⟨b0, s1', hA0, hRest⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨_, s2', h2', hRest⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨_, s3', h3', hRet⟩
    cases hRet
    unfold tokenBurnSigned
    rw [bind_ok hA0, bind_ok h2', bind_ok h3', bind_ok h4, bind_ok h5, bind_ok h6,
        bind_ok h7, bind_ok h8, bind_ok h9, bind_ok h10, bind_ok h11]
    exact hk.symm
  have hPlAll : PlainStep s s11 :=
    plain_trans hPl3 (plain_trans hPl4 (plain_trans hPl5 (plain_trans hPl6
      (plain_trans hPl7 (plain_trans hPl8 (plain_trans hPl9 (plain_trans hPl10 hPl11)))))))
  have hSpAll : s11.stackSp = buf := by
    have h4s := (writeMeta_ok_spec (buf + 40) esc 1 0 s3 s4 (by
      have : (buf + 40).toNat = buf.toNat + 40 := add_k_lt 40 hBufLim (by decide)
      omega) h4).1
    have h5s := (writeMeta_ok_spec (buf + 40 + 16) mint 1 0 s4 s5 (by
      have : (buf + 40 + 16).toNat = buf.toNat + 56 := add_ab_lt 40 16 hBufLim (by decide)
      omega) h5).1
    have h6s := (writeMeta_ok_spec (buf + 40 + 32) auth 0 1 s5 s6 (by
      have : (buf + 40 + 32).toNat = buf.toNat + 72 := add_ab_lt 40 32 hBufLim (by decide)
      omega) h6).1
    have h7s := (writeAccountInfo_ok_spec (buf + 88) esc s6 s7 (by
      have : (buf + 88).toNat = buf.toNat + 88 := add_k_lt 88 hBufLim (by decide)
      omega) h7).1
    have h8s := (writeAccountInfo_ok_spec (buf + 88 + 56) mint s7 s8 (by
      have : (buf + 88 + 56).toNat = buf.toNat + 144 := add_ab_lt 88 56 hBufLim (by decide)
      omega) h8).1
    have h9s := (writeAccountInfo_ok_spec (buf + 88 + 112) auth s8 s9 (by
      have : (buf + 88 + 112).toNat = buf.toNat + 200 := add_ab_lt 88 112 hBufLim (by decide)
      omega) h9).1
    have h10s := (writeInstruction_ok_spec buf (keyPtr tok) (buf + 40) 3 (buf + 256) 9 s9 s10
      (by omega) h10).1
    exact hSp11.trans (h10s.trans (h9s.trans (h8s.trans (h7s.trans (h6s.trans (h5s.trans (h4s.trans hSp3)))))))
  exact ⟨s11, burnPrep_finish hBufHi hEscLo hEscHi hMintLo hMintHi hAuthLo hAuthHi
    hRun hPlAll hSpAll hOut3 hD0_3 hD1_3 h4 h5 h6 h7 h8 h9 h10 hOut11 hTag11 hBump11
    hSe0_11 hSe1_11 hSe2_11 hSe3_11 hSe4_11 hSe5_11 hSg0_11 hSg1_11⟩


private theorem ptr_ne_zero {p : Ptr} (h : 0 < p.toNat) : p ≠ 0 := by
  rintro rfl
  exact Nat.lt_irrefl 0 h

theorem cpiSignerSeedsValid_of_signed_one {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {keyPtr : Ptr} (hLen : inv.seedsLen = 1)
    (hSig : cpiSignedBySeeds mem inv.callerProgramId keyPtr inv.seedsPtr inv.seedsLen = true) :
    cpiSignerSeedsValid mem inv = true := by
  unfold cpiSignedBySeeds at hSig
  unfold cpiSignerSeedsValid
  rw [hLen] at hSig ⊢
  have h1n : (1 : UInt64).toNat = 1 := rfl
  have h1z : ((1 : UInt64) == 0) = false := by decide
  have h1m : decide ((1 : UInt64) > MAX_CPI_SIGNERS) = false := by decide
  simp only [h1z, h1m, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hSig ⊢
  by_cases hPtr : (inv.seedsPtr == 0) = true
  · simp [hPtr] at hSig
  · simp only [hPtr, h1n] at hSig ⊢
    unfold cpiSignedBySeedsLoop at hSig
    unfold cpiSignerSeedsValidLoop
    dsimp only at hSig ⊢
    by_cases hBad : (decide (memReadU64 mem (inv.seedsPtr + 8) > MAX_PDA_SEEDS) ||
        memReadU64 mem (inv.seedsPtr + 8) != 0 && memReadU64 mem inv.seedsPtr == 0 ||
        inv.callerProgramId.length != 32) = true
    · simp [hBad, cpiSignedBySeedsLoop] at hSig
    · simp only [hBad] at hSig ⊢
      cases hDec : decodeSignerSeedGroup mem (memReadU64 mem inv.seedsPtr)
          (memReadU64 mem (inv.seedsPtr + 8)).toNat with
      | none => simp [hDec, cpiSignedBySeedsLoop] at hSig
      | some sb =>
        simp only [hDec, cpiSignedBySeedsLoop, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true] at hSig
        simp only [cpiSignerSeedsValidLoop, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact hSig.2

theorem add_k_lt' {p : Ptr} (a : Nat) (h : p.toNat + 344 < 2 ^ 64) (ha : a ≤ 344) :
    (p + UInt64.ofNat a).toNat = p.toNat + a :=
  u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left ha _) h)

theorem add_ab_lt' {p : Ptr} (a b : Nat) (h : p.toNat + 344 < 2 ^ 64) (hab : a + b ≤ 344) :
    (p + UInt64.ofNat a + UInt64.ofNat b).toNat = p.toNat + (a + b) := by
  have ha : (p + UInt64.ofNat a).toNat = p.toNat + a :=
    add_k_lt' a h (Nat.le_trans (Nat.le_add_right a b) hab)
  have hb : (p + UInt64.ofNat a + UInt64.ofNat b).toNat = (p + UInt64.ofNat a).toNat + b :=
    u64_add_ofNat_toNat_noWrap (by
      rw [ha, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hab _) h)
  rw [hb, ha, Nat.add_assoc]

theorem add_abc_lt' {p : Ptr} (a b c : Nat) (h : p.toNat + 344 < 2 ^ 64) (habc : a + b + c ≤ 344) :
    (p + UInt64.ofNat a + UInt64.ofNat b + UInt64.ofNat c).toNat = p.toNat + (a + b + c) := by
  have hab : (p + UInt64.ofNat a + UInt64.ofNat b).toNat = p.toNat + (a + b) :=
    add_ab_lt' a b h (Nat.le_trans (Nat.le_add_right (a + b) c) habc)
  have hc : (p + UInt64.ofNat a + UInt64.ofNat b + UInt64.ofNat c).toNat =
      (p + UInt64.ofNat a + UInt64.ofNat b).toNat + c :=
    u64_add_ofNat_toNat_noWrap (by
      rw [hab, Nat.add_assoc]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left habc _) h)
  rw [hc, hab, Nat.add_assoc]

theorem burn_guards_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} (S : LocalTxSetup c ms sg ix pid)
    {_iTok iEsc iMint iAuth : Fin ms.length} {sPreInv : SvmState} {buf : Ptr}
    {infoEsc infoMint infoAuth : CpiAccountInfo}
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hWrEsc : metaIsWritable ms (S.slots.key iEsc) = true)
    (hWrMint : metaIsWritable ms (S.slots.key iMint) = true)
    (hEscNonEx : (S.slots.acct iEsc).executable = false)
    (hMintNonEx : (S.slots.acct iMint).executable = false)
    (hPrivPre : sPreInv.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hAbovePre : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sPreInv.mem x = S.slots.sPre.mem x)
    (hIE : infoEsc.keyPtr = keyPtr (S.slots.slotPtr iEsc.val) ∧
      infoEsc.lamportsPtr = S.slots.slotPtr iEsc.val + ABI.accLamportsOffset ∧
      infoEsc.dataPtr = dataPtr (S.slots.slotPtr iEsc.val) ∧
      infoEsc.ownerPtr = ownerPtr (S.slots.slotPtr iEsc.val))
    (hIM : infoMint.keyPtr = keyPtr (S.slots.slotPtr iMint.val) ∧
      infoMint.lamportsPtr = S.slots.slotPtr iMint.val + ABI.accLamportsOffset ∧
      infoMint.dataPtr = dataPtr (S.slots.slotPtr iMint.val) ∧
      infoMint.ownerPtr = ownerPtr (S.slots.slotPtr iMint.val))
    (hIA : infoAuth.keyPtr = keyPtr (S.slots.slotPtr iAuth.val) ∧
      infoAuth.lamportsPtr = S.slots.slotPtr iAuth.val + ABI.accLamportsOffset ∧
      infoAuth.dataPtr = dataPtr (S.slots.slotPtr iAuth.val) ∧
      infoAuth.ownerPtr = ownerPtr (S.slots.slotPtr iAuth.val))
    (hM0W : sPreInv.mem (buf + 40 + 8) = 1) (hM0S : sPreInv.mem (buf + 40 + 9) = 0)
    (hM1W : sPreInv.mem (buf + 40 + 16 + 8) = 1) (hM1S : sPreInv.mem (buf + 40 + 16 + 9) = 0)
    (hM2W : sPreInv.mem (buf + 40 + 32 + 8) = 0) (hM2S : sPreInv.mem (buf + 40 + 32 + 9) = 1)
    {inv : CpiInvocation}
    (hInvMp : inv.metasPtr = buf + 40) (hInvMl : inv.metasLen = 3)
    (hInvSL : inv.seedsLen = 1)
    (hInvCS : inv.callerSlots = decodeCpiCallerSlots sPreInv.mem S.slots.sPre.callerSlotOrigDataLens)
    (hInvPriv : inv.callerSlotPrivileges = sPreInv.callerSlotPrivileges)
    (hInvInfos : inv.infos = [infoEsc, infoMint, infoAuth])
    (hInvMetas : decodeCpiMetas sPreInv.mem inv.metasPtr inv.metasLen.toNat =
      [⟨keyPtr (S.slots.slotPtr iEsc.val), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr iMint.val), true, false⟩,
       ⟨keyPtr (S.slots.slotPtr iAuth.val), false, true⟩])
    (hEqEE : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iEsc.val)) = true)
    (hEqMM : memEq32 sPreInv.mem infoMint.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = true)
    (hEqAA : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = true)
    (hNeEM : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = false)
    (hNeEA : memEq32 sPreInv.mem infoEsc.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = false)
    (hNeMA : memEq32 sPreInv.mem infoMint.keyPtr (keyPtr (S.slots.slotPtr iAuth.val)) = false)
    (hNeAE : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iEsc.val)) = false)
    (hNeAM : memEq32 sPreInv.mem infoAuth.keyPtr (keyPtr (S.slots.slotPtr iMint.val)) = false)
    (hSigned : cpiSignedBySeeds sPreInv.mem inv.callerProgramId infoAuth.keyPtr inv.seedsPtr inv.seedsLen = true) :
    cpiPrivilegesValid sPreInv.mem inv = true ∧
    cpiAccountInfosValid sPreInv.mem inv = true ∧
    resolveDefaultCpiInfos sPreInv.mem inv = some [infoEsc, infoMint, infoAuth] ∧
    infoEsc ∈ cpiActiveInfos sPreInv.mem inv ∧
    infoMint ∈ cpiActiveInfos sPreInv.mem inv ∧
    cpiCalleeIsWritable sPreInv.mem inv 0 infoEsc = true ∧
    cpiCalleeIsWritable sPreInv.mem inv 1 infoMint = true ∧
    cpiCalleeIsSigner sPreInv.mem inv 2 infoAuth = true ∧
    cpiMetaAllowsWrite sPreInv.mem inv infoEsc = true ∧
    cpiMetaAllowsWrite sPreInv.mem inv infoMint = true ∧
    cpiMetaAllowsWrite sPreInv.mem inv infoAuth = false := by
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufLim : buf.toNat + 344 < 2 ^ 64 := Nat.lt_of_le_of_lt hBufHi hStLt64
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := add_k_lt' 40 hBufLim (by decide)
  have hMpNe0 : (buf + 40 == 0) = false := beq_false_of_ne (ptr_ne_zero (by omega))
  have h16_16 : buf + 40 + 16 + 16 = buf + 40 + 32 := by
    apply UInt64.toNat_inj.mp
    have h1 : (buf + 40 + 16 + 16).toNat = buf.toNat + 72 := add_abc_lt' 40 16 16 hBufLim (by decide)
    have h2 : (buf + 40 + 32).toNat = buf.toNat + 72 := add_ab_lt' 40 32 hBufLim (by decide)
    rw [h1, h2]
  have hPrivWr (j : Fin ms.length) (info : CpiAccountInfo)
      (hL : info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset)
      (hW : metaIsWritable ms (S.slots.key j) = true) :
      (cpiCallerPrivileges inv.callerSlotPrivileges sPreInv.mem info).2 = true := by
    have hP := S.slots.bundle_callerSlotPrivileges_at (S.nonDup j)
    have hCW := S.accCallerWritable hW
    unfold accCallerWritable at hCW
    rw [hP] at hCW
    rw [hInvPriv, hPrivPre]
    simp only [cpiCallerPrivileges, hL, hP]
    exact hCW
  have hWrEscPriv := hPrivWr iEsc infoEsc hIE.2.1 hWrEsc
  have hWrMintPriv := hPrivWr iMint infoMint hIM.2.1 hWrMint
  have hSeedsValid := cpiSignerSeedsValid_of_signed_one hInvSL hSigned
  have hMetaFlags : cpiMetaFlagsValid sPreInv.mem (buf + 40) (3 : UInt64).toNat = true := by
    have h3n : (3 : UInt64).toNat = 3 := rfl
    rw [h3n]
    simp only [cpiMetaFlagsValid, h16_16, hM0W, hM0S, hM1W, hM1S, hM2W, hM2S]
    decide
  have hEscSlotOk : AgaveAuto.CallerSlotConsistent S.slots.sPre (S.slots.slotPtr iEsc.val) true :=
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots iEsc (S.nonDup iEsc) (by
      rw [hEscNonEx]
      rfl)
  have hMintSlotOk : AgaveAuto.CallerSlotConsistent S.slots.sPre (S.slots.slotPtr iMint.val) true :=
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots iMint (S.nonDup iMint) (by
      rw [hMintNonEx]
      rfl)
  have hAuthSlotOk : AgaveAuto.CallerSlotConsistent S.slots.sPre (S.slots.slotPtr iAuth.val) false :=
    AgaveAuto.CallerSlotConsistent.of_txSlotBundle S.slots iAuth (S.nonDup iAuth) rfl
  have hFindE : (inv.infos.find? fun info => memEq32 sPreInv.mem info.keyPtr (keyPtr (S.slots.slotPtr iEsc.val))) =
      some infoEsc := by
    rw [hInvInfos]
    simp [hEqEE]
  have hFindM : (inv.infos.find? fun info => memEq32 sPreInv.mem info.keyPtr (keyPtr (S.slots.slotPtr iMint.val))) =
      some infoMint := by
    rw [hInvInfos]
    simp [hNeEM, hEqMM]
  have hFindA : (inv.infos.find? fun info => memEq32 sPreInv.mem info.keyPtr (keyPtr (S.slots.slotPtr iAuth.val))) =
      some infoAuth := by
    rw [hInvInfos]
    simp [hNeEA, hNeMA, hEqAA]
  have hPrivValid : cpiPrivilegesValid sPreInv.mem inv = true := by
    unfold cpiPrivilegesValid
    rw [hSeedsValid, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hMpNe0, hMetaFlags,
      show ((3 : UInt64) > 255) = false by decide, show ((3 : UInt64) != 0) = true by decide,
      show ((3 : UInt64) == 0) = false by decide, Bool.and_false]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    cases hEmp : inv.callerSlots.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNotEmp : inv.callerSlots ≠ [] := fun h => by
        rw [h] at hEmp
        cases hEmp
      rcases hEscSlotOk.to_match hAbovePre hInvCS hIE.1 hIE.2.1 with h | ⟨csE, hLkE, hNonExE, hPrE⟩
      · exact absurd h hNotEmp
      rcases hMintSlotOk.to_match hAbovePre hInvCS hIM.1 hIM.2.1 with h | ⟨csM, hLkM, hNonExM, hPrM⟩
      · exact absurd h hNotEmp
      rcases hAuthSlotOk with ⟨_, hEmpFn⟩ | ⟨csA, _, _, hCsAKey, _, hFindCsA⟩
      · exact absurd (hInvCS.trans (hEmpFn sPreInv.mem hAbovePre)) hNotEmp
      have hLkA : cpiCallerSlotLookup sPreInv.mem inv (keyPtr (S.slots.slotPtr iAuth.val)) = some csA := by
        unfold cpiCallerSlotLookup
        rw [hInvCS]
        exact hFindCsA sPreInv.mem hAbovePre
      have hWrCsE : (cpiCallerPrivileges inv.callerSlotPrivileges sPreInv.mem csE.info).2 = true := by
        rw [← hPrE]
        exact hWrEscPriv
      have hWrCsM : (cpiCallerPrivileges inv.callerSlotPrivileges sPreInv.mem csM.info).2 = true := by
        rw [← hPrM]
        exact hWrMintPriv
      have hSigCsA :
          cpiSignedBySeeds sPreInv.mem inv.callerProgramId csA.info.keyPtr inv.seedsPtr inv.seedsLen = true := by
        rw [hCsAKey, ← hIA.1]
        exact hSigned
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hNonExE hNonExM
      simp [hLkE, hLkM, hLkA, hFindE, hFindM, hFindA, hNonExE, hNonExM, hWrCsE, hWrCsM, hSigCsA]
    · simp only [↓reduceIte, hFindE, hFindM, hFindA]
      simp [hWrEscPriv, hWrMintPriv, hSigned]
  have hInfosValid : cpiAccountInfosValid sPreInv.mem inv = true := by
    apply cpiAccountInfosValid_of_all
    · rw [hInvInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hPin (j : Fin ms.length) (info : CpiAccountInfo)
          (hJ : info.keyPtr = keyPtr (S.slots.slotPtr j.val) ∧
            info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset ∧
            info.dataPtr = dataPtr (S.slots.slotPtr j.val) ∧
            info.ownerPtr = ownerPtr (S.slots.slotPtr j.val)) :
          cpiAccountInfoPinned info = true := by
        unfold cpiAccountInfoPinned
        rw [hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2]
        have hI := S.slots.slot_info (S.nonDup j)
        dsimp only at hI
        have hL : (S.slots.slotPtr j.val + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j.val).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have hK : (keyPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hO : (ownerPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 40 :=
          u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
        have hD : (dataPtr (S.slots.slotPtr j.val)).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
          u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
        have h64 : (64 : UInt64).toNat = 64 := rfl
        have h32 : (32 : UInt64).toNat = 32 := rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        refine ⟨⟨⟨UInt64.le_iff_toNat_le.mpr (by omega), ?_⟩, ?_⟩, ?_⟩
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hK, hL, h64]
          omega
        · apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hO, hL, h32]
          omega
        · unfold dataPtr ABI.accLamportsOffset
          rw [UInt64.add_assoc]
          rfl
      exact (Bool.and_eq_true _ _).mpr ⟨hPin iEsc infoEsc hIE,
        (Bool.and_eq_true _ _).mpr ⟨hPin iMint infoMint hIM, hPin iAuth infoAuth hIA⟩⟩
    · rw [hInvInfos]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hSl (j : Fin ms.length) (info : CpiAccountInfo)
          (hL : info.lamportsPtr = S.slots.slotPtr j.val + ABI.accLamportsOffset) :
          (!(inv.callerSlotPrivileges 0).isSome || (inv.callerSlotPrivileges info.lamportsPtr).isSome) = true := by
        rw [hInvPriv, hPrivPre, hL, S.slots.bundle_callerSlotPrivileges_at (S.nonDup j)]
        simp
      exact (Bool.and_eq_true _ _).mpr ⟨hSl iEsc infoEsc hIE.2.1,
        (Bool.and_eq_true _ _).mpr ⟨hSl iMint infoMint hIM.2.1, hSl iAuth infoAuth hIA.2.1⟩⟩
  have hRes : resolveDefaultCpiInfos sPreInv.mem inv = some [infoEsc, infoMint, infoAuth] := by
    unfold resolveDefaultCpiInfos
    rw [hInvMp, hInvMl]
    simp only [hMpNe0, show ((3 : UInt64) != 0) = true by decide,
      show decide ((3 : UInt64) > 255) = false by decide, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp only [resolveCpiMetaInfos, hFindE, hFindM, hFindA]
  have hCalleeWr0 : cpiCalleeIsWritable sPreInv.mem inv 0 infoEsc = true := by
    unfold cpiCalleeIsWritable
    rw [hWrEscPriv, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_or, hMpNe0, show ((3 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp [hEqEE]
  have hCalleeWr1 : cpiCalleeIsWritable sPreInv.mem inv 1 infoMint = true := by
    unfold cpiCalleeIsWritable
    rw [hWrMintPriv, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_or, hMpNe0, show ((3 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp [hEqMM]
  have hCalleeSig2 : cpiCalleeIsSigner sPreInv.mem inv 2 infoAuth = true := by
    unfold cpiCalleeIsSigner
    rw [hInvMp, hInvMl]
    simp only [hMpNe0, show ((3 : UInt64) == 0) = false by decide, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp [hSigned, hEqAA]
  have hEscWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoEsc = true := by
    unfold cpiMetaAllowsWrite
    rw [hWrEscPriv, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_or, hMpNe0, show ((3 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp [hEqEE]
  have hMintWrAllows : cpiMetaAllowsWrite sPreInv.mem inv infoMint = true := by
    unfold cpiMetaAllowsWrite
    rw [hWrMintPriv, hInvMp, hInvMl]
    simp only [Bool.not_true, Bool.false_or, hMpNe0, show ((3 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hInvMp, ← hInvMl, hInvMetas]
    simp [hEqMM]
  have hAuthNotWr : cpiMetaAllowsWrite sPreInv.mem inv infoAuth = false := by
    unfold cpiMetaAllowsWrite
    by_cases hP : (cpiCallerPrivileges inv.callerSlotPrivileges sPreInv.mem infoAuth).2 = true
    · rw [hP, hInvMp, hInvMl]
      simp only [Bool.not_true, Bool.false_or, hMpNe0, show ((3 : UInt64) == 0) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      rw [← hInvMp, ← hInvMl, hInvMetas]
      simp [hNeAE, hNeAM]
    · simp [hP]
  have hActEsc : infoEsc ∈ cpiActiveInfos sPreInv.mem inv :=
    mem_cpiActiveInfos_of_writable_head sPreInv.mem inv infoEsc [infoMint, infoAuth] hInvInfos
      hPrivValid hEscWrAllows
  have hActMint : infoMint ∈ cpiActiveInfos sPreInv.mem inv :=
    mem_cpiActiveInfos_of_writable_find? sPreInv.mem inv infoMint hPrivValid hMintWrAllows
      (by
        rw [hIM.1]
        exact hFindM)
  exact ⟨hPrivValid, hInfosValid, hRes, hActEsc, hActMint, hCalleeWr0, hCalleeWr1, hCalleeSig2,
    hEscWrAllows, hMintWrAllows, hAuthNotWr⟩

end Percolator.Reward.Proofs
