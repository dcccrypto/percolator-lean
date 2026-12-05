/-
  Percolator.Verify.HandlerFramesA
  Unified `Spec.ChainStepSummary` proofs for **Ops `0, 2, 4, 5, 6, 7, 8, 9`**
  (`InitDex`, `CreateMarket`, `UpdateOracle`, `InitPortfolio`,
   `DepositCollateral`, `WithdrawCollateral`, `DepositInsurance`, `WithdrawInsurance`)
  directly on compiled `Percolator.Program.handle*` + `commitTx` using `LeanSVM.Verify`
  (`CommitLift`, `InputCpiSpecs`) and `Percolator.Verify.KernelSpecs`.

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 warnings, 0 `maxHeartbeats`/`maxRecDepth` bumps,
  0 `bv_decide`, 0 `native_decide`, 0 `UserSecurity.*` references.
-/
import Percolator.Verify.KernelSpecs
import Percolator.Verify.T6ShareMath

namespace Percolator.Verify.HandlerFramesA

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.KernelSpecs

/-! ===========================================================================
    SECTION 1: SHARED `serializeTx` / `commitTx` FRAME & HELPER INFRASTRUCTURE
    =========================================================================== -/

private theorem u64_add_add_nw (p a b : UInt64)
    (h1 : p.toNat + a.toNat < 2 ^ 64) (h2 : a.toNat + b.toNat < 2 ^ 64)
    (h3 : p.toNat + (a.toNat + b.toNat) < 2 ^ 64) :
    p + a + b = p + (a + b) := by
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap h1]; omega),
      u64_add_toNat_noWrap h1,
      u64_add_toNat_noWrap (by rw [u64_add_toNat_noWrap h2]; omega),
      u64_add_toNat_noWrap h2]
  omega

private theorem readU32_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 4 x → s1.mem x = s2.mem x) :
    s1.readU32 p = s2.readU32 p := by
  unfold SvmState.readU32
  have h0 : s1.mem p = s2.mem p := h p ⟨Nat.le_refl _, by omega⟩
  have h1 : s1.mem (p + 1) = s2.mem (p + 1) := h (p + 1) <| by
    have : (1 : UInt64).toNat = 1 := rfl
    have := u64_add_toNat_noWrap (a := p) (b := 1) (by omega)
    exact ⟨by omega, by omega⟩
  have h2 : s1.mem (p + 2) = s2.mem (p + 2) := h (p + 2) <| by
    have : (2 : UInt64).toNat = 2 := rfl
    have := u64_add_toNat_noWrap (a := p) (b := 2) (by omega)
    exact ⟨by omega, by omega⟩
  have h3 : s1.mem (p + 3) = s2.mem (p + 3) := h (p + 3) <| by
    have : (3 : UInt64).toNat = 3 := rfl
    have := u64_add_toNat_noWrap (a := p) (b := 3) (by omega)
    exact ⟨by omega, by omega⟩
  rw [h0, h1, h2, h3]

private theorem readU64_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (8 : UInt64).toNat = 8 := rfl; have := hx.2; omega⟩

private theorem readPubkey_eq_of_mem_agree {s1 s2 : SvmState} {p : UInt64}
    (hNW : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, inSpanNat p 32 x → s1.mem x = s2.mem x) :
    readPubkey s1 p = readPubkey s2 p :=
  readPubkey_eq_of_memEqRange hNW fun x hx =>
    h x ⟨hx.1, by have : (32 : UInt64).toNat = 32 := rfl; have := hx.2; omega⟩

private theorem prog_checkFreshAccount_ok_iff (acc : AccountView) (progId exactLen : UInt64)
    (s s' : SvmState) :
    Program.checkFreshAccount acc progId exactLen s = .ok () s' ↔
      s.readU8 (acc + ABI.accIsWritableOffset) ≠ 0 ∧
      accOwner s acc = readPubkey s progId ∧
      s.readU64 (acc + ABI.accDataLenOffset) = exactLen ∧
      s.readU32 (AccountView.dataPtr acc + 0) = 0 ∧
      s' = s := by
  unfold Program.checkFreshAccount AccountView.dataLen
  constructor
  · intro h
    rw [bind_ok_iff] at h; rcases h with ⟨⟨⟩, _, h1, k1⟩
    rw [prog_requireWritable_ok_iff] at h1; rcases h1 with ⟨hW, rfl⟩
    rw [bind_ok_iff] at k1; rcases k1 with ⟨⟨⟩, _, h2, k2⟩
    rw [prog_requireKeyEq_ok_iff] at h2; rcases h2 with ⟨hOwn, rfl⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq] at k2
    rcases k2 with ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩
    exact ⟨hW, hOwn, hLen, hMag, rfl⟩
  · rintro ⟨hW, hOwn, hLen, hMag, rfl⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_requireWritable_ok_iff _ _ _).mpr ⟨hW, rfl⟩, ?_⟩
    rw [bind_ok_iff]; refine ⟨(), _, (prog_requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨hOwn, rfl⟩, ?_⟩
    simp only [bind_ok_iff, rawLoadU64_ok_iff, loadU32_ok_iff, require_ok_iff, beq_iff_eq]
    exact ⟨_, _, ⟨rfl, rfl⟩, (), _, ⟨hLen, rfl⟩, _, _, ⟨rfl, rfl⟩, hMag, rfl⟩

private theorem prog_checkSysProg_ok_iff (sysProg : AccountView) (s s' : SvmState) :
    Program.checkSysProg sysProg s = .ok () s' ↔
      accKey s sysProg = Pubkey.zero ∧ s' = s := by
  unfold Program.checkSysProg accKey
  rw [bind_ok_iff]
  simp only [prog_pubkeyIsZero_ok_iff, require_ok_iff]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h0, rfl⟩; exact ⟨of_decide_eq_true h0, rfl⟩
  · rintro ⟨h0, rfl⟩; exact ⟨_, _, ⟨rfl, rfl⟩, decide_eq_true h0, rfl⟩

private theorem writeU64_zero_byte (st : SvmState) (p : UInt64) (i : Nat) (hi : i < 8)
    (hp : p.toNat + 8 ≤ 2 ^ 64) : (st.writeU64 p 0).mem (p + UInt64.ofNat i) = 0 := by
  have h0 : p + UInt64.ofNat 0 = p := u64_add_0 p
  have h1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by have : (2 : UInt64).toNat = 2 := rfl; omega)
  have h3 : (p + 3).toNat = p.toNat + 3 := u64_add_toNat_noWrap (by have : (3 : UInt64).toNat = 3 := rfl; omega)
  have h4 : (p + 4).toNat = p.toNat + 4 := u64_add_toNat_noWrap (by have : (4 : UInt64).toNat = 4 := rfl; omega)
  have h5 : (p + 5).toNat = p.toNat + 5 := u64_add_toNat_noWrap (by have : (5 : UInt64).toNat = 5 := rfl; omega)
  have h6 : (p + 6).toNat = p.toNat + 6 := u64_add_toNat_noWrap (by have : (6 : UInt64).toNat = 6 := rfl; omega)
  have h7 : (p + 7).toNat = p.toNat + 7 := u64_add_toNat_noWrap (by have : (7 : UInt64).toNat = 7 := rfl; omega)
  have hNe : ∀ a b : UInt64, a.toNat ≠ b.toNat → (a == b) = false :=
    fun a b h => beq_false_of_ne (fun e => h (congrArg UInt64.toNat e))
  have e21 : p + 2 + 1 = p + 3 := u64_add_assoc p 2 1
  have e41 : p + 4 + 1 = p + 5 := u64_add_assoc p 4 1
  have e42 : p + 4 + 2 = p + 6 := u64_add_assoc p 4 2
  have e61 : p + 6 + 1 = p + 7 := u64_add_assoc p 6 1
  unfold SvmState.writeU64 SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  dsimp only
  rw [e21, e41, e42, e61]
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0, hNe p (p + 7) (by omega), hNe p (p + 6) (by omega), hNe p (p + 5) (by omega),
        hNe p (p + 4) (by omega), hNe p (p + 3) (by omega), hNe p (p + 2) (by omega),
        hNe p (p + 1) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 1 = 1 from rfl, hNe (p + 1) (p + 7) (by omega), hNe (p + 1) (p + 6) (by omega),
        hNe (p + 1) (p + 5) (by omega), hNe (p + 1) (p + 4) (by omega), hNe (p + 1) (p + 3) (by omega),
        hNe (p + 1) (p + 2) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 2 = 2 from rfl, hNe (p + 2) (p + 7) (by omega), hNe (p + 2) (p + 6) (by omega),
        hNe (p + 2) (p + 5) (by omega), hNe (p + 2) (p + 4) (by omega), hNe (p + 2) (p + 3) (by omega),
        beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 3 = 3 from rfl, hNe (p + 3) (p + 7) (by omega), hNe (p + 3) (p + 6) (by omega),
        hNe (p + 3) (p + 5) (by omega), hNe (p + 3) (p + 4) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 4 = 4 from rfl, hNe (p + 4) (p + 7) (by omega), hNe (p + 4) (p + 6) (by omega),
        hNe (p + 4) (p + 5) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 5 = 5 from rfl, hNe (p + 5) (p + 7) (by omega), hNe (p + 5) (p + 6) (by omega),
        beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 6 = 6 from rfl, hNe (p + 6) (p + 7) (by omega), beq_self_eq_true]; rfl
  · rw [show UInt64.ofNat 7 = 7 from rfl, beq_self_eq_true]; rfl

private theorem zeroWordsLoop_zero_bytes (base off nWords : UInt64)
    (hNW : (base + off).toNat + nWords.toNat * 8 ≤ 2 ^ 64)
    (hOffNW : off.toNat + nWords.toNat * 8 < 2 ^ 64)
    (s s' : SvmState) (hok : Program.zeroWordsLoop base off nWords s = .ok () s') :
    ∀ x : UInt64, inSpanNat (base + off) (nWords.toNat * 8) x → s'.mem x = 0 := by
  suffices ∀ (k : Nat) (o nw : UInt64), nw.toNat = k →
      (base + o).toNat + nw.toNat * 8 ≤ 2 ^ 64 →
      o.toNat + nw.toNat * 8 < 2 ^ 64 →
      ∀ st st', Program.zeroWordsLoop base o nw st = .ok () st' →
      ∀ x : UInt64, inSpanNat (base + o) (nw.toNat * 8) x → st'.mem x = 0 from
    this nWords.toNat off nWords rfl hNW hOffNW s s' hok
  intro k
  induction k with
  | zero =>
    intro o nw hnw _ _ st st' _ x hx
    rw [hnw] at hx; unfold inSpanNat at hx; omega
  | succ k' ih =>
    intro o nw hnw hNW' hOffNW' st st' hok' x hx
    have hne : (nw == 0) = false := beq_false_of_ne (fun h => by rw [h] at hnw; cases hnw)
    unfold Program.zeroWordsLoop at hok'; simp only [hne] at hok'
    rcases (bind_ok_iff _ _ _ _ _).mp hok' with ⟨⟨⟩, s1, hst, hrec⟩
    rw [storeU64_ok_iff] at hst; subst s1
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hnw1 : (nw - 1).toNat = k' := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    have ho8 : (o + 8).toNat = o.toNat + 8 := u64_add_toNat_noWrap (by omega)
    by_cases hFirst : x.toNat < (base + o).toNat + 8
    · have hOut : st'.mem x = (st.writeU64 (base + o) 0).mem x := by
        cases k' with
        | zero =>
          have h0' : (nw - 1 == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hnw1)
          unfold Program.zeroWordsLoop at hrec; simp only [h0', ↓reduceDIte, pure_ok_iff] at hrec
          rcases hrec with ⟨_, rfl⟩; rfl
        | succ k'' =>
          have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
            rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm,
                u64_add_toNat_noWrap (by omega), h8]
          exact zeroWordsLoop_writesWithin base (o + 8) (nw - 1) (by omega) (by omega)
            (st.writeU64 (base + o) 0) () st' hrec x (by unfold inSpanNat; omega)
      rw [hOut]
      have hOff : x = (base + o) + UInt64.ofNat (x.toNat - (base + o).toNat) := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_ofNat_toNat_noWrap (by unfold inSpanNat at hx; omega)]
        unfold inSpanNat at hx; omega
      rw [hOff]
      exact writeU64_zero_byte st (base + o) (x.toNat - (base + o).toNat)
        (by unfold inSpanNat at hx; omega) (by omega)
    · have hbo8 : (base + (o + 8)).toNat = (base + o).toNat + 8 := by
        unfold inSpanNat at hx
        rw [show base + (o + 8) = base + o + 8 from (u64_add_assoc base o 8).symm,
            u64_add_toNat_noWrap (by have := x.toNat_lt; omega), h8]
      exact ih (o + 8) (nw - 1) hnw1 (by omega) (by omega) _ _ hrec x
        ⟨by omega, by unfold inSpanNat at hx; omega⟩

private theorem pubkeyCopy_ok_spec (dst src : Ptr) (s s' : SvmState)
    (hDstNW : dst.toNat + 32 ≤ 2 ^ 64) (hSrcNW : src.toNat + 32 ≤ 2 ^ 64)
    (h : pubkeyCopy dst src s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.slot = s.slot ∧
    (spansDisjoint dst 32 src 32 → readPubkey s' dst = readPubkey s src) ∧
    (∀ x : UInt64, ¬ inSpanNat dst 32 x → s'.mem x = s.mem x) := by
  unfold pubkeyCopy at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨w0, s0, hl0, k0⟩; rw [rawLoadU64_ok_iff] at hl0; rcases hl0 with ⟨rfl, hs0⟩; subst s0; clear h
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, s1, hs1, k1⟩; rw [rawStoreU64_ok_iff] at hs1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨w1, s1', hl1, k2⟩; rw [rawLoadU64_ok_iff] at hl1; rcases hl1 with ⟨rfl, hs1'⟩; subst s1'; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, s2, hs2, k3⟩; rw [rawStoreU64_ok_iff] at hs2; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨w2, s2', hl2, k4⟩; rw [rawLoadU64_ok_iff] at hl2; rcases hl2 with ⟨rfl, hs2'⟩; subst s2'; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, s3, hs3, k5⟩; rw [rawStoreU64_ok_iff] at hs3; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨w3, s3', hl3, k6⟩; rw [rawLoadU64_ok_iff] at hl3; rcases hl3 with ⟨rfl, hs3'⟩; subst s3'; clear k5
  rw [rawStoreU64_ok_iff] at k6
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hd8  : (dst + 8).toNat  = dst.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hd16 : (dst + 16).toNat = dst.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hd24 : (dst + 24).toNat = dst.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have hs8  : (src + 8).toNat  = src.toNat + 8  := by rw [u64_add_toNat_noWrap (by omega), h8]
  have hs16 : (src + 16).toNat = src.toNat + 16 := by rw [u64_add_toNat_noWrap (by omega), h16]
  have hs24 : (src + 24).toNat = src.toNat + 24 := by rw [u64_add_toNat_noWrap (by omega), h24]
  have hD : ∀ a b : UInt64, a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat → spansDisjoint a 8 b 8 :=
    fun a b hab => by unfold spansDisjoint; rw [h8]; exact hab
  have hM : ∀ {a b : SvmState} {p v : UInt64}, b = a.writeU64 p v →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧
      b.callerProgramId = a.callerProgramId ∧ b.txDataAllocated = a.txDataAllocated ∧ b.slot = a.slot := by
    intro a b p v heq; subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hRD : ∀ {a b : SvmState} {p q v : UInt64}, b = a.writeU64 p v →
      p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 →
      (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) → b.readU64 q = a.readU64 q := by
    intro a b p q v heq hp hq hd; subst heq; exact readU64_writeU64_disjoint_span a p q v hp hq (hD p q hd)
  have hRS : ∀ {a b : SvmState} {p v : UInt64}, b = a.writeU64 p v → b.readU64 p = v := by
    intro a b p v heq; subst heq; exact SvmState.readU64_writeU64_same a p v
  have hOut : ∀ {a b : SvmState} {p v : UInt64} (x : UInt64), b = a.writeU64 p v →
      p.toNat + 8 ≤ 2 ^ 64 → (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) → b.mem x = a.mem x := by
    intro a b p v x heq hp hx; subst heq
    exact mem_writeU64_outside_span a p x v hp (by unfold inSpan; rw [h8]; omega)
  refine ⟨by rw [(hM k6).1, (hM hs3).1, (hM hs2).1, (hM hs1).1],
    by rw [(hM k6).2.1, (hM hs3).2.1, (hM hs2).2.1, (hM hs1).2.1],
    by rw [(hM k6).2.2.1, (hM hs3).2.2.1, (hM hs2).2.2.1, (hM hs1).2.2.1],
    by rw [(hM k6).2.2.2.1, (hM hs3).2.2.2.1, (hM hs2).2.2.2.1, (hM hs1).2.2.2.1],
    by rw [(hM k6).2.2.2.2, (hM hs3).2.2.2.2, (hM hs2).2.2.2.2, (hM hs1).2.2.2.2], ?_, ?_⟩
  · intro hDisj
    unfold spansDisjoint at hDisj; rw [h32] at hDisj
    have e1 : s1.readU64 (src + 8) = s.readU64 (src + 8) := hRD hs1 (by omega) (by omega) (by omega)
    have e2 : s2.readU64 (src + 16) = s.readU64 (src + 16) := by
      rw [hRD hs2 (by omega) (by omega) (by omega), hRD hs1 (by omega) (by omega) (by omega)]
    have e3 : s3.readU64 (src + 24) = s.readU64 (src + 24) := by
      rw [hRD hs3 (by omega) (by omega) (by omega), hRD hs2 (by omega) (by omega) (by omega),
          hRD hs1 (by omega) (by omega) (by omega)]
    unfold readPubkey; congr 1
    · rw [hRD k6 (by omega) (by omega) (by omega), hRD hs3 (by omega) (by omega) (by omega),
          hRD hs2 (by omega) (by omega) (by omega), hRS hs1]
    · rw [hRD k6 (by omega) (by omega) (by omega), hRD hs3 (by omega) (by omega) (by omega),
          hRS hs2, e1]
    · rw [hRD k6 (by omega) (by omega) (by omega), hRS hs3, e2]
    · rw [hRS k6, e3]
  · intro x hx
    unfold inSpanNat at hx
    rw [hOut x k6 (by omega) (by omega), hOut x hs3 (by omega) (by omega),
        hOut x hs2 (by omega) (by omega), hOut x hs1 (by omega) (by omega)]

private theorem zeroWordsLoop_preserves_meta (base off nWords : UInt64) (s s' : SvmState)
    (hok : Program.zeroWordsLoop base off nWords s = .ok () s') :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.txDataAllocated = s.txDataAllocated ∧
    s'.slot = s.slot := by
  suffices ∀ (k : Nat) (o nw : UInt64), nw.toNat = k →
      ∀ st st', Program.zeroWordsLoop base o nw st = .ok () st' →
      st'.stackSp = st.stackSp ∧ st'.cpiHandler = st.cpiHandler ∧
      st'.callerProgramId = st.callerProgramId ∧ st'.txDataAllocated = st.txDataAllocated ∧
      st'.slot = st.slot from
    this nWords.toNat off nWords rfl s s' hok
  intro k
  induction k with
  | zero =>
    intro o nw hnw st st' h
    have hz : (nw == 0) = true := beq_iff_eq.mpr (UInt64.toNat_inj.mp hnw)
    unfold Program.zeroWordsLoop at h; simp only [hz, ↓reduceDIte, pure_ok_iff] at h
    rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k' ih =>
    intro o nw hnw st st' h
    have hne : (nw == 0) = false := beq_false_of_ne (fun h0 => by rw [h0] at hnw; cases hnw)
    unfold Program.zeroWordsLoop at h; simp only [hne] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s1, hst, hrec⟩
    rw [storeU64_ok_iff] at hst; subst s1
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hnw1 : (nw - 1).toNat = k' := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega
    exact ih (o + 8) (nw - 1) hnw1 (st.writeU64 (base + o) 0) st' hrec

/-! #### 1.1 `dirtyWithNew` & Untouched-Account Lift over `commitTx` -/

/-- Extended dirty-key set: explicitly mutated keys OR writable accounts absent from `c`
    (which `commitTx` materializes as 0-byte empty accounts). -/
private def dirtyWithNew (c : Chain) (metas : List TxAccMeta) (DirtyKeys : Pubkey → Prop)
    (k : Pubkey) : Prop :=
  DirtyKeys k ∨ (c.accts k = none ∧ metaIsWritable metas k = true)

private theorem commitTx_unchanged_of_not_dirty_some
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a : ChainAcct} (hNotDirty : ¬ DirtyKeys k) (hOld : c.accts k = some a) :
    (commitTx c metas signers sPost).accts k = some a := by
  apply commitTx_acct_unchanged_of_mem_agree c metas signers ix progId sPost k a hB hOld
  intro j hj hkj hnd p x hx
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hNW : p.toNat + 88 + a.data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOr]; exact hI.2.1
  have hP40 : (p + 40).toNat = p.toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hInJ : inSlotFull p (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
    rw [hOr]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP40] at hx; omega
  apply hMem x (by unfold inSpanNat at hx; rw [hP40] at hx; have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1; omega)
  intro i hi hndi hDirtyI
  have hne : i ≠ j := fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)
  exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj hne hndi hnd hInJ

private theorem commitTx_eq_of_not_dirtyWithNew
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} (hClean : ¬ dirtyWithNew c metas DirtyKeys k) :
    (commitTx c metas signers sPost).accts k = c.accts k := by
  have hND : ¬ DirtyKeys k := fun h => hClean (Or.inl h)
  cases hC : c.accts k with
  | some a => exact commitTx_unchanged_of_not_dirty_some c metas signers ix progId sPost DirtyKeys hB hMem hND hC
  | none =>
    have hRO : metaIsWritable metas k = false := by
      cases hw : metaIsWritable metas k
      · rfl
      · exact absurd (Or.inr ⟨hC, hw⟩) hClean
    rw [commitTx_readOnly_eq c metas signers sPost hRO, hC]

private theorem commitTx_not_dirty_pos_size_pre
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {k : Pubkey} {a' : ChainAcct} (hNotDirty : ¬ DirtyKeys k)
    (hPost : (commitTx c metas signers sPost).accts k = some a') (hPos : 0 < a'.data.size) :
    c.accts k = some a' := by
  cases hC : c.accts k with
  | some a =>
    have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix progId sPost DirtyKeys hB hMem hNotDirty hC
    rw [hEq] at hPost; cases hPost; rfl
  | none =>
    exfalso
    by_cases hWrt : metaIsWritable metas k = true
    · obtain ⟨j, hj, hkj, hnd, hCommit⟩ := commitTx_writable_slot c metas signers sPost hWrt
      rw [hCommit] at hPost; cases hPost
      have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have hOr0 : (c.acctOrEmpty k).data.size = 0 := by unfold Chain.acctOrEmpty; rw [hC]; rfl
      have hOrJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = 0 := by rw [hkj]; exact hOr0
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      have hNW : p.toNat + 88 + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
        have := hI.2.1; rw [hOrJ] at this; omega
      have hP80 : (p + ABI.accDataLenOffset).toNat = p.toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hLenEq : sPost.readU64 (p + ABI.accDataLenOffset) =
          (serializeTx c metas signers ix progId).readU64 (p + ABI.accDataLenOffset) := by
        apply readU64_eq_of_mem_agree (by rw [hP80]; omega)
        intro x hx
        have hInJ : inSlotFull p (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
          rw [hOrJ]; unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hP80] at hx; omega
        apply hMem x (by unfold inSpanNat at hx; rw [hP80] at hx; have hLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1; omega)
        intro i hi hndi hDirtyI
        have hne : i ≠ j := fun hEq => by subst hEq; exact hNotDirty (hkj ▸ hDirtyI)
        exact inSlotFull_disjoint_of_ne c metas signers ix progId hB hi hj hne hndi hnd hInJ
      have hLen0 : sPost.readU64 (p + ABI.accDataLenOffset) = 0 := by
        rw [hLenEq, hI.2.2.2.2.2.2.1, hOrJ]; rfl
      have hSize0 : (readChainAcctFromSlot sPost k p (c.acctOrEmpty k).executable).data.size = 0 := by
        rw [readChainAcctFromSlot_size, hLen0]; rfl
      rw [hSize0] at hPos; exact Nat.lt_irrefl 0 hPos
    · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
      rw [hRO, hC] at hPost; cases hPost

/-- **Unified `ChainStepSummary` Builder (`mkEmptyEventsSummary`)**:
    For any handler with `settleRecords = []`, `mktEvents = []`, and memory-write footprint
    contained in `inSlotFull` of `DirtyKeys`, reduces ALL 14 `ChainStepSummary` obligations
    strictly to keys `k` satisfying `DirtyKeys k`! -/
private def mkEmptyEventsSummary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hDexCons : ChainDexConserved df c → ChainDexMktRewBpsLe df c →
      ChainDexConserved df (commitTx c metas signers sPost))
    (hRewDirty : ∀ mKey a2, DirtyKeys mKey → ChainDexMktRewBpsLe df c →
      (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a2 → acctMktDex a2 = df.dexKey →
      (acctMktRewardBps a2).toNat ≤ BPS_DEN.toNat)
    (hRecPres : ChainAllReceiptsBounded df c → ChainAllReceiptsBounded df (commitTx c metas signers sPost))
    (hDexFrz : DirtyKeys df.dexKey →
      ∀ a1 a2, c.accts df.dexKey = some a1 → (commitTx c metas signers sPost).accts df.dexKey = some a2 →
        isLiveDexAcct df.percProgId a1 →
        isLiveDexAcct df.percProgId a2 ∧
        ∀ i, DexBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i)
    (hMktFrz : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      ∀ i, MktBirthFrozenOff i → byteArrayRead a2.data i = byteArrayRead a1.data i)
    (hClosed : ∀ k a1, DirtyKeys k → c.accts k = some a1 → isClosedAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts k = some a2 ∧ isClosedAcct df.percProgId a2)
    (hPflGate : ∀ pKey a1, DirtyKeys pKey → c.accts pKey = some a1 → isLivePflAcct df.percProgId a1 →
      acctPflOwner a1 ∉ signers →
      ∃ a2, (commitTx c metas signers sPost).accts pKey = some a2 ∧ isLivePflAcct df.percProgId a2 ∧
        acctPflOwner a2 = acctPflOwner a1 ∧ acctPflDex a2 = acctPflDex a1 ∧
        acctPflMatcherCtx a2 = acctPflMatcherCtx a1)
    (hInsGate : ∀ rKey a1, DirtyKeys rKey → c.accts rKey = some a1 → isLiveInsAcct df.percProgId a1 →
      acctInsOwner a1 ∉ signers →
      ∃ a2, (commitTx c metas signers sPost).accts rKey = some a2 ∧ isLiveInsAcct df.percProgId a2 ∧
        acctInsOwner a2 = acctInsOwner a1 ∧ acctInsMarket a2 = acctInsMarket a1 ∧
        acctInsShares a2 = acctInsShares a1)
    (hInsNav : ∀ mKey a1 a2, DirtyKeys mKey →
      ChainDexMktRewBpsLe df c → ChainReceiptsBounded df mKey c →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey → 0 < (acctMktTotalInsShares a1).toNat →
      (acctMktInsurance a1).toNat * (acctMktTotalInsShares a2).toNat ≤
        (acctMktInsurance a2).toNat * (acctMktTotalInsShares a1).toNat)
    (hNoBk : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainDexMktRewBpsLe df c →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktNoBankruptcyNoAdl df.percProgId a2)
    (hAdlPr : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      ChainDexMktRewBpsLe df c →
      ChainMktNoBankruptcyNoAdl df.percProgId a1 → ChainMktAdlProRataInv df.percProgId a1 →
      ChainMktAdlProRataInv df.percProgId a2)
    (hMktVal : ∀ mKey a1 a2, DirtyKeys mKey →
      c.accts mKey = some a1 → (commitTx c metas signers sPost).accts mKey = some a2 →
      isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
      acctMktDex a1 = df.dexKey →
      (MktValueEvent.zero mKey).valid a1 a2)
    (hPflEv : ∀ u pKey, DirtyKeys pKey → ChainActivePflOk df u pKey c →
      ∃ ev : BoundedStepEvent, BoundedEventValid df u pKey c (commitTx c metas signers sPost) signers ev)
    (hMktLife : ∀ m a1, DirtyKeys m → c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
      ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
        (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2) ∧
        (isLiveMktAcct df.percProgId a2 → acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 = 0))
    (hNoNoneMkt : ∀ m a2, DirtyKeys m → c.accts m = none →
      (commitTx c metas signers sPost).accts m = some a2 → ¬ isLiveMktAcct df.percProgId a2) :
    { sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers //
        sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
        (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
          ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
            (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
        (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
          isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
          acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
        (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
          ¬ isLiveMktAcct df.percProgId a2) } :=
  ⟨{
    dexConservedPres := hDexCons
    rewBpsLePres := fun hRew mKey a2 h2 hLive hDex => by
      by_cases hd : DirtyKeys mKey
      · exact hRewDirty mKey a2 hd hRew h2 hLive hDex
      · have h1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          hd h2 (by rw [hLive.2.1]; decide)
        exact hRew mKey a2 h1 hLive hDex
    receiptsBoundedPres := hRecPres
    dirtyKeys := dirtyWithNew c metas DirtyKeys
    untouchedPres := fun k hClean =>
      commitTx_eq_of_not_dirtyWithNew c metas signers ix df.percProgId sPost DirtyKeys hB hMem hClean
    dexBirthFrozen := fun a1 a2 h1 h2 hLive => by
      by_cases hd : DirtyKeys df.dexKey
      · exact hDexFrz hd a1 a2 h1 h2 hLive
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact ⟨hLive, fun _ _ => rfl⟩
    mktBirthFrozen := fun mKey a1 a2 h1 h2 hL1 hL2 => by
      by_cases hd : DirtyKeys mKey
      · exact hMktFrz mKey a1 a2 hd h1 h2 hL1 hL2
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact fun _ _ => rfl
    closedAbsorbing := fun k a1 h1 hCl => by
      by_cases hd : DirtyKeys k
      · exact hClosed k a1 hd h1 hCl
      · exact ⟨a1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1, hCl⟩
    pflOwnerGated := fun pKey a1 h1 hLive hNoSig => by
      by_cases hd : DirtyKeys pKey
      · exact hPflGate pKey a1 hd h1 hLive hNoSig
      · exact ⟨a1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1,
          hLive, rfl, rfl, rfl⟩
    insOwnerGated := fun rKey a1 h1 hLive hNoSig => by
      by_cases hd : DirtyKeys rKey
      · exact hInsGate rKey a1 hd h1 hLive hNoSig
      · exact ⟨a1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1,
          hLive, rfl, rfl, rfl⟩
    insNavMonotone := fun mKey a1 a2 hRew hRec h1 h2 hL1 hL2 hDex hPos => by
      by_cases hd : DirtyKeys mKey
      · exact hInsNav mKey a1 a2 hd hRew hRec h1 h2 hL1 hL2 hDex hPos
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact Nat.le_refl _
    settleRecords := []
    settleRecordsValid := fun _ h => by cases h
    settleCrossMktIso := fun _ h => by cases h
    mktEvents := []
    mktShortfallFromSettle := fun _ h => by cases h
    mktNoBankruptcyNoAdlPres := fun mKey a1 a2 h1 h2 hRew hNoBk1 hAdl1 => by
      by_cases hd : DirtyKeys mKey
      · exact hNoBk mKey a1 a2 hd h1 h2 hRew hNoBk1 hAdl1
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact hNoBk1
    mktAdlProRataPres := fun mKey a1 a2 h1 h2 hRew hNoBk1 hAdl1 => by
      by_cases hd : DirtyKeys mKey
      · exact hAdlPr mKey a1 a2 hd h1 h2 hRew hNoBk1 hAdl1
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact hAdl1
    mktValueConserved := fun mKey a1 a2 h1 h2 hL1 hL2 hDex _ _ _ => by
      by_cases hd : DirtyKeys mKey
      · exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, hMktVal mKey a1 a2 hd h1 h2 hL1 hL2 hDex⟩
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2
        exact ⟨MktValueEvent.zero mKey, Or.inr rfl, rfl, MktValueEvent.zero_valid mKey a1⟩
    pflBoundedEvent := fun u pKey hOk => by
      by_cases hd : DirtyKeys pKey
      · exact hPflEv u pKey hd hOk
      · rcases hOk with ⟨a1, h1, hLive, hDex, hOwn⟩
        have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        exact ⟨.noop, ⟨a1, a1, h1, hEq, hLive, hLive, hDex, hOwn, rfl, rfl, allLegsBytesEq_refl a1⟩⟩
  }, rfl, rfl,
    fun m a1 h1 hL1 => by
      by_cases hd : DirtyKeys m
      · obtain ⟨a2, h2, hLC, _⟩ := hMktLife m a1 hd h1 hL1
        exact ⟨a2, h2, hLC⟩
      · exact ⟨a1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1, Or.inl hL1⟩,
    fun m a1 a2 h1 h2 hL1 hL2 hD1 hD2 => by
      by_cases hd : DirtyKeys m
      · obtain ⟨a2', h2', _, hDef⟩ := hMktLife m a1 hd h1 hL1
        rw [h2'] at h2; cases h2; exact hD2 (hDef hL2 hD1)
      · have hEq := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd h1
        rw [hEq] at h2; cases h2; exact hD2 hD1,
    fun m a2 hNone h2 hL2 => by
      by_cases hd : DirtyKeys m
      · exact hNoNoneMkt m a2 hd hNone h2 hL2
      · have h1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem
          hd h2 (by rw [hL2.2.1]; decide)
        rw [hNone] at h1; cases h1⟩

/-- Receipts-bounded preservation helper when NO live `InsReceipt` is created/modified AND
    every live/closed `Market` remains live/closed without shrinking `totalInsShares`. -/
private theorem receiptsBounded_pres_of_no_ins_change
    (df : DeploymentFacts) {c1 c2 : Chain}
    (hInsSame : ∀ rKey r2, c2.accts rKey = some r2 → isLiveInsAcct df.percProgId r2 → c1.accts rKey = some r2)
    (hMktSameOrGrow : ∀ mKey m2, c2.accts mKey = some m2 → isLiveMktAcct df.percProgId m2 →
      ∃ m1, c1.accts mKey = some m1 ∧ isLiveMktAcct df.percProgId m1 ∧
        (acctMktTotalInsShares m1).toNat ≤ (acctMktTotalInsShares m2).toNat)
    (hMktStillLiveOrClosed : ∀ mKey m1, c1.accts mKey = some m1 →
      (isLiveMktAcct df.percProgId m1 ∨ isClosedAcct df.percProgId m1) →
      ∃ m2, c2.accts mKey = some m2 ∧ (isLiveMktAcct df.percProgId m2 ∨ isClosedAcct df.percProgId m2))
    (hPre : ChainAllReceiptsBounded df c1) : ChainAllReceiptsBounded df c2 := by
  intro mKey
  constructor
  · intro rKey r2 hr2 hLiveR hMktEq hPos
    have hr1 := hInsSame rKey r2 hr2 hLiveR
    obtain ⟨m1, hm1, hLiveOrCl1⟩ := (hPre mKey).1 rKey r2 hr1 hLiveR hMktEq hPos
    exact hMktStillLiveOrClosed mKey m1 hm1 hLiveOrCl1
  · intro rKeys m2 hNodup hm2 hLiveM2 hAll
    obtain ⟨m1, hm1, hLiveM1, hTotLe⟩ := hMktSameOrGrow mKey m2 hm2 hLiveM2
    have hEqMap : rKeys.map (fun k => (chainInsShares c2 k).toNat) =
        rKeys.map (fun k => (chainInsShares c1 k).toNat) := by
      apply List.map_congr_left
      intro k hk
      obtain ⟨r2, hr2, hLiveR, _⟩ := hAll k hk
      have hr1 := hInsSame k r2 hr2 hLiveR
      unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
    rw [hEqMap]
    refine Nat.le_trans ((hPre mKey).2 rKeys m1 hNodup hm1 hLiveM1 ?_) hTotLe
    intro k hk
    obtain ⟨r2, hr2, hLiveR, hMktEq⟩ := hAll k hk
    exact ⟨r2, hInsSame k r2 hr2 hLiveR, hLiveR, hMktEq⟩

/-- Dirty-key specialization of `receiptsBounded_pres_of_no_ins_change` (for Ops 0, 5, 6, 7). -/
private theorem receiptsBounded_pres_of_dirty_no_ins
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hNoIns2 : ∀ rKey r2, DirtyKeys rKey → (commitTx c metas signers sPost).accts rKey = some r2 →
      ¬ isLiveInsAcct df.percProgId r2)
    (hNoMkt1 : ∀ mKey m1, DirtyKeys mKey → c.accts mKey = some m1 →
      ¬ (isLiveMktAcct df.percProgId m1 ∨ isClosedAcct df.percProgId m1))
    (hNoMkt2 : ∀ mKey m2, DirtyKeys mKey → (commitTx c metas signers sPost).accts mKey = some m2 →
      ¬ isLiveMktAcct df.percProgId m2) :
    ChainAllReceiptsBounded df c → ChainAllReceiptsBounded df (commitTx c metas signers sPost) :=
  receiptsBounded_pres_of_no_ins_change df
    (fun rKey r2 hr2 hLiveR => by
      have hnd : ¬ DirtyKeys rKey := fun hd => hNoIns2 rKey r2 hd hr2 hLiveR
      exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide))
    (fun mKey m2 hm2 hLiveM => by
      have hnd : ¬ DirtyKeys mKey := fun hd => hNoMkt2 mKey m2 hd hm2 hLiveM
      exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hm2 (by rw [hLiveM.2.1]; decide), hLiveM, Nat.le_refl _⟩)
    (fun mKey m1 hm1 hMC => by
      have hnd : ¬ DirtyKeys mKey := fun hd => hNoMkt1 mKey m1 hd hm1 hMC
      exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hm1, hMC⟩)

/-! #### 1.2 `listSum` Helpers for `Op 8` & `Op 9` Finite-Sum `ChainReceiptsBounded` -/

private theorem listSum_map_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem listSum_map_eq_of_eq {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : listSum (xs.map f) = listSum (xs.map g) :=
  Nat.le_antisymm (listSum_map_le_of_le xs f g fun x hx => Nat.le_of_eq (h x hx))
    (listSum_map_le_of_le xs g f fun x hx => Nat.le_of_eq (h x hx).symm)

private theorem listSum_map_const_zero {α : Type} (xs : List α) :
    listSum (xs.map (fun _ => 0)) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, listSum, Nat.zero_add]; exact ih

private theorem serializeTx_stackSp (c : Chain) (metas : List TxAccMeta)
    (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey) :
    (serializeTx c metas signers ix progId).stackSp = STACK_MEM_HI := rfl

private theorem listSum_map_add_at_nodup {α : Type} [DecidableEq α]
    (xs : List α) (target : α) (delta : Nat) (f g : α → Nat)
    (hNodup : xs.Nodup)
    (hAt : g target ≤ f target + delta)
    (hOther : ∀ x ∈ xs, x ≠ target → g x = f x) :
    listSum (xs.map g) ≤ listSum (xs.map f) + delta := by
  induction xs with
  | nil => simp [listSum]
  | cons x rest ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hxNotMem, hRestNodup⟩
    simp only [List.map_cons, listSum]
    by_cases hEq : x = target
    · subst hEq
      have hRestEq : listSum (rest.map g) = listSum (rest.map f) :=
        listSum_map_eq_of_eq rest g f (fun y hy => hOther y (by simp [hy]) (fun h => hxNotMem (h ▸ hy)))
      rw [hRestEq]; omega
    · have hxEq : g x = f x := hOther x (by simp) hEq
      have hRest := ih hRestNodup (fun y hy hne => hOther y (by simp [hy]) hne)
      rw [hxEq]; omega

private theorem listSum_map_sub_at_nodup {α : Type} [DecidableEq α]
    (xs : List α) (target : α) (delta : Nat) (f g : α → Nat)
    (hNodup : xs.Nodup) (hMem : target ∈ xs)
    (hAt : g target + delta = f target)
    (hOther : ∀ x ∈ xs, x ≠ target → g x = f x) :
    listSum (xs.map g) + delta = listSum (xs.map f) := by
  induction xs with
  | nil => cases hMem
  | cons x rest ih =>
    rw [List.nodup_cons] at hNodup
    rcases hNodup with ⟨hxNotMem, hRestNodup⟩
    simp only [List.map_cons, listSum]
    by_cases hEq : x = target
    · subst hEq
      have hRestEq : listSum (rest.map g) = listSum (rest.map f) :=
        listSum_map_eq_of_eq rest g f (fun y hy => hOther y (by simp [hy]) (fun h => hxNotMem (h ▸ hy)))
      rw [hRestEq]; omega
    · have hMemR : target ∈ rest := by
        rcases List.mem_cons.mp hMem with rfl | hR
        · exact absurd rfl hEq
        · exact hR
      have hxEq : g x = f x := hOther x (by simp) hEq
      have hRest := ih hRestNodup hMemR (fun y hy hne => hOther y (by simp [hy]) hne)
      rw [hxEq]; omega

/-! #### 1.3 `serializeTx` Non-Dup Slot Geometry & Data-Size Helper -/

private theorem slot_exists_some_of_size_pos
    {c : Chain} {k : Pubkey} (hPos : 0 < (c.acctOrEmpty k).data.size) :
    ∃ a : ChainAcct, c.accts k = some a ∧ c.acctOrEmpty k = a := by
  cases h : c.accts k with
  | some a => exact ⟨a, rfl, by unfold Chain.acctOrEmpty; rw [h]⟩
  | none => unfold Chain.acctOrEmpty at hPos; rw [h] at hPos; cases hPos

private theorem slot_nonDup_data_spanValid
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} (hLen : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) exactLen := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  exact ⟨by have := hI.1; omega, by have := hI.2.1; omega⟩

private theorem slot_data_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {w : Nat} (hfit : w ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (x : UInt64)
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat
  rw [hPD] at hx; omega

private theorem slot_data_span_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {off w : UInt64} (hfit : off.toNat + w.toNat ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size)
    (x : UInt64)
    (hx : inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + off) w x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hAdd := u64_add_toNat_noWrap
    (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (b := off)
    (by have := hI.2.1; omega)
  unfold inSlotFull inSpanNat; unfold inSpan at hx
  rw [hAdd, hPD] at hx; omega

private theorem slot_lamports_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (x : UInt64)
    (hx : inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h72 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; have := hI.2.1; omega)
  unfold inSlotFull inSpanNat; unfold inSpan at hx
  rw [h72] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega

private theorem slot_owner_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (x : UInt64)
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 :=
    u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [h40] at hx; omega

private theorem slot_dataLen_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (x : UInt64)
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 :=
    u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat
  rw [h80] at hx; omega

private theorem slot_realloc_data_in_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (len : Nat) (hlen : len ≤ ABI.maxPermittedDataIncrease.toNat) (x : UInt64)
    (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) len x) :
    inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (c.acctOrEmpty (metas[j]'hj).key).data.size x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  unfold inSpanNat at hx; unfold inSlotFull inSpanNat; rw [hPD] at hx; omega

/-! ===========================================================================
    SECTION 2: SHARED `defaultCpiHandler` SPECS (SPL TOKEN v1 & SYSTEM PROGRAM)
    =========================================================================== -/

private theorem memReadBytes_eq_of_mem_eq (m1 m2 : UInt64 → UInt8) (p : UInt64) (n : Nat)
    (hp : p.toNat + n ≤ 2 ^ 64) (hEq : ∀ x : UInt64, inSpanNat p n x → m1 x = m2 x) :
    memReadBytes m1 p n = memReadBytes m2 p n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold memReadBytes
    have h0 : m1 p = m2 p := hEq p ⟨Nat.le_refl _, by omega⟩
    cases k with
    | zero => simp [memReadBytes, h0]
    | succ k' =>
      have h1 : (p + 1).toNat = p.toNat + 1 := by
        have : (1 : UInt64).toNat = 1 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
      rw [h0, ih (p + 1) (by omega) (fun x hx => hEq x ⟨by have := hx.1; omega, by have := hx.2; omega⟩)]

private theorem memReadBytes_add (mem : UInt64 → UInt8) (p : UInt64) (n m : Nat)
    (hNW : p.toNat + n + m ≤ 2 ^ 64) :
    memReadBytes mem p (n + m) = memReadBytes mem p n ++ memReadBytes mem (p + UInt64.ofNat n) m := by
  induction n generalizing p with
  | zero => simp [memReadBytes]
  | succ k ih =>
    cases m with
    | zero => simp [memReadBytes]
    | succ m' =>
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hp1 : (p + 1).toNat = p.toNat + 1 := by rw [u64_add_toNat_noWrap (by omega), h1]
      have hEq : p + 1 + UInt64.ofNat k = p + UInt64.ofNat (k + 1) := UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega), u64_add_ofNat_toNat_noWrap (by omega)]; omega)
      have hStep : memReadBytes mem p ((k + 1) + (m' + 1)) =
          mem p :: memReadBytes mem (p + 1) (k + (m' + 1)) := by rw [Nat.succ_add]; rfl
      have hLhs : memReadBytes mem p (k + 1) = mem p :: memReadBytes mem (p + 1) k := rfl
      rw [hStep, hLhs, List.cons_append, ih (p + 1) (by omega), hEq]

private theorem memReadBytes_u32 (s : SvmState) (p : UInt64) (v : UInt32)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hr : s.readU32 p = v) :
    memReadBytes s.mem p 4 = u32ToLeBytes v := by
  subst hr
  unfold memReadBytes memReadBytes memReadBytes memReadBytes memReadBytes u32ToLeBytes SvmState.readU32
  have h2 : p + 1 + 1 = p + 2 := u64_add_add_nw p 1 1 (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    (by decide) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
  have h3 : p + 2 + 1 = p + 3 := u64_add_add_nw p 2 1 (by have : (2 : UInt64).toNat = 2 := rfl; omega)
    (by decide) (by have : (2 : UInt64).toNat = 2 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
  rw [h2, h3]
  have b0 : ((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24).toUInt8 = s.mem p :=
    u32_byte0 _ _ _ _
  have hU8Ge : ∀ (b : UInt8) (i : Nat), 8 ≤ i → b.toBitVec.getLsbD i = false := fun b i hi => by
    simp [BitVec.getLsbD_eq_getElem?_getD, show ¬ (i < 8) by omega]
  have b1 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 8).toUInt8 = s.mem (p + 1) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 8 + k < 32 by omega, show ¬ (8 + k < 8) by omega,
          show 8 + k - 8 = k by omega, show 8 + k < 16 by omega, show 8 + k < 24 by omega]
  have b2 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 16).toUInt8 = s.mem (p + 2) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 16 + k < 32 by omega, show ¬ (16 + k < 8) by omega,
          show ¬ (16 + k < 16) by omega, show 16 + k < 24 by omega, show 16 + k - 16 = k by omega,
          hU8Ge _ (16 + k) (by omega), hU8Ge _ (16 + k - 8) (by omega)]
  have b3 : (((s.mem p).toUInt32 ||| (s.mem (p + 1)).toUInt32 <<< 8 |||
      (s.mem (p + 2)).toUInt32 <<< 16 ||| (s.mem (p + 3)).toUInt32 <<< 24) >>> 24).toUInt8 = s.mem (p + 3) := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 24 + k < 32 by omega, show ¬ (24 + k < 8) by omega,
          show ¬ (24 + k < 16) by omega, show ¬ (24 + k < 24) by omega, show 24 + k - 24 = k by omega,
          hU8Ge _ (24 + k) (by omega), hU8Ge _ (24 + k - 8) (by omega), hU8Ge _ (24 + k - 16) (by omega)]
  dsimp only; rw [b0, b1, b2, b3]

private theorem memReadBytes_u64 (s : SvmState) (p : UInt64) (hp : p.toNat + 8 ≤ 2 ^ 64) :
    memReadBytes s.mem p 8 = u64ToLeBytes (s.readU64 p) := by
  have h1 : (p + 4).toNat = p.toNat + 4 := by
    have : (4 : UInt64).toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have hlo := memReadBytes_u32 s p (s.readU32 p) (by omega) rfl
  have hhi := memReadBytes_u32 s (p + 4) (s.readU32 (p + 4)) (by omega) rfl
  have hsplit : memReadBytes s.mem p 8 = memReadBytes s.mem p 4 ++ memReadBytes s.mem (p + 4) 4 := by
    simpa using memReadBytes_add s.mem p 4 4 (by omega)
  rw [hsplit, hlo, hhi]; unfold u32ToLeBytes u64ToLeBytes SvmState.readU64
  simp only [List.cons_append, List.nil_append]
  have hLo : ∀ a b : UInt32, (a.toUInt64 ||| b.toUInt64 <<< 32).toUInt8 = a.toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 8).toUInt8 = (a >>> 8).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 16).toUInt8 = (a >>> 16).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 24).toUInt8 = (a >>> 24).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 32).toUInt8 = b.toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 40).toUInt8 = (b >>> 8).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 48).toUInt8 = (b >>> 16).toUInt8 ∧
      ((a.toUInt64 ||| b.toUInt64 <<< 32) >>> 56).toUInt8 = (b >>> 24).toUInt8 := by
    intro a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk, show k < 32 by omega, show k < 64 by omega,
            show 8 + k < 32 by omega, show 16 + k < 32 by omega, show 24 + k < 32 by omega,
            show 8 + k < 64 by omega, show 16 + k < 64 by omega, show 24 + k < 64 by omega,
            show 32 + k < 64 by omega, show 40 + k < 64 by omega, show 48 + k < 64 by omega,
            show 56 + k < 64 by omega,
            show ¬ (32 + k < 32) by omega, show ¬ (40 + k < 32) by omega,
            show ¬ (48 + k < 32) by omega, show ¬ (56 + k < 32) by omega,
            show 32 ≤ 40 + k by omega, show 32 ≤ 48 + k by omega, show 32 ≤ 56 + k by omega,
            show 40 + k - 32 = 8 + k by omega, show 48 + k - 32 = 16 + k by omega,
            show 56 + k - 32 = 24 + k by omega]
      all_goals (try omega)
  rcases hLo (s.readU32 p) (s.readU32 (p + 4)) with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
  rw [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem memReadBytes_pubkey (s : SvmState) (p : UInt64) (hp : p.toNat + 32 ≤ 2 ^ 64) :
    memReadBytes s.mem p 32 = pubkeyToBytes (readPubkey s p) := by
  have hp8  : (p + 8).toNat  = p.toNat + 8  := by have : (8 : UInt64).toNat = 8 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have hp16 : (p + 16).toNat = p.toNat + 16 := by have : (16 : UInt64).toNat = 16 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have hp24 : (p + 24).toNat = p.toNat + 24 := by have : (24 : UInt64).toNat = 24 := rfl; rw [u64_add_toNat_noWrap (by omega), this]
  have e16 : p + 8 + UInt64.ofNat 8 = p + 16 := u64_add_add_nw p 8 8 (by have : (8 : UInt64).toNat = 8 := rfl; omega) (by decide) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have e24 : p + 16 + UInt64.ofNat 8 = p + 24 := u64_add_add_nw p 16 8 (by have : (16 : UInt64).toNat = 16 := rfl; omega) (by decide) (by have : (16 : UInt64).toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have h1 : memReadBytes s.mem p 32 =
      memReadBytes s.mem p 8 ++ memReadBytes s.mem (p + 8) 8 ++
      memReadBytes s.mem (p + 16) 8 ++ memReadBytes s.mem (p + 24) 8 := by
    have s1 := memReadBytes_add s.mem p 8 24 (by omega)
    have s2 := memReadBytes_add s.mem (p + 8) 8 16 (by omega)
    have s3 := memReadBytes_add s.mem (p + 16) 8 8 (by omega)
    change memReadBytes s.mem p (8 + 24) = _
    rw [s1, show UInt64.ofNat 8 = (8 : UInt64) from rfl, show (24 : Nat) = 8 + 16 from rfl, s2, e16,
        show (16 : Nat) = 8 + 8 from rfl, s3, e24]
    simp [List.append_assoc]
  rw [h1, memReadBytes_u64 s p (by omega), memReadBytes_u64 s (p + 8) (by omega),
      memReadBytes_u64 s (p + 16) (by omega), memReadBytes_u64 s (p + 24) (by omega)]
  rfl

/-- Exact SPL Token v1 `TransferChecked` (op = 12) semantics for BOTH non-native AND native wSOL,
    distinct accounts (`src.key ≠ dst.key`), giving exact balance updates + tight frame! -/
private theorem defaultCpiHandler_splTransferChecked_both_ok
    (mem mem' : UInt64 → UInt8) (inv : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (rest : List CpiAccountInfo)
    (hProg : isSplTokenV1Inv mem inv) (hLen : inv.dataLen ≥ 10) (hOp : mem inv.dataPtr = 12)
    (hInfos : inv.infos = src :: mint :: dst :: auth :: rest)
    (hNotSelf : memEq32 mem src.keyPtr dst.keyPtr = false)
    (hSrcDNW : (src.dataPtr + 64).toNat + 65 ≤ 2 ^ 64)
    (hDstDNW : (dst.dataPtr + 64).toNat + 8 ≤ 2 ^ 64)
    (hSrcLNW : src.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDstLNW : dst.lamportsPtr.toNat + 8 ≤ 2 ^ 64)
    (hDisjSD : spansDisjoint (src.dataPtr + 64) 65 (dst.dataPtr + 64) 8)
    (hDisjSL_SD : spansDisjoint src.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjSL_DD : spansDisjoint src.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hDisjDL_SD : spansDisjoint dst.lamportsPtr 8 (src.dataPtr + 64) 8)
    (hDisjDL_DD : spansDisjoint dst.lamportsPtr 8 (dst.dataPtr + 64) 8)
    (hOk : defaultCpiHandler mem inv = (0, mem')) :
    let amt := memReadU64 mem (inv.dataPtr + 1)
    cpiCalleeIsWritable mem inv 0 src = true ∧
    cpiCalleeIsWritable mem inv 2 dst = true ∧
    cpiCalleeIsSigner mem inv 3 auth = true ∧
    memEq32 mem src.ownerPtr inv.progKeyPtr = true ∧
    memEq32 mem dst.ownerPtr inv.progKeyPtr = true ∧
    src.dataLen = 165 ∧ dst.dataLen = 165 ∧
    (memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∨ memReadU32 mem (src.dataPtr + 72) = 1) ∧
    amt.toNat ≤ (memReadU64 mem (src.dataPtr + 64)).toNat ∧
    (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - amt ∧
    memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + amt ∧
    (∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
      ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) ∧
    (memReadU32 mem (src.dataPtr + 72) = 0 →
      memEq32 mem (src.dataPtr + 32) auth.keyPtr = true ∧
      ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
        ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
  have hBase := defaultCpiHandler_splTransferChecked_ok mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk
  have hGen  := defaultCpiHandler_splTransferChecked_general_frame mem mem' inv src mint dst auth rest hProg hLen hOp hInfos hOk hSrcDNW hDstDNW hSrcLNW hDstLNW
  rcases hBase with ⟨hW0, hW2, hS3, hSrcOwn, _, hDstOwn, hSrcSz, hDstSz, _, _, _, _, _, _, _, hAmtLe, _, hNonNatSpec⟩
  rcases hGen with ⟨_, hAuth, hGenFrame⟩
  have hNatSpec :
      (memReadU64 mem (dst.dataPtr + 64)).toNat + (memReadU64 mem (inv.dataPtr + 1)).toNat < 2 ^ 64 ∧
      memReadU64 mem' (src.dataPtr + 64) = memReadU64 mem (src.dataPtr + 64) - memReadU64 mem (inv.dataPtr + 1) ∧
      memReadU64 mem' (dst.dataPtr + 64) = memReadU64 mem (dst.dataPtr + 64) + memReadU64 mem (inv.dataPtr + 1) ∧
      (memReadU32 mem (src.dataPtr + 72) = 0 →
        ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 8 x → ¬ inSpan (dst.dataPtr + 64) 8 x →
          ¬ inSpan src.lamportsPtr 8 x → ¬ inSpan dst.lamportsPtr 8 x → mem' x = mem x) := by
    by_cases hNN : memReadU32 mem (src.dataPtr + 109) = 0
    · rcases hNonNatSpec hNotSelf hNN hDisjSD hSrcDNW hDstDNW with ⟨hOv, hS', hD', _⟩
      refine ⟨hOv, hS', hD', fun hDel0 => ?_⟩
      have hDelF := defaultCpiHandler_splTransferChecked_delZero_frame mem mem' inv src mint dst auth rest
        hProg hLen hOp hInfos hOk hDel0 hNN (by omega) hDstDNW
      exact fun x hx1 hx2 _ _ => hDelF.2 x hx1 hx2
    · have hNatT : (memReadU32 mem (src.dataPtr + 109) != 0) = true := bne_iff_ne.mpr hNN
      rcases hProg with ⟨hw0, hw1, hw2, hw3⟩
      have hNotSys : ((memReadU64 mem inv.progKeyPtr ||| memReadU64 mem (inv.progKeyPtr + 8) |||
          memReadU64 mem (inv.progKeyPtr + 16) ||| memReadU64 mem (inv.progKeyPtr + 24)) == 0) = false := by
        rw [hw0, hw1, hw2, hw3]; decide
      have hIsTok : (memReadU64 mem inv.progKeyPtr == 0x93a165d7e1f6dd06 &&
          memReadU64 mem (inv.progKeyPtr + 8) == 0xac79ebce46e1cbd9 &&
          memReadU64 mem (inv.progKeyPtr + 16) == 0x91375b5fed85b41c &&
          memReadU64 mem (inv.progKeyPtr + 24) == 0xa900ff7e85f58c3a) = true := by
        rw [hw0, hw1, hw2, hw3]; decide
      have hLen1 : ¬ (inv.dataLen < 1) := by
        intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen
        have : (1 : UInt64).toNat = 1 := rfl; have : (10 : UInt64).toNat = 10 := rfl; omega
      have hLen10 : ¬ (inv.dataLen < 10) := by
        intro hlt; have := UInt64.lt_iff_toNat_lt.mp hlt; have := UInt64.le_iff_toNat_le.mp hLen; omega
      unfold defaultCpiHandler at hOk
      simp only [hNotSys, hIsTok, hLen1, hLen10, hOp, hInfos, Bool.false_eq_true, ↓reduceIte,
        show ((12 : UInt8) == 3) = false by decide, show ((12 : UInt8) == 12) = true by decide] at hOk
      by_cases hMintBad : (!memEq32 mem mint.ownerPtr inv.progKeyPtr || !(mint.dataLen == 82) ||
          mem (mint.dataPtr + 45) != 1 || mem (mint.dataPtr + 44) != mem (inv.dataPtr + 9) ||
          !memEq32 mem src.dataPtr mint.keyPtr) = true
      · simp only [hMintBad, ↓reduceIte] at hOk; cases hOk
      · simp only [hMintBad, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hVABad : (!(cpiCalleeIsWritable mem inv 0 src && cpiCalleeIsWritable mem inv 2 dst &&
            cpiCalleeIsSigner mem inv 3 auth && memEq32 mem src.ownerPtr inv.progKeyPtr &&
            memEq32 mem dst.ownerPtr inv.progKeyPtr && (src.dataLen == 165) && (dst.dataLen == 165) &&
            (mem (src.dataPtr + 108) == 1) && (mem (dst.dataPtr + 108) == 1) &&
            memEq32 mem src.dataPtr dst.dataPtr)) = true
        · simp only [hVABad, ↓reduceIte] at hOk; cases hOk
        · simp only [hVABad, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hNatMis : ((memReadU32 mem (src.dataPtr + 109) != 0) != (memReadU32 mem (dst.dataPtr + 109) != 0)) = true
          · simp only [hNatMis, ↓reduceIte] at hOk; cases hOk
          · simp only [hNatMis, Bool.false_eq_true, ↓reduceIte] at hOk
            by_cases hNoAuth : (!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                !(!memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                  memReadU32 mem (src.dataPtr + 72) == 1 &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr &&
                  decide (memReadU64 mem (src.dataPtr + 121) ≥ memReadU64 mem (inv.dataPtr + 1)))) = true
            · simp only [hNoAuth, ↓reduceIte] at hOk; cases hOk
            · simp only [hNoAuth, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hLowBal : memReadU64 mem (src.dataPtr + 64) < memReadU64 mem (inv.dataPtr + 1)
              · simp only [hLowBal, ↓reduceIte] at hOk; cases hOk
              · simp only [hLowBal, hNotSelf, Bool.false_eq_true, ↓reduceIte] at hOk
                let amt := memReadU64 mem (inv.dataPtr + 1)
                let isDel := !memEq32 mem (src.dataPtr + 32) auth.keyPtr &&
                  (memReadU32 mem (src.dataPtr + 72) == 1) &&
                  memEq32 mem (src.dataPtr + 76) auth.keyPtr && decide (memReadU64 mem (src.dataPtr + 121) ≥ amt)
                let m0 := if isDel then
                    let newDel := memReadU64 mem (src.dataPtr + 121) - amt
                    let md := memWriteU64 mem (src.dataPtr + 121) newDel
                    if newDel == 0 then memZeroBytes md (src.dataPtr + 72) 36 else md
                  else mem
                let m1 := memWriteU64 m0 (src.dataPtr + 64) (memReadU64 mem (src.dataPtr + 64) - amt)
                let dstAmt := memReadU64 m1 (dst.dataPtr + 64)
                let m2 := memWriteU64 m1 (dst.dataPtr + 64) (dstAmt + amt)
                change (if dstAmt + amt < dstAmt then (1, mem)
                  else if (memReadU32 mem (src.dataPtr + 109) != 0) = true then
                    if (decide (memReadU64 m2 src.lamportsPtr < amt) ||
                        decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true then (1, mem)
                    else (0, memWriteU64 (memWriteU64 m2 src.lamportsPtr (memReadU64 m2 src.lamportsPtr - amt))
                      dst.lamportsPtr (memReadU64 m2 dst.lamportsPtr + amt))
                  else (0, m2)) = (0, mem') at hOk
                by_cases hOv : dstAmt + amt < dstAmt
                · simp -zeta only [hOv, ↓reduceIte] at hOk; cases hOk
                · simp -zeta only [hOv, hNatT, ↓reduceIte] at hOk
                  by_cases hLamBad : (decide (memReadU64 m2 src.lamportsPtr < amt) ||
                      decide (memReadU64 m2 dst.lamportsPtr + amt < memReadU64 m2 dst.lamportsPtr)) = true
                  · simp -zeta only [hLamBad, ↓reduceIte] at hOk; cases hOk
                  · simp -zeta only [hLamBad, Bool.false_eq_true, ↓reduceIte] at hOk
                    injection hOk with _ hm'; subst hm'
                    have h8 : (8 : UInt64).toNat = 8 := rfl; have h57 : (57 : UInt64).toNat = 57 := rfl
                    have h65 : (65 : UInt64).toNat = 65 := rfl
                    have h72Eq : src.dataPtr + 72 = src.dataPtr + 64 + 8 := by rw [u64_add_assoc]; rfl
                    have h121Eq : src.dataPtr + 121 = src.dataPtr + 64 + 57 := by rw [u64_add_assoc]; rfl
                    have h72NW : (src.dataPtr + 72).toNat + 36 ≤ 2 ^ 64 := by rw [h72Eq, u64_add_toNat_noWrap (by omega), h8]; omega
                    have h121NW : (src.dataPtr + 121).toNat + 8 ≤ 2 ^ 64 := by rw [h121Eq, u64_add_toNat_noWrap (by omega), h57]; omega
                    have hm0_out : ∀ x : UInt64, ¬ inSpan (src.dataPtr + 64) 65 x → m0 x = mem x := by
                      intro x hx; dsimp only [m0]; split
                      · have hx121 : ¬ inSpan (src.dataPtr + 121) 8 x := fun hin => hx <| by
                          unfold inSpan at hin ⊢; rw [h121Eq, u64_add_toNat_noWrap (by omega), h57] at hin; omega
                        have hx72 : ¬ inSpanNat (src.dataPtr + 72) 36 x := fun hin => hx <| by
                          unfold inSpanNat at hin; unfold inSpan; rw [h72Eq, u64_add_toNat_noWrap (by omega), h8] at hin; omega
                        split
                        · rw [memZeroBytes_outside _ _ x 36 h72NW hx72, memWriteU64_outside mem _ x _ h121NW hx121]
                        · exact memWriteU64_outside mem _ x _ h121NW hx121
                      · rfl
                    have hSubDisj : spansDisjoint (src.dataPtr + 64) 8 (dst.dataPtr + 64) 8 := by
                      unfold spansDisjoint at hDisjSD ⊢; have : (65 : UInt64).toNat = 65 := rfl
                      rcases hDisjSD with h1 | h2
                      · left; omega
                      · right; omega
                    have hDstEq : dstAmt = memReadU64 mem (dst.dataPtr + 64) := by
                      dsimp only [dstAmt, m1]
                      rw [memReadU64_writeU64_disjoint m0 (src.dataPtr + 64) (dst.dataPtr + 64) _ (by omega) hDstDNW hSubDisj]
                      exact readU64_eq_of_memEqRange (s1 := { SvmState.empty with mem := m0 })
                        (s2 := { SvmState.empty with mem := mem }) hDstDNW
                        (fun x hx => hm0_out x (not_inSpan_of_spansDisjoint hDisjSD hx))
                    have hNoOvNat : (memReadU64 mem (dst.dataPtr + 64)).toNat + amt.toNat < 2 ^ 64 := by
                      rw [hDstEq] at hOv; exact (u64_add_ge_self_iff _ _).mp (UInt64.not_lt.mp hOv)
                    refine ⟨hNoOvNat, ?_, ?_, fun hDel0 x hxS hxD hxSL hxDL => ?_⟩
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW (by omega) hDisjDL_SD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW (by omega) hDisjSL_SD,
                          memReadU64_writeU64_disjoint _ _ _ _ hDstDNW (by omega) (spansDisjoint_symm hSubDisj),
                          memReadU64_writeU64_same]
                    · rw [memReadU64_writeU64_disjoint _ _ _ _ hDstLNW hDstDNW hDisjDL_DD,
                          memReadU64_writeU64_disjoint _ _ _ _ hSrcLNW hDstDNW hDisjSL_DD,
                          memReadU64_writeU64_same, hDstEq]
                    · have hDelF : isDel = false := by
                        dsimp only [isDel]; rw [hDel0, show ((0 : UInt32) == 1) = false by decide]
                        simp only [Bool.and_false, Bool.false_and]
                      rw [memWriteU64_outside _ _ x _ hDstLNW hxDL,
                          memWriteU64_outside _ _ x _ hSrcLNW hxSL]
                      dsimp only [m2, m1]
                      rw [memWriteU64_outside _ _ x _ hDstDNW hxD,
                          memWriteU64_outside _ _ x _ (by omega) hxS]
                      dsimp only [m0]; rw [hDelF]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hW0, hW2, hS3, hSrcOwn, hDstOwn, hSrcSz, hDstSz, hAuth, hAmtLe,
    hNatSpec.1, hNatSpec.2.1, hNatSpec.2.2.1, hGenFrame, fun hDel0 => ?_⟩
  have hOwnT : memEq32 mem (src.dataPtr + 32) auth.keyPtr = true := by
    rcases hAuth with ho | hd
    · exact ho
    · rw [hDel0] at hd; exact absurd hd (by decide)
  exact ⟨hOwnT, hNatSpec.2.2.2 hDel0⟩

private theorem writeMeta_slot {m : Ptr} {acc : AccountView} {w sg : UInt8} {s s' : SvmState}
    (h : CPI.writeMeta m acc w sg s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeMeta storeU64 storeU8 rawStoreU64 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeAccountInfo_slot {p : Ptr} {acc : AccountView} {s s' : SvmState}
    (h : CPI.writeAccountInfo p acc s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeAccountInfo AccountView.dataLen storeU64 storeU8 rawStoreU64 rawStoreU8 rawLoadU64 rawLoadU8 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem writeInstruction_slot {ix pk mp nm dp dl : UInt64} {s s' : SvmState}
    (h : CPI.writeInstruction ix pk mp nm dp dl s = .ok () s') : s'.slot = s.slot := by
  unfold CPI.writeInstruction storeU64 rawStoreU64 at h
  simp only [Bind.bind, SolanaM.bind] at h; cases h; rfl

private theorem w64_meta {s s' : SvmState} {p v : UInt64} (h : s' = s.writeU64 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w32_meta {s s' : SvmState} {p : UInt64} {v : UInt32} (h : s' = s.writeU32 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w8_meta {s s' : SvmState} {p : UInt64} {v : UInt8} (h : s' = s.writeU8 p v) :
    s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  subst h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem w64_mem_out {s s' : SvmState} {p v : UInt64} (x : UInt64) (h : s' = s.writeU64 p v)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
    s'.mem x = s.mem x := by
  subst h; exact mem_writeU64_outside_span s p x v hp (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem w32_mem_out {s s' : SvmState} {p : UInt64} {v : UInt32} (x : UInt64) (h : s' = s.writeU32 p v)
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hx : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) :
    s'.mem x = s.mem x := by
  subst h; exact mem_writeU32_outside s p x v hp (by unfold inSpan; have : (4 : UInt64).toNat = 4 := rfl; omega)

private theorem w8_mem_out {s s' : SvmState} {p : UInt64} {v : UInt8} (x : UInt64) (h : s' = s.writeU8 p v)
    (hx : x.toNat ≠ p.toNat) : s'.mem x = s.mem x := by
  subst h; exact mem_writeU8_ne s p x v (fun heq => hx (congrArg UInt64.toNat heq))

private theorem w64_mem_out_off {s s' : SvmState} {base c v : UInt64} {len : Nat}
    (x : UInt64) (h : s' = s.writeU64 (base + c) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c.toNat + 8 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c).toNat = base.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact w64_mem_out x h (by omega) (by omega)

private theorem w64_mem_out_off2 {s s' : SvmState} {base c1 c2 v : UInt64} {len : Nat}
    (x : UInt64) (h : s' = s.writeU64 (base + c1 + c2) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c1.toNat + c2.toNat + 8 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c1).toNat = base.toNat + c1.toNat := u64_add_toNat_noWrap (by omega)
  have h2 : (base + c1 + c2).toNat = base.toNat + c1.toNat + c2.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h1]
  exact w64_mem_out x h (by omega) (by omega)

private theorem w32_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt32} {len : Nat}
    (x : UInt64) (h : s' = s.writeU32 (base + c) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c.toNat + 4 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c).toNat = base.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact w32_mem_out x h (by omega) (by omega)

private theorem w32_mem_out_off2 {s s' : SvmState} {base c1 c2 : UInt64} {v : UInt32} {len : Nat}
    (x : UInt64) (h : s' = s.writeU32 (base + c1 + c2) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c1.toNat + c2.toNat + 4 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c1).toNat = base.toNat + c1.toNat := u64_add_toNat_noWrap (by omega)
  have h2 : (base + c1 + c2).toNat = base.toNat + c1.toNat + c2.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h1]
  exact w32_mem_out x h (by omega) (by omega)

private theorem w8_mem_out_off {s s' : SvmState} {base c : UInt64} {v : UInt8} {len : Nat}
    (x : UInt64) (h : s' = s.writeU8 (base + c) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c.toNat + 1 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c).toNat = base.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact w8_mem_out x h (by omega)

private theorem w8_mem_out_off2 {s s' : SvmState} {base c1 c2 : UInt64} {v : UInt8} {len : Nat}
    (x : UInt64) (h : s' = s.writeU8 (base + c1 + c2) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c1.toNat + c2.toNat + 1 ≤ len)
    (hx : x.toNat < base.toNat ∨ base.toNat + len ≤ x.toNat) : s'.mem x = s.mem x := by
  have h1 : (base + c1).toNat = base.toNat + c1.toNat := u64_add_toNat_noWrap (by omega)
  have h2 : (base + c1 + c2).toNat = base.toNat + c1.toNat + c2.toNat := by
    rw [u64_add_toNat_noWrap (by omega), h1]
  exact w8_mem_out x h (by omega)

private theorem w64_rd_disj {s s' : SvmState} {p q v : UInt64} (h : s' = s.writeU64 p v)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    s'.readU64 q = s.readU64 q := by
  subst h; exact readU64_writeU64_disjoint_span s p q v hp hq (by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; exact hd)

private theorem w64_rd_same {s s' : SvmState} {p v : UInt64} (h : s' = s.writeU64 p v) :
    s'.readU64 p = v := by
  subst h; exact SvmState.readU64_writeU64_same s p v

private theorem w64_rd_off_disj {s s' : SvmState} {base c v q : UInt64} {len : Nat}
    (h : s' = s.writeU64 (base + c) v)
    (hLen : base.toNat + len ≤ 2 ^ 64) (hc : c.toNat + 8 ≤ len)
    (hqNW : q.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ base.toNat + c.toNat ∨ base.toNat + c.toNat + 8 ≤ q.toNat) :
    s'.readU64 q = s.readU64 q := by
  have h1 : (base + c).toNat = base.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
  exact w64_rd_disj h (by omega) hqNW (by omega)

private theorem not_inSpanNat_of_bounds {p x : UInt64} {n lo hi : Nat}
    (h1 : lo ≤ p.toNat) (h2 : p.toNat + n ≤ hi) (hx : x.toNat < lo ∨ hi ≤ x.toNat) :
    ¬ inSpanNat p n x := by
  intro hin
  rcases hx with hlt | hle
  · exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le hlt h1) hin.1
  · exact Nat.not_lt_of_le (Nat.le_trans h2 hle) hin.2

/-- Shared inner body of `CPI.tokenTransferChecked` & `CPI.tokenTransferCheckedSigned`. -/
private def cpiExecTransferCheckedCopy (tokProg : AccountView) (accs4Ptr : Ptr)
    (amount : UInt64) (decimals : UInt8) (signersPtr : Ptr) : SolanaM Unit := do
  let source    ← loadU64 accs4Ptr 0
  let mint      ← loadU64 accs4Ptr 8
  let dest      ← loadU64 accs4Ptr 16
  let authority ← loadU64 accs4Ptr 24
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  CPI.writeMeta metas        source    1 0
  CPI.writeMeta (metas + 16) mint      0 0
  CPI.writeMeta (metas + 32) dest      1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos         source
  CPI.writeAccountInfo (infos + 56)  mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10
  let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signersPtr signersLen
  SolanaM.require (rc == 0) rc

private theorem tokenTransferChecked_eq_copy
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) :
    CPI.tokenTransferChecked tokProg src mint dst auth amt dec =
    (do
      let accs4 ← stackAlloc 32
      storeU64 accs4 0  src
      storeU64 accs4 8  mint
      storeU64 accs4 16 dst
      storeU64 accs4 24 auth
      cpiExecTransferCheckedCopy tokProg accs4 amt dec 0) := rfl

private theorem tokenTransferCheckedSigned_eq_copy
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
    (do
      let sbuf ← stackAlloc 104
      storeU64 sbuf 0  src
      storeU64 sbuf 8  mint
      storeU64 sbuf 16 dst
      storeU64 sbuf 24 pda
      let seedBuf    := sbuf + 32
      let seedsArr   := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      cpiExecTransferCheckedCopy tokProg sbuf amt dec signersArr) := rfl

private theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun x => f x >>= g) := by
  funext s; simp only [Bind.bind, SolanaM.bind]; cases m s <;> rfl

/-- First half of `cpiExecTransferCheckedCopy` setup: data + 4 metas (`d1..m4`). -/
private theorem cpiExecTransferCheckedCopy_prep1
    (src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8)
    (buf : UInt64) (s0 sAcc m4 : SvmState)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hCpi : sAcc.cpiHandler = defaultCpiHandler)
    (hCaller : sAcc.callerProgramId = s0.callerProgramId)
    (hSlot : sAcc.slot = s0.slot)
    (hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s0.mem x)
    (hPrep1 : (do
      let metas := buf + 40
      let data  := buf + 328
      storeU8  data 0 12
      storeU64 data 1 amt
      storeU8  data 9 dec
      CPI.writeMeta metas        src  1 0
      CPI.writeMeta (metas + 16) mint 0 0
      CPI.writeMeta (metas + 32) dst  1 0
      CPI.writeMeta (metas + 48) auth 0 1) { sAcc with stackSp := buf } = .ok () m4) :
    m4.stackSp = buf ∧ m4.cpiHandler = defaultCpiHandler ∧
    m4.callerProgramId = s0.callerProgramId ∧ m4.slot = s0.slot ∧
    (∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat → m4.mem x = sAcc.mem x) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m4.mem x = s0.mem x) ∧
    m4.mem (buf + 328) = 12 ∧
    m4.readU64 (buf + 328 + 1) = amt := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hNW344 : buf.toNat + 344 ≤ 2 ^ 64 := Nat.le_trans hBufHi (Nat.le_of_lt hHiLt264)
  have hOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hPrep1 with ⟨⟨⟩, d1, hd1, k2⟩; rw [storeU8_ok_iff] at hd1; clear hPrep1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, d2, hd2, k3⟩; rw [storeU64_ok_iff] at hd2; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, d3, hd3, k4⟩; rw [storeU8_ok_iff] at hd3; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, m1, hm1, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, m2, hm2, k6⟩; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, m3, hm3, hm4⟩; clear k6
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hOff 40 (by decide)
  have hB56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [u64_add_assoc]; exact hOff 56 (by decide)
  have hB72 : (buf + 40 + 32).toNat = buf.toNat + 72 := by rw [u64_add_assoc]; exact hOff 72 (by decide)
  have hB88 : (buf + 40 + 48).toNat = buf.toNat + 88 := by rw [u64_add_assoc]; exact hOff 88 (by decide)
  have hB328 : (buf + 328).toNat = buf.toNat + 328 := hOff 328 (by decide)
  have hB329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_assoc]; exact hOff 329 (by decide)
  have hB337 : (buf + 328 + 9).toNat = buf.toNat + 337 := by rw [u64_add_assoc]; exact hOff 337 (by decide)
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm2
  have wm3 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm3
  have wm4 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm4
  have hOutSpan : ∀ (p : UInt64) (n k1 k2 : Nat), p.toNat = buf.toNat + k1 → k1 + n ≤ k2 →
      ∀ x : UInt64, x.toNat < buf.toNat + k1 ∨ buf.toNat + k2 ≤ x.toNat → ¬ inSpanNat p n x :=
    fun p n k1 k2 hp hle x hx =>
      not_inSpanNat_of_bounds (lo := buf.toNat + k1) (hi := buf.toNat + k2)
        (by rw [hp]; exact Nat.le_refl _) (by rw [hp]; omega) hx
  have hOutBuf : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat → m4.mem x = sAcc.mem x := fun x hx => by
    have hOut0 : ∀ (p : UInt64) (k : Nat), p.toNat = buf.toNat + k → k + 10 ≤ 344 → ¬ inSpanNat p 10 x :=
      fun p k hp hle => not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 344)
        (by rw [hp]; exact Nat.le_add_right _ _) (by rw [hp]; omega) hx
    rw [wm4.2.2.2.2.2.2.2 x (hOut0 _ 88 hB88 (by decide)),
        wm3.2.2.2.2.2.2.2 x (hOut0 _ 72 hB72 (by decide)),
        wm2.2.2.2.2.2.2.2 x (hOut0 _ 56 hB56 (by decide)),
        wm1.2.2.2.2.2.2.2 x (hOut0 _ 40 hB40 (by decide)),
        w8_mem_out_off2 x hd3 hNW344 (by decide) hx,
        w64_mem_out_off2 x hd2 hNW344 (by decide) hx,
        w8_mem_out_off2 x hd1 hNW344 (by decide) hx]
  have hM4D3 : ∀ x : UInt64, buf.toNat + 328 ≤ x.toNat → m4.mem x = d3.mem x := fun x hx => by
    rw [wm4.2.2.2.2.2.2.2 x (hOutSpan _ 10 88 104 hB88 (by decide) x (Or.inr (by omega))),
        wm3.2.2.2.2.2.2.2 x (hOutSpan _ 10 72 88 hB72 (by decide) x (Or.inr (by omega))),
        wm2.2.2.2.2.2.2.2 x (hOutSpan _ 10 56 72 hB56 (by decide) x (Or.inr (by omega))),
        wm1.2.2.2.2.2.2.2 x (hOutSpan _ 10 40 56 hB40 (by decide) x (Or.inr (by omega)))]
  refine ⟨by rw [wm4.1, wm3.1, wm2.1, wm1.1, (w8_meta hd3).1, (w64_meta hd2).1, (w8_meta hd1).1],
    by rw [wm4.2.1, wm3.2.1, wm2.2.1, wm1.2.1, (w8_meta hd3).2.1, (w64_meta hd2).2.1, (w8_meta hd1).2.1]; exact hCpi,
    by rw [wm4.2.2.1, wm3.2.2.1, wm2.2.2.1, wm1.2.2.1, (w8_meta hd3).2.2.1, (w64_meta hd2).2.2.1, (w8_meta hd1).2.2.1]; exact hCaller,
    by rw [writeMeta_slot hm4, writeMeta_slot hm3, writeMeta_slot hm2, writeMeta_slot hm1,
           (w8_meta hd3).2.2.2, (w64_meta hd2).2.2.2, (w8_meta hd1).2.2.2]; exact hSlot,
    hOutBuf,
    fun x hx => (hOutBuf x (Or.inr (Nat.le_trans hBufHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hHiLtAcc hx))))).trans (hMemOut x hx),
    by rw [hM4D3 _ (by rw [hB328]; exact Nat.le_refl _),
           w8_mem_out _ hd3 (by rw [hB328, hB337]; omega),
           w64_mem_out _ hd2 (by rw [hB329]; omega) (Or.inl (by rw [hB328, hB329]; omega)),
           hd1, u64_add_0, mem_writeU8_same],
    by rw [readU64_eq_of_mem_agree (s2 := d2) (by rw [hB329]; omega) (fun x hx => by
             rw [hM4D3 x (by unfold inSpanNat at hx; rw [hB329] at hx; omega),
                 w8_mem_out x hd3 (by unfold inSpanNat at hx; rw [hB329] at hx; rw [hB337]; omega)]),
           w64_rd_same hd2]⟩

/-- Setup half of `cpiExecTransferCheckedCopy`: instruction/metas/infos serialization. -/
private theorem cpiExecTransferCheckedCopy_prep
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8)
    (buf : UInt64) (s0 sAcc sMid : SvmState)
    (hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat)
    (hCpi : sAcc.cpiHandler = defaultCpiHandler)
    (hCaller : sAcc.callerProgramId = s0.callerProgramId)
    (hSlot : sAcc.slot = s0.slot)
    (hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s0.mem x)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hPrep : (do
      let metas := buf + 40
      let infos := buf + 104
      let data  := buf + 328
      storeU8  data 0 12
      storeU64 data 1 amt
      storeU8  data 9 dec
      CPI.writeMeta metas        src  1 0
      CPI.writeMeta (metas + 16) mint 0 0
      CPI.writeMeta (metas + 32) dst  1 0
      CPI.writeMeta (metas + 48) auth 0 1
      CPI.writeAccountInfo infos         src
      CPI.writeAccountInfo (infos + 56)  mint
      CPI.writeAccountInfo (infos + 112) dst
      CPI.writeAccountInfo (infos + 168) auth
      CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10)
      { sAcc with stackSp := buf } = .ok () sMid) :
    sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
    sMid.callerProgramId = s0.callerProgramId ∧ sMid.slot = s0.slot ∧
    (∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat → sMid.mem x = sAcc.mem x) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s0.mem x) ∧
    memReadU64 sMid.mem buf = AccountView.keyPtr tokProg ∧
    memReadU64 sMid.mem (buf + 24) = buf + 328 ∧
    memReadU64 sMid.mem (buf + 32) = 10 ∧
    sMid.mem (buf + 328) = 12 ∧
    memReadU64 sMid.mem (buf + 328 + 1) = amt ∧
    memReadU64 sMid.mem (buf + 104) = AccountView.keyPtr src ∧
    memReadU64 sMid.mem (buf + 104 + 8) = src + ABI.accLamportsOffset ∧
    memReadU64 sMid.mem (buf + 104 + 16) = s0.readU64 (src + ABI.accDataLenOffset) ∧
    memReadU64 sMid.mem (buf + 104 + 24) = AccountView.dataPtr src ∧
    memReadU64 sMid.mem (buf + 104 + 32) = AccountView.ownerPtr src ∧
    memReadU64 sMid.mem (buf + 104 + 112) = AccountView.keyPtr dst ∧
    memReadU64 sMid.mem (buf + 104 + 112 + 8) = dst + ABI.accLamportsOffset ∧
    memReadU64 sMid.mem (buf + 104 + 112 + 16) = s0.readU64 (dst + ABI.accDataLenOffset) ∧
    memReadU64 sMid.mem (buf + 104 + 112 + 24) = AccountView.dataPtr dst ∧
    memReadU64 sMid.mem (buf + 104 + 112 + 32) = AccountView.ownerPtr dst ∧
    memReadU64 sMid.mem (buf + 104 + 168) = AccountView.keyPtr auth ∧
    (sMid.mem (buf + 104 + 168 + 48) != 0) = (s0.mem (auth + ABI.accIsSignerOffset) != 0) ∧
    (sMid.mem (buf + 104 + 49) != 0) = (s0.mem (src + ABI.accIsWritableOffset) != 0) ∧
    (sMid.mem (buf + 104 + 112 + 49) != 0) = (s0.mem (dst + ABI.accIsWritableOffset) != 0) := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hNW344 : buf.toNat + 344 ≤ 2 ^ 64 := Nat.le_trans hBufHi (Nat.le_of_lt hHiLt264)
  have hOff : ∀ c : UInt64, c.toNat ≤ 344 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hSplit : ((do
      let metas := buf + 40
      let infos := buf + 104
      let data  := buf + 328
      storeU8  data 0 12
      storeU64 data 1 amt
      storeU8  data 9 dec
      CPI.writeMeta metas        src  1 0
      CPI.writeMeta (metas + 16) mint 0 0
      CPI.writeMeta (metas + 32) dst  1 0
      CPI.writeMeta (metas + 48) auth 0 1
      CPI.writeAccountInfo infos         src
      CPI.writeAccountInfo (infos + 56)  mint
      CPI.writeAccountInfo (infos + 112) dst
      CPI.writeAccountInfo (infos + 168) auth
      CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10) : SolanaM Unit) =
      ((do
        let metas := buf + 40
        let data  := buf + 328
        storeU8  data 0 12
        storeU64 data 1 amt
        storeU8  data 9 dec
        CPI.writeMeta metas        src  1 0
        CPI.writeMeta (metas + 16) mint 0 0
        CPI.writeMeta (metas + 32) dst  1 0
        CPI.writeMeta (metas + 48) auth 0 1) >>= fun _ =>
        do
          CPI.writeAccountInfo (buf + 104)         src
          CPI.writeAccountInfo (buf + 104 + 56)    mint
          CPI.writeAccountInfo (buf + 104 + 112)   dst
          CPI.writeAccountInfo (buf + 104 + 168)   auth
          CPI.writeInstruction buf (AccountView.keyPtr tokProg) (buf + 40) 4 (buf + 328) 10) := by
    simp only [solanaM_bind_assoc]
  rw [hSplit] at hPrep
  rcases (bind_ok_iff _ _ _ _ _).mp hPrep with ⟨⟨⟩, m4, hm4, k8⟩; clear hPrep
  rcases cpiExecTransferCheckedCopy_prep1 src mint dst auth amt dec buf s0 sAcc m4
      hBufHi hCpi hCaller hSlot hMemOut hm4 with
    ⟨hmSp, hmCpi, hmCaller, hmSlot, hmOutBuf, hmOutAcc, hmOp, hmAmt⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨⟨⟩, a1, ha1, k9⟩; clear k8
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨⟨⟩, a2, ha2, k10⟩; clear k9
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨⟨⟩, a3, ha3, k11⟩; clear k10
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨⟨⟩, a4, ha4, hix⟩; clear k11
  have hB104 : (buf + 104).toNat = buf.toNat + 104 := hOff 104 (by decide)
  have hB160 : (buf + 104 + 56).toNat = buf.toNat + 160 := by rw [u64_add_assoc]; exact hOff 160 (by decide)
  have hB216 : (buf + 104 + 112).toNat = buf.toNat + 216 := by rw [u64_add_assoc]; exact hOff 216 (by decide)
  have hB272 : (buf + 104 + 168).toNat = buf.toNat + 272 := by rw [u64_add_assoc]; exact hOff 272 (by decide)
  have hB328 : (buf + 328).toNat = buf.toNat + 328 := hOff 328 (by decide)
  have hB329 : (buf + 328 + 1).toNat = buf.toNat + 329 := by rw [u64_add_assoc]; exact hOff 329 (by decide)
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2
  have wa3 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha3
  have wa4 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha4
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hOutSpan : ∀ (p : UInt64) (n k1 k2 : Nat), p.toNat = buf.toNat + k1 → k1 + n ≤ k2 →
      ∀ x : UInt64, x.toNat < buf.toNat + k1 ∨ buf.toNat + k2 ≤ x.toNat → ¬ inSpanNat p n x :=
    fun p n k1 k2 hp hle x hx =>
      not_inSpanNat_of_bounds (lo := buf.toNat + k1) (hi := buf.toNat + k2)
        (by rw [hp]; exact Nat.le_refl _) (by rw [hp]; omega) hx
  have hOut0 : ∀ (p : UInt64) (n k : Nat), p.toNat = buf.toNat + k → k + n ≤ 344 →
      ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat → ¬ inSpanNat p n x :=
    fun p n k hp hle x hx =>
      not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 344)
        (by rw [hp]; exact Nat.le_add_right _ _) (by rw [hp]; omega) hx
  have hMidOutBuf : ∀ x : UInt64, x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat → sMid.mem x = sAcc.mem x := fun x hx => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) hx),
        wa4.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 272 hB272 (by decide) x hx),
        wa3.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 216 hB216 (by decide) x hx),
        wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 160 hB160 (by decide) x hx),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 104 hB104 (by decide) x hx),
        hmOutBuf x hx]
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s0.mem x :=
    fun x hx => (hMidOutBuf x (Or.inr (Nat.le_trans hBufHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hHiLtAcc hx))))).trans (hMemOut x hx)
  have hMid_a1 : ∀ x : UInt64, buf.toNat + 104 ≤ x.toNat → x.toNat < buf.toNat + 155 → sMid.mem x = a1.mem x := fun x h1 h2 => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 40) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega))),
        wa4.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 272 323 hB272 (by decide) x (Or.inl (by omega))),
        wa3.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 216 267 hB216 (by decide) x (Or.inl (by omega))),
        wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 160 211 hB160 (by decide) x (Or.inl (by omega)))]
  have hMid_a3 : ∀ x : UInt64, buf.toNat + 216 ≤ x.toNat → x.toNat < buf.toNat + 267 → sMid.mem x = a3.mem x := fun x h1 h2 => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 40) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega))),
        wa4.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 272 323 hB272 (by decide) x (Or.inl (by omega)))]
  have hMid_a4 : ∀ x : UInt64, buf.toNat + 272 ≤ x.toNat → x.toNat < buf.toNat + 323 → sMid.mem x = a4.mem x := fun x h1 _ => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 40) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (by omega)))]
  have hMid_m4 : ∀ x : UInt64, buf.toNat + 328 ≤ x.toNat → sMid.mem x = m4.mem x := fun x h1 => by
    have hGe : ∀ k : Nat, k ≤ 328 → buf.toNat + k ≤ x.toNat := fun k hk => Nat.le_trans (Nat.add_le_add_left hk _) h1
    rw [wix.2.2.2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := buf.toNat) (hi := buf.toNat + 40) (Nat.le_refl _) (Nat.le_refl _) (Or.inr (hGe 40 (by decide)))),
        wa4.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 272 323 hB272 (by decide) x (Or.inr (hGe 323 (by decide)))),
        wa3.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 216 267 hB216 (by decide) x (Or.inr (hGe 267 (by decide)))),
        wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 160 211 hB160 (by decide) x (Or.inr (hGe 211 (by decide)))),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOutSpan _ 51 104 155 hB104 (by decide) x (Or.inr (hGe 155 (by decide))))]
  have hAccAgree_a2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a2.mem x = s0.mem x := fun x hx => by
    have hOutX : x.toNat < buf.toNat ∨ buf.toNat + 344 ≤ x.toNat :=
      Or.inr (Nat.le_trans hBufHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hHiLtAcc hx)))
    rw [wa2.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 160 hB160 (by decide) x hOutX),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 104 hB104 (by decide) x hOutX)]
    exact hmOutAcc x hx
  have hAccAgree_a3 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a3.mem x = s0.mem x := fun x hx =>
    (wa3.2.2.2.2.2.2.2.2.2.2.2 x (hOut0 _ 51 216 hB216 (by decide) x
      (Or.inr (Nat.le_trans hBufHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hHiLtAcc hx)))))).trans (hAccAgree_a2 x hx)
  have hRdMid : ∀ (st : SvmState) (lo hi : Nat) (hEq : ∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → sMid.mem x = st.mem x)
      (p c : UInt64) (hp1 : lo ≤ p.toNat) (hp2 : p.toNat + 56 ≤ hi + 5) (hc : c.toNat + 8 ≤ 51) (hpNW : p.toNat + 56 ≤ 2 ^ 64),
      memReadU64 sMid.mem (p + c) = st.readU64 (p + c) := by
    intro st lo hi hEq p c hp1 hp2 hc hpNW
    have hpc : (p + c).toNat = p.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hEq x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega)
  have hRdMid0 : ∀ (st : SvmState) (lo hi : Nat) (hEq : ∀ x : UInt64, lo ≤ x.toNat → x.toNat < hi → sMid.mem x = st.mem x)
      (p : UInt64) (hp1 : lo ≤ p.toNat) (hp2 : p.toNat + 8 ≤ hi) (hpNW : p.toNat + 8 ≤ 2 ^ 64),
      memReadU64 sMid.mem p = st.readU64 p := fun st lo hi hEq p hp1 hp2 hpNW => by
    rw [memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree hpNW fun x hx => hEq x (by unfold inSpanNat at hx; omega) (by unfold inSpanNat at hx; omega)
  have hRdA1 : ∀ (c : UInt64), c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 104 + c) = a1.readU64 (buf + 104 + c) := fun c hc =>
    hRdMid a1 (buf.toNat + 104) (buf.toNat + 155) hMid_a1 (buf + 104) c
      (by rw [hB104]; exact Nat.le_refl _) (by rw [hB104]; exact Nat.le_refl _) hc
      (by rw [hB104]; exact Nat.le_trans (show buf.toNat + 104 + 56 ≤ buf.toNat + 344 by omega) hNW344)
  have hRdA3 : ∀ (c : UInt64), c.toNat + 8 ≤ 51 → memReadU64 sMid.mem (buf + 104 + 112 + c) = a3.readU64 (buf + 104 + 112 + c) := fun c hc =>
    hRdMid a3 (buf.toNat + 216) (buf.toNat + 267) hMid_a3 (buf + 104 + 112) c
      (by rw [hB216]; exact Nat.le_refl _) (by rw [hB216]; exact Nat.le_refl _) hc
      (by rw [hB216]; exact Nat.le_trans (show buf.toNat + 216 + 56 ≤ buf.toNat + 344 by omega) hNW344)
  have hDL_src : m4.readU64 (src + ABI.accDataLenOffset) = s0.readU64 (src + ABI.accDataLenOffset) := by
    have h80 : (src + ABI.accDataLenOffset).toNat = src.toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hmOutAcc x (by unfold inSpanNat at hx; omega)
  have hDL_dst : a2.readU64 (dst + ABI.accDataLenOffset) = s0.readU64 (dst + ABI.accDataLenOffset) := by
    have h80 : (dst + ABI.accDataLenOffset).toNat = dst.toNat + 80 :=
      u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hAccAgree_a2 x (by unfold inSpanNat at hx; omega)
  have hSig_auth : a3.mem (auth + ABI.accIsSignerOffset) = s0.mem (auth + ABI.accIsSignerOffset) :=
    hAccAgree_a3 _ (by rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; omega)
  have hWrt_src : m4.mem (src + ABI.accIsWritableOffset) = s0.mem (src + ABI.accIsWritableOffset) :=
    hmOutAcc _ (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega)
  have hWrt_dst : a2.mem (dst + ABI.accIsWritableOffset) = s0.mem (dst + ABI.accIsWritableOffset) :=
    hAccAgree_a2 _ (by rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; omega)
  have h104_49 : (buf + 104 + 49).toNat = buf.toNat + 153 := by
    rw [u64_add_toNat_noWrap (by rw [hB104]; have : (49 : UInt64).toNat = 49 := rfl; omega), hB104]; rfl
  have h216_49 : (buf + 104 + 112 + 49).toNat = buf.toNat + 265 := by
    rw [u64_add_toNat_noWrap (by rw [hB216]; have : (49 : UInt64).toNat = 49 := rfl; omega), hB216]; rfl
  have h272_48 : (buf + 104 + 168 + 48).toNat = buf.toNat + 320 := by
    rw [u64_add_toNat_noWrap (by rw [hB272]; have : (48 : UInt64).toNat = 48 := rfl; omega), hB272]; rfl
  refine ⟨by rw [wix.1, wa4.1, wa3.1, wa2.1, wa1.1, hmSp],
    by rw [wix.2.1, wa4.2.1, wa3.2.1, wa2.2.1, wa1.2.1, hmCpi],
    by rw [wix.2.2.1, wa4.2.2.1, wa3.2.2.1, wa2.2.2.1, wa1.2.2.1, hmCaller],
    by rw [writeInstruction_slot hix, writeAccountInfo_slot ha4, writeAccountInfo_slot ha3,
           writeAccountInfo_slot ha2, writeAccountInfo_slot ha1, hmSlot],
    hMidOutBuf, hMidOutAcc,
    by rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1,
    by rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1,
    by rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1,
    by rw [hMid_m4 _ (by rw [hB328]; exact Nat.le_refl _), hmOp],
    by rw [memReadU64_eq_readU64,
           readU64_eq_of_mem_agree (s2 := m4) (by rw [hB329]; omega) (fun x hx =>
             hMid_m4 x (by unfold inSpanNat at hx; rw [hB329] at hx; omega)),
           hmAmt],
    by rw [hRdMid0 a1 _ _ hMid_a1 _ (by rw [hB104]; exact Nat.le_refl _) (by rw [hB104]; omega) (by rw [hB104]; omega), wa1.2.2.2.2.1],
    by rw [hRdA1 8 (by decide), wa1.2.2.2.2.2.1],
    by rw [hRdA1 16 (by decide), wa1.2.2.2.2.2.2.1, hDL_src],
    by rw [hRdA1 24 (by decide), wa1.2.2.2.2.2.2.2.1],
    by rw [hRdA1 32 (by decide), wa1.2.2.2.2.2.2.2.2.1],
    by rw [hRdMid0 a3 _ _ hMid_a3 _ (by rw [hB216]; exact Nat.le_refl _) (by rw [hB216]; omega) (by rw [hB216]; omega), wa3.2.2.2.2.1],
    by rw [hRdA3 8 (by decide), wa3.2.2.2.2.2.1],
    by rw [hRdA3 16 (by decide), wa3.2.2.2.2.2.2.1, hDL_dst],
    by rw [hRdA3 24 (by decide), wa3.2.2.2.2.2.2.2.1],
    by rw [hRdA3 32 (by decide), wa3.2.2.2.2.2.2.2.2.1],
    by rw [hRdMid0 a4 _ _ hMid_a4 _ (by rw [hB272]; exact Nat.le_refl _) (by rw [hB272]; omega) (by rw [hB272]; omega), wa4.2.2.2.2.1],
    by rw [hMid_a4 _ (by rw [h272_48]; omega) (by rw [h272_48]; omega), wa4.2.2.2.2.2.2.2.2.2.1, hSig_auth],
    by rw [hMid_a1 _ (by rw [h104_49]; omega) (by rw [h104_49]; omega), wa1.2.2.2.2.2.2.2.2.2.2.1, hWrt_src],
    by rw [hMid_a3 _ (by rw [h216_49]; omega) (by rw [h216_49]; omega), wa3.2.2.2.2.2.2.2.2.2.2.1, hWrt_dst]⟩

/-- Unified `defaultCpiHandler` spec for `cpiExecTransferCheckedCopy` (handles BOTH unsigned
    `tokenTransferChecked` AND 3-seed PDA-signed `tokenTransferCheckedSigned`, BOTH non-native
    AND native wSOL!). -/
private theorem cpiExecTransferCheckedCopy_ok {PdaAuth : Prop}
    (tokProg src mint dst auth : AccountView) (accs4Ptr amt signersPtr : UInt64) (dec : UInt8)
    (s0 sAcc s' : SvmState)
    (hSpLo : 344 ≤ sAcc.stackSp.toNat) (hSpHi : sAcc.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : sAcc.cpiHandler = defaultCpiHandler)
    (hCaller : sAcc.callerProgramId = s0.callerProgramId)
    (hSlot : sAcc.slot = s0.slot)
    (hR0 : sAcc.readU64 (accs4Ptr + 0) = src) (hR8 : sAcc.readU64 (accs4Ptr + 8) = mint)
    (hR16 : sAcc.readU64 (accs4Ptr + 16) = dst) (hR24 : sAcc.readU64 (accs4Ptr + 24) = auth)
    (hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s0.mem x)
    (hTok : accKey s0 tokProg = splTokenProgId)
    (hSrcNeDst : accKey s0 src ≠ accKey s0 dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hDecodeSeeds : ∀ memM : UInt64 → UInt8,
      (∀ x : UInt64, sAcc.stackSp.toNat ≤ x.toNat → memM x = sAcc.mem x) →
      signersPtr ≠ 0 →
      cpiSignedBySeeds memM s0.callerProgramId (AccountView.keyPtr auth) signersPtr 1 = true →
      PdaAuth)
    (hOk : cpiExecTransferCheckedCopy tokProg accs4Ptr amt dec signersPtr sAcc = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s0.callerProgramId ∧ s'.slot = s0.slot ∧
    StackStep sAcc s' 344 ∧
    accOwner s0 src = splTokenProgId ∧ accOwner s0 dst = splTokenProgId ∧
    s0.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s0.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s0.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s0.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s0.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∨ PdaAuth) ∧
    (readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∨
      s0.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s0.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s0.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s0.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s0.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s0.mem x) ∧
    (s0.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s0.mem x) := by
  have hAlign344 : ((344 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 344 := by decide
  have hSplit : cpiExecTransferCheckedCopy tokProg accs4Ptr amt dec signersPtr =
      (do
        let source ← loadU64 accs4Ptr 0
        let mint ← loadU64 accs4Ptr 8
        let dest ← loadU64 accs4Ptr 16
        let authority ← loadU64 accs4Ptr 24
        let buf ← stackAlloc 344
        (do
          let metas := buf + 40
          let infos := buf + 104
          let data  := buf + 328
          storeU8  data 0 12
          storeU64 data 1 amt
          storeU8  data 9 dec
          CPI.writeMeta metas        source    1 0
          CPI.writeMeta (metas + 16) mint      0 0
          CPI.writeMeta (metas + 32) dest      1 0
          CPI.writeMeta (metas + 48) authority 0 1
          CPI.writeAccountInfo infos         source
          CPI.writeAccountInfo (infos + 56)  mint
          CPI.writeAccountInfo (infos + 112) dest
          CPI.writeAccountInfo (infos + 168) authority
          CPI.writeInstruction buf (AccountView.keyPtr tokProg) metas 4 data 10)
        let signersLen : UInt64 := if signersPtr == 0 then 0 else 1
        let rc ← sysInvokeSignedC buf (buf + 104) 4 signersPtr signersLen
        SolanaM.require (rc == 0) rc) := rfl
  rw [hSplit] at hOk
  have hOk := bind_loadU64_ok hOk; rw [hR0] at hOk
  have hOk := bind_loadU64_ok hOk; rw [hR8] at hOk
  have hOk := bind_loadU64_ok hOk; rw [hR16] at hOk
  have hOk := bind_loadU64_ok hOk; rw [hR24] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s1, hAl, k1⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign344] at hAl; rcases hAl with ⟨hBufEq, rfl⟩
  have hBufNat : buf.toNat = sAcc.stackSp.toNat - 344 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 344 ≤ sAcc.stackSp.toNat; omega)
  have hBufHi : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, sMid, hPrep, k2⟩; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨rc, sSys, hSys, hReq⟩; clear k2
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst s'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  rcases cpiExecTransferCheckedCopy_prep tokProg src mint dst auth amt dec buf s0 sAcc sMid
      hBufHi hCpi hCaller hSlot hMemOut hSrcOk hDstOk hAuthOk hPrep with
    ⟨hMidSp, hMidCpi, hMidCaller, hMidSlot, hMidOutBuf, hMidOutAcc,
     hInvProg, hInvData, hInvDLen, hInvOp, hInvAmt,
     hi0K, hi0L, hi0DL, hi0DP, hi0O,
     hi2K, hi2L, hi2DL, hi2DP, hi2O, hi3K, hi3Sig, hi0Wrt, hi2Wrt⟩
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
      sMid.callerProgramId = s0.callerProgramId ∧ sMid.slot = s0.slot :=
    ⟨hMidSp, hMidCpi, hMidCaller, hMidSlot⟩
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1) sMid sSys hSys
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 104) 4 signersPtr (if signersPtr == 0 then 0 else 1)
    sMid.callerProgramId sMid.txDataAllocated
  have hInfosDef : inv.infos = decodeCpiInfos sMid.mem (buf + 104) 4 := rfl
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 104, keyPtr := memReadU64 sMid.mem (buf + 104),
      lamportsPtr := memReadU64 sMid.mem (buf + 104 + 8), dataLen := memReadU64 sMid.mem (buf + 104 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 104 + 24), ownerPtr := memReadU64 sMid.mem (buf + 104 + 32),
      isSigner := sMid.mem (buf + 104 + 48) != 0, isWritable := sMid.mem (buf + 104 + 49) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := buf + 104 + 56, keyPtr := memReadU64 sMid.mem (buf + 104 + 56),
      lamportsPtr := memReadU64 sMid.mem (buf + 104 + 56 + 8), dataLen := memReadU64 sMid.mem (buf + 104 + 56 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 104 + 56 + 24), ownerPtr := memReadU64 sMid.mem (buf + 104 + 56 + 32),
      isSigner := sMid.mem (buf + 104 + 56 + 48) != 0, isWritable := sMid.mem (buf + 104 + 56 + 49) != 0 }
  let i2 : CpiAccountInfo :=
    { infoPtr := buf + 104 + 112, keyPtr := memReadU64 sMid.mem (buf + 104 + 112),
      lamportsPtr := memReadU64 sMid.mem (buf + 104 + 112 + 8), dataLen := memReadU64 sMid.mem (buf + 104 + 112 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 104 + 112 + 24), ownerPtr := memReadU64 sMid.mem (buf + 104 + 112 + 32),
      isSigner := sMid.mem (buf + 104 + 112 + 48) != 0, isWritable := sMid.mem (buf + 104 + 112 + 49) != 0 }
  let i3 : CpiAccountInfo :=
    { infoPtr := buf + 104 + 168, keyPtr := memReadU64 sMid.mem (buf + 104 + 168),
      lamportsPtr := memReadU64 sMid.mem (buf + 104 + 168 + 8), dataLen := memReadU64 sMid.mem (buf + 104 + 168 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 104 + 168 + 24), ownerPtr := memReadU64 sMid.mem (buf + 104 + 168 + 32),
      isSigner := sMid.mem (buf + 104 + 168 + 48) != 0, isWritable := sMid.mem (buf + 104 + 168 + 49) != 0 }
  have hInfos : inv.infos = [i0, i1, i2, i3] := by
    rw [hInfosDef]; unfold decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos decodeCpiInfos
    have e112 : buf + 104 + 56 + 56 = buf + 104 + 112 := by rw [u64_add_assoc]; rfl
    have e168 : buf + 104 + 112 + 56 = buf + 104 + 168 := by rw [u64_add_assoc]; rfl
    rw [e112, e168]
  have hi0 : i0.keyPtr = AccountView.keyPtr src ∧ i0.lamportsPtr = src + ABI.accLamportsOffset ∧
      i0.dataLen = s0.readU64 (src + ABI.accDataLenOffset) ∧ i0.dataPtr = AccountView.dataPtr src ∧
      i0.ownerPtr = AccountView.ownerPtr src := ⟨hi0K, hi0L, hi0DL, hi0DP, hi0O⟩
  have hi2 : i2.keyPtr = AccountView.keyPtr dst ∧ i2.lamportsPtr = dst + ABI.accLamportsOffset ∧
      i2.dataLen = s0.readU64 (dst + ABI.accDataLenOffset) ∧ i2.dataPtr = AccountView.dataPtr dst ∧
      i2.ownerPtr = AccountView.ownerPtr dst := ⟨hi2K, hi2L, hi2DL, hi2DP, hi2O⟩
  have hi3 : i3.keyPtr = AccountView.keyPtr auth ∧ i3.isSigner = (s0.mem (auth + ABI.accIsSignerOffset) != 0) :=
    ⟨hi3K, hi3Sig⟩
  have hInvProg' : inv.progKeyPtr = AccountView.keyPtr tokProg := hInvProg
  have hInvData' : inv.dataPtr = buf + 328 := hInvData
  have hInvDLen' : inv.dataLen = 10 := hInvDLen
  have hInvOp' : sMid.mem inv.dataPtr = 12 := by rw [hInvData']; exact hInvOp
  have hInvAmt' : memReadU64 sMid.mem (inv.dataPtr + 1) = amt := by rw [hInvData']; exact hInvAmt
  have hProg : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey, hInvProg']
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hTok
  have hSpS : SPL_TOKEN_SIZE.toNat = 165 := rfl
  have hSrcDToNat := dataPtr_toNat_of_lt (a := src) (by omega)
  have hDstDToNat := dataPtr_toNat_of_lt (a := dst) (by omega)
  have hSrcLToNat : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hDstLToNat : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hSrc64 : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hSrcDToNat]; rfl
  have hDst64 : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hDstDToNat]; rfl
  have hNotSelfM : memEq32 sMid.mem i0.keyPtr i2.keyPtr = false := by
    rw [hi0.1, hi2.1]
    cases hq : memEq32 sMid.mem (AccountView.keyPtr src) (AccountView.keyPtr dst)
    · rfl
    · exfalso; apply hSrcNeDst
      have hEq := (memEq32_iff_readPubkey sMid _ _).mp hq
      rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
            (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega)),
          readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
            (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at hEq
      exact hEq
  have hCpiOk := defaultCpiHandler_splTransferChecked_both_ok sMid.mem propMem inv i0 i1 i2 i3 []
    hProg (by rw [hInvDLen']; decide) hInvOp' hInfos hNotSelfM
    (by rw [hi0.2.2.2.1, hSrc64]; omega) (by rw [hi2.2.2.2.1, hDst64]; omega)
    (by rw [hi0.2.1, hSrcLToNat]; omega) (by rw [hi2.2.1, hDstLToNat]; omega)
    (by rw [hi0.2.2.2.1, hi2.2.2.2.1]; unfold spansDisjoint; rw [hSrc64, hDst64]; have : (65 : UInt64).toNat = 65 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases hSrcDstDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rw [hi0.2.1, hi0.2.2.2.1]; unfold spansDisjoint; rw [hSrcLToNat, hSrc64]; have : (8 : UInt64).toNat = 8 := rfl; exact Or.inl (by omega))
    (by rw [hi0.2.1, hi2.2.2.2.1]; unfold spansDisjoint; rw [hSrcLToNat, hDst64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hSrcDstDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rw [hi2.2.1, hi0.2.2.2.1]; unfold spansDisjoint; rw [hDstLToNat, hSrc64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hSrcDstDisj with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
    (by rw [hi2.2.1, hi2.2.2.2.1]; unfold spansDisjoint; rw [hDstLToNat, hDst64]; have : (8 : UInt64).toNat = 8 := rfl; exact Or.inl (by omega))
    hCall
  rcases hCpiOk with ⟨hW0, hW2, hS3, hSrcOwnM, hDstOwnM, hSrcSzM, hDstSzM, hAuthM, hAmtLeM, hNoOvM,
    hPropSrc, hPropDst, hPropFrame, hPropDel0⟩
  rw [hInvAmt'] at hAmtLeM hNoOvM hPropSrc hPropDst
  have hMidSrc64 : memReadU64 sMid.mem (i0.dataPtr + 64) = s0.readU64 (AccountView.dataPtr src + 64) := by
    rw [hi0.2.2.2.1, memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by rw [hSrc64]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [hSrc64] at hx; omega))
  have hMidDst64 : memReadU64 sMid.mem (i2.dataPtr + 64) = s0.readU64 (AccountView.dataPtr dst + 64) := by
    rw [hi2.2.2.2.1, memReadU64_eq_readU64]
    exact readU64_eq_of_mem_agree (by rw [hDst64]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [hDst64] at hx; omega))
  have hMidSrcDel : memReadU32 sMid.mem (i0.dataPtr + 72) = s0.readU32 (AccountView.dataPtr src + 72) := by
    rw [hi0.2.2.2.1, memReadU32_eq_readU32]
    have h72 : (AccountView.dataPtr src + 72).toNat = src.toNat + 160 := by
      rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hSrcDToNat]; rfl
    exact readU32_eq_of_mem_agree (by rw [h72]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [h72] at hx; omega))
  have hMidSrcSplOwn : memEq32 sMid.mem (i0.dataPtr + 32) i3.keyPtr = true ↔
      readPubkey s0 (AccountView.dataPtr src + 32) = accKey s0 auth := by
    rw [hi0.2.2.2.1, hi3.1, memEq32_iff_readPubkey]
    have h32 : (AccountView.dataPtr src + 32).toNat = src.toNat + 120 := by
      rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), hSrcDToNat]; rfl
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [h32]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [h32] at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    rfl
  have hSrcOwn0 : accOwner s0 src = splTokenProgId := by
    have h1 := (memEq32_iff_readPubkey sMid i0.ownerPtr inv.progKeyPtr).mp hSrcOwnM
    rw [hi0.2.2.2.2, hInvProg'] at h1
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
    exact h1.trans hTok
  have hDstOwn0 : accOwner s0 dst = splTokenProgId := by
    have h1 := (memEq32_iff_readPubkey sMid i2.ownerPtr inv.progKeyPtr).mp hDstOwnM
    rw [hi2.2.2.2.2, hInvProg'] at h1
    rw [readPubkey_eq_of_mem_agree (s2 := s0) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s0) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
    exact h1.trans hTok
  have hLift64 : ∀ (info : CpiAccountInfo) (p : Ptr), info ∈ inv.infos →
      cpiMetaAllowsWrite sMid.mem inv info = true →
      memEq32 sMid.mem info.ownerPtr inv.progKeyPtr = true →
      info.dataLen = 165 → info.dataPtr = AccountView.dataPtr p →
      p.toNat + 88 + 165 < 2 ^ 64 →
      sSys.readU64 (AccountView.dataPtr p + 64) = memReadU64 propMem (info.dataPtr + 64) := by
    intro info p hMemI hWrt hOwn hDL hDP hP
    have hDToNat := dataPtr_toNat_of_lt (a := p) (by omega)
    have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hDToNat]; rfl
    rw [hDP, memReadU64_eq_readU64 (s := { SvmState.empty with mem := propMem })]
    apply readU64_eq_of_mem_agree (by rw [h64]; omega)
    intro x hx
    rw [hMemPost x]
    have hWr : cpiAddrWritable sMid.mem propMem inv x = true := by
      apply cpiAddrWritable_of_owned_data sMid.mem propMem inv info x hMemI hWrt hOwn (by rw [hDL]; decide)
      rw [hDL, hDP]; apply UInt64.lt_iff_toNat_lt.mpr
      have hSub := u64_sub_toNat_noWrap (a := x) (b := AccountView.dataPtr p) (by unfold inSpanNat at hx; omega)
      rw [hSub]; unfold inSpanNat at hx; have : (165 : UInt64).toNat = 165 := rfl; omega
    change (if cpiAddrWritable sMid.mem propMem inv x = true then propMem x else sMid.mem x) = propMem x
    rw [hWr]; rfl
  have hSignerOrPda : s0.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∨ PdaAuth := by
    unfold cpiCalleeIsSigner at hS3
    split at hS3; · cases hS3
    cases hm : (decodeCpiMetas sMid.mem inv.metasPtr inv.metasLen.toNat)[3]? with
    | none => rw [hm] at hS3; cases hS3
    | some m =>
      rw [hm] at hS3; simp only [Bool.and_eq_true, Bool.or_eq_true] at hS3
      rcases hS3.2 with hSig | hSeeds
      · left; rw [hi3.2] at hSig; exact bne_iff_ne.mp hSig
      · right
        have hSpNe0 : signersPtr ≠ 0 := by
          intro h0; subst h0
          change cpiSignedBySeeds sMid.mem sMid.callerProgramId i3.keyPtr 0 0 = true at hSeeds
          rw [cpiSignedBySeeds_eq_false_of_zero] at hSeeds; cases hSeeds
        have hSLen1 : (if signersPtr == 0 then (0 : UInt64) else 1) = 1 := by simp [beq_false_of_ne hSpNe0]
        change cpiSignedBySeeds sMid.mem sMid.callerProgramId i3.keyPtr signersPtr
          (if signersPtr == 0 then 0 else 1) = true at hSeeds
        rw [hSLen1, hi3.1, hMidMeta.2.2.1] at hSeeds
        exact hDecodeSeeds sMid.mem (fun x hx => hMidOutBuf x (Or.inr (by omega))) hSpNe0 hSeeds
  have hSrcWrt : s0.mem (src + ABI.accIsWritableOffset) ≠ 0 := by
    unfold cpiCalleeIsWritable at hW0
    cases h : i0.isWritable
    · simp [h] at hW0
    · change (sMid.mem (buf + 104 + 49) != 0) = true at h
      rw [hi0Wrt] at h; exact bne_iff_ne.mp h
  have hDstWrt : s0.mem (dst + ABI.accIsWritableOffset) ≠ 0 := by
    unfold cpiCalleeIsWritable at hW2
    cases h : i2.isWritable
    · simp [h] at hW2
    · change (sMid.mem (buf + 104 + 112 + 49) != 0) = true at h
      rw [hi2Wrt] at h; exact bne_iff_ne.mp h
  have hStStep : StackStep sAcc sSys 344 := by
    unfold StackStep; rw [hSpPost, hMidMeta.1, hBufNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  refine ⟨hCpiPost.trans hMidMeta.2.1, hCallerPost.trans hMidMeta.2.2.1, hSlotPost.trans hMidMeta.2.2.2,
    hStStep, hSrcOwn0, hDstOwn0, hi0.2.2.1.symm.trans hSrcSzM, hi2.2.2.1.symm.trans hDstSzM,
    hSrcWrt, hDstWrt, hSignerOrPda, ?_, by rw [← hMidSrc64]; exact hAmtLeM, by rw [← hMidDst64]; exact hNoOvM,
    ?_, ?_, ?_, ?_⟩
  · rcases hAuthM with h1 | h2
    · exact Or.inl (hMidSrcSplOwn.mp h1)
    · exact Or.inr (hMidSrcDel.symm.trans h2)
  · rw [hLift64 i0 src (by rw [hInfos]; simp) (cpiMetaAllowsWrite_of_calleeWritable _ _ 0 i0 hW0)
        hSrcOwnM hSrcSzM hi0.2.2.2.1 (by omega), hPropSrc, hMidSrc64]
  · rw [hLift64 i2 dst (by rw [hInfos]; simp) (cpiMetaAllowsWrite_of_calleeWritable _ _ 2 i2 hW2)
        hDstOwnM hDstSzM hi2.2.2.2.1 (by omega), hPropDst, hMidDst64]
  · intro x hx hNS hND hNSL hNDL
    rw [hMemPost x, hPropFrame x (by rw [hi0.2.2.2.1]; exact hNS) (by rw [hi2.2.2.2.1]; exact hND)
        (by rw [hi0.2.1]; exact hNSL) (by rw [hi2.2.1]; exact hNDL), ite_self]
    exact hMidOutAcc x hx
  · intro hDel0
    have ⟨hOwnT, hDelFrame⟩ := hPropDel0 (hMidSrcDel.trans hDel0)
    refine ⟨hMidSrcSplOwn.mp hOwnT, fun x hx hNS hND hNSL hNDL => ?_⟩
    rw [hMemPost x, hDelFrame x (by rw [hi0.2.2.2.1]; exact hNS) (by rw [hi2.2.2.2.1]; exact hND)
        (by rw [hi0.2.1]; exact hNSL) (by rw [hi2.2.1]; exact hNDL), ite_self]
    exact hMidOutAcc x hx

/-- Direct `defaultCpiHandler` spec for unsigned `CPI.tokenTransferChecked` (Ops `6`, `8`). -/
private theorem cpi_tokenTransferChecked_ok
    (tokProg src mint dst auth : AccountView) (amt : UInt64) (dec : UInt8) (s s' : SvmState)
    (hSpLo : 376 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hAuthOk : ACC_MEM_LO.toNat ≤ auth.toNat ∧ auth.toNat + 88 < 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferChecked tokProg src mint dst auth amt dec s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 376 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    s.mem (auth + ABI.accIsSignerOffset) ≠ 0 ∧
    (readPubkey s (AccountView.dataPtr src + 32) = accKey s auth ∨
      s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s auth ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign32 : ((32 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 32 := by decide
  rw [tokenTransferChecked_eq_copy] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨accs4, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign32] at hAl; rcases hAl with ⟨hEq, rfl⟩
  have hNat : accs4.toNat = s.stackSp.toNat - 32 := by
    rw [hEq]; exact u64_sub_toNat_noWrap (by change 32 ≤ s.stackSp.toNat; omega)
  have hHi : accs4.toNat + 32 ≤ STACK_MEM_HI.toNat := by omega
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, a1, h1, k1⟩; rw [storeU64_ok_iff] at h1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, a2, h2, k2⟩; rw [storeU64_ok_iff] at h2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, a3, h3, k3⟩; rw [storeU64_ok_iff] at h3; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, sAcc, h4, k4⟩; rw [storeU64_ok_iff] at h4; clear k3
  have hO0 : (accs4 + 0).toNat = accs4.toNat := by rw [u64_add_0]
  have hO8 : (accs4 + 8).toNat = accs4.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hO16 : (accs4 + 16).toNat = accs4.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have hO24 : (accs4 + 24).toNat = accs4.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have hD8 : ∀ p q : UInt64, p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat → spansDisjoint p 8 q 8 :=
    fun p q h => by unfold spansDisjoint; have : (8 : UInt64).toNat = 8 := rfl; exact h
  have hSpA : sAcc.stackSp = accs4 := by
    rw [(w64_meta h4).1, (w64_meta h3).1, (w64_meta h2).1, (w64_meta h1).1]
  have hOutA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s.mem x := fun x hx => by
    rw [w64_mem_out x h4 (by omega) (by omega), w64_mem_out x h3 (by omega) (by omega),
        w64_mem_out x h2 (by omega) (by omega), w64_mem_out x h1 (by omega) (by omega)]
  have hRes := cpiExecTransferCheckedCopy_ok (PdaAuth := False) tokProg src mint dst auth accs4 amt 0 dec
    s sAcc s' (by rw [hSpA, hNat]; omega) (by rw [hSpA, hNat]; omega)
    (by rw [(w64_meta h4).2.1, (w64_meta h3).2.1, (w64_meta h2).2.1, (w64_meta h1).2.1]; exact hCpi)
    (by rw [(w64_meta h4).2.2.1, (w64_meta h3).2.2.1, (w64_meta h2).2.2.1, (w64_meta h1).2.2.1])
    (by rw [(w64_meta h4).2.2.2, (w64_meta h3).2.2.2, (w64_meta h2).2.2.2, (w64_meta h1).2.2.2])
    (by rw [w64_rd_disj h4 (by omega) (by omega) (by omega), w64_rd_disj h3 (by omega) (by omega) (by omega),
            w64_rd_disj h2 (by omega) (by omega) (by omega), w64_rd_same h1])
    (by rw [w64_rd_disj h4 (by omega) (by omega) (by omega), w64_rd_disj h3 (by omega) (by omega) (by omega),
            w64_rd_same h2])
    (by rw [w64_rd_disj h4 (by omega) (by omega) (by omega), w64_rd_same h3])
    (w64_rd_same h4)
    hOutA hTok hSrcNeDst hSrcOk hDstOk hTokOk hAuthOk hSrcDstDisj
    (fun _ _ h0 _ => absurd rfl h0) k4
  rcases hRes with ⟨hc1, hc2, hc3, hSt, hc4, hc5, hc6, hc7, hW0, hW2, hSigOr, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩
  have hStFull : StackStep s s' 376 := by
    have h1 : StackStep s sAcc 32 := by unfold StackStep; rw [hSpA, hNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
    exact (h1.trans hSt).mono (by omega)
  exact ⟨hc1, hc2, hc3, hStFull, hc4, hc5, hc6, hc7, hW0, hW2, hSigOr.elim id False.elim,
    hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩

/-- Readback of the 10 words written into the 3-seed PDA signer buffer (`[sbuf + 32, sbuf + 104)`). -/
private theorem writePdaSigner3_fields
    (sbuf keySeedPtr : Ptr) (tagU32 : UInt32) (bump : UInt8)
    (a4 sAcc : SvmState) (hHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hProg : (do
      let seedBuf := sbuf + 32
      let seedsArr := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3) a4 = .ok () sAcc) :
    sAcc.stackSp = a4.stackSp ∧ sAcc.cpiHandler = a4.cpiHandler ∧
    sAcc.callerProgramId = a4.callerProgramId ∧ sAcc.slot = a4.slot ∧
    (∀ x : UInt64, x.toNat < sbuf.toNat + 32 ∨ sbuf.toNat + 104 ≤ x.toNat → sAcc.mem x = a4.mem x) ∧
    sAcc.readU32 (sbuf + 32) = tagU32 ∧
    sAcc.mem (sbuf + 32 + 4) = bump ∧
    sAcc.readU64 (sbuf + 88) = sbuf + 40 ∧
    sAcc.readU64 (sbuf + 88 + 8) = 3 ∧
    sAcc.readU64 (sbuf + 40) = sbuf + 32 ∧
    sAcc.readU64 (sbuf + 40 + 8) = 4 ∧
    sAcc.readU64 (sbuf + 40 + 16) = keySeedPtr ∧
    sAcc.readU64 (sbuf + 40 + 24) = 32 ∧
    sAcc.readU64 (sbuf + 40 + 32) = sbuf + 32 + 4 ∧
    sAcc.readU64 (sbuf + 40 + 40) = 1 := by
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hNW104 : sbuf.toNat + 104 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt hHiLt264)
  have hSbOff : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hProg with ⟨⟨⟩, b1, hb1, k5⟩; rw [storeU32_ok_iff] at hb1; clear hProg
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, b2, hb2, k6⟩; rw [storeU8_ok_iff] at hb2; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, b3, hb3, k7⟩; rw [storeU64_ok_iff] at hb3; clear k6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨⟨⟩, b4, hb4, k8⟩; rw [storeU64_ok_iff] at hb4; clear k7
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨⟨⟩, b5, hb5, k9⟩; rw [storeU64_ok_iff] at hb5; clear k8
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨⟨⟩, b6, hb6, k10⟩; rw [storeU64_ok_iff] at hb6; clear k9
  rcases (bind_ok_iff _ _ _ _ _).mp k10 with ⟨⟨⟩, b7, hb7, k11⟩; rw [storeU64_ok_iff] at hb7; clear k10
  rcases (bind_ok_iff _ _ _ _ _).mp k11 with ⟨⟨⟩, b8, hb8, k12⟩; rw [storeU64_ok_iff] at hb8; clear k11
  rcases (bind_ok_iff _ _ _ _ _).mp k12 with ⟨⟨⟩, b9, hb9, hb10⟩; rw [storeU64_ok_iff] at hb9; rw [storeU64_ok_iff] at hb10; clear k12
  have hS32 : (sbuf + 32).toNat = sbuf.toNat + 32 := hSbOff 32 (by decide)
  have hS36 : (sbuf + 32 + 4).toNat = sbuf.toNat + 36 := by rw [u64_add_assoc]; exact hSbOff 36 (by decide)
  have hS40 : (sbuf + 40).toNat = sbuf.toNat + 40 := hSbOff 40 (by decide)
  have hS88 : (sbuf + 88).toNat = sbuf.toNat + 88 := hSbOff 88 (by decide)
  have hNW72 : (sbuf + 32).toNat + 72 ≤ 2 ^ 64 := by rw [hS32]; exact hNW104
  have hNW64 : (sbuf + 40).toNat + 64 ≤ 2 ^ 64 := by rw [hS40]; exact hNW104
  have hNW16 : (sbuf + 88).toNat + 16 ≤ 2 ^ 64 := by rw [hS88]; exact hNW104
  have hOut40 : ∀ x : UInt64, x.toNat < (sbuf + 40).toNat ∨ (sbuf + 40).toNat + 64 ≤ x.toNat → sAcc.mem x = b2.mem x := by
    intro x hx
    have hx88 : x.toNat < (sbuf + 88).toNat ∨ (sbuf + 88).toNat + 16 ≤ x.toNat := by
      rw [hS88]; rw [hS40] at hx; exact hx.elim (fun h => Or.inl (by omega)) Or.inr
    rw [w64_mem_out_off x hb10 hNW16 (by decide) hx88,
        w64_mem_out_off x hb9 hNW16 (by decide) hx88,
        w64_mem_out_off x hb8 hNW64 (by decide) hx,
        w64_mem_out_off x hb7 hNW64 (by decide) hx,
        w64_mem_out_off x hb6 hNW64 (by decide) hx,
        w64_mem_out_off x hb5 hNW64 (by decide) hx,
        w64_mem_out_off x hb4 hNW64 (by decide) hx,
        w64_mem_out_off x hb3 hNW64 (by decide) hx]
  have hOut88 : ∀ q : UInt64, q.toNat + 8 ≤ (sbuf + 88).toNat → sAcc.readU64 q = b8.readU64 q := fun q hq =>
    readU64_eq_of_mem_agree (by rw [hS88] at hq; omega) fun x hx => by
      have hx88 : x.toNat < (sbuf + 88).toNat ∨ (sbuf + 88).toNat + 16 ≤ x.toNat := Or.inl (Nat.lt_of_lt_of_le hx.2 hq)
      rw [w64_mem_out_off x hb10 hNW16 (by decide) hx88, w64_mem_out_off x hb9 hNW16 (by decide) hx88]
  have hRdStep : ∀ {s1 s2 : SvmState} {c d v : UInt64},
      s2 = s1.writeU64 (sbuf + 40 + c) v → c.toNat + 8 ≤ 64 → d.toNat + 8 ≤ c.toNat →
      s2.readU64 (sbuf + 40 + d) = s1.readU64 (sbuf + 40 + d) := by
    intro s1 s2 c d v hs hc hd
    have hD : (sbuf + 40 + d).toNat = (sbuf + 40).toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    exact w64_rd_off_disj hs hNW64 hc (by omega) (Or.inl (by omega))
  refine ⟨by rw [(w64_meta hb10).1, (w64_meta hb9).1, (w64_meta hb8).1, (w64_meta hb7).1, (w64_meta hb6).1,
                 (w64_meta hb5).1, (w64_meta hb4).1, (w64_meta hb3).1, (w8_meta hb2).1, (w32_meta hb1).1],
    by rw [(w64_meta hb10).2.1, (w64_meta hb9).2.1, (w64_meta hb8).2.1, (w64_meta hb7).2.1, (w64_meta hb6).2.1,
           (w64_meta hb5).2.1, (w64_meta hb4).2.1, (w64_meta hb3).2.1, (w8_meta hb2).2.1, (w32_meta hb1).2.1],
    by rw [(w64_meta hb10).2.2.1, (w64_meta hb9).2.2.1, (w64_meta hb8).2.2.1, (w64_meta hb7).2.2.1, (w64_meta hb6).2.2.1,
           (w64_meta hb5).2.2.1, (w64_meta hb4).2.2.1, (w64_meta hb3).2.2.1, (w8_meta hb2).2.2.1, (w32_meta hb1).2.2.1],
    by rw [(w64_meta hb10).2.2.2, (w64_meta hb9).2.2.2, (w64_meta hb8).2.2.2, (w64_meta hb7).2.2.2, (w64_meta hb6).2.2.2,
           (w64_meta hb5).2.2.2, (w64_meta hb4).2.2.2, (w64_meta hb3).2.2.2, (w8_meta hb2).2.2.2, (w32_meta hb1).2.2.2],
    fun x hx => by
      have hx32 : x.toNat < (sbuf + 32).toNat ∨ (sbuf + 32).toNat + 72 ≤ x.toNat := by rw [hS32]; exact hx
      rw [hOut40 x (by rw [hS40]; exact hx.elim (fun h => Or.inl (by omega)) Or.inr),
          w8_mem_out_off x hb2 hNW72 (by decide) hx32, w32_mem_out_off x hb1 hNW72 (by decide) hx32],
    by rw [readU32_eq_of_mem_agree (s2 := b1) (by rw [hS32]; omega) (fun x hx => by
             rw [hOut40 x (Or.inl (by unfold inSpanNat at hx; rw [hS32] at hx; rw [hS40]; omega)),
                 w8_mem_out x hb2 (by unfold inSpanNat at hx; rw [hS32] at hx; rw [hS36]; omega)]),
           hb1, u64_add_0, readU32_writeU32_same],
    by rw [hOut40 _ (Or.inl (by rw [hS36, hS40]; omega)), hb2, mem_writeU8_same],
    by rw [w64_rd_off_disj hb10 hNW16 (by decide) (by rw [hS88]; omega) (Or.inl (by have : (8 : UInt64).toNat = 8 := rfl; omega)),
           ← u64_add_0 (sbuf + 88), w64_rd_same hb9],
    w64_rd_same hb10,
    by rw [hOut88 _ (by rw [hS40, hS88]; omega), ← u64_add_0 (sbuf + 40),
           hRdStep hb8 (by decide) (by decide), hRdStep hb7 (by decide) (by decide),
           hRdStep hb6 (by decide) (by decide), hRdStep hb5 (by decide) (by decide),
           hRdStep hb4 (by decide) (by decide), w64_rd_same hb3],
    by rw [hOut88 _ (by rw [u64_add_assoc, show (40 : UInt64) + 8 = 48 from rfl, hSbOff 48 (by decide), hS88]; have : (48 : UInt64).toNat = 48 := rfl; omega),
           hRdStep hb8 (by decide) (by decide), hRdStep hb7 (by decide) (by decide),
           hRdStep hb6 (by decide) (by decide), hRdStep hb5 (by decide) (by decide), w64_rd_same hb4],
    by rw [hOut88 _ (by rw [u64_add_assoc, show (40 : UInt64) + 16 = 56 from rfl, hSbOff 56 (by decide), hS88]; have : (56 : UInt64).toNat = 56 := rfl; omega),
           hRdStep hb8 (by decide) (by decide), hRdStep hb7 (by decide) (by decide),
           hRdStep hb6 (by decide) (by decide), w64_rd_same hb5],
    by rw [hOut88 _ (by rw [u64_add_assoc, show (40 : UInt64) + 24 = 64 from rfl, hSbOff 64 (by decide), hS88]; have : (64 : UInt64).toNat = 64 := rfl; omega),
           hRdStep hb8 (by decide) (by decide), hRdStep hb7 (by decide) (by decide), w64_rd_same hb6],
    by rw [hOut88 _ (by rw [u64_add_assoc, show (40 : UInt64) + 32 = 72 from rfl, hSbOff 72 (by decide), hS88]; have : (72 : UInt64).toNat = 72 := rfl; omega),
           hRdStep hb8 (by decide) (by decide), w64_rd_same hb7],
    by rw [hOut88 _ (by rw [u64_add_assoc, show (40 : UInt64) + 40 = 80 from rfl, hSbOff 80 (by decide), hS88]; have : (80 : UInt64).toNat = 80 := rfl; omega), w64_rd_same hb8]⟩

/-- Spec for the 3-seed PDA signer buffer written inside `CPI.tokenTransferCheckedSigned`. -/
private theorem writePdaSigner3_readSeeds
    (sbuf keySeedPtr : Ptr) (pda : AccountView) (tagU32 : UInt32) (bump : UInt8)
    (s a4 sAcc : SvmState)
    (hHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat)
    (hSpA4 : a4.stackSp = sbuf) (hCpiA4 : a4.cpiHandler = defaultCpiHandler)
    (hCallerA4 : a4.callerProgramId = s.callerProgramId) (hSlotA4 : a4.slot = s.slot)
    (hOutA4 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a4.mem x = s.mem x)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hKeyOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hProg : (do
      let seedBuf := sbuf + 32
      let seedsArr := sbuf + 40
      let signersArr := sbuf + 88
      storeU32 seedBuf 0 tagU32
      storeU8  seedBuf 4 bump
      storeU64 seedsArr 0  seedBuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (seedBuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3) a4 = .ok () sAcc) :
    sAcc.stackSp = sbuf ∧ sAcc.cpiHandler = defaultCpiHandler ∧
    sAcc.callerProgramId = s.callerProgramId ∧ sAcc.slot = s.slot ∧
    (∀ x : UInt64, x.toNat < sbuf.toNat + 32 ∨ sbuf.toNat + 104 ≤ x.toNat → sAcc.mem x = a4.mem x) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s.mem x) ∧
    (∀ memM : UInt64 → UInt8,
      (∀ x : UInt64, sAcc.stackSp.toNat ≤ x.toNat → memM x = sAcc.mem x) →
      sbuf + 88 ≠ 0 →
      cpiSignedBySeeds memM s.callerProgramId (AccountView.keyPtr pda) (sbuf + 88) 1 = true →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
        pubkeyToBytes (accKey s pda)) := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hNW104 : sbuf.toNat + 104 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt hHiLt264)
  have hSbOff : ∀ c : UInt64, c.toNat ≤ 104 → (sbuf + c).toNat = sbuf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases writePdaSigner3_fields sbuf keySeedPtr tagU32 bump a4 sAcc hHi hProg with
    ⟨hSp, hCpi, hCaller, hSlot, hOutB, hTag, hBump, hSA0s, hSA8s, hA0s, hA8s, hA16s, hA24s, hA32s, hA40s⟩
  have hSpSAcc : sAcc.stackSp = sbuf := hSp.trans hSpA4
  have hOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sAcc.mem x = s.mem x := fun x hx =>
    (hOutB x (Or.inr (Nat.le_trans hHi (Nat.le_of_lt (Nat.lt_of_lt_of_le hHiLtAcc hx))))).trans (hOutA4 x hx)
  refine ⟨hSpSAcc, hCpi.trans hCpiA4, hCaller.trans hCallerA4, hSlot.trans hSlotA4, hOutB, hOutAcc, ?_⟩
  intro memM hAgree _ hSeedT
  have hAgrAt : ∀ (p : UInt64) (k : Nat), p.toNat = sbuf.toNat + k → k + 8 ≤ 104 →
      memReadU64 memM p = sAcc.readU64 p := fun p k hp hk => by
    rw [memReadU64_eq_readU64 (s := { SvmState.empty with mem := memM })]
    exact readU64_eq_of_mem_agree (by omega) fun x hx => hAgree x (by rw [hSpSAcc]; unfold inSpanNat at hx; omega)
  have hS32 : (sbuf + 32).toNat = sbuf.toNat + 32 := hSbOff 32 (by decide)
  have hS36 : (sbuf + 32 + 4).toNat = sbuf.toNat + 36 := by rw [u64_add_assoc]; exact hSbOff 36 (by decide)
  have hSeedTag : memReadBytes memM (sbuf + 32) 4 = u32ToLeBytes tagU32 := by
    rw [memReadBytes_eq_of_mem_eq memM sAcc.mem (sbuf + 32) 4 (by omega)
        (fun x hx => hAgree x (by rw [hSpSAcc]; unfold inSpanNat at hx; omega))]
    exact memReadBytes_u32 sAcc (sbuf + 32) tagU32 (by omega) hTag
  have hSeedBump : memReadBytes memM (sbuf + 32 + 4) 1 = [bump] := by
    unfold memReadBytes memReadBytes
    have hB : memM (sbuf + 32 + 4) = bump := (hAgree _ (by rw [hSpSAcc, hS36]; omega)).trans hBump
    simp [hB]
  have hSeedKey : memReadBytes memM keySeedPtr 32 = pubkeyToBytes (readPubkey s keySeedPtr) := by
    rw [memReadBytes_eq_of_mem_eq memM s.mem keySeedPtr 32 hKeyOk.2
        (fun x hx => (hAgree x (by rw [hSpSAcc]; unfold inSpanNat at hx; omega)).trans
          (hOutAcc x (by unfold inSpanNat at hx; omega)))]
    exact memReadBytes_pubkey s keySeedPtr hKeyOk.2
  have hPdaBytes : memReadBytes memM (AccountView.keyPtr pda) 32 = pubkeyToBytes (accKey s pda) := by
    have hKP := keyPtr_toNat_of_lt (a := pda) (by omega)
    rw [memReadBytes_eq_of_mem_eq memM s.mem (AccountView.keyPtr pda) 32 (by omega)
        (fun x hx => (hAgree x (by rw [hSpSAcc]; unfold inSpanNat at hx; omega)).trans
          (hOutAcc x (by unfold inSpanNat at hx; omega)))]
    exact memReadBytes_pubkey s (AccountView.keyPtr pda) (by omega)
  have hSA0 : memReadU64 memM (sbuf + 88) = sbuf + 40 := (hAgrAt _ 88 (hSbOff 88 (by decide)) (by decide)).trans hSA0s
  have hSA8 : memReadU64 memM (sbuf + 88 + 8) = 3 := (hAgrAt _ 96 (by rw [u64_add_assoc]; exact hSbOff 96 (by decide)) (by decide)).trans hSA8s
  have hA0 : memReadU64 memM (sbuf + 40) = sbuf + 32 := (hAgrAt _ 40 (hSbOff 40 (by decide)) (by decide)).trans hA0s
  have hA8 : memReadU64 memM (sbuf + 40 + 8) = 4 := (hAgrAt _ 48 (by rw [u64_add_assoc]; exact hSbOff 48 (by decide)) (by decide)).trans hA8s
  have hA16 : memReadU64 memM (sbuf + 40 + 16) = keySeedPtr := (hAgrAt _ 56 (by rw [u64_add_assoc]; exact hSbOff 56 (by decide)) (by decide)).trans hA16s
  have hA24 : memReadU64 memM (sbuf + 40 + 24) = 32 := (hAgrAt _ 64 (by rw [u64_add_assoc]; exact hSbOff 64 (by decide)) (by decide)).trans hA24s
  have hA32 : memReadU64 memM (sbuf + 40 + 32) = sbuf + 32 + 4 := (hAgrAt _ 72 (by rw [u64_add_assoc]; exact hSbOff 72 (by decide)) (by decide)).trans hA32s
  have hA40 : memReadU64 memM (sbuf + 40 + 40) = 1 := (hAgrAt _ 80 (by rw [u64_add_assoc]; exact hSbOff 80 (by decide)) (by decide)).trans hA40s
  unfold cpiSignedBySeeds at hSeedT
  split at hSeedT; · cases hSeedT
  change cpiSignedBySeedsLoop memM s.callerProgramId (AccountView.keyPtr pda) (sbuf + 88) 1 = true at hSeedT
  unfold cpiSignedBySeedsLoop cpiSignedBySeedsLoop at hSeedT
  rw [hSA0, hSA8] at hSeedT
  simp only [Bool.or_false] at hSeedT
  split at hSeedT; · cases hSeedT
  have hDec : decodeSignerSeedGroup memM (sbuf + 40) 3 =
      some (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) := by
    unfold decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup decodeSignerSeedGroup
    have e24 : sbuf + 40 + 16 + 8 = sbuf + 40 + 24 := by rw [u64_add_assoc]; rfl
    have e32 : sbuf + 40 + 16 + 16 = sbuf + 40 + 32 := by rw [u64_add_assoc]; rfl
    have e40 : sbuf + 40 + 32 + 8 = sbuf + 40 + 40 := by rw [u64_add_assoc]; rfl
    rw [hA0, hA8, hA16, e24, hA24, e32, hA32, e40, hA40]
    have hKeyNe0 : (keySeedPtr == 0) = false := beq_false_of_ne fun h0 => by
      have := hKeyOk.1; rw [h0] at this; exact absurd this (by decide)
    have hSb32Ne0 : (sbuf + 32 == 0) = false := beq_false_of_ne fun h0 => by
      have h1 : (sbuf + 32).toNat = 0 := by rw [h0]; rfl
      rw [hS32] at h1; omega
    have hSb36Ne0 : (sbuf + 32 + 4 == 0) = false := beq_false_of_ne fun h0 => by
      have h1 : (sbuf + 32 + 4).toNat = 0 := by rw [h0]; rfl
      rw [hS36] at h1; omega
    simp only [hKeyNe0, hSb32Ne0, hSb36Ne0, show ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((4 : UInt64) != 0) = true by decide, show ((32 : UInt64) != 0) = true by decide,
      show ((1 : UInt64) != 0) = true by decide,
      Bool.true_and, Bool.false_eq_true,
      show (4 : UInt64).toNat = 4 from rfl, show (32 : UInt64).toNat = 32 from rfl,
      show (1 : UInt64).toNat = 1 from rfl, hSeedTag, hSeedKey, hSeedBump,
      List.append_nil]
    rfl
  change (match decodeSignerSeedGroup memM (sbuf + 40) 3 with
    | none => false
    | some seedBytes => (LeanSVM.Sha256.hash (seedBytes ++ s.callerProgramId ++ pdaMarkerBytes) ==
        memReadBytes memM (AccountView.keyPtr pda) 32)) = true at hSeedT
  rw [hDec] at hSeedT
  have hEq := beq_iff_eq.mp hSeedT
  rw [hPdaBytes] at hEq
  exact hEq

/-- Direct `defaultCpiHandler` spec for 3-seed PDA-signed `CPI.tokenTransferCheckedSigned` (Ops `7`, `9`). -/
private theorem cpi_tokenTransferCheckedSigned_ok
    (tokProg src mint dst pda : AccountView) (amt : UInt64) (dec : UInt8)
    (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) (s s' : SvmState)
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hSrcNeDst : accKey s src ≠ accKey s dst)
    (hSrcOk : ACC_MEM_LO.toNat ≤ src.toNat ∧ src.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hDstOk : ACC_MEM_LO.toNat ≤ dst.toNat ∧ dst.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pda.toNat ∧ pda.toNat + 88 < 2 ^ 64)
    (hKeyOk : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat ∧ keySeedPtr.toNat + 32 ≤ 2 ^ 64)
    (hSrcDstDisj : src.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ dst.toNat ∨
                   dst.toNat + 88 + SPL_TOKEN_SIZE.toNat ≤ src.toNat)
    (hOk : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 448 ∧
    accOwner s src = splTokenProgId ∧ accOwner s dst = splTokenProgId ∧
    s.readU64 (src + ABI.accDataLenOffset) = 165 ∧ s.readU64 (dst + ABI.accDataLenOffset) = 165 ∧
    s.mem (src + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (dst + ABI.accIsWritableOffset) ≠ 0 ∧
    (s.mem (pda + ABI.accIsSignerOffset) ≠ 0 ∨
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
        pubkeyToBytes (accKey s pda)) ∧
    (readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∨
      s.readU32 (AccountView.dataPtr src + 72) = 1) ∧
    amt.toNat ≤ (s.readU64 (AccountView.dataPtr src + 64)).toNat ∧
    (s.readU64 (AccountView.dataPtr dst + 64)).toNat + amt.toNat < 2 ^ 64 ∧
    s'.readU64 (AccountView.dataPtr src + 64) = s.readU64 (AccountView.dataPtr src + 64) - amt ∧
    s'.readU64 (AccountView.dataPtr dst + 64) = s.readU64 (AccountView.dataPtr dst + 64) + amt ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr src + 64) 65 x →
      ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
      ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x) ∧
    (s.readU32 (AccountView.dataPtr src + 72) = 0 →
      readPubkey s (AccountView.dataPtr src + 32) = accKey s pda ∧
      ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpan (AccountView.dataPtr src + 64) 8 x →
        ¬ inSpan (AccountView.dataPtr dst + 64) 8 x →
        ¬ inSpan (src + ABI.accLamportsOffset) 8 x →
        ¬ inSpan (dst + ABI.accLamportsOffset) 8 x →
        s'.mem x = s.mem x) := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign104 : ((104 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 104 := by decide
  have hSplit : CPI.tokenTransferCheckedSigned tokProg src mint dst pda amt dec tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0  src
        storeU64 sbuf 8  mint
        storeU64 sbuf 16 dst
        storeU64 sbuf 24 pda
        (do
          let seedBuf := sbuf + 32
          let seedsArr := sbuf + 40
          let signersArr := sbuf + 88
          storeU32 seedBuf 0 tagU32
          storeU8  seedBuf 4 bump
          storeU64 seedsArr 0  seedBuf
          storeU64 seedsArr 8  4
          storeU64 seedsArr 16 keySeedPtr
          storeU64 seedsArr 24 32
          storeU64 seedsArr 32 (seedBuf + 4)
          storeU64 seedsArr 40 1
          storeU64 signersArr 0 seedsArr
          storeU64 signersArr 8 3)
        cpiExecTransferCheckedCopy tokProg sbuf amt dec (sbuf + 88)) := by
    rw [tokenTransferCheckedSigned_eq_copy]; simp only [solanaM_bind_assoc]
  rw [hSplit] at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨sbuf, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign104] at hAl; rcases hAl with ⟨hEq, rfl⟩
  have hNat : sbuf.toNat = s.stackSp.toNat - 104 := by
    rw [hEq]; exact u64_sub_toNat_noWrap (by change 104 ≤ s.stackSp.toNat; omega)
  have hHi : sbuf.toNat + 104 ≤ STACK_MEM_HI.toNat := by omega
  have hNW32 : sbuf.toNat + 32 ≤ 2 ^ 64 := by omega
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, a1, h1, k1⟩; rw [storeU64_ok_iff] at h1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, a2, h2, k2⟩; rw [storeU64_ok_iff] at h2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, a3, h3, k3⟩; rw [storeU64_ok_iff] at h3; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, a4, h4, k4⟩; rw [storeU64_ok_iff] at h4; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, sAcc, hSeeds, k14⟩; clear k4
  have hSpA4 : a4.stackSp = sbuf := by rw [(w64_meta h4).1, (w64_meta h3).1, (w64_meta h2).1, (w64_meta h1).1]
  have hCpiA4 : a4.cpiHandler = defaultCpiHandler := by
    rw [(w64_meta h4).2.1, (w64_meta h3).2.1, (w64_meta h2).2.1, (w64_meta h1).2.1]; exact hCpi
  have hCallerA4 : a4.callerProgramId = s.callerProgramId := by
    rw [(w64_meta h4).2.2.1, (w64_meta h3).2.2.1, (w64_meta h2).2.2.1, (w64_meta h1).2.2.1]
  have hSlotA4 : a4.slot = s.slot := by
    rw [(w64_meta h4).2.2.2, (w64_meta h3).2.2.2, (w64_meta h2).2.2.2, (w64_meta h1).2.2.2]
  have hOutA4 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → a4.mem x = s.mem x := fun x hx => by
    have hx32 : x.toNat < sbuf.toNat ∨ sbuf.toNat + 32 ≤ x.toNat := Or.inr (by omega)
    rw [w64_mem_out_off x h4 hNW32 (by decide) hx32, w64_mem_out_off x h3 hNW32 (by decide) hx32,
        w64_mem_out_off x h2 hNW32 (by decide) hx32, w64_mem_out_off x h1 hNW32 (by decide) hx32]
  rcases writePdaSigner3_readSeeds sbuf keySeedPtr pda tagU32 bump s a4 sAcc
      hHi hSpA4 hCpiA4 hCallerA4 hSlotA4 hOutA4 hPdaOk hKeyOk hSeeds with
    ⟨hSpA, hCpiA, hCallerA, hSlotA, hOutB, hOutA, hReadSeeds⟩
  have hRdA4 : ∀ p : UInt64, sbuf.toNat ≤ p.toNat → p.toNat + 8 ≤ sbuf.toNat + 32 →
      sAcc.readU64 p = a4.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => hOutB x (Or.inl (by unfold inSpanNat at hx; omega))
  have hO0 : (sbuf + 0).toNat = sbuf.toNat := by rw [u64_add_0]
  have hO8 : (sbuf + 8).toNat = sbuf.toNat + 8 := u64_add_toNat_noWrap (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hO16 : (sbuf + 16).toNat = sbuf.toNat + 16 := u64_add_toNat_noWrap (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have hO24 : (sbuf + 24).toNat = sbuf.toNat + 24 := u64_add_toNat_noWrap (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hRes := cpiExecTransferCheckedCopy_ok
    (PdaAuth := pdaDerive (pda3SeedsBytes tagU32 (readPubkey s keySeedPtr) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pda))
    tokProg src mint dst pda sbuf amt (sbuf + 88) dec s sAcc s'
    (by rw [hSpA, hNat]; omega) (by rw [hSpA, hNat]; omega)
    hCpiA hCallerA hSlotA
    (by rw [hRdA4 _ (by omega) (by omega),
            w64_rd_off_disj h4 hNW32 (by decide) (by omega) (Or.inl (by omega)),
            w64_rd_off_disj h3 hNW32 (by decide) (by omega) (Or.inl (by omega)),
            w64_rd_off_disj h2 hNW32 (by decide) (by omega) (Or.inl (by omega)), w64_rd_same h1])
    (by rw [hRdA4 _ (by omega) (by omega),
            w64_rd_off_disj h4 hNW32 (by decide) (by omega) (Or.inl (by omega)),
            w64_rd_off_disj h3 hNW32 (by decide) (by omega) (Or.inl (by omega)), w64_rd_same h2])
    (by rw [hRdA4 _ (by omega) (by omega),
            w64_rd_off_disj h4 hNW32 (by decide) (by omega) (Or.inl (by omega)), w64_rd_same h3])
    (by rw [hRdA4 _ (by omega) (by omega), w64_rd_same h4])
    hOutA hTok hSrcNeDst hSrcOk hDstOk hTokOk hPdaOk hSrcDstDisj hReadSeeds k14
  rcases hRes with ⟨hc1, hc2, hc3, hSt, hc4, hc5, hc6, hc7, hW0, hW2, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩
  have hStFull : StackStep s s' 448 := by
    have h1 : StackStep s sAcc 104 := by unfold StackStep; rw [hSpA, hNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
    exact (h1.trans hSt).mono (by omega)
  exact ⟨hc1, hc2, hc3, hStFull, hc4, hc5, hc6, hc7, hW0, hW2, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15⟩

/-! #### 2.1 System Program & `InitializeAccount3` CPI Specs (for `Op 0 InitDex`) -/

private theorem writePdaSigner3_frame (sbuf keySeedPtr : Ptr) (tagU32 : UInt32) (bump : UInt8)
    (s s' : SvmState) (r : Ptr) (hHi : sbuf.toNat + 72 ≤ STACK_MEM_HI.toNat)
    (h : (do
      let seedsArr := sbuf + 8
      let signersArr := sbuf + 56
      storeU32 sbuf 0 tagU32
      storeU8  sbuf 4 bump
      storeU64 seedsArr 0  sbuf
      storeU64 seedsArr 8  4
      storeU64 seedsArr 16 keySeedPtr
      storeU64 seedsArr 24 32
      storeU64 seedsArr 32 (sbuf + 4)
      storeU64 seedsArr 40 1
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 3
      return signersArr) s = .ok r s') :
    r = sbuf + 56 ∧ s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
    s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    ∀ x : UInt64, x.toNat < sbuf.toNat ∨ sbuf.toNat + 72 ≤ x.toNat → s'.mem x = s.mem x := by
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, b1, hb1, k1⟩; rw [storeU32_ok_iff] at hb1; clear h
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, b2, hb2, k2⟩; rw [storeU8_ok_iff] at hb2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, b3, hb3, k3⟩; rw [storeU64_ok_iff] at hb3; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, b4, hb4, k4⟩; rw [storeU64_ok_iff] at hb4; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, b5, hb5, k5⟩; rw [storeU64_ok_iff] at hb5; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, b6, hb6, k6⟩; rw [storeU64_ok_iff] at hb6; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, b7, hb7, k7⟩; rw [storeU64_ok_iff] at hb7; clear k6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨⟨⟩, b8, hb8, k8⟩; rw [storeU64_ok_iff] at hb8; clear k7
  rcases (bind_ok_iff _ _ _ _ _).mp k8 with ⟨⟨⟩, b9, hb9, k9⟩; rw [storeU64_ok_iff] at hb9; clear k8
  rcases (bind_ok_iff _ _ _ _ _).mp k9 with ⟨⟨⟩, b10, hb10, k10⟩; rw [storeU64_ok_iff] at hb10; clear k9
  rw [pure_ok_iff] at k10; rcases k10 with ⟨rfl, rfl⟩
  have hNW : sbuf.toNat + 72 ≤ 2 ^ 64 := Nat.le_trans hHi (Nat.le_of_lt hHiLt)
  refine ⟨rfl,
    by rw [(w64_meta hb10).1, (w64_meta hb9).1, (w64_meta hb8).1, (w64_meta hb7).1, (w64_meta hb6).1,
           (w64_meta hb5).1, (w64_meta hb4).1, (w64_meta hb3).1, (w8_meta hb2).1, (w32_meta hb1).1],
    by rw [(w64_meta hb10).2.1, (w64_meta hb9).2.1, (w64_meta hb8).2.1, (w64_meta hb7).2.1, (w64_meta hb6).2.1,
           (w64_meta hb5).2.1, (w64_meta hb4).2.1, (w64_meta hb3).2.1, (w8_meta hb2).2.1, (w32_meta hb1).2.1],
    by rw [(w64_meta hb10).2.2.1, (w64_meta hb9).2.2.1, (w64_meta hb8).2.2.1, (w64_meta hb7).2.2.1, (w64_meta hb6).2.2.1,
           (w64_meta hb5).2.2.1, (w64_meta hb4).2.2.1, (w64_meta hb3).2.2.1, (w8_meta hb2).2.2.1, (w32_meta hb1).2.2.1],
    by rw [(w64_meta hb10).2.2.2, (w64_meta hb9).2.2.2, (w64_meta hb8).2.2.2, (w64_meta hb7).2.2.2, (w64_meta hb6).2.2.2,
           (w64_meta hb5).2.2.2, (w64_meta hb4).2.2.2, (w64_meta hb3).2.2.2, (w8_meta hb2).2.2.2, (w32_meta hb1).2.2.2],
    fun x hx => ?_⟩
  rw [w64_mem_out_off2 x hb10 hNW (by decide) hx,
      w64_mem_out_off2 x hb9 hNW (by decide) hx,
      w64_mem_out_off2 x hb8 hNW (by decide) hx,
      w64_mem_out_off2 x hb7 hNW (by decide) hx,
      w64_mem_out_off2 x hb6 hNW (by decide) hx,
      w64_mem_out_off2 x hb5 hNW (by decide) hx,
      w64_mem_out_off2 x hb4 hNW (by decide) hx,
      w64_mem_out_off2 x hb3 hNW (by decide) hx,
      w8_mem_out_off x hb2 hNW (by decide) hx,
      w32_mem_out_off x hb1 hNW (by decide) hx]

private theorem cpi_systemTransfer_ok
    (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hFromOk : ACC_MEM_LO.toNat ≤ fromAcc.toNat ∧ fromAcc.toNat + 88 < 2 ^ 64)
    (hToOk : ACC_MEM_LO.toNat ≤ toAcc.toNat ∧ toAcc.toNat + 88 < 2 ^ 64)
    (hDisj : fromAcc.toNat + 88 ≤ toAcc.toNat ∨ toAcc.toNat + 88 ≤ fromAcc.toNat)
    (hOk : CPI.systemTransfer sysProg fromAcc toAcc lamports s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 200 ∧
    s.readU64 (fromAcc + ABI.accDataLenOffset) = 0 ∧
    accOwner s fromAcc = Pubkey.zero ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (fromAcc + ABI.accLamportsOffset) 8 x →
      ¬ inSpan (toAcc + ABI.accLamportsOffset) 8 x →
      s'.mem x = s.mem x := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign200 : ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 := by decide
  unfold CPI.systemTransfer at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign200] at hAl; rcases hAl with ⟨hBufEq, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 200 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hBufHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hOff : ∀ c : UInt64, c.toNat ≤ 200 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, d1, hd1, k1⟩; rw [storeU32_ok_iff] at hd1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, d2, hd2, k2⟩; rw [storeU64_ok_iff] at hd2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, m1, hm1, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, m2, hm2, k4⟩; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, a1, ha1, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, a2, ha2, k6⟩; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, sMid, hix, k7⟩; clear k6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨rc, sSys, hSysCall, hReq⟩; clear k7
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst s'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hOff 40 (by decide)
  have hB56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [u64_add_assoc]; exact hOff 56 (by decide)
  have hB72 : (buf + 72).toNat = buf.toNat + 72 := hOff 72 (by decide)
  have hB128 : (buf + 72 + 56).toNat = buf.toNat + 128 := by rw [u64_add_assoc]; exact hOff 128 (by decide)
  have hB184 : (buf + 184).toNat = buf.toNat + 184 := hOff 184 (by decide)
  have hB188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by rw [u64_add_assoc]; exact hOff 188 (by decide)
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm2
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
      sMid.callerProgramId = s.callerProgramId ∧ sMid.slot = s.slot :=
    ⟨by rw [wix.1, wa2.1, wa1.1, wm2.1, wm1.1, (w64_meta hd2).1, (w32_meta hd1).1],
     by rw [wix.2.1, wa2.2.1, wa1.2.1, wm2.2.1, wm1.2.1, (w64_meta hd2).2.1, (w32_meta hd1).2.1]; exact hCpi,
     by rw [wix.2.2.1, wa2.2.2.1, wa1.2.2.1, wm2.2.2.1, wm1.2.2.1, (w64_meta hd2).2.2.1, (w32_meta hd1).2.2.1],
     by rw [writeInstruction_slot hix, writeAccountInfo_slot ha2, writeAccountInfo_slot ha1,
            writeMeta_slot hm2, writeMeta_slot hm1, (w64_meta hd2).2.2.2, (w32_meta hd1).2.2.2]⟩
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa2.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w64_mem_out x hd2 (by omega) (by omega),
        w32_mem_out x hd1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)]
  have hAccM2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m2.mem x = s.mem x := fun x hx => by
    rw [wm2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w64_mem_out x hd2 (by omega) (by omega),
        w32_mem_out x hd1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)]
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid sSys hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 184 := by
    change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by
    change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 2 := by
    rw [hInvData, memReadU32_eq_readU32]
    rw [readU32_eq_of_mem_agree (s2 := d1) (by omega) (fun x hx => by
      rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa2.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wm2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          hd2, mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpanNat at hx; unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)]),
      hd1, u64_add_0, readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hSys
  have hInfosDef : inv.infos = decodeCpiInfos sMid.mem (buf + 72) 2 := rfl
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 72, keyPtr := memReadU64 sMid.mem (buf + 72),
      lamportsPtr := memReadU64 sMid.mem (buf + 72 + 8), dataLen := memReadU64 sMid.mem (buf + 72 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 72 + 24), ownerPtr := memReadU64 sMid.mem (buf + 72 + 32),
      isSigner := sMid.mem (buf + 72 + 48) != 0, isWritable := sMid.mem (buf + 72 + 49) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := buf + 72 + 56, keyPtr := memReadU64 sMid.mem (buf + 72 + 56),
      lamportsPtr := memReadU64 sMid.mem (buf + 72 + 56 + 8), dataLen := memReadU64 sMid.mem (buf + 72 + 56 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 72 + 56 + 24), ownerPtr := memReadU64 sMid.mem (buf + 72 + 56 + 32),
      isSigner := sMid.mem (buf + 72 + 56 + 48) != 0, isWritable := sMid.mem (buf + 72 + 56 + 49) != 0 }
  have hInfos : inv.infos = [i0, i1] := by rw [hInfosDef]; rfl
  have hOffI : ∀ (p c : UInt64), p.toNat + 56 ≤ 2 ^ 64 → c.toNat ≤ 50 → (p + c).toNat = p.toNat + c.toNat :=
    fun p c hp hc => u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hMidA1 : ∀ p : UInt64, buf.toNat + 72 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 123 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => by
      rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa2.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]
  have hMidA2 : ∀ p : UInt64, buf.toNat + 128 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 179 → sMid.readU64 p = a2.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => by
      rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]
  have hi0Lam : i0.lamportsPtr = fromAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI _ 8 (by omega) (by decide)]; omega) (by rw [hOffI _ 8 (by omega) (by decide)]; omega), wa1.2.2.2.2.2.1]
  have hi0DL : i0.dataLen = s.readU64 (fromAcc + ABI.accDataLenOffset) := by
    have hDL : m2.readU64 (fromAcc + ABI.accDataLenOffset) = s.readU64 (fromAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        (fun x hx => hAccM2 x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; omega))
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI _ 16 (by omega) (by decide)]; omega) (by rw [hOffI _ 16 (by omega) (by decide)]; omega), wa1.2.2.2.2.2.2.1, hDL]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr fromAcc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI _ 32 (by omega) (by decide)]; omega) (by rw [hOffI _ 32 (by omega) (by decide)]; omega), wa1.2.2.2.2.2.2.2.2.1]
  have hi1Lam : i1.lamportsPtr = toAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA2 _ (by rw [hOffI _ 8 (by omega) (by decide)]; omega) (by rw [hOffI _ 8 (by omega) (by decide)]; omega), wa2.2.2.2.2.2.1]
  have hFL : (fromAcc + ABI.accLamportsOffset).toNat = fromAcc.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hTL : (toAcc + ABI.accLamportsOffset).toNat = toAcc.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hFr := defaultCpiHandler_systemTransfer_frame_ok sMid.mem propMem inv i0 i1 []
    hIsSys (by rw [hInvDLen]; decide) hInvOp hInfos
    (by rw [hi0Lam, hi1Lam]; unfold spansDisjoint; rw [hFL, hTL]; rcases hDisj with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rw [hi0Lam, hFL]; omega) (by rw [hi1Lam, hTL]; omega) hCall
  rcases hFr with ⟨_, _, _, hDL0, hOwn0, _, _, _, _, hFrame⟩
  have hFromOwn : accOwner s fromAcc = Pubkey.zero := by
    have h1 := (memIsZero32_iff_readPubkey sMid i0.ownerPtr).mp hOwn0
    rw [hi0Own, readPubkey_eq_of_mem_agree (s2 := s) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
    exact h1
  refine ⟨hCpiPost.trans hMidMeta.2.1, hCallerPost.trans hMidMeta.2.2.1, hSlotPost.trans hMidMeta.2.2.2,
    by unfold StackStep; rw [hSpPost, hMidMeta.1, hBufNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hi0DL.symm.trans hDL0, hFromOwn, fun x hx hNF hNT => ?_⟩
  rw [hMemPost x, hFrame x (fun h => h.elim (fun h1 => hNF (hi0Lam ▸ h1)) (fun h2 => hNT (hi1Lam ▸ h2))), ite_self]
  exact hMidOutAcc x hx

private theorem cpi_systemAllocateSigned_ok
    (sysProg pdaAcc : AccountView) (space : UInt64) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (s s' : SvmState)
    (hSpLo : 200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pdaAcc.toNat ∧ pdaAcc.toNat + 88 + space.toNat < 2 ^ 64)
    (hOk : CPI.systemAllocateSigned sysProg pdaAcc space tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 200 ∧
    s.readU64 (pdaAcc + ABI.accDataLenOffset) = 0 ∧
    accOwner s pdaAcc = Pubkey.zero ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (pdaAcc + ABI.accDataLenOffset) 8 x →
      ¬ inSpanNat (AccountView.dataPtr pdaAcc) space.toNat x →
      s'.mem x = s.mem x := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign200 : ((200 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 200 := by decide
  unfold CPI.systemAllocateSigned at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign200] at hAl; rcases hAl with ⟨hBufEq, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 200 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 200 ≤ s.stackSp.toNat; omega)
  have hBufHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat := by omega
  have hOff : ∀ c : UInt64, c.toNat ≤ 200 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, d1, hd1, k1⟩; rw [storeU32_ok_iff] at hd1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, d2, hd2, k2⟩; rw [storeU64_ok_iff] at hd2; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, m1, hm1, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, a1, ha1, k4⟩; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, i1s, hix, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨signersArr, sMid, hSeeds, k6⟩; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨rc, sSys, hSysCall, hReq⟩; clear k6
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst s'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hOff 40 (by decide)
  have hB56 : (buf + 56).toNat = buf.toNat + 56 := hOff 56 (by decide)
  have hB112 : (buf + 112).toNat = buf.toNat + 112 := hOff 112 (by decide)
  have hB128 : (buf + 128).toNat = buf.toNat + 128 := hOff 128 (by decide)
  have hB116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by rw [u64_add_assoc]; exact hOff 116 (by decide)
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have ws3 := writePdaSigner3_frame (buf + 128) keySeedPtr tagU32 bump i1s sMid signersArr (by omega) hSeeds
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
      sMid.callerProgramId = s.callerProgramId ∧ sMid.slot = s.slot :=
    ⟨by rw [ws3.2.1, wix.1, wa1.1, wm1.1, (w64_meta hd2).1, (w32_meta hd1).1],
     by rw [ws3.2.2.1, wix.2.1, wa1.2.1, wm1.2.1, (w64_meta hd2).2.1, (w32_meta hd1).2.1]; exact hCpi,
     by rw [ws3.2.2.2.1, wix.2.2.1, wa1.2.2.1, wm1.2.2.1, (w64_meta hd2).2.2.1, (w32_meta hd1).2.2.1],
     by rw [ws3.2.2.2.2.1, writeInstruction_slot hix, writeAccountInfo_slot ha1,
            writeMeta_slot hm1, (w64_meta hd2).2.2.2, (w32_meta hd1).2.2.2]⟩
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    rw [ws3.2.2.2.2.2 x (Or.inr (by omega)),
        wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w64_mem_out x hd2 (by omega) (by omega),
        w32_mem_out x hd1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)]
  have hAccM1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m1.mem x = s.mem x := fun x hx => by
    rw [wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w64_mem_out x hd2 (by omega) (by omega),
        w32_mem_out x hd1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)]
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 56) 1 signersArr 1 sMid sSys hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 56) 1 signersArr 1 sMid.callerProgramId sMid.txDataAllocated
  have hMidI1 : ∀ p : UInt64, buf.toNat ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 128 → sMid.readU64 p = i1s.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega))
  have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64, hMidI1 _ (by omega) (by omega)]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 112 := by
    change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64, hMidI1 _ (by rw [hOff 24 (by decide)]; omega) (by rw [hOff 24 (by decide)]; omega)]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 12 := by
    change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64, hMidI1 _ (by rw [hOff 32 (by decide)]; omega) (by rw [hOff 32 (by decide)]; omega)]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 8 := by
    rw [hInvData, memReadU32_eq_readU32]
    rw [readU32_eq_of_mem_agree (s2 := d1) (by omega) (fun x hx => by
      rw [ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega)),
          wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          hd2, mem_writeU64_outside_span _ _ x _ (by omega) (by unfold inSpanNat at hx; unfold inSpan; omega)]),
      hd1, u64_add_0, readU32_writeU32_same]
  have hInvSp : memReadU64 sMid.mem (inv.dataPtr + 4) = space := by
    rw [hInvData, memReadU64_eq_readU64]
    rw [readU64_eq_of_mem_agree (s2 := d2) (by omega) (fun x hx => by
      rw [ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega)),
          wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]),
      hd2, SvmState.readU64_writeU64_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hSys
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 56, keyPtr := memReadU64 sMid.mem (buf + 56),
      lamportsPtr := memReadU64 sMid.mem (buf + 56 + 8), dataLen := memReadU64 sMid.mem (buf + 56 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 56 + 24), ownerPtr := memReadU64 sMid.mem (buf + 56 + 32),
      isSigner := sMid.mem (buf + 56 + 48) != 0, isWritable := sMid.mem (buf + 56 + 49) != 0 }
  have hInfos : inv.infos = [i0] := rfl
  have hOffI : ∀ c : UInt64, c.toNat ≤ 50 → (buf + 56 + c).toNat = buf.toNat + 56 + c.toNat :=
    fun c hc => by rw [u64_add_toNat_noWrap (by omega), hB56]
  have hMidA1 : ∀ p : UInt64, buf.toNat + 56 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 107 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => by
      rw [ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega)),
          wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]
  have hi0Lam : i0.lamportsPtr = pdaAcc + ABI.accLamportsOffset := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 8 (by decide)]; omega) (by rw [hOffI 8 (by decide)]; omega), wa1.2.2.2.2.2.1]
  have hi0DL : i0.dataLen = s.readU64 (pdaAcc + ABI.accDataLenOffset) := by
    have hDL : m1.readU64 (pdaAcc + ABI.accDataLenOffset) = s.readU64 (pdaAcc + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        (fun x hx => hAccM1 x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; omega))
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 16 (by decide)]; omega) (by rw [hOffI 16 (by decide)]; omega), wa1.2.2.2.2.2.2.1, hDL]
  have hi0DP : i0.dataPtr = AccountView.dataPtr pdaAcc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 24 (by decide)]; omega) (by rw [hOffI 24 (by decide)]; omega), wa1.2.2.2.2.2.2.2.1]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr pdaAcc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 32 (by decide)]; omega) (by rw [hOffI 32 (by decide)]; omega), wa1.2.2.2.2.2.2.2.2.1]
  have hLam8Eq : i0.lamportsPtr + 8 = pdaAcc + ABI.accDataLenOffset := by
    rw [hi0Lam, u64_add_assoc]; rfl
  have hP80 : (pdaAcc + ABI.accDataLenOffset).toNat = pdaAcc.toNat + 80 :=
    u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hPD := dataPtr_toNat_of_lt (a := pdaAcc) (by omega)
  have hFr := defaultCpiHandler_systemAllocate_frame_ok sMid.mem propMem inv i0 []
    hIsSys (by rw [hInvDLen]; decide) hInvOp hInfos
    (by change (buf + 56 + 16).toNat + 8 ≤ _; rw [hOffI 16 (by decide)]; omega)
    (by rw [hLam8Eq, hP80]; omega)
    (by rw [hi0DP, hInvSp, hPD]; omega) hCall
  rcases hFr with ⟨_, _, hDL0, hOwn0, _, _, _, hFrame⟩
  have hPdaOwn : accOwner s pdaAcc = Pubkey.zero := by
    have h1 := (memIsZero32_iff_readPubkey sMid i0.ownerPtr).mp hOwn0
    rw [hi0Own, readPubkey_eq_of_mem_agree (s2 := s) (by rw [ownerPtr_toNat_of_lt (by omega)]; omega)
      (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
    exact h1
  refine ⟨hCpiPost.trans hMidMeta.2.1, hCallerPost.trans hMidMeta.2.2.1, hSlotPost.trans hMidMeta.2.2.2,
    by unfold StackStep; rw [hSpPost, hMidMeta.1, hBufNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hi0DL.symm.trans hDL0, hPdaOwn, fun x hx hNL hND => ?_⟩
  rw [hMemPost x, hFrame x (fun h => by
    rcases h with h1 | h2 | h3
    · unfold inSpan at h1; change (buf + 56 + 16).toNat ≤ x.toNat ∧ _ at h1
      rw [hOffI 16 (by decide)] at h1; have : (8 : UInt64).toNat = 8 := rfl; omega
    · rw [hLam8Eq] at h2; exact hNL h2
    · rw [hi0DP, hInvSp] at h3; exact hND h3), ite_self]
  exact hMidOutAcc x hx

private theorem cpi_systemAssignSigned_ok
    (sysProg pdaAcc : AccountView) (newOwnerKeyPtr : Ptr) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8)
    (s s' : SvmState)
    (hSpLo : 224 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSys : accKey s sysProg = Pubkey.zero)
    (hSysOk : ACC_MEM_LO.toNat ≤ sysProg.toNat ∧ sysProg.toNat + 88 < 2 ^ 64)
    (hPdaOk : ACC_MEM_LO.toNat ≤ pdaAcc.toNat ∧ pdaAcc.toNat + 88 < 2 ^ 64)
    (hNewOk : ACC_MEM_LO.toNat ≤ newOwnerKeyPtr.toNat ∧ newOwnerKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hOk : CPI.systemAssignSigned sysProg pdaAcc newOwnerKeyPtr tagU32 keySeedPtr bump s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 224 ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.ownerPtr pdaAcc) 32 x →
      s'.mem x = s.mem x := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign224 : ((224 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 224 := by decide
  unfold CPI.systemAssignSigned at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign224] at hAl; rcases hAl with ⟨hBufEq, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 224 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 224 ≤ s.stackSp.toNat; omega)
  have hBufHi : buf.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hOff : ∀ c : UInt64, c.toNat ≤ 224 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, d1, hd1, k1⟩; rw [storeU32_ok_iff] at hd1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, d2, hd2, k2⟩; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, m1, hm1, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, a1, ha1, k4⟩; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, i1s, hix, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨signersArr, sMid, hSeeds, k6⟩; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨rc, sSys, hSysCall, hReq⟩; clear k6
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst s'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hOff 40 (by decide)
  have hB56 : (buf + 56).toNat = buf.toNat + 56 := hOff 56 (by decide)
  have hB112 : (buf + 112).toNat = buf.toNat + 112 := hOff 112 (by decide)
  have hB152 : (buf + 152).toNat = buf.toNat + 152 := hOff 152 (by decide)
  have hB116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by rw [u64_add_assoc]; exact hOff 116 (by decide)
  have wpc := pubkeyCopy_ok_spec (buf + 112 + 4) newOwnerKeyPtr d1 d2 (by omega) hNewOk.2 hd2
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have ws3 := writePdaSigner3_frame (buf + 152) keySeedPtr tagU32 bump i1s sMid signersArr (by omega) hSeeds
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
      sMid.callerProgramId = s.callerProgramId ∧ sMid.slot = s.slot :=
    ⟨by rw [ws3.2.1, wix.1, wa1.1, wm1.1, wpc.1, (w32_meta hd1).1],
     by rw [ws3.2.2.1, wix.2.1, wa1.2.1, wm1.2.1, wpc.2.1, (w32_meta hd1).2.1]; exact hCpi,
     by rw [ws3.2.2.2.1, wix.2.2.1, wa1.2.2.1, wm1.2.2.1, wpc.2.2.1, (w32_meta hd1).2.2.1],
     by rw [ws3.2.2.2.2.1, writeInstruction_slot hix, writeAccountInfo_slot ha1,
            writeMeta_slot hm1, wpc.2.2.2.2.1, (w32_meta hd1).2.2.2]⟩
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    rw [ws3.2.2.2.2.2 x (Or.inr (by omega)),
        wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wpc.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w32_mem_out x hd1 (by rw [u64_add_0]; omega) (by rw [u64_add_0]; omega)]
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 56) 1 signersArr 1 sMid sSys hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 56) 1 signersArr 1 sMid.callerProgramId sMid.txDataAllocated
  have hMidI1 : ∀ p : UInt64, buf.toNat ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 152 → sMid.readU64 p = i1s.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega))
  have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr sysProg := by
    change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64, hMidI1 _ (by omega) (by omega)]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 112 := by
    change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64, hMidI1 _ (by rw [hOff 24 (by decide)]; omega) (by rw [hOff 24 (by decide)]; omega)]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 36 := by
    change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64, hMidI1 _ (by rw [hOff 32 (by decide)]; omega) (by rw [hOff 32 (by decide)]; omega)]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : memReadU32 sMid.mem inv.dataPtr = 1 := by
    rw [hInvData, memReadU32_eq_readU32]
    rw [readU32_eq_of_mem_agree (s2 := d1) (by omega) (fun x hx => by
      rw [ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega)),
          wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wpc.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]),
      hd1, u64_add_0, readU32_writeU32_same]
  have hIsSys : isSystemProgInv sMid.mem inv := by
    rw [isSystemProgInv_iff_readPubkey, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hSys
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 56, keyPtr := memReadU64 sMid.mem (buf + 56),
      lamportsPtr := memReadU64 sMid.mem (buf + 56 + 8), dataLen := memReadU64 sMid.mem (buf + 56 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 56 + 24), ownerPtr := memReadU64 sMid.mem (buf + 56 + 32),
      isSigner := sMid.mem (buf + 56 + 48) != 0, isWritable := sMid.mem (buf + 56 + 49) != 0 }
  have hInfos : inv.infos = [i0] := rfl
  have hOffI : ∀ c : UInt64, c.toNat ≤ 50 → (buf + 56 + c).toNat = buf.toNat + 56 + c.toNat :=
    fun c hc => by rw [u64_add_toNat_noWrap (by omega), hB56]
  have hMidA1 : ∀ p : UInt64, buf.toNat + 56 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 107 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => by
      rw [ws3.2.2.2.2.2 x (Or.inl (by unfold inSpanNat at hx; omega)),
          wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr pdaAcc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 32 (by decide)]; omega) (by rw [hOffI 32 (by decide)]; omega), wa1.2.2.2.2.2.2.2.2.1]
  have hFr := defaultCpiHandler_systemAssign_exact_ok sMid.mem propMem inv i0 []
    hIsSys (by rw [hInvDLen]; decide) hInvOp hInfos hCall
  refine ⟨hCpiPost.trans hMidMeta.2.1, hCallerPost.trans hMidMeta.2.2.1, hSlotPost.trans hMidMeta.2.2.2,
    by unfold StackStep; rw [hSpPost, hMidMeta.1, hBufNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    fun x hx hNOwn => ?_⟩
  have hPropEq : propMem x = sMid.mem x := by
    rcases hFr with ⟨_, hEq⟩ | ⟨_, _, _, _, hOut⟩
    · rw [hEq]
    · exact hOut (by rw [hi0Own, ownerPtr_toNat_of_lt (by omega)]; omega) x (by rw [hi0Own]; exact hNOwn)
  rw [hMemPost x, hPropEq, ite_self]
  exact hMidOutAcc x hx

private theorem cpi_tokenInitializeAccount3_ok
    (tokProg acc mint : AccountView) (ownerKeyPtr : Ptr) (s s' : SvmState)
    (hSpLo : 224 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hTok : accKey s tokProg = splTokenProgId)
    (hTokOk : ACC_MEM_LO.toNat ≤ tokProg.toNat ∧ tokProg.toNat + 88 < 2 ^ 64)
    (hAccOk : ACC_MEM_LO.toNat ≤ acc.toNat ∧ acc.toNat + 88 + SPL_TOKEN_SIZE.toNat < 2 ^ 64)
    (hOwnOk : ACC_MEM_LO.toNat ≤ ownerKeyPtr.toNat ∧ ownerKeyPtr.toNat + 32 ≤ 2 ^ 64)
    (hOk : CPI.tokenInitializeAccount3 tokProg acc mint ownerKeyPtr s = .ok () s') :
    s'.cpiHandler = defaultCpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot ∧
    StackStep s s' 224 ∧
    accOwner s acc = splTokenProgId ∧
    s.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr acc) 165 x →
      s'.mem x = s.mem x := by
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hAlign224 : ((224 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 224 := by decide
  unfold CPI.tokenInitializeAccount3 at hOk
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨buf, s0, hAl, k0⟩; clear hOk
  rw [stackAlloc_ok_iff, hAlign224] at hAl; rcases hAl with ⟨hBufEq, rfl⟩
  have hBufNat : buf.toNat = s.stackSp.toNat - 224 := by
    rw [hBufEq]; exact u64_sub_toNat_noWrap (by change 224 ≤ s.stackSp.toNat; omega)
  have hBufHi : buf.toNat + 224 ≤ STACK_MEM_HI.toNat := by omega
  have hOff : ∀ c : UInt64, c.toNat ≤ 224 → (buf + c).toNat = buf.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp k0 with ⟨⟨⟩, d1, hd1, k1⟩; rw [storeU8_ok_iff] at hd1; clear k0
  rcases (bind_ok_iff _ _ _ _ _).mp k1 with ⟨⟨⟩, d2, hd2, k2⟩; clear k1
  rcases (bind_ok_iff _ _ _ _ _).mp k2 with ⟨⟨⟩, m1, hm1, k3⟩; clear k2
  rcases (bind_ok_iff _ _ _ _ _).mp k3 with ⟨⟨⟩, m2, hm2, k4⟩; clear k3
  rcases (bind_ok_iff _ _ _ _ _).mp k4 with ⟨⟨⟩, a1, ha1, k5⟩; clear k4
  rcases (bind_ok_iff _ _ _ _ _).mp k5 with ⟨⟨⟩, a2, ha2, k6⟩; clear k5
  rcases (bind_ok_iff _ _ _ _ _).mp k6 with ⟨⟨⟩, sMid, hix, k7⟩; clear k6
  rcases (bind_ok_iff _ _ _ _ _).mp k7 with ⟨rc, sSys, hSysCall, hReq⟩; clear k7
  rw [require_ok_iff] at hReq; rcases hReq with ⟨hRcB, hs'⟩; subst s'
  have hRc0 : rc = 0 := beq_iff_eq.mp hRcB; subst hRc0
  have hB40 : (buf + 40).toNat = buf.toNat + 40 := hOff 40 (by decide)
  have hB56 : (buf + 40 + 16).toNat = buf.toNat + 56 := by rw [u64_add_assoc]; exact hOff 56 (by decide)
  have hB72 : (buf + 72).toNat = buf.toNat + 72 := hOff 72 (by decide)
  have hB128 : (buf + 72 + 56).toNat = buf.toNat + 128 := by rw [u64_add_assoc]; exact hOff 128 (by decide)
  have hB184 : (buf + 184).toNat = buf.toNat + 184 := hOff 184 (by decide)
  have hB185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by rw [u64_add_assoc]; exact hOff 185 (by decide)
  have wpc := pubkeyCopy_ok_spec (buf + 184 + 1) ownerKeyPtr d1 d2 (by omega) hOwnOk.2 hd2
  have wm1 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm1
  have wm2 := writeMeta_ok_spec _ _ _ _ _ _ (by omega) hm2
  have wa1 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha1
  have wa2 := writeAccountInfo_ok_spec _ _ _ _ (by omega) ha2
  have wix := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by omega) hix
  have hMidMeta : sMid.stackSp = buf ∧ sMid.cpiHandler = defaultCpiHandler ∧
      sMid.callerProgramId = s.callerProgramId ∧ sMid.slot = s.slot :=
    ⟨by rw [wix.1, wa2.1, wa1.1, wm2.1, wm1.1, wpc.1, (w8_meta hd1).1],
     by rw [wix.2.1, wa2.2.1, wa1.2.1, wm2.2.1, wm1.2.1, wpc.2.1, (w8_meta hd1).2.1]; exact hCpi,
     by rw [wix.2.2.1, wa2.2.2.1, wa1.2.2.1, wm2.2.2.1, wm1.2.2.1, wpc.2.2.1, (w8_meta hd1).2.2.1],
     by rw [writeInstruction_slot hix, writeAccountInfo_slot ha2, writeAccountInfo_slot ha1,
            writeMeta_slot hm2, writeMeta_slot hm1, wpc.2.2.2.2.1, (w8_meta hd1).2.2.2]⟩
  have hMidOutAcc : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sMid.mem x = s.mem x := fun x hx => by
    rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa2.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wa1.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wpc.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w8_mem_out x hd1 (by rw [u64_add_0]; omega)]
  have hAccM2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → m2.mem x = s.mem x := fun x hx => by
    rw [wm2.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega), wm1.2.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        wpc.2.2.2.2.2.2 x (by unfold inSpanNat; omega),
        w8_mem_out x hd1 (by rw [u64_add_0]; omega)]
  obtain ⟨_, _, _, propMem, hCall, hSpPost, hCpiPost, hCallerPost, hSlotPost, hMemPost⟩ :=
    sysInvokeSignedC_ok0_elim buf (buf + 72) 2 0 0 sMid sSys hSysCall
  rw [hMidMeta.2.1] at hCall
  let inv := decodeCpiInvocation sMid.mem buf (buf + 72) 2 0 0 sMid.callerProgramId sMid.txDataAllocated
  have hInvProg : inv.progKeyPtr = AccountView.keyPtr tokProg := by
    change memReadU64 sMid.mem buf = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.1
  have hInvData : inv.dataPtr = buf + 184 := by
    change memReadU64 sMid.mem (buf + 24) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.1
  have hInvDLen : inv.dataLen = 33 := by
    change memReadU64 sMid.mem (buf + 32) = _; rw [memReadU64_eq_readU64]; exact wix.2.2.2.2.2.2.2.2.1
  have hInvOp : sMid.mem inv.dataPtr = 18 := by
    rw [hInvData, wix.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        wa2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        wa1.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        wm2.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        wm1.2.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        wpc.2.2.2.2.2.2 _ (by unfold inSpanNat; omega),
        hd1, u64_add_0, mem_writeU8_same]
  have hIsTok : isSplTokenV1Inv sMid.mem inv := by
    rw [isSplTokenV1Inv_iff_readPubkey, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))]
    exact hTok
  let i0 : CpiAccountInfo :=
    { infoPtr := buf + 72, keyPtr := memReadU64 sMid.mem (buf + 72),
      lamportsPtr := memReadU64 sMid.mem (buf + 72 + 8), dataLen := memReadU64 sMid.mem (buf + 72 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 72 + 24), ownerPtr := memReadU64 sMid.mem (buf + 72 + 32),
      isSigner := sMid.mem (buf + 72 + 48) != 0, isWritable := sMid.mem (buf + 72 + 49) != 0 }
  let i1 : CpiAccountInfo :=
    { infoPtr := buf + 72 + 56, keyPtr := memReadU64 sMid.mem (buf + 72 + 56),
      lamportsPtr := memReadU64 sMid.mem (buf + 72 + 56 + 8), dataLen := memReadU64 sMid.mem (buf + 72 + 56 + 16),
      dataPtr := memReadU64 sMid.mem (buf + 72 + 56 + 24), ownerPtr := memReadU64 sMid.mem (buf + 72 + 56 + 32),
      isSigner := sMid.mem (buf + 72 + 56 + 48) != 0, isWritable := sMid.mem (buf + 72 + 56 + 49) != 0 }
  have hInfos : inv.infos = [i0, i1] := rfl
  have hOffI : ∀ c : UInt64, c.toNat ≤ 50 → (buf + 72 + c).toNat = buf.toNat + 72 + c.toNat :=
    fun c hc => by rw [u64_add_toNat_noWrap (by omega), hB72]
  have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hMidA1 : ∀ p : UInt64, buf.toNat + 72 ≤ p.toNat → p.toNat + 8 ≤ buf.toNat + 123 → sMid.readU64 p = a1.readU64 p := fun p hp1 hp2 =>
    readU64_eq_of_mem_agree (by omega) fun x hx => by
      rw [wix.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega),
          wa2.2.2.2.2.2.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; omega)]
  have hi0DL : i0.dataLen = s.readU64 (acc + ABI.accDataLenOffset) := by
    have hDL : m2.readU64 (acc + ABI.accDataLenOffset) = s.readU64 (acc + ABI.accDataLenOffset) :=
      readU64_eq_of_mem_agree (by rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        (fun x hx => hAccM2 x (by unfold inSpanNat at hx; rw [u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)] at hx; omega))
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 16 (by decide)]; omega) (by rw [hOffI 16 (by decide)]; omega), wa1.2.2.2.2.2.2.1, hDL]
  have hi0DP : i0.dataPtr = AccountView.dataPtr acc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 24 (by decide)]; omega) (by rw [hOffI 24 (by decide)]; omega), wa1.2.2.2.2.2.2.2.1]
  have hi0Own : i0.ownerPtr = AccountView.ownerPtr acc := by
    change memReadU64 sMid.mem _ = _; rw [memReadU64_eq_readU64, hMidA1 _ (by rw [hOffI 32 (by decide)]; omega) (by rw [hOffI 32 (by decide)]; omega), wa1.2.2.2.2.2.2.2.2.1]
  have hPD := dataPtr_toNat_of_lt (a := acc) (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
  have hFr := defaultCpiHandler_splInitializeAccount3_frame_ok sMid.mem propMem inv i0 i1 []
    hIsTok (by rw [hInvDLen]; decide) hInvOp hInfos
    (by rw [hi0DP, hPD]; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega) hCall
  rcases hFr with ⟨_, hAccOwnM, _, hAccSzM, _, _, _, _, _, _, _, hFrame⟩
  have hAccOwn0 : accOwner s acc = splTokenProgId := by
    have h1 := (memEq32_iff_readPubkey sMid i0.ownerPtr inv.progKeyPtr).mp hAccOwnM
    rw [hi0Own, hInvProg,
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [ownerPtr_toNat_of_lt (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)]; have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [ownerPtr_toNat_of_lt (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)] at hx; omega)),
        readPubkey_eq_of_mem_agree (s2 := s) (by rw [keyPtr_toNat_of_lt (by omega)]; omega)
          (fun x hx => hMidOutAcc x (by unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; omega))] at h1
    exact h1.trans hTok
  refine ⟨hCpiPost.trans hMidMeta.2.1, hCallerPost.trans hMidMeta.2.2.1, hSlotPost.trans hMidMeta.2.2.2,
    by unfold StackStep; rw [hSpPost, hMidMeta.1, hBufNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩,
    hAccOwn0, hi0DL.symm.trans hAccSzM, fun x hx hND => ?_⟩
  rw [hMemPost x, hFrame x (by rw [hi0DP]; exact hND), ite_self]
  exact hMidOutAcc x hx

/-! ===========================================================================
    SECTION 3: NON-SPL OPCODES (`Op 5 InitPortfolio`, `Op 4 UpdateOracle`,
               `Op 2 CreateMarket`, `Op 0 InitDex`)
    =========================================================================== -/

/-! #### 3.0 Compact Slot Bridge Helpers -/

private theorem ite_pure_ok_iff {c : Prop} [Decidable c] {m : SolanaM Unit} {s s1 : SvmState} :
    (if c then m else pure ()) s = .ok () s1 ↔ (c ∧ m s = .ok () s1) ∨ (¬ c ∧ s1 = s) := by
  by_cases hc : c
  · simp [hc]
  · simp [hc, pure_ok_iff]

private theorem pureM_prog_checkFreshAccount (acc : AccountView) (progId exactLen : UInt64) :
    PureM (Program.checkFreshAccount acc progId exactLen) :=
  fun s _ s' h => ((prog_checkFreshAccount_ok_iff acc progId exactLen s s').mp h).2.2.2.2

private theorem pureM_prog_checkSysProg (sysProg : AccountView) :
    PureM (Program.checkSysProg sysProg) :=
  fun s _ s' h => ((prog_checkSysProg_ok_iff sysProg s s').mp h).2

private theorem slot_checked_live4
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} {magic : UInt32} (h4 : 4 ≤ exactLen.toNat)
    (hChk : Program.checkOwnedMagic (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
      exactLen magic (serializeTx c metas signers ix progId) =
      .ok () (serializeTx c metas signers ix progId)) :
    ∃ a, c.accts (metas[j]'hj).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = magic := by
  let sPre := serializeTx c metas signers ix progId
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  rcases (prog_checkOwnedMagic_ok_iff p _ exactLen magic sPre sPre).mp hChk with ⟨hOwn, hLen, hMag, _⟩
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hSzEq : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat := by
    have h1 : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = exactLen.toNat := by
      rw [← hI.2.2.2.2.2.2.1, hLen]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at h1
    exact h1
  obtain ⟨a, hA, _⟩ := slot_exists_some_of_size_pos (by rw [hSzEq]; omega)
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hA]
  have hOwnA : a.owner = progId := by rw [← hOr, ← hI.2.2.2.2.1]; exact hOwn.trans hPid
  have hSzA : a.data.size = exactLen.toNat := by rw [← hOr]; exact hSzEq
  have hMagA : acctMagic a = magic := by
    unfold acctMagic
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hOr, hSzA]; omega)
    rw [hOr] at hR; rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hR] at hMag; exact hMag
  exact ⟨a, hA, hOwnA, hSzA, hMagA⟩

private theorem slot_checked_fresh4
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {exactLen : UInt64} (h4 : 4 ≤ exactLen.toNat)
    (hChk : Program.checkFreshAccount (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size)
      exactLen (serializeTx c metas signers ix progId) =
      .ok () (serializeTx c metas signers ix progId)) :
    metaIsWritable metas (metas[j]'hj).key = true ∧
    ∃ a, c.accts (metas[j]'hj).key = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ acctMagic a = 0 := by
  let sPre := serializeTx c metas signers ix progId
  let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPid := serializeTx_progId_eq c metas signers ix progId hB
  rcases (prog_checkFreshAccount_ok_iff p _ exactLen sPre sPre).mp hChk with ⟨hW, hOwn, hLen, hMag, _⟩
  have hWrt : metaIsWritable metas (metas[j]'hj).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix progId hB hj hnd hW
  have hSzLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hSzEq : (c.acctOrEmpty (metas[j]'hj).key).data.size = exactLen.toNat := by
    have h1 : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = exactLen.toNat := by
      rw [← hI.2.2.2.2.2.2.1, hLen]
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at h1
    exact h1
  obtain ⟨a, hA, _⟩ := slot_exists_some_of_size_pos (by rw [hSzEq]; omega)
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a := by unfold Chain.acctOrEmpty; rw [hA]
  have hOwnA : a.owner = progId := by rw [← hOr, ← hI.2.2.2.2.1]; exact hOwn.trans hPid
  have hSzA : a.data.size = exactLen.toNat := by rw [← hOr]; exact hSzEq
  have hMagA : acctMagic a = 0 := by
    unfold acctMagic
    have hR := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd (off := 0) (by rw [hOr, hSzA]; omega)
    rw [hOr] at hR; rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hR] at hMag; exact hMag
  exact ⟨hWrt, a, hA, hOwnA, hSzA, hMagA⟩

private theorem slot_byte_eq_of_mem_agree
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {sPost : SvmState} {k : Pubkey} {a1 a2 : ChainAcct}
    (hB : AgaveTxBounds c metas signers ix)
    {j : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hOld : c.accts k = some a1)
    (hRd2 : ∀ i : Nat, i < a1.data.size →
      byteArrayRead a2.data i = sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i))
    {i : Nat} (hi : i < a1.data.size)
    (hEq : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
           (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i)) :
    byteArrayRead a2.data i = byteArrayRead a1.data i := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hOr : c.acctOrEmpty (metas[j]'hj).key = a1 := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hPre := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi)
  rw [hOr] at hPre; exact (hRd2 i hi).trans (hEq.trans hPre)

private theorem readU64_zero_of_zero_bytes {s : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 ≤ 2 ^ 64) (hZ : ∀ x : UInt64, inSpanNat p 8 x → s.mem x = 0) :
    s.readU64 p = 0 := by
  have hEq := readU64_eq_of_mem_agree (s1 := s) (s2 := SvmState.empty) hNW (fun x hx => hZ x hx)
  rw [hEq]; unfold SvmState.readU64 SvmState.readU32 SvmState.empty; simp

private theorem not_live_of_magic0 (progId : Pubkey) {a : ChainAcct} (h : acctMagic a = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a ∧
    ¬ isLiveInsAcct progId a ∧ ¬ isClosedAcct progId a := by
  refine ⟨fun hD => ?_, fun hM => ?_, fun hP => ?_, fun hI => ?_, fun hC => ?_⟩
  · have := hD.2.2; rw [h] at this; exact absurd this (by decide)
  · have := hM.2.2; rw [h] at this; exact absurd this (by decide)
  · have := hP.2.2; rw [h] at this; exact absurd this (by decide)
  · have := hI.2.2; rw [h] at this; exact absurd this (by decide)
  · have := hC.2.2; rw [h] at this; exact absurd this (by decide)

private theorem not_live_of_size0 (progId : Pubkey) {a : ChainAcct} (h : a.data.size = 0) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧ ¬ isLivePflAcct progId a ∧
    ¬ isLiveInsAcct progId a ∧ ¬ isClosedAcct progId a ∧ ¬ a.isInitSplTokenV1 := by
  refine ⟨fun hD => ?_, fun hM => ?_, fun hP => ?_, fun hI => ?_, fun hC => ?_, fun hS => ?_⟩
  · have := hD.2.1; rw [h] at this; exact absurd this (by decide)
  · have := hM.2.1; rw [h] at this; exact absurd this (by decide)
  · have := hP.2.1; rw [h] at this; exact absurd this (by decide)
  · have := hI.2.1; rw [h] at this; exact absurd this (by decide)
  · have := hC.2.1; rw [h] at this; exact absurd this (by decide)
  · have := hS.2.1; rw [h] at this; exact absurd this (by decide)

/-! #### 3.1 Op 5 (`InitPortfolio`) — Compiled `ChainStepSummary` -/

theorem op5_initPortfolio_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleInitPortfolio at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, pfl, owner, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parseStrict3_ok hP with ⟨rfl, hLen3, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2⟩
  have hMLen : 3 ≤ metas.length := by rw [txAccSpecs_length] at hLen3; exact hLen3
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  have hk01 : k0 ≠ k1 := txAccSpecs_nonDup_key_ne c metas signers h0 h1 (by omega) hnd0 hnd1
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkF, hCall⟩
  have hWrt0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrtD).1
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChkD
  obtain ⟨hWrt1, fPre, hfPre, hfOwn, hfSz, hfMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkF
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hSV0 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hSV1 : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz])
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨nextPid, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hs1, hCall⟩; rw [storeU64_ok_iff] at hs1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s2, hs2, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s3, hs3, hCall⟩; rw [storeU32_ok_iff] at hs3
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s4, hs4, hCall⟩; rw [storeU8_ok_iff] at hs4
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s5, hs5, hCall⟩; rw [storeU64_ok_iff] at hs5
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s6, hs6, hs7⟩
  have hDData := hSV0.2; have hFData := hSV1.2
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hNW1 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 976 ≤ 2 ^ 64 := by
    have : PflOff.size.toNat = 976 := rfl; omega
  have hZW := zeroWordsLoop_writesWithin (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) 0 (PflOff.size >>> 3)
    (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = 976 := (by decide); omega)
    (by decide) s1 () s2 hs2
  have hOff1 : ∀ c : UInt64, c.toNat < 976 → (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + c).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  have hK0NW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat + 32 ≤ 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hK2NW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 2)).toNat + 32 ≤ 2 ^ 64 := by
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB (by omega) hnd2
    have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty (metas[2]'(by omega)).key).data.size + 10240 < 2 ^ 64 := hI2.2.1
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hPC1 := pubkeyCopy_ok_spec _ _ s5 s6 (by rw [hOff1 PflOff.dex (by decide)]; have : PflOff.dex.toNat = 24 := rfl; omega) hK0NW hs6
  have hPC2 := pubkeyCopy_ok_spec _ _ s6 sPost (by rw [hOff1 PflOff.owner (by decide)]; have : PflOff.owner.toNat = 56 := rfl; omega) hK2NW hs7
  have hD80 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + 80 :=
    u64_add_toNat_noWrap (by have : DexOff.nextPortfolioId.toNat = 80 := rfl; have : DexOff.size.toNat = 128 := rfl; omega)
  have hMemOut : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size.toNat x →
      sPost.mem x = sPre.mem x := by
    intro x hND hNF
    have hNF' : x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ∨
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 976 ≤ x.toNat := by
      unfold inSpanNat at hNF; have : PflOff.size.toNat = 976 := rfl; omega
    rw [hPC2.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat)
          (hi := (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 976)
          (by rw [hOff1 PflOff.owner (by decide)]; omega)
          (by rw [hOff1 PflOff.owner (by decide)]; have : PflOff.owner.toNat = 56 := rfl; omega) hNF'),
        hPC1.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (lo := (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat)
          (hi := (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 976)
          (by rw [hOff1 PflOff.dex (by decide)]; omega)
          (by rw [hOff1 PflOff.dex (by decide)]; have : PflOff.dex.toNat = 24 := rfl; omega) hNF'),
        w64_mem_out_off x hs5 hNW1 (by decide) hNF',
        w8_mem_out_off x hs4 hNW1 (by decide) hNF',
        w32_mem_out_off x hs3 hNW1 (by decide) hNF',
        hZW x (by rw [u64_add_0]; have : (PflOff.size >>> 3).toNat * 8 = PflOff.size.toNat := (by decide); rw [this]; exact hNF),
        hs1, mem_writeU64_outside_span _ _ x _ (by rw [hD80]; have : DexOff.size.toNat = 128 := rfl; omega) hND]
  -- Readback of `k0` (`dex`) and `k1` (`pfl`) after `commitTx`
  have hP0D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hP1D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hOut1_of_0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) dPre.data.size x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size.toNat x := fun x hx hin => by
    have hF1 := slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; exact Nat.le_refl _) x hin
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hF1
      (by change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x; rw [hOr0]; exact hx)
  have hOut0_of_1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) fPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextPortfolioId) 8 x := fun x hx hin => by
    have hF0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x := by
      change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x
      rw [hOr0, hdSz]; unfold inSlotFull inSpanNat; unfold inSpan at hin; rw [hD80, hP0D] at hin
      have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.size.toNat = 128 := rfl; omega
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hF0
      (by change inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x; rw [hOr1]; exact hx)
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; unfold inSpan; rw [hD80, hP0D]; have : (40 : UInt64).toNat = 40 := rfl; have h40 : (accPtr ACC_MEM_LO specs 0 + 40).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 40 := u64_add_toNat_noWrap (by omega); change (accPtr ACC_MEM_LO specs 0 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; omega)
        (hOut1_of_0 x (by have h := slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx; rw [hOr0] at h; exact h)))
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; unfold inSpan; rw [hD80, hP0D]; have : (80 : UInt64).toNat = 80 := rfl; have h80 : (accPtr ACC_MEM_LO specs 0 + 80).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 := u64_add_toNat_noWrap (by omega); change (accPtr ACC_MEM_LO specs 0 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; omega)
        (hOut1_of_0 x (by have h := slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx; rw [hOr0] at h; exact h)))
  obtain ⟨fPost, hfPost, hfPOwn, hfPSz, _, _, _, hfPU32, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 fPre hB hfPre 1 h1 rfl hnd1 hWrt1
      (fun x hx => hMemOut x (hOut0_of_1 x (by have h := slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx; rw [hOr1] at h; exact h))
        (by unfold inSpanNat at hx ⊢; rw [hP1D]; have h40 : (accPtr ACC_MEM_LO specs 1 + 40).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; omega))
      (fun x hx => hMemOut x (hOut0_of_1 x (by have h := slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx; rw [hOr1] at h; exact h))
        (by unfold inSpanNat at hx ⊢; rw [hP1D]; have h80 : (accPtr ACC_MEM_LO specs 1 + 80).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; omega))
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 80 ∨ 88 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hdPre hdPByte hi
    have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + i :=
      u64_add_ofNat_toNat_noWrap (by rw [hdSz] at hi; have : DexOff.size.toNat = 128 := rfl; omega)
    exact hMemOut _ (by unfold inSpan; rw [hD80, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (by
        have hIn : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (c.acctOrEmpty (metas[0]'h0).key).data.size
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i) := by
          change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat ∧
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + (c.acctOrEmpty k0).data.size
          rw [hAi, hOr0]; omega
        have h := slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ hIn
        rw [hOr0] at h; exact h))
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, ?_⟩
    unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes (fun j hj => hdByteEq (0 + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega)))]
    exact hdMag
  have hfPostMag : acctMagic fPost = MAGIC_PORTFOLIO := by
    unfold acctMagic; rw [hfPU32 0 (by rw [hfSz]; decide), show UInt64.ofNat 0 = 0 from rfl]
    have hOut3 : ∀ x : UInt64, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + 0) 4 x → sPost.mem x = s3.mem x := fun x hx => by
      have hx' : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat ≤ x.toNat ∧
          x.toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)).toNat + 4 := by
        unfold inSpanNat at hx; rw [u64_add_0] at hx; exact hx
      rw [hPC2.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff1 PflOff.owner (by decide)]; have : PflOff.owner.toNat = 56 := rfl; omega),
          hPC1.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff1 PflOff.dex (by decide)]; have : PflOff.dex.toNat = 24 := rfl; omega),
          w64_mem_out x hs5 (by rw [hOff1 PflOff.portfolioId (by decide)]; have : PflOff.portfolioId.toNat = 8 := rfl; omega)
            (Or.inl (by rw [hOff1 PflOff.portfolioId (by decide)]; have : PflOff.portfolioId.toNat = 8 := rfl; omega)),
          w8_mem_out x hs4 (by rw [hOff1 PflOff.legCount (by decide)]; have : PflOff.legCount.toNat = 4 := rfl; omega)]
    rw [readU32_eq_of_mem_agree (s2 := s3) (by rw [u64_add_0]; omega) hOut3, hs3, show PflOff.magic = 0 from rfl, readU32_writeU32_same]
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x _ hNo => by
    apply hMemOut x
    · intro hin; apply hNo 0 h0 hnd0 (Or.inl rfl)
      change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x
      rw [hOr0, hdSz]; unfold inSlotFull inSpanNat; unfold inSpan at hin; rw [hD80, hP0D] at hin
      have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.size.toNat = 128 := rfl; omega
    · intro hin; apply hNo 1 h1 hnd1 (Or.inr rfl)
      exact slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfSz]; exact Nat.le_refl _) x hin
  have hNotLiveF := not_live_of_magic0 df.percProgId hfMag
  have hdNotMkt : ¬ isLiveMktAcct df.percProgId dPost := fun hM => by
    have := hM.2.2; rw [hdPostLive.2.2] at this; exact absurd this (by decide)
  have hfNotMkt : ¬ isLiveMktAcct df.percProgId fPost := fun hM => by
    have := hM.2.2; rw [hfPostMag] at this; exact absurd this (by decide)
  have hdNotIns : ¬ isLiveInsAcct df.percProgId dPost := fun hI => by
    have := hI.2.2; rw [hdPostLive.2.2] at this; exact absurd this (by decide)
  have hfNotIns : ¬ isLiveInsAcct df.percProgId fPost := fun hI => by
    have := hI.2.2; rw [hfPostMag] at this; exact absurd this (by decide)
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := by
        rintro (h | h)
        · rw [h, hdPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hdSz] at this; exact absurd this (by decide)
        · rw [h, hfPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hfSz] at this; exact absurd this (by decide)
      have hvPost := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA
      by_cases hEq : df.dexKey = k0
      · rw [hEq, hdPre] at hdA; cases hdA
        have hEqB : ∀ off : Nat, off + 8 ≤ 128 → (off + 8 ≤ 80 ∨ 88 ≤ off) →
            byteArrayReadU64 dPost.data off = byteArrayReadU64 dPre.data off := fun off hfit hout =>
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (by omega)
        have hEqPk : ∀ off : Nat, off + 32 ≤ 80 →
            byteArrayReadPubkey dPost.data off = byteArrayReadPubkey dPre.data off := fun off hfit =>
          Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))
        refine ⟨hVT, dPost, vA, by rw [hEq]; exact hdPost, hdPostLive, ?_, ?_, ?_, hvPost, hvSpl, hvM, hvO, hvD, ?_⟩
        · unfold acctDexQuoteMint; rw [hEqPk _ (by decide)]; exact hQM
        · unfold acctDexVaultPda; rw [hEqPk _ (by decide)]; exact hVP
        · unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
          rw [hEqB _ (by decide) (Or.inr (by decide)), hEqB _ (by decide) (Or.inr (by decide)),
              hEqB _ (by decide) (Or.inr (by decide)), hEqB _ (by decide) (Or.inr (by decide)),
              hEqB _ (by decide) (Or.inr (by decide))]; exact h4B
        · unfold acctDexVaultBalance; rw [hEqB _ (by decide) (Or.inr (by decide))]; exact hLe
      · have hdNotD : ¬ DirtyKeys df.dexKey := by
          rintro (h | h)
          · exact hEq h
          · rw [h, hfPre] at hdA; cases hdA; exact hNotLiveF.1 hdLive
        exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
          hdLive, hQM, hVP, h4B, hvPost, hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd _ h2 hLive _ => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hLive hdNotMkt
      · rw [hfPost] at h2; cases h2; exact absurd hLive hfNotMkt)
    -- 3. receiptsBoundedPres
    (receiptsBounded_pres_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun rKey a2 hd h2 hLive => by
        rcases hd with rfl | rfl
        · rw [hdPost] at h2; cases h2; exact absurd hLive hdNotIns
        · rw [hfPost] at h2; cases h2; exact absurd hLive hfNotIns)
      (fun mKey a1 hd h1 hM => by
        rcases hd with rfl | rfl
        · rw [hdPre] at h1; cases h1; rcases hM with hL | hC
          · have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
          · have := hC.2.2; rw [hdMag] at this; exact absurd this (by decide)
        · rw [hfPre] at h1; cases h1; exact hM.elim hNotLiveF.2.1 hNotLiveF.2.2.2.2)
      (fun mKey a2 hd h2 hL => by
        rcases hd with rfl | rfl
        · rw [hdPost] at h2; cases h2; exact absurd hL hdNotMkt
        · rw [hfPost] at h2; cases h2; exact absurd hL hfNotMkt))
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hLive => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdSz]; unfold DexBirthFrozenOff at hi; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by unfold DexBirthFrozenOff at hi; omega))⟩
      · rw [h, hfPre] at h1; cases h1; exact absurd hLive hNotLiveF.1)
    -- 5. mktBirthFrozen
    (fun mKey a1 _ hd h1 _ hL1 _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hC.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hC hNotLiveF.2.2.2.2)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL hNotLiveF.2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL hNotLiveF.2.2.2.1)
    -- 9. insNavMonotone
    (fun mKey a1 _ hd _ _ h1 _ hL1 _ _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [hfPost] at h2; cases h2; exact absurd hL2 hfNotMkt)
    -- 11. mktAdlProRataPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [hfPost] at h2; cases h2; exact absurd hL2 hfNotMkt)
    -- 12. mktValueConserved
    (fun mKey a1 _ hd h1 _ hL1 _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1 hNotLiveF.2.1)
    -- 15. noNoneToLiveMkt
    (fun _ _ hd hNone _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hfPre] at hNone; cases hNone)
  exact ⟨hRes.1, hRes.2⟩

/-! #### 3.2 Op 4 (`UpdateOracle`) — Compiled `ChainStepSummary` -/

private def UpdateOracleWriteSet (mData : Ptr) (isEmpty : Bool) (x : UInt64) : Prop :=
  inSpan (mData + MktOff.markPrice) 8 x ∨
  inSpan (mData + MktOff.lastOracleSlot) 8 x ∨
  inSpan (mData + MktOff.lastRampSlot) 8 x ∨
  inSpan (mData + MktOff.kLong) 8 x ∨
  inSpan (mData + MktOff.kShort) 8 x ∨
  inSpan (mData + MktOff.premiumEwma) 8 x ∨
  (isEmpty = true ∧ x = mData + MktOff.deficitMode)

private theorem updateOracleWriteSet_sub_mkt {mData x : UInt64} {isEmpty : Bool}
    (hm : MktPtrValid mData) (h : UpdateOracleWriteSet mData isEmpty x) :
    inSpanNat mData MktOff.size.toNat x := by
  have hS : MktOff.size.toNat = 368 := rfl
  have hOff : ∀ c : UInt64, c.toNat ≤ 368 → (mData + c).toNat = mData.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by have := hm.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases h with h | h | h | h | h | h | ⟨_, rfl⟩
  · unfold inSpan at h; rw [hOff MktOff.markPrice (by decide), h8] at h; have : MktOff.markPrice.toNat = 80 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.lastOracleSlot (by decide), h8] at h; have : MktOff.lastOracleSlot.toNat = 88 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.lastRampSlot (by decide), h8] at h; have : MktOff.lastRampSlot.toNat = 120 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.kLong (by decide), h8] at h; have : MktOff.kLong.toNat = 256 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.kShort (by decide), h8] at h; have : MktOff.kShort.toNat = 264 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpan at h; rw [hOff MktOff.premiumEwma (by decide), h8] at h; have : MktOff.premiumEwma.toNat = 360 := rfl; exact ⟨by omega, by omega⟩
  · unfold inSpanNat; rw [hOff MktOff.deficitMode (by decide)]; have : MktOff.deficitMode.toNat = 5 := rfl; exact ⟨by omega, by omega⟩

private theorem updateOracleWriteSet_not_at {mData : UInt64} {isEmpty : Bool}
    (hm : MktPtrValid mData) (i : Nat) (hi : i < 368)
    (hOut : ¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (360 ≤ i ∧ i < 368))
    (hDef : isEmpty = true → i ≠ 5) :
    ¬ UpdateOracleWriteSet mData isEmpty (mData + UInt64.ofNat i) := by
  have hS : MktOff.size.toNat = 368 := rfl
  have hAi : (mData + UInt64.ofNat i).toNat = mData.toNat + i :=
    u64_add_ofNat_toNat_noWrap (by have := hm.2; omega)
  have hOff : ∀ c : UInt64, c.toNat ≤ 368 → (mData + c).toNat = mData.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by have := hm.2; omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (h | h | h | h | h | h | ⟨hE, hEq⟩)
  · unfold inSpan at h; rw [hOff MktOff.markPrice (by decide), hAi, h8] at h; have : MktOff.markPrice.toNat = 80 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.lastOracleSlot (by decide), hAi, h8] at h; have : MktOff.lastOracleSlot.toNat = 88 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.lastRampSlot (by decide), hAi, h8] at h; have : MktOff.lastRampSlot.toNat = 120 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.kLong (by decide), hAi, h8] at h; have : MktOff.kLong.toNat = 256 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.kShort (by decide), hAi, h8] at h; have : MktOff.kShort.toNat = 264 := rfl; omega
  · unfold inSpan at h; rw [hOff MktOff.premiumEwma (by decide), hAi, h8] at h; have : MktOff.premiumEwma.toNat = 360 := rfl; omega
  · have hN := congrArg UInt64.toNat hEq; rw [hAi, hOff MktOff.deficitMode (by decide)] at hN
    have : MktOff.deficitMode.toNat = 5 := rfl; exact hDef hE (by omega)

private theorem updateOracle_tail_spec (mData : Ptr) (isEmpty : Bool)
    (curSlot newPrice oldPrice oiL oiS rL rS effFundE6 : UInt64) (effFundSign : UInt8)
    (s1 sPost : SvmState)
    (hm : MktPtrValid mData) (hSp1 : StackRoom s1 160)
    (hOk : (do
      let maxOiCur := if oiL > oiS then oiL else oiS
      if maxOiCur > 0 then
        let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE
        SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let adlL ← loadU64 mData MktOff.adlLong
      let adlS ← loadU64 mData MktOff.adlShort
      let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
      if newPrice > oldPrice then
        Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
        let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
        Program.subU64At mData MktOff.kShort dkS
      else if oldPrice > newPrice then
        let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
        Program.subU64At mData MktOff.kLong dkL
        Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
      if effFundE6 > 0 then
        if effFundSign == 0 then
          let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
        else
          let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
          Program.subU64At mData MktOff.kShort dkS
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
      storeU64 mData MktOff.markPrice newPrice
      storeU64 mData MktOff.lastOracleSlot curSlot
      log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
  have hAddK : ∀ (o v : UInt64) (st st' : SvmState), (o = MktOff.kLong ∨ o = MktOff.kShort) →
      Program.addU64At mData o v st = .ok () st' →
      memEqOutside st'.mem st.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧ st'.stackSp = st.stackSp := fun o v st st' ho h => by
    have hNW : (mData + o).toNat + 8 ≤ 2 ^ 64 := by
      rcases ho with rfl | rfl
      · exact (hm.off_noWrap (off := MktOff.kLong) (w := 8) (by decide) (by decide)).2.1
      · exact (hm.off_noWrap (off := MktOff.kShort) (w := 8) (by decide) (by decide)).2.1
    rcases (prog_addU64At_ok_iff mData o v st st').mp h with ⟨_, rfl⟩
    exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (Or.inr (by
      rcases ho with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hin)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))), rfl⟩
  have hSubK : ∀ (o v : UInt64) (st st' : SvmState), (o = MktOff.kLong ∨ o = MktOff.kShort) →
      Program.subU64At mData o v st = .ok () st' →
      memEqOutside st'.mem st.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧ st'.stackSp = st.stackSp := fun o v st st' ho h => by
    have hNW : (mData + o).toNat + 8 ≤ 2 ^ 64 := by
      rcases ho with rfl | rfl
      · exact (hm.off_noWrap (off := MktOff.kLong) (w := 8) (by decide) (by decide)).2.1
      · exact (hm.off_noWrap (off := MktOff.kShort) (w := 8) (by decide) (by decide)).2.1
    rcases (prog_subU64At_ok_iff mData o v st st').mp h with ⟨_, rfl⟩
    exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ hNW (fun hin => hx (Or.inr (by
      rcases ho with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl hin)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))), rfl⟩
  have hFinal : ∀ (s4 : SvmState),
      (do
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s4 = .ok () sPost →
      memEqOutside sPost.mem s4.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
    intro s4 hF
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨⟨⟩, s5, hs5, hF⟩; rw [storeU64_ok_iff] at hs5
    rcases (bind_ok_iff _ _ _ _ _).mp hF with ⟨⟨⟩, s6, hs6, hF⟩; rw [storeU64_ok_iff] at hs6
    have hF := bind_loadU64_ok hF
    have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s6 sPost hF
    have hM5 : memEqOutside s5.mem s4.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := fun x hx => by
      rw [hs5]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.markPrice) (w := 8) (by decide) (by decide)).2.1
        (fun hin => hx (Or.inr (Or.inl hin)))
    have hM6 : memEqOutside s6.mem s5.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := fun x hx => by
      rw [hs6]; exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastOracleSlot) (w := 8) (by decide) (by decide)).2.1
        (fun hin => hx (Or.inr (Or.inr (Or.inl hin))))
    intro x hx; rw [hLogMem]; exact (hM6 x hx).trans (hM5 x hx)
  have hSubAddFinal : ∀ (oSub oAdd aSub bSub dSub aAdd bAdd : UInt64) (usePure : Bool) (st : SvmState),
      (oSub = MktOff.kLong ∨ oSub = MktOff.kShort) → (oAdd = MktOff.kLong ∨ oAdd = MktOff.kShort) →
      StackRoom st 24 →
      (do
        let dkS ← if usePure then pure bSub else Math.mulDiv64Ceil aSub bSub dSub
        Program.subU64At mData oSub dkS
        Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) st = .ok () sPost →
      memEqOutside sPost.mem st.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
    intro oSub oAdd aSub bSub dSub aAdd bAdd usePure st hoS hoA hSp hR
    have hStep : ∃ dkS sA, AccMemUnchanged st sA ∧ StackStep st sA 8 ∧
        (do
          Program.subU64At mData oSub dkS
          Program.addU64At mData oAdd (← Math.mulDiv64 aAdd bAdd ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice
          storeU64 mData MktOff.lastOracleSlot curSlot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) sA = .ok () sPost := by
      cases usePure
      · simp only [Bool.false_eq_true, ↓reduceIte] at hR
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, sA, hC, hRest⟩
        have ⟨_, _, hSpA, _⟩ := Math.mulDiv64Ceil_ok_spec aSub bSub dSub dkS st sA (hSp.mono (by omega)).1 hC
        exact ⟨dkS, sA, WritesWithin.mulDiv64Ceil_stack_frame aSub bSub dSub dkS st sA (hSp.mono (by omega)).1 hSp.2 hC,
          StackStep.of_mulDiv (hSp.mono (by omega)) hSpA, hRest⟩
      · simp only [↓reduceIte] at hR
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, sA, hP, hRest⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, hEq⟩; rw [hEq] at hRest
        exact ⟨dkS, st, AccMemUnchanged.refl st, StackStep.refl st 8, hRest⟩
    rcases hStep with ⟨dkS, sA, hAccA, hStA, hRest⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, sB, hS, hRest⟩
    have ⟨hMB, hSpB⟩ := hSubK oSub dkS sA sB hoS hS
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨dkA, sC, hM, hRest⟩
    have hRoomB : StackRoom sB 8 := by have := hStA.room_after (need := 8) (hSp.mono (by omega)); unfold StackRoom at this ⊢; rw [hSpB]; exact this
    have hAccC := WritesWithin.mulDiv64_stack_frame aAdd bAdd ADL_ONE dkA sB sC hRoomB.1 hRoomB.2 hM
    rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, sD, hA, hRest⟩
    have ⟨hMD, _⟩ := hAddK oAdd dkA sC sD hoA hA
    exact memEqOutside_trans (hFinal sD hRest) (memEqOutside_trans hMD (memEqOutside_trans (memEqOutside_weaken hAccC (fun _ h => Or.inl h)) (memEqOutside_trans hMB (memEqOutside_weaken hAccA (fun _ h => Or.inl h)))))
  have hFund : ∀ (adlL adlS : UInt64) (s3 : SvmState), StackRoom s3 40 →
      (do
        if effFundE6 > 0 then
          if effFundSign == 0 then
            let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
          else
            let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
            Program.subU64At mData MktOff.kShort dkS
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s3 = .ok () sPost →
      memEqOutside sPost.mem s3.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
    intro adlL adlS s3 hSp3 hR
    by_cases hPos : effFundE6 > 0
    · simp only [hPos, ↓reduceIte] at hR
      by_cases hSgn : (effFundSign == 0) = true
      · simp only [hSgn, ↓reduceIte] at hR
        exact hSubAddFinal MktOff.kLong MktOff.kShort oiL effFundE6 rL adlS effFundE6 (rL == 0) s3 (Or.inl rfl) (Or.inr rfl) (hSp3.mono (by omega)) hR
      · simp only [hSgn, Bool.false_eq_true, ↓reduceIte] at hR
        exact hSubAddFinal MktOff.kShort MktOff.kLong oiS effFundE6 rS adlL effFundE6 (rS == 0) s3 (Or.inr rfl) (Or.inl rfl) (hSp3.mono (by omega)) hR
    · simp only [hPos, ↓reduceIte] at hR; exact hFinal s3 hR
  have hAfterNot : ∀ (s2 : SvmState), StackRoom s2 120 →
      (do
        let adlL ← loadU64 mData MktOff.adlLong
        let adlS ← loadU64 mData MktOff.adlShort
        let diff := if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice
        if newPrice > oldPrice then
          Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
          let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
          Program.subU64At mData MktOff.kShort dkS
        else if oldPrice > newPrice then
          let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
          Program.subU64At mData MktOff.kLong dkL
          Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
        if effFundE6 > 0 then
          if effFundSign == 0 then
            let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS effFundE6 ADL_ONE)
          else
            let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
            Program.subU64At mData MktOff.kShort dkS
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL effFundE6 ADL_ONE)
        storeU64 mData MktOff.markPrice newPrice
        storeU64 mData MktOff.lastOracleSlot curSlot
        log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s2 = .ok () sPost →
      memEqOutside sPost.mem s2.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
    intro s2 hSp2 hR
    have hR := bind_loadU64_ok hR; have hR := bind_loadU64_ok hR
    by_cases hGt : newPrice > oldPrice
    · simp only [hGt, ↓reduceIte] at hR
      rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkL, s2a, hM1, hR⟩
      have ⟨_, _, hSp2a, _⟩ := Math.mulDiv64_ok_spec _ _ ADL_ONE dkL s2 s2a (hSp2.mono (by omega)).1 hM1
      have hAcc2a := WritesWithin.mulDiv64_stack_frame _ _ ADL_ONE dkL s2 s2a (hSp2.mono (by omega)).1 hSp2.2 hM1
      have hSt2a := StackStep.of_mulDiv (hSp2.mono (by omega)) hSp2a
      rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨⟨⟩, s2b, hA1, hR⟩
      have ⟨hM2b, hSp2b⟩ := hAddK MktOff.kLong dkL s2a s2b (Or.inl rfl) hA1
      have hRoom2b : StackRoom s2b 100 := by have := hSt2a.room_after (need := 100) (hSp2.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp2b]; exact this
      split at hR
      next hRS =>
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨_, s2c, hP, hR⟩; rw [pure_ok_iff] at hP; rcases hP with ⟨_, hEq⟩; rw [hEq] at hR
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨⟨⟩, s3, hS1, hR⟩
        have ⟨hM3, hSp3⟩ := hSubK MktOff.kShort _ s2b s3 (Or.inr rfl) hS1
        have hRoom3 : StackRoom s3 40 := by unfold StackRoom; rw [hSp3]; exact hRoom2b.mono (by omega)
        exact memEqOutside_trans (hFund _ _ s3 hRoom3 (by simp only [hRS, ↓reduceIte]; exact hR)) (memEqOutside_trans hM3 (memEqOutside_trans hM2b (memEqOutside_weaken hAcc2a (fun _ h => Or.inl h))))
      next hRS =>
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkS, s2c, hC1, hR⟩
        have ⟨_, _, hSp2c, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ rS dkS s2b s2c (hRoom2b.mono (by omega)).1 hC1
        have hAcc2c := WritesWithin.mulDiv64Ceil_stack_frame _ _ rS dkS s2b s2c (hRoom2b.mono (by omega)).1 hRoom2b.2 hC1
        have hSt2c := StackStep.of_mulDiv (hRoom2b.mono (by omega)) hSp2c
        rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨⟨⟩, s3, hS1, hR⟩
        have ⟨hM3, hSp3⟩ := hSubK MktOff.kShort dkS s2c s3 (Or.inr rfl) hS1
        have hRoom3 : StackRoom s3 40 := by have := hSt2c.room_after (need := 40) (hRoom2b.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp3]; exact this
        exact memEqOutside_trans (hFund _ _ s3 hRoom3 (by simp only [hRS]; exact hR)) (memEqOutside_trans hM3 (memEqOutside_trans (memEqOutside_weaken hAcc2c (fun _ h => Or.inl h)) (memEqOutside_trans hM2b (memEqOutside_weaken hAcc2a (fun _ h => Or.inl h)))))
    · simp only [hGt, ↓reduceIte] at hR
      by_cases hLt : oldPrice > newPrice
      · simp only [hLt, ↓reduceIte] at hR
        have hStepL : ∃ dkL s2a, AccMemUnchanged s2 s2a ∧ StackStep s2 s2a 8 ∧
            (do
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 (s2.readU64 (mData + MktOff.adlShort)) (if newPrice ≥ oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
              if effFundE6 > 0 then
                if effFundSign == 0 then
                  let dkL ← if rL == 0 then pure effFundE6 else Math.mulDiv64Ceil oiL effFundE6 rL
                  Program.subU64At mData MktOff.kLong dkL
                  Program.addU64At mData MktOff.kShort (← Math.mulDiv64 (s2.readU64 (mData + MktOff.adlShort)) effFundE6 ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure effFundE6 else Math.mulDiv64Ceil oiS effFundE6 rS
                  Program.subU64At mData MktOff.kShort dkS
                  Program.addU64At mData MktOff.kLong (← Math.mulDiv64 (s2.readU64 (mData + MktOff.adlLong)) effFundE6 ADL_ONE)
              storeU64 mData MktOff.markPrice newPrice
              storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice effFundSign.toUInt64 effFundE6) s2a = .ok () sPost := by
          split at hR
          next hRL =>
            rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkL, s2a, hP, hRest⟩
            rw [pure_ok_iff] at hP; rcases hP with ⟨_, hEq⟩; rw [hEq] at hRest
            exact ⟨dkL, s2, AccMemUnchanged.refl s2, StackStep.refl s2 8, by simp only [hRL, ↓reduceIte]; exact hRest⟩
          next hRL =>
            rcases (bind_ok_iff _ _ _ _ _).mp hR with ⟨dkL, s2a, hC1, hRest⟩
            have ⟨_, _, hSp2a, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ rL dkL s2 s2a (hSp2.mono (by omega)).1 hC1
            exact ⟨dkL, s2a, WritesWithin.mulDiv64Ceil_stack_frame _ _ rL dkL s2 s2a (hSp2.mono (by omega)).1 hSp2.2 hC1,
              StackStep.of_mulDiv (hSp2.mono (by omega)) hSp2a, by simp only [hRL]; exact hRest⟩
        rcases hStepL with ⟨dkL, s2a, hAcc2a, hSt2a, hRest⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, s2b, hS1, hRest⟩
        have ⟨hM2b, hSp2b⟩ := hSubK MktOff.kLong dkL s2a s2b (Or.inl rfl) hS1
        have hRoom2b : StackRoom s2b 100 := by have := hSt2a.room_after (need := 100) (hSp2.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp2b]; exact this
        rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨dkS, s2c, hM1, hRest⟩
        have ⟨_, _, hSp2c, _⟩ := Math.mulDiv64_ok_spec _ _ ADL_ONE dkS s2b s2c (hRoom2b.mono (by omega)).1 hM1
        have hAcc2c := WritesWithin.mulDiv64_stack_frame _ _ ADL_ONE dkS s2b s2c (hRoom2b.mono (by omega)).1 hRoom2b.2 hM1
        have hSt2c := StackStep.of_mulDiv (hRoom2b.mono (by omega)) hSp2c
        rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, s3, hA1, hRest⟩
        have ⟨hM3, hSp3⟩ := hAddK MktOff.kShort dkS s2c s3 (Or.inr rfl) hA1
        have hRoom3 : StackRoom s3 40 := by have := hSt2c.room_after (need := 40) (hRoom2b.mono (by omega)); unfold StackRoom at this ⊢; rw [hSp3]; exact this
        exact memEqOutside_trans (hFund _ _ s3 hRoom3 hRest) (memEqOutside_trans hM3 (memEqOutside_trans (memEqOutside_weaken hAcc2c (fun _ h => Or.inl h)) (memEqOutside_trans hM2b (memEqOutside_weaken hAcc2a (fun _ h => Or.inl h)))))
      · simp only [hLt, ↓reduceIte] at hR
        exact hFund _ _ s2 (hSp2.mono (by omega)) hR
  by_cases hOi : (if oiL > oiS then oiL else oiS) > 0
  · simp only [hOi, ↓reduceIte] at hOk
    rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨curNot, s2a, hMul, hOk⟩
    have ⟨_, _, hSp2a, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE curNot s1 s2a (hSp1.mono (by omega)).1 hMul
    have hAcc2a : AccMemUnchanged s1 s2a := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE curNot s1 s2a (hSp1.mono (by omega)).1 hSp1.2 hMul
    have hSt2a := StackStep.of_mulDiv (hSp1.mono (by omega)) hSp2a
    have ⟨_, hOk⟩ := bind_require_ok hOk
    exact memEqOutside_trans (hAfterNot s2a (hSt2a.room_after (need := 120) (hSp1.mono (by omega))) hOk) (memEqOutside_weaken hAcc2a (fun _ h => Or.inl h))
  · simp only [hOi, ↓reduceIte] at hOk
    exact hAfterNot s1 (hSp1.mono (by omega)) hOk

theorem op4_updateOracle_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hSp0 : StackRoom sPre 256 := by
    refine ⟨by change 256 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  unfold Program.handleUpdateOracle at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨mkt, oracleAuth, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parseStrict2_ok hP with ⟨rfl, hLen2, rfl, rfl, rfl, rfl, hnd0, _⟩
  have hMLen : 2 ≤ metas.length := by rw [txAccSpecs_length] at hLen2; exact hLen2
  have h0 : 0 < metas.length := by omega
  let k0 := (metas[0]'h0).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkM, hCall⟩
  have hWrt0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrtM).1
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChkM
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hOr0 : c.acctOrEmpty k0 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hm : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hmSz])
  let mData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  have hCall := bind_loadU8_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨curSlot, sC, hClk, hCall⟩
  have ⟨_, hAccC, hStC⟩ := getClockSlot_step curSlot sPre sC (hSp0.mono (by omega)) hClk
  have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  let oiL := sC.readU64 (mData + MktOff.oiLong)
  let oiS := sC.readU64 (mData + MktOff.oiShort)
  let rL  := sC.readU64 (mData + MktOff.rawBasisLong)
  let rS  := sC.readU64 (mData + MktOff.rawBasisShort)
  let isEmpty : Bool := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  have hEqPreC : ∀ o : UInt64, o.toNat + 8 ≤ MktOff.size.toNat → sC.readU64 (mData + o) = sPre.readU64 (mData + o) := fun o ho =>
    hm.memEqOutside_readU64 (R := fun _ => False) (off := o) ho (memEqOutside_weaken hAccC (fun _ h => Or.inl h)) (fun _ _ h => h)
  -- Phase 1 (`if isEmpty then ... else ...`) + Tail (`updateOracle_tail_spec`)
  have hSpC : StackRoom sC 200 := hStC.room_after (need := 200) (hSp0.mono (by omega))
  have hDefLo : STACK_MEM_HI.toNat < (mData + MktOff.deficitMode).toNat := by
    have h0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
    have h0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
    have hD0 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
    have h5NW := (hm.off_noWrap (off := MktOff.deficitMode) (w := 1) (by decide) (by decide)).1
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have : MktOff.deficitMode.toNat = 5 := rfl
    change _ < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + MktOff.deficitMode).toNat; omega
  have hMemAll : memEqOutside sPost.mem sPre.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧
      (sPre.mem (mData + MktOff.deficitMode) = 0 → sPost.mem (mData + MktOff.deficitMode) = 0) := by
    have hPostC : memEqOutside sPost.mem sC.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧
        (sC.mem (mData + MktOff.deficitMode) = 0 → sPost.mem (mData + MktOff.deficitMode) = 0) := by
      by_cases hE : isEmpty = true
      · have hE' : (sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiLong) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiShort) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisLong) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisShort) == 0) = true := hE
        simp only [hE', ↓reduceIte] at hCall
        have ⟨_, hCall⟩ := bind_require_ok hCall
        rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1a, h1a, hCall⟩; rw [storeU64_ok_iff] at h1a
        have hCall := bind_loadU64_ok hCall
        rcases do_if_jp_ok hCall with ⟨s1b, h1b, hCall⟩
        rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1c, h1c, hRest⟩; rw [storeU64_ok_iff] at h1c
        have hM1 : memEqOutside s1a.mem sC.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
          intro x hx; rw [h1a]
          exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1
            (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inl hin)))))
        have hM2 : memEqOutside s1b.mem s1a.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧
            s1b.stackSp = s1a.stackSp ∧
            (s1b.mem (mData + MktOff.deficitMode) = 0 ∨ s1b.mem (mData + MktOff.deficitMode) = s1a.mem (mData + MktOff.deficitMode)) := by
          rcases ite_pure_ok_iff.mp h1b with ⟨_, hs1b⟩ | ⟨_, hs1b⟩
          · rw [storeU8_ok_iff] at hs1b; subst s1b
            refine ⟨fun x hx => mem_writeU8_ne _ _ x _ (fun heq => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE, heq⟩)))))))), rfl, Or.inl ?_⟩
            change (s1a.writeU8 (mData + MktOff.deficitMode) 0).mem (mData + MktOff.deficitMode) = 0
            unfold SvmState.writeU8; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
          · subst s1b; exact ⟨memEqOutside_refl _ _, rfl, Or.inr rfl⟩
        have hM3 : memEqOutside s1c.mem s1b.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
          intro x hx; rw [h1c]
          exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1
            (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))
        have hSp1c : StackRoom s1c 160 := by
          have hE : s1c.stackSp = sC.stackSp := by rw [(w64_meta h1c).1, hM2.2.1, (w64_meta h1a).1]
          unfold StackRoom; rw [hE]; exact ⟨by have := hSpC.1; omega, hSpC.2⟩
        have hTail := updateOracle_tail_spec mData isEmpty curSlot _ _ oiL oiS rL rS 0 0 s1c sPost hm hSp1c hRest
        refine ⟨memEqOutside_trans hTail (memEqOutside_trans hM3 (memEqOutside_trans hM2.1 hM1)), fun hDefC => ?_⟩
        have hTailF := updateOracle_tail_spec mData false curSlot _ _ oiL oiS rL rS 0 0 s1c sPost hm hSp1c hRest
        have hDefNotF : ¬ MemStackOr (UpdateOracleWriteSet mData false) (mData + MktOff.deficitMode) := by
          rintro (hSt | hW)
          · omega
          · exact updateOracleWriteSet_not_at hm 5 (by decide) (by decide) (fun h => by cases h) hW
        have hDefP : sPost.mem (mData + MktOff.deficitMode) = s1c.mem (mData + MktOff.deficitMode) := hTailF _ hDefNotF
        have hDef1c : s1c.mem (mData + MktOff.deficitMode) = s1b.mem (mData + MktOff.deficitMode) := by
          rw [h1c]; exact mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1
            (fun hin => hDefNotF (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))
        have hDef1a : s1a.mem (mData + MktOff.deficitMode) = sC.mem (mData + MktOff.deficitMode) := by
          rw [h1a]; exact mem_writeU64_outside_span _ _ _ _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1
            (fun hin => hDefNotF (Or.inr (Or.inr (Or.inr (Or.inl hin)))))
        rw [hDefP, hDef1c]
        rcases hM2.2.2 with h0' | hEq'
        · exact h0'
        · rw [hEq', hDef1a, hDefC]
      · have hE' : (sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiLong) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.oiShort) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisLong) == 0 &&
            sC.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.rawBasisShort) == 0) = false :=
          Bool.eq_false_iff.mpr hE
        simp only [hE', Bool.false_eq_true, ↓reduceIte] at hCall
        have hCall := bind_loadU64_ok hCall
        rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨maxAllowed, s1a, hMul1, hCall⟩
        have ⟨_, _, hSp1a, _⟩ := Math.mulDiv64_ok_spec _ _ BPS_DEN maxAllowed sC s1a (hSpC.mono (by omega)).1 hMul1
        have hAcc1a : AccMemUnchanged sC s1a := WritesWithin.mulDiv64_stack_frame _ _ BPS_DEN maxAllowed sC s1a (hSpC.mono (by omega)).1 hSpC.2 hMul1
        have hSt1a := StackStep.of_mulDiv (hSpC.mono (by omega)) hSp1a
        have hCall := bind_loadU64_ok hCall
        have hAfterCfg : ∀ (fs' : UInt8) (fe' : UInt64) (s1b : SvmState),
            StackRoom s1b 160 →
            (do
              if maxAllowed > 0 && (if sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) ≥ sC.readU64 (mData + MktOff.markPrice)
                  then sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) - sC.readU64 (mData + MktOff.markPrice)
                  else sC.readU64 (mData + MktOff.markPrice) - sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)) ≥ maxAllowed >>> 1 then
                storeU64 mData MktOff.lastRampSlot curSlot
              let maxOiCur := if oiL > oiS then oiL else oiS
              if maxOiCur > 0 then
                let curNot ← Math.mulDiv64Ceil maxOiCur (sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)) POS_SCALE
                SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
              let adlL ← loadU64 mData MktOff.adlLong
              let adlS ← loadU64 mData MktOff.adlShort
              let diff := if sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) ≥ sC.readU64 (mData + MktOff.markPrice)
                then sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) - sC.readU64 (mData + MktOff.markPrice)
                else sC.readU64 (mData + MktOff.markPrice) - sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
              if sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) > sC.readU64 (mData + MktOff.markPrice) then
                Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL diff ADL_ONE)
                let dkS ← if rS == 0 then pure diff else Math.mulDiv64Ceil oiS diff rS
                Program.subU64At mData MktOff.kShort dkS
              else if sC.readU64 (mData + MktOff.markPrice) > sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) then
                let dkL ← if rL == 0 then pure diff else Math.mulDiv64Ceil oiL diff rL
                Program.subU64At mData MktOff.kLong dkL
                Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS diff ADL_ONE)
              if fe' > 0 then
                if fs' == 0 then
                  let dkL ← if rL == 0 then pure fe' else Math.mulDiv64Ceil oiL fe' rL
                  Program.subU64At mData MktOff.kLong dkL
                  Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS fe' ADL_ONE)
                else
                  let dkS ← if rS == 0 then pure fe' else Math.mulDiv64Ceil oiS fe' rS
                  Program.subU64At mData MktOff.kShort dkS
                  Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL fe' ADL_ONE)
              storeU64 mData MktOff.markPrice (sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))
              storeU64 mData MktOff.lastOracleSlot curSlot
              log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) (sC.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))
                fs'.toUInt64 fe') s1b = .ok () sPost →
            memEqOutside sPost.mem s1b.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
          intro fs' fe' s1b hSpB hRun
          rcases do_if_jp_ok hRun with ⟨s1c, hRamp, hRest⟩
          have hMR : memEqOutside s1c.mem s1b.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) ∧ s1c.stackSp = s1b.stackSp := by
            rcases ite_pure_ok_iff.mp hRamp with ⟨_, hSt⟩ | ⟨_, hSt⟩
            · rw [storeU64_ok_iff] at hSt; subst s1c
              exact ⟨fun x hx => mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.lastRampSlot) (w := 8) (by decide) (by decide)).2.1
                (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inl hin))))), rfl⟩
            · subst s1c; exact ⟨memEqOutside_refl _ _, rfl⟩
          have hSpC' : StackRoom s1c 160 := by unfold StackRoom; rw [hMR.2]; exact hSpB
          exact memEqOutside_trans (updateOracle_tail_spec mData isEmpty curSlot _ _ oiL oiS rL rS fe' fs' s1c sPost hm hSpC' hRest) hMR.1
        have hPostNonE : memEqOutside sPost.mem sC.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
          by_cases hCfg : (s1a.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) + MktOff.fundingCfg) != 0) = true
          · simp only [hCfg, ↓reduceIte] at hCall
            have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
            have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
            rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1a', hChkF, hCall⟩
            have ⟨hs1a', _⟩ := kernel_checkFundingCfg_spec _ _ _ _ s1a s1a' hChkF; subst s1a'
            have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
            rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨fs0, fe0, np0⟩, s1a'', hComp, hCall⟩
            have ⟨hAccF, hStF, _, _⟩ := kernel_computeBuiltInFunding_spec _ _ _ _ _ fs0 fe0 np0 s1a s1a'' (hSt1a.room_after (need := 16) (hSpC.mono (by omega))) hComp
            rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1a''', hPrem, hRest⟩; rw [storeU64_ok_iff] at hPrem
            have hMP : memEqOutside s1a'''.mem s1a''.mem (MemStackOr (UpdateOracleWriteSet mData isEmpty)) := by
              intro x hx; rw [hPrem]
              exact mem_writeU64_outside_span _ _ x _ (hm.off_noWrap (off := MktOff.premiumEwma) (w := 8) (by decide) (by decide)).2.1
                (fun hin => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hin))))))))
            have hSpB : StackRoom s1a''' 160 := by
              have h1 := (hSt1a.trans hStF).room_after (need := 160) (hSpC.mono (by omega))
              unfold StackRoom; rw [(w64_meta hPrem).1]; exact h1
            exact memEqOutside_trans (hAfterCfg fs0 fe0 s1a''' hSpB hRest)
              (memEqOutside_trans hMP (memEqOutside_trans (memEqOutside_weaken hAccF (fun _ h => Or.inl h)) (memEqOutside_weaken hAcc1a (fun _ h => Or.inl h))))
          · simp only [hCfg, Bool.false_eq_true, ↓reduceIte] at hCall
            rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
            have ⟨_, hRest⟩ := bind_require_ok hCall
            exact memEqOutside_trans (hAfterCfg _ _ s1a (hSt1a.room_after (need := 160) (hSpC.mono (by omega))) hRest) (memEqOutside_weaken hAcc1a (fun _ h => Or.inl h))
        refine ⟨hPostNonE, fun hDefC => ?_⟩
        rw [hPostNonE _ (by
          rintro (hSt | hW)
          · omega
          · exact updateOracleWriteSet_not_at hm 5 (by decide) (by decide) (fun hT => absurd hT hE) hW), hDefC]
    refine ⟨memEqOutside_trans hPostC.1 (memEqOutside_weaken hAccC (fun _ h => Or.inl h)), fun hDefPre => ?_⟩
    apply hPostC.2
    rw [hAccC (mData + MktOff.deficitMode) (by dsimp only; omega), hDefPre]
  have hDefZero : sPre.mem (mData + MktOff.deficitMode) = 0 → sPost.mem (mData + MktOff.deficitMode) = 0 := hMemAll.2
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ UpdateOracleWriteSet mData isEmpty x →
      sPost.mem x = sPre.mem x := fun x hx hNW =>
    hMemAll.1 x (fun h => h.elim (fun hSt => by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega) hNW)
  -- Commit readback of `k0` (`mkt`)
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP0D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hNotHdr : ∀ (off len : Nat) (x : UInt64), off + len ≤ 88 →
      inSpanNat (accPtr ACC_MEM_LO specs 0 + UInt64.ofNat off) len x → ¬ UpdateOracleWriteSet mData isEmpty x := by
    intro off len x hle hx hw
    have hInM := updateOracleWriteSet_sub_mkt hm hw
    have hO : (accPtr ACC_MEM_LO specs 0 + UInt64.ofNat off).toNat = (accPtr ACC_MEM_LO specs 0).toNat + off :=
      u64_add_ofNat_toNat_noWrap (by omega)
    unfold inSpanNat at hx hInM; rw [hO] at hx; change mData.toNat ≤ x.toNat ∧ _ at hInM; rw [show mData = AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) from rfl, hP0D] at hInM; omega
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, hmPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 mPre hB hmPre 0 h0 rfl hnd0 hWrt0
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h40 : (accPtr ACC_MEM_LO specs 0 + 40).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; omega)
        (hNotHdr 40 32 x (by decide) hx))
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h80 : (accPtr ACC_MEM_LO specs 0 + 80).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; omega)
        (hNotHdr 80 8 x (by decide) hx))
  have hmByteEq : ∀ i : Nat, i < 368 →
      (¬ (80 ≤ i ∧ i < 96) ∧ ¬ (120 ≤ i ∧ i < 128) ∧ ¬ (256 ≤ i ∧ i < 272) ∧ ¬ (360 ≤ i ∧ i < 368)) →
      (isEmpty = true → i ≠ 5) → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hOut hDef => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hmPre hmPByte (by rw [hmSz]; exact hi)
    have hAi : (mData + UInt64.ofNat i).toNat = mData.toNat + i :=
      u64_add_ofNat_toNat_noWrap (by have hM : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 := Nat.le_of_lt hm.2; have : MktOff.size.toNat = 368 := rfl; omega)
    exact hMemOut _ (by rw [hAi, show mData = AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) from rfl, hP0D]; omega) (updateOracleWriteSet_not_at hm i hi hOut hDef)
  have hmU64Eq : ∀ off : Nat, off + 8 ≤ 368 →
      (off + 8 ≤ 80 ∨ (96 ≤ off ∧ off + 8 ≤ 120) ∨ (128 ≤ off ∧ off + 8 ≤ 256) ∨ (272 ≤ off ∧ off + 8 ≤ 360)) →
      (isEmpty = true → 6 ≤ off) → byteArrayReadU64 mPost.data off = byteArrayReadU64 mPre.data off := fun off hfit hOut hDef =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hmByteEq (off + j) (by omega) (by omega) (fun hE => by have := hDef hE; omega)
  have hmPostLive : isLiveMktAcct df.percProgId mPost := by
    refine ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, ?_⟩
    unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hmByteEq (0 + j) (by omega) (by omega) (fun _ => by omega)]
    exact hmMag
  have hmPreLive : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  let DirtyKeys : Pubkey → Prop := fun k => k = k0
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo =>
    hMemOut x hx fun hw => hNo 0 h0 hnd0 rfl (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hmSz]; exact Nat.le_refl _) x (updateOracleWriteSet_sub_mkt hm hw))
  have hmNotDex : ¬ isLiveDexAcct df.percProgId mPre := fun hD => by have := hD.2.2; rw [hmMag] at this; exact absurd this (by decide)
  have hmNotPfl : ¬ isLivePflAcct df.percProgId mPre := fun hP => by have := hP.2.2; rw [hmMag] at this; exact absurd this (by decide)
  have hmNotIns : ¬ isLiveInsAcct df.percProgId mPre := fun hI => by have := hI.2.2; rw [hmMag] at this; exact absurd this (by decide)
  have hmNotIns2 : ¬ isLiveInsAcct df.percProgId mPost := fun hI => by have := hI.2.2; rw [hmPostLive.2.2] at this; exact absurd this (by decide)
  have hmNotClosed : ¬ isClosedAcct df.percProgId mPre := fun hC => by have := hC.2.2; rw [hmMag] at this; exact absurd this (by decide)
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hdNotD : ¬ DirtyKeys df.dexKey := fun h => by rw [h, hmPre] at hdA; cases hdA; exact hmNotDex hdLive
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := fun h => by
        rw [h, hmPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hmSz] at this; exact absurd this (by decide)
      exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
        hdLive, hQM, hVP, h4B,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd hRew h2 _ hDex => by
      subst hd; rw [hmPost] at h2; cases h2
      have hDex1 : acctMktDex mPre = df.dexKey := by
        rw [← hDex]; symm; exact Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hmByteEq (16 + j) (by omega) (by omega) (fun _ => by omega)
      have hRewEq : acctMktRewardBps mPost = acctMktRewardBps mPre :=
        hmU64Eq MktOff.rewardBps.toNat (by decide) (Or.inr (Or.inr (Or.inr (by decide)))) (fun _ => by decide)
      rw [hRewEq]; exact hRew k0 mPre hmPre hmPreLive hDex1)
    -- 3. receiptsBoundedPres
    (fun hAll mKey => by
      have hM1 := hAll mKey
      by_cases hEq : mKey = k0
      · subst hEq
        have hTotEq : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre :=
          hmU64Eq MktOff.totalInsShares.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
        refine ⟨fun rKey rAcct hr2 hLiveR hMkt hPos => ⟨mPost, hmPost, Or.inl hmPostLive⟩,
          fun rKeys mAcct hNd hm2 _ hAllR => ?_⟩
        rw [hmPost] at hm2; cases hm2
        have hPreR : ∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isLiveInsAcct df.percProgId rAcct ∧ acctInsMarket rAcct = k0 := by
          intro rKey hrk; obtain ⟨rAcct, hr2, hLR, hMk⟩ := hAllR rKey hrk
          have hne : ¬ DirtyKeys rKey := fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNotIns2 hLR
          exact ⟨rAcct, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hne hr2 (by rw [hLR.2.1]; decide), hLR, hMk⟩
        have hMapEq : listSum (rKeys.map (fun rKey => (chainInsShares (commitTx c metas signers sPost) rKey).toNat)) =
            listSum (rKeys.map (fun rKey => (chainInsShares c rKey).toNat)) := by
          apply listSum_map_eq_of_eq; intro rKey hrk
          obtain ⟨rAcct, hr1, hLR, _⟩ := hPreR rKey hrk
          have hne : ¬ DirtyKeys rKey := fun h => by rw [h, hmPre] at hr1; cases hr1; exact hmNotIns hLR
          have h2 := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hne hr1
          unfold chainInsShares Chain.acctOrEmpty; rw [hr1, h2]
        rw [hMapEq, hTotEq]; exact hM1.2 rKeys mPre hNd hmPre hmPreLive hPreR
      · refine ⟨fun rKey rAcct hr2 hLiveR hMkt hPos => ?_, fun rKeys mAcct hNd hm2 hLiveM hAllR => ?_⟩
        · have hneR : ¬ DirtyKeys rKey := fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNotIns2 hLiveR
          have hr1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr2 (by rw [hLiveR.2.1]; decide)
          obtain ⟨m1, hm1, hLM1⟩ := hM1.1 rKey rAcct hr1 hLiveR hMkt hPos
          exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hEq hm1, hLM1⟩
        · have hm1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hEq hm2 (by rw [hLiveM.2.1]; decide)
          have hPreR : ∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isLiveInsAcct df.percProgId rAcct ∧ acctInsMarket rAcct = mKey := by
            intro rKey hrk; obtain ⟨rAcct, hr2, hLR, hMk⟩ := hAllR rKey hrk
            have hneR : ¬ DirtyKeys rKey := fun h => by rw [h, hmPost] at hr2; cases hr2; exact hmNotIns2 hLR
            exact ⟨rAcct, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr2 (by rw [hLR.2.1]; decide), hLR, hMk⟩
          have hMapEq : listSum (rKeys.map (fun rKey => (chainInsShares (commitTx c metas signers sPost) rKey).toNat)) =
              listSum (rKeys.map (fun rKey => (chainInsShares c rKey).toNat)) := by
            apply listSum_map_eq_of_eq; intro rKey hrk
            obtain ⟨rAcct, hr1, hLR, _⟩ := hPreR rKey hrk
            have hneR : ¬ DirtyKeys rKey := fun h => by rw [h, hmPre] at hr1; cases hr1; exact hmNotIns hLR
            have h2 := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr1
            unfold chainInsShares Chain.acctOrEmpty; rw [hr1, h2]
          rw [hMapEq]; exact hM1.2 rKeys mAcct hNd hm1 hLiveM hPreR)
    -- 4. dexBirthFrozen
    (fun hd a1 _ h1 _ hLive => by rw [hd, hmPre] at h1; cases h1; exact absurd hLive hmNotDex)
    -- 5. mktBirthFrozen
    (fun mKey a1 a2 hd h1 h2 _ _ i hi => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      apply hmByteEq i (by unfold MktBirthFrozenOff at hi; omega)
        (by unfold MktBirthFrozenOff at hi; omega) (fun _ => by unfold MktBirthFrozenOff at hi; omega))
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hC hmNotClosed)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL hmNotPfl)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by subst hd; rw [hmPre] at h1; cases h1; exact absurd hL hmNotIns)
    -- 9. insNavMonotone
    (fun mKey a1 a2 hd _ _ h1 h2 _ _ _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have hInsEq : acctMktInsurance mPost = acctMktInsurance mPre :=
        hmU64Eq MktOff.insurance.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hShEq : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre :=
        hmU64Eq MktOff.totalInsShares.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      rw [hInsEq, hShEq]; exact Nat.le_refl _)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey a1 a2 hd h1 h2 _ hNoBk1 _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have hOiL : acctMktOiLong mPost = acctMktOiLong mPre :=
        hmU64Eq MktOff.oiLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hOiS : acctMktOiShort mPost = acctMktOiShort mPre :=
        hmU64Eq MktOff.oiShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre :=
        hmU64Eq MktOff.rawBasisLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre :=
        hmU64Eq MktOff.rawBasisShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hAL : acctMktAdlLong mPost = acctMktAdlLong mPre :=
        hmU64Eq MktOff.adlLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hAS : acctMktAdlShort mPost = acctMktAdlShort mPre :=
        hmU64Eq MktOff.adlShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have ⟨hDef1, hFlatL1, hFlatS1⟩ := hNoBk1 hmPreLive
      rw [hOiL, hOiS, hRL, hRS, hAL, hAS]
      refine ⟨fun hDef2 => ?_, hFlatL1, hFlatS1⟩
      by_cases hE : isEmpty = true
      · simp only [isEmpty, Bool.and_eq_true, beq_iff_eq] at hE
        rcases hE with ⟨⟨⟨hOL0, hOS0⟩, hRL0⟩, hRS0⟩
        have hRLp : acctMktRawBasisLong mPre = 0 := by
          unfold acctMktRawBasisLong
          have h1 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.rawBasisLong.toNat) (by rw [hOr0, hmSz]; decide)
          rw [hOr0] at h1; rw [← h1, show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, ← hEqPreC MktOff.rawBasisLong (by decide)]; exact hRL0
        have hRSp : acctMktRawBasisShort mPre = 0 := by
          unfold acctMktRawBasisShort
          have h1 := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 (off := MktOff.rawBasisShort.toNat) (by rw [hOr0, hmSz]; decide)
          rw [hOr0] at h1; rw [← h1, show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, ← hEqPreC MktOff.rawBasisShort (by decide)]; exact hRS0
        have ⟨hOLp, hALp⟩ := hFlatL1 hRLp
        have ⟨hOSp, hASp⟩ := hFlatS1 hRSp
        exact ⟨hOLp.trans hRLp.symm, hOSp.trans hRSp.symm, hALp, hASp⟩
      · have hDefEq : acctMktDeficitMode mPost = acctMktDeficitMode mPre :=
          hmByteEq 5 (by decide) (by omega) (fun hT => absurd hT hE)
        exact hDef1 (hDefEq ▸ hDef2))
    -- 11. mktAdlProRataPres
    (fun mKey a1 a2 hd h1 h2 _ _ hAdl1 _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      have hOiL : acctMktOiLong mPost = acctMktOiLong mPre :=
        hmU64Eq MktOff.oiLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hOiS : acctMktOiShort mPost = acctMktOiShort mPre :=
        hmU64Eq MktOff.oiShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hRL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre :=
        hmU64Eq MktOff.rawBasisLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hRS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre :=
        hmU64Eq MktOff.rawBasisShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hAL : acctMktAdlLong mPost = acctMktAdlLong mPre :=
        hmU64Eq MktOff.adlLong.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hAS : acctMktAdlShort mPost = acctMktAdlShort mPre :=
        hmU64Eq MktOff.adlShort.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      rw [hOiL, hOiS, hRL, hRS, hAL, hAS]
      exact hAdl1 hmPreLive)
    -- 12. mktValueConserved
    (fun mKey a1 a2 hd h1 h2 _ _ _ => by
      subst hd; rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
      unfold MktValueEvent.valid MktValueEvent.zero; dsimp only
      refine ⟨(fun h => by cases h), ?_⟩
      have hPnl : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre :=
        hmU64Eq MktOff.totalPosPnl.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      have hPool : acctMktRealizedPool mPost = acctMktRealizedPool mPre :=
        hmU64Eq MktOff.realizedPool.toNat (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (fun _ => by decide)
      rw [hPnl, hPool]; omega)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      subst hd; rw [hmPre] at h1; cases h1; exact absurd hL1 hmNotPfl)
    -- 14. mktLifecycle
    (fun m a1 hd h1 _ => by
      subst hd; rw [hmPre] at h1; cases h1
      refine ⟨mPost, hmPost, Or.inl hmPostLive, fun _ hDef1 => ?_⟩
      unfold acctMktDeficitMode at hDef1 ⊢
      rw [hmPByte MktOff.deficitMode.toNat (by rw [hmSz]; decide)]
      have hPre5 : sPre.mem (mData + MktOff.deficitMode) = 0 := by
        have hB5 := hI0.2.2.2.2.2.2.2.2.2 MktOff.deficitMode.toNat (by rw [hOr0, hmSz]; decide)
        rw [hOr0] at hB5; exact hB5.trans hDef1
      exact hDefZero hPre5)
    -- 15. noNoneToLiveMkt
    (fun _ _ hd hNone _ _ => by subst hd; rw [hmPre] at hNone; cases hNone)
  exact ⟨hRes.1, hRes.2⟩

/-! #### 3.3 Op 2 (`CreateMarket`) — Compiled `ChainStepSummary` -/

/-- Inner market-initialization write spec for `handleCreateMarket` (lines 868–893). -/
private theorem createMarket_writeMkt_spec
    (dex oracleAuth : AccountView) (mData ixPtr : Ptr)
    (mid initPrice exitWindow maxStaleness imBps mmBps liqFeeBps tradeFeeBps maxMoveBps maxOi minMm rewardBps fundingCfg : UInt64)
    (s1 sPost : SvmState) (hm : MktPtrValid mData) (hSp : StackRoom s1 48)
    (hK0NW : (AccountView.keyPtr dex).toNat + 32 ≤ 2 ^ 64)
    (hK3NW : (AccountView.keyPtr oracleAuth).toNat + 32 ≤ 2 ^ 64)
    (hIxNW : rewardBps > 0 → (ixPtr + 89).toNat + 32 ≤ 2 ^ 64)
    (hOk : (do
      Program.zeroWordsLoop mData 0 (MktOff.size >>> 3)
      storeU32 mData MktOff.magic MAGIC_MARKET
      storeU8  mData MktOff.status STATUS_ACTIVE
      storeU64 mData MktOff.marketId mid
      pubkeyCopy (mData + MktOff.dex)        (AccountView.keyPtr dex)
      pubkeyCopy (mData + MktOff.oracleAuth) (AccountView.keyPtr oracleAuth)
      storeU64 mData MktOff.markPrice initPrice
      storeU64 mData MktOff.lastOracleSlot (← Program.getClockSlot)
      storeU64 mData MktOff.exitWindow exitWindow
      storeU64 mData MktOff.maxStaleness maxStaleness
      storeU64 mData MktOff.imBps imBps
      storeU64 mData MktOff.mmBps mmBps
      storeU64 mData MktOff.liqFeeBps liqFeeBps
      storeU64 mData MktOff.tradeFeeBps tradeFeeBps
      storeU64 mData MktOff.maxMoveBps maxMoveBps
      storeU64 mData MktOff.maxOi maxOi
      storeU64 mData MktOff.adlLong ADL_ONE
      storeU64 mData MktOff.adlShort ADL_ONE
      storeU64 mData MktOff.kLong K_ZERO
      storeU64 mData MktOff.kShort K_ZERO
      storeU64 mData MktOff.minMm minMm
      storeU64 mData MktOff.rewardBps rewardBps
      if rewardBps > 0 then
        pubkeyCopy (mData + MktOff.rewardRecipient) (ixPtr + 89)
      storeU64 mData MktOff.fundingCfg fundingCfg
      storeU64 mData MktOff.premiumEwma PREM_ZERO) s1 = .ok () sPost) :
    memEqOutside sPost.mem s1.mem (MemStackOr (inSpanNat mData MktOff.size.toNat)) ∧
    sPost.readU32 (mData + 0) = MAGIC_MARKET ∧
    sPost.readU64 (mData + MktOff.rewardBps) = rewardBps ∧
    sPost.readU64 (mData + MktOff.totalInsShares) = 0 ∧
    sPost.readU64 (mData + MktOff.oiLong) = 0 ∧
    sPost.readU64 (mData + MktOff.oiShort) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisLong) = 0 ∧
    sPost.readU64 (mData + MktOff.rawBasisShort) = 0 ∧
    sPost.readU64 (mData + MktOff.adlLong) = ADL_ONE ∧
    sPost.readU64 (mData + MktOff.adlShort) = ADL_ONE := by
  have hS : MktOff.size.toNat = 368 := rfl
  have hNW : mData.toNat + 368 ≤ 2 ^ 64 := by have := hm.2; omega
  have hOff : ∀ c : UInt64, c.toNat < 368 → (mData + c).toNat = mData.toNat + c.toNat :=
    fun c hc => u64_add_toNat_noWrap (by omega)
  rcases (bind_ok_iff _ _ _ _ _).mp hOk with ⟨⟨⟩, z0, hz0, k⟩
  have hZW := zeroWordsLoop_writesWithin mData 0 (MktOff.size >>> 3)
    (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 368 := (by decide); omega) (by decide) s1 () z0 hz0
  have hZBytes := zeroWordsLoop_zero_bytes mData 0 (MktOff.size >>> 3)
    (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 368 := (by decide); omega) (by decide) s1 z0 hz0
  have hZSp := (zeroWordsLoop_preserves_meta mData 0 (MktOff.size >>> 3) s1 z0 hz0).1
  -- Peel the 24 sequential writes
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t1, ht1, k⟩; rw [storeU32_ok_iff] at ht1
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t2, ht2, k⟩; rw [storeU8_ok_iff] at ht2
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t3, ht3, k⟩; rw [storeU64_ok_iff] at ht3
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t4, ht4, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t5, ht5, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t6, ht6, k⟩; rw [storeU64_ok_iff] at ht6
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨clk, t6c, hClk, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t7, ht7, k⟩; rw [storeU64_ok_iff] at ht7
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t8, ht8, k⟩; rw [storeU64_ok_iff] at ht8
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t9, ht9, k⟩; rw [storeU64_ok_iff] at ht9
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t10, ht10, k⟩; rw [storeU64_ok_iff] at ht10
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t11, ht11, k⟩; rw [storeU64_ok_iff] at ht11
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t12, ht12, k⟩; rw [storeU64_ok_iff] at ht12
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t13, ht13, k⟩; rw [storeU64_ok_iff] at ht13
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t14, ht14, k⟩; rw [storeU64_ok_iff] at ht14
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t15, ht15, k⟩; rw [storeU64_ok_iff] at ht15
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t16, ht16, k⟩; rw [storeU64_ok_iff] at ht16
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t17, ht17, k⟩; rw [storeU64_ok_iff] at ht17
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t18, ht18, k⟩; rw [storeU64_ok_iff] at ht18
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t19, ht19, k⟩; rw [storeU64_ok_iff] at ht19
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t20, ht20, k⟩; rw [storeU64_ok_iff] at ht20
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t21, ht21, k⟩; rw [storeU64_ok_iff] at ht21
  rcases do_if_jp_ok k with ⟨t22, ht22, k⟩
  rcases (bind_ok_iff _ _ _ _ _).mp k with ⟨⟨⟩, t23, ht23, ht24⟩; rw [storeU64_ok_iff] at ht23; rw [storeU64_ok_iff] at ht24
  have hPC4 := pubkeyCopy_ok_spec _ _ t3 t4 (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hK0NW ht4
  have hPC5 := pubkeyCopy_ok_spec _ _ t4 t5 (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hK3NW ht5
  have hSp6 : StackRoom t6 41 := by
    have hE : t6.stackSp = s1.stackSp := by
      rw [(w64_meta ht6).1, hPC5.1, hPC4.1, (w64_meta ht3).1, (w8_meta ht2).1, (w32_meta ht1).1, hZSp]
    unfold StackRoom; rw [hE]; exact ⟨by have := hSp.1; omega, hSp.2⟩
  have ⟨_, hAccClk, _⟩ := getClockSlot_step clk t6 t6c hSp6 hClk
  have hT22 : ∀ x : UInt64, ¬ inSpanNat (mData + MktOff.rewardRecipient) 32 x → t22.mem x = t21.mem x := fun x hx => by
    rcases ite_pure_ok_iff.mp ht22 with ⟨hPos, hC⟩ | ⟨_, hC⟩
    · exact (pubkeyCopy_ok_spec _ _ t21 t22 (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 320 := rfl; omega) (hIxNW hPos) hC).2.2.2.2.2.2 x hx
    · subst t22; rfl
  -- Helper: any byte `x` with `ACC_MEM_LO ≤ x` outside a sub-window `[lo, hi)` of `mData` is preserved across `t7..sPost`
  have hMid200_240 : ∀ x : UInt64, mData.toNat + 200 ≤ x.toNat → x.toNat < mData.toNat + 240 → sPost.mem x = z0.mem x := by
    intro x hx1 hx2
    have hW64Out : ∀ {a b : SvmState} {c v : UInt64}, b = a.writeU64 (mData + c) v →
        c.toNat + 8 ≤ 368 → (c.toNat + 8 ≤ 200 ∨ 240 ≤ c.toNat) → b.mem x = a.mem x := fun {a b c v} h hc hd =>
      w64_mem_out x h (by rw [hOff c (by omega)]; omega) (by rw [hOff c (by omega)]; omega)
    rw [hW64Out ht24 (by decide) (by decide), hW64Out ht23 (by decide) (by decide),
        hT22 x (by unfold inSpanNat; rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 320 := rfl; omega),
        hW64Out ht21 (by decide) (by decide), hW64Out ht20 (by decide) (by decide),
        hW64Out ht19 (by decide) (by decide), hW64Out ht18 (by decide) (by decide),
        hW64Out ht17 (by decide) (by decide), hW64Out ht16 (by decide) (by decide),
        hW64Out ht15 (by decide) (by decide), hW64Out ht14 (by decide) (by decide),
        hW64Out ht13 (by decide) (by decide), hW64Out ht12 (by decide) (by decide),
        hW64Out ht11 (by decide) (by decide), hW64Out ht10 (by decide) (by decide),
        hW64Out ht9 (by decide) (by decide), hW64Out ht8 (by decide) (by decide),
        hW64Out ht7 (by decide) (by decide),
        hAccClk x (by have := hm.1; omega),
        hW64Out ht6 (by decide) (by decide),
        hPC5.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega),
        hPC4.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega),
        hW64Out ht3 (by decide) (by decide),
        w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega),
        w32_mem_out x ht1 (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega)
          (Or.inr (by rw [hOff MktOff.magic (by decide)]; have : MktOff.magic.toNat = 0 := rfl; omega))]
  have hZeroField : ∀ c : UInt64, 200 ≤ c.toNat → c.toNat + 8 ≤ 240 → sPost.readU64 (mData + c) = 0 := fun c hc1 hc2 => by
    apply readU64_zero_of_zero_bytes (by rw [hOff c (by omega)]; omega)
    intro x hx; unfold inSpanNat at hx; rw [hOff c (by omega)] at hx
    rw [hMid200_240 x (by omega) (by omega)]
    exact hZBytes x (by unfold inSpanNat; rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 368 := (by decide); omega)
  have hAfter_t17 : ∀ x : UInt64, mData.toNat ≤ x.toNat → x.toNat < mData.toNat + 256 → sPost.mem x = t17.mem x := fun x hx1 hx2 => by
    have hW64 : ∀ {a b : SvmState} {c v : UInt64}, b = a.writeU64 (mData + c) v →
        c.toNat + 8 ≤ 368 → 256 ≤ c.toNat → b.mem x = a.mem x := fun {a b c v} h hc hd =>
      w64_mem_out x h (by rw [hOff c (by omega)]; omega) (Or.inl (by rw [hOff c (by omega)]; omega))
    rw [hW64 ht24 (by decide) (by decide), hW64 ht23 (by decide) (by decide),
        hT22 x (by unfold inSpanNat; rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 320 := rfl; omega),
        hW64 ht21 (by decide) (by decide), hW64 ht20 (by decide) (by decide),
        hW64 ht19 (by decide) (by decide), hW64 ht18 (by decide) (by decide)]
  have hAfter_t21 : ∀ x : UInt64, mData.toNat ≤ x.toNat → x.toNat < mData.toNat + 312 → sPost.mem x = t21.mem x := fun x hx1 hx2 => by
    have hW64 : ∀ {a b : SvmState} {c v : UInt64}, b = a.writeU64 (mData + c) v →
        c.toNat + 8 ≤ 368 → 312 ≤ c.toNat → b.mem x = a.mem x := fun {a b c v} h hc hd =>
      w64_mem_out x h (by rw [hOff c (by omega)]; omega) (Or.inl (by rw [hOff c (by omega)]; omega))
    rw [hW64 ht24 (by decide) (by decide), hW64 ht23 (by decide) (by decide),
        hT22 x (by unfold inSpanNat; rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 320 := rfl; omega)]
  refine ⟨fun x hx => ?_, ?_, ?_,
    hZeroField MktOff.totalInsShares (by decide) (by decide),
    hZeroField MktOff.oiLong (by decide) (by decide),
    hZeroField MktOff.oiShort (by decide) (by decide),
    hZeroField MktOff.rawBasisLong (by decide) (by decide),
    hZeroField MktOff.rawBasisShort (by decide) (by decide), ?_, ?_⟩
  · have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := fun h => hx (Or.inl h)
    have hNotIn : ¬ inSpanNat mData 368 x := fun h => hx (Or.inr h)
    have hxOut : x.toNat < mData.toNat ∨ mData.toNat + 368 ≤ x.toNat := by unfold inSpanNat at hNotIn; omega
    rw [w64_mem_out_off x ht24 hNW (by decide) hxOut, w64_mem_out_off x ht23 hNW (by decide) hxOut,
        hT22 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.rewardRecipient (by decide)]; omega)
          (by rw [hOff MktOff.rewardRecipient (by decide)]; have : MktOff.rewardRecipient.toNat = 320 := rfl; omega) hxOut),
        w64_mem_out_off x ht21 hNW (by decide) hxOut, w64_mem_out_off x ht20 hNW (by decide) hxOut,
        w64_mem_out_off x ht19 hNW (by decide) hxOut, w64_mem_out_off x ht18 hNW (by decide) hxOut,
        w64_mem_out_off x ht17 hNW (by decide) hxOut, w64_mem_out_off x ht16 hNW (by decide) hxOut,
        w64_mem_out_off x ht15 hNW (by decide) hxOut, w64_mem_out_off x ht14 hNW (by decide) hxOut,
        w64_mem_out_off x ht13 hNW (by decide) hxOut, w64_mem_out_off x ht12 hNW (by decide) hxOut,
        w64_mem_out_off x ht11 hNW (by decide) hxOut, w64_mem_out_off x ht10 hNW (by decide) hxOut,
        w64_mem_out_off x ht9 hNW (by decide) hxOut, w64_mem_out_off x ht8 hNW (by decide) hxOut,
        w64_mem_out_off x ht7 hNW (by decide) hxOut, hAccClk x hNotSt,
        w64_mem_out_off x ht6 hNW (by decide) hxOut,
        hPC5.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.oracleAuth (by decide)]; omega)
          (by rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega) hxOut),
        hPC4.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hOff MktOff.dex (by decide)]; omega)
          (by rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega) hxOut),
        w64_mem_out_off x ht3 hNW (by decide) hxOut, w8_mem_out_off x ht2 hNW (by decide) hxOut,
        w32_mem_out_off x ht1 hNW (by decide) hxOut,
        hZW x (by rw [u64_add_0]; have : (MktOff.size >>> 3).toNat * 8 = 368 := (by decide); rw [this]; exact hNotIn)]
  · rw [readU32_eq_of_mem_agree (s2 := t1) (by rw [u64_add_0]; omega) (fun x hx => by
      unfold inSpanNat at hx; rw [u64_add_0] at hx
      have hW64 : ∀ {a b : SvmState} {c v : UInt64}, b = a.writeU64 (mData + c) v →
          c.toNat + 8 ≤ 368 → 4 ≤ c.toNat → b.mem x = a.mem x := fun {a b c v} h hc hd =>
        w64_mem_out x h (by rw [hOff c (by omega)]; omega) (Or.inl (by rw [hOff c (by omega)]; omega))
      rw [hAfter_t17 x hx.1 (by omega),
          hW64 ht17 (by decide) (by decide), hW64 ht16 (by decide) (by decide),
          hW64 ht15 (by decide) (by decide), hW64 ht14 (by decide) (by decide),
          hW64 ht13 (by decide) (by decide), hW64 ht12 (by decide) (by decide),
          hW64 ht11 (by decide) (by decide), hW64 ht10 (by decide) (by decide),
          hW64 ht9 (by decide) (by decide), hW64 ht8 (by decide) (by decide),
          hW64 ht7 (by decide) (by decide),
          hAccClk x (by have := hm.1; omega),
          hW64 ht6 (by decide) (by decide),
          hPC5.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.oracleAuth (by decide)]; have : MktOff.oracleAuth.toNat = 48 := rfl; omega),
          hPC4.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff MktOff.dex (by decide)]; have : MktOff.dex.toNat = 16 := rfl; omega),
          hW64 ht3 (by decide) (by decide),
          w8_mem_out x ht2 (by rw [hOff MktOff.status (by decide)]; have : MktOff.status.toNat = 4 := rfl; omega)]),
      ht1, show MktOff.magic = 0 from rfl, readU32_writeU32_same]
  · rw [readU64_eq_of_mem_agree (s2 := t21) (by rw [hOff MktOff.rewardBps (by decide)]; have : MktOff.rewardBps.toNat = 304 := rfl; omega)
      (fun x hx => hAfter_t21 x (by unfold inSpanNat at hx; rw [hOff MktOff.rewardBps (by decide)] at hx; omega)
        (by unfold inSpanNat at hx; rw [hOff MktOff.rewardBps (by decide)] at hx; have : MktOff.rewardBps.toNat = 304 := rfl; omega)),
      w64_rd_same ht21]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; omega)
        (by unfold inSpanNat at hx; rw [hOff MktOff.adlLong (by decide)] at hx; have : MktOff.adlLong.toNat = 240 := rfl; omega)),
      w64_rd_disj ht17 (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
        (by rw [hOff MktOff.adlLong (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; omega)
        (Or.inr (by rw [hOff MktOff.adlLong (by decide), hOff MktOff.adlShort (by decide)]; have : MktOff.adlLong.toNat = 240 := rfl; have : MktOff.adlShort.toNat = 248 := rfl; omega)),
      w64_rd_same ht16]
  · rw [readU64_eq_of_mem_agree (s2 := t17) (by rw [hOff MktOff.adlShort (by decide)]; have : MktOff.adlShort.toNat = 248 := rfl; omega)
      (fun x hx => hAfter_t17 x (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; omega)
        (by unfold inSpanNat at hx; rw [hOff MktOff.adlShort (by decide)] at hx; have : MktOff.adlShort.toNat = 248 := rfl; omega)),
      w64_rd_same ht17]

theorem op2_createMarket_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  have hSp0 : StackRoom sPre 128 := ⟨by change 128 ≤ STACK_MEM_HI.toNat; decide, Nat.le_refl _⟩
  unfold Program.handleCreateMarket at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, mkt, mint, oracleAuth, creatorRaw, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parse5_ok hP with ⟨rfl, hLen5, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMLen : 5 ≤ metas.length := by rw [txAccSpecs_length] at hLen5; exact hLen5
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm2, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hm3, hCall⟩
  have hnd0 : (specs[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm0).1
  have hnd1 : (specs[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm1).1
  have hnd3 : (specs[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false :=
    nonDup_of_marker_on_validInput hv (by omega) ((prog_requireNonDup_ok_iff _ _ _).mp hm3).1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨creator, s0', hRes, hCall⟩
  have hs0' : s0' = sPre := ((AccountView.resolveDup_ok_iff _ _ _ _ _ _ _).mp hRes).1; subst s0'
  have ⟨hIxLen, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key
  have hWrt0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrtD).1
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 hB h0 hnd0 (by decide) hChkD
  obtain ⟨hWrt1, mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_fresh4 hB h1 hnd1 (by decide) hChkM
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hmV : MktPtrValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
  -- Peel ix loads & parameter checks
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  rcases do_if_val_jp_ok hCall with ⟨rewardBps, sR, hRewL, hCall⟩
  have hsR : sR = sPre := by
    by_cases h : UInt64.ofNat ix.size ≥ 121
    · simp only [h, ↓reduceIte, loadU64_ok_iff] at hRewL; exact hRewL.2
    · simp only [h, ↓reduceIte, pure_ok_iff] at hRewL; exact hRewL.2
  subst sR
  rcases do_if_val_jp_ok hCall with ⟨fundingCfg, sF, hFndL, hCall⟩
  have hsF : sF = sPre := by
    by_cases h : UInt64.ofNat ix.size ≥ 129
    · simp only [h, ↓reduceIte, loadU64_ok_iff] at hFndL; exact hFndL.2
    · simp only [h, ↓reduceIte, pure_ok_iff] at hFndL; exact hFndL.2
  subst sF
  dsimp only at hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have ⟨hRewLeB, hCall⟩ := bind_require_ok hCall
  have hRewLe : rewardBps.toNat ≤ BPS_DEN.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hRewLeB)
  rcases do_if_jp_ok hCall with ⟨sZ, hZ, hCall⟩
  have hsZ : sZ = sPre := by
    rcases ite_pure_ok_iff.mp hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩
    · exact ((require_ok_iff _ _ _ _ _).mp hZ).2
    · exact hZ
  subst sZ
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sC, hChkF, hCall⟩
  have ⟨hsC, _⟩ := kernel_checkFundingCfg_spec _ _ _ _ sPre sC hChkF; subst sC
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨initNot, sN, hMulN, hCall⟩
  have ⟨_, _, hSpN, _⟩ := Math.mulDiv64Ceil_ok_spec _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)).1 hMulN
  have hAccN := WritesWithin.mulDiv64Ceil_stack_frame _ _ POS_SCALE initNot sPre sN (hSp0.mono (by omega)).1 hSp0.2 hMulN
  have hStN := StackStep.of_mulDiv (hSp0.mono (by omega)) hSpN
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 _ _) hCall with ⟨nextMid, _, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hs1, hWriteM⟩; rw [storeU64_ok_iff] at hs1
  have hSp1 : StackRoom s1 48 := by
    have h := hStN.room_after (need := 48) (hSp0.mono (by omega)); unfold StackRoom at h ⊢; rw [(w64_meta hs1).1]; exact h
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3).key).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hK0NW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat + 32 ≤ 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hK3NW : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)).toNat + 32 ≤ 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hIxNW : rewardBps > 0 → (afterAccsPtr ACC_MEM_LO specs + 8 + 89).toNat + 32 ≤ 2 ^ 64 := fun hPos => by
    have hA : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs specs.length :=
      hv.accPtr_toNat (Nat.le_refl _)
    have hOffLe : accOffsetNat specs specs.length ≤ totalAccsBytes specs :=
      accOffsetNat_le_total (accs := specs) (Nat.le_refl specs.length)
    have hNWv : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (UInt64.ofNat ix.size).toNat + 32 < 2 ^ 64 := hv.noWrap
    have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := hB.2.2; omega)]
    have hGe121 : 121 ≤ ix.size := by
      by_cases h121 : UInt64.ofNat ix.size ≥ 121
      · have h1 := UInt64.le_iff_toNat_le.mp h121
        rw [hIxSz] at h1; exact h1
      · simp only [h121, ↓reduceIte, pure_ok_iff] at hRewL
        have h0 : rewardBps = 0 := hRewL.1
        rw [h0] at hPos; exact absurd hPos (by decide)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h89 : (89 : UInt64).toNat = 89 := rfl
    have hAdd1 : (afterAccsPtr ACC_MEM_LO specs + 8).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 :=
      u64_add_toNat_noWrap (by rw [hA]; omega)
    have hAdd2 : (afterAccsPtr ACC_MEM_LO specs + 8 + 89).toNat = (afterAccsPtr ACC_MEM_LO specs).toNat + 8 + 89 := by
      rw [u64_add_toNat_noWrap (by rw [hAdd1, hA]; omega), hAdd1, h89]
    rw [hAdd2, hA]; omega
  rcases createMarket_writeMkt_spec (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 3)
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) (afterAccsPtr ACC_MEM_LO specs + 8)
      _ _ _ _ _ _ _ _ _ _ _ rewardBps fundingCfg s1 sPost hmV hSp1 hK0NW hK3NW hIxNW hWriteM with
    ⟨hWMOut, hMagM, hRewM, hSh0, hOiL0, hOiS0, hRL0, hRS0, hAL1, hAS1⟩
  have hD72 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId).toNat =
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + 72 :=
    u64_add_toNat_noWrap (by have : DexOff.nextMarketId.toNat = 72 := rfl; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
  have hMemOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x →
      sPost.mem x = sPre.mem x := fun x hx hND hNM => by
    have hNotSt : ¬ (x.toNat < STACK_MEM_HI.toNat) := by have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := (by decide); omega
    rw [hWMOut x (fun h => h.elim hNotSt hNM),
        hs1, mem_writeU64_outside_span _ _ x _ (by rw [hD72]; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega) hND,
        hAccN x hNotSt]
  have hP0D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hP1D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hOut1_of_0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) dPre.data.size x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size.toNat x := fun x hx hin =>
    inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
      (slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin)
      (by change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x; rw [hOr0]; exact hx)
  have hOut0_of_1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) mPre.data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.nextMarketId) 8 x := fun x hx hin => by
    have hF0 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0) (c.acctOrEmpty k0).data.size x := by
      change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x
      rw [hOr0, hdSz]; unfold inSlotFull inSpanNat; unfold inSpan at hin; rw [hD72, hP0D] at hin
      have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.size.toNat = 128 := rfl; omega
    exact inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hF0
      (by change inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x; rw [hOr1]; exact hx)
  obtain ⟨dPost, hdPost, hdPOwn, hdPSz, _, hdPByte, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hWrt0
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h40 : (accPtr ACC_MEM_LO specs 0 + 40).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; have : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1; omega)
        (by unfold inSpanNat at hx; unfold inSpan; rw [hD72, hP0D]; have h40 : (accPtr ACC_MEM_LO specs 0 + 40).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; omega)
        (hOut1_of_0 x (by have h := slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx; rw [hOr0] at h; exact h)))
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h80 : (accPtr ACC_MEM_LO specs 0 + 80).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; have : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1; omega)
        (by unfold inSpanNat at hx; unfold inSpan; rw [hD72, hP0D]; have h80 : (accPtr ACC_MEM_LO specs 0 + 80).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 0 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; omega)
        (hOut1_of_0 x (by have h := slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx; rw [hOr0] at h; exact h)))
  obtain ⟨mPost, hmPost, hmPOwn, hmPSz, _, _, _, hmPU32, hmPU64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hWrt1
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h40 : (accPtr ACC_MEM_LO specs 1 + 40).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; have : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1; omega)
        (hOut0_of_1 x (by have h := slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx; rw [hOr1] at h; exact h))
        (by unfold inSpanNat at hx ⊢; rw [hP1D]; have h40 : (accPtr ACC_MEM_LO specs 1 + 40).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 40).toNat ≤ _ ∧ _ at hx; rw [h40] at hx; omega))
      (fun x hx => hMemOut x (by unfold inSpanNat at hx; have h80 : (accPtr ACC_MEM_LO specs 1 + 80).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; have : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1; omega)
        (hOut0_of_1 x (by have h := slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx; rw [hOr1] at h; exact h))
        (by unfold inSpanNat at hx ⊢; rw [hP1D]; have h80 : (accPtr ACC_MEM_LO specs 1 + 80).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega); change (accPtr ACC_MEM_LO specs 1 + 80).toNat ≤ _ ∧ _ at hx; rw [h80] at hx; omega))
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 72 ∨ 80 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    apply slot_byte_eq_of_mem_agree hB h0 rfl hnd0 hdPre hdPByte hi
    have hAi : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat =
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + i :=
      u64_add_ofNat_toNat_noWrap (by rw [hdSz] at hi; have : DexOff.size.toNat = 128 := rfl; have := hdV.2; omega)
    exact hMemOut _ (by rw [hAi, hP0D]; have : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1; omega)
      (by unfold inSpan; rw [hD72, hAi]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (hOut1_of_0 _ (by
        have hIn : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) (c.acctOrEmpty (metas[0]'h0).key).data.size
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i) := by
          change (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat ∧
            (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat < (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)).toNat + (c.acctOrEmpty k0).data.size
          rw [hAi, hOr0]; omega
        have h := slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (Nat.le_refl _) _ hIn
        rw [hOr0] at h; exact h))
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPOwn.trans hdOwn, hdPSz.trans hdSz, ?_⟩
    unfold acctMagic; rw [Spec.byteArrayReadU32_eq_of_bytes fun j hj => hdByteEq (0 + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))]
    exact hdMag
  have hmPostLive : isLiveMktAcct df.percProgId mPost := by
    refine ⟨hmPOwn.trans hmOwn, hmPSz.trans hmSz, ?_⟩
    unfold acctMagic; rw [hmPU32 0 (by rw [hmSz]; decide), show UInt64.ofNat 0 = 0 from rfl]; exact hMagM
  have hNotLiveM := not_live_of_magic0 df.percProgId hmMag
  have hdNotMkt : ¬ isLiveMktAcct df.percProgId dPost := fun h => by have := h.2.2; rw [hdPostLive.2.2] at this; exact absurd this (by decide)
  have hdNotIns : ¬ isLiveInsAcct df.percProgId dPost := fun h => by have := h.2.2; rw [hdPostLive.2.2] at this; exact absurd this (by decide)
  have hmNotIns : ¬ isLiveInsAcct df.percProgId mPost := fun h => by have := h.2.2; rw [hmPostLive.2.2] at this; exact absurd this (by decide)
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo => by
    apply hMemOut x hx
    · intro hin; apply hNo 0 h0 hnd0 (Or.inl rfl)
      change inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x
      rw [hOr0, hdSz]; unfold inSlotFull inSpanNat; unfold inSpan at hin; rw [hD72, hP0D] at hin
      have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.size.toNat = 128 := rfl; omega
    · intro hin; apply hNo 1 h1 hnd1 (Or.inr rfl)
      exact slot_data_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz]; exact Nat.le_refl _) x hin
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := by
        rintro (h | h)
        · rw [h, hdPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hdSz] at this; exact absurd this (by decide)
        · rw [h, hmPre] at hvA; cases hvA; have := hvSpl.2.1; rw [hmSz] at this; exact absurd this (by decide)
      have hvPost := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA
      by_cases hEq : df.dexKey = k0
      · rw [hEq, hdPre] at hdA; cases hdA
        have hEqB : ∀ off : Nat, off + 8 ≤ 128 → 80 ≤ off →
            byteArrayReadU64 dPost.data off = byteArrayReadU64 dPre.data off := fun off hfit hout =>
          Spec.byteArrayReadU64_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inr (by omega))
        have hEqPk : ∀ off : Nat, off + 32 ≤ 72 →
            byteArrayReadPubkey dPost.data off = byteArrayReadPubkey dPre.data off := fun off hfit =>
          Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hdByteEq (off + j) (by rw [hdSz]; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl (by omega))
        refine ⟨hVT, dPost, vA, by rw [hEq]; exact hdPost, hdPostLive, ?_, ?_, ?_, hvPost, hvSpl, hvM, hvO, hvD, ?_⟩
        · unfold acctDexQuoteMint; rw [hEqPk _ (by decide)]; exact hQM
        · unfold acctDexVaultPda; rw [hEqPk _ (by decide)]; exact hVP
        · unfold acctDexFourBuckets acctDexTotalCapital acctDexTotalInsurance acctDexTotalResidual acctDexTotalRewards acctDexVaultBalance
          rw [hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide),
              hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide), hEqB _ (by decide) (by decide)]; exact h4B
        · unfold acctDexVaultBalance; rw [hEqB _ (by decide) (by decide)]; exact hLe
      · have hdNotD : ¬ DirtyKeys df.dexKey := by
          rintro (h | h)
          · exact hEq h
          · rw [h, hmPre] at hdA; cases hdA; exact hNotLiveM.1 hdLive
        exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
          hdLive, hQM, hVP, h4B, hvPost, hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd _ h2 hLive _ => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hLive hdNotMkt
      · rw [hmPost] at h2; cases h2
        unfold acctMktRewardBps; rw [hmPU64 MktOff.rewardBps.toNat (by rw [hmSz]; decide),
          show UInt64.ofNat MktOff.rewardBps.toNat = MktOff.rewardBps from rfl, hRewM]
        exact hRewLe)
    -- 3. receiptsBoundedPres
    (fun hAll mKey => by
      have hM1 := hAll mKey
      by_cases hEq1 : mKey = k1
      · subst hEq1
        refine ⟨fun _ _ _ _ _ _ => ⟨mPost, hmPost, Or.inl hmPostLive⟩, fun rKeys mAcct _ hm2 _ hAllR => ?_⟩
        rw [hmPost] at hm2; cases hm2
        have hAll0 : ∀ rKey ∈ rKeys, (chainInsShares (commitTx c metas signers sPost) rKey).toNat = 0 := by
          intro rKey hrk; obtain ⟨rAcct, hr2, hLR, hMk⟩ := hAllR rKey hrk
          have hneR : ¬ DirtyKeys rKey := by
            rintro (rfl | rfl)
            · rw [hdPost] at hr2; cases hr2; exact hdNotIns hLR
            · rw [hmPost] at hr2; cases hr2; exact hmNotIns hLR
          have hr1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr2 (by rw [hLR.2.1]; decide)
          unfold chainInsShares Chain.acctOrEmpty; rw [hr2]
          by_cases hPos : 0 < (acctInsShares rAcct).toNat
          · exfalso; obtain ⟨m1, hm1, hLM1⟩ := hM1.1 rKey rAcct hr1 hLR hMk hPos
            rw [hmPre] at hm1; cases hm1; exact hLM1.elim hNotLiveM.2.1 hNotLiveM.2.2.2.2
          · exact Nat.eq_zero_of_not_pos hPos
        have hSum0 : listSum (rKeys.map (fun rKey => (chainInsShares (commitTx c metas signers sPost) rKey).toNat)) = 0 := by
          rw [listSum_map_eq_of_eq rKeys _ (fun _ => 0) hAll0, listSum_map_const_zero]
        rw [hSum0]; exact Nat.zero_le _
      · refine ⟨fun rKey rAcct hr2 hLiveR hMkt hPos => ?_, fun rKeys mAcct hNd hm2 hLiveM hAllR => ?_⟩
        · have hneR : ¬ DirtyKeys rKey := by
            rintro (rfl | rfl)
            · rw [hdPost] at hr2; cases hr2; exact hdNotIns hLiveR
            · rw [hmPost] at hr2; cases hr2; exact hmNotIns hLiveR
          have hr1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr2 (by rw [hLiveR.2.1]; decide)
          obtain ⟨m1, hm1, hLM1⟩ := hM1.1 rKey rAcct hr1 hLiveR hMkt hPos
          have hneM : ¬ DirtyKeys mKey := by
            rintro (rfl | rfl)
            · rw [hdPre] at hm1; cases hm1
              rcases hLM1 with hL | hC
              · have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
              · have := hC.2.2; rw [hdMag] at this; exact absurd this (by decide)
            · exact hEq1 rfl
          exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneM hm1, hLM1⟩
        · have hneM : ¬ DirtyKeys mKey := by
            rintro (rfl | rfl)
            · rw [hdPost] at hm2; cases hm2; exact hdNotMkt hLiveM
            · exact hEq1 rfl
          have hm1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneM hm2 (by rw [hLiveM.2.1]; decide)
          have hPreR : ∀ rKey ∈ rKeys, ∃ rAcct, c.accts rKey = some rAcct ∧ isLiveInsAcct df.percProgId rAcct ∧ acctInsMarket rAcct = mKey := by
            intro rKey hrk; obtain ⟨rAcct, hr2, hLR, hMk⟩ := hAllR rKey hrk
            have hneR : ¬ DirtyKeys rKey := by
              rintro (rfl | rfl)
              · rw [hdPost] at hr2; cases hr2; exact hdNotIns hLR
              · rw [hmPost] at hr2; cases hr2; exact hmNotIns hLR
            exact ⟨rAcct, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr2 (by rw [hLR.2.1]; decide), hLR, hMk⟩
          have hMapEq : listSum (rKeys.map (fun rKey => (chainInsShares (commitTx c metas signers sPost) rKey).toNat)) =
              listSum (rKeys.map (fun rKey => (chainInsShares c rKey).toNat)) := by
            apply listSum_map_eq_of_eq; intro rKey hrk
            obtain ⟨rAcct, hr1, hLR, _⟩ := hPreR rKey hrk
            have hneR : ¬ DirtyKeys rKey := by
              rintro (rfl | rfl)
              · rw [hdPre] at hr1; cases hr1; have := hLR.2.2; rw [hdMag] at this; exact absurd this (by decide)
              · rw [hmPre] at hr1; cases hr1; exact hNotLiveM.2.2.2.1 hLR
            have h2 := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hneR hr1
            unfold chainInsShares Chain.acctOrEmpty; rw [hr1, h2]
          rw [hMapEq]; exact hM1.2 rKeys mAcct hNd hm1 hLiveM hPreR)
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hLive => by
      rcases hd with h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdSz]; unfold DexBirthFrozenOff at hi; have : DexOff.size.toNat = 128 := rfl; omega) (Or.inl hi)⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hLive hNotLiveM.1)
    -- 5. mktBirthFrozen
    (fun mKey a1 _ hd h1 _ hL1 _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hC.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hC hNotLiveM.2.2.2.2)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL hNotLiveM.2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL hNotLiveM.2.2.2.1)
    -- 9. insNavMonotone
    (fun mKey a1 _ hd _ _ h1 _ hL1 _ _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [hmPost] at h2; cases h2
        have eOiL : acctMktOiLong mPost = 0 := by unfold acctMktOiLong; rw [hmPU64 MktOff.oiLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiLong.toNat = MktOff.oiLong from rfl, hOiL0]
        have eOiS : acctMktOiShort mPost = 0 := by unfold acctMktOiShort; rw [hmPU64 MktOff.oiShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiShort.toNat = MktOff.oiShort from rfl, hOiS0]
        have eRL : acctMktRawBasisLong mPost = 0 := by unfold acctMktRawBasisLong; rw [hmPU64 MktOff.rawBasisLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, hRL0]
        have eRS : acctMktRawBasisShort mPost = 0 := by unfold acctMktRawBasisShort; rw [hmPU64 MktOff.rawBasisShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, hRS0]
        have eAL : acctMktAdlLong mPost = ADL_ONE := by unfold acctMktAdlLong; rw [hmPU64 MktOff.adlLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlLong.toNat = MktOff.adlLong from rfl, hAL1]
        have eAS : acctMktAdlShort mPost = ADL_ONE := by unfold acctMktAdlShort; rw [hmPU64 MktOff.adlShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlShort.toNat = MktOff.adlShort from rfl, hAS1]
        rw [eOiL, eOiS, eRL, eRS, eAL, eAS]
        exact ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩)
    -- 11. mktAdlProRataPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2 hdNotMkt
      · rw [hmPost] at h2; cases h2
        have eOiL : acctMktOiLong mPost = 0 := by unfold acctMktOiLong; rw [hmPU64 MktOff.oiLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiLong.toNat = MktOff.oiLong from rfl, hOiL0]
        have eOiS : acctMktOiShort mPost = 0 := by unfold acctMktOiShort; rw [hmPU64 MktOff.oiShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.oiShort.toNat = MktOff.oiShort from rfl, hOiS0]
        have eRL : acctMktRawBasisLong mPost = 0 := by unfold acctMktRawBasisLong; rw [hmPU64 MktOff.rawBasisLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisLong.toNat = MktOff.rawBasisLong from rfl, hRL0]
        have eRS : acctMktRawBasisShort mPost = 0 := by unfold acctMktRawBasisShort; rw [hmPU64 MktOff.rawBasisShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.rawBasisShort.toNat = MktOff.rawBasisShort from rfl, hRS0]
        have eAL : acctMktAdlLong mPost = ADL_ONE := by unfold acctMktAdlLong; rw [hmPU64 MktOff.adlLong.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlLong.toNat = MktOff.adlLong from rfl, hAL1]
        have eAS : acctMktAdlShort mPost = ADL_ONE := by unfold acctMktAdlShort; rw [hmPU64 MktOff.adlShort.toNat (by rw [hmSz]; decide), show UInt64.ofNat MktOff.adlShort.toNat = MktOff.adlShort from rfl, hAS1]
        rw [eOiL, eOiS, eRL, eRS, eAL, eAS]
        exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by simp, by simp⟩)
    -- 12. mktValueConserved
    (fun mKey a1 _ hd h1 _ hL1 _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl
      · rw [hdPre] at h1; cases h1; have := hL1.2.2; rw [hdMag] at this; exact absurd this (by decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1 hNotLiveM.2.1)
    -- 15. noNoneToLiveMkt
    (fun _ _ hd hNone _ _ => by
      rcases hd with rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hmPre] at hNone; cases hNone)
  exact ⟨hRes.1, hRes.2⟩

/-! #### 3.4 Op 0 (`InitDex`) — Compiled `ChainStepSummary` -/

theorem op0_initDex_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (_hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleInitDex ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleInitDex at hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨dex, admin, mint, vaultPda, tokProg, sysProg, ixS, pid⟩, s0, hP, hCall⟩
  rcases hv.parseStrict6_ok hP with ⟨rfl, hLen6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, hnd5⟩
  have hMLen : 6 ≤ metas.length := by rw [txAccSpecs_length] at hLen6; exact hLen6
  have h0 : 0 < metas.length := by omega
  have h1 : 1 < metas.length := by omega
  have h2 : 2 < metas.length := by omega
  have h3 : 3 < metas.length := by omega
  have h4 : 4 < metas.length := by omega
  have h5 : 5 < metas.length := by omega
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k3 := (metas[3]'h3).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireSigner _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireWritable _) hCall with ⟨_, hWrtV, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkFreshAccount _ _ _) hCall with ⟨_, hChkD, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkTokenProg _) hCall with ⟨_, hChkTok, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkSysProg _) hCall with ⟨_, hChkSys, hCall⟩
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 4) = splTokenProgId :=
    ((prog_checkTokenProg_ok_iff _ _ _).mp hChkTok).1
  have hSysKey : accKey sPre (accPtr ACC_MEM_LO specs 5) = Pubkey.zero :=
    ((prog_checkSysProg_ok_iff _ _ _).mp hChkSys).1
  obtain ⟨hWrt0, dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_fresh4 hB h0 hnd0 (by decide) hChkD
  have hWrt3 : metaIsWritable metas k3 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h3 hnd3 ((prog_requireWritable_ok_iff _ _ _).mp hWrtV).1
  have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU8_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (PureM.dataLen _) hCall with ⟨_, _, hCall⟩
  have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases do_if_jp_ok hCall with ⟨sFrz, hFrz, hCall⟩
  have hsFrz : sFrz = sPre := by
    rcases ite_pure_ok_iff.mp hFrz with ⟨_, hF⟩ | ⟨_, hF⟩
    · exact ((require_ok_iff _ _ _ _ _).mp hF).2
    · exact hF
  subst sFrz
  rcases bind_pureM_ok (PureM.lamports _) hCall with ⟨curLam, _, hCall⟩
  let rentLamports := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 4)
  -- Slot geometries for slots 0, 1, 2, 3, 4, 5
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz])
  have hDisj13 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2).key).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hP4Hi : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty (metas[4]'h4).key).data.size + 10240 < 2 ^ 64 := hI4.2.1
  have hP5Hi : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty (metas[5]'h5).key).data.size + 10240 < 2 ^ 64 := hI5.2.1
  have hP0Ok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat ∧ (accPtr ACC_MEM_LO specs 0).toNat + 88 < 2 ^ 64 := ⟨hI0.1, by omega⟩
  have hP1Ok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat ∧ (accPtr ACC_MEM_LO specs 1).toNat + 88 < 2 ^ 64 := ⟨hI1.1, by omega⟩
  have hP3Ok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 3).toNat ∧ (accPtr ACC_MEM_LO specs 3).toNat + 88 + 165 < 2 ^ 64 := ⟨hI3.1, by omega⟩
  have hP4Ok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 4).toNat ∧ (accPtr ACC_MEM_LO specs 4).toNat + 88 < 2 ^ 64 := ⟨hI4.1, by omega⟩
  have hP5Ok : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 5).toNat ∧ (accPtr ACC_MEM_LO specs 5).toNat + 88 < 2 ^ 64 := ⟨hI5.1, by omega⟩
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  -- Step 1: Optional `systemTransfer` (admin → vaultPda)
  rcases do_if_jp_ok hCall with ⟨sT, hTr, hCall⟩
  have hStep1 : sT.cpiHandler = defaultCpiHandler ∧ sT.callerProgramId = sPre.callerProgramId ∧
      (sT.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat - 200 ≤ sT.stackSp.toNat) ∧
      (curLam < rentLamports → (c.acctOrEmpty k1).data.size = 0) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ (curLam < rentLamports ∧ inSpan (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset) 8 x) →
        ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x →
        sT.mem x = sPre.mem x) := by
    rcases ite_pure_ok_iff.mp hTr with ⟨hLt, hTr⟩ | ⟨hGe, rfl⟩
    · have hCpi1 := cpi_systemTransfer_ok _ _ _ _ sPre sT
        (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hSysKey hP5Ok hP1Ok
        ⟨hP3Ok.1, by omega⟩ (by rcases hDisj13 with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) hTr
      rcases hCpi1 with ⟨hc1, hc2, _, hSt, hDL1, _, hFr1⟩
      have hSz1 : (c.acctOrEmpty k1).data.size = 0 := by
        have h1' : (UInt64.ofNat (c.acctOrEmpty k1).data.size).toNat = 0 := by rw [← hI1.2.2.2.2.2.2.1, hDL1]; rfl
        have hLt1 := hB.2.1 (metas[1]'h1) (List.getElem_mem h1)
        have hSRA : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
      exact ⟨hc1, hc2, ⟨Nat.le_trans hSt.2 (Nat.le_of_eq hSpPre), Nat.le_trans (Nat.le_of_eq (congrArg (· - 200) hSpPre.symm)) hSt.1⟩,
        fun _ => hSz1, fun x hx hN1 hN3 => hFr1 x hx (fun h => hN1 ⟨hLt, h⟩) hN3⟩
    · exact ⟨rfl, rfl, ⟨Nat.le_of_eq hSpPre, by rw [hSpPre]; exact Nat.sub_le _ _⟩,
        fun hLt => absurd hLt hGe, fun _ _ _ _ => rfl⟩
  rcases hStep1 with ⟨hCpi1, _, ⟨hSt1Hi, hSt1Lo⟩, hAdminSz0, hFr1⟩
  have hNotLamOfNe : ∀ {j : Nat} (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 1 → j ≠ 3 → ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sT.mem x = sPre.mem x := fun {j} hj hnd hne1 hne3 x hx =>
    hFr1 x (by unfold inSlotFull inSpanNat at hx; have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hnd).1; omega)
      (fun ⟨_, h1l⟩ => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h1 hne1 hnd hnd1 (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l) hx)
      (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h3l) hx)
  have hSys1 : accKey sT (accPtr ACC_MEM_LO specs 5) = Pubkey.zero := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (fun x hx =>
      hNotLamOfNe h5 hnd5 (by omega) (by omega) x (by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega))]
    exact hSysKey
  -- Step 2: `systemAllocateSigned` on `vaultPda`
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sA, hAl, hCall⟩
  have hCpi2 := cpi_systemAllocateSigned_ok _ _ 165 TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) _ sT sA
    (by have : 400 ≤ STACK_MEM_HI.toNat := (by decide); omega)
    hSt1Hi hCpi1 hSys1 hP5Ok hP3Ok hAl
  rcases hCpi2 with ⟨hCpi2, _, _, hSt2, hVaultDL0, _, hFr2⟩
  have hVaultSz0 : (c.acctOrEmpty k3).data.size = 0 := by
    have hDL3Eq : sT.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) =
        sPre.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) := by
      have h80 : (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      apply readU64_eq_of_mem_agree (by change (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64; rw [h80]; omega) fun x hx =>
        hFr1 x (by unfold inSpanNat at hx; change (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset).toNat ≤ x.toNat ∧ _ at hx; rw [h80] at hx; omega)
          (fun ⟨_, h1l⟩ => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h3 h1 (by omega) hnd3 hnd1
            (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x h1l) (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx))
          (fun h3l => by unfold inSpanNat at hx; unfold inSpan at h3l; have h72 : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 := u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega); rw [h80] at hx; rw [h72] at h3l; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have h1' : (UInt64.ofNat (c.acctOrEmpty k3).data.size).toNat = 0 := by rw [← hI3.2.2.2.2.2.2.1, ← hDL3Eq, hVaultDL0]; rfl
    have hLt3 := hB.2.1 (metas[3]'h3) (List.getElem_mem h3)
    have hSRA : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
  have hNot3OfNe : ∀ {j : Nat} (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 3 → ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) 8 x ∧
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) 165 x ∧
      ¬ inSpanNat (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 3)) 32 x := fun {j} hj hnd hne3 x hx =>
    ⟨fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
       (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x (by unfold inSpan at h; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact h)) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
       (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x h) hx,
     fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB hj h3 hne3 hnd hnd3
       (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x h) hx⟩
  -- Step 3: `systemAssignSigned` on `vaultPda`
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sAs, hAs, hCall⟩
  have hSys2 : accKey sA (accPtr ACC_MEM_LO specs 5) = Pubkey.zero := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sT) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (fun x hx => by
      have hIn5 : inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty (metas[5]'h5).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, _⟩ := hNot3OfNe h5 hnd5 (by omega) x hIn5
      exact hFr2 x (by unfold inSlotFull inSpanNat at hIn5; omega) hN1 hN2)]
    exact hSys1
  have hSt2Hi : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt2.2 hSt1Hi
  have hSt2Lo : STACK_MEM_HI.toNat - 400 ≤ sA.stackSp.toNat := by have := hSt2.1; omega
  have hCpi3 := cpi_systemAssignSigned_ok _ _ (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) TAG_DEX_VAULT
    (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) _ sA sAs
    (by have : 624 ≤ STACK_MEM_HI.toNat := (by decide); omega)
    hSt2Hi hCpi2 hSys2 hP5Ok ⟨hP3Ok.1, by omega⟩
    (by rw [keyPtr_toNat_of_lt (by omega)]; omega) hAs
  rcases hCpi3 with ⟨hCpi3, _, _, hSt3, hFr3⟩
  have hSt3Hi : sAs.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hSt3.2 hSt2Hi
  have hSt3Lo : STACK_MEM_HI.toNat - 624 ≤ sAs.stackSp.toNat := by
    rw [show 624 = 400 + 224 from rfl, ← Nat.sub_sub]
    exact Nat.le_trans (Nat.sub_le_sub_right hSt2Lo 224) hSt3.1
  -- Step 4: `tokenInitializeAccount3` on `vaultPda`
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sTok, hInitTok, hCall⟩
  have hTok3 : accKey sAs (accPtr ACC_MEM_LO specs 4) = splTokenProgId := by
    unfold accKey
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [keyPtr_toNat_of_lt (by omega)]; omega) (fun x hx => by
      have hIn4 : inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty (metas[4]'h4).key).data.size x := by
        unfold inSpanNat at hx; rw [keyPtr_toNat_of_lt (by omega)] at hx; unfold inSlotFull inSpanNat; omega
      have ⟨hN1, hN2, hN3⟩ := hNot3OfNe h4 hnd4 (by omega) x hIn4
      have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hIn4; omega
      exact (hFr3 x hLo hN3).trans ((hFr2 x hLo hN1 hN2).trans (hNotLamOfNe h4 hnd4 (by omega) (by omega) x hIn4)))]
    exact hTokKey
  have hCpi4 := cpi_tokenInitializeAccount3_ok _ _ _ (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) sAs sTok
    (by have : 848 ≤ STACK_MEM_HI.toNat := (by decide); omega)
    hSt3Hi hCpi3 hTok3 hP4Ok (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; exact hP3Ok)
    (by rw [keyPtr_toNat_of_lt (by omega)]; omega) hInitTok
  rcases hCpi4 with ⟨_, _, _, _, hVPostOwn, hVPostDL, hFr4⟩
  -- Step 5: `zeroWordsLoop` + stores on `dex` (slot 0)
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, z0, hz0, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u1, hu1, hCall⟩; rw [storeU32_ok_iff] at hu1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u2, hu2, hCall⟩; rw [storeU8_ok_iff] at hu2
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u3, hu3, hCall⟩; rw [storeU8_ok_iff] at hu3
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u4, hu4, hCall⟩; rw [storeU8_ok_iff] at hu4
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u5, hu5, hCall⟩; rw [storeU8_ok_iff] at hu5
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u6, hu6, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u7, hu7, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, u8, hu8, hu9⟩; rw [storeU64_ok_iff] at hu8; rw [storeU64_ok_iff] at hu9
  let dData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)
  have hDNW : dData.toNat + 128 ≤ 2 ^ 64 := Nat.le_of_lt hdV.2
  have hDOff : ∀ c : UInt64, c.toNat < 128 → (dData + c).toNat = dData.toNat + c.toNat := fun c hc => u64_add_toNat_noWrap (by omega)
  have hZW := zeroWordsLoop_writesWithin dData 0 (DexOff.size >>> 3)
    (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); omega) (by decide) sTok () z0 hz0
  have hPC6 := pubkeyCopy_ok_spec _ _ u5 u6 (by rw [hDOff DexOff.quoteMint (by decide)]; have : DexOff.quoteMint.toNat = 8 := rfl; omega)
    (by rw [keyPtr_toNat_of_lt (by omega)]; omega) hu6
  have hPC7 := pubkeyCopy_ok_spec _ _ u6 u7 (by rw [hDOff DexOff.vaultPda (by decide)]; have : DexOff.vaultPda.toNat = 40 := rfl; omega)
    (by rw [keyPtr_toNat_of_lt (by omega)]; omega) hu7
  have hDexWriteOut : ∀ x : UInt64, ¬ inSpanNat dData 128 x → sPost.mem x = sTok.mem x := fun x hx => by
    have hxOut : x.toNat < dData.toNat ∨ dData.toNat + 128 ≤ x.toNat := by unfold inSpanNat at hx; omega
    rw [w64_mem_out_off x hu9 hDNW (by decide) hxOut, w64_mem_out_off x hu8 hDNW (by decide) hxOut,
        hPC7.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hDOff DexOff.vaultPda (by decide)]; omega)
          (by rw [hDOff DexOff.vaultPda (by decide)]; have : DexOff.vaultPda.toNat = 40 := rfl; omega) hxOut),
        hPC6.2.2.2.2.2.2 x (not_inSpanNat_of_bounds (by rw [hDOff DexOff.quoteMint (by decide)]; omega)
          (by rw [hDOff DexOff.quoteMint (by decide)]; have : DexOff.quoteMint.toNat = 8 := rfl; omega) hxOut),
        w8_mem_out_off x hu5 hDNW (by decide) hxOut, w8_mem_out_off x hu4 hDNW (by decide) hxOut,
        w8_mem_out_off x hu3 hDNW (by decide) hxOut, w8_mem_out_off x hu2 hDNW (by decide) hxOut,
        w32_mem_out_off x hu1 hDNW (by decide) hxOut,
        hZW x (by rw [u64_add_0]; have : (DexOff.size >>> 3).toNat * 8 = 128 := (by decide); rw [this]; exact hx)]
  -- Combined dirty keys and full-slot frame
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k3 ∨ (curLam < rentLamports ∧ k = k1)
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hx hNo => by
    have hN0 : ¬ inSpanNat dData 128 x := fun hin =>
      hNo 0 h0 hnd0 (Or.inl rfl) (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)
    have hN3D : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3)) 165 x := fun hin =>
      hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_realloc_data_in_full (progId := df.percProgId) hB h3 hnd3 165 (by decide) x hin)
    have hN3O : ¬ inSpanNat (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 3)) 32 x := fun hin =>
      hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_owner_in_full (progId := df.percProgId) hB h3 hnd3 x hin)
    have hN3L : ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) 8 x := fun hin =>
      hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x (by unfold inSpan at hin; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; exact hin))
    have hN3Lam : ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x := fun hin =>
      hNo 3 h3 hnd3 (Or.inr (Or.inl rfl)) (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x hin)
    have hN1Lam : ¬ (curLam < rentLamports ∧ inSpan (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset) 8 x) :=
      fun ⟨hLt, hin⟩ => hNo 1 h1 hnd1 (Or.inr (Or.inr ⟨hLt, rfl⟩)) (slot_lamports_in_full (progId := df.percProgId) hB h1 hnd1 x hin)
    rw [hDexWriteOut x hN0, hFr4 x hx hN3D, hFr3 x hx hN3O, hFr2 x hx hN3L hN3D, hFr1 x hx hN1Lam hN3Lam]
  -- Post-tx sizes of the 3 possibly dirty slots: k0 has size 128, k3 has size 165, k1 (if dirty) has size 0!
  have hPostSz0 : ∀ a2, (commitTx c metas signers sPost).accts k0 = some a2 → a2.data.size = 128 := by
    intro a2 ha2
    have hC0 := commitTx_writable_at_slot c metas signers sPost hWrt0 h0 rfl hnd0
    rw [hC0] at ha2; cases ha2
    have hLen0 : sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = 128 := by
      have h80 : (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hEq : sPost.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) = sPre.readU64 (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) := by
        apply readU64_eq_of_mem_agree (by omega) fun x hx => by
          have hIn0 := slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx
          have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h0 hnd0 (by omega) x hIn0
          have hP0D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
          have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
          rw [hDexWriteOut x (by unfold inSpanNat at hx ⊢; change ¬ (dData.toNat ≤ x.toNat ∧ x.toNat < dData.toNat + 128); rw [show dData = AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) from rfl, hP0D]; omega),
              hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D,
              hNotLamOfNe h0 hnd0 (by omega) (by omega) x hIn0]
      rw [hEq, hI0.2.2.2.2.2.2.1, hOr0, hdSz]; rfl
    rw [readChainAcctFromSlot_size, hLen0]; rfl
  have hPostSz3 : ∀ a2, (commitTx c metas signers sPost).accts k3 = some a2 → a2.data.size = 165 := by
    intro a2 ha2
    have hC3 := commitTx_writable_at_slot c metas signers sPost hWrt3 h3 rfl hnd3
    rw [hC3] at ha2; cases ha2
    have hLen3 : sPost.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = 165 := by
      have h80 : (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 80 :=
        u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hEq : sPost.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = sAs.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) := by
        apply readU64_eq_of_mem_agree (by omega) fun x hx => by
          have hIn3 := slot_dataLen_in_full (progId := df.percProgId) hB h3 hnd3 x hx
          have hP3D := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
          have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
          rw [hDexWriteOut x (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
                hIn3 (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
              hFr4 x hLo (by unfold inSpanNat at hx ⊢; rw [hP3D]; omega)]
      rw [hEq, hVPostDL]
    rw [readChainAcctFromSlot_size, hLen3]; rfl
  have hPostSz1 : curLam < rentLamports → ∀ a2, (commitTx c metas signers sPost).accts k1 = some a2 → a2.data.size = 0 := by
    intro hLt a2 ha2
    by_cases hW1 : metaIsWritable metas k1 = true
    · have hC1 := commitTx_writable_at_slot c metas signers sPost hW1 h1 rfl hnd1
      rw [hC1] at ha2; cases ha2
      have hLen1 : sPost.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = 0 := by
        have h80 : (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 80 :=
          u64_add_toNat_noWrap (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hEq : sPost.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) = sPre.readU64 (accPtr ACC_MEM_LO specs 1 + ABI.accDataLenOffset) := by
          apply readU64_eq_of_mem_agree (by omega) fun x hx => by
            have hIn1 := slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx
            have ⟨hN3L, hN3D, hN3O⟩ := hNot3OfNe h1 hnd1 (by omega) x hIn1
            have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
            rw [hDexWriteOut x (fun hin => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
                  hIn1 (slot_data_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz]; decide) x hin)),
                hFr4 x hLo hN3D, hFr3 x hLo hN3O, hFr2 x hLo hN3L hN3D,
                hFr1 x hLo (fun ⟨_, h1l⟩ => by unfold inSpanNat at hx; unfold inSpan at h1l; have h72 : (accPtr ACC_MEM_LO specs 1 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 72 := u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega); rw [h72] at h1l; have : (8 : UInt64).toNat = 8 := rfl; omega)
                  (fun h3l => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3 (slot_lamports_in_full (progId := df.percProgId) hB h3 hnd3 x h3l) hIn1)]
        rw [hEq, hI1.2.2.2.2.2.2.1, hAdminSz0 hLt]; rfl
      rw [readChainAcctFromSlot_size, hLen1]; rfl
    · rw [commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hW1)] at ha2
      have hOr1 : c.acctOrEmpty k1 = a2 := by unfold Chain.acctOrEmpty; rw [ha2]
      rw [← hOr1]; exact hAdminSz0 hLt
  -- None of the dirty keys was live/closed/SPL pre-tx, and none is a live Market or InsReceipt post-tx!
  have hDirtyPreNone : ∀ k a1, DirtyKeys k → c.accts k = some a1 →
      ¬ isLiveDexAcct df.percProgId a1 ∧ ¬ isLiveMktAcct df.percProgId a1 ∧
      ¬ isLivePflAcct df.percProgId a1 ∧ ¬ isLiveInsAcct df.percProgId a1 ∧
      ¬ isClosedAcct df.percProgId a1 ∧ ¬ a1.isInitSplTokenV1 := by
    intro k a1 hd h1'
    rcases hd with rfl | rfl | ⟨hLt, rfl⟩
    · rw [hdPre] at h1'; cases h1'
      have hNL := not_live_of_magic0 df.percProgId hdMag
      exact ⟨hNL.1, hNL.2.1, hNL.2.2.1, hNL.2.2.2.1, hNL.2.2.2.2, fun hS => by have := hS.2.1; rw [hdSz] at this; exact absurd this (by decide)⟩
    · have hSz0 : a1.data.size = 0 := by
        have hOr3 : c.acctOrEmpty k3 = a1 := by unfold Chain.acctOrEmpty; rw [h1']
        rw [← hOr3]; exact hVaultSz0
      exact not_live_of_size0 df.percProgId hSz0
    · have hSz0 : a1.data.size = 0 := by
        have hOr1 : c.acctOrEmpty k1 = a1 := by unfold Chain.acctOrEmpty; rw [h1']
        rw [← hOr1]; exact hAdminSz0 hLt
      exact not_live_of_size0 df.percProgId hSz0
  have hDirtyPostNoMktIns : ∀ k a2, DirtyKeys k → (commitTx c metas signers sPost).accts k = some a2 →
      ¬ isLiveMktAcct df.percProgId a2 ∧ ¬ isLiveInsAcct df.percProgId a2 := by
    intro k a2 hd h2'
    rcases hd with rfl | rfl | ⟨hLt, rfl⟩
    · have hS := hPostSz0 a2 h2'
      exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide),
             fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
    · have hS := hPostSz3 a2 h2'
      exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide),
             fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
    · have hS := hPostSz1 hLt a2 h2'
      exact ⟨fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide),
             fun h => by have := h.2.1; rw [hS] at this; exact absurd this (by decide)⟩
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdLive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hdNotD : ¬ DirtyKeys df.dexKey := fun hd => (hDirtyPreNone _ _ hd hdA).1 hdLive
      have hvNotD : ¬ DirtyKeys df.vaultTokKey := fun hd => (hDirtyPreNone _ _ hd hvA).2.2.2.2.2 hvSpl
      exact ⟨hVT, dA, vA, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotD hdA,
        hdLive, hQM, hVP, h4B,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotD hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd _ h2 hL _ => absurd hL (hDirtyPostNoMktIns mKey a2 hd h2).1)
    -- 3. receiptsBoundedPres
    (receiptsBounded_pres_of_dirty_no_ins df c metas signers ix sPost DirtyKeys hB hMem
      (fun rKey a2 hd h2 hL => absurd hL (hDirtyPostNoMktIns rKey a2 hd h2).2)
      (fun mKey a1 hd h1 hM => hM.elim (hDirtyPreNone _ _ hd h1).2.1 (hDirtyPreNone _ _ hd h1).2.2.2.2.1)
      (fun mKey a2 hd h2 hL => absurd hL (hDirtyPostNoMktIns mKey a2 hd h2).1))
    -- 4. dexBirthFrozen
    (fun hd a1 _ h1 _ hL => absurd hL (hDirtyPreNone _ _ hd h1).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 _ hd h1 _ hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => absurd hC (hDirtyPreNone _ _ hd h1).2.2.2.2.1)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => absurd hL (hDirtyPreNone _ _ hd h1).2.2.2.1)
    -- 9. insNavMonotone
    (fun mKey a1 _ hd _ _ h1 _ hL _ _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => absurd hL2 (hDirtyPostNoMktIns mKey a2 hd h2).1)
    -- 11. mktAdlProRataPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => absurd hL2 (hDirtyPostNoMktIns mKey a2 hd h2).1)
    -- 12. mktValueConserved
    (fun mKey a1 _ hd h1 _ hL _ _ => absurd hL (hDirtyPreNone _ _ hd h1).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by rcases hAct with ⟨a1, h1, hL1, _, _⟩; exact absurd hL1 (hDirtyPreNone _ _ hd h1).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => absurd hL1 (hDirtyPreNone m a1 hd h1).2.1)
    -- 15. noNoneToLiveMkt
    (fun m a2 hd _ h2 => (hDirtyPostNoMktIns m a2 hd h2).1)
  exact ⟨hRes.1, hRes.2⟩

/-! ===========================================================================
    SECTION 4: SPL-TRANSFER HANDLER SUMMARIES (Ops 6, 7, 8, 9)
    =========================================================================== -/

/-! #### 4.0 Shared SPL Token Slot & Vault Conservation Helpers -/

private theorem listSum_map_erase_nodup {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) :
    ∀ {l : List α} {x : α}, l.Nodup → x ∈ l →
      listSum (l.map f) = f x + listSum ((l.erase x).map f)
  | [], _, _, hx => nomatch hx
  | a :: t, x, hnd, hx => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax
      simp [List.erase, listSum]
    · have hxt : x ∈ t := by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact absurd rfl hax
        · exact ht
      have hbeq : (a == x) = false := beq_false_of_ne hax
      have ih := listSum_map_erase_nodup f hnd.2 hxt
      simp only [List.erase, hbeq, List.map_cons, listSum]
      omega

private theorem not_live_of_size165 (progId : Pubkey) {a : ChainAcct} (h : a.data.size = 165) :
    ¬ isLiveDexAcct progId a ∧ ¬ isLiveMktAcct progId a ∧
    ¬ isLivePflAcct progId a ∧ ¬ isLiveInsAcct progId a :=
  ⟨fun hL => by have := hL.2.1; rw [h] at this; exact absurd this (by decide),
   fun hL => by have := hL.2.1; rw [h] at this; exact absurd this (by decide),
   fun hL => by have := hL.2.1; rw [h] at this; exact absurd this (by decide),
   fun hL => by have := hL.2.1; rw [h] at this; exact absurd this (by decide)⟩

private theorem spl_slot_size_eq
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hDL : (serializeTx c metas signers ix progId).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = 165 := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h1 : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj).key).data.size).toNat = 165 := by
    rw [← hI.2.2.2.2.2.2.1, hDL]; rfl
  have hLt := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hSRA : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

/-- For any non-dup SPL token slot (size 165, writable, modified only in `data[64..128]` and
    `lamports`), pre-tx and post-tx accounts both have size `165` (never live Percolator accounts)
    and preserve `owner` and `data[0..3]` (preserving `isClosedAcct`!). -/
private theorem spl_slot_post_nonperc
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hDL : (serializeTx c metas signers ix progId).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = 165)
    (hWrt : (serializeTx c metas signers ix progId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0)
    (hFrame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 65 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let k := (metas[j]'hj).key
    (∀ a1, c.accts k = some a1 → a1.data.size = 165) ∧
    (∃ a2, (commitTx c metas signers sPost).accts k = some a2 ∧ a2.data.size = 165 ∧
      (∀ a1, c.accts k = some a1 → isClosedAcct progId a1 → isClosedAcct progId a2)) := by
  intro k
  let specs := txAccSpecs c metas signers
  let p := accPtr ACC_MEM_LO specs j
  have hSzOr : (c.acctOrEmpty k).data.size = 165 := spl_slot_size_eq hB hj hnd hDL
  obtain ⟨a1, ha1, ha1Sz⟩ := slot_exists_some_of_size_pos (c := c) (k := k) (by rw [hSzOr]; omega)
  have hOr : c.acctOrEmpty k = a1 := by unfold Chain.acctOrEmpty; rw [ha1]
  have hSz1 : a1.data.size = 165 := by rw [← hOr]; exact hSzOr
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + 10240 < 2 ^ 64 := hI.2.1
  have hDToNat : (AccountView.dataPtr p).toNat = p.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hDToNat]; rfl
  have hL72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have h80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  have hMetaW : metaIsWritable metas k = true := metaIsWritable_of_slot_writable c metas signers ix progId hB hj hnd hWrt
  obtain ⟨a2, ha2, hOwn2, hSz2, _, hBytes2, _, _, _, _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k a1 hB ha1 j hj rfl hnd hMetaW
      (fun x hx => hFrame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; dsimp only [p, specs] at h40; rw [h40] at hx; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at h64 h40; rw [h64]; rw [h40] at hx; have : (65 : UInt64).toNat = 65 := rfl; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at hL72 h40; rw [hL72]; rw [h40] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun x hx => hFrame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; dsimp only [p, specs] at h80; rw [h80] at hx; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at h64 h80; rw [h64]; rw [h80] at hx; have : (65 : UInt64).toNat = 65 := rfl; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at hL72 h80; rw [hL72]; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
  refine ⟨fun a1' ha1' => by rw [ha1] at ha1'; cases ha1'; exact hSz1, a2, ha2, hSz2.trans hSz1, ?_⟩
  intro a1' ha1' hCl
  rw [ha1] at ha1'; cases ha1'
  refine ⟨hOwn2.trans hCl.1, by rw [hSz2, hSz1]; omega, ?_⟩
  rw [← hCl.2.2]
  unfold acctMagic
  apply Spec.byteArrayReadU32_eq_of_bytes
  intro idx hidx
  have hIdxLt : 0 + idx < a1.data.size := by omega
  rw [hBytes2 (0 + idx) hIdxLt]
  have hPt : (AccountView.dataPtr p + UInt64.ofNat (0 + idx)).toNat = p.toNat + 88 + idx := by
    have hOf : (UInt64.ofNat (0 + idx)).toNat = idx := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
    rw [u64_add_toNat_noWrap (by omega), hDToNat, hOf]
  rw [hFrame _ (by unfold inSlotFull inSpanNat; dsimp only [p, specs] at hPt; rw [hPt]; omega)
    (by unfold inSpan; dsimp only [p, specs] at h64 hPt; rw [h64, hPt]; have : (65 : UInt64).toNat = 65 := rfl; omega)
    (by unfold inSpan; dsimp only [p, specs] at hL72 hPt; rw [hL72, hPt]; have : (8 : UInt64).toNat = 8 := rfl; omega)]
  have hPreB := hI.2.2.2.2.2.2.2.2.2 (0 + idx) (by rw [hOr]; exact hIdxLt)
  rw [hOr] at hPreB; exact hPreB

/-- Exact post-`commitTx` SPL Token v1 readback for a writable non-dup token slot modified only in
    `data[64..71]` (`amount`) and `lamports` (works for BOTH native wSOL and non-native SPL Token v1,
    for BOTH `dst` and `delegateOpt = 0` `src`!). -/
private theorem spl_slot_post_token_v1
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {vPre : ChainAcct} (hvPre : c.accts (metas[j]'hj).key = some vPre)
    (hvInit : vPre.isInitSplTokenV1)
    (hWrt : (serializeTx c metas signers ix progId).mem
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accIsWritableOffset) ≠ 0)
    (hFrame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accLamportsOffset) 8 x →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x)
    {newAmt : UInt64}
    (hAmt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) = newAmt) :
    ∃ vPost, (commitTx c metas signers sPost).accts (metas[j]'hj).key = some vPost ∧
      vPost.isInitSplTokenV1 ∧
      vPost.splMint = vPre.splMint ∧
      vPost.splOwner = vPre.splOwner ∧
      vPost.splDelegateOpt = vPre.splDelegateOpt ∧
      vPost.splAmount = newAmt := by
  let k := (metas[j]'hj).key
  let specs := txAccSpecs c metas signers
  let p := accPtr ACC_MEM_LO specs j
  have hOr : c.acctOrEmpty k = vPre := by unfold Chain.acctOrEmpty; rw [hvPre]
  have hSz : vPre.data.size = 165 := hvInit.2.1
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hPLo : ACC_MEM_LO.toNat ≤ p.toNat := hI.1
  have hPHi : p.toNat + 88 + (c.acctOrEmpty k).data.size + 10240 < 2 ^ 64 := hI.2.1
  have hDToNat : (AccountView.dataPtr p).toNat = p.toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have h64 : (AccountView.dataPtr p + 64).toNat = p.toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hDToNat]; rfl
  have hL72 : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h40 : (p + 40).toNat = p.toNat + 40 := u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have h80 : (p + 80).toNat = p.toNat + 80 := u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
  have hMetaW : metaIsWritable metas k = true := metaIsWritable_of_slot_writable c metas signers ix progId hB hj hnd hWrt
  obtain ⟨vPost, hvPost, hOwn2, hSz2, _, hBytes2, _, _, hU64_2, _⟩ :=
    commitTx_writable_slot_read c metas signers ix progId sPost k vPre hB hvPre j hj rfl hnd hMetaW
      (fun x hx => hFrame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; dsimp only [p, specs] at h40; rw [h40] at hx; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at h64 h40; rw [h64]; rw [h40] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at hL72 h40; rw [hL72]; rw [h40] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun x hx => hFrame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; dsimp only [p, specs] at h80; rw [h80] at hx; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at h64 h80; rw [h64]; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
        (by unfold inSpan; unfold inSpanNat at hx; dsimp only [p, specs] at hL72 h80; rw [hL72]; rw [h80] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hByteOut : ∀ idx : Nat, idx < 165 → (idx < 64 ∨ 72 ≤ idx) →
      byteArrayRead vPost.data idx = byteArrayRead vPre.data idx := by
    intro idx hlt hout
    rw [hBytes2 idx (by omega)]
    have hPt : (AccountView.dataPtr p + UInt64.ofNat idx).toNat = p.toNat + 88 + idx := by
      have hOf : (UInt64.ofNat idx).toNat = idx := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), hDToNat, hOf]
    rw [hFrame _ (by unfold inSlotFull inSpanNat; dsimp only [p, specs] at hPt; rw [hPt]; omega)
      (by unfold inSpan; dsimp only [p, specs] at h64 hPt; rw [h64, hPt]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      (by unfold inSpan; dsimp only [p, specs] at hL72 hPt; rw [hL72, hPt]; have : (8 : UInt64).toNat = 8 := rfl; omega)]
    have hPreB := hI.2.2.2.2.2.2.2.2.2 idx (by rw [hOr, hSz]; exact hlt)
    rw [hOr] at hPreB; exact hPreB
  refine ⟨vPost, hvPost, ⟨hOwn2.trans hvInit.1, hSz2.trans hSz, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold ChainAcct.splState; rw [hByteOut 108 (by omega) (Or.inr (by omega))]; exact hvInit.2.2
  · unfold ChainAcct.splMint
    exact Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hByteOut (0 + i) (by omega) (Or.inl (by omega))
  · unfold ChainAcct.splOwner
    exact Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hByteOut (32 + i) (by omega) (Or.inl (by omega))
  · unfold ChainAcct.splDelegateOpt
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hByteOut (72 + i) (by omega) (Or.inr (by omega))
  · unfold ChainAcct.splAmount
    exact (hU64_2 64 (by omega)).trans hAmt

/-- Reading pre-tx SPL `splOwner` and `splDelegateOpt` from `serializeTx` slot memory. -/
private theorem spl_slot_pre_reads
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {vPre : ChainAcct} (hvPre : c.accts (metas[j]'hj).key = some vPre)
    (hvInit : vPre.isInitSplTokenV1) :
    let sPre := serializeTx c metas signers ix progId
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    readPubkey sPre (AccountView.dataPtr p + 32) = vPre.splOwner ∧
    sPre.readU64 (AccountView.dataPtr p + 64) = vPre.splAmount ∧
    sPre.readU32 (AccountView.dataPtr p + 72) = vPre.splDelegateOpt := by
  have hOr : c.acctOrEmpty (metas[j]'hj).key = vPre := by unfold Chain.acctOrEmpty; rw [hvPre]
  have hSz : vPre.data.size = 165 := hvInit.2.1
  have hOwn := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd 32 (by rw [hOr, hSz]; omega)
  have hAmt := serializeTx_slot_readU64 c metas signers ix progId hB hj hnd 64 (by rw [hOr, hSz]; omega)
  have hDel := serializeTx_slot_readU32 c metas signers ix progId hB hj hnd 72 (by rw [hOr, hSz]; omega)
  rw [hOr] at hOwn hAmt hDel
  exact ⟨hOwn, hAmt, hDel⟩

/-! #### 4.1 `Op 6: DepositCollateral` (`Program.handleDepositCollateral`) -/

theorem op6_depositCollateral_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleDepositCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleDepositCollateral at hCall
  rcases bind_pureM_ok (PureM.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts) hCall with
    ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ixSlice, pid⟩, hParse, hCall⟩
  rcases hv.parseStrict7_ok hParse with
    ⟨_, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h2 : 2 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h3 : 3 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h4 : 4 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h5 : 5 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h6 : 6 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k4 := (metas[4]'h4).key; let k5 := (metas[5]'h5).key
  let k6 := (metas[6]'h6).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.requireSigner _) hCall with ⟨_, hSig2, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt0, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hFPreDex, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hCall with ⟨_, hChkVM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe35, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have ⟨hAmtGt0B, hCall⟩ := bind_require_ok hCall
  have hAmtPos : 0 < (sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat := by
    have := of_decide_eq_true hAmtGt0B; exact UInt64.lt_iff_toNat_lt.mp this
  let amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  have hCall := bind_loadU8_ok hCall
  -- Pre-tx checked accounts: dex (slot 0) and pfl (slot 1)
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h1 hnd1 (by decide) hChk1
  have hdLive : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hfLive : isLivePflAcct df.percProgId fPre := ⟨hfOwn, hfSz, hfMag⟩
  have hW0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 : metaIsWritable metas k1 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hK2Sig : k2 ∈ signers :=
    hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig2).1
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId :=
    ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.1
  have hVaultKeyEq : k5 = acctDexVaultPda dPre := by
    have hEq := ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.2.2.1
    change readPubkey _ _ = _ at hEq
    rw [hI5.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0
      DexOff.vaultPda.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hRd; exact hEq.trans hRd
  have hFPreDexEq : acctPflDex fPre = k0 := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hFPreDex).1
    rw [hI0.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1
      PflOff.dex.toNat (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hRd; exact (hEq.trans hRd).symm
  have hNe35K : k3 ≠ k5 := by
    have hNe := ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe35).1
    rw [hI3.2.2.2.1, hI5.2.2.2.1] at hNe; exact hNe
  have hNe35Key : accKey sPre (accPtr ACC_MEM_LO specs 3) ≠ accKey sPre (accPtr ACC_MEM_LO specs 5) := by
    change readPubkey sPre _ ≠ readPubkey sPre _; rw [hI3.2.2.2.1, hI5.2.2.2.1]; exact hNe35K
  -- Slot bounds & disjointness
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP2Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := hI2.1
  have hP3Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 3).toNat := hI3.1
  have hP5Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 5).toNat := hI5.1
  have hP6Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 6).toNat := hI6.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hP5Hi : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 < 2 ^ 64 := hI5.2.1
  have hP6Hi : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 < 2 ^ 64 := hI6.2.1
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDisj35 : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by omega) hnd3 hnd5
  have hDisj03 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
  have hDisj05 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h5 (by omega) hnd0 hnd5
  have hDisj13 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hDisj15 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h5 (by omega) hnd1 hnd5
  have hDisj01 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
  -- Step 1: SPL `tokenTransferChecked` (`ownerTok(3) → vaultPda(5)`, auth `owner(2)`)
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hCpi, hCall⟩
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hCpiSpec := cpi_tokenTransferChecked_ok _ _ _ _ _ amt _ sPre s1
    (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hTokKey hNe35Key
    ⟨hP3Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP5Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP6Lo, by omega⟩ ⟨hP2Lo, by omega⟩
    (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hDisj35 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    hCpi
  rcases hCpiSpec with ⟨_, _, _, _, _, _, hDL3, hDL5, hWrt3, hWrt5, _, _, _, hDstNoOv, _, hDstAmt1, hCpiFrame, hCpiDel0⟩
  have hSz3 : (c.acctOrEmpty k3).data.size = 165 := spl_slot_size_eq hB h3 hnd3 hDL3
  have hSz5 : (c.acctOrEmpty k5).data.size = 165 := spl_slot_size_eq hB h5 hnd5 hDL5
  -- Step 2: `addU64At dex.vaultBalance`, `addU64At dex.totalCapital`, `addU64At pfl.capital`, `log64`
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1])
  have hfV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1])
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s2, hA1, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s3, hA2, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s4, hA3, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost hCall
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA1 with ⟨hVNoOv, hs2Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA2 with ⟨hCNoOv, hs3Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA3 with ⟨hFNoOv, hs4Eq⟩
  -- Helper: any byte inside slot 0 or slot 1 was untouched by the SPL CPI (slots 3 & 5)
  have hCpiNot0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x → s1.mem x = sPre.mem x := by
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hx; omega
    have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h3_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD3]; rfl
    have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
    have h3L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have h5L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact hCpiFrame x hxLo
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj03 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj05 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj03 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj05 with h | h <;> omega)
  have hCpiNot1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x → s1.mem x = sPre.mem x := by
    intro x hx
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSlotFull inSpanNat at hx; omega
    have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h3_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD3]; rfl
    have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
    have h3L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have h5L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact hCpiFrame x hxLo
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj13 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj15 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj13 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj15 with h | h <;> omega)
  -- Offsets of the 3 u64 writes
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTC := hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)
  have hOffFC := hfV.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)
  have hWriteFrame : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) 8 x →
      sPost.mem x = s1.mem x := by
    intro x h1' h2' h3'
    rw [hLogMem, hs4Eq, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 h3',
        hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 h2',
        hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 h1']
  -- Exact post-write values of vaultBalance, totalCapital, pfl.capital
  have hD0Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hVB_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultBalance.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffVB.2.1 fun x hx =>
      hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)).trans hPre
  have hTC_s2 : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.totalCapital.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffTC.2.1 fun x hx => by
      rw [hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1] at hx; rw [hOffVB.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)]
      exact hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTC.1, hD0Nat] at hx; have : DexOff.totalCapital.toNat = 96 := rfl; omega)).trans hPre
  have hFC_s3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) = acctPflCapital fPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 PflOff.capital.toNat (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffFC.2.1 fun x hx => by
      have hxIn1 : inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffFC.1, hD1Nat] at hx; have : PflOff.capital.toNat = 88 := rfl; omega
      rw [hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hxIn1; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj01 with h | h <;> omega),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hxIn1; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
      exact hCpiNot1 x hxIn1).trans hPre
  rw [hVB_s1] at hVNoOv hs2Eq; rw [hTC_s2] at hCNoOv hs3Eq; rw [hFC_s3] at hFNoOv hs4Eq
  have hVNoOv' : (acctDexVaultBalance dPre).toNat + amt.toNat < 2 ^ 64 := hVNoOv
  have hCNoOv' : (acctDexTotalCapital dPre).toNat + amt.toNat < 2 ^ 64 := hCNoOv
  have hFNoOv' : (acctPflCapital fPre).toNat + amt.toNat < 2 ^ 64 := hFNoOv
  have hPostVB : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre + amt := by
    have hEq2 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
        s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) :=
      readU64_eq_of_mem_agree (s2 := s2) hOffVB.2.1 fun x hx => by
        have hxIn0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
          unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega
        rw [hLogMem, hs4Eq, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hxIn0; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega),
            hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffTC.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)]
    rw [hEq2, hs2Eq, SvmState.readU64_writeU64_same]
  have hPostTC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) = acctDexTotalCapital dPre + amt := by
    have hEq3 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) =
        s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) :=
      readU64_eq_of_mem_agree (s2 := s3) hOffTC.2.1 fun x hx => by
        have hxIn0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
          unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTC.1, hD0Nat] at hx; have : DexOff.totalCapital.toNat = 96 := rfl; omega
        rw [hLogMem, hs4Eq, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hxIn0; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
    rw [hEq3, hs3Eq, SvmState.readU64_writeU64_same]
  have hPostFC : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) = acctPflCapital fPre + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s4) hOffFC.2.1 (fun x _ => congrFun hLogMem x), hs4Eq, SvmState.readU64_writeU64_same]
  -- DirtyKeys and global memory frame
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k3 ∨ k = k5
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := by
    intro x hxLo hOut
    have hNot0 := hOut 0 h0 hnd0 (Or.inl rfl)
    have hNot1 := hOut 1 h1 hnd1 (Or.inr (Or.inl rfl))
    have hNot3 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 3) (c.acctOrEmpty k3).data.size x := hOut 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl)))
    have hNot5 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).data.size x := hOut 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl)))
    rw [hWriteFrame x
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) x h))]
    have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h3_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD3]; rfl
    have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
    have h3L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    have h5L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact hCpiFrame x hxLo
      (fun h => hNot3 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h3_64] at h; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot5 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h5_64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot3 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h3L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot5 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h5L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
  -- Post-tx readback of Dex (slot 0), Pfl (slot 1), and SPL slots (3, 5)
  have hPost0Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNVB hNTC => by
    rw [hWriteFrame x hNVB hNTC (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
    exact hCpiNot0 x hx
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNFC => by
    rw [hWriteFrame x
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj01 with h | h <;> omega)
      hNFC]
    exact hCpiNot1 x hx
  have hOwn0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨dPost, hdPost, hdPostOwn, hdPostSz, _, hdPostB, _, _, hdPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hW0 hOwn0U hLen0U
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hfSz976 : fPre.data.size = 976 := hfLive.2.1
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ 104 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD0Nat, hOf]
    rw [hdPostB i hi, hPost0Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr0]; omega)
      (by unfold inSpan; rw [hOffVB.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      (by unfold inSpan; rw [hOffTC.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)]
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi); rw [hOr0] at hPreB; exact hPreB
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPostOwn.trans hdLive.1, hdPostSz.trans hdLive.2.1, ?_⟩
    rw [← hdLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hdByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hdPostVB : acctDexVaultBalance dPost = acctDexVaultBalance dPre + amt :=
    (hdPost64 DexOff.vaultBalance.toNat (by rw [hdSz128]; decide)).trans hPostVB
  have hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre + amt :=
    (hdPost64 DexOff.totalCapital.toNat (by rw [hdSz128]; decide)).trans hPostTC
  have hdPostTI : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalInsurance.toNat + i) (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) (Or.inr (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega))
  have hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalResidual.toNat + i) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) (Or.inr (by have : DexOff.totalResidual.toNat = 112 := rfl; omega))
  have hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalRewards.toNat + i) (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
  have hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.quoteMint.toNat + i) (by have : DexOff.quoteMint.toNat = 8 := rfl; omega) (Or.inl (by have : DexOff.quoteMint.toNat = 8 := rfl; omega))
  have hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.vaultPda.toNat + i) (by have : DexOff.vaultPda.toNat = 40 := rfl; omega) (Or.inl (by have : DexOff.vaultPda.toNat = 40 := rfl; omega))
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨fPost, hfPost, hfPostOwn, hfPostSz, _, hfPostB, _, _, hfPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 fPre hB hfPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hfByteEq : ∀ i : Nat, i < fPre.data.size → (i < 88 ∨ 96 ≤ i) →
      byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hfPostB i hi, hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffFC.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have hfPostLive : isLivePflAcct df.percProgId fPost := by
    refine ⟨hfPostOwn.trans hfLive.1, hfPostSz.trans hfLive.2.1, ?_⟩
    rw [← hfLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hfByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hfPostCap : acctPflCapital fPost = acctPflCapital fPre + amt :=
    (hfPost64 PflOff.capital.toNat (by rw [hfSz976]; decide)).trans hPostFC
  have hfPostOwnEq : acctPflOwner fPost = acctPflOwner fPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hfByteEq (PflOff.owner.toNat + i) (by have : PflOff.owner.toNat = 56 := rfl; omega) (Or.inl (by have : PflOff.owner.toNat = 56 := rfl; omega))
  have hfPostDexEq : acctPflDex fPost = acctPflDex fPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hfByteEq (PflOff.dex.toNat + i) (by have : PflOff.dex.toNat = 24 := rfl; omega) (Or.inl (by have : PflOff.dex.toNat = 24 := rfl; omega))
  have hfPostMctxEq : acctPflMatcherCtx fPost = acctPflMatcherCtx fPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hfByteEq (PflOff.matcherCtx.toNat + i) (by have : PflOff.matcherCtx.toNat = 112 := rfl; omega) (Or.inr (by have : PflOff.matcherCtx.toNat = 112 := rfl; omega))
  have hfPostLockEq : acctPflTotalLockedMm fPost = acctPflTotalLockedMm fPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hfByteEq (PflOff.totalLockedMm.toNat + i) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega))
  have hfPostLegsEq : allLegsBytesEq fPre fPost := fun s hs j hj =>
    (hfByteEq (legOffNat s + j)
      (by unfold legOffNat; rw [show PflOff.legStride.toNat = 104 from rfl] at hj ⊢; rw [show PflOff.headerSize.toNat = 144 from rfl]; have : MAX_LEGS.toNat = 8 := rfl; omega)
      (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm
  -- SPL slots 3 & 5 frames
  have hPost3Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 65 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset) 8 x →
      inSlotFull (accPtr ACC_MEM_LO specs 3) 165 x → sPost.mem x = sPre.mem x := by
    intro x hxLo hNS hNL hx3
    rw [hWriteFrame x
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj03 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj03 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj13 with h | h <;> omega)]
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
    have h5L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact hCpiFrame x hxLo hNS
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
      hNL
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
  have hPost5Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset) 8 x →
      inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x → sPost.mem x = sPre.mem x := by
    intro x hxLo hND hNL hx5
    rw [hWriteFrame x
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj05 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj05 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj15 with h | h <;> omega)]
    have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    have h3_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD3]; rfl
    have h3L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 :=
      u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
    exact hCpiFrame x hxLo
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj35 with h | h <;> omega)
      hND
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
      hNL
  -- Use `spl_slot_post_nonperc` on slots 3 and 5
  have hNonP3 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h3 hnd3 hDL3 hWrt3 (fun x hx3 hNS hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 3) 165 x at hx3
      exact hPost3Frame x (by unfold inSlotFull inSpanNat at hx3; omega) hNS hNL hx3)
  have hNonP5 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h5 hnd5 hDL5 hWrt5 (fun x hx5 hND hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x at hx5
      change ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) 65 x at hND
      exact hPost5Frame x (by unfold inSlotFull inSpanNat at hx5; omega)
        (fun h => hND (by unfold inSpan at h ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega))
        hNL hx5)
  have hPost5Amt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) + amt := by
    have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
      rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
    rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [h5_64]; omega) fun x hx => by
      have hx5 : inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h5_64] at hx; rw [hSz5]; omega
      exact hWriteFrame x
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj05 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj05 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj15 with h | h <;> omega)]
    exact hDstAmt1
  rcases hNonP3 with ⟨hPre3Sz, a3Post, ha3Post, ha3PostSz, ha3PostCl⟩
  rcases hNonP5 with ⟨hPre5Sz, a5Post, ha5Post, ha5PostSz, ha5PostCl⟩
  -- Assemble `ChainStepSummary` via `mkEmptyEventsSummary`
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      by_cases hDexEq : df.dexKey = k0
      · have hdAEq : dA = dPre := by rw [hDexEq] at hdA; rw [hdPre] at hdA; exact Option.some.inj hdA.symm
        subst dA
        have hVTok5 : df.vaultTokKey = k5 := by rw [hVT, ← hVP, hVaultKeyEq]
        have hvPre5 : c.accts k5 = some vA := by rw [← hVTok5]; exact hvA
        have hPre5Rd := spl_slot_pre_reads (progId := df.percProgId) hB h5 hnd5 hvPre5 hvSpl
        have hAmt5Eq : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) = vA.splAmount + amt := by
          rw [hPost5Amt, hPre5Rd.2.1]
        obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
          spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h5 hnd5 hvPre5 hvSpl hWrt5
            (fun x hx5 hND hNL => by
              change inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x at hx5
              exact hPost5Frame x (by unfold inSlotFull inSpanNat at hx5; omega) hND hNL hx5)
            hAmt5Eq
        have hVBAdd : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
          rw [hdPostVB, UInt64.toNat_add, Nat.mod_eq_of_lt hVNoOv']
        have hTCAdd : (acctDexTotalCapital dPost).toNat = (acctDexTotalCapital dPre).toNat + amt.toNat := by
          rw [hdPostTC, UInt64.toNat_add, Nat.mod_eq_of_lt hCNoOv']
        have hVAAdd : vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
          rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hPre5Rd.2.1]; exact hDstNoOv)]
        refine ⟨hVT, dPost, vPost, by rw [hDexEq]; exact hdPost, hdPostLive,
          hdPostQM.trans hQM, hdPostVP.trans hVP, ?_,
          by rw [hVTok5]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD, ?_⟩
        · unfold acctDexFourBuckets at h4B ⊢
          rw [hTCAdd, hdPostTI, hdPostTR, hdPostTF, hVBAdd]; omega
        · rw [hVBAdd, hVAAdd]; omega
      · have hdNotDirty : ¬ DirtyKeys df.dexKey := by
          intro hd; rcases hd with h | h | h | h
          · exact hDexEq h
          · rw [h, hfPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hfLive.2.1]; decide)
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre3Sz dA hdA)).1 hdALive
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre5Sz dA hdA)).1 hdALive
        have hdUnch := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotDirty hdA
        have hvNe3 : df.vaultTokKey ≠ k3 := by
          intro h3Eq
          have hvPre3 : c.accts k3 = some vA := by rw [← h3Eq]; exact hvA
          have hPre3Rd := spl_slot_pre_reads (progId := df.percProgId) hB h3 hnd3 hvPre3 hvSpl
          have hOwnEq := (hCpiDel0 (hPre3Rd.2.2.trans hvD)).1
          rw [hPre3Rd.1, hvO] at hOwnEq
          have hk2Eq : accKey sPre (accPtr ACC_MEM_LO specs 2) = k2 := hI2.2.2.2.1
          rw [hk2Eq] at hOwnEq
          exact hVaultNotSig (hOwnEq ▸ hK2Sig)
        by_cases hvEq5 : df.vaultTokKey = k5
        · have hvPre5 : c.accts k5 = some vA := by rw [← hvEq5]; exact hvA
          have hPre5Rd := spl_slot_pre_reads (progId := df.percProgId) hB h5 hnd5 hvPre5 hvSpl
          obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
            spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h5 hnd5 hvPre5 hvSpl hWrt5
              (fun x hx5 hND hNL => by
                change inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x at hx5
                exact hPost5Frame x (by unfold inSlotFull inSpanNat at hx5; omega) hND hNL hx5)
              (by rw [hPost5Amt, hPre5Rd.2.1])
          have hVAAdd : vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
            rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hPre5Rd.2.1]; exact hDstNoOv)]
          exact ⟨hVT, dA, vPost, hdUnch, hdALive, hQM, hVP, h4B,
            by rw [hvEq5]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD,
            by rw [hVAAdd]; omega⟩
        · have hvNotDirty : ¬ DirtyKeys df.vaultTokKey := by
            intro hd; rcases hd with h | h | h | h
            · rw [h, hdPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hdLive.2.1]; decide)
            · rw [h, hfPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hfLive.2.1]; decide)
            · exact hvNe3 h
            · exact hvEq5 h
          exact ⟨hVT, dA, vA, hdUnch, hdALive, hQM, hVP, h4B,
            commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotDirty hvA,
            hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd _ h2 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 3. receiptsBoundedPres
    (receiptsBounded_pres_of_no_ins_change df
      (fun rKey r2 hr2 hLiveR => by
        have hnd : ¬ DirtyKeys rKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hfPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hfPostLive.2.1]; decide)
          · rw [ha3Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.2.2 hLiveR
          · rw [ha5Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.2.2 hLiveR
        exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide))
      (fun mKey m2 hm2 hLiveM => by
        have hnd : ¬ DirtyKeys mKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hm2; cases hm2; exact absurd hLiveM.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hfPost] at hm2; cases hm2; exact absurd hLiveM.2.1 (by rw [hfPostLive.2.1]; decide)
          · rw [ha3Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.1 hLiveM
          · rw [ha5Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.1 hLiveM
        exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hm2 (by rw [hLiveM.2.1]; decide), hLiveM, Nat.le_refl _⟩)
      (fun mKey m1 hm1 hMC => by
        by_cases hd : DirtyKeys mKey
        · rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPre] at hm1; cases hm1
            rcases hMC with hL | hC
            · exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
            · exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
          · rw [hfPre] at hm1; cases hm1
            rcases hMC with hL | hC
            · exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
            · exact absurd hC.2.2 (by rw [hfLive.2.2]; decide)
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz m1 hm1)).2.1
            · exact ⟨a3Post, ha3Post, Or.inr (ha3PostCl m1 hm1 hC)⟩
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz m1 hm1)).2.1
            · exact ⟨a5Post, ha5Post, Or.inr (ha5PostCl m1 hm1 hC)⟩
        · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd hm1, hMC⟩))
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hL => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdLive.2.1]; exact Nat.lt_trans hi (by decide)) (Or.inl (Nat.lt_trans hi (by decide)))⟩
      · rw [h, hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).1
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 _ hd h1 _ hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hfLive.2.2]; decide)
      · exact ⟨a3Post, ha3Post, ha3PostCl a1 h1 hC⟩
      · exact ⟨a5Post, ha5Post, ha5PostCl a1 h1 hC⟩)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1
        exact ⟨fPost, hfPost, hfPostLive, hfPostOwnEq, hfPostDexEq, hfPostMctxEq⟩
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.2
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.2)
    -- 9. insNavMonotone
    (fun mKey a1 _ hd _ _ h1 _ hL _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 11. mktAdlProRataPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 12. mktValueConserved
    (fun mKey a1 _ hd h1 _ hL _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, hDex1, hOwn1⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1
        refine ⟨.deposit amt.toNat, hAmtPos, fPre, fPost, hfPre, hfPost, hfLive, hfPostLive,
          hfPostDexEq.trans hDex1, hfPostOwnEq.trans hOwn1, ?_, hfPostLockEq, hfPostLegsEq⟩
        rw [hfPostCap, UInt64.toNat_add, Nat.mod_eq_of_lt hFNoOv']
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 15. noNoneToLiveMkt
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hfPre] at hNone; cases hNone
      · rw [ha3Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.1)
  exact ⟨hRes.1, hRes.2⟩

/-! #### 4.0b Metadata Preservation for Stack-Only Helpers (`mulDiv64`, `getClockSlot`, `checkAllLegsFreshLoop`) -/

private theorem mulDiv64_meta {a b d q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64 a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Math.mulDiv64 at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s0, hReq, h⟩
  rw [require_ok_iff] at hReq; rcases hReq with ⟨_, hs0⟩; subst s0
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact ⟨rfl, rfl, rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hsm : (a ||| b) ≤ 0xFFFFFFFF
    · simp only [hsm, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact ⟨rfl, rfl, rfl⟩
    · simp only [hsm, ↓reduceIte] at h
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨outBuf, s1, hAl, h⟩
      rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨rfl, rfl⟩
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s2, hSlow, hLd⟩
      rw [rawLoadU64_ok_iff] at hLd; rcases hLd with ⟨_, hs'⟩; subst s'
      let outPtr := s.stackSp - ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8)
      let st1 : SvmState := { s with stackSp := outPtr }
      let mask32 : UInt64 := 0xFFFFFFFF
      let aLo := a &&& mask32; let aHi := a >>> 32
      let bLo := b &&& mask32; let bHi := b >>> 32
      let p0 := aLo * bLo; let p1 := aLo * bHi; let p2 := aHi * bLo; let p3 := aHi * bHi
      let mid := (p0 >>> 32) + (p1 &&& mask32) + (p2 &&& mask32)
      let lo := (p0 &&& mask32) ||| (mid <<< 32)
      let hi := p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)
      have hEx : ∃ v : UInt64,
          ((if hi == 0 then rawStoreU64 outPtr (lo / d)
            else do SolanaM.require (hi < d) Err.arithmeticOverflow; rawStoreU64 outPtr v) : SolanaM Unit) st1 = .ok () s2 :=
        ⟨_, hSlow⟩
      rcases hEx with ⟨v, hSlow'⟩
      by_cases hhi0 : (hi == 0) = true
      · simp only [hhi0, ↓reduceIte] at hSlow'
        unfold rawStoreU64 at hSlow'; cases hSlow'; exact ⟨rfl, rfl, rfl⟩
      · simp only [hhi0, Bool.false_eq_true, ↓reduceIte] at hSlow'
        rcases (bind_ok_iff _ _ _ _ _).mp hSlow' with ⟨⟨⟩, s3, hR, hSt⟩
        rw [require_ok_iff] at hR; rcases hR with ⟨_, hs3⟩; subst s3
        unfold rawStoreU64 at hSt; cases hSt; exact ⟨rfl, rfl, rfl⟩

private theorem mulDiv64Ceil_meta {a b d q : UInt64} {s s' : SvmState}
    (h : Math.mulDiv64Ceil a b d s = .ok q s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Math.mulDiv64Ceil at h
  have ⟨_, h⟩ := bind_require_ok h
  by_cases hz : (a == 0 || b == 0) = true
  · simp only [hz, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact ⟨rfl, rfl, rfl⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨q0, s1, hMd, h⟩
    have hM := mulDiv64_meta hMd
    have hTail : s' = s1 := by
      split at h
      · split at h
        · exact ((pure_ok_iff _ _ _ _).mp h).2
        · exact (PureM.checkedAdd64 q0 1) s1 q s' h
      · split at h
        · exact ((pure_ok_iff _ _ _ _).mp h).2
        · exact (PureM.checkedAdd64 q0 1) s1 q s' h
    rw [hTail]; exact hM

private theorem prog_getClockSlot_meta {r : UInt64} {s s' : SvmState}
    (h : Program.getClockSlot s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Program.getClockSlot at h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨buf, s1, hAl, h⟩
  rw [stackAlloc_ok_iff] at hAl; rcases hAl with ⟨rfl, rfl⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨rc, s2, hClk, h⟩
  have ⟨hRc, hLd⟩ := bind_require_ok h
  rw [loadU64_ok_iff] at hLd; rcases hLd with ⟨_, hs'⟩; subst s'
  unfold sysGetClock at hClk
  split at hClk
  · cases hClk; exact absurd hRc (by decide)
  · cases hClk; exact ⟨rfl, rfl, rfl⟩

private theorem computeMarginWithFloor_meta {q p bps fl r : UInt64} {s s' : SvmState}
    (h : Program.computeMarginWithFloor q p bps fl s = .ok r s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Program.computeMarginWithFloor at h
  by_cases h0 : (q == 0) = true
  · simp only [h0, ↓reduceIte, pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact ⟨rfl, rfl, rfl⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨r0, s1, hReq, hRet⟩
    rw [pure_ok_iff] at hRet; rcases hRet with ⟨_, hs'⟩; subst s'
    unfold Program.computeMarginReq at hReq
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at hReq
    rcases (bind_ok_iff _ _ _ _ _).mp hReq with ⟨n, s0, h1, h2⟩
    have m1 := mulDiv64Ceil_meta h1; have m2 := mulDiv64Ceil_meta h2
    exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.trans m1.2.2⟩

private theorem findMktInArrLoop_pure (mktArr lpKey i count : UInt64) :
    PureM (Program.findMktInArrLoop mktArr lpKey i count) := by
  intro s r s' h
  unfold Program.findMktInArrLoop at h
  by_cases hlt : i < count
  · simp only [hlt, ↓reduceDIte] at h
    have h := bind_loadU64_ok h
    rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨b, _, h⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact findMktInArrLoop_pure mktArr lpKey (i + 1) count s r s' h
    · simp only [↓reduceIte, pure_ok_iff] at h; exact h.2
  · simp only [hlt, ↓reduceDIte, pure_ok_iff] at h; exact h.2
termination_by (count.toNat - i.toNat)
decreasing_by
  have hlt' : i.toNat < count.toNat := UInt64.lt_iff_toNat_lt.mp hlt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add, h1, Nat.mod_eq_of_lt (by have := count.toNat_lt; omega)]
  omega

private theorem findMktInTrailLoop_pure (cur lpKey rem : UInt64) :
    PureM (Program.findMktInTrailLoop cur lpKey rem) := by
  intro s r s' h
  unfold Program.findMktInTrailLoop at h
  by_cases hpos : rem > 0
  · simp only [hpos, ↓reduceDIte] at h
    rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨b0, s0, hL0, h⟩
    rw [rawLoadU8_ok_iff] at hL0; rcases hL0 with ⟨_, hs0⟩; subst s0
    by_cases hnd : (b0 == ABI.nonDupMarker) = true
    · simp only [hnd, ↓reduceIte] at h
      rcases bind_pureM_ok (PureM.pubkeyEq _ _) h with ⟨eqB, _, h⟩
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases bind_pureM_ok (PureM.nextCursor cur) h with ⟨nxt, _, h⟩
        exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' h
      · simp only [↓reduceIte, pure_ok_iff] at h; exact h.2
    · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h
      rcases bind_pureM_ok (PureM.nextCursor cur) h with ⟨nxt, _, h⟩
      exact findMktInTrailLoop_pure nxt lpKey (rem - 1) s r s' h
  · simp only [hpos, ↓reduceDIte, pure_ok_iff] at h; exact h.2
termination_by rem.toNat
decreasing_by
  all_goals
    have hpos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp hpos
    have h1 : (1 : UInt64).toNat = 1 := rfl
    change (rem - 1).toNat < rem.toNat
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]; omega

private theorem verifyLegMktFresh_true_meta {pflData lp freshCtx curSlot : UInt64} {s s' : SvmState}
    (h : Program.verifyLegMktFresh pflData lp freshCtx curSlot true s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Program.verifyLegMktFresh at h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have hM1 : ∃ m1 : UInt64,
      (do
        let mFound ← if m1 != 0 then pure m1
          else if s.readU64 (freshCtx + 32) > 0 then Program.findMktInTrailLoop (s.readU64 (freshCtx + 24)) (lp + LegOff.market) (s.readU64 (freshCtx + 32))
          else pure 0
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot true) s = .ok () s' := by
    by_cases hNA : s.readU64 (freshCtx + 16) > 0
    · simp only [hNA, ↓reduceIte] at h
      rcases bind_pureM_ok (findMktInArrLoop_pure _ _ _ _) h with ⟨m1, _, h⟩; exact ⟨m1, h⟩
    · simp only [hNA, ↓reduceIte] at h
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨m1, s1, hP, h⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1; exact ⟨m1, h⟩
  rcases hM1 with ⟨m1, h⟩
  have hM2 : ∃ mFound : UInt64,
      (do
        SolanaM.require (mFound != 0) PErr.stalePortfolioLeg
        Program.verifyLegFreshAgainstMkt pflData lp mFound (s.readU64 (freshCtx + 0)) curSlot true) s = .ok () s' := by
    by_cases h1 : (m1 != 0) = true
    · simp only [h1, ↓reduceIte] at h
      rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨mF, s1, hP, h⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1; exact ⟨mF, h⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hTC : s.readU64 (freshCtx + 32) > 0
      · simp only [hTC, ↓reduceIte] at h
        rcases bind_pureM_ok (findMktInTrailLoop_pure _ _ _) h with ⟨mF, _, h⟩; exact ⟨mF, h⟩
      · simp only [hTC, ↓reduceIte] at h
        rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨mF, s1, hP, h⟩
        rw [pure_ok_iff] at hP; rcases hP with ⟨_, hs1⟩; subst s1; exact ⟨mF, h⟩
  rcases hM2 with ⟨mFound, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  unfold Program.verifyLegFreshAgainstMkt at h
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) h with ⟨_, _, h⟩
  rcases bind_pureM_ok (PureM.dataLen _) h with ⟨_, _, h⟩
  have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU32_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU8_ok h
  simp only [Bool.or_true, ↓reduceIte] at h
  have ⟨_, h⟩ := bind_require_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU64_ok h
  have h := bind_loadU8_ok h; have ⟨_, h⟩ := bind_require_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨effRaw, s3, hMd, h⟩
  rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨expMm, s4, hMm, h⟩
  have h := bind_loadU64_ok h
  rw [require_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'
  have m1 := mulDiv64_meta hMd; have m2 := computeMarginWithFloor_meta hMm
  exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.trans m1.2.2⟩

private theorem checkAllLegsFreshLoop_true_meta (pflData freshCtx curSlot idx : UInt64)
    {s s' : SvmState}
    (h : Program.checkAllLegsFreshLoop pflData freshCtx curSlot idx true s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧ s'.slot = s.slot := by
  unfold Program.checkAllLegsFreshLoop at h
  by_cases hge : idx ≥ MAX_LEGS
  · simp only [hge, ↓reduceDIte, pure_ok_iff] at h; rcases h with ⟨_, hs'⟩; subst s'; exact ⟨rfl, rfl, rfl⟩
  · simp only [hge, ↓reduceDIte] at h
    have h := bind_loadU8_ok h
    have hOne : ∃ s1, (s1.cpiHandler = s.cpiHandler ∧ s1.callerProgramId = s.callerProgramId ∧ s1.slot = s.slot) ∧
        Program.checkAllLegsFreshLoop pflData freshCtx curSlot (idx + 1) true s1 = .ok () s' := by
      by_cases hAct : (s.readU8 (Program.legPtrAt pflData idx + LegOff.active) != 0) = true
      · simp only [hAct, ↓reduceIte] at h
        have h := bind_loadU8_ok h
        by_cases hSide : (s.readU8 (Program.legPtrAt pflData idx + LegOff.side) != SIDE_FLAT) = true
        · simp only [hSide, ↓reduceIte] at h
          have h := bind_loadU64_ok h; have ⟨_, h⟩ := bind_require_ok h
          have h := bind_loadU8_ok h; have h := bind_loadU64_ok h; have h := bind_loadU64_ok h
          have ⟨_, h⟩ := bind_require_ok h
          by_cases hFC : (freshCtx != 0) = true
          · simp only [hFC, ↓reduceIte] at h
            rcases (bind_ok_iff _ _ _ _ _).mp h with ⟨⟨⟩, s1, hVer, hRec⟩
            exact ⟨s1, verifyLegMktFresh_true_meta hVer, hRec⟩
          · simp only [hFC, Bool.false_eq_true, ↓reduceIte] at h
            exact ⟨s, ⟨rfl, rfl, rfl⟩, h⟩
        · simp only [hSide, Bool.false_eq_true, ↓reduceIte] at h
          exact ⟨s, ⟨rfl, rfl, rfl⟩, h⟩
      · simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨s, ⟨rfl, rfl, rfl⟩, h⟩
    rcases hOne with ⟨s1, m1, hRec⟩
    have m2 := checkAllLegsFreshLoop_true_meta pflData freshCtx curSlot (idx + 1) hRec
    exact ⟨m2.1.trans m1.1, m2.2.1.trans m1.2.1, m2.2.2.trans m1.2.2⟩
termination_by (MAX_LEGS - idx).toNat
decreasing_by
  have hltN : idx.toNat < 8 := Nat.lt_of_not_ge fun h => hge (UInt64.le_iff_toNat_le.mpr (by have : MAX_LEGS.toNat = 8 := rfl; omega))
  have hmax : MAX_LEGS.toNat = 8 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hadd : (idx + 1).toNat = idx.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  change (MAX_LEGS - (idx + 1)).toNat < (MAX_LEGS - idx).toNat
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]; omega

/-! #### 4.2 `Op 7: WithdrawCollateral` (`Program.handleWithdrawCollateral`) -/

theorem op7_withdrawCollateral_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleWithdrawCollateral at hCall
  rcases bind_pureM_ok (PureM.parseStrict7 ACC_MEM_LO PErr.aliasedAccounts) hCall with
    ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ixSlice, pid⟩, hParse, hCall⟩
  rcases hv.parseStrict7_ok hParse with
    ⟨_, hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     hnd0, hnd1, hnd2, hnd3, hnd4, hnd5, hnd6⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h2 : 2 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h3 : 3 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h4 : 4 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h5 : 5 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h6 : 6 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k4 := (metas[4]'h4).key; let k5 := (metas[5]'h5).key
  let k6 := (metas[6]'h6).key
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.requireSigner _) hCall with ⟨_, hSig2, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt0, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hFPreDex, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hFPreOwn, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hCall with ⟨_, hChkVM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe35, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have ⟨hAmtGt0B, hCall⟩ := bind_require_ok hCall
  have hAmtPos : 0 < (sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat := by
    have := of_decide_eq_true hAmtGt0B; exact UInt64.lt_iff_toNat_lt.mp this
  let amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  -- Pre-tx checked accounts & slot info
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h0 hnd0 (by decide) hChk0
  obtain ⟨fPre, hfPre, hfOwn, hfSz, hfMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h1 hnd1 (by decide) hChk1
  have hdLive : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hfLive : isLivePflAcct df.percProgId fPre := ⟨hfOwn, hfSz, hfMag⟩
  have hW0 : metaIsWritable metas k0 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 : metaIsWritable metas k1 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = fPre := by unfold Chain.acctOrEmpty; rw [hfPre]
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI5 := serializeTx_slot_info c metas signers ix df.percProgId hB h5 hnd5
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hK2Sig : k2 ∈ signers :=
    hI2.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig2).1
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 6) = splTokenProgId :=
    ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.1
  have hVaultKeyEq : k5 = acctDexVaultPda dPre := by
    have hEq := ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.2.2.1
    change readPubkey _ _ = _ at hEq
    rw [hI5.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0
      DexOff.vaultPda.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hRd; exact hEq.trans hRd
  have hFPreDexEq : acctPflDex fPre = k0 := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hFPreDex).1
    rw [hI0.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1
      PflOff.dex.toNat (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hRd; exact (hEq.trans hRd).symm
  have hFPreOwnEq : acctPflOwner fPre = k2 := by
    have hEq := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hFPreOwn).1
    rw [hI2.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h1 hnd1
      PflOff.owner.toNat (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hRd; exact (hEq.trans hRd).symm
  have hNe35K : k3 ≠ k5 := by
    have hNe := ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe35).1
    rw [hI3.2.2.2.1, hI5.2.2.2.1] at hNe; exact hNe
  -- Step 1: Stack-only freshness verification (`getClockSlot`, `freshCtx`, `checkAllLegsFreshLoop`)
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hRoomPre : StackRoom sPre 800 := ⟨by rw [hSpPre]; decide, Nat.le_of_eq hSpPre⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨curSlot, sCk, hCk, hCall⟩
  have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hRoomPre.mono (by omega)) hCk
  have hMetaCk := prog_getClockSlot_meta hCk
  rcases bind_pureM_ok (PureM.numAccounts ACC_MEM_LO) hCall with ⟨nAccs, _, hCall⟩
  have hTrail : ∃ trailStart : UInt64,
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size)
        storeU64 freshCtx 8 0
        storeU64 freshCtx 16 0
        storeU64 freshCtx 24 trailStart
        storeU64 freshCtx 32 (if nAccs > 7 then nAccs - 7 else 0)
        Program.checkAllLegsFreshLoop (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) freshCtx curSlot 0 true
        let freeCap ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.capital
        let remFree ← checkedSub64 freeCap amt PErr.insufficientFunds
        let totCap ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.totalLockedMm)
        SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.totalIm)) PErr.insufficientMargin
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.capital remFree
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalCapital amt
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
        let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBump
        CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
          (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5) amt dec
          TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump
        log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.portfolioId) amt remFree 0) sCk = .ok () sPost := by
    by_cases hTrC : (if nAccs > 7 then nAccs - 7 else 0) > 0
    · simp only [hTrC, ↓reduceIte] at hCall
      rcases bind_pureM_ok (PureM.nextCursor _) hCall with ⟨ts, _, hCall⟩; exact ⟨ts, hCall⟩
    · simp only [hTrC, ↓reduceIte] at hCall
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨ts, sTr, hP, hCall⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hsTr⟩; subst sTr; exact ⟨ts, hCall⟩
  rcases hTrail with ⟨trailStart, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨freshCtx, sAl, hAl, hCall⟩
  have hAlign40 : ((40 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 40 := by decide
  rw [stackAlloc_ok_iff, hAlign40] at hAl; rcases hAl with ⟨hFcEq, rfl⟩
  have hRoomCk : StackRoom sCk 760 := hStCk.room_after (need := 760) hRoomPre
  have hFcNat : freshCtx.toNat = sCk.stackSp.toNat - 40 := by
    rw [hFcEq]; exact u64_sub_toNat_noWrap (by change 40 ≤ sCk.stackSp.toNat; have := hRoomCk.1; omega)
  have hFcHi : freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat := by have := hRoomCk.1; have := hRoomCk.2; omega
  have hHiLt264 : STACK_MEM_HI.toNat < 2 ^ 64 := STACK_MEM_HI.toNat_lt
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, fc1, hfc1, hCall⟩; rw [storeU64_ok_iff] at hfc1
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, fc2, hfc2, hCall⟩; rw [storeU64_ok_iff] at hfc2
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, fc3, hfc3, hCall⟩; rw [storeU64_ok_iff] at hfc3
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, fc4, hfc4, hCall⟩; rw [storeU64_ok_iff] at hfc4
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sFc, hfc5, hCall⟩; rw [storeU64_ok_iff] at hfc5
  have hAccFc : AccMemUnchanged sCk sFc := by
    intro x hx; have hxGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_lt hx
    have hNW40 : freshCtx.toNat + 40 ≤ 2 ^ 64 := Nat.le_trans hFcHi (Nat.le_of_lt hHiLt264)
    have hOutX : x.toNat < freshCtx.toNat ∨ freshCtx.toNat + 40 ≤ x.toNat := Or.inr (by omega)
    rw [w64_mem_out_off x hfc5 hNW40 (by decide) hOutX, w64_mem_out_off x hfc4 hNW40 (by decide) hOutX,
        w64_mem_out_off x hfc3 hNW40 (by decide) hOutX, w64_mem_out_off x hfc2 hNW40 (by decide) hOutX,
        w64_mem_out_off x hfc1 hNW40 (by decide) hOutX]
  have hMetaFc : sFc.cpiHandler = sCk.cpiHandler ∧ sFc.callerProgramId = sCk.callerProgramId ∧ sFc.slot = sCk.slot :=
    ⟨by rw [(w64_meta hfc5).2.1, (w64_meta hfc4).2.1, (w64_meta hfc3).2.1, (w64_meta hfc2).2.1, (w64_meta hfc1).2.1],
     by rw [(w64_meta hfc5).2.2.1, (w64_meta hfc4).2.2.1, (w64_meta hfc3).2.2.1, (w64_meta hfc2).2.2.1, (w64_meta hfc1).2.2.1],
     by rw [(w64_meta hfc5).2.2.2, (w64_meta hfc4).2.2.2, (w64_meta hfc3).2.2.2, (w64_meta hfc2).2.2.2, (w64_meta hfc1).2.2.2]⟩
  have hStFc : StackStep sCk sFc 40 := by
    have hSpFc : sFc.stackSp = freshCtx := by
      rw [(w64_meta hfc5).1, (w64_meta hfc4).1, (w64_meta hfc3).1, (w64_meta hfc2).1, (w64_meta hfc1).1]
    unfold StackStep; rw [hSpFc, hFcNat]; exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩
  have hRoomFc : StackRoom sFc 720 := hStFc.room_after (need := 720) hRoomCk
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, sFr, hFresh, hCall⟩
  have h192 : (MAX_LEGS - 0).toNat * 24 = 192 := by decide
  have ⟨hAccFr, hStFr⟩ := kernel_checkAllLegsFreshLoop_spec _ _ curSlot 0 true sFc sFr (by rw [h192]; exact hRoomFc.mono (by omega)) hFresh
  rw [h192] at hStFr
  have hMetaFr := checkAllLegsFreshLoop_true_meta _ _ curSlot 0 hFresh
  have hAccAll : AccMemUnchanged sPre sFr := (hAccCk.trans hAccFc).trans hAccFr
  have hRoomFr : StackRoom sFr 528 := hStFr.room_after (need := 528) hRoomFc
  have hCpiFr : sFr.cpiHandler = defaultCpiHandler := hMetaFr.1.trans (hMetaFc.1.trans hMetaCk.1)
  have hCallerFr : sFr.callerProgramId = pubkeyToBytes df.percProgId := hMetaFr.2.1.trans (hMetaFc.2.1.trans hMetaCk.2.1)
  -- Step 2: Balance checks & 3 account writes (`pfl.capital`, `dex.totalCapital`, `dex.vaultBalance`)
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP3Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 3).toNat := hI3.1
  have hP5Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 5).toNat := hI5.1
  have hP6Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 6).toNat := hI6.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hP5Hi : (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 < 2 ^ 64 := hI5.2.1
  have hP6Hi : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 < 2 ^ 64 := hI6.2.1
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hDisj35 : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h3 h5 (by omega) hnd3 hnd5
  have hDisj03 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h3 (by omega) hnd0 hnd3
  have hDisj05 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h5 (by omega) hnd0 hnd5
  have hDisj13 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h3 (by omega) hnd1 hnd3
  have hDisj15 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 5).toNat ∨
      (accPtr ACC_MEM_LO specs 5).toNat + 88 + (c.acctOrEmpty k5).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h5 (by omega) hnd1 hnd5
  have hDisj01 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1])
  have hfV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) PflOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1])
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTC := hdV.off_noWrap (off := DexOff.totalCapital) (w := 8) (by decide) (by decide)
  have hOffFC := hfV.off_noWrap (off := PflOff.capital) (w := 8) (by decide) (by decide)
  have hD0Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedSub64 _ amt PErr.insufficientFunds) hCall with ⟨remFree, hSubF, hCall⟩
  have hCall := bind_loadU64_ok hCall
  rcases bind_pureM_ok (PureM.checkedAdd64 remFree _) hCall with ⟨_, _, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hW_f, hCall⟩; rw [storeU64_ok_iff] at hW_f
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s2, hS1, hCall⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s3, hS2, hCall⟩
  have hCall := bind_loadU8_ok hCall
  have hCall := bind_loadU8_ok hCall
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hS1 with ⟨hAmtLeTC, hs2Eq⟩
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hS2 with ⟨hAmtLeVB, hs3Eq⟩
  -- Values read from sFr/s1/s2 equal pre-tx values
  have hFrAccEq : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sFr.mem x = sPre.mem x :=
    fun x hx => hAccAll x (by omega)
  have hFC_sFr : sFr.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) = acctPflCapital fPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 PflOff.capital.toNat (by rw [hOr1, hfLive.2.1]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffFC.2.1 fun x hx => hFrAccEq x (by unfold inSpanNat at hx; rw [hOffFC.1, hD1Nat] at hx; have : PflOff.capital.toNat = 88 := rfl; omega)).trans hPre
  rw [hFC_sFr] at hSubF
  rcases (checkedSub64_ok_iff _ _ _ _ _ _).mp hSubF with ⟨hAmtLeFC, hRemEq, _⟩
  have hTC_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) = acctDexTotalCapital dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.totalCapital.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffTC.2.1 fun x hx => by
      have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTC.1, hD0Nat] at hx; have : DexOff.totalCapital.toNat = 96 := rfl; omega
      rw [hW_f, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx0; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
      exact hFrAccEq x (by unfold inSlotFull inSpanNat at hx0; omega)).trans hPre
  have hVB_s2 : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultBalance.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffVB.2.1 fun x hx => by
      have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega
      rw [hs2Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffTC.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega),
          hW_f, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx0; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
      exact hFrAccEq x (by unfold inSlotFull inSpanNat at hx0; omega)).trans hPre
  rw [hTC_s1] at hAmtLeTC hs2Eq; rw [hVB_s2] at hAmtLeVB hs3Eq
  have hs3Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      s3.mem x = sPre.mem x := fun x hxLo h1' h2' h3' => by
    rw [hs3Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 h3',
        hs2Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 h2',
        hW_f, mem_writeU64_outside_span _ _ x _ hOffFC.2.1 h1']
    exact hFrAccEq x hxLo
  have hs3Meta : s3.stackSp = sFr.stackSp ∧ s3.cpiHandler = defaultCpiHandler ∧ s3.callerProgramId = pubkeyToBytes df.percProgId :=
    ⟨by rw [(w64_meta hs3Eq).1, (w64_meta hs2Eq).1, (w64_meta hW_f).1],
     by rw [(w64_meta hs3Eq).2.1, (w64_meta hs2Eq).2.1, (w64_meta hW_f).2.1, hCpiFr],
     by rw [(w64_meta hs3Eq).2.2.1, (w64_meta hs2Eq).2.2.1, (w64_meta hW_f).2.2.1, hCallerFr]⟩
  -- Slot 3, 5, 6 and keyPtr(0) are unchanged in s3!
  have hs3AgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      s3.mem x = sPre.mem x := by
    intro j hj hndj hne0 hne1 x hxj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hIj.1
    have hDj0 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
        (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
      serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj
    have hDj1 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
        (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
      serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj
    exact hs3Frame x (by unfold inSlotFull inSpanNat at hxj; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hxj; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDj1 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hxj; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDj0 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hxj; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDj0 with h | h <;> omega)
  have hs3Key0 : readPubkey s3 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) = k0 := by
    have hK0 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK0]; omega) fun x hx => hs3Frame x (by unfold inSpanNat at hx; rw [hK0] at hx; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)]
    exact hI0.2.2.2.1
  have hs3TokKey : accKey s3 (accPtr ACC_MEM_LO specs 6) = splTokenProgId := by
    have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    change readPubkey s3 _ = splTokenProgId
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK6]; omega) fun x hx =>
      hs3AgreeSlot 6 h6 hnd6 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK6] at hx; omega)]
    exact hTokKey
  have hs3Key5 : accKey s3 (accPtr ACC_MEM_LO specs 5) = k5 := by
    have hK5 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
    change readPubkey s3 _ = k5
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK5]; omega) fun x hx =>
      hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK5] at hx; omega)]
    exact hI5.2.2.2.1
  have hs3Key3 : accKey s3 (accPtr ACC_MEM_LO specs 3) = k3 := by
    have hK3 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
    change readPubkey s3 _ = k3
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK3]; omega) fun x hx =>
      hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK3] at hx; omega)]
    exact hI3.2.2.2.1
  -- Step 3: PDA-signed SPL `tokenTransferCheckedSigned` (`vaultPda(5) → destTok(3)`, PDA `vaultPda(5)`) + `log64`
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s4, hCpi, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have ⟨hLogMem, _⟩ := log64_spec _ _ _ _ _ s4 sPost hCall
  let bumpRead := s3.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBump)
  have hCpiSpec := cpi_tokenTransferCheckedSigned_ok _ _ _ _ _ amt _ TAG_DEX_VAULT
    (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bumpRead s3 s4
    (by rw [hs3Meta.1]; have := hRoomFr.1; omega) (by rw [hs3Meta.1]; exact hRoomFr.2)
    hs3Meta.2.1 hs3TokKey (by rw [hs3Key5, hs3Key3]; exact hNe35K.symm)
    ⟨hP5Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP3Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP6Lo, by omega⟩ ⟨hP5Lo, by omega⟩
    ⟨by rw [keyPtr_toNat_of_lt (by omega)]; omega, by rw [keyPtr_toNat_of_lt (by omega)]; omega⟩
    (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rcases hDisj35 with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
    hCpi
  rcases hCpiSpec with ⟨_, _, _, _, _, _, hDL5_s3, hDL3_s3, hWrt5_s3, hWrt3_s3, hSigOrPda, _,
    _, hDstNoOv_s3, hSrcAmt4, hDstAmt4, hCpiFrame, hCpiDel0⟩
  -- Lift s3 reads on slots 3 and 5 back to sPre
  have hDL5 : sPre.readU64 (accPtr ACC_MEM_LO specs 5 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 5) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL5_s3]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hDL3 : sPre.readU64 (accPtr ACC_MEM_LO specs 3 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 3) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL3_s3]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hSz5 : (c.acctOrEmpty k5).data.size = 165 := spl_slot_size_eq hB h5 hnd5 hDL5
  have hSz3 : (c.acctOrEmpty k3).data.size = 165 := spl_slot_size_eq hB h3 hnd3 hDL3
  have hWrt5 : sPre.mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt5_s3
  have hWrt3 : sPre.mem (accPtr ACC_MEM_LO specs 3 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt3_s3
  -- Global memory frame & DirtyKeys
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k3 ∨ k = k5
  have hD3 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
  have hD5 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 5) (by omega)
  have h3_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD3]; rfl
  have h5_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD5]; rfl
  have h3L : (accPtr ACC_MEM_LO specs 3 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 3).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h5L : (accPtr ACC_MEM_LO specs 5 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := by
    intro x hxLo hOut
    have hNot0 := hOut 0 h0 hnd0 (Or.inl rfl)
    have hNot1 := hOut 1 h1 hnd1 (Or.inr (Or.inl rfl))
    have hNot3 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 3) (c.acctOrEmpty k3).data.size x := hOut 3 h3 hnd3 (Or.inr (Or.inr (Or.inl rfl)))
    have hNot5 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 5) (c.acctOrEmpty k5).data.size x := hOut 5 h5 hnd5 (Or.inr (Or.inr (Or.inr rfl)))
    rw [hLogMem, hCpiFrame x hxLo
      (fun h => hNot5 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h5_64] at h; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot3 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h3_64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot5 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h5L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot3 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h3L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hs3Frame x hxLo
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hfLive.2.1]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1]; decide) x h))
  -- Post-tx frames on slots 0, 1, 3, 5
  have hPostNotCpi0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x → sPost.mem x = s3.mem x := fun x hx => by
    rw [hLogMem]
    exact hCpiFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj05 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj03 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj05 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj03 with h | h <;> omega)
  have hPostNotCpi1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x → sPost.mem x = s3.mem x := fun x hx => by
    rw [hLogMem]
    exact hCpiFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj15 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj13 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj15 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj13 with h | h <;> omega)
  have hPost0Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNVB hNTC => by
    rw [hPostNotCpi0 x hx]
    exact hs3Frame x (by unfold inSlotFull inSpanNat at hx; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)
      hNTC hNVB
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNFC => by
    rw [hPostNotCpi1 x hx]
    exact hs3Frame x (by unfold inSlotFull inSpanNat at hx; omega) hNFC
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj01 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)
  -- Readback of Dex (slot 0) and Pfl (slot 1)
  have hOwn0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨dPost, hdPost, hdPostOwn, hdPostSz, _, hdPostB, _, _, hdPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hW0 hOwn0U hLen0U
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hfSz976 : fPre.data.size = 976 := hfLive.2.1
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ 104 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD0Nat, hOf]
    rw [hdPostB i hi, hPost0Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr0]; omega)
      (by unfold inSpan; rw [hOffVB.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      (by unfold inSpan; rw [hOffTC.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)]
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi); rw [hOr0] at hPreB; exact hPreB
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPostOwn.trans hdLive.1, hdPostSz.trans hdLive.2.1, ?_⟩
    rw [← hdLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hdByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hdPostVB : acctDexVaultBalance dPost = acctDexVaultBalance dPre - amt := by
    have hEq3 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
        s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) :=
      readU64_eq_of_mem_agree hOffVB.2.1 fun x hx =>
        hPostNotCpi0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
    exact (hdPost64 DexOff.vaultBalance.toNat (by rw [hdSz128]; decide)).trans
      (by rw [show UInt64.ofNat DexOff.vaultBalance.toNat = DexOff.vaultBalance from rfl, hEq3, hs3Eq, SvmState.readU64_writeU64_same])
  have hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre - amt := by
    have hEq2 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) =
        s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalCapital) :=
      readU64_eq_of_mem_agree hOffTC.2.1 fun x hx => by
        rw [hPostNotCpi0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTC.1, hD0Nat] at hx; have : DexOff.totalCapital.toNat = 96 := rfl; omega),
            hs3Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTC.1] at hx; rw [hOffVB.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; omega)]
    exact (hdPost64 DexOff.totalCapital.toNat (by rw [hdSz128]; decide)).trans
      (by rw [show UInt64.ofNat DexOff.totalCapital.toNat = DexOff.totalCapital from rfl, hEq2, hs2Eq, SvmState.readU64_writeU64_same])
  have hdPostTI : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalInsurance.toNat + i) (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega) (Or.inr (by have : DexOff.totalInsurance.toNat = 104 := rfl; omega))
  have hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalResidual.toNat + i) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) (Or.inr (by have : DexOff.totalResidual.toNat = 112 := rfl; omega))
  have hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalRewards.toNat + i) (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega))
  have hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.quoteMint.toNat + i) (by have : DexOff.quoteMint.toNat = 8 := rfl; omega) (Or.inl (by have : DexOff.quoteMint.toNat = 8 := rfl; omega))
  have hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.vaultPda.toNat + i) (by have : DexOff.vaultPda.toNat = 40 := rfl; omega) (Or.inl (by have : DexOff.vaultPda.toNat = 40 := rfl; omega))
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffFC.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨fPost, hfPost, hfPostOwn, hfPostSz, _, hfPostB, _, _, hfPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 fPre hB hfPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hfByteEq : ∀ i : Nat, i < fPre.data.size → (i < 88 ∨ 96 ≤ i) →
      byteArrayRead fPost.data i = byteArrayRead fPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hfPostB i hi, hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffFC.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have hfPostLive : isLivePflAcct df.percProgId fPost := by
    refine ⟨hfPostOwn.trans hfLive.1, hfPostSz.trans hfLive.2.1, ?_⟩
    rw [← hfLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hfByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hfPostCap : acctPflCapital fPost = remFree := by
    have hEq1 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) =
        s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + PflOff.capital) :=
      readU64_eq_of_mem_agree hOffFC.2.1 fun x hx => by
        have hx1 : inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x := by
          unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffFC.1, hD1Nat] at hx; have : PflOff.capital.toNat = 88 := rfl; omega
        rw [hPostNotCpi1 x hx1,
            hs3Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx1; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega),
            hs2Eq, mem_writeU64_outside_span _ _ x _ hOffTC.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx1; rw [hOffTC.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalCapital.toNat = 96 := rfl; rcases hDisj01 with h | h <;> omega)]
    exact (hfPost64 PflOff.capital.toNat (by rw [hfSz976]; decide)).trans
      (by rw [show UInt64.ofNat PflOff.capital.toNat = PflOff.capital from rfl, hEq1, hW_f, SvmState.readU64_writeU64_same])
  have hfPostOwnEq : acctPflOwner fPost = acctPflOwner fPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hfByteEq (PflOff.owner.toNat + i) (by have : PflOff.owner.toNat = 56 := rfl; omega) (Or.inl (by have : PflOff.owner.toNat = 56 := rfl; omega))
  have hfPostDexEq : acctPflDex fPost = acctPflDex fPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hfByteEq (PflOff.dex.toNat + i) (by have : PflOff.dex.toNat = 24 := rfl; omega) (Or.inl (by have : PflOff.dex.toNat = 24 := rfl; omega))
  have hfPostLockEq : acctPflTotalLockedMm fPost = acctPflTotalLockedMm fPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hfByteEq (PflOff.totalLockedMm.toNat + i) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega))
  have hfPostLegsEq : allLegsBytesEq fPre fPost := fun s hs j hj =>
    (hfByteEq (legOffNat s + j)
      (by unfold legOffNat; rw [show PflOff.legStride.toNat = 104 from rfl] at hj ⊢; rw [show PflOff.headerSize.toNat = 144 from rfl]; have : MAX_LEGS.toNat = 8 := rfl; omega)
      (Or.inr (by unfold legOffNat; have : PflOff.headerSize.toNat = 144 := rfl; omega))).symm
  -- SPL slots 3 (`dst`) and 5 (`src`) non-Percolator readbacks
  have hNonP3 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h3 hnd3 hDL3 hWrt3 (fun x hx3 hND hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 3) 165 x at hx3
      change ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) 65 x at hND
      rw [hLogMem, hCpiFrame x (by unfold inSlotFull inSpanNat at hx3; omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj35 with h | h <;> omega)
        (fun h => hND (by unfold inSpan at h ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega))
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
        hNL]
      exact hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) x (by rw [hSz3]; exact hx3))
  have hNonP5 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h5 hnd5 hDL5 hWrt5 (fun x hx5 hNS hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x at hx5
      rw [hLogMem, hCpiFrame x (by unfold inSlotFull inSpanNat at hx5; omega) hNS
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
        hNL
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)]
      exact hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by rw [hSz5]; exact hx5))
  rcases hNonP3 with ⟨hPre3Sz, a3Post, ha3Post, ha3PostSz, ha3PostCl⟩
  rcases hNonP5 with ⟨hPre5Sz, a5Post, ha5Post, ha5PostSz, ha5PostCl⟩
  -- Assemble `ChainStepSummary` via `mkEmptyEventsSummary`
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      by_cases hDexEq : df.dexKey = k0
      · have hdAEq : dA = dPre := by rw [hDexEq] at hdA; rw [hdPre] at hdA; exact Option.some.inj hdA.symm
        subst dA
        have hVTok5 : df.vaultTokKey = k5 := by rw [hVT, ← hVP, hVaultKeyEq]
        have hvPre5 : c.accts k5 = some vA := by rw [← hVTok5]; exact hvA
        have hPre5Rd := spl_slot_pre_reads (progId := df.percProgId) hB h5 hnd5 hvPre5 hvSpl
        have hDel5_s3 : s3.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 72) = 0 := by
          have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 72).toNat = (accPtr ACC_MEM_LO specs 5).toNat + 160 := by
            rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hD5]; rfl
          rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h72]; omega) fun x hx =>
            hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h72] at hx; rw [hSz5]; omega)]
          exact hPre5Rd.2.2.trans hvD
        have hDelFrame5 := (hCpiDel0 hDel5_s3).2
        have hAmt5_s3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) = vA.splAmount := by
          rw [readU64_eq_of_mem_agree (s2 := sPre) (by rw [h5_64]; omega) fun x hx =>
            hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h5_64] at hx; rw [hSz5]; omega)]
          exact hPre5Rd.2.1
        have hPost5Amt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 5) + 64) = vA.splAmount - amt := by
          rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [h5_64]; omega) (fun x _ => congrFun hLogMem x), hSrcAmt4, hAmt5_s3]
        obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
          spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h5 hnd5 hvPre5 hvSpl hWrt5
            (fun x hx5 hNS hNL => by
              change inSlotFull (accPtr ACC_MEM_LO specs 5) 165 x at hx5
              rw [hLogMem, hDelFrame5 x (by unfold inSlotFull inSpanNat at hx5; omega) hNS
                (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
                hNL
                (by unfold inSpan; unfold inSlotFull inSpanNat at hx5; rw [h3L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)]
              exact hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) x (by rw [hSz5]; exact hx5))
            hPost5Amt
        have hVBSub : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat - amt.toNat := by
          rw [hdPostVB, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmtLeVB)]
        have hTCSub : (acctDexTotalCapital dPost).toNat = (acctDexTotalCapital dPre).toNat - amt.toNat := by
          rw [hdPostTC, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmtLeTC)]
        have hVASub : vPost.splAmount.toNat = vA.splAmount.toNat - amt.toNat := by
          rw [hvPostAmt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        refine ⟨hVT, dPost, vPost, by rw [hDexEq]; exact hdPost, hdPostLive,
          hdPostQM.trans hQM, hdPostVP.trans hVP, ?_,
          by rw [hVTok5]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD, ?_⟩
        · unfold acctDexFourBuckets at h4B ⊢
          rw [hTCSub, hdPostTI, hdPostTR, hdPostTF, hVBSub]; omega
        · rw [hVBSub, hVASub]; omega
      · have hdNotDirty : ¬ DirtyKeys df.dexKey := by
          intro hd; rcases hd with h | h | h | h
          · exact hDexEq h
          · rw [h, hfPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hfLive.2.1]; decide)
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre3Sz dA hdA)).1 hdALive
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre5Sz dA hdA)).1 hdALive
        have hdUnch := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotDirty hdA
        have hvNe5 : df.vaultTokKey ≠ k5 := by
          intro h5Eq
          have h5Pda : k5 = df.vaultPdaKey := h5Eq.symm.trans hVT
          rcases hSigOrPda with hSig5 | hPda5
          · have hSigPre : sPre.mem (accPtr ACC_MEM_LO specs 5 + ABI.accIsSignerOffset) ≠ 0 := by
              rw [← hs3AgreeSlot 5 h5 hnd5 (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]
              exact hSig5
            exact hVaultNotSig (h5Pda ▸ hI5.2.2.2.2.2.2.2.1.mp hSigPre)
          · rw [hs3Key0, hs3Meta.2.2, hs3Key5, h5Pda] at hPda5
            have hK0Eq := tcb.vaultPdaTargetSeedUnique k0 bumpRead (hPda5.trans tcb.vaultPdaDerived.symm)
            exact hDexEq hK0Eq.1.symm
        by_cases hvEq3 : df.vaultTokKey = k3
        · have hvPre3 : c.accts k3 = some vA := by rw [← hvEq3]; exact hvA
          have hPre3Rd := spl_slot_pre_reads (progId := df.percProgId) hB h3 hnd3 hvPre3 hvSpl
          have hAmt3_s3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) = vA.splAmount := by
            rw [readU64_eq_of_mem_agree (s2 := sPre) (by rw [h3_64]; omega) fun x hx =>
              hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h3_64] at hx; rw [hSz3]; omega)]
            exact hPre3Rd.2.1
          have hPost3Amt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 3) + 64) = vA.splAmount + amt := by
            rw [readU64_eq_of_mem_agree (s2 := s4) (by rw [h3_64]; omega) (fun x _ => congrFun hLogMem x), hDstAmt4, hAmt3_s3]
          obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
            spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h3 hnd3 hvPre3 hvSpl hWrt3
              (fun x hx3 hND hNL => by
                change inSlotFull (accPtr ACC_MEM_LO specs 3) 165 x at hx3
                rw [hLogMem, hCpiFrame x (by unfold inSlotFull inSpanNat at hx3; omega)
                  (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj35 with h | h <;> omega)
                  hND
                  (by unfold inSpan; unfold inSlotFull inSpanNat at hx3; rw [h5L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj35 with h | h <;> omega)
                  hNL]
                exact hs3AgreeSlot 3 h3 hnd3 (by omega) (by omega) x (by rw [hSz3]; exact hx3))
              hPost3Amt
          have hVAAdd : vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
            rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hAmt3_s3]; exact hDstNoOv_s3)]
          exact ⟨hVT, dA, vPost, hdUnch, hdALive, hQM, hVP, h4B,
            by rw [hvEq3]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD,
            by rw [hVAAdd]; omega⟩
        · have hvNotDirty : ¬ DirtyKeys df.vaultTokKey := by
            intro hd; rcases hd with h | h | h | h
            · rw [h, hdPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hdLive.2.1]; decide)
            · rw [h, hfPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hfLive.2.1]; decide)
            · exact hvEq3 h
            · exact hvNe5 h
          exact ⟨hVT, dA, vA, hdUnch, hdALive, hQM, hVP, h4B,
            commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotDirty hvA,
            hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd _ h2 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 3. receiptsBoundedPres
    (receiptsBounded_pres_of_no_ins_change df
      (fun rKey r2 hr2 hLiveR => by
        have hnd : ¬ DirtyKeys rKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hfPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hfPostLive.2.1]; decide)
          · rw [ha3Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.2.2 hLiveR
          · rw [ha5Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.2.2 hLiveR
        exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide))
      (fun mKey m2 hm2 hLiveM => by
        have hnd : ¬ DirtyKeys mKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hm2; cases hm2; exact absurd hLiveM.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hfPost] at hm2; cases hm2; exact absurd hLiveM.2.1 (by rw [hfPostLive.2.1]; decide)
          · rw [ha3Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.1 hLiveM
          · rw [ha5Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.1 hLiveM
        exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hm2 (by rw [hLiveM.2.1]; decide), hLiveM, Nat.le_refl _⟩)
      (fun mKey m1 hm1 hMC => by
        by_cases hd : DirtyKeys mKey
        · rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPre] at hm1; cases hm1
            rcases hMC with hL | hC
            · exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
            · exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
          · rw [hfPre] at hm1; cases hm1
            rcases hMC with hL | hC
            · exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
            · exact absurd hC.2.2 (by rw [hfLive.2.2]; decide)
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz m1 hm1)).2.1
            · exact ⟨a3Post, ha3Post, Or.inr (ha3PostCl m1 hm1 hC)⟩
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz m1 hm1)).2.1
            · exact ⟨a5Post, ha5Post, Or.inr (ha5PostCl m1 hm1 hC)⟩
        · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd hm1, hMC⟩))
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hL => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdLive.2.1]; exact Nat.lt_trans hi (by decide)) (Or.inl (Nat.lt_trans hi (by decide)))⟩
      · rw [h, hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).1
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 _ hd h1 _ hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hfLive.2.2]; decide)
      · exact ⟨a3Post, ha3Post, ha3PostCl a1 h1 hC⟩
      · exact ⟨a5Post, ha5Post, ha5PostCl a1 h1 hC⟩)
    -- 7. pflOwnerGated (`owner = k2 ∈ signers` → vacuous at `k1`!)
    (fun pKey a1 hd h1 hL hNotSig => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd (hFPreOwnEq ▸ hK2Sig) hNotSig
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.2
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.2)
    -- 9. insNavMonotone
    (fun mKey a1 _ hd _ _ h1 _ hL _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 11. mktAdlProRataPres
    (fun mKey _ a2 hd _ h2 _ _ _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hfPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hfPostLive.2.1]; decide)
      · rw [ha3Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha5PostSz).2.1)
    -- 12. mktValueConserved
    (fun mKey a1 _ hd h1 _ hL _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, hDex1, hOwn1⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1
        refine ⟨.withdraw amt.toNat, by rw [← hOwn1, hFPreOwnEq]; exact hK2Sig, hAmtPos,
          fPre, fPost, hfPre, hfPost, hfLive, hfPostLive,
          hfPostDexEq.trans hDex1, hfPostOwnEq.trans hOwn1, ?_, hfPostLockEq, hfPostLegsEq⟩
        rw [hfPostCap, hRemEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hAmtLeFC)]; omega
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdLive.2.1]; decide)
      · rw [hfPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hfLive.2.1]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre3Sz a1 h1)).2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre5Sz a1 h1)).2.1)
    -- 15. noNoneToLiveMkt
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hfPre] at hNone; cases hNone
      · rw [ha3Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha3PostSz).2.1
      · rw [ha5Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha5PostSz).2.1)
  exact ⟨hRes.1, hRes.2⟩

/-! #### 4.0c Shared Market Preservation Helper (for Insurance-Only Writes in Ops 8 & 9) -/

private theorem mkt_ins_only_preserves
    (progId : Pubkey) {mPre mPost : ChainAcct} (mKey : Pubkey)
    (hmLive : isLiveMktAcct progId mPre)
    (hOwn : mPost.owner = mPre.owner) (hSz : mPost.data.size = mPre.data.size)
    (hByteEq : ∀ i : Nat, i < 368 →
      (i < 184 ∨ (192 ≤ i ∧ i < 200) ∨ 208 ≤ i) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i) :
    isLiveMktAcct progId mPost ∧
    acctMktDex mPost = acctMktDex mPre ∧
    acctMktRewardBps mPost = acctMktRewardBps mPre ∧
    acctMktDeficitMode mPost = acctMktDeficitMode mPre ∧
    (∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i) ∧
    (ChainMktNoBankruptcyNoAdl progId mPre → ChainMktNoBankruptcyNoAdl progId mPost) ∧
    (ChainMktAdlProRataInv progId mPre → ChainMktAdlProRataInv progId mPost) ∧
    (MktValueEvent.zero mKey).valid mPre mPost := by
  have hmLive2 : isLiveMktAcct progId mPost := by
    refine ⟨hOwn.trans hmLive.1, hSz.trans hmLive.2.1, ?_⟩
    rw [← hmLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun j hj => hByteEq (0 + j) (by omega) (Or.inl (by omega))
  have hU64 : ∀ off : Nat, off + 8 ≤ 368 → (off + 8 ≤ 184 ∨ (192 ≤ off ∧ off + 8 ≤ 200) ∨ 208 ≤ off) →
      byteArrayReadU64 mPost.data off = byteArrayReadU64 mPre.data off := fun off hfit hout =>
    Spec.byteArrayReadU64_eq_of_bytes fun j hj => hByteEq (off + j) (by omega) (by omega)
  have hDex : acctMktDex mPost = acctMktDex mPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun j hj => hByteEq (MktOff.dex.toNat + j)
      (by have : MktOff.dex.toNat = 16 := rfl; omega) (Or.inl (by have : MktOff.dex.toNat = 16 := rfl; omega))
  have hRew : acctMktRewardBps mPost = acctMktRewardBps mPre :=
    hU64 MktOff.rewardBps.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre :=
    hByteEq MktOff.deficitMode.toNat (by decide) (Or.inl (by decide))
  have hRP : acctMktRealizedPool mPost = acctMktRealizedPool mPre :=
    hU64 MktOff.realizedPool.toNat (by decide) (Or.inl (by decide))
  have hPP : acctMktTotalPosPnl mPost = acctMktTotalPosPnl mPre :=
    hU64 MktOff.totalPosPnl.toNat (by decide) (Or.inr (Or.inl (by decide)))
  have hOiL : acctMktOiLong mPost = acctMktOiLong mPre :=
    hU64 MktOff.oiLong.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hOiS : acctMktOiShort mPost = acctMktOiShort mPre :=
    hU64 MktOff.oiShort.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hRBL : acctMktRawBasisLong mPost = acctMktRawBasisLong mPre :=
    hU64 MktOff.rawBasisLong.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hRBS : acctMktRawBasisShort mPost = acctMktRawBasisShort mPre :=
    hU64 MktOff.rawBasisShort.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hAdlL : acctMktAdlLong mPost = acctMktAdlLong mPre :=
    hU64 MktOff.adlLong.toNat (by decide) (Or.inr (Or.inr (by decide)))
  have hAdlS : acctMktAdlShort mPost = acctMktAdlShort mPre :=
    hU64 MktOff.adlShort.toNat (by decide) (Or.inr (Or.inr (by decide)))
  refine ⟨hmLive2, hDex, hRew, hDef, ?_, ?_, ?_, ?_⟩
  · intro i hi
    unfold MktBirthFrozenOff at hi
    exact hByteEq i (by omega) (by omega)
  · intro hPre _
    have hp := hPre hmLive
    rw [hDef, hOiL, hOiS, hRBL, hRBS, hAdlL, hAdlS]; exact hp
  · intro hPre _
    have hp := hPre hmLive
    rw [hOiL, hOiS, hRBL, hRBS, hAdlL, hAdlS]; exact hp
  · unfold MktValueEvent.valid MktValueEvent.zero
    dsimp only; rw [hRP, hPP]
    constructor
    · intro h; cases h
    · omega

/-! #### 4.3 `Op 8: DepositInsurance` (`Program.handleDepositInsurance`) -/

private theorem op8_branch_donate
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h3 : 3 < metas.length)
    (h4 : 4 < metas.length) (h6 : 6 < metas.length) (h7 : 7 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false)
    {dPre mPre : ChainAcct}
    (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hW0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hK3Sig : (metas[3]'h3).key ∈ signers)
    (hTokKey : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId)
    (hVaultKeyEq : (metas[6]'h6).key = acctDexVaultPda dPre)
    (hNe46K : (metas[4]'h4).key ≠ (metas[6]'h6).key)
    (amt : UInt64) (dec : UInt8)
    (hBranch : (do
      CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) amt dec
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance amt
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalInsurance amt
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance amt)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k3 := (metas[3]'h3).key
  let k4 := (metas[4]'h4).key; let k6 := (metas[6]'h6).key; let k7 := (metas[7]'h7).key
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP3Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 3).toNat := hI3.1
  have hP4Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 4).toNat := hI4.1
  have hP6Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 6).toNat := hI6.1
  have hP7Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 7).toNat := hI7.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hP4Hi : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 < 2 ^ 64 := hI4.2.1
  have hP6Hi : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 < 2 ^ 64 := hI6.2.1
  have hP7Hi : (accPtr ACC_MEM_LO specs 7).toNat + 88 + (c.acctOrEmpty k7).data.size + 10240 < 2 ^ 64 := hI7.2.1
  have hDisj46 : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 6).toNat ∨
      (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 4).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h4 h6 (by omega) hnd4 hnd6
  have hDisj04 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 4).toNat ∨
      (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h4 (by omega) hnd0 hnd4
  have hDisj06 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 6).toNat ∨
      (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h6 (by omega) hnd0 hnd6
  have hDisj14 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 4).toNat ∨
      (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h4 (by omega) hnd1 hnd4
  have hDisj16 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 6).toNat ∨
      (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h6 (by omega) hnd1 hnd6
  have hDisj01 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
  -- Step 1: SPL `tokenTransferChecked` (`lpTok(4) → vaultPda(6)`, auth `lp(3)`)
  rcases (bind_ok_iff _ _ _ _ _).mp hBranch with ⟨⟨⟩, s1, hCpi, hRest⟩
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hNe46Key : accKey sPre (accPtr ACC_MEM_LO specs 4) ≠ accKey sPre (accPtr ACC_MEM_LO specs 6) := by
    change readPubkey sPre _ ≠ readPubkey sPre _; rw [hI4.2.2.2.1, hI6.2.2.2.1]; exact hNe46K
  have hCpiSpec := cpi_tokenTransferChecked_ok _ _ _ _ _ amt dec sPre s1
    (by rw [hSpPre]; decide) (by rw [hSpPre]; exact Nat.le_refl _) rfl hTokKey hNe46Key
    ⟨hP4Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP6Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP7Lo, by omega⟩ ⟨hP3Lo, by omega⟩
    (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; rcases hDisj46 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    hCpi
  rcases hCpiSpec with ⟨_, _, _, _, _, _, hDL4, hDL6, hWrt4, hWrt6, _, _, _, hDstNoOv, _, hDstAmt1, hCpiFrame, hCpiDel0⟩
  have hSz4 : (c.acctOrEmpty k4).data.size = 165 := spl_slot_size_eq hB h4 hnd4 hDL4
  have hSz6 : (c.acctOrEmpty k6).data.size = 165 := spl_slot_size_eq hB h6 hnd6 hDL6
  -- Step 2: 3 `addU64At` writes (`dex.vaultBalance`, `dex.totalInsurance`, `mkt.insurance`)
  rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, s2, hA1, hRest⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hRest with ⟨⟨⟩, s3, hA2, hA3⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA1 with ⟨hVNoOv, hs2Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA2 with ⟨hINoOv, hs3Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA3 with ⟨hMNoOv, hsPostEq⟩
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1])
  have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmLive.2.1])
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTI := hdV.off_noWrap (off := DexOff.totalInsurance) (w := 8) (by decide) (by decide)
  have hOffMI := hmV.off_noWrap (off := MktOff.insurance) (w := 8) (by decide) (by decide)
  have hD0Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
  have hD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
  have h4_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD4]; rfl
  have h6_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD6]; rfl
  have h4L : (accPtr ACC_MEM_LO specs 4 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h6L : (accPtr ACC_MEM_LO specs 6 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hCpiNot0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x → s1.mem x = sPre.mem x := fun x hx =>
    hCpiFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h4_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj04 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h6_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj06 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj04 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj06 with h | h <;> omega)
  have hCpiNot1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x → s1.mem x = sPre.mem x := fun x hx =>
    hCpiFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h4_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj14 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h6_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj16 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj14 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj16 with h | h <;> omega)
  have hWriteFrame : ∀ x : UInt64,
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      sPost.mem x = s1.mem x := fun x h1' h2' h3' => by
    rw [hsPostEq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 h3',
        hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 h2',
        hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 h1']
  -- Exact readback of the 3 added fields
  have hVB_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultBalance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffVB.2.1 fun x hx =>
      hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)).trans hPre
  have hTI_s2 : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.totalInsurance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffTI.2.1 fun x hx => by
      rw [hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffVB.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]
      exact hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTI.1, hD0Nat] at hx; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)).trans hPre
  have hMI_s3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.insurance.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMI.2.1 fun x hx => by
      have hx1 : inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffMI.1, hD1Nat] at hx; have : MktOff.insurance.toNat = 184 := rfl; omega
      rw [hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx1; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rcases hDisj01 with h | h <;> omega),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx1; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)]
      exact hCpiNot1 x hx1).trans hPre
  rw [hVB_s1] at hVNoOv hs2Eq; rw [hTI_s2] at hINoOv hs3Eq; rw [hMI_s3] at hMNoOv hsPostEq
  -- DirtyKeys and global frame
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k4 ∨ k = k6
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := by
    intro x hxLo hOut
    have hNot0 := hOut 0 h0 hnd0 (Or.inl rfl)
    have hNot1 := hOut 1 h1 hnd1 (Or.inr (Or.inl rfl))
    have hNot4 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty k4).data.size x := hOut 4 h4 hnd4 (Or.inr (Or.inr (Or.inl rfl)))
    have hNot6 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x := hOut 6 h6 hnd6 (Or.inr (Or.inr (Or.inr rfl)))
    rw [hWriteFrame x
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))]
    exact hCpiFrame x hxLo
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4_64] at h; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6_64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
  -- Readbacks for Dex (0), Mkt (1), SPL (4, 6)
  have hPost0Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNVB hNTI => by
    rw [hWriteFrame x hNVB hNTI (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj01 with h | h <;> omega)]
    exact hCpiNot0 x hx
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNMI => by
    rw [hWriteFrame x
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj01 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rcases hDisj01 with h | h <;> omega)
      hNMI]
    exact hCpiNot1 x hx
  have hOwn0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨dPost, hdPost, hdPostOwn, hdPostSz, _, hdPostB, _, _, hdPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hW0 hOwn0U hLen0U
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ (96 ≤ i ∧ i < 104) ∨ 112 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD0Nat, hOf]
    rw [hdPostB i hi, hPost0Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr0]; omega)
      (by unfold inSpan; rw [hOffVB.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      (by unfold inSpan; rw [hOffTI.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi); rw [hOr0] at hPreB; exact hPreB
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPostOwn.trans hdLive.1, hdPostSz.trans hdLive.2.1, ?_⟩
    rw [← hdLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hdByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hdPostVB : acctDexVaultBalance dPost = acctDexVaultBalance dPre + amt := by
    have hEq2 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) =
        s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) :=
      readU64_eq_of_mem_agree hOffVB.2.1 fun x hx => by
        have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
          unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega
        rw [hsPostEq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx0; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj01 with h | h <;> omega),
            hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffTI.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]
    exact (hdPost64 DexOff.vaultBalance.toNat (by rw [hdSz128]; decide)).trans
      (by rw [show UInt64.ofNat DexOff.vaultBalance.toNat = DexOff.vaultBalance from rfl, hEq2, hs2Eq, SvmState.readU64_writeU64_same])
  have hdPostTI : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre + amt := by
    have hEq3 : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) =
        s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) :=
      readU64_eq_of_mem_agree hOffTI.2.1 fun x hx => by
        have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
          unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTI.1, hD0Nat] at hx; have : DexOff.totalInsurance.toNat = 104 := rfl; omega
        rw [hsPostEq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSlotFull inSpanNat at hx0; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj01 with h | h <;> omega)]
    exact (hdPost64 DexOff.totalInsurance.toNat (by rw [hdSz128]; decide)).trans
      (by rw [show UInt64.ofNat DexOff.totalInsurance.toNat = DexOff.totalInsurance from rfl, hEq3, hs3Eq, SvmState.readU64_writeU64_same])
  have hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalCapital.toNat + i) (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) (Or.inr (Or.inl (by have : DexOff.totalCapital.toNat = 96 := rfl; omega)))
  have hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalResidual.toNat + i) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalResidual.toNat = 112 := rfl; omega)))
  have hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalRewards.toNat + i) (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega)))
  have hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.quoteMint.toNat + i) (by have : DexOff.quoteMint.toNat = 8 := rfl; omega) (Or.inl (by have : DexOff.quoteMint.toNat = 8 := rfl; omega))
  have hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.vaultPda.toNat + i) (by have : DexOff.vaultPda.toNat = 40 := rfl; omega) (Or.inl (by have : DexOff.vaultPda.toNat = 40 := rfl; omega))
  -- Market (slot 1) readback
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨mPost, hmPost, hmPostOwn, hmPostSz, _, hmPostB, _, _, hmPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hmByteEq : ∀ i : Nat, i < 368 → (i < 184 ∨ 192 ≤ i) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hmPostB i (by omega), hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffMI.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1, hmSz368]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have ⟨hmPostLive, hmPostDex, hmPostRew, hmPostDef, hmPostFrz, hmPostNoBk, hmPostAdl, hmPostVal⟩ :=
    mkt_ins_only_preserves df.percProgId k1 hmLive hmPostOwn hmPostSz
      (fun i hi ho => hmByteEq i hi (by omega))
  have hmPostIns : acctMktInsurance mPost = acctMktInsurance mPre + amt :=
    (hmPost64 MktOff.insurance.toNat (by rw [hmSz368]; decide)).trans
      (by rw [show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl, hsPostEq, SvmState.readU64_writeU64_same])
  have hmPostTotSh : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hmByteEq (MktOff.totalInsShares.toNat + i)
      (by have : MktOff.totalInsShares.toNat = 200 := rfl; omega) (Or.inr (by have : MktOff.totalInsShares.toNat = 200 := rfl; omega))
  -- SPL slots 4 (`src`) and 6 (`dst`)
  have hPost6Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 6 + ABI.accLamportsOffset) 8 x →
      sPost.mem x = sPre.mem x := fun x hx6 hND hNL => by
    rw [hWriteFrame x
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj06 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rcases hDisj06 with h | h <;> omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj16 with h | h <;> omega)]
    exact hCpiFrame x (by unfold inSlotFull inSpanNat at hx6; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj46 with h | h <;> omega)
      hND
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
      hNL
  have hNonP4 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h4 hnd4 hDL4 hWrt4 (fun x hx4 hNS hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 4) 165 x at hx4
      rw [hWriteFrame x
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj04 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rcases hDisj04 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj14 with h | h <;> omega)]
      exact hCpiFrame x (by unfold inSlotFull inSpanNat at hx4; omega) hNS
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
        hNL
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega))
  have hNonP6 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h6 hnd6 hDL6 hWrt6 (fun x hx6 hND hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6
      change ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) 65 x at hND
      exact hPost6Frame x hx6 (fun h => hND (by unfold inSpan at h ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega)) hNL)
  have hPost6Amt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [h6_64]; omega) fun x hx => by
      have hx6 : inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h6_64] at hx; rw [hSz6]; omega
      exact hWriteFrame x
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rcases hDisj06 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rcases hDisj06 with h | h <;> omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rcases hDisj16 with h | h <;> omega)]
    exact hDstAmt1
  rcases hNonP4 with ⟨hPre4Sz, a4Post, ha4Post, ha4PostSz, ha4PostCl⟩
  rcases hNonP6 with ⟨hPre6Sz, a6Post, ha6Post, ha6PostSz, ha6PostCl⟩
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      by_cases hDexEq : df.dexKey = k0
      · have hdAEq : dA = dPre := by rw [hDexEq] at hdA; rw [hdPre] at hdA; exact Option.some.inj hdA.symm
        subst dA
        have hVTok6 : df.vaultTokKey = k6 := by rw [hVT, ← hVP]; exact hVaultKeyEq.symm
        have hvPre6 : c.accts k6 = some vA := by rw [← hVTok6]; exact hvA
        have hPre6Rd := spl_slot_pre_reads (progId := df.percProgId) hB h6 hnd6 hvPre6 hvSpl
        obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
          spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h6 hnd6 hvPre6 hvSpl hWrt6
            (fun x hx6 hND hNL => by change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6; exact hPost6Frame x hx6 hND hNL)
            (by rw [hPost6Amt, hPre6Rd.2.1])
        have hVBAdd : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
          rw [hdPostVB, UInt64.toNat_add, Nat.mod_eq_of_lt hVNoOv]
        have hTIAdd : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat + amt.toNat := by
          rw [hdPostTI, UInt64.toNat_add, Nat.mod_eq_of_lt hINoOv]
        have hVAAdd : vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
          rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hPre6Rd.2.1]; exact hDstNoOv)]
        refine ⟨hVT, dPost, vPost, by rw [hDexEq]; exact hdPost, hdPostLive,
          hdPostQM.trans hQM, hdPostVP.trans hVP, ?_,
          by rw [hVTok6]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD, ?_⟩
        · unfold acctDexFourBuckets at h4B ⊢; rw [hdPostTC, hTIAdd, hdPostTR, hdPostTF, hVBAdd]; omega
        · rw [hVBAdd, hVAAdd]; omega
      · have hdNotDirty : ¬ DirtyKeys df.dexKey := by
          intro hd; rcases hd with h | h | h | h
          · exact hDexEq h
          · rw [h, hmPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hmSz368]; decide)
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre4Sz dA hdA)).1 hdALive
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre6Sz dA hdA)).1 hdALive
        have hdUnch := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotDirty hdA
        have hvNe4 : df.vaultTokKey ≠ k4 := by
          intro h4Eq
          have hvPre4 : c.accts k4 = some vA := by rw [← h4Eq]; exact hvA
          have hPre4Rd := spl_slot_pre_reads (progId := df.percProgId) hB h4 hnd4 hvPre4 hvSpl
          have hOwnEq := (hCpiDel0 (hPre4Rd.2.2.trans hvD)).1
          rw [hPre4Rd.1, hvO] at hOwnEq
          have hk3Eq : accKey sPre (accPtr ACC_MEM_LO specs 3) = k3 := hI3.2.2.2.1
          rw [hk3Eq] at hOwnEq
          exact hVaultNotSig (hOwnEq ▸ hK3Sig)
        by_cases hvEq6 : df.vaultTokKey = k6
        · have hvPre6 : c.accts k6 = some vA := by rw [← hvEq6]; exact hvA
          have hPre6Rd := spl_slot_pre_reads (progId := df.percProgId) hB h6 hnd6 hvPre6 hvSpl
          obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
            spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h6 hnd6 hvPre6 hvSpl hWrt6
              (fun x hx6 hND hNL => by change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6; exact hPost6Frame x hx6 hND hNL)
              (by rw [hPost6Amt, hPre6Rd.2.1])
          have hVAAdd : vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
            rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hPre6Rd.2.1]; exact hDstNoOv)]
          exact ⟨hVT, dA, vPost, hdUnch, hdALive, hQM, hVP, h4B,
            by rw [hvEq6]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD,
            by rw [hVAAdd]; omega⟩
        · have hvNotDirty : ¬ DirtyKeys df.vaultTokKey := by
            intro hd; rcases hd with h | h | h | h
            · rw [h, hdPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hdSz128]; decide)
            · rw [h, hmPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hmSz368]; decide)
            · exact hvNe4 h
            · exact hvEq6 h
          exact ⟨hVT, dA, vA, hdUnch, hdALive, hQM, hVP, h4B,
            commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotDirty hvA,
            hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd hRew h2 hL hDex => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPost] at h2; cases h2; rw [hmPostRew]; exact hRew k1 mPre hmPre hmLive (hmPostDex.symm.trans hDex)
      · rw [ha4Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 3. receiptsBoundedPres
    (receiptsBounded_pres_of_no_ins_change df
      (fun rKey r2 hr2 hLiveR => by
        have hnd : ¬ DirtyKeys rKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hmPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hmPostLive.2.1]; decide)
          · rw [ha4Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.2.2 hLiveR
          · rw [ha6Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.2.2 hLiveR
        exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide))
      (fun mKey m2 hm2 hLiveM => by
        by_cases hd : DirtyKeys mKey
        · rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPost] at hm2; cases hm2; exact absurd hLiveM.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hmPost] at hm2; cases hm2; exact ⟨mPre, hmPre, hmLive, by rw [hmPostTotSh]; exact Nat.le_refl _⟩
          · rw [ha4Post] at hm2; cases hm2; exact absurd hLiveM (not_live_of_size165 df.percProgId ha4PostSz).2.1
          · rw [ha6Post] at hm2; cases hm2; exact absurd hLiveM (not_live_of_size165 df.percProgId ha6PostSz).2.1
        · exact ⟨m2, commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd hm2 (by rw [hLiveM.2.1]; decide), hLiveM, Nat.le_refl _⟩)
      (fun mKey m1 hm1 hMC => by
        by_cases hd : DirtyKeys mKey
        · rcases hd with rfl | rfl | rfl | rfl
          · rw [hdPre] at hm1; cases hm1
            rcases hMC with hL | hC
            · exact absurd hL.2.1 (by rw [hdSz128]; decide)
            · exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
          · rw [hmPre] at hm1; cases hm1; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz m1 hm1)).2.1
            · exact ⟨a4Post, ha4Post, Or.inr (ha4PostCl m1 hm1 hC)⟩
          · rcases hMC with hL | hC
            · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz m1 hm1)).2.1
            · exact ⟨a6Post, ha6Post, Or.inr (ha6PostCl m1 hm1 hC)⟩
        · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hd hm1, hMC⟩))
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hL => by
      rcases hd with h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdSz128]; exact Nat.lt_trans hi (by decide)) (Or.inl (Nat.lt_trans hi (by decide)))⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).1
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 a2 hd h1 h2 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostFrz
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hmLive.2.2]; decide)
      · exact ⟨a4Post, ha4Post, ha4PostCl a1 h1 hC⟩
      · exact ⟨a6Post, ha6Post, ha6PostCl a1 h1 hC⟩)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.2
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.2)
    -- 9. insNavMonotone (`I2 = I1 + amt ≥ I1`, `S2 = S1` → `I1 * S1 ≤ I2 * S1`)
    (fun mKey a1 a2 hd _ _ h1 h2 hL _ _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
        rw [hmPostTotSh, hmPostIns, UInt64.toNat_add, Nat.mod_eq_of_lt hMNoOv]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey a1 a2 hd h1 h2 _ hNoBk _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostNoBk hNoBk hL2
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 11. mktAdlProRataPres
    (fun mKey a1 a2 hd h1 h2 _ _ hAdl hL2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostAdl hAdl hL2
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 12. mktValueConserved
    (fun mKey a1 a2 hd h1 h2 hL _ _ => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostVal
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hmSz368]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ h0 => hmPostDef.trans h0⟩
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 15. noNoneToLiveMkt
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hmPre] at hNone; cases hNone
      · rw [ha4Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.1)
  exact ⟨hRes.1, hRes.2⟩

/-- Receipt init / validation step inside `Op 8` (`donate == 0` branch), parameterized by continuation `K`. -/
private theorem op8_init_receipt_step
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    {rPre : ChainAcct} (hrPre : c.accts (metas[2]'h2).key = some rPre)
    (hrOwn : rPre.owner = df.percProgId) (hrSz : rPre.data.size = 88)
    (mid : UInt64) (K : PUnit → SolanaM Unit)
    (hStep : (if ((serializeTx c metas signers ix df.percProgId).readU32
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.magic) == 0) = true then do
        Program.zeroWordsLoop (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) 0 (InsOff.size >>> 3)
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.magic MAGIC_INSURANCE
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.marketId mid
        pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner)
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
        let __r ← pubkeyCopy (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market)
          (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
        K __r
      else do
        SolanaM.require ((← loadU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.owner) PErr.ownerMismatch
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.market) PErr.marketMismatch
        let __r ← SolanaM.require ((← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) InsOff.marketId) == mid) PErr.marketMismatch
        K __r)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    let sPre := serializeTx c metas signers ix df.percProgId
    let specs := txAccSpecs c metas signers
    let rData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
    ∃ sInit : SvmState, K () sInit = .ok () sPost ∧
    sInit.stackSp = sPre.stackSp ∧ sInit.cpiHandler = sPre.cpiHandler ∧
    sInit.callerProgramId = sPre.callerProgramId ∧ sInit.slot = sPre.slot ∧
    (∀ x : UInt64, ¬ inSpanNat rData 88 x → sInit.mem x = sPre.mem x) ∧
    sInit.readU32 (rData + InsOff.magic) = MAGIC_INSURANCE ∧
    readPubkey sInit (rData + InsOff.owner) = (metas[3]'h3).key ∧
    readPubkey sInit (rData + InsOff.market) = (metas[1]'h1).key ∧
    sInit.readU64 (rData + InsOff.shares) = (if acctMagic rPre = 0 then 0 else acctInsShares rPre) ∧
    ((acctMagic rPre = 0 ∧ ¬ isLiveInsAcct df.percProgId rPre ∧ ¬ isClosedAcct df.percProgId rPre) ∨
     (isLiveInsAcct df.percProgId rPre ∧ acctInsOwner rPre = (metas[3]'h3).key ∧ acctInsMarket rPre = (metas[1]'h1).key)) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key; let k3 := (metas[3]'h3).key
  let rData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
  have hOr2 : c.acctOrEmpty k2 = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hMagRd : sPre.readU32 (rData + InsOff.magic) = acctMagic rPre := by
    have h := serializeTx_slot_readU32 c metas signers ix df.percProgId hB h2 hnd2 0 (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at h; exact h
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hD2Nat : rData.toNat = (accPtr ACC_MEM_LO specs 2).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have hrV : SpanValid rData InsOff.size := slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; rfl)
  have hNW88 : rData.toNat + 88 ≤ 2 ^ 64 := by have := hrV.2; have : InsOff.size.toNat = 88 := rfl; omega
  have hDisj12 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 2).toNat ∨
      (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2
  have hDisj23 : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 3).toNat ∨
      (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 2).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 h3 (by omega) hnd2 hnd3
  by_cases hMag0 : ((serializeTx c metas signers ix df.percProgId).readU32
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.magic) == 0) = true
  · simp only [hMag0, ↓reduceIte] at hStep
    have hMagEq0 : acctMagic rPre = 0 := by rw [← hMagRd]; exact beq_iff_eq.mp hMag0
    rcases (bind_ok_iff _ _ _ _ _).mp hStep with ⟨⟨⟩, z1, hZ, hStep⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hStep with ⟨⟨⟩, z2, hW1, hStep⟩; rw [storeU32_ok_iff] at hW1
    rcases (bind_ok_iff _ _ _ _ _).mp hStep with ⟨⟨⟩, z3, hW2, hStep⟩; rw [storeU64_ok_iff] at hW2
    rcases (bind_ok_iff _ _ _ _ _).mp hStep with ⟨⟨⟩, z4, hP1, hStep⟩
    rcases (bind_ok_iff _ _ _ _ _).mp hStep with ⟨⟨⟩, sInit, hP2, hK⟩
    have h11 : (InsOff.size >>> 3).toNat = 11 := by decide
    have hZMeta := zeroWordsLoop_preserves_meta rData 0 (InsOff.size >>> 3) sPre z1 hZ
    have hZOut := zeroWordsLoop_writesWithin rData 0 (InsOff.size >>> 3)
      (by rw [u64_add_0]; omega) (by decide) sPre () z1 hZ
    have hZZero : ∀ x : UInt64, inSpanNat rData 88 x → z1.mem x = 0 := fun x hx =>
      zeroWordsLoop_zero_bytes rData 0 (InsOff.size >>> 3)
        (by rw [u64_add_0]; omega) (by decide) sPre z1 hZ x
        (by unfold inSpanNat at hx ⊢; rw [u64_add_0]; omega)
    have hOff16 := hrV.off_noWrap (off := InsOff.owner) (w := 32) (by decide) (by decide)
    have hOff48 := hrV.off_noWrap (off := InsOff.market) (w := 32) (by decide) (by decide)
    have hOff80 := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
    have hK3Ok : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)).toNat + 32 ≤ 2 ^ 64 := by
      rw [keyPtr_toNat_of_lt (by omega)]; omega
    have hK1Ok : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat + 32 ≤ 2 ^ 64 := by
      rw [keyPtr_toNat_of_lt (by omega)]; omega
    have hP1Spec := pubkeyCopy_ok_spec _ _ z3 z4 hOff16.2.1 hK3Ok hP1
    have hP2Spec := pubkeyCopy_ok_spec _ _ z4 sInit hOff48.2.1 hK1Ok hP2
    have hOutR : ∀ x : UInt64, ¬ inSpanNat rData 88 x → sInit.mem x = sPre.mem x := fun x hx => by
      have hxBound : x.toNat < rData.toNat ∨ rData.toNat + 88 ≤ x.toNat := by unfold inSpanNat at hx; omega
      rw [hP2Spec.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff48.1]; have : InsOff.market.toNat = 48 := rfl; omega),
          hP1Spec.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff16.1]; have : InsOff.owner.toNat = 16 := rfl; omega),
          w64_mem_out_off x hW2 hNW88 (by decide) hxBound,
          w32_mem_out_off x hW1 hNW88 (by decide) hxBound,
          hZOut x (by unfold inSpanNat at hx ⊢; rw [u64_add_0]; omega)]
    have hK3InZ3 : readPubkey z3 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = k3 := by
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) hK3Ok fun x hx => by
        have hNotIn : ¬ inSpanNat rData 88 x := by
          unfold inSpanNat at hx ⊢; rw [keyPtr_toNat_of_lt (by omega)] at hx; rw [hD2Nat, hOr2, hrSz] at *; rcases hDisj23 with h | h <;> omega
        have hxBound : x.toNat < rData.toNat ∨ rData.toNat + 88 ≤ x.toNat := by unfold inSpanNat at hNotIn; omega
        rw [w64_mem_out_off x hW2 hNW88 (by decide) hxBound, w32_mem_out_off x hW1 hNW88 (by decide) hxBound,
            hZOut x (by unfold inSpanNat at hNotIn ⊢; rw [u64_add_0]; omega)]]
      exact hI3.2.2.2.1
    have hK1InZ4 : readPubkey z4 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) = k1 := by
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) hK1Ok fun x hx => by
        have hNotIn : ¬ inSpanNat rData 88 x := by
          unfold inSpanNat at hx ⊢; rw [keyPtr_toNat_of_lt (by omega)] at hx; rw [hD2Nat, hOr2, hrSz] at *; rcases hDisj12 with h | h <;> omega
        have hxBound : x.toNat < rData.toNat ∨ rData.toNat + 88 ≤ x.toNat := by unfold inSpanNat at hNotIn; omega
        rw [hP1Spec.2.2.2.2.2.2 x (by unfold inSpanNat; rw [hOff16.1]; have : InsOff.owner.toNat = 16 := rfl; omega),
            w64_mem_out_off x hW2 hNW88 (by decide) hxBound, w32_mem_out_off x hW1 hNW88 (by decide) hxBound,
            hZOut x (by unfold inSpanNat at hNotIn ⊢; rw [u64_add_0]; omega)]]
      exact hI1.2.2.2.1
    have hDisjOwnK3 : spansDisjoint (rData + InsOff.owner) 32 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) 32 := by
      unfold spansDisjoint; rw [hOff16.1, keyPtr_toNat_of_lt (by omega), hD2Nat]; rw [hOr2, hrSz] at hDisj23
      have : (32 : UInt64).toNat = 32 := rfl; have : InsOff.owner.toNat = 16 := rfl; rcases hDisj23 with h | h <;> omega
    have hDisjMktK1 : spansDisjoint (rData + InsOff.market) 32 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) 32 := by
      unfold spansDisjoint; rw [hOff48.1, keyPtr_toNat_of_lt (by omega), hD2Nat]; rw [hOr2, hrSz] at hDisj12
      have : (32 : UInt64).toNat = 32 := rfl; have : InsOff.market.toNat = 48 := rfl; rcases hDisj12 with h | h <;> omega
    refine ⟨sInit, hK,
      by rw [hP2Spec.1, hP1Spec.1, (w64_meta hW2).1, (w32_meta hW1).1, hZMeta.1],
      by rw [hP2Spec.2.1, hP1Spec.2.1, (w64_meta hW2).2.1, (w32_meta hW1).2.1, hZMeta.2.1],
      by rw [hP2Spec.2.2.1, hP1Spec.2.2.1, (w64_meta hW2).2.2.1, (w32_meta hW1).2.2.1, hZMeta.2.2.1],
      by rw [hP2Spec.2.2.2.2.1, hP1Spec.2.2.2.2.1, (w64_meta hW2).2.2.2, (w32_meta hW1).2.2.2, hZMeta.2.2.2.2],
      hOutR, ?_, ?_, ?_, ?_, Or.inl ⟨hMagEq0,
        fun hL => by have := hL.2.2; rw [hMagEq0] at this; exact absurd this (by decide),
        fun hC => by have := hC.2.2; rw [hMagEq0] at this; exact absurd this (by decide)⟩⟩
    · have hOff0 := hrV.off_noWrap (off := InsOff.magic) (w := 4) (by decide) (by decide)
      rw [readU32_eq_of_mem_agree (s2 := z2) hOff0.2.1 fun x hx => by
        rw [hP2Spec.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hOff0.1] at hx; rw [hOff48.1]; have : InsOff.magic.toNat = 0 := rfl; have : InsOff.market.toNat = 48 := rfl; omega),
            hP1Spec.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hOff0.1] at hx; rw [hOff16.1]; have : InsOff.magic.toNat = 0 := rfl; have : InsOff.owner.toNat = 16 := rfl; omega),
            w64_mem_out x hW2 (by have h8 := hrV.off_noWrap (off := InsOff.marketId) (w := 8) (by decide) (by decide); exact h8.2.1)
              (by unfold inSpanNat at hx; rw [hOff0.1] at hx; have h8 := hrV.off_noWrap (off := InsOff.marketId) (w := 8) (by decide) (by decide); rw [h8.1]; have : InsOff.magic.toNat = 0 := rfl; have : InsOff.marketId.toNat = 8 := rfl; omega)]]
      rw [hW1, show InsOff.magic = 0 from rfl, u64_add_0, readU32_writeU32_same]
    · rw [readPubkey_eq_of_mem_agree (s2 := z4) hOff16.2.1 fun x hx =>
        hP2Spec.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hOff16.1] at hx; rw [hOff48.1]; have : InsOff.owner.toNat = 16 := rfl; have : InsOff.market.toNat = 48 := rfl; omega),
        hP1Spec.2.2.2.2.2.1 hDisjOwnK3, hK3InZ3]
    · rw [hP2Spec.2.2.2.2.2.1 hDisjMktK1, hK1InZ4]
    · simp only [hMagEq0, ↓reduceIte]
      apply readU64_zero_of_zero_bytes hOff80.2.1
      intro x hx
      rw [hP2Spec.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hOff80.1] at hx; rw [hOff48.1]; have : InsOff.shares.toNat = 80 := rfl; have : InsOff.market.toNat = 48 := rfl; omega),
          hP1Spec.2.2.2.2.2.2 x (by unfold inSpanNat at hx ⊢; rw [hOff80.1] at hx; rw [hOff16.1]; have : InsOff.shares.toNat = 80 := rfl; have : InsOff.owner.toNat = 16 := rfl; omega),
          w64_mem_out x hW2 (by have h8 := hrV.off_noWrap (off := InsOff.marketId) (w := 8) (by decide) (by decide); exact h8.2.1)
            (by unfold inSpanNat at hx; rw [hOff80.1] at hx; have h8 := hrV.off_noWrap (off := InsOff.marketId) (w := 8) (by decide) (by decide); rw [h8.1]; have : InsOff.shares.toNat = 80 := rfl; have : InsOff.marketId.toNat = 8 := rfl; omega),
          w32_mem_out x hW1 (by have h0' := hrV.off_noWrap (off := InsOff.magic) (w := 4) (by decide) (by decide); exact h0'.2.1)
            (by unfold inSpanNat at hx; rw [hOff80.1] at hx; have h0' := hrV.off_noWrap (off := InsOff.magic) (w := 4) (by decide) (by decide); rw [h0'.1]; have : InsOff.shares.toNat = 80 := rfl; have : InsOff.magic.toNat = 0 := rfl; omega)]
      exact hZZero x (by unfold inSpanNat at hx ⊢; rw [hOff80.1] at hx; have : InsOff.shares.toNat = 80 := rfl; omega)
  · simp only [hMag0, Bool.false_eq_true, ↓reduceIte] at hStep
    have hStep := bind_loadU32_ok hStep
    have ⟨hMagB, hStep⟩ := bind_require_ok hStep
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hStep with ⟨_, hOwnEqP, hStep⟩
    rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hStep with ⟨_, hMktEqP, hStep⟩
    have hStep := bind_loadU64_ok hStep
    have ⟨_, hK⟩ := bind_require_ok hStep
    have hMagEq : acctMagic rPre = MAGIC_INSURANCE := by rw [← hMagRd]; exact beq_iff_eq.mp hMagB
    have hMagNe0 : acctMagic rPre ≠ 0 := by rw [hMagEq]; decide
    have hOwnRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 InsOff.owner.toNat (by rw [hOr2, hrSz]; decide)
    have hMktRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 InsOff.market.toNat (by rw [hOr2, hrSz]; decide)
    have hShRd := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 InsOff.shares.toNat (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hOwnRd hMktRd hShRd
    have hOwnEq : acctInsOwner rPre = k3 := by
      have h1' := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEqP).1
      rw [hI3.2.2.2.1] at h1'; exact (h1'.trans hOwnRd).symm
    have hMktEq : acctInsMarket rPre = k1 := by
      have h1' := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hMktEqP).1
      rw [hI1.2.2.2.1] at h1'; exact (h1'.trans hMktRd).symm
    refine ⟨sPre, hK, rfl, rfl, rfl, rfl, fun _ _ => rfl, hMagRd.trans hMagEq,
      hOwnRd.trans hOwnEq, hMktRd.trans hMktEq,
      by simp only [hMagNe0, ↓reduceIte]; exact hShRd,
      Or.inr ⟨⟨hrOwn, hrSz, hMagEq⟩, hOwnEq, hMktEq⟩⟩

private theorem not_mem_erase_of_nodup [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, l.Nodup → a ∉ l.erase a
  | [], _ => List.not_mem_nil
  | x :: xs, hnd => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    unfold List.erase
    cases h : (x == a)
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Bool.false_ne_true (h.symm.trans (beq_self_eq_true _))
      · exact not_mem_erase_of_nodup hxs hmem
    · exact (beq_iff_eq.mp h) ▸ hx

private theorem op8_mint_build_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hB : AgaveTxBounds c metas signers ix)
    {k0 k1 k2 k3 k4 k6 : Pubkey}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (j : Nat) (hj : j < metas.length),
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ((metas[j]'hj).key = k0 ∨ (metas[j]'hj).key = k1 ∨ (metas[j]'hj).key = k2 ∨
         (metas[j]'hj).key = k4 ∨ (metas[j]'hj).key = k6) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {dPre mPre rPre dPost mPost rPost a4Post a6Post : ChainAcct}
    {amt minted totSh ins : UInt64}
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts k1 = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hrPre : c.accts k2 = some rPre) (hrSz88 : rPre.data.size = 88)
    (hK3Sig : k3 ∈ signers) (hVaultKeyEq : k6 = acctDexVaultPda dPre)
    (hTotShEq : totSh = acctMktTotalInsShares mPre) (hInsEq : ins = acctMktInsurance mPre)
    (hMintMath : 0 < totSh.toNat → 0 < ins.toNat ∧ minted.toNat = (amt.toNat * totSh.toNat) / ins.toNat)
    (hInitPreCase : (acctMagic rPre = 0 ∧ ¬ isLiveInsAcct df.percProgId rPre ∧ ¬ isClosedAcct df.percProgId rPre) ∨
      (isLiveInsAcct df.percProgId rPre ∧ acctInsOwner rPre = k3 ∧ acctInsMarket rPre = k1))
    (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost)
    (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ (96 ≤ i ∧ i < 104) ∨ 112 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i)
    (hdPostVB : acctDexVaultBalance dPost = acctDexVaultBalance dPre + amt)
    (hdPostTI : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre + amt)
    (hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre)
    (hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre)
    (hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre)
    (hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre)
    (hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre)
    (hVNoOv : (acctDexVaultBalance dPre).toNat + amt.toNat < 2 ^ 64)
    (hINoOv : (acctDexTotalInsurance dPre).toNat + amt.toNat < 2 ^ 64)
    (hmPost : (commitTx c metas signers sPost).accts k1 = some mPost)
    (hmPostLive : isLiveMktAcct df.percProgId mPost)
    (hmPostDex : acctMktDex mPost = acctMktDex mPre)
    (hmPostRew : acctMktRewardBps mPost = acctMktRewardBps mPre)
    (hmPostDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre)
    (hmPostFrz : ∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i)
    (hmPostNoBk : ChainMktNoBankruptcyNoAdl df.percProgId mPre → ChainMktNoBankruptcyNoAdl df.percProgId mPost)
    (hmPostAdl : ChainMktAdlProRataInv df.percProgId mPre → ChainMktAdlProRataInv df.percProgId mPost)
    (hmPostVal : (MktValueEvent.zero k1).valid mPre mPost)
    (hmPostIns : acctMktInsurance mPost = acctMktInsurance mPre + amt)
    (hMNoOv : (acctMktInsurance mPre).toNat + amt.toNat < 2 ^ 64)
    (hmPostTotSh : acctMktTotalInsShares mPost =
      (if (totSh == 0 && decide (ins > 0)) = true then totSh + ins else totSh) + minted)
    (hS2NoOv : (if (totSh == 0 && decide (ins > 0)) = true then totSh + ins else totSh).toNat + minted.toNat < 2 ^ 64)
    (hmPostTotShGe : (acctMktTotalInsShares mPre).toNat + minted.toNat ≤ (acctMktTotalInsShares mPost).toNat)
    (hrPost : (commitTx c metas signers sPost).accts k2 = some rPost)
    (hrPostLive : isLiveInsAcct df.percProgId rPost)
    (hrPostMkt : acctInsMarket rPost = k1)
    (hrPostSh : acctInsShares rPost = (if acctMagic rPre = 0 then 0 else acctInsShares rPre) + minted)
    (hRNoOv : (if acctMagic rPre = 0 then 0 else acctInsShares rPre).toNat + minted.toNat < 2 ^ 64)
    (hPre4Sz : ∀ a1, c.accts k4 = some a1 → a1.data.size = 165)
    (ha4Post : (commitTx c metas signers sPost).accts k4 = some a4Post)
    (ha4PostSz : a4Post.data.size = 165)
    (ha4PostCl : ∀ a1, c.accts k4 = some a1 → isClosedAcct df.percProgId a1 → isClosedAcct df.percProgId a4Post)
    (hPre6Sz : ∀ a1, c.accts k6 = some a1 → a1.data.size = 165)
    (ha6Post : (commitTx c metas signers sPost).accts k6 = some a6Post)
    (ha6PostSz : a6Post.data.size = 165)
    (ha6PostCl : ∀ a1, c.accts k6 = some a1 → isClosedAcct df.percProgId a1 → isClosedAcct df.percProgId a6Post)
    (hVaultNe4 : ∀ vA, c.accts k4 = some vA → vA.isInitSplTokenV1 →
      vA.splOwner = df.vaultPdaKey → vA.splDelegateOpt = 0 → False)
    (hPost6Token : ∀ vA, c.accts k6 = some vA → vA.isInitSplTokenV1 →
      ∃ vPost, (commitTx c metas signers sPost).accts k6 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4 ∨ k = k6
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      by_cases hDexEq : df.dexKey = k0
      · have hdAEq : dA = dPre := by rw [hDexEq] at hdA; rw [hdPre] at hdA; exact Option.some.inj hdA.symm
        subst dA
        have hVTok6 : df.vaultTokKey = k6 := by rw [hVT, ← hVP]; exact hVaultKeyEq.symm
        obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hVAAdd⟩ :=
          hPost6Token vA (by rw [← hVTok6]; exact hvA) hvSpl
        have hVBAdd : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat + amt.toNat := by
          rw [hdPostVB, UInt64.toNat_add, Nat.mod_eq_of_lt hVNoOv]
        have hTIAdd : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat + amt.toNat := by
          rw [hdPostTI, UInt64.toNat_add, Nat.mod_eq_of_lt hINoOv]
        refine ⟨hVT, dPost, vPost, by rw [hDexEq]; exact hdPost, hdPostLive,
          hdPostQM.trans hQM, hdPostVP.trans hVP, ?_,
          by rw [hVTok6]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD, ?_⟩
        · unfold acctDexFourBuckets at h4B ⊢; rw [hdPostTC, hTIAdd, hdPostTR, hdPostTF, hVBAdd]; omega
        · rw [hVBAdd, hVAAdd]; omega
      · have hdNotDirty : ¬ DirtyKeys df.dexKey := by
          intro hd; rcases hd with h | h | h | h | h
          · exact hDexEq h
          · rw [h, hmPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hmSz368]; decide)
          · rw [h, hrPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hrSz88]; decide)
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre4Sz dA hdA)).1 hdALive
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre6Sz dA hdA)).1 hdALive
        have hdUnch := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotDirty hdA
        have hvNe4 : df.vaultTokKey ≠ k4 := fun h4Eq =>
          hVaultNe4 vA (by rw [← h4Eq]; exact hvA) hvSpl hvO hvD
        by_cases hvEq6 : df.vaultTokKey = k6
        · obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hVAAdd⟩ :=
            hPost6Token vA (by rw [← hvEq6]; exact hvA) hvSpl
          exact ⟨hVT, dA, vPost, hdUnch, hdALive, hQM, hVP, h4B,
            by rw [hvEq6]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD,
            by rw [hVAAdd]; omega⟩
        · have hvNotDirty : ¬ DirtyKeys df.vaultTokKey := by
            intro hd; rcases hd with h | h | h | h | h
            · rw [h, hdPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hdSz128]; decide)
            · rw [h, hmPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hmSz368]; decide)
            · rw [h, hrPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hrSz88]; decide)
            · exact hvNe4 h
            · exact hvEq6 h
          exact ⟨hVT, dA, vA, hdUnch, hdALive, hQM, hVP, h4B,
            commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotDirty hvA,
            hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd hRew h2 hL hDex => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPost] at h2; cases h2; rw [hmPostRew]; exact hRew mKey mPre hmPre hmLive (hmPostDex.symm.trans hDex)
      · rw [hrPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 3. receiptsBoundedPres (minting `minted` on `k2` for market `k1`)
    (fun hRecPre mKey => by
      have hOtherInsPre : ∀ rKey r2, rKey ≠ k2 → (commitTx c metas signers sPost).accts rKey = some r2 →
          isLiveInsAcct df.percProgId r2 → c.accts rKey = some r2 := by
        intro rKey r2 hne2 hr2 hLiveR
        have hnd : ¬ DirtyKeys rKey := by
          intro hd; rcases hd with rfl | rfl | rfl | rfl | rfl
          · rw [hdPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hdPostLive.2.1]; decide)
          · rw [hmPost] at hr2; cases hr2; exact absurd hLiveR.2.1 (by rw [hmPostLive.2.1]; decide)
          · exact hne2 rfl
          · rw [ha4Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.2.2 hLiveR
          · rw [ha6Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.2.2 hLiveR
        exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide)
      constructor
      · intro rKey r2 hr2 hLiveR hMktEq hPos
        by_cases hrEq2 : rKey = k2
        · subst rKey; rw [hrPost] at hr2; cases hr2
          rw [hrPostMkt] at hMktEq; subst mKey
          exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
        · have hr1 := hOtherInsPre rKey r2 hrEq2 hr2 hLiveR
          obtain ⟨m1, hm1, hMC⟩ := (hRecPre mKey).1 rKey r2 hr1 hLiveR hMktEq hPos
          by_cases hdM : DirtyKeys mKey
          · rcases hdM with rfl | rfl | rfl | rfl | rfl
            · rw [hdPre] at hm1; cases hm1
              rcases hMC with hL | hC
              · exact absurd hL.2.1 (by rw [hdSz128]; decide)
              · exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
            · rw [hmPre] at hm1; cases hm1; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
            · rw [hrPre] at hm1; cases hm1
              rcases hMC with hL | hC
              · exact absurd hL.2.1 (by rw [hrSz88]; decide)
              · rcases hInitPreCase with ⟨_, _, hNCl⟩ | ⟨hRL, _, _⟩
                · exact absurd hC hNCl
                · exact absurd hC.2.2 (by rw [hRL.2.2]; decide)
            · rcases hMC with hL | hC
              · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz m1 hm1)).2.1
              · exact ⟨a4Post, ha4Post, Or.inr (ha4PostCl m1 hm1 hC)⟩
            · rcases hMC with hL | hC
              · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz m1 hm1)).2.1
              · exact ⟨a6Post, ha6Post, Or.inr (ha6PostCl m1 hm1 hC)⟩
          · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdM hm1, hMC⟩
      · intro rKeys m2 hNodup hm2 hLiveM2 hAll
        by_cases hmEq1 : mKey = k1
        · subst mKey; rw [hmPost] at hm2; cases hm2
          by_cases hk2In : k2 ∈ rKeys
          · have hErNodup : (rKeys.erase k2).Nodup := hNodup.erase k2
            have hK2NotEr : k2 ∉ rKeys.erase k2 := not_mem_erase_of_nodup hNodup
            have hErAllPre : ∀ rKey ∈ rKeys.erase k2, ∃ r1, c.accts rKey = some r1 ∧
                isLiveInsAcct df.percProgId r1 ∧ acctInsMarket r1 = k1 := by
              intro rKey hmem
              have hne2 : rKey ≠ k2 := fun h => hK2NotEr (h ▸ hmem)
              obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey (List.mem_of_mem_erase hmem)
              exact ⟨r2, hOtherInsPre rKey r2 hne2 hr2 hLR, hLR, hMk⟩
            have hErMapEq : (rKeys.erase k2).map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
                (rKeys.erase k2).map (fun k => (chainInsShares c k).toNat) := by
              apply List.map_congr_left; intro k hk
              have hne2 : k ≠ k2 := fun h => hK2NotEr (h ▸ hk)
              obtain ⟨r2, hr2, hLR, _⟩ := hAll k (List.mem_of_mem_erase hk)
              have hr1 := hOtherInsPre k r2 hne2 hr2 hLR
              unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
            have hSplit := listSum_map_erase_nodup (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) hNodup hk2In
            rw [hSplit, hErMapEq]
            have hk2PostSh : (chainInsShares (commitTx c metas signers sPost) k2).toNat =
                (if acctMagic rPre = 0 then 0 else (acctInsShares rPre).toNat) + minted.toNat := by
              unfold chainInsShares Chain.acctOrEmpty; rw [hrPost, hrPostSh, UInt64.toNat_add, Nat.mod_eq_of_lt hRNoOv]
              split <;> rfl
            rw [hk2PostSh]
            rcases hInitPreCase with ⟨hM0, _, _⟩ | ⟨hRL, _, hRMkt⟩
            · simp only [hM0, ↓reduceIte, Nat.zero_add]
              have hPreLe := (hRecPre k1).2 (rKeys.erase k2) mPre hErNodup hmPre hmLive hErAllPre
              omega
            · have hMNe0 : acctMagic rPre ≠ 0 := by rw [hRL.2.2]; decide
              simp only [hMNe0, ↓reduceIte]
              have hAllPre : ∀ rKey ∈ rKeys, ∃ r1, c.accts rKey = some r1 ∧
                  isLiveInsAcct df.percProgId r1 ∧ acctInsMarket r1 = k1 := by
                intro rKey hmem
                by_cases h2' : rKey = k2
                · subst rKey; exact ⟨rPre, hrPre, hRL, hRMkt⟩
                · obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
                  exact ⟨r2, hOtherInsPre rKey r2 h2' hr2 hLR, hLR, hMk⟩
              have hPreLe := (hRecPre k1).2 rKeys mPre hNodup hmPre hmLive hAllPre
              have hPreSplit := listSum_map_erase_nodup (fun k => (chainInsShares c k).toNat) hNodup hk2In
              have hk2PreSh : (chainInsShares c k2).toNat = (acctInsShares rPre).toNat := by
                unfold chainInsShares Chain.acctOrEmpty; rw [hrPre]
              rw [hPreSplit, hk2PreSh] at hPreLe; omega
          · have hMapEq : rKeys.map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
                rKeys.map (fun k => (chainInsShares c k).toNat) := by
              apply List.map_congr_left; intro k hk
              have hne2 : k ≠ k2 := fun h => hk2In (h ▸ hk)
              obtain ⟨r2, hr2, hLR, _⟩ := hAll k hk
              have hr1 := hOtherInsPre k r2 hne2 hr2 hLR
              unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
            rw [hMapEq]
            have hPreLe := (hRecPre k1).2 rKeys mPre hNodup hmPre hmLive fun rKey hmem => by
              have hne2 : rKey ≠ k2 := fun h => hk2In (h ▸ hmem)
              obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
              exact ⟨r2, hOtherInsPre rKey r2 hne2 hr2 hLR, hLR, hMk⟩
            omega
        · have hmNotDirty : ¬ DirtyKeys mKey := by
            intro hd; rcases hd with rfl | rfl | rfl | rfl | rfl
            · rw [hdPost] at hm2; cases hm2; exact absurd hLiveM2.2.1 (by rw [hdPostLive.2.1]; decide)
            · exact hmEq1 rfl
            · rw [hrPost] at hm2; cases hm2; exact absurd hLiveM2.2.1 (by rw [hrPostLive.2.1]; decide)
            · rw [ha4Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.1 hLiveM2
            · rw [ha6Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.1 hLiveM2
          have hm1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hmNotDirty hm2 (by rw [hLiveM2.2.1]; decide)
          have hNoK2 : ∀ rKey ∈ rKeys, rKey ≠ k2 := fun rKey hmem hEq2 => by
            subst rKey; obtain ⟨r2, hr2, _, hMk⟩ := hAll k2 hmem
            rw [hrPost] at hr2; cases hr2; rw [hrPostMkt] at hMk; exact hmEq1 hMk.symm
          have hMapEq : rKeys.map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
              rKeys.map (fun k => (chainInsShares c k).toNat) := by
            apply List.map_congr_left; intro k hk
            obtain ⟨r2, hr2, hLR, _⟩ := hAll k hk
            have hr1 := hOtherInsPre k r2 (hNoK2 k hk) hr2 hLR
            unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
          rw [hMapEq]
          exact (hRecPre mKey).2 rKeys m2 hNodup hm1 hLiveM2 fun rKey hmem => by
            obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
            exact ⟨r2, hOtherInsPre rKey r2 (hNoK2 rKey hmem) hr2 hLR, hLR, hMk⟩)
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hL => by
      rcases hd with h | h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdSz128]; exact Nat.lt_trans hi (by decide)) (Or.inl (Nat.lt_trans hi (by decide)))⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [h, hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).1
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 a2 hd h1 h2 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostFrz
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hmLive.2.2]; decide)
      · rw [hrPre] at h1; cases h1
        rcases hInitPreCase with ⟨_, _, hNCl⟩ | ⟨hRL, _, _⟩
        · exact absurd hC hNCl
        · exact absurd hC.2.2 (by rw [hRL.2.2]; decide)
      · exact ⟨a4Post, ha4Post, ha4PostCl a1 h1 hC⟩
      · exact ⟨a6Post, ha6Post, ha6PostCl a1 h1 hC⟩)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL hNotSig => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1
        rcases hInitPreCase with ⟨_, hNL, _⟩ | ⟨_, hROwn, _⟩
        · exact absurd hL hNL
        · exact absurd (hROwn ▸ hK3Sig) hNotSig
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.2
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.2)
    -- 9. insNavMonotone
    (fun mKey a1 a2 hd _ _ h1 h2 hL _ _ hPosS => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
        have hTotPos : 0 < totSh.toNat := by rw [hTotShEq]; exact hPosS
        have hTotNe0 : (totSh == 0) = false := beq_false_of_ne fun h0 => by
          have : totSh.toNat = 0 := by rw [h0]; rfl
          omega
        have ⟨hInsPos, hMintedEq⟩ := hMintMath hTotPos
        have hI2 : (acctMktInsurance mPost).toNat = ins.toNat + amt.toNat := by
          rw [hmPostIns, UInt64.toNat_add, Nat.mod_eq_of_lt hMNoOv, hInsEq]
        have hS2 : (acctMktTotalInsShares mPost).toNat = totSh.toNat + minted.toNat := by
          rw [hmPostTotSh, UInt64.toNat_add, Nat.mod_eq_of_lt hS2NoOv]
          simp only [hTotNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [← hInsEq, ← hTotShEq, hI2, hS2, hMintedEq]
        exact (T6.lp_mint_le_prorata amt.toNat totSh.toNat ins.toNat hInsPos).2
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey a1 a2 hd h1 h2 _ hNoBk _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostNoBk hNoBk hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 11. mktAdlProRataPres
    (fun mKey a1 a2 hd h1 h2 _ _ hAdl hL2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostAdl hAdl hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 12. mktValueConserved
    (fun mKey a1 a2 hd h1 h2 hL _ _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostVal
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ h0 => hmPostDef.trans h0⟩
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 15. noNoneToLiveMkt
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hmPre] at hNone; cases hNone
      · rw [hrPre] at hNone; cases hNone
      · rw [ha4Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.1)
  exact ⟨hRes.1, hRes.2⟩

private theorem op8_mint_post_writes
    (d0 d1 d2 : Ptr) (amt minted totSh ins : UInt64) (s1 sPost : SvmState)
    (hdV : SpanValid d0 DexOff.size) (hmV : SpanValid d1 MktOff.size) (hrV : SpanValid d2 InsOff.size)
    (hD0Lo : ACC_MEM_LO.toNat ≤ d0.toNat) (hD1Lo : ACC_MEM_LO.toNat ≤ d1.toNat)
    (hD01 : d0.toNat + 128 ≤ d1.toNat ∨ d1.toNat + 368 ≤ d0.toNat)
    (hD02 : d0.toNat + 128 ≤ d2.toNat ∨ d2.toNat + 88 ≤ d0.toNat)
    (hD12 : d1.toNat + 368 ≤ d2.toNat ∨ d2.toNat + 88 ≤ d1.toNat)
    (hRoom1 : StackRoom s1 41)
    (hExec : (do
      Program.addU64At d0 DexOff.vaultBalance amt
      Program.addU64At d0 DexOff.totalInsurance amt
      Program.addU64At d1 MktOff.insurance amt
      if totSh == 0 && ins > 0 then
        Program.addU64At d1 MktOff.totalInsShares ins
      Program.addU64At d1 MktOff.totalInsShares minted
      Program.addU64At d2 InsOff.shares minted
      let curSlot ← Program.getClockSlot
      let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
      storeU32 d2 InsOff.lastDepositBucket curBucket.toUInt32) s1 = .ok () sPost) :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (d0 + DexOff.vaultBalance) 8 x →
      ¬ inSpan (d0 + DexOff.totalInsurance) 8 x →
      ¬ inSpan (d1 + MktOff.insurance) 8 x →
      ¬ inSpan (d1 + MktOff.totalInsShares) 8 x →
      ¬ inSpan (d2 + InsOff.shares) 8 x →
      ¬ inSpan (d2 + InsOff.lastDepositBucket) 4 x →
      sPost.mem x = s1.mem x) ∧
    (sPost.readU64 (d0 + DexOff.vaultBalance) = s1.readU64 (d0 + DexOff.vaultBalance) + amt ∧
     (s1.readU64 (d0 + DexOff.vaultBalance)).toNat + amt.toNat < 2 ^ 64) ∧
    (sPost.readU64 (d0 + DexOff.totalInsurance) = s1.readU64 (d0 + DexOff.totalInsurance) + amt ∧
     (s1.readU64 (d0 + DexOff.totalInsurance)).toNat + amt.toNat < 2 ^ 64) ∧
    (sPost.readU64 (d1 + MktOff.insurance) = s1.readU64 (d1 + MktOff.insurance) + amt ∧
     (s1.readU64 (d1 + MktOff.insurance)).toNat + amt.toNat < 2 ^ 64) ∧
    (let v1 := s1.readU64 (d1 + MktOff.totalInsShares)
     let base := if (totSh == 0 && decide (ins > 0)) = true then v1 + ins else v1
     sPost.readU64 (d1 + MktOff.totalInsShares) = base + minted ∧
     base.toNat + minted.toNat < 2 ^ 64 ∧
     ((totSh == 0 && decide (ins > 0)) = true → v1.toNat + ins.toNat < 2 ^ 64)) ∧
    (sPost.readU64 (d2 + InsOff.shares) = s1.readU64 (d2 + InsOff.shares) + minted ∧
     (s1.readU64 (d2 + InsOff.shares)).toNat + minted.toNat < 2 ^ 64) := by
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTI := hdV.off_noWrap (off := DexOff.totalInsurance) (w := 8) (by decide) (by decide)
  have hOffMI := hmV.off_noWrap (off := MktOff.insurance) (w := 8) (by decide) (by decide)
  have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
  have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
  have hOffRB := hrV.off_noWrap (off := InsOff.lastDepositBucket) (w := 4) (by decide) (by decide)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hVB : DexOff.vaultBalance.toNat = 88 := rfl
  have hTI : DexOff.totalInsurance.toNat = 104 := rfl
  have hMI : MktOff.insurance.toNat = 184 := rfl
  have hMS : MktOff.totalInsShares.toNat = 200 := rfl
  have hRS : InsOff.shares.toNat = 80 := rfl
  have hRB : InsOff.lastDepositBucket.toNat = 4 := rfl
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨⟨⟩, s2, hA1, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨⟨⟩, s3, hA2, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨⟨⟩, s4, hA3, hExec⟩
  rcases do_if_jp_ok hExec with ⟨sSh1, hShOpt, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨⟨⟩, sSh2, hA5, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨⟨⟩, sR1, hA6, hExec⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hExec with ⟨curSlot, sCk, hCk, hBkt⟩
  rw [storeU32_ok_iff] at hBkt
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA1 with ⟨hVNoOv, hs2Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA2 with ⟨hINoOv, hs3Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA3 with ⟨hMNoOv, hs4Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA5 with ⟨hS2NoOv, hsSh2Eq⟩
  rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hA6 with ⟨hRNoOv, hsR1Eq⟩
  have hSh1Spec : sSh1.stackSp = s4.stackSp ∧
      (∀ x : UInt64, ¬ inSpan (d1 + MktOff.totalInsShares) 8 x → sSh1.mem x = s4.mem x) ∧
      sSh1.readU64 (d1 + MktOff.totalInsShares) =
        (if (totSh == 0 && decide (ins > 0)) = true then s4.readU64 (d1 + MktOff.totalInsShares) + ins
         else s4.readU64 (d1 + MktOff.totalInsShares)) ∧
      ((totSh == 0 && decide (ins > 0)) = true → (s4.readU64 (d1 + MktOff.totalInsShares)).toNat + ins.toNat < 2 ^ 64) := by
    rcases ite_pure_ok_iff.mp hShOpt with ⟨hCond, hAdd⟩ | ⟨hNCond, rfl⟩
    · rcases (prog_addU64At_ok_iff _ _ _ _ _).mp hAdd with ⟨hNoOv, hsSh1Eq⟩
      refine ⟨(w64_meta hsSh1Eq).1,
        fun x hx => by rw [hsSh1Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 hx],
        by simp only [hCond, ↓reduceIte]; rw [hsSh1Eq, SvmState.readU64_writeU64_same], fun _ => hNoOv⟩
    · refine ⟨rfl, fun _ _ => rfl, by simp only [hNCond, Bool.false_eq_true, ↓reduceIte], fun h => absurd h hNCond⟩
  rcases hSh1Spec with ⟨hSpSh1, hSh1Out, hSh1Val, hSh1NoOv⟩
  have hRoomR1 : StackRoom sR1 41 := by
    have hSpEq : sR1.stackSp = s1.stackSp := by
      rw [(w64_meta hsR1Eq).1, (w64_meta hsSh2Eq).1, hSpSh1, (w64_meta hs4Eq).1, (w64_meta hs3Eq).1, (w64_meta hs2Eq).1]
    exact ⟨by rw [hSpEq]; exact hRoom1.1, by rw [hSpEq]; exact hRoom1.2⟩
  have ⟨_, hAccCk, _⟩ := getClockSlot_step curSlot sR1 sCk hRoomR1 hCk
  -- Pre-read stability across prior writes
  have hTI_s2 : s2.readU64 (d0 + DexOff.totalInsurance) = s1.readU64 (d0 + DexOff.totalInsurance) :=
    readU64_eq_of_mem_agree hOffTI.2.1 fun x hx => by
      rw [hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffVB.1]; omega)]
  have hMI_s3 : s3.readU64 (d1 + MktOff.insurance) = s1.readU64 (d1 + MktOff.insurance) :=
    readU64_eq_of_mem_agree hOffMI.2.1 fun x hx => by
      rw [hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffTI.1]; rcases hD01 with h | h <;> omega),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffVB.1]; rcases hD01 with h | h <;> omega)]
  have hMS_s4 : s4.readU64 (d1 + MktOff.totalInsShares) = s1.readU64 (d1 + MktOff.totalInsShares) :=
    readU64_eq_of_mem_agree hOffMS.2.1 fun x hx => by
      rw [hs4Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffMI.1]; omega),
          hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffTI.1]; rcases hD01 with h | h <;> omega),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffVB.1]; rcases hD01 with h | h <;> omega)]
  have hRS_sSh2 : sSh2.readU64 (d2 + InsOff.shares) = s1.readU64 (d2 + InsOff.shares) :=
    readU64_eq_of_mem_agree hOffRS.2.1 fun x hx => by
      rw [hsSh2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffMS.1]; rcases hD12 with h | h <;> omega),
          hSh1Out x (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffMS.1]; rcases hD12 with h | h <;> omega),
          hs4Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffMI.1]; rcases hD12 with h | h <;> omega),
          hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffTI.1]; rcases hD02 with h | h <;> omega),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffVB.1]; rcases hD02 with h | h <;> omega)]
  rw [hTI_s2] at hINoOv hs3Eq; rw [hMI_s3] at hMNoOv hs4Eq
  rw [hMS_s4] at hSh1Val hSh1NoOv; rw [hSh1Val] at hS2NoOv hsSh2Eq; rw [hRS_sSh2] at hRNoOv hsR1Eq
  refine ⟨fun x hxLo h1' h2' h3' h4' h5' h6' => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 h6', hAccCk x (by omega),
          hsR1Eq, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 h5',
          hsSh2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 h4',
          hSh1Out x h4',
          hs4Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 h3',
          hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 h2',
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 h1'],
    ⟨?_, hVNoOv⟩, ⟨?_, hINoOv⟩, ⟨?_, hMNoOv⟩, ⟨?_, hS2NoOv, hSh1NoOv⟩, ⟨?_, hRNoOv⟩⟩
  · rw [readU64_eq_of_mem_agree (s2 := s2) hOffVB.2.1 fun x hx => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffRB.1]; rcases hD02 with h | h <;> omega),
          hAccCk x (by unfold inSpanNat at hx; rw [hOffVB.1] at hx; omega),
          hsR1Eq, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffRS.1]; rcases hD02 with h | h <;> omega),
          hsSh2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffMS.1]; rcases hD01 with h | h <;> omega),
          hSh1Out x (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffMS.1]; rcases hD01 with h | h <;> omega),
          hs4Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffMI.1]; rcases hD01 with h | h <;> omega),
          hs3Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffTI.1]; omega)],
      hs2Eq, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := s3) hOffTI.2.1 fun x hx => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffRB.1]; rcases hD02 with h | h <;> omega),
          hAccCk x (by unfold inSpanNat at hx; rw [hOffTI.1] at hx; omega),
          hsR1Eq, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffRS.1]; rcases hD02 with h | h <;> omega),
          hsSh2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffMS.1]; rcases hD01 with h | h <;> omega),
          hSh1Out x (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffMS.1]; rcases hD01 with h | h <;> omega),
          hs4Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffMI.1]; rcases hD01 with h | h <;> omega)],
      hs3Eq, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := s4) hOffMI.2.1 fun x hx => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffRB.1]; rcases hD12 with h | h <;> omega),
          hAccCk x (by unfold inSpanNat at hx; rw [hOffMI.1] at hx; omega),
          hsR1Eq, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffRS.1]; rcases hD12 with h | h <;> omega),
          hsSh2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffMS.1]; omega),
          hSh1Out x (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffMS.1]; omega)],
      hs4Eq, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := sSh2) hOffMS.2.1 fun x hx => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffRB.1]; rcases hD12 with h | h <;> omega),
          hAccCk x (by unfold inSpanNat at hx; rw [hOffMS.1] at hx; omega),
          hsR1Eq, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffRS.1]; rcases hD12 with h | h <;> omega)],
      hsSh2Eq, SvmState.readU64_writeU64_same]
  · rw [readU64_eq_of_mem_agree (s2 := sR1) hOffRS.2.1 fun x hx => by
      rw [hBkt, mem_writeU32_outside _ _ x _ hOffRB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1] at hx; rw [hOffRB.1]; omega),
          hAccCk x (by unfold inSpanNat at hx; rw [hOffRS.1] at hx; omega)],
      hsR1Eq, SvmState.readU64_writeU64_same]

private theorem op8_branch_mint
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (h4 : 4 < metas.length) (h6 : 6 < metas.length) (h7 : 7 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd3 : ((txAccSpecs c metas signers)[3]'(by rw [txAccSpecs_length]; exact h3)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false)
    {dPre mPre : ChainAcct}
    (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hW0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hK3Sig : (metas[3]'h3).key ∈ signers)
    (hTokKey : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId)
    (hVaultKeyEq : (metas[6]'h6).key = acctDexVaultPda dPre)
    (hNe46K : (metas[4]'h4).key ≠ (metas[6]'h6).key)
    (amt : UInt64) (dec : UInt8)
    (hBranch : (do
      let totSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares
      let ins   ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance
      let nav   := ins
      Program.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      Program.requireWritable (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      Program.requireKeyEq (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2))
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size) Err.illegalOwner
      SolanaM.require ((← AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)) == InsOff.size) Err.invalidAccountData
      let rData := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2)
      let mid ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.marketId
      if (← loadU32 rData InsOff.magic) == 0 then
        Program.zeroWordsLoop rData 0 (InsOff.size >>> 3)
        storeU32 rData InsOff.magic MAGIC_INSURANCE
        storeU64 rData InsOff.marketId mid
        pubkeyCopy (rData + InsOff.owner)  (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3))
        pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1))
      else
        SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3)) (rData + InsOff.owner) PErr.ownerMismatch
        Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) (rData + InsOff.market) PErr.marketMismatch
        SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
      let minted ←
        if totSh == 0 then do
          SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams
          pure amt
        else do
          SolanaM.require (nav > 0) PErr.nonzeroState
          Math.mulDiv64 amt totSh nav
      SolanaM.require (minted > 0) PErr.invalidParams
      CPI.tokenTransferChecked (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3) amt dec
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance amt
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalInsurance amt
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance amt
      if totSh == 0 && nav > 0 then
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares nav
      Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.totalInsShares minted
      Program.addU64At rData InsOff.shares minted
      let curSlot ← Program.getClockSlot
      let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
      storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32)
      (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k4 := (metas[4]'h4).key; let k6 := (metas[6]'h6).key
  let k7 := (metas[7]'h7).key
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hBranch := bind_loadU64_ok hBranch
  have hBranch := bind_loadU64_ok hBranch
  let totSh := sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares)
  let ins   := sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance)
  have hTotShEq : totSh = acctMktTotalInsShares mPre := by
    have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.totalInsShares.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at h; exact h
  have hInsEq : ins = acctMktInsurance mPre := by
    have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.insurance.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at h; exact h
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hBranch with ⟨_, hNd2P, hBranch⟩
  have hnd2 : (specs[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false := by
    have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
    have hMk := ((prog_requireNonDup_ok_iff _ _ _).mp hNd2P).1
    have hSl := hv.slotsValid 2 (by rw [txAccSpecs_length]; exact h2)
    unfold ValidAccSlot at hSl
    cases hD : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup
    · rfl
    · simp only [hD, ↓reduceIte] at hSl
      exact absurd (hSl.1.symm.trans hMk) hSl.2
  rcases bind_pureM_ok (PureM.requireWritable _) hBranch with ⟨_, hWrt2, hBranch⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hBranch with ⟨_, hOwn2P, hBranch⟩
  rcases bind_pureM_ok (PureM.dataLen _) hBranch with ⟨rLen, hrLenP, hBranch⟩
  have ⟨hrLenB, hBranch⟩ := bind_require_ok hBranch
  have hBranch := bind_loadU64_ok hBranch
  have hBranch := bind_loadU32_ok hBranch
  -- Pre-tx `rPre` at slot 2 (`owner = progId`, `data.size = 88`)
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hW2 : metaIsWritable metas k2 = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff _ _ _).mp hWrt2).1
  have hrSzOr : (c.acctOrEmpty k2).data.size = 88 := by
    have hEq88 : rLen = 88 := beq_iff_eq.mp hrLenB
    have hDL : sPre.readU64 (accPtr ACC_MEM_LO specs 2 + ABI.accDataLenOffset) = 88 := by
      unfold AccountView.dataLen rawLoadU64 at hrLenP; cases hrLenP; exact hEq88
    have h1' : (UInt64.ofNat (c.acctOrEmpty (metas[2]'h2).key).data.size).toNat = 88 := by
      rw [← hI2.2.2.2.2.2.2.1, hDL]; rfl
    have hLt := hB.2.1 (metas[2]'h2) (List.getElem_mem h2)
    have hSRA : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
  obtain ⟨rPre, hrPre, hOr2⟩ := slot_exists_some_of_size_pos (c := c) (k := k2) (by rw [hrSzOr]; omega)
  have hrSz88 : rPre.data.size = 88 := by rw [← hOr2]; exact hrSzOr
  have hrOwn : rPre.owner = df.percProgId := by
    have h1' := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwn2P).1
    rw [hI2.2.2.2.2.1, hOr2] at h1'
    have hPid : readPubkey sPre (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) = df.percProgId :=
      serializeTx_progId_eq c metas signers ix df.percProgId hB
    exact h1'.trans hPid
  -- Step 1: Receipt init/check join point (`sPre → sInit`)
  rcases op8_init_receipt_step df c metas signers ix sPost hB h1 h2 h3 hnd1 hnd2 hnd3 hrPre hrOwn hrSz88 _ _ hBranch with
    ⟨sInit, hBranch, hInitSp, hInitCpi, hInitCaller, hInitSlot, hInitOut, hInitMag, hInitOwn, hInitMkt, hInitSh, hInitPreCase⟩
  -- Slot geometries & disjointness for 0, 1, 2, 3, 4, 6, 7
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP2Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := hI2.1
  have hP3Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 3).toNat := hI3.1
  have hP4Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 4).toNat := hI4.1
  have hP6Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 6).toNat := hI6.1
  have hP7Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 7).toNat := hI7.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hP3Hi : (accPtr ACC_MEM_LO specs 3).toNat + 88 + (c.acctOrEmpty k3).data.size + 10240 < 2 ^ 64 := hI3.2.1
  have hP4Hi : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 < 2 ^ 64 := hI4.2.1
  have hP6Hi : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 < 2 ^ 64 := hI6.2.1
  have hP7Hi : (accPtr ACC_MEM_LO specs 7).toNat + 88 + (c.acctOrEmpty k7).data.size + 10240 < 2 ^ 64 := hI7.2.1
  have hDisj01 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat ∨
      (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1
  have hDisj02 : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 2).toNat ∨
      (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 0).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h0 h2 (by omega) hnd0 hnd2
  have hDisj12 : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 2).toNat ∨
      (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 1).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2
  have hDisj46 : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 6).toNat ∨
      (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 4).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h4 h6 (by omega) hnd4 hnd6
  have hD0Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hD2Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 2) (by omega)
  have hD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
  have hD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
  have h4_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD4]; rfl
  have h6_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD6]; rfl
  have h4L : (accPtr ACC_MEM_LO specs 4 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h6L : (accPtr ACC_MEM_LO specs 6 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  -- Step 2: `minted` calculation (`sInit → sM`, stack-only)
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hRoomInit : StackRoom sInit 500 := ⟨by rw [hInitSp, hSpPre]; decide, by rw [hInitSp, hSpPre]; exact Nat.le_refl _⟩
  have hMintStep : ∃ (minted : UInt64) (sM : SvmState),
      AccMemUnchanged sInit sM ∧ StackStep sInit sM 8 ∧
      sM.cpiHandler = defaultCpiHandler ∧ sM.callerProgramId = sPre.callerProgramId ∧ sM.slot = sPre.slot ∧
      (0 < totSh.toNat → 0 < ins.toNat ∧ minted.toNat = (amt.toNat * totSh.toNat) / ins.toNat) ∧
      (do
        SolanaM.require (minted > 0) PErr.invalidParams
        CPI.tokenTransferChecked (accPtr ACC_MEM_LO specs 7) (accPtr ACC_MEM_LO specs 4)
          (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 3) amt dec
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalInsurance amt
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.insurance amt
        if totSh == 0 && ins > 0 then
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares ins
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares minted
        Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.shares minted
        let curSlot ← Program.getClockSlot
        let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
        storeU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.lastDepositBucket curBucket.toUInt32) sM = .ok () sPost := by
    dsimp only at hBranch
    split at hBranch
    · rename_i hT0
      have ⟨_, hBranch⟩ := bind_require_ok hBranch
      rcases (bind_ok_iff _ _ _ _ _).mp hBranch with ⟨m, sM, hP, hBranch⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨hMEq, hsM⟩; subst m; subst sM
      have hTotEq0 : totSh.toNat = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hT0)
      exact ⟨amt, sInit, AccMemUnchanged.refl sInit, StackStep.refl sInit 8, hInitCpi, hInitCaller, hInitSlot,
        fun hPos => absurd hPos (by omega), hBranch⟩
    · have ⟨hNavB, hBranch⟩ := bind_require_ok hBranch
      have hNavPos : 0 < ins.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNavB)
      rcases (bind_ok_iff _ _ _ _ _).mp hBranch with ⟨m, sM, hMd, hBranch⟩
      have ⟨_, hMNat, hSpM, _⟩ := Math.mulDiv64_ok_spec amt totSh ins m sInit sM (hRoomInit.mono (by omega)).1 hMd
      have hAccM := WritesWithin.mulDiv64_stack_frame amt totSh ins m sInit sM (hRoomInit.mono (by omega)).1 hRoomInit.2 hMd
      have hMetaM := mulDiv64_meta hMd
      exact ⟨m, sM, hAccM, StackStep.of_mulDiv (hRoomInit.mono (by omega)) hSpM,
        hMetaM.1.trans hInitCpi, hMetaM.2.1.trans hInitCaller, hMetaM.2.2.trans hInitSlot,
        fun _ => ⟨hNavPos, hMNat⟩, hBranch⟩
  rcases hMintStep with ⟨minted, sM, hAccM, hStM, hCpiM, _, _, hMintMath, hBranch⟩
  have ⟨_, hBranch⟩ := bind_require_ok hBranch
  have hRoomM : StackRoom sM 492 := hStM.room_after (need := 492) hRoomInit
  -- `sM` agrees with `sPre` on every slot other than slot 2's data!
  have hsMAgreeNot2 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) 88 x → sM.mem x = sPre.mem x := fun x hx hN2 =>
    (hAccM x (by omega)).trans (hInitOut x hN2)
  have hsMAgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 2 → ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sM.mem x = sPre.mem x := by
    intro j hj hndj hne2 x hxj
    have hIj := serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := hIj.1
    have hDj2 : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs j).toNat ∨
        (accPtr ACC_MEM_LO specs j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 2).toNat :=
      serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj
    exact hsMAgreeNot2 x (by unfold inSlotFull inSpanNat at hxj; omega)
      (by unfold inSpanNat; unfold inSlotFull inSpanNat at hxj; rw [hD2Nat]; rcases hDj2 with h | h <;> omega)
  -- Step 3: SPL `tokenTransferChecked` (`sM → s1`)
  rcases (bind_ok_iff _ _ _ _ _).mp hBranch with ⟨⟨⟩, s1, hCpi, hBranch⟩
  have hsMTok : accKey sM (accPtr ACC_MEM_LO specs 7) = splTokenProgId := by
    have hK7 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by omega)
    change readPubkey sM _ = splTokenProgId
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK7]; omega) fun x hx =>
      hsMAgreeSlot 7 h7 hnd7 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK7] at hx; omega)]
    exact hTokKey
  have hsMNe46 : accKey sM (accPtr ACC_MEM_LO specs 4) ≠ accKey sM (accPtr ACC_MEM_LO specs 6) := by
    have hK4 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
    have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    change readPubkey sM _ ≠ readPubkey sM _
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK4]; omega) fun x hx =>
          hsMAgreeSlot 4 h4 hnd4 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK4] at hx; omega),
        readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK6]; omega) fun x hx =>
          hsMAgreeSlot 6 h6 hnd6 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK6] at hx; omega),
        hI4.2.2.2.1, hI6.2.2.2.1]
    exact hNe46K
  have hCpiSpec := cpi_tokenTransferChecked_ok _ _ _ _ _ amt dec sM s1
    (by have := hRoomM.1; omega) hRoomM.2 hCpiM hsMTok hsMNe46
    ⟨hP4Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP6Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP7Lo, by omega⟩ ⟨hP3Lo, by omega⟩
    (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; rcases hDisj46 with h | h; exact Or.inl (by omega); exact Or.inr (by omega))
    hCpi
  rcases hCpiSpec with ⟨_, _, _, hStCpi, _, _, hDL4_M, hDL6_M, hWrt4_M, hWrt6_M, _, _, _, hDstNoOv_M, _, hDstAmt1, hCpiFrame, hCpiDel0⟩
  have hRoom1 : StackRoom s1 116 := hStCpi.room_after (need := 116) hRoomM
  -- Lift slot 4 & 6 pre-tx facts from sM to sPre
  have hDL4 : sPre.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 4) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL4_M]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hsMAgreeSlot 4 h4 hnd4 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hDL6 : sPre.readU64 (accPtr ACC_MEM_LO specs 6 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 6) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL6_M]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hsMAgreeSlot 6 h6 hnd6 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hSz4 : (c.acctOrEmpty k4).data.size = 165 := spl_slot_size_eq hB h4 hnd4 hDL4
  have hSz6 : (c.acctOrEmpty k6).data.size = 165 := spl_slot_size_eq hB h6 hnd6 hDL6
  have hWrt4 : sPre.mem (accPtr ACC_MEM_LO specs 4 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hsMAgreeSlot 4 h4 hnd4 (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt4_M
  have hWrt6 : sPre.mem (accPtr ACC_MEM_LO specs 6 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hsMAgreeSlot 6 h6 hnd6 (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt6_M
  -- Step 4: Post-CPI state updates (`s1 → sPost`) via `op8_mint_post_writes`
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdLive.2.1])
  have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmLive.2.1])
  have hrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; rfl)
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTI := hdV.off_noWrap (off := DexOff.totalInsurance) (w := 8) (by decide) (by decide)
  have hOffMI := hmV.off_noWrap (off := MktOff.insurance) (w := 8) (by decide) (by decide)
  have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
  have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
  have hOffRB := hrV.off_noWrap (off := InsOff.lastDepositBucket) (w := 4) (by decide) (by decide)
  have hPostW := op8_mint_post_writes
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
    amt minted totSh ins s1 sPost hdV hmV hrV
    (by omega) (by omega)
    (by rw [hOr0, hdSz128, hOr1, hmSz368] at hDisj01; exact hDisj01.imp (fun h => by omega) (fun h => by omega))
    (by rw [hOr0, hdSz128, hOr2, hrSz88] at hDisj02; exact hDisj02.imp (fun h => by omega) (fun h => by omega))
    (by rw [hOr1, hmSz368, hOr2, hrSz88] at hDisj12; exact hDisj12.imp (fun h => by omega) (fun h => by omega))
    (hRoom1.mono (by omega)) hBranch
  rcases hPostW with ⟨hPostWriteFrame, ⟨hPostVB_s1, hVNoOv⟩, ⟨hPostTI_s1, hINoOv⟩,
    ⟨hPostMI_s1, hMNoOv⟩, ⟨hPostMS_s1, hS2NoOv, hSh1NoOv⟩, ⟨hPostRS_s1, hRNoOv⟩⟩
  -- Helper: CPI (`sM → s1`) did not touch any slot other than 4 and 6
  have hCpiNotSlot : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 4 → j ≠ 6 →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      s1.mem x = sM.mem x := by
    intro j hj hndj hne4 hne6 x hxj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1
    have hNot4 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty k4).data.size x :=
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h4 hj hne4.symm hnd4 hndj hxj
    have hNot6 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x :=
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h6 hj hne6.symm hnd6 hndj hxj
    exact hCpiFrame x (by unfold inSlotFull inSpanNat at hxj; omega)
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4_64] at h; rw [hSz4]; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6_64] at h; rw [hSz6]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4L] at h; rw [hSz4]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6L] at h; rw [hSz6]; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hCpiNot0 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x → s1.mem x = sPre.mem x := fun x hx =>
    (hCpiNotSlot 0 h0 hnd0 (by omega) (by omega) x hx).trans (hsMAgreeSlot 0 h0 hnd0 (by omega) x hx)
  have hCpiNot1 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x → s1.mem x = sPre.mem x := fun x hx =>
    (hCpiNotSlot 1 h1 hnd1 (by omega) (by omega) x hx).trans (hsMAgreeSlot 1 h1 hnd1 (by omega) x hx)
  have hCpiNot2 : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty k2).data.size x → s1.mem x = sInit.mem x := fun x hx =>
    (hCpiNotSlot 2 h2 hnd2 (by omega) (by omega) x hx).trans (hAccM x (by unfold inSlotFull inSpanNat at hx; omega))
  -- Exact readbacks at `s1`
  have hVB_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultBalance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffVB.2.1 fun x hx =>
      hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffVB.1, hD0Nat] at hx; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)).trans hPre
  have hTI_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.totalInsurance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffTI.2.1 fun x hx =>
      hCpiNot0 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffTI.1, hD0Nat] at hx; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)).trans hPre
  have hMI_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.insurance.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMI.2.1 fun x hx =>
      hCpiNot1 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffMI.1, hD1Nat] at hx; have : MktOff.insurance.toNat = 184 := rfl; omega)).trans hPre
  have hMS_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) = totSh := by
    rw [hTotShEq]
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.totalInsShares.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMS.2.1 fun x hx =>
      hCpiNot1 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffMS.1, hD1Nat] at hx; have : MktOff.totalInsShares.toNat = 200 := rfl; omega)).trans hPre
  have hRS_s1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) =
      (if acctMagic rPre = 0 then 0 else acctInsShares rPre) := by
    rw [← hInitSh]
    exact readU64_eq_of_mem_agree hOffRS.2.1 fun x hx =>
      hCpiNot2 x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOffRS.1, hD2Nat] at hx; have : InsOff.shares.toNat = 80 := rfl; omega)
  rw [hVB_s1] at hPostVB_s1 hVNoOv; rw [hTI_s1] at hPostTI_s1 hINoOv
  rw [hMI_s1] at hPostMI_s1 hMNoOv; rw [hMS_s1] at hPostMS_s1 hS2NoOv hSh1NoOv
  rw [hRS_s1] at hPostRS_s1 hRNoOv
  -- DirtyKeys and global frame
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4 ∨ k = k6
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := by
    intro x hxLo hOut
    have hNot0 := hOut 0 h0 hnd0 (Or.inl rfl)
    have hNot1 := hOut 1 h1 hnd1 (Or.inr (Or.inl rfl))
    have hNot2 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty k2).data.size x := hOut 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl)))
    have hNot4 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty k4).data.size x := hOut 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hNot6 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x := hOut 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [hPostWriteFrame x hxLo
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
      (fun h => hNot2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))]
    rw [hCpiFrame x hxLo
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4_64] at h; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6_64] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6L] at h; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hsMAgreeNot2 x hxLo (fun h => hNot2 (by unfold inSlotFull inSpanNat; unfold inSpanNat at h; rw [hD2Nat] at h; rw [hOr2, hrSz88]; omega))
  -- Readbacks for Dex (0), Mkt (1), InsReceipt (2), SPL (4, 6)
  have hPost0Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNVB hNTI => by
    have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hx
    have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h0 (by omega) hnd2 hnd0 hx
    rw [hPostWriteFrame x (by unfold inSlotFull inSpanNat at hx; omega) hNVB hNTI
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))]
    exact hCpiNot0 x hx
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNMI hNMS => by
    have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hx
    have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1 hx
    rw [hPostWriteFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      hNMI hNMS
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))]
    exact hCpiNot1 x hx
  have hPost2Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty k2).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.lastDepositBucket) 4 x →
      sPost.mem x = sInit.mem x := fun x hx hNRS hNRB => by
    have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h2 (by omega) hnd0 hnd2 hx
    have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2 hx
    rw [hPostWriteFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      hNRS hNRB]
    exact hCpiNot2 x hx
  -- Commit Dex (slot 0)
  have hOwn0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨dPost, hdPost, hdPostOwn, hdPostSz, _, hdPostB, _, _, hdPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hW0 hOwn0U hLen0U
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ (96 ≤ i ∧ i < 104) ∨ 112 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD0Nat, hOf]
    rw [hdPostB i hi, hPost0Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr0]; omega)
      (by unfold inSpan; rw [hOffVB.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      (by unfold inSpan; rw [hOffTI.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi); rw [hOr0] at hPreB; exact hPreB
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPostOwn.trans hdLive.1, hdPostSz.trans hdLive.2.1, ?_⟩
    rw [← hdLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hdByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hdPostVB : acctDexVaultBalance dPost = acctDexVaultBalance dPre + amt :=
    (hdPost64 DexOff.vaultBalance.toNat (by rw [hdSz128]; decide)).trans hPostVB_s1
  have hdPostTI : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre + amt :=
    (hdPost64 DexOff.totalInsurance.toNat (by rw [hdSz128]; decide)).trans hPostTI_s1
  have hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalCapital.toNat + i) (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) (Or.inr (Or.inl (by have : DexOff.totalCapital.toNat = 96 := rfl; omega)))
  have hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalResidual.toNat + i) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalResidual.toNat = 112 := rfl; omega)))
  have hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalRewards.toNat + i) (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega)))
  have hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.quoteMint.toNat + i) (by have : DexOff.quoteMint.toNat = 8 := rfl; omega) (Or.inl (by have : DexOff.quoteMint.toNat = 8 := rfl; omega))
  have hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.vaultPda.toNat + i) (by have : DexOff.vaultPda.toNat = 40 := rfl; omega) (Or.inl (by have : DexOff.vaultPda.toNat = 40 := rfl; omega))
  -- Commit Mkt (slot 1)
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨mPost, hmPost, hmPostOwn, hmPostSz, _, hmPostB, _, _, hmPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hmByteEq : ∀ i : Nat, i < 368 → (i < 184 ∨ (192 ≤ i ∧ i < 200) ∨ 208 ≤ i) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hmPostB i (by omega), hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffMI.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; omega)
      (by unfold inSpan; rw [hOffMS.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1, hmSz368]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have ⟨hmPostLive, hmPostDex, hmPostRew, hmPostDef, hmPostFrz, hmPostNoBk, hmPostAdl, hmPostVal⟩ :=
    mkt_ins_only_preserves df.percProgId k1 hmLive hmPostOwn hmPostSz hmByteEq
  have hmPostIns : acctMktInsurance mPost = acctMktInsurance mPre + amt :=
    (hmPost64 MktOff.insurance.toNat (by rw [hmSz368]; decide)).trans hPostMI_s1
  have hmPostTotSh : acctMktTotalInsShares mPost =
      (if (totSh == 0 && decide (ins > 0)) = true then totSh + ins else totSh) + minted :=
    (hmPost64 MktOff.totalInsShares.toNat (by rw [hmSz368]; decide)).trans hPostMS_s1
  have hmPostTotShGe : (acctMktTotalInsShares mPre).toNat + minted.toNat ≤ (acctMktTotalInsShares mPost).toNat := by
    rw [hmPostTotSh, UInt64.toNat_add, Nat.mod_eq_of_lt hS2NoOv, ← hTotShEq]
    split
    · next hC => rw [UInt64.toNat_add, Nat.mod_eq_of_lt (hSh1NoOv hC)]; omega
    · exact Nat.le_refl _
  -- Commit InsReceipt (slot 2)
  have hOwn2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    (hPost2Frame x (slot_owner_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRB.1, hD2Nat]; have : (4 : UInt64).toNat = 4 := rfl; have : InsOff.lastDepositBucket.toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)).trans
      (hInitOut x (by unfold inSpanNat at hx ⊢; rw [hD2Nat]; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega))
  have hLen2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    (hPost2Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRB.1, hD2Nat]; have : (4 : UInt64).toNat = 4 := rfl; have : InsOff.lastDepositBucket.toNat = 4 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)).trans
      (hInitOut x (by unfold inSpanNat at hx ⊢; rw [hD2Nat]; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega))
  obtain ⟨rPost, hrPost, hrPostOwn, hrPostSz, _, _, _, hrPost32, hrPost64, hrPostPk⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k2 rPre hB hrPre 2 h2 rfl hnd2 hW2 hOwn2U hLen2U
  have hrPostLive : isLiveInsAcct df.percProgId rPost := by
    refine ⟨hrPostOwn.trans hrOwn, hrPostSz.trans hrSz88, ?_⟩
    have hOff0 := hrV.off_noWrap (off := InsOff.magic) (w := 4) (by decide) (by decide)
    exact (hrPost32 0 (by rw [hrSz88]; decide)).trans (by
      rw [show (UInt64.ofNat 0 : UInt64) = InsOff.magic from rfl]
      rw [readU32_eq_of_mem_agree (s2 := sInit) hOff0.2.1 fun x hx =>
        hPost2Frame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOff0.1, hD2Nat] at hx; have : InsOff.magic.toNat = 0 := rfl; omega)
          (by unfold inSpan; unfold inSpanNat at hx; rw [hOff0.1] at hx; rw [hOffRS.1]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.magic.toNat = 0 := rfl; have : InsOff.shares.toNat = 80 := rfl; omega)
          (by unfold inSpan; unfold inSpanNat at hx; rw [hOff0.1] at hx; rw [hOffRB.1]; have : (4 : UInt64).toNat = 4 := rfl; have : InsOff.magic.toNat = 0 := rfl; have : InsOff.lastDepositBucket.toNat = 4 := rfl; omega)]
      exact hInitMag)
  have hrPostMkt : acctInsMarket rPost = k1 := by
    have hOff48 := hrV.off_noWrap (off := InsOff.market) (w := 32) (by decide) (by decide)
    exact (hrPostPk InsOff.market.toNat (by rw [hrSz88]; decide)).trans (by
      rw [show UInt64.ofNat InsOff.market.toNat = InsOff.market from rfl]
      rw [readPubkey_eq_of_mem_agree (s2 := sInit) hOff48.2.1 fun x hx =>
        hPost2Frame x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hOff48.1, hD2Nat] at hx; have : InsOff.market.toNat = 48 := rfl; omega)
          (by unfold inSpan; unfold inSpanNat at hx; rw [hOff48.1] at hx; rw [hOffRS.1]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.market.toNat = 48 := rfl; have : InsOff.shares.toNat = 80 := rfl; omega)
          (by unfold inSpan; unfold inSpanNat at hx; rw [hOff48.1] at hx; rw [hOffRB.1]; have : (4 : UInt64).toNat = 4 := rfl; have : InsOff.market.toNat = 48 := rfl; have : InsOff.lastDepositBucket.toNat = 4 := rfl; omega)]
      exact hInitMkt)
  have hrPostSh : acctInsShares rPost = (if acctMagic rPre = 0 then 0 else acctInsShares rPre) + minted :=
    (hrPost64 InsOff.shares.toNat (by rw [hrSz88]; decide)).trans hPostRS_s1
  -- SPL slots 4 (`src`) and 6 (`dst`) via `inSlotFull_disjoint_of_ne`
  have hPWNot012 : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = s1.mem x := by
    intro j hj hndj hne0 hne1 hne2 x hxj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1
    have hNot0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj hxj
    have hNot1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj hxj
    have hNot2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj hxj
    exact hPostWriteFrame x (by unfold inSlotFull inSpanNat at hxj; omega)
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
      (fun h => hNot2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  have hPost6Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) 8 x →
      ¬ inSpan (accPtr ACC_MEM_LO specs 6 + ABI.accLamportsOffset) 8 x →
      sPost.mem x = sPre.mem x := fun x hx6 hND hNL => by
    rw [hPWNot012 6 h6 hnd6 (by omega) (by omega) (by omega) x (by rw [hSz6]; exact hx6)]
    rw [hCpiFrame x (by unfold inSlotFull inSpanNat at hx6; omega)
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj46 with h | h <;> omega)
      hND
      (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
      hNL]
    exact hsMAgreeSlot 6 h6 hnd6 (by omega) x (by rw [hSz6]; exact hx6)
  have hNonP4 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h4 hnd4 hDL4 hWrt4 (fun x hx4 hNS hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 4) 165 x at hx4
      rw [hPWNot012 4 h4 hnd4 (by omega) (by omega) (by omega) x (by rw [hSz4]; exact hx4)]
      rw [hCpiFrame x (by unfold inSlotFull inSpanNat at hx4; omega) hNS
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
        hNL
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)]
      exact hsMAgreeSlot 4 h4 hnd4 (by omega) x (by rw [hSz4]; exact hx4))
  have hNonP6 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h6 hnd6 hDL6 hWrt6 (fun x hx6 hND hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6
      change ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) 65 x at hND
      exact hPost6Frame x hx6 (fun h => hND (by unfold inSpan at h ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega)) hNL)
  have hAmt6_M : sM.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) :=
    readU64_eq_of_mem_agree (by rw [h6_64]; omega) fun x hx =>
      hsMAgreeSlot 6 h6 hnd6 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h6_64] at hx; rw [hSz6]; omega)
  have hPost6Amt : sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) =
      sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) + amt := by
    rw [readU64_eq_of_mem_agree (s2 := s1) (by rw [h6_64]; omega) fun x hx =>
      hPWNot012 6 h6 hnd6 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h6_64] at hx; rw [hSz6]; omega)]
    rw [hDstAmt1, hAmt6_M]
  rcases hNonP4 with ⟨hPre4Sz, a4Post, ha4Post, ha4PostSz, ha4PostCl⟩
  rcases hNonP6 with ⟨hPre6Sz, a6Post, ha6Post, ha6PostSz, ha6PostCl⟩
  have hVaultNe4 : ∀ vA, c.accts k4 = some vA → vA.isInitSplTokenV1 →
      vA.splOwner = df.vaultPdaKey → vA.splDelegateOpt = 0 → False := by
    intro vA hvPre4 hvSpl hvO hvD
    have hPre4Rd := spl_slot_pre_reads (progId := df.percProgId) hB h4 hnd4 hvPre4 hvSpl
    have hDel4_M : sM.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 72) = 0 := by
      have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 72).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 160 := by
        rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hD4]; rfl
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h72]; omega) fun x hx =>
        hsMAgreeSlot 4 h4 hnd4 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h72] at hx; rw [hSz4]; omega)]
      exact hPre4Rd.2.2.trans hvD
    have hOwnEq := (hCpiDel0 hDel4_M).1
    have hOwn4_M : readPubkey sM (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 32) = vA.splOwner := by
      have h32 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 32).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 120 := by
        rw [u64_add_toNat_noWrap (by have : (32 : UInt64).toNat = 32 := rfl; omega), hD4]; rfl
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [h32]; omega) fun x hx =>
        hsMAgreeSlot 4 h4 hnd4 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h32] at hx; rw [hSz4]; omega)]
      exact hPre4Rd.1
    have hk3M : accKey sM (accPtr ACC_MEM_LO specs 3) = k3 := by
      have hK3 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 3) (by omega)
      change readPubkey sM _ = k3
      rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK3]; omega) fun x hx =>
        hsMAgreeSlot 3 h3 hnd3 (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK3] at hx; omega)]
      exact hI3.2.2.2.1
    rw [hOwn4_M, hvO, hk3M] at hOwnEq
    exact hVaultNotSig (hOwnEq ▸ hK3Sig)
  have hPost6Token : ∀ vA, c.accts k6 = some vA → vA.isInitSplTokenV1 →
      ∃ vPost, (commitTx c metas signers sPost).accts k6 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat + amt.toNat := by
    intro vA hvPre6 hvSpl
    have hPre6Rd := spl_slot_pre_reads (progId := df.percProgId) hB h6 hnd6 hvPre6 hvSpl
    obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
      spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h6 hnd6 hvPre6 hvSpl hWrt6
        (fun x hx6 hND hNL => by change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6; exact hPost6Frame x hx6 hND hNL)
        (by rw [hPost6Amt, hPre6Rd.2.1])
    exact ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD,
      by rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hPre6Rd.2.1, ← hAmt6_M]; exact hDstNoOv_M)]⟩
  exact op8_mint_build_summary df c metas signers ix sPost hB hMem
    hdPre hdLive hmPre hmLive hrPre hrSz88 hK3Sig hVaultKeyEq hTotShEq hInsEq hMintMath hInitPreCase
    hdPost hdPostLive hdByteEq hdPostVB hdPostTI hdPostTC hdPostTR hdPostTF hdPostQM hdPostVP hVNoOv hINoOv
    hmPost hmPostLive hmPostDex hmPostRew hmPostDef hmPostFrz hmPostNoBk hmPostAdl hmPostVal hmPostIns hMNoOv
    hmPostTotSh hS2NoOv hmPostTotShGe hrPost hrPostLive hrPostMkt hrPostSh hRNoOv
    hPre4Sz ha4Post ha4PostSz ha4PostCl hPre6Sz ha6Post ha6PostSz ha6PostCl hVaultNe4 hPost6Token

theorem op8_depositInsurance_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (_tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleDepositInsurance at hCall
  rcases bind_pureM_ok (PureM.parse8 ACC_MEM_LO) hCall with
    ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ixSlice, pid⟩, hParse, hCall⟩
  rcases hv.parse8_ok hParse with
    ⟨_, hLen8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h2 : 2 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h3 : 3 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h4 : 4 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h5 : 5 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h6 : 6 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h7 : 7 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have hNdOf : ∀ {j : Nat} (hj : j < metas.length),
      Program.requireNonDup (accPtr ACC_MEM_LO specs j) sPre = .ok () sPre →
      (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false := by
    intro j hj hNd
    have hMk := ((prog_requireNonDup_ok_iff _ _ _).mp hNd).1
    have hSl := hv.slotsValid j (by rw [txAccSpecs_length]; exact hj)
    unfold ValidAccSlot at hSl
    cases hD : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup
    · rfl
    · simp only [hD, ↓reduceIte] at hSl
      exact absurd (hSl.1.symm.trans hMk) hSl.2
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd0P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd1P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd3P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd4P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd5P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd6P, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireNonDup _) hCall with ⟨_, hNd7P, hCall⟩
  have hnd0 := hNdOf h0 hNd0P; have hnd1 := hNdOf h1 hNd1P; have hnd3 := hNdOf h3 hNd3P
  have hnd4 := hNdOf h4 hNd4P; have hnd6 := hNdOf h6 hNd6P; have hnd7 := hNdOf h7 hNd7P
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.requireSigner _) hCall with ⟨_, hSig3, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt0, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hCall with ⟨_, hChkVM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe46, hCall⟩
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  -- Checked accounts & keys
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h1 hnd1 (by decide) hChk1
  have hdLive : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hmLive : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hW0 : metaIsWritable metas (metas[0]'h0).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 : metaIsWritable metas (metas[1]'h1).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hK3Sig : (metas[3]'h3).key ∈ signers :=
    hI3.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig3).1
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 7) = splTokenProgId :=
    ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.1
  have hVaultKeyEq : (metas[6]'h6).key = acctDexVaultPda dPre := by
    have hEq := ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.2.2.1
    change readPubkey _ _ = _ at hEq; rw [hI6.2.2.2.1] at hEq
    have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0
      DexOff.vaultPda.toNat (by rw [hOr0, hdLive.2.1]; decide)
    rw [hOr0] at hRd; exact hEq.trans hRd
  have hNe46K : (metas[4]'h4).key ≠ (metas[6]'h6).key := by
    have hNe := ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe46).1
    rw [hI4.2.2.2.1, hI6.2.2.2.1] at hNe; exact hNe
  -- Extract pure `donate` flag then dispatch to `op8_branch_donate` / `op8_branch_mint`
  let amt := sPre.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)
  have hDon : ∃ donate : UInt8,
      (do
        let dec ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.decimals
        if donate != 0 then
          CPI.tokenTransferChecked (accPtr ACC_MEM_LO specs 7) (accPtr ACC_MEM_LO specs 4)
            (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 3) amt dec
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalInsurance amt
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.insurance amt
        else
          let totSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares
          let ins   ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.insurance
          let nav   := ins
          Program.requireNonDup (accPtr ACC_MEM_LO specs 2)
          Program.requireWritable (accPtr ACC_MEM_LO specs 2)
          Program.requireKeyEq (AccountView.ownerPtr (accPtr ACC_MEM_LO specs 2))
            (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat ix.size) Err.illegalOwner
          SolanaM.require ((← AccountView.dataLen (accPtr ACC_MEM_LO specs 2)) == InsOff.size) Err.invalidAccountData
          let rData := AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)
          let mid ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.marketId
          if (← loadU32 rData InsOff.magic) == 0 then
            Program.zeroWordsLoop rData 0 (InsOff.size >>> 3)
            storeU32 rData InsOff.magic MAGIC_INSURANCE
            storeU64 rData InsOff.marketId mid
            pubkeyCopy (rData + InsOff.owner)  (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3))
            pubkeyCopy (rData + InsOff.market) (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1))
          else
            SolanaM.require ((← loadU32 rData InsOff.magic) == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) (rData + InsOff.owner) PErr.ownerMismatch
            Program.requireKeyEq (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) (rData + InsOff.market) PErr.marketMismatch
            SolanaM.require ((← loadU64 rData InsOff.marketId) == mid) PErr.marketMismatch
          let minted ←
            if totSh == 0 then do
              SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams
              pure amt
            else do
              SolanaM.require (nav > 0) PErr.nonzeroState
              Math.mulDiv64 amt totSh nav
          SolanaM.require (minted > 0) PErr.invalidParams
          CPI.tokenTransferChecked (accPtr ACC_MEM_LO specs 7) (accPtr ACC_MEM_LO specs 4)
            (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 3) amt dec
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance amt
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalInsurance amt
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.insurance amt
          if totSh == 0 && nav > 0 then
            Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares nav
          Program.addU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares minted
          Program.addU64At rData InsOff.shares minted
          let curSlot ← Program.getClockSlot
          let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
          storeU32 rData InsOff.lastDepositBucket curBucket.toUInt32) sPre = .ok () sPost := by
    by_cases hIx10 : UInt64.ofNat ix.size ≥ 10
    · simp only [hIx10, ↓reduceIte] at hCall
      have hCall := bind_loadU8_ok hCall; exact ⟨_, hCall⟩
    · simp only [hIx10, ↓reduceIte] at hCall
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨d, sD, hP, hCall⟩
      rw [pure_ok_iff] at hP; rcases hP with ⟨_, hsD⟩; subst sD; exact ⟨d, hCall⟩
  rcases hDon with ⟨donate, hCall⟩
  have hCall := bind_loadU8_ok hCall
  by_cases hD : (donate != 0) = true
  · simp only [hD, ↓reduceIte] at hCall
    exact op8_branch_donate df c metas signers ix sPost hVaultNotSig hB h0 h1 h3 h4 h6 h7
      hnd0 hnd1 hnd3 hnd4 hnd6 hnd7 hdPre hdLive hmPre hmLive hW0 hW1 hK3Sig hTokKey hVaultKeyEq hNe46K amt _ hCall
  · simp only [hD, Bool.false_eq_true, ↓reduceIte] at hCall
    exact op8_branch_mint df c metas signers ix sPost hVaultNotSig hB h0 h1 h2 h3 h4 h6 h7
      hnd0 hnd1 hnd3 hnd4 hnd6 hnd7 hdPre hdLive hmPre hmLive hW0 hW1 hK3Sig hTokKey hVaultKeyEq hNe46K amt _ hCall

/-! #### 4.4 `Op 9: WithdrawInsurance` (`Program.handleWithdrawInsurance`) -/

/-- Shared `ChainAllReceiptsBounded` preservation when burning `burnShares` from live receipt `k2`
    and its live market `k1` (handles both `payout = 0` and `payout > 0` branches of `Op 9`). -/
private theorem op9_receiptsBounded_burn
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (DirtyKeys : Pubkey → Prop)
    (hB : AgaveTxBounds c metas signers ix)
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (j : Nat) (hj : j < metas.length),
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        DirtyKeys (metas[j]'hj).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {k1 k2 : Pubkey} {mPre rPre mPost rPost : ChainAcct} {burnShares : UInt64}
    (hmPre : c.accts k1 = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hrPre : c.accts k2 = some rPre) (hrLive : isLiveInsAcct df.percProgId rPre)
    (hrMktPre : acctInsMarket rPre = k1)
    (hmPost : (commitTx c metas signers sPost).accts k1 = some mPost)
    (hmPostLive : isLiveMktAcct df.percProgId mPost)
    (hrPost : (commitTx c metas signers sPost).accts k2 = some rPost)
    (hrPostMkt : acctInsMarket rPost = k1)
    (hBurnLeCur : burnShares.toNat ≤ (acctInsShares rPre).toNat)
    (hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat)
    (hmPostTotSh : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnShares.toNat)
    (hrPostSh : (acctInsShares rPost).toNat = (acctInsShares rPre).toNat - burnShares.toNat)
    (hDirtyNotIns : ∀ rKey r2, DirtyKeys rKey → rKey ≠ k2 →
      (commitTx c metas signers sPost).accts rKey = some r2 → ¬ isLiveInsAcct df.percProgId r2)
    (hDirtyNotMkt : ∀ mKey m2, DirtyKeys mKey → mKey ≠ k1 →
      (commitTx c metas signers sPost).accts mKey = some m2 → ¬ isLiveMktAcct df.percProgId m2)
    (hDirtyMktOrClosed : ∀ mKey m1, DirtyKeys mKey → c.accts mKey = some m1 →
      (isLiveMktAcct df.percProgId m1 ∨ isClosedAcct df.percProgId m1) →
      ∃ m2, (commitTx c metas signers sPost).accts mKey = some m2 ∧
        (isLiveMktAcct df.percProgId m2 ∨ isClosedAcct df.percProgId m2)) :
    ChainAllReceiptsBounded df c → ChainAllReceiptsBounded df (commitTx c metas signers sPost) := by
  intro hRecPre mKey
  have hOtherInsPre : ∀ rKey r2, rKey ≠ k2 → (commitTx c metas signers sPost).accts rKey = some r2 →
      isLiveInsAcct df.percProgId r2 → c.accts rKey = some r2 := by
    intro rKey r2 hne2 hr2 hLiveR
    have hnd : ¬ DirtyKeys rKey := fun hd => hDirtyNotIns rKey r2 hd hne2 hr2 hLiveR
    exact commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hnd hr2 (by rw [hLiveR.2.1]; decide)
  constructor
  · intro rKey r2 hr2 hLiveR hMktEq hPos
    by_cases hrEq2 : rKey = k2
    · subst rKey; rw [hrPost] at hr2; cases hr2
      rw [hrPostMkt] at hMktEq; subst mKey
      exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
    · have hr1 := hOtherInsPre rKey r2 hrEq2 hr2 hLiveR
      obtain ⟨m1, hm1, hMC⟩ := (hRecPre mKey).1 rKey r2 hr1 hLiveR hMktEq hPos
      by_cases hdM : DirtyKeys mKey
      · exact hDirtyMktOrClosed mKey m1 hdM hm1 hMC
      · exact ⟨m1, commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdM hm1, hMC⟩
  · intro rKeys m2 hNodup hm2 hLiveM2 hAll
    by_cases hmEq1 : mKey = k1
    · subst mKey; rw [hmPost] at hm2; cases hm2
      by_cases hk2In : k2 ∈ rKeys
      · have hK2NotEr : k2 ∉ rKeys.erase k2 := not_mem_erase_of_nodup hNodup
        have hErMapEq : (rKeys.erase k2).map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
            (rKeys.erase k2).map (fun k => (chainInsShares c k).toNat) := by
          apply List.map_congr_left; intro k hk
          have hne2 : k ≠ k2 := fun h => hK2NotEr (h ▸ hk)
          obtain ⟨r2, hr2, hLR, _⟩ := hAll k (List.mem_of_mem_erase hk)
          have hr1 := hOtherInsPre k r2 hne2 hr2 hLR
          unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
        have hAllPre : ∀ rKey ∈ rKeys, ∃ r1, c.accts rKey = some r1 ∧
            isLiveInsAcct df.percProgId r1 ∧ acctInsMarket r1 = k1 := by
          intro rKey hmem
          by_cases h2' : rKey = k2
          · subst rKey; exact ⟨rPre, hrPre, hrLive, hrMktPre⟩
          · obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
            exact ⟨r2, hOtherInsPre rKey r2 h2' hr2 hLR, hLR, hMk⟩
        have hPreLe := (hRecPre k1).2 rKeys mPre hNodup hmPre hmLive hAllPre
        have hPostSplit := listSum_map_erase_nodup (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) hNodup hk2In
        have hPreSplit := listSum_map_erase_nodup (fun k => (chainInsShares c k).toNat) hNodup hk2In
        have hk2Post : (chainInsShares (commitTx c metas signers sPost) k2).toNat = (acctInsShares rPre).toNat - burnShares.toNat := by
          unfold chainInsShares Chain.acctOrEmpty; rw [hrPost, hrPostSh]
        have hk2Pre : (chainInsShares c k2).toNat = (acctInsShares rPre).toNat := by
          unfold chainInsShares Chain.acctOrEmpty; rw [hrPre]
        rw [hPostSplit, hErMapEq, hk2Post, hmPostTotSh]
        rw [hPreSplit, hk2Pre] at hPreLe; omega
      · have hMapEq : rKeys.map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
            rKeys.map (fun k => (chainInsShares c k).toNat) := by
          apply List.map_congr_left; intro k hk
          have hne2 : k ≠ k2 := fun h => hk2In (h ▸ hk)
          obtain ⟨r2, hr2, hLR, _⟩ := hAll k hk
          have hr1 := hOtherInsPre k r2 hne2 hr2 hLR
          unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
        have hConsNodup : (k2 :: rKeys).Nodup := List.nodup_cons.mpr ⟨hk2In, hNodup⟩
        have hConsAllPre : ∀ rKey ∈ k2 :: rKeys, ∃ r1, c.accts rKey = some r1 ∧
            isLiveInsAcct df.percProgId r1 ∧ acctInsMarket r1 = k1 := by
          intro rKey hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact ⟨rPre, hrPre, hrLive, hrMktPre⟩
          · have hne2 : rKey ≠ k2 := fun h => hk2In (h ▸ hmem)
            obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
            exact ⟨r2, hOtherInsPre rKey r2 hne2 hr2 hLR, hLR, hMk⟩
        have hPreLe := (hRecPre k1).2 (k2 :: rKeys) mPre hConsNodup hmPre hmLive hConsAllPre
        simp only [List.map_cons, listSum] at hPreLe
        have hk2Pre : (chainInsShares c k2).toNat = (acctInsShares rPre).toNat := by
          unfold chainInsShares Chain.acctOrEmpty; rw [hrPre]
        rw [hk2Pre] at hPreLe
        rw [hMapEq, hmPostTotSh]; omega
    · have hmNotDirty : ¬ DirtyKeys mKey := fun hd => hDirtyNotMkt mKey m2 hd hmEq1 hm2 hLiveM2
      have hm1 := commitTx_not_dirty_pos_size_pre c metas signers ix df.percProgId sPost DirtyKeys hB hMem hmNotDirty hm2 (by rw [hLiveM2.2.1]; decide)
      have hNoK2 : ∀ rKey ∈ rKeys, rKey ≠ k2 := fun rKey hmem hEq2 => by
        subst rKey; obtain ⟨r2, hr2, _, hMk⟩ := hAll k2 hmem
        rw [hrPost] at hr2; cases hr2; rw [hrPostMkt] at hMk; exact hmEq1 hMk.symm
      have hMapEq : rKeys.map (fun k => (chainInsShares (commitTx c metas signers sPost) k).toNat) =
          rKeys.map (fun k => (chainInsShares c k).toNat) := by
        apply List.map_congr_left; intro k hk
        obtain ⟨r2, hr2, hLR, _⟩ := hAll k hk
        have hr1 := hOtherInsPre k r2 (hNoK2 k hk) hr2 hLR
        unfold chainInsShares Chain.acctOrEmpty; rw [hr2, hr1]
      rw [hMapEq]
      exact (hRecPre mKey).2 rKeys m2 hNodup hm1 hLiveM2 fun rKey hmem => by
        obtain ⟨r2, hr2, hLR, hMk⟩ := hAll rKey hmem
        exact ⟨r2, hOtherInsPre rKey r2 (hNoK2 rKey hmem) hr2 hLR, hLR, hMk⟩

/-- `Op 9` branch `payout = 0`: only `receipt.shares` and `mkt.totalInsShares` are updated. -/
private theorem op9_branch_zero
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sM sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    {mPre rPre : ChainAcct}
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hrPre : c.accts (metas[2]'h2).key = some rPre) (hrLive : isLiveInsAcct df.percProgId rPre)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hW2 : metaIsWritable metas (metas[2]'h2).key = true)
    (hK3Sig : (metas[3]'h3).key ∈ signers)
    (hrOwnEq : acctInsOwner rPre = (metas[3]'h3).key)
    (hrMktEq : acctInsMarket rPre = (metas[1]'h1).key)
    (hAccM : AccMemUnchanged (serializeTx c metas signers ix df.percProgId) sM)
    {burnShares : UInt64}
    (hBurnLeCur : burnShares.toNat ≤ (acctInsShares rPre).toNat)
    (hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat)
    (hPostEq : sPost = (sM.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares)
        (acctInsShares rPre - burnShares)).writeU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)
        (acctMktTotalInsShares mPre - burnShares)) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOr2 : c.acctOrEmpty k2 = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hrSz88 : rPre.data.size = 88 := hrLive.2.1
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP2Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := hI2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hD2Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 2) (by omega)
  have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; rfl)
  have hrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; rfl)
  have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
  have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
  have hPostWriteFrame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) 8 x →
      sPost.mem x = sPre.mem x := fun x hxLo hNMS hNRS => by
    rw [hPostEq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 hNMS,
        mem_writeU64_outside_span _ _ x _ hOffRS.2.1 hNRS, hAccM x (by omega)]
  let DirtyKeys : Pubkey → Prop := fun k => k = k1 ∨ k = k2
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < metas.length),
        ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false →
        DirtyKeys (metas[i]'hi).key →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
            (c.acctOrEmpty (metas[i]'hi).key).data.size x) →
      sPost.mem x = sPre.mem x := fun x hxLo hOut =>
    hPostWriteFrame x hxLo
      (fun h => hOut 1 h1 hnd1 (Or.inl rfl) (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hOut 2 h2 hnd2 (Or.inr rfl) (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNMS =>
    hPostWriteFrame x (by unfold inSlotFull inSpanNat at hx; omega) hNMS
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1 hx
        (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  have hPost2Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty k2).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNRS =>
    hPostWriteFrame x (by unfold inSlotFull inSpanNat at hx; omega)
      (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2 hx
        (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      hNRS
  -- Commit Mkt (slot 1)
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨mPost, hmPost, hmPostOwn, hmPostSz, _, hmPostB, _, _, hmPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hmByteEq : ∀ i : Nat, i < 368 → (i < 200 ∨ 208 ≤ i) → byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hmPostB i (by omega), hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffMS.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1, hmSz368]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have ⟨hmPostLive, hmPostDex, hmPostRew, hmPostDef, hmPostFrz, hmPostNoBk, hmPostAdl, hmPostVal⟩ :=
    mkt_ins_only_preserves df.percProgId k1 hmLive hmPostOwn hmPostSz fun i hi hout =>
      hmByteEq i hi (by omega)
  have hmPostIns : acctMktInsurance mPost = acctMktInsurance mPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hmByteEq (MktOff.insurance.toNat + i) (by have : MktOff.insurance.toNat = 184 := rfl; omega) (Or.inl (by have : MktOff.insurance.toNat = 184 := rfl; omega))
  have hmPostTotSh : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre - burnShares := by
    exact (hmPost64 MktOff.totalInsShares.toNat (by rw [hmSz368]; decide)).trans (by
      rw [show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl, hPostEq, SvmState.readU64_writeU64_same])
  have hmPostTotShNat : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnShares.toNat := by
    rw [hmPostTotSh, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  -- Commit InsReceipt (slot 2)
  have hOwn2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost2Frame x (slot_owner_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost2Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨rPost, hrPost, hrPostOwn, hrPostSz, _, hrPostB, _, _, hrPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k2 rPre hB hrPre 2 h2 rfl hnd2 hW2 hOwn2U hLen2U
  have hrByteEq : ∀ i : Nat, i < 80 → byteArrayRead rPost.data i = byteArrayRead rPre.data i := fun i hi => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 2).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD2Nat, hOf]
    rw [hrPostB i (by omega), hPost2Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr2]; omega)
      (by unfold inSpan; rw [hOffRS.1, hD2Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; omega)]
    have hPreB := hI2.2.2.2.2.2.2.2.2.2 i (by rw [hOr2, hrSz88]; omega); rw [hOr2] at hPreB; exact hPreB
  have hrPostLive : isLiveInsAcct df.percProgId rPost := by
    refine ⟨hrPostOwn.trans hrLive.1, hrPostSz.trans hrLive.2.1, ?_⟩
    rw [← hrLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hrByteEq (0 + i) (by omega)
  have hrPostMkt : acctInsMarket rPost = k1 :=
    (Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hrByteEq (InsOff.market.toNat + i) (by have : InsOff.market.toNat = 48 := rfl; omega)).trans hrMktEq
  have hrPostShNat : (acctInsShares rPost).toNat = (acctInsShares rPre).toNat - burnShares.toNat := by
    have hRd : acctInsShares rPost = acctInsShares rPre - burnShares :=
      (hrPost64 InsOff.shares.toNat (by rw [hrSz88]; decide)).trans (by
        rw [show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl, hPostEq,
            readU64_eq_of_mem_agree (s2 := sM.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) (acctInsShares rPre - burnShares))
              hOffRS.2.1 (fun x hx => mem_writeU64_outside_span _ _ x _ hOffMS.2.1
                (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2
                  (slot_data_span_in_full (progId := df.percProgId) (off := InsOff.shares) (w := 8) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx))
                  (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))),
            SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBurnLeCur)]
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres (neither `dexKey` nor `vaultTokKey` is dirty!)
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      have hdND : ¬ DirtyKeys df.dexKey := by
        intro hd; rcases hd with h | h
        · rw [h, hmPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hmSz368]; decide)
        · rw [h, hrPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hrSz88]; decide)
      have hvND : ¬ DirtyKeys df.vaultTokKey := by
        intro hd; rcases hd with h | h
        · rw [h, hmPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hmSz368]; decide)
        · rw [h, hrPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hrSz88]; decide)
      exact ⟨hVT, dA, vA,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdND hdA,
        hdALive, hQM, hVP, h4B,
        commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvND hvA,
        hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd hRew h2 hL hDex => by
      rcases hd with rfl | rfl
      · rw [hmPost] at h2; cases h2; rw [hmPostRew]; exact hRew k1 mPre hmPre hmLive (hmPostDex.symm.trans hDex)
      · rw [hrPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hrPostLive.2.1]; decide))
    -- 3. receiptsBoundedPres
    (op9_receiptsBounded_burn df c metas signers ix sPost DirtyKeys hB hMem
      hmPre hmLive hrPre hrLive hrMktEq hmPost hmPostLive hrPost hrPostMkt
      hBurnLeCur hCurLeTot hmPostTotShNat hrPostShNat
      (fun rKey r2 hd hne2 hr2 hL => by
        rcases hd with rfl | rfl
        · rw [hmPost] at hr2; cases hr2; exact absurd hL.2.1 (by rw [hmPostLive.2.1]; decide)
        · exact hne2 rfl)
      (fun mKey m2 hd hne1 hm2 hL => by
        rcases hd with rfl | rfl
        · exact hne1 rfl
        · rw [hrPost] at hm2; cases hm2; exact absurd hL.2.1 (by rw [hrPostLive.2.1]; decide))
      (fun mKey m1 hd hm1 hMC => by
        rcases hd with rfl | rfl
        · rw [hmPre] at hm1; cases hm1; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
        · rw [hrPre] at hm1; cases hm1
          rcases hMC with hL | hC
          · exact absurd hL.2.1 (by rw [hrSz88]; decide)
          · exact absurd hC.2.2 (by rw [hrLive.2.2]; decide)))
    -- 4. dexBirthFrozen
    (fun hd a1 _ h1 _ hL => by
      rcases hd with h | h
      · rw [h, hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [h, hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide))
    -- 5. mktBirthFrozen
    (fun mKey a1 a2 hd h1 h2 hL _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostFrz
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide))
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hmLive.2.2]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hrLive.2.2]; decide))
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide))
    -- 8. insOwnerGated (`acctInsOwner rPre = k3 ∈ signers` → vacuous!)
    (fun rKey a1 hd h1 hL hNotSig => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd (hrOwnEq ▸ hK3Sig) hNotSig)
    -- 9. insNavMonotone (`I2 = I1`, `S2 = S1 - burnShares ≤ S1`)
    (fun mKey a1 a2 hd _ _ h1 h2 hL _ _ _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
        rw [hmPostIns, hmPostTotShNat]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide))
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey a1 a2 hd h1 h2 _ hNoBk _ hL2 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostNoBk hNoBk hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide))
    -- 11. mktAdlProRataPres
    (fun mKey a1 a2 hd h1 h2 _ _ hAdl hL2 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostAdl hAdl hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide))
    -- 12. mktValueConserved
    (fun mKey a1 a2 hd h1 h2 hL _ _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostVal
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide))
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide))
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl
      · rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ h0 => hmPostDef.trans h0⟩
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide))
    -- 15. noNoneToLiveMkt
    (fun _ _ hd hNone _ _ => by
      rcases hd with rfl | rfl
      · rw [hmPre] at hNone; cases hNone
      · rw [hrPre] at hNone; cases hNone)
  exact ⟨hRes.1, hRes.2⟩

/-- Pure `Chain`/`ChainAcct` summary assembler for `Op 9` (`payout > 0` branch). -/
private theorem op9_pos_build_summary
    (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix)
    {k0 k1 k2 k3 k4 k6 : Pubkey}
    (hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (j : Nat) (hj : j < metas.length),
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ((metas[j]'hj).key = k0 ∨ (metas[j]'hj).key = k1 ∨ (metas[j]'hj).key = k2 ∨
         (metas[j]'hj).key = k4 ∨ (metas[j]'hj).key = k6) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
      sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    {dPre mPre rPre dPost mPost rPost a4Post a6Post : ChainAcct}
    {burnShares payout : UInt64}
    (hdPre : c.accts k0 = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts k1 = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hrPre : c.accts k2 = some rPre) (hrLive : isLiveInsAcct df.percProgId rPre)
    (hK3Sig : k3 ∈ signers) (hrOwnEq : acctInsOwner rPre = k3) (hrMktEq : acctInsMarket rPre = k1)
    (hVaultKeyEq : k6 = acctDexVaultPda dPre)
    (hBurnLeCur : burnShares.toNat ≤ (acctInsShares rPre).toNat)
    (hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat)
    (hPayEq : payout.toNat = (burnShares.toNat * (acctMktInsurance mPre).toNat) / (acctMktTotalInsShares mPre).toNat)
    (hdPost : (commitTx c metas signers sPost).accts k0 = some dPost)
    (hdPostLive : isLiveDexAcct df.percProgId dPost)
    (hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ (96 ≤ i ∧ i < 104) ∨ 112 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i)
    (hdPostVB : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat - payout.toNat)
    (hdPostTI : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat - payout.toNat)
    (hPayLeVB : payout.toNat ≤ (acctDexVaultBalance dPre).toNat)
    (hPayLeTI : payout.toNat ≤ (acctDexTotalInsurance dPre).toNat)
    (hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre)
    (hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre)
    (hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre)
    (hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre)
    (hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre)
    (hmPost : (commitTx c metas signers sPost).accts k1 = some mPost)
    (hmPostLive : isLiveMktAcct df.percProgId mPost)
    (hmPostDex : acctMktDex mPost = acctMktDex mPre)
    (hmPostRew : acctMktRewardBps mPost = acctMktRewardBps mPre)
    (hmPostDef : acctMktDeficitMode mPost = acctMktDeficitMode mPre)
    (hmPostFrz : ∀ i, MktBirthFrozenOff i → byteArrayRead mPost.data i = byteArrayRead mPre.data i)
    (hmPostNoBk : ChainMktNoBankruptcyNoAdl df.percProgId mPre → ChainMktNoBankruptcyNoAdl df.percProgId mPost)
    (hmPostAdl : ChainMktAdlProRataInv df.percProgId mPre → ChainMktAdlProRataInv df.percProgId mPost)
    (hmPostVal : (MktValueEvent.zero k1).valid mPre mPost)
    (hmPostIns : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat - payout.toNat)
    (hmPostTotSh : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnShares.toNat)
    (hrPost : (commitTx c metas signers sPost).accts k2 = some rPost)
    (hrPostLive : isLiveInsAcct df.percProgId rPost)
    (hrPostMkt : acctInsMarket rPost = k1)
    (hrPostSh : (acctInsShares rPost).toNat = (acctInsShares rPre).toNat - burnShares.toNat)
    (hPre4Sz : ∀ a1, c.accts k4 = some a1 → a1.data.size = 165)
    (ha4Post : (commitTx c metas signers sPost).accts k4 = some a4Post)
    (ha4PostSz : a4Post.data.size = 165)
    (ha4PostCl : ∀ a1, c.accts k4 = some a1 → isClosedAcct df.percProgId a1 → isClosedAcct df.percProgId a4Post)
    (hPre6Sz : ∀ a1, c.accts k6 = some a1 → a1.data.size = 165)
    (ha6Post : (commitTx c metas signers sPost).accts k6 = some a6Post)
    (ha6PostSz : a6Post.data.size = 165)
    (ha6PostCl : ∀ a1, c.accts k6 = some a1 → isClosedAcct df.percProgId a1 → isClosedAcct df.percProgId a6Post)
    (hVaultNe6 : df.dexKey ≠ k0 → df.vaultTokKey = df.vaultPdaKey → df.vaultTokKey ≠ k6)
    (hPost6Token : ∀ vA, c.accts k6 = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      payout.toNat ≤ vA.splAmount.toNat →
      ∃ vPost, (commitTx c metas signers sPost).accts k6 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat - payout.toNat)
    (hPost4Token : ∀ vA, c.accts k4 = some vA → vA.isInitSplTokenV1 →
      ∃ vPost, (commitTx c metas signers sPost).accts k4 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat + payout.toNat) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let DirtyKeys : Pubkey → Prop := fun k => k = k0 ∨ k = k1 ∨ k = k2 ∨ k = k4 ∨ k = k6
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hrSz88 : rPre.data.size = 88 := hrLive.2.1
  have hRes := mkEmptyEventsSummary df c metas signers ix sPost DirtyKeys hB hMem
    -- 1. dexConservedPres
    (fun hCons _ => by
      rcases hCons with ⟨hVT, dA, vA, hdA, hdALive, hQM, hVP, h4B, hvA, hvSpl, hvM, hvO, hvD, hLe⟩
      by_cases hDexEq : df.dexKey = k0
      · have hdAEq : dA = dPre := by rw [hDexEq] at hdA; rw [hdPre] at hdA; exact Option.some.inj hdA.symm
        subst dA
        have hVTok6 : df.vaultTokKey = k6 := by rw [hVT, ← hVP]; exact hVaultKeyEq.symm
        obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hVASub⟩ :=
          hPost6Token vA (by rw [← hVTok6]; exact hvA) hvSpl hvD (by omega)
        refine ⟨hVT, dPost, vPost, by rw [hDexEq]; exact hdPost, hdPostLive,
          hdPostQM.trans hQM, hdPostVP.trans hVP, ?_,
          by rw [hVTok6]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD, ?_⟩
        · unfold acctDexFourBuckets at h4B ⊢; rw [hdPostTC, hdPostTI, hdPostTR, hdPostTF, hdPostVB]; omega
        · rw [hdPostVB, hVASub]; omega
      · have hdNotDirty : ¬ DirtyKeys df.dexKey := by
          intro hd; rcases hd with h | h | h | h | h
          · exact hDexEq h
          · rw [h, hmPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hmSz368]; decide)
          · rw [h, hrPre] at hdA; cases hdA; exact absurd hdALive.2.1 (by rw [hrSz88]; decide)
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre4Sz dA hdA)).1 hdALive
          · rw [h] at hdA; exact (not_live_of_size165 df.percProgId (hPre6Sz dA hdA)).1 hdALive
        have hdUnch := commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hdNotDirty hdA
        have hvNe6 : df.vaultTokKey ≠ k6 := hVaultNe6 hDexEq hVT
        by_cases hvEq4 : df.vaultTokKey = k4
        · obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hVAAdd⟩ :=
            hPost4Token vA (by rw [← hvEq4]; exact hvA) hvSpl
          exact ⟨hVT, dA, vPost, hdUnch, hdALive, hQM, hVP, h4B,
            by rw [hvEq4]; exact hvPost, hvPostSpl, hvPostM.trans hvM, hvPostO.trans hvO, hvPostD.trans hvD,
            by rw [hVAAdd]; omega⟩
        · have hvNotDirty : ¬ DirtyKeys df.vaultTokKey := by
            intro hd; rcases hd with h | h | h | h | h
            · rw [h, hdPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hdSz128]; decide)
            · rw [h, hmPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hmSz368]; decide)
            · rw [h, hrPre] at hvA; cases hvA; exact absurd hvSpl.2.1 (by rw [hrSz88]; decide)
            · exact hvEq4 h
            · exact hvNe6 h
          exact ⟨hVT, dA, vA, hdUnch, hdALive, hQM, hVP, h4B,
            commitTx_unchanged_of_not_dirty_some c metas signers ix df.percProgId sPost DirtyKeys hB hMem hvNotDirty hvA,
            hvSpl, hvM, hvO, hvD, hLe⟩)
    -- 2. rewBpsLeDirty
    (fun mKey a2 hd hRew h2 hL hDex => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPost] at h2; cases h2; rw [hmPostRew]; exact hRew mKey mPre hmPre hmLive (hmPostDex.symm.trans hDex)
      · rw [hrPost] at h2; cases h2; exact absurd hL.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 3. receiptsBoundedPres
    (op9_receiptsBounded_burn df c metas signers ix sPost DirtyKeys hB hMem
      hmPre hmLive hrPre hrLive hrMktEq hmPost hmPostLive hrPost hrPostMkt
      hBurnLeCur hCurLeTot hmPostTotSh hrPostSh
      (fun rKey r2 hd hne2 hr2 hL => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at hr2; cases hr2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
        · rw [hmPost] at hr2; cases hr2; exact absurd hL.2.1 (by rw [hmPostLive.2.1]; decide)
        · exact hne2 rfl
        · rw [ha4Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.2.2 hL
        · rw [ha6Post] at hr2; cases hr2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.2.2 hL)
      (fun mKey m2 hd hne1 hm2 hL => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPost] at hm2; cases hm2; exact absurd hL.2.1 (by rw [hdPostLive.2.1]; decide)
        · exact hne1 rfl
        · rw [hrPost] at hm2; cases hm2; exact absurd hL.2.1 (by rw [hrPostLive.2.1]; decide)
        · rw [ha4Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.1 hL
        · rw [ha6Post] at hm2; cases hm2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.1 hL)
      (fun mKey m1 hd hm1 hMC => by
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · rw [hdPre] at hm1; cases hm1
          rcases hMC with hL | hC
          · exact absurd hL.2.1 (by rw [hdSz128]; decide)
          · exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
        · rw [hmPre] at hm1; cases hm1; exact ⟨mPost, hmPost, Or.inl hmPostLive⟩
        · rw [hrPre] at hm1; cases hm1
          rcases hMC with hL | hC
          · exact absurd hL.2.1 (by rw [hrSz88]; decide)
          · exact absurd hC.2.2 (by rw [hrLive.2.2]; decide)
        · rcases hMC with hL | hC
          · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz m1 hm1)).2.1
          · exact ⟨a4Post, ha4Post, Or.inr (ha4PostCl m1 hm1 hC)⟩
        · rcases hMC with hL | hC
          · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz m1 hm1)).2.1
          · exact ⟨a6Post, ha6Post, Or.inr (ha6PostCl m1 hm1 hC)⟩))
    -- 4. dexBirthFrozen
    (fun hd a1 a2 h1 h2 hL => by
      rcases hd with h | h | h | h | h
      · rw [h, hdPre] at h1; cases h1; rw [h, hdPost] at h2; cases h2
        exact ⟨hdPostLive, fun i hi => hdByteEq i (by rw [hdSz128]; exact Nat.lt_trans hi (by decide)) (Or.inl (Nat.lt_trans hi (by decide)))⟩
      · rw [h, hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [h, hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).1
      · rw [h] at h1; exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).1)
    -- 5. mktBirthFrozen
    (fun mKey a1 a2 hd h1 h2 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostFrz
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 6. closedAbsorbing
    (fun k a1 hd h1 hC => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hdLive.2.2]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hmLive.2.2]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hC.2.2 (by rw [hrLive.2.2]; decide)
      · exact ⟨a4Post, ha4Post, ha4PostCl a1 h1 hC⟩
      · exact ⟨a6Post, ha6Post, ha6PostCl a1 h1 hC⟩)
    -- 7. pflOwnerGated
    (fun pKey a1 hd h1 hL _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 8. insOwnerGated
    (fun rKey a1 hd h1 hL hNotSig => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd (hrOwnEq ▸ hK3Sig) hNotSig
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.2
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.2)
    -- 9. insNavMonotone (`T6.lp_redeem_le_prorata`!)
    (fun mKey a1 a2 hd _ _ h1 h2 hL _ _ hPosS => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2
        rw [hmPostIns, hmPostTotSh, hPayEq]
        exact (T6.lp_redeem_le_prorata burnShares.toNat (acctMktTotalInsShares mPre).toNat
          (acctMktInsurance mPre).toNat hPosS (by omega)).2.2
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 10. mktNoBankruptcyNoAdlPres
    (fun mKey a1 a2 hd h1 h2 _ hNoBk _ hL2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostNoBk hNoBk hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 11. mktAdlProRataPres
    (fun mKey a1 a2 hd h1 h2 _ _ hAdl hL2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hdPostLive.2.1]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostAdl hAdl hL2
      · rw [hrPost] at h2; cases h2; exact absurd hL2.2.1 (by rw [hrPostLive.2.1]; decide)
      · rw [ha4Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact absurd hL2 (not_live_of_size165 df.percProgId ha6PostSz).2.1)
    -- 12. mktValueConserved
    (fun mKey a1 a2 hd h1 h2 hL _ _ => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; rw [hmPost] at h2; cases h2; exact hmPostVal
      · rw [hrPre] at h1; cases h1; exact absurd hL.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 13. pflEventValid
    (fun u pKey hd hAct => by
      rcases hAct with ⟨a1, h1, hL1, _, _⟩
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hmSz368]; decide)
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.2.1)
    -- 14. mktLifecycle
    (fun m a1 hd h1 hL1 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hdSz128]; decide)
      · rw [hmPre] at h1; cases h1; exact ⟨mPost, hmPost, Or.inl hmPostLive, fun _ h0 => hmPostDef.trans h0⟩
      · rw [hrPre] at h1; cases h1; exact absurd hL1.2.1 (by rw [hrSz88]; decide)
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre4Sz a1 h1)).2.1
      · exact absurd hL1 (not_live_of_size165 df.percProgId (hPre6Sz a1 h1)).2.1)
    -- 15. noNoneToLiveMkt
    (fun _ a2 hd hNone h2 => by
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · rw [hdPre] at hNone; cases hNone
      · rw [hmPre] at hNone; cases hNone
      · rw [hrPre] at hNone; cases hNone
      · rw [ha4Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha4PostSz).2.1
      · rw [ha6Post] at h2; cases h2; exact (not_live_of_size165 df.percProgId ha6PostSz).2.1)
  exact ⟨hRes.1, hRes.2⟩

/-- `Op 9` branch `payout > 0`: decrements market/dex accounting and runs `tokenTransferCheckedSigned`. -/
private theorem op9_branch_pos
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sM s2 sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (h0 : 0 < metas.length) (h1 : 1 < metas.length) (h2 : 2 < metas.length) (h3 : 3 < metas.length)
    (h4 : 4 < metas.length) (h6 : 6 < metas.length) (h7 : 7 < metas.length)
    (hnd0 : ((txAccSpecs c metas signers)[0]'(by rw [txAccSpecs_length]; exact h0)).isDup = false)
    (hnd1 : ((txAccSpecs c metas signers)[1]'(by rw [txAccSpecs_length]; exact h1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[2]'(by rw [txAccSpecs_length]; exact h2)).isDup = false)
    (hnd4 : ((txAccSpecs c metas signers)[4]'(by rw [txAccSpecs_length]; exact h4)).isDup = false)
    (hnd6 : ((txAccSpecs c metas signers)[6]'(by rw [txAccSpecs_length]; exact h6)).isDup = false)
    (hnd7 : ((txAccSpecs c metas signers)[7]'(by rw [txAccSpecs_length]; exact h7)).isDup = false)
    {dPre mPre rPre : ChainAcct}
    (hdPre : c.accts (metas[0]'h0).key = some dPre) (hdLive : isLiveDexAcct df.percProgId dPre)
    (hmPre : c.accts (metas[1]'h1).key = some mPre) (hmLive : isLiveMktAcct df.percProgId mPre)
    (hrPre : c.accts (metas[2]'h2).key = some rPre) (hrLive : isLiveInsAcct df.percProgId rPre)
    (hW0 : metaIsWritable metas (metas[0]'h0).key = true)
    (hW1 : metaIsWritable metas (metas[1]'h1).key = true)
    (hW2 : metaIsWritable metas (metas[2]'h2).key = true)
    (hK3Sig : (metas[3]'h3).key ∈ signers)
    (hrOwnEq : acctInsOwner rPre = (metas[3]'h3).key)
    (hrMktEq : acctInsMarket rPre = (metas[1]'h1).key)
    (hTokKey : accKey (serializeTx c metas signers ix df.percProgId) (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7) = splTokenProgId)
    (hVaultKeyEq : (metas[6]'h6).key = acctDexVaultPda dPre)
    (hNe46K : (metas[4]'h4).key ≠ (metas[6]'h6).key)
    (hAccM : AccMemUnchanged (serializeTx c metas signers ix df.percProgId) sM)
    (hRoomM : StackRoom sM 448)
    (hCpiM : sM.cpiHandler = defaultCpiHandler)
    (hCallerM : sM.callerProgramId = pubkeyToBytes df.percProgId)
    {burnShares payout : UInt64}
    (hBurnLeCur : burnShares.toNat ≤ (acctInsShares rPre).toNat)
    (hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat)
    (hPayEq : payout.toNat = (burnShares.toNat * (acctMktInsurance mPre).toNat) / (acctMktTotalInsShares mPre).toNat)
    (hs2Eq : s2 = (sM.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2) + InsOff.shares)
        (acctInsShares rPre - burnShares)).writeU64
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1) + MktOff.totalInsShares)
        (acctMktTotalInsShares mPre - burnShares))
    (hTail : (do
      Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1)) MktOff.insurance payout
      Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.totalInsurance payout
      Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBalance payout
      let dec  ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.decimals
      let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) DexOff.vaultBump
      CPI.tokenTransferCheckedSigned
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4)
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6)
        payout dec TAG_DEX_VAULT
        (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0)) bump) s2 = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  let k0 := (metas[0]'h0).key; let k1 := (metas[1]'h1).key; let k2 := (metas[2]'h2).key
  let k3 := (metas[3]'h3).key; let k4 := (metas[4]'h4).key; let k6 := (metas[6]'h6).key
  let k7 := (metas[7]'h7).key
  have hOr0 : c.acctOrEmpty k0 = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty k1 = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOr2 : c.acctOrEmpty k2 = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hdSz128 : dPre.data.size = 128 := hdLive.2.1
  have hmSz368 : mPre.data.size = 368 := hmLive.2.1
  have hrSz88 : rPre.data.size = 88 := hrLive.2.1
  have hMaxPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hI0 := serializeTx_slot_info c metas signers ix df.percProgId hB h0 hnd0
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hI7 := serializeTx_slot_info c metas signers ix df.percProgId hB h7 hnd7
  have hP0Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 0).toNat := hI0.1
  have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
  have hP2Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := hI2.1
  have hP4Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 4).toNat := hI4.1
  have hP6Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 6).toNat := hI6.1
  have hP7Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 7).toNat := hI7.1
  have hP0Hi : (accPtr ACC_MEM_LO specs 0).toNat + 88 + (c.acctOrEmpty k0).data.size + 10240 < 2 ^ 64 := hI0.2.1
  have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty k1).data.size + 10240 < 2 ^ 64 := hI1.2.1
  have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty k2).data.size + 10240 < 2 ^ 64 := hI2.2.1
  have hP4Hi : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 < 2 ^ 64 := hI4.2.1
  have hP6Hi : (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 < 2 ^ 64 := hI6.2.1
  have hP7Hi : (accPtr ACC_MEM_LO specs 7).toNat + 88 + (c.acctOrEmpty k7).data.size + 10240 < 2 ^ 64 := hI7.2.1
  have hDisj46 : (accPtr ACC_MEM_LO specs 4).toNat + 88 + (c.acctOrEmpty k4).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 6).toNat ∨
      (accPtr ACC_MEM_LO specs 6).toNat + 88 + (c.acctOrEmpty k6).data.size + 10240 ≤ (accPtr ACC_MEM_LO specs 4).toNat :=
    serializeTx_nonDup_disj_slots c metas signers ix df.percProgId hB h4 h6 (by omega) hnd4 hnd6
  have hD0Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
  have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
  have hD2Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 2) (by omega)
  have hD4 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
  have hD6 := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
  have h4_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD4]; rfl
  have h6_64 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 152 := by
    rw [u64_add_toNat_noWrap (by have : (64 : UInt64).toNat = 64 := rfl; omega), hD6]; rfl
  have h4L : (accPtr ACC_MEM_LO specs 4 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have h6L : (accPtr ACC_MEM_LO specs 6 + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 72 :=
    u64_add_toNat_noWrap (by have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  have hdV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; rfl)
  have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; rfl)
  have hrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.size :=
    slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; rfl)
  have hOffVB := hdV.off_noWrap (off := DexOff.vaultBalance) (w := 8) (by decide) (by decide)
  have hOffTI := hdV.off_noWrap (off := DexOff.totalInsurance) (w := 8) (by decide) (by decide)
  have hOffMI := hmV.off_noWrap (off := MktOff.insurance) (w := 8) (by decide) (by decide)
  have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
  have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
  -- Step 1: 3 `subU64At` updates + 2 `loadU8` (`s2 → s3 → s4 → s5`) then signed CPI (`s5 → sPost`)
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, s3, hS1, hTail⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, s4, hS2, hTail⟩
  rcases (bind_ok_iff _ _ _ _ _).mp hTail with ⟨⟨⟩, s5, hS3, hTail⟩
  have hTail := bind_loadU8_ok hTail
  have hCpi := bind_loadU8_ok hTail
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hS1 with ⟨hPayLeMI, hs3Eq⟩
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hS2 with ⟨hPayLeTI, hs4Eq⟩
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hS3 with ⟨hPayLeVB, hs5Eq⟩
  -- Combined pre-CPI write frame (`sPre → s5`)
  have hPre5Frame : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) 8 x →
      s5.mem x = sPre.mem x := fun x hxLo h1' h2' h3' h4' h5' => by
    rw [hs5Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 h1',
        hs4Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 h2',
        hs3Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 h3',
        hs2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 h4',
        mem_writeU64_outside_span _ _ x _ hOffRS.2.1 h5',
        hAccM x (by omega)]
  have hs5AgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 0 → j ≠ 1 → j ≠ 2 →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      s5.mem x = sPre.mem x := by
    intro j hj hndj hne0 hne1 hne2 x hxj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1
    have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 hj hne0.symm hnd0 hndj hxj
    have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 hj hne1.symm hnd1 hndj hxj
    have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 hj hne2.symm hnd2 hndj hxj
    exact hPre5Frame x (by unfold inSlotFull inSpanNat at hxj; omega)
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  -- Pre-sub readbacks (`MI`, `TI`, `VB`)
  have hMI_s2 : s2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.insurance.toNat (by rw [hOr1, hmSz368]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMI.2.1 fun x hx => by
      have hx1 : inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x :=
        slot_data_span_in_full (progId := df.percProgId) (off := MktOff.insurance) (w := 8) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
      rw [hs2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1] at hx; rw [hOffMS.1]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; omega),
          mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (fun h => inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1 hx1 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h)),
          hAccM x (by unfold inSlotFull inSpanNat at hx1; omega)]).trans hPre
  have hTI_s3 : s3.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) = acctDexTotalInsurance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.totalInsurance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffTI.2.1 fun x hx => by
      have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x :=
        slot_data_span_in_full (progId := df.percProgId) (off := DexOff.totalInsurance) (w := 8) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
      have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hx0
      have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h0 (by omega) hnd2 hnd0 hx0
      rw [hs3Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h)),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h)),
          mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h)),
          hAccM x (by unfold inSlotFull inSpanNat at hx0; omega)]).trans hPre
  have hVB_s4 : s4.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) = acctDexVaultBalance dPre := by
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultBalance.toNat (by rw [hOr0, hdSz128]; decide)
    rw [hOr0] at hPre
    exact (readU64_eq_of_mem_agree hOffVB.2.1 fun x hx => by
      have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x :=
        slot_data_span_in_full (progId := df.percProgId) (off := DexOff.vaultBalance) (w := 8) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
      have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hx0
      have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h0 (by omega) hnd2 hnd0 hx0
      rw [hs4Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1] at hx; rw [hOffTI.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega),
          hs3Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h)),
          hs2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h)),
          mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h)),
          hAccM x (by unfold inSlotFull inSpanNat at hx0; omega)]).trans hPre
  rw [hMI_s2] at hPayLeMI hs3Eq; rw [hTI_s3] at hPayLeTI hs4Eq; rw [hVB_s4] at hPayLeVB hs5Eq
  -- Step 2: Signed SPL transfer (`src = 6`, `dst = 4`, `pda = 6`, `keySeedPtr = keyPtr 0`)
  have hs5Meta : s5.stackSp = sM.stackSp ∧ s5.cpiHandler = defaultCpiHandler ∧ s5.callerProgramId = pubkeyToBytes df.percProgId := by
    have hs2Sp : s2.stackSp = sM.stackSp := by rw [hs2Eq]; rfl
    have hs2Cpi : s2.cpiHandler = defaultCpiHandler := by rw [hs2Eq]; exact hCpiM
    have hs2Cal : s2.callerProgramId = pubkeyToBytes df.percProgId := by rw [hs2Eq]; exact hCallerM
    exact ⟨by rw [(w64_meta hs5Eq).1, (w64_meta hs4Eq).1, (w64_meta hs3Eq).1, hs2Sp],
      by rw [(w64_meta hs5Eq).2.1, (w64_meta hs4Eq).2.1, (w64_meta hs3Eq).2.1, hs2Cpi],
      by rw [(w64_meta hs5Eq).2.2.1, (w64_meta hs4Eq).2.2.1, (w64_meta hs3Eq).2.2.1, hs2Cal]⟩
  have hs5Key0 : readPubkey s5 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) = k0 := by
    have hK0 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 0) (by omega)
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK0]; omega) fun x hx => by
      have hx0 : inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x := by
        unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK0] at hx; omega
      have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hx0
      have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h0 (by omega) hnd2 hnd0 hx0
      exact hPre5Frame x (by unfold inSpanNat at hx; rw [hK0] at hx; omega)
        (by unfold inSpan; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
        (by unfold inSpan; unfold inSpanNat at hx; rw [hK0] at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)
        (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
        (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
        (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))]
    exact hI0.2.2.2.1
  have hs5Key6 : accKey s5 (accPtr ACC_MEM_LO specs 6) = k6 := by
    have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
    change readPubkey s5 _ = k6
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK6]; omega) fun x hx =>
      hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK6] at hx; omega)]
    exact hI6.2.2.2.1
  have hs5Key4 : accKey s5 (accPtr ACC_MEM_LO specs 4) = k4 := by
    have hK4 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 4) (by omega)
    change readPubkey s5 _ = k4
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK4]; omega) fun x hx =>
      hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK4] at hx; omega)]
    exact hI4.2.2.2.1
  have hs5Tok : accKey s5 (accPtr ACC_MEM_LO specs 7) = splTokenProgId := by
    have hK7 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 7) (by omega)
    change readPubkey s5 _ = splTokenProgId
    rw [readPubkey_eq_of_mem_agree (s2 := sPre) (by rw [hK7]; omega) fun x hx =>
      hs5AgreeSlot 7 h7 hnd7 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [hK7] at hx; omega)]
    exact hTokKey
  have hK0Ok : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat ∧
      (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)).toNat + 32 ≤ 2 ^ 64 := by
    rw [keyPtr_toNat_of_lt (by omega)]; omega
  have hCpiSpec := cpi_tokenTransferCheckedSigned_ok _ _ _ _ _ payout _ TAG_DEX_VAULT
    (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) _ s5 sPost
    (by rw [hs5Meta.1]; exact hRoomM.1) (by rw [hs5Meta.1]; exact hRoomM.2) hs5Meta.2.1 hs5Tok
    (by rw [hs5Key6, hs5Key4]; exact hNe46K.symm)
    ⟨hP6Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP4Lo, by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; omega⟩
    ⟨hP7Lo, by omega⟩ ⟨hP6Lo, by omega⟩ hK0Ok
    (by have : SPL_TOKEN_SIZE.toNat = 165 := rfl; rcases hDisj46 with h | h; exact Or.inr (by omega); exact Or.inl (by omega))
    hCpi
  rcases hCpiSpec with ⟨_, _, _, _, _, _, hDL6_5, hDL4_5, hWrt6_5, hWrt4_5, hSigOrPda, _, _, hDstNoOv_5, hSrcAmtP, hDstAmtP, hCpiFrame, hCpiDel0⟩
  -- Lift slot 4 & 6 pre-tx facts from s5 to sPre
  have hDL4 : sPre.readU64 (accPtr ACC_MEM_LO specs 4 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 4) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL4_5]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hDL6 : sPre.readU64 (accPtr ACC_MEM_LO specs 6 + ABI.accDataLenOffset) = 165 := by
    have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO specs 6) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    rw [← hDL6_5]; symm
    exact readU64_eq_of_mem_agree (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
      hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
  have hSz4 : (c.acctOrEmpty k4).data.size = 165 := spl_slot_size_eq hB h4 hnd4 hDL4
  have hSz6 : (c.acctOrEmpty k6).data.size = 165 := spl_slot_size_eq hB h6 hnd6 hDL6
  have hWrt4 : sPre.mem (accPtr ACC_MEM_LO specs 4 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt4_5
  have hWrt6 : sPre.mem (accPtr ACC_MEM_LO specs 6 + ABI.accIsWritableOffset) ≠ 0 := by
    rw [← hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]; have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)]
    exact hWrt6_5
  -- Global frame + per-slot frames
  have hCpiNotSlot : ∀ (j : Nat) (hj : j < metas.length) (hndj : (specs[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      j ≠ 4 → j ≠ 6 →
      ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
      sPost.mem x = s5.mem x := by
    intro j hj hndj hne4 hne6 x hxj
    have hPjLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := (serializeTx_slot_info c metas signers ix df.percProgId hB hj hndj).1
    have hN6 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x :=
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h6 hj hne6.symm hnd6 hndj hxj
    have hN4 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty k4).data.size x :=
      inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h4 hj hne4.symm hnd4 hndj hxj
    exact hCpiFrame x (by unfold inSlotFull inSpanNat at hxj; omega)
      (fun h => hN6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6_64] at h; rw [hSz6]; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hN4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4_64] at h; rw [hSz4]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hN6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6L] at h; rw [hSz6]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hN4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4L] at h; rw [hSz4]; have : (8 : UInt64).toNat = 8 := rfl; omega))
  have hMem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (j : Nat) (hj : j < metas.length),
        ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
        ((metas[j]'hj).key = k0 ∨ (metas[j]'hj).key = k1 ∨ (metas[j]'hj).key = k2 ∨
         (metas[j]'hj).key = k4 ∨ (metas[j]'hj).key = k6) →
        ¬ inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)
            (c.acctOrEmpty (metas[j]'hj).key).data.size x) →
      sPost.mem x = sPre.mem x := by
    intro x hxLo hOut
    have hNot0 := hOut 0 h0 hnd0 (Or.inl rfl)
    have hNot1 := hOut 1 h1 hnd1 (Or.inr (Or.inl rfl))
    have hNot2 := hOut 2 h2 hnd2 (Or.inr (Or.inr (Or.inl rfl)))
    have hNot4 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 4) (c.acctOrEmpty k4).data.size x := hOut 4 h4 hnd4 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hNot6 : ¬ inSlotFull (accPtr ACC_MEM_LO specs 6) (c.acctOrEmpty k6).data.size x := hOut 6 h6 hnd6 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [hCpiFrame x hxLo
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6_64] at h; rw [hSz6]; have : (65 : UInt64).toNat = 65 := rfl; omega))
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4_64] at h; rw [hSz4]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot6 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h6L] at h; rw [hSz6]; have : (8 : UInt64).toNat = 8 := rfl; omega))
      (fun h => hNot4 (by unfold inSlotFull inSpanNat; unfold inSpan at h; rw [h4L] at h; rw [hSz4]; have : (8 : UInt64).toNat = 8 := rfl; omega))]
    exact hPre5Frame x hxLo
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hNot2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  -- Per-slot frames on 0, 1, 2
  have hPost0Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 0) (c.acctOrEmpty k0).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalInsurance) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNVB hNTI => by
    have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h0 (by omega) hnd1 hnd0 hx
    have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h0 (by omega) hnd2 hnd0 hx
    rw [hCpiNotSlot 0 h0 hnd0 (by omega) (by omega) x hx]
    exact hPre5Frame x (by unfold inSlotFull inSpanNat at hx; omega) hNVB hNTI
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  have hPost1Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 1) (c.acctOrEmpty k1).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) 8 x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNMI hNMS => by
    have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hx
    have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1 hx
    rw [hCpiNotSlot 1 h1 hnd1 (by omega) (by omega) x hx]
    exact hPre5Frame x (by unfold inSlotFull inSpanNat at hx; omega)
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      hNMI hNMS
      (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x h))
  have hPost2Frame : ∀ x : UInt64, inSlotFull (accPtr ACC_MEM_LO specs 2) (c.acctOrEmpty k2).data.size x →
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) 8 x →
      sPost.mem x = sPre.mem x := fun x hx hNRS => by
    have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h2 (by omega) hnd0 hnd2 hx
    have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2 hx
    rw [hCpiNotSlot 2 h2 hnd2 (by omega) (by omega) x hx]
    exact hPre5Frame x (by unfold inSlotFull inSpanNat at hx; omega)
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))
      hNRS
  -- Commit Dex (slot 0)
  have hOwn0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_owner_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen0U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 0 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost0Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h0 hnd0 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffVB.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1, hD0Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨dPost, hdPost, hdPostOwn, hdPostSz, _, hdPostB, _, _, hdPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k0 dPre hB hdPre 0 h0 rfl hnd0 hW0 hOwn0U hLen0U
  have hdByteEq : ∀ i : Nat, i < dPre.data.size → (i < 88 ∨ (96 ≤ i ∧ i < 104) ∨ 112 ≤ i) →
      byteArrayRead dPost.data i = byteArrayRead dPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 0).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD0Nat, hOf]
    rw [hdPostB i hi, hPost0Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr0]; omega)
      (by unfold inSpan; rw [hOffVB.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; omega)
      (by unfold inSpan; rw [hOffTI.1, hD0Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]
    have hPreB := hI0.2.2.2.2.2.2.2.2.2 i (by rw [hOr0]; exact hi); rw [hOr0] at hPreB; exact hPreB
  have hdPostLive : isLiveDexAcct df.percProgId dPost := by
    refine ⟨hdPostOwn.trans hdLive.1, hdPostSz.trans hdLive.2.1, ?_⟩
    rw [← hdLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hdByteEq (0 + i) (by omega) (Or.inl (by omega))
  have hdPostVB : (acctDexVaultBalance dPost).toNat = (acctDexVaultBalance dPre).toNat - payout.toNat := by
    have hRd : acctDexVaultBalance dPost = acctDexVaultBalance dPre - payout :=
      (hdPost64 DexOff.vaultBalance.toNat (by rw [hdSz128]; decide)).trans (by
        rw [show UInt64.ofNat DexOff.vaultBalance.toNat = DexOff.vaultBalance from rfl,
            readU64_eq_of_mem_agree (s2 := s5) hOffVB.2.1 (fun x hx =>
              hCpiNotSlot 0 h0 hnd0 (by omega) (by omega) x (slot_data_span_in_full (progId := df.percProgId) (off := DexOff.vaultBalance) (w := 8) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx))),
            hs5Eq, SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLeVB)]
  have hdPostTI : (acctDexTotalInsurance dPost).toNat = (acctDexTotalInsurance dPre).toNat - payout.toNat := by
    have hRd : acctDexTotalInsurance dPost = acctDexTotalInsurance dPre - payout :=
      (hdPost64 DexOff.totalInsurance.toNat (by rw [hdSz128]; decide)).trans (by
        rw [show UInt64.ofNat DexOff.totalInsurance.toNat = DexOff.totalInsurance from rfl,
            readU64_eq_of_mem_agree (s2 := s4) hOffTI.2.1 (fun x hx => by
              rw [hCpiNotSlot 0 h0 hnd0 (by omega) (by omega) x (slot_data_span_in_full (progId := df.percProgId) (off := DexOff.totalInsurance) (w := 8) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)),
                  hs5Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffTI.1] at hx; rw [hOffVB.1]; have : (8 : UInt64).toNat = 8 := rfl; have : DexOff.vaultBalance.toNat = 88 := rfl; have : DexOff.totalInsurance.toNat = 104 := rfl; omega)]),
            hs4Eq, SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLeTI)]
  have hdPostTC : acctDexTotalCapital dPost = acctDexTotalCapital dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalCapital.toNat + i) (by have : DexOff.totalCapital.toNat = 96 := rfl; omega) (Or.inr (Or.inl (by have : DexOff.totalCapital.toNat = 96 := rfl; omega)))
  have hdPostTR : acctDexTotalResidual dPost = acctDexTotalResidual dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalResidual.toNat + i) (by have : DexOff.totalResidual.toNat = 112 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalResidual.toNat = 112 := rfl; omega)))
  have hdPostTF : acctDexTotalRewards dPost = acctDexTotalRewards dPre :=
    Spec.byteArrayReadU64_eq_of_bytes fun i hi => hdByteEq (DexOff.totalRewards.toNat + i) (by have : DexOff.totalRewards.toNat = 120 := rfl; omega) (Or.inr (Or.inr (by have : DexOff.totalRewards.toNat = 120 := rfl; omega)))
  have hdPostQM : acctDexQuoteMint dPost = acctDexQuoteMint dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.quoteMint.toNat + i) (by have : DexOff.quoteMint.toNat = 8 := rfl; omega) (Or.inl (by have : DexOff.quoteMint.toNat = 8 := rfl; omega))
  have hdPostVP : acctDexVaultPda dPost = acctDexVaultPda dPre :=
    Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hdByteEq (DexOff.vaultPda.toNat + i) (by have : DexOff.vaultPda.toNat = 40 := rfl; omega) (Or.inl (by have : DexOff.vaultPda.toNat = 40 := rfl; omega))
  -- Commit Mkt (slot 1)
  have hOwn1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_owner_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen1U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 1 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost1Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h1 hnd1 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMI.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨mPost, hmPost, hmPostOwn, hmPostSz, _, hmPostB, _, _, hmPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k1 mPre hB hmPre 1 h1 rfl hnd1 hW1 hOwn1U hLen1U
  have hmByteEq : ∀ i : Nat, i < 368 → (i < 184 ∨ (192 ≤ i ∧ i < 200) ∨ 208 ≤ i) →
      byteArrayRead mPost.data i = byteArrayRead mPre.data i := fun i hi hout => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD1Nat, hOf]
    rw [hmPostB i (by omega), hPost1Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr1]; omega)
      (by unfold inSpan; rw [hOffMI.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; omega)
      (by unfold inSpan; rw [hOffMS.1, hD1Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; omega)]
    have hPreB := hI1.2.2.2.2.2.2.2.2.2 i (by rw [hOr1, hmSz368]; exact hi); rw [hOr1] at hPreB; exact hPreB
  have ⟨hmPostLive, hmPostDex, hmPostRew, hmPostDef, hmPostFrz, hmPostNoBk, hmPostAdl, hmPostVal⟩ :=
    mkt_ins_only_preserves df.percProgId k1 hmLive hmPostOwn hmPostSz hmByteEq
  have hmPostIns : (acctMktInsurance mPost).toNat = (acctMktInsurance mPre).toNat - payout.toNat := by
    have hRd : acctMktInsurance mPost = acctMktInsurance mPre - payout :=
      (hmPost64 MktOff.insurance.toNat (by rw [hmSz368]; decide)).trans (by
        rw [show UInt64.ofNat MktOff.insurance.toNat = MktOff.insurance from rfl,
            readU64_eq_of_mem_agree (s2 := s3) hOffMI.2.1 (fun x hx => by
              have hx1 := slot_data_span_in_full (progId := df.percProgId) (off := MktOff.insurance) (w := 8) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
              have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hx1
              rw [hCpiNotSlot 1 h1 hnd1 (by omega) (by omega) x hx1,
                  hs5Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h)),
                  hs4Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h))]),
            hs3Eq, SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLeMI)]
  have hmPostTotSh : (acctMktTotalInsShares mPost).toNat = (acctMktTotalInsShares mPre).toNat - burnShares.toNat := by
    have hRd : acctMktTotalInsShares mPost = acctMktTotalInsShares mPre - burnShares :=
      (hmPost64 MktOff.totalInsShares.toNat (by rw [hmSz368]; decide)).trans (by
        rw [show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl,
            readU64_eq_of_mem_agree (s2 := s2) hOffMS.2.1 (fun x hx => by
              have hx1 := slot_data_span_in_full (progId := df.percProgId) (off := MktOff.totalInsShares) (w := 8) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
              have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h1 (by omega) hnd0 hnd1 hx1
              rw [hCpiNotSlot 1 h1 hnd1 (by omega) (by omega) x hx1,
                  hs5Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h)),
                  hs4Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h)),
                  hs3Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (by unfold inSpan; unfold inSpanNat at hx; rw [hOffMS.1] at hx; rw [hOffMI.1]; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.insurance.toNat = 184 := rfl; have : MktOff.totalInsShares.toNat = 200 := rfl; omega)]),
            hs2Eq, SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  -- Commit InsReceipt (slot 2)
  have hOwn2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 40) 32 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost2Frame x (slot_owner_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)] at hx; have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hLen2U : ∀ x, inSpanNat (accPtr ACC_MEM_LO specs 2 + 80) 8 x → sPost.mem x = sPre.mem x := fun x hx =>
    hPost2Frame x (slot_dataLen_in_full (progId := df.percProgId) hB h2 hnd2 x hx)
      (by unfold inSpan; unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; rw [u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)] at hx; have : (80 : UInt64).toNat = 80 := rfl; omega)
  obtain ⟨rPost, hrPost, hrPostOwn, hrPostSz, _, hrPostB, _, _, hrPost64, _⟩ :=
    commitTx_writable_slot_read c metas signers ix df.percProgId sPost k2 rPre hB hrPre 2 h2 rfl hnd2 hW2 hOwn2U hLen2U
  have hrByteEq : ∀ i : Nat, i < 80 → byteArrayRead rPost.data i = byteArrayRead rPre.data i := fun i hi => by
    have hOf : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hPt : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + UInt64.ofNat i).toNat = (accPtr ACC_MEM_LO specs 2).toNat + 88 + i := by
      rw [u64_add_toNat_noWrap (by omega), hD2Nat, hOf]
    rw [hrPostB i (by omega), hPost2Frame _ (by unfold inSlotFull inSpanNat; rw [hPt, hOr2]; omega)
      (by unfold inSpan; rw [hOffRS.1, hD2Nat, hPt]; have : (8 : UInt64).toNat = 8 := rfl; have : InsOff.shares.toNat = 80 := rfl; omega)]
    have hPreB := hI2.2.2.2.2.2.2.2.2.2 i (by rw [hOr2, hrSz88]; omega); rw [hOr2] at hPreB; exact hPreB
  have hrPostLive : isLiveInsAcct df.percProgId rPost := by
    refine ⟨hrPostOwn.trans hrLive.1, hrPostSz.trans hrLive.2.1, ?_⟩
    rw [← hrLive.2.2]; unfold acctMagic
    exact Spec.byteArrayReadU32_eq_of_bytes fun i hi => hrByteEq (0 + i) (by omega)
  have hrPostMkt : acctInsMarket rPost = k1 :=
    (Spec.byteArrayReadPubkey_eq_of_bytes fun i hi => hrByteEq (InsOff.market.toNat + i) (by have : InsOff.market.toNat = 48 := rfl; omega)).trans hrMktEq
  have hrPostSh : (acctInsShares rPost).toNat = (acctInsShares rPre).toNat - burnShares.toNat := by
    have hRd : acctInsShares rPost = acctInsShares rPre - burnShares :=
      (hrPost64 InsOff.shares.toNat (by rw [hrSz88]; decide)).trans (by
        rw [show UInt64.ofNat InsOff.shares.toNat = InsOff.shares from rfl,
            readU64_eq_of_mem_agree (s2 := sM.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) (acctInsShares rPre - burnShares))
              hOffRS.2.1 (fun x hx => by
                have hx2 := slot_data_span_in_full (progId := df.percProgId) (off := InsOff.shares) (w := 8) hB h2 hnd2 (by rw [hOr2, hrSz88]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
                have hN0 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h0 h2 (by omega) hnd0 hnd2 hx2
                have hN1 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h1 h2 (by omega) hnd1 hnd2 hx2
                rw [hCpiNotSlot 2 h2 hnd2 (by omega) (by omega) x hx2,
                    hs5Eq, mem_writeU64_outside_span _ _ x _ hOffVB.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h)),
                    hs4Eq, mem_writeU64_outside_span _ _ x _ hOffTI.2.1 (fun h => hN0 (slot_data_span_in_full (progId := df.percProgId) hB h0 hnd0 (by rw [hOr0, hdSz128]; decide) x h)),
                    hs3Eq, mem_writeU64_outside_span _ _ x _ hOffMI.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h)),
                    hs2Eq, mem_writeU64_outside_span _ _ x _ hOffMS.2.1 (fun h => hN1 (slot_data_span_in_full (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz368]; decide) x h))]),
            SvmState.readU64_writeU64_same])
    rw [hRd, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hBurnLeCur)]
  -- SPL slots 4 (`dst`) and 6 (`src`)
  have hNonP4 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h4 hnd4 hDL4 hWrt4 (fun x hx4 hND hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 4) 165 x at hx4
      change ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64) 65 x at hND
      rw [hCpiFrame x (by unfold inSlotFull inSpanNat at hx4; omega)
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj46 with h | h <;> omega)
        (fun h => hND (by unfold inSpan at h ⊢; have : (8 : UInt64).toNat = 8 := rfl; have : (65 : UInt64).toNat = 65 := rfl; omega))
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
        hNL]
      exact hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) x (by rw [hSz4]; exact hx4))
  have hNonP6 := spl_slot_post_nonperc (c := c) (metas := metas) (signers := signers) (ix := ix)
    (progId := df.percProgId) sPost hB h6 hnd6 hDL6 hWrt6 (fun x hx6 hNS hNL => by
      change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6
      rw [hCpiFrame x (by unfold inSlotFull inSpanNat at hx6; omega) hNS
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
        hNL
        (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)]
      exact hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by rw [hSz6]; exact hx6))
  rcases hNonP4 with ⟨hPre4Sz, a4Post, ha4Post, ha4PostSz, ha4PostCl⟩
  rcases hNonP6 with ⟨hPre6Sz, a6Post, ha6Post, ha6PostSz, ha6PostCl⟩
  have hVaultNe6 : df.dexKey ≠ k0 → df.vaultTokKey = df.vaultPdaKey → df.vaultTokKey ≠ k6 := by
    intro hDexNe hVT h6Eq
    have h6Pda : k6 = df.vaultPdaKey := h6Eq.symm.trans hVT
    rcases hSigOrPda with hSig6 | hPda6
    · have hSigPre : sPre.mem (accPtr ACC_MEM_LO specs 6 + ABI.accIsSignerOffset) ≠ 0 := by
        rw [← hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) _ (by unfold inSlotFull inSpanNat; rw [u64_add_toNat_noWrap (by have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]; have : ABI.accIsSignerOffset.toNat = 1 := rfl; omega)]
        exact hSig6
      exact hVaultNotSig (h6Pda ▸ hI6.2.2.2.2.2.2.2.1.mp hSigPre)
    · rw [hs5Key0, hs5Meta.2.2, hs5Key6, h6Pda] at hPda6
      have hK0Eq := tcb.vaultPdaTargetSeedUnique k0 _ (hPda6.trans tcb.vaultPdaDerived.symm)
      exact hDexNe hK0Eq.1.symm
  have hPost6Token : ∀ vA, c.accts k6 = some vA → vA.isInitSplTokenV1 → vA.splDelegateOpt = 0 →
      payout.toNat ≤ vA.splAmount.toNat →
      ∃ vPost, (commitTx c metas signers sPost).accts k6 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat - payout.toNat := by
    intro vA hvPre6 hvSpl hvD hPayLeV
    have hPre6Rd := spl_slot_pre_reads (progId := df.percProgId) hB h6 hnd6 hvPre6 hvSpl
    have hDel6_5 : s5.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 72) = 0 := by
      have h72 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 72).toNat = (accPtr ACC_MEM_LO specs 6).toNat + 160 := by
        rw [u64_add_toNat_noWrap (by have : (72 : UInt64).toNat = 72 := rfl; omega), hD6]; rfl
      rw [readU32_eq_of_mem_agree (s2 := sPre) (by rw [h72]; omega) fun x hx =>
        hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h72] at hx; rw [hSz6]; omega)]
      exact hPre6Rd.2.2.trans hvD
    have hDelFrame6 := (hCpiDel0 hDel6_5).2
    have hAmt6_5 : s5.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 6) + 64) = vA.splAmount := by
      rw [readU64_eq_of_mem_agree (s2 := sPre) (by rw [h6_64]; omega) fun x hx =>
        hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h6_64] at hx; rw [hSz6]; omega)]
      exact hPre6Rd.2.1
    obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
      spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h6 hnd6 hvPre6 hvSpl hWrt6
        (fun x hx6 hNS hNL => by
          change inSlotFull (accPtr ACC_MEM_LO specs 6) 165 x at hx6
          rw [hDelFrame6 x (by unfold inSlotFull inSpanNat at hx6; omega) hNS
            (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4_64]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
            hNL
            (by unfold inSpan; unfold inSlotFull inSpanNat at hx6; rw [h4L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)]
          exact hs5AgreeSlot 6 h6 hnd6 (by omega) (by omega) (by omega) x (by rw [hSz6]; exact hx6))
        (by rw [hSrcAmtP, hAmt6_5])
    exact ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD,
      by rw [hvPostAmt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPayLeV)]⟩
  have hPost4Token : ∀ vA, c.accts k4 = some vA → vA.isInitSplTokenV1 →
      ∃ vPost, (commitTx c metas signers sPost).accts k4 = some vPost ∧
        vPost.isInitSplTokenV1 ∧ vPost.splMint = vA.splMint ∧
        vPost.splOwner = vA.splOwner ∧ vPost.splDelegateOpt = vA.splDelegateOpt ∧
        vPost.splAmount.toNat = vA.splAmount.toNat + payout.toNat := by
    intro vA hvPre4 hvSpl
    have hPre4Rd := spl_slot_pre_reads (progId := df.percProgId) hB h4 hnd4 hvPre4 hvSpl
    have hAmt4_5 : s5.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + 64) = vA.splAmount := by
      rw [readU64_eq_of_mem_agree (s2 := sPre) (by rw [h4_64]; omega) fun x hx =>
        hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) x (by unfold inSlotFull; unfold inSpanNat at hx ⊢; rw [h4_64] at hx; rw [hSz4]; omega)]
      exact hPre4Rd.2.1
    obtain ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD, hvPostAmt⟩ :=
      spl_slot_post_token_v1 (progId := df.percProgId) sPost hB h4 hnd4 hvPre4 hvSpl hWrt4
        (fun x hx4 hND hNL => by
          change inSlotFull (accPtr ACC_MEM_LO specs 4) 165 x at hx4
          rw [hCpiFrame x (by unfold inSlotFull inSpanNat at hx4; omega)
            (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6_64]; have : (65 : UInt64).toNat = 65 := rfl; rcases hDisj46 with h | h <;> omega)
            hND
            (by unfold inSpan; unfold inSlotFull inSpanNat at hx4; rw [h6L]; have : (8 : UInt64).toNat = 8 := rfl; rcases hDisj46 with h | h <;> omega)
            hNL]
          exact hs5AgreeSlot 4 h4 hnd4 (by omega) (by omega) (by omega) x (by rw [hSz4]; exact hx4))
        (by rw [hDstAmtP, hAmt4_5])
    exact ⟨vPost, hvPost, hvPostSpl, hvPostM, hvPostO, hvPostD,
      by rw [hvPostAmt, UInt64.toNat_add, Nat.mod_eq_of_lt (by rw [← hAmt4_5]; exact hDstNoOv_5)]⟩
  exact op9_pos_build_summary df c metas signers ix sPost hB hMem
    hdPre hdLive hmPre hmLive hrPre hrLive hK3Sig hrOwnEq hrMktEq hVaultKeyEq
    hBurnLeCur hCurLeTot hPayEq
    hdPost hdPostLive hdByteEq hdPostVB hdPostTI hPayLeVB hPayLeTI hdPostTC hdPostTR hdPostTF hdPostQM hdPostVP
    hmPost hmPostLive hmPostDex hmPostRew hmPostDef hmPostFrz hmPostNoBk hmPostAdl hmPostVal hmPostIns hmPostTotSh
    hrPost hrPostLive hrPostMkt hrPostSh
    hPre4Sz ha4Post ha4PostSz ha4PostCl hPre6Sz ha6Post ha6PostSz ha6PostCl
    hVaultNe6 hPost6Token hPost4Token

theorem op9_withdrawInsurance_summary
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (sPost : SvmState)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ∃ sum : Spec.ChainStepSummary df c (commitTx c metas signers sPost) signers,
      sum.settleRecords = [] ∧ sum.mktEvents = [] ∧
      (∀ m a1, c.accts m = some a1 → isLiveMktAcct df.percProgId a1 →
        ∃ a2, (commitTx c metas signers sPost).accts m = some a2 ∧
          (isLiveMktAcct df.percProgId a2 ∨ isClosedAcct df.percProgId a2)) ∧
      (∀ m a1 a2, c.accts m = some a1 → (commitTx c metas signers sPost).accts m = some a2 →
        isLiveMktAcct df.percProgId a1 → isLiveMktAcct df.percProgId a2 →
        acctMktDeficitMode a1 = 0 → acctMktDeficitMode a2 ≠ 0 → False) ∧
      (∀ m a2, c.accts m = none → (commitTx c metas signers sPost).accts m = some a2 →
        ¬ isLiveMktAcct df.percProgId a2) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let specs := txAccSpecs c metas signers
  have hv := serializeTx_valid_input_of_bounds c metas signers ix df.percProgId hB
  unfold Program.handleWithdrawInsurance at hCall
  rcases bind_pureM_ok (PureM.parseStrict8 ACC_MEM_LO _) hCall with
    ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ixSlice, pid⟩, hParse, hCall⟩
  rcases hv.parseStrict8_ok hParse with
    ⟨_, hLen8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnd0, hnd1, hnd2, hnd3, hnd4, _, hnd6, hnd7⟩
  have h0 : 0 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h1 : 1 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h2 : 2 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h3 : 3 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h4 : 4 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h6 : 6 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have h7 : 7 < metas.length := by rw [← txAccSpecs_length c metas signers]; omega
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (PureM.requireSigner _) hCall with ⟨_, hSig3, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt0, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt1, hCall⟩
  rcases bind_pureM_ok (PureM.requireWritable _) hCall with ⟨_, hWrt2, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk0, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk1, hCall⟩
  rcases bind_pureM_ok (pureM_prog_checkOwnedMagic _ _ _ _) hCall with ⟨_, hChk2, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, _, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hOwnEqP, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyEq _ _ _) hCall with ⟨_, hMktEqP, hCall⟩
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨_, hCall⟩ := bind_require_ok hCall
  rcases bind_pureM_ok (pureM_prog_checkDexVaultAndMint _ _ _ _) hCall with ⟨_, hChkVM, hCall⟩
  rcases bind_pureM_ok (pureM_prog_requireKeyNe _ _ _) hCall with ⟨_, hNe46, hCall⟩
  have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU8_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  -- Checked live accounts & keys
  obtain ⟨dPre, hdPre, hdOwn, hdSz, hdMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h0 hnd0 (by decide) hChk0
  obtain ⟨mPre, hmPre, hmOwn, hmSz, hmMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h1 hnd1 (by decide) hChk1
  obtain ⟨rPre, hrPre, hrOwn, hrSz, hrMag⟩ := slot_checked_live4 (progId := df.percProgId) hB h2 hnd2 (by decide) hChk2
  have hdLive : isLiveDexAcct df.percProgId dPre := ⟨hdOwn, hdSz, hdMag⟩
  have hmLive : isLiveMktAcct df.percProgId mPre := ⟨hmOwn, hmSz, hmMag⟩
  have hrLive : isLiveInsAcct df.percProgId rPre := ⟨hrOwn, hrSz, hrMag⟩
  have hW0 : metaIsWritable metas (metas[0]'h0).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h0 hnd0 ((prog_requireWritable_ok_iff _ _ _).mp hWrt0).1
  have hW1 : metaIsWritable metas (metas[1]'h1).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h1 hnd1 ((prog_requireWritable_ok_iff _ _ _).mp hWrt1).1
  have hW2 : metaIsWritable metas (metas[2]'h2).key = true :=
    metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB h2 hnd2 ((prog_requireWritable_ok_iff _ _ _).mp hWrt2).1
  have hI1 := serializeTx_slot_info c metas signers ix df.percProgId hB h1 hnd1
  have hI3 := serializeTx_slot_info c metas signers ix df.percProgId hB h3 hnd3
  have hI4 := serializeTx_slot_info c metas signers ix df.percProgId hB h4 hnd4
  have hI6 := serializeTx_slot_info c metas signers ix df.percProgId hB h6 hnd6
  have hK3Sig : (metas[3]'h3).key ∈ signers :=
    hI3.2.2.2.2.2.2.2.1.mp ((prog_requireSigner_ok_iff _ _ _).mp hSig3).1
  have hOr0 : c.acctOrEmpty (metas[0]'h0).key = dPre := by unfold Chain.acctOrEmpty; rw [hdPre]
  have hOr1 : c.acctOrEmpty (metas[1]'h1).key = mPre := by unfold Chain.acctOrEmpty; rw [hmPre]
  have hOr2 : c.acctOrEmpty (metas[2]'h2).key = rPre := by unfold Chain.acctOrEmpty; rw [hrPre]
  have hrOwnEq : acctInsOwner rPre = (metas[3]'h3).key := by
    have h1' := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hOwnEqP).1
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 InsOff.owner.toNat (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hRd; rw [hI3.2.2.2.1] at h1'; exact (h1'.trans hRd).symm
  have hrMktEq : acctInsMarket rPre = (metas[1]'h1).key := by
    have h1' := ((prog_requireKeyEq_ok_iff _ _ _ _ _).mp hMktEqP).1
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h2 hnd2 InsOff.market.toNat (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hRd; rw [hI1.2.2.2.1] at h1'; exact (h1'.trans hRd).symm
  have hTokKey : accKey sPre (accPtr ACC_MEM_LO specs 7) = splTokenProgId :=
    ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.1
  have hVaultKeyEq : (metas[6]'h6).key = acctDexVaultPda dPre := by
    have hEq := ((prog_checkDexVaultAndMint_ok_iff _ _ _ _ _ _).mp hChkVM).2.2.2.2.2.1
    change readPubkey _ _ = _ at hEq; rw [hI6.2.2.2.1] at hEq
    have hRd := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB h0 hnd0 DexOff.vaultPda.toNat (by rw [hOr0, hdSz]; decide)
    rw [hOr0] at hRd; exact hEq.trans hRd
  have hNe46K : (metas[4]'h4).key ≠ (metas[6]'h6).key := by
    have hNe := ((prog_requireKeyNe_ok_iff _ _ _ _ _).mp hNe46).1
    rw [hI4.2.2.2.1, hI6.2.2.2.1] at hNe; exact hNe
  -- Step 1: Optional cooldown check (`if !isEmpty then ...`, `sPre → sCd`)
  have hSpPre : sPre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat (serializeTx_stackSp c metas signers ix df.percProgId)
  have hRoomPre : StackRoom sPre 500 := ⟨by rw [hSpPre]; decide, by rw [hSpPre]; exact Nat.le_refl _⟩
  have hCdSpec : ∃ sCd : SvmState,
      AccMemUnchanged sPre sCd ∧ StackStep sPre sCd 40 ∧
      sCd.cpiHandler = defaultCpiHandler ∧ sCd.callerProgramId = pubkeyToBytes df.percProgId ∧
      (do
        let burnShares ← loadU64 (afterAccsPtr ACC_MEM_LO specs + 8) 1
        SolanaM.require (burnShares > 0) PErr.invalidParams
        let curSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.shares
        let totSh ← loadU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares
        SolanaM.require (curSh <= totSh) PErr.nonzeroState
        SolanaM.require (curSh >= burnShares) PErr.insufficientFunds
        let payout ← Math.mulDiv64 burnShares
          (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance)) totSh
        storeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.shares (curSh - burnShares)
        Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.totalInsShares burnShares
        if payout > 0 then
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.insurance payout
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.totalInsurance payout
          Program.subU64At (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBalance payout
          let dec  ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.decimals
          let bump ← loadU8 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0)) DexOff.vaultBump
          CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 7) (accPtr ACC_MEM_LO specs 6)
            (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 6)
            payout dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump) sCd = .ok () sPost := by
    dsimp only at hCall
    split at hCall
    · have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
      have ⟨_, hCall⟩ := bind_require_ok hCall
      rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨curSlot, sCk, hCk, hCall⟩
      have hCall := bind_loadU32_ok hCall
      have ⟨_, hCall⟩ := bind_require_ok hCall
      have ⟨_, hAccCk, hStCk⟩ := getClockSlot_step curSlot sPre sCk (hRoomPre.mono (by omega)) hCk
      have hMetaCk := prog_getClockSlot_meta hCk
      exact ⟨sCk, hAccCk, hStCk, hMetaCk.1, hMetaCk.2.1, hCall⟩
    · exact ⟨sPre, AccMemUnchanged.refl sPre, StackStep.refl sPre 40, rfl, rfl, hCall⟩
  rcases hCdSpec with ⟨sCd, hAccCd, hStCd, hCpiCd, hCallerCd, hCall⟩
  have hRoomCd : StackRoom sCd 460 := hStCd.room_after (need := 460) hRoomPre
  -- Step 2: `burnShares`, `curSh`, `totSh`, `payout ← mulDiv64 burnShares ins totSh` (`sCd → sM`)
  have hCall := bind_loadU64_ok hCall; have ⟨_, hCall⟩ := bind_require_ok hCall
  have hCall := bind_loadU64_ok hCall; have hCall := bind_loadU64_ok hCall
  have ⟨hCurLeTotB, hCall⟩ := bind_require_ok hCall
  have ⟨hBurnLeCurB, hCall⟩ := bind_require_ok hCall
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨payout, sM, hMd, hCall⟩
  have hHiLtAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hInsPre : sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.insurance) = acctMktInsurance mPre := by
    have h := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.insurance.toNat (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at h; exact h
  have hCurShCd : sCd.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares) = acctInsShares rPre := by
    have hrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.size :=
      slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz])
    have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
    have hI2 := serializeTx_slot_info c metas signers ix df.percProgId hB h2 hnd2
    have hP2Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat := hI2.1
    have hP2Hi : (accPtr ACC_MEM_LO specs 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2).key).data.size + 10240 < 2 ^ 64 := hI2.2.1
    have hD2Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 2) (by omega)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h2 hnd2 InsOff.shares.toNat (by rw [hOr2, hrSz]; decide)
    rw [hOr2] at hPre
    exact (readU64_eq_of_mem_agree hOffRS.2.1 fun x hx =>
      hAccCd x (by unfold inSpanNat at hx; rw [hOffRS.1, hD2Nat] at hx; omega)).trans hPre
  have hTotShCd : sCd.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
    have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
      slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
    have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
    have hP1Lo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs 1).toNat := hI1.1
    have hP1Hi : (accPtr ACC_MEM_LO specs 1).toNat + 88 + (c.acctOrEmpty (metas[1]'h1).key).data.size + 10240 < 2 ^ 64 := hI1.2.1
    have hD1Nat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 1) (by omega)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.totalInsShares.toNat (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMS.2.1 fun x hx =>
      hAccCd x (by unfold inSpanNat at hx; rw [hOffMS.1, hD1Nat] at hx; omega)).trans hPre
  have hCurLeTot : (acctInsShares rPre).toNat ≤ (acctMktTotalInsShares mPre).toNat := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hCurLeTotB)
    rw [hCurShCd, hTotShCd] at h; exact h
  have hBurnLeCur : (sCd.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat ≤ (acctInsShares rPre).toNat := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hBurnLeCurB)
    rw [hCurShCd] at h; exact h
  have ⟨_, hPayEq0, hSpM, _⟩ := Math.mulDiv64_ok_spec _ _ _ payout sCd sM (hRoomCd.mono (by omega)).1 hMd
  have hAccMd := WritesWithin.mulDiv64_stack_frame _ _ _ payout sCd sM (hRoomCd.mono (by omega)).1 hRoomCd.2 hMd
  have hMetaM := mulDiv64_meta hMd
  have hAccM : AccMemUnchanged sPre sM := fun x hx => (hAccMd x hx).trans (hAccCd x hx)
  have hRoomM : StackRoom sM 448 := (StackStep.of_mulDiv (hRoomCd.mono (by omega)) hSpM).room_after (need := 448) (hRoomCd.mono (by omega))
  have hPayEq : payout.toNat = ((sCd.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)).toNat * (acctMktInsurance mPre).toNat) /
      (acctMktTotalInsShares mPre).toNat := by
    rw [← hInsPre, ← hTotShCd]; exact hPayEq0
  -- Step 3: `storeU64 rData shares (curSh - burnShares)` (`sM → s1`) and `subU64At mData totalInsShares burnShares` (`s1 → s2`)
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s1, hWSh, hCall⟩
  rw [storeU64_ok_iff] at hWSh
  rcases (bind_ok_iff _ _ _ _ _).mp hCall with ⟨⟨⟩, s2, hSubTot, hCall⟩
  rcases (prog_subU64At_ok_iff _ _ _ _ _).mp hSubTot with ⟨_, hs2Eq0⟩
  have hTotShS1 : s1.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares) = acctMktTotalInsShares mPre := by
    have hmV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1)) MktOff.size :=
      slot_nonDup_data_spanValid (progId := df.percProgId) hB h1 hnd1 (by rw [hOr1, hmSz])
    have hrV : SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) InsOff.size :=
      slot_nonDup_data_spanValid (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz])
    have hOffMS := hmV.off_noWrap (off := MktOff.totalInsShares) (w := 8) (by decide) (by decide)
    have hOffRS := hrV.off_noWrap (off := InsOff.shares) (w := 8) (by decide) (by decide)
    have hPre := serializeTx_slot_readU64 c metas signers ix df.percProgId hB h1 hnd1 MktOff.totalInsShares.toNat (by rw [hOr1, hmSz]; decide)
    rw [hOr1] at hPre
    exact (readU64_eq_of_mem_agree hOffMS.2.1 fun x hx => by
      have hx1 := slot_data_span_in_full (progId := df.percProgId) (off := MktOff.totalInsShares) (w := 8) hB h1 hnd1 (by rw [hOr1, hmSz]; decide) x (by unfold inSpan; unfold inSpanNat at hx; exact hx)
      have hN2 := inSlotFull_disjoint_of_ne c metas signers ix df.percProgId hB h2 h1 (by omega) hnd2 hnd1 hx1
      rw [hWSh, mem_writeU64_outside_span _ _ x _ hOffRS.2.1 (fun h => hN2 (slot_data_span_in_full (progId := df.percProgId) hB h2 hnd2 (by rw [hOr2, hrSz]; decide) x h)),
          hAccM x (by unfold inSlotFull inSpanNat at hx1; have := hI1.1; omega)]).trans hPre
  have hs2Eq : s2 = (sM.writeU64 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2) + InsOff.shares)
      (acctInsShares rPre - sCd.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1))).writeU64
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.totalInsShares)
      (acctMktTotalInsShares mPre - sCd.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1)) := by
    rw [hs2Eq0, hTotShS1, hWSh, hCurShCd]
  -- Step 4: Branch on `payout > 0`
  split at hCall
  · exact op9_branch_pos df tcb c metas signers ix sM s2 sPost hVaultNotSig hB
      h0 h1 h2 h3 h4 h6 h7 hnd0 hnd1 hnd2 hnd4 hnd6 hnd7
      hdPre hdLive hmPre hmLive hrPre hrLive hW0 hW1 hW2 hK3Sig hrOwnEq hrMktEq hTokKey hVaultKeyEq hNe46K
      hAccM hRoomM (hMetaM.1.trans hCpiCd) (hMetaM.2.1.trans hCallerCd)
      hBurnLeCur hCurLeTot hPayEq hs2Eq hCall
  · rw [pure_ok_iff] at hCall; rcases hCall with ⟨_, hEq⟩; subst sPost
    exact op9_branch_zero df c metas signers ix sM s2 hB h1 h2 h3 hnd1 hnd2
      hmPre hmLive hrPre hrLive hW1 hW2 hK3Sig hrOwnEq hrMktEq hAccM hBurnLeCur hCurLeTot hs2Eq

end Percolator.Verify.HandlerFramesA
